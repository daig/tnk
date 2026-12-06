//! `search` — the reachable-state graph and breadth-first reachability search.
//!
//! A [`Search`] builds a reachable-state graph lazily. Structurally equal reduced states share one
//! node, and BFS discovers nodes in index order. [`next_solution`](Search::next_solution) yields goal
//! matches in discovery order; each solution records the current graph size and accepted rewrite count.
//!
//! Like [`Rewriting`](crate::rewrite::Rewriting), a `Search` owns its state graph (each state pinned by a
//! [`RootGuard`]) and borrows the [`Engine`] only per call, so the REPL stores it between `continue`s.

use crate::dag::DagId;
use crate::engine::{CompiledFragment, Engine};
use crate::host::ReducerFault;
use crate::root::RootGuard;
use crate::theory::LhsAutomaton;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

/// The reachability relation a `search` explores.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arrow {
    /// `=>1` — exactly one rewrite step.
    One,
    /// `=>+` — one or more steps.
    Plus,
    /// `=>*` — zero or more steps (the initial state is a candidate).
    Star,
    /// `=>!` — to a normal form (a state with no successors).
    Bang,
}

/// One node of the reachable-state graph.
struct State {
    /// The reduced, canonical term — kept live by `_root`.
    term: DagId,
    _root: RootGuard,
    /// BFS-tree predecessor and the rule on that arc (for `show path`); `None` for the initial state.
    parent: Option<usize>,
    via: Option<u32>,
    /// All forward arcs: successor state index → the rule(s) producing it (for `show search graph`,
    /// ordered for determinism).
    fwd: BTreeMap<usize, BTreeSet<u32>>,
    /// Distinct successor states in first-rewrite-result order. Model checking consumes this ordinal
    /// view; `fwd` retains every rule that produced each arc.
    successor_order: Vec<usize>,
    /// Pending rewrite results and the equation work needed to enumerate each one. Generation is eager,
    /// but the work is charged lazily as the model checker/search consumes the stream. Every pending
    /// term is rooted because proposition checks and other reductions can collect between graph calls.
    raw: Option<VecDeque<RawSuccessor>>,
    /// Equation work needed to prove the raw stream exhausted, charged only when the caller asks past
    /// its final result.
    raw_tail_rewrites: u64,
    /// BFS depth (0 = initial).
    depth: u32,
    /// Whether every raw successor has been committed.
    expanded: bool,
}

/// One search solution: the goal-variable bindings and the state + counts to report.
#[derive(Debug)]
pub struct Solution {
    pub number: u32,
    pub state: usize,
    pub bindings: Vec<DagId>,
    pub states: usize,
    pub rewrites: u64,
}

/// One arc on a reconstructed `show path`: the state index, its term, and the rule reaching it (`None`
/// for the initial state).
pub struct PathStep {
    pub state: usize,
    pub term: DagId,
    pub via: Option<u32>,
}

/// One state's view for `show search graph`: its index, term, and forward arcs (each `(successor state,
/// the rules reaching it)`).
pub type GraphState = (usize, DagId, Vec<(usize, Vec<u32>)>);

pub(crate) struct RawSuccessor {
    pub(crate) rule_id: u32,
    pub(crate) term: DagId,
    pub(crate) enumeration_rewrites: u64,
    pub(crate) _root: RootGuard,
}

pub(crate) struct RawSuccessors {
    pub(crate) entries: Vec<RawSuccessor>,
    pub(crate) tail_rewrites: u64,
}

/// The rewrite-engine operations needed by [`StateGraph`]. Implementations are statically dispatched:
/// ordinary search uses [`Engine`], while model checking supplies the active `Runtime`/`Signature` view.
pub(crate) trait GraphContext {
    fn graph_state_successors(&mut self, root: DagId) -> Result<RawSuccessors, ReducerFault>;
    fn graph_replay_rewrites(&mut self, rewrites: u64);
    fn graph_reduce_successor(&mut self, successor: DagId) -> Result<DagId, ReducerFault>;
    fn graph_dag_hash(&self, id: DagId) -> u64;
    fn graph_deep_equal(&self, lhs: DagId, rhs: DagId) -> bool;
    fn graph_root(&self, id: DagId) -> RootGuard;
}

impl GraphContext for Engine {
    fn graph_state_successors(&mut self, root: DagId) -> Result<RawSuccessors, ReducerFault> {
        self.state_successors(root)
    }

    fn graph_replay_rewrites(&mut self, rewrites: u64) {
        self.replay_graph_rewrites(rewrites);
    }

    fn graph_reduce_successor(&mut self, successor: DagId) -> Result<DagId, ReducerFault> {
        self.reduce_successor(successor)
    }

    fn graph_dag_hash(&self, id: DagId) -> u64 {
        self.dag_hash(id)
    }

    fn graph_deep_equal(&self, lhs: DagId, rhs: DagId) -> bool {
        self.deep_equal(lhs, rhs)
    }

    fn graph_root(&self, id: DagId) -> RootGuard {
        self.root(id)
    }
}

/// Outcome of an exhaustive or bounded [`Search`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SearchVerdict {
    /// Exhausted the reachable search space without pruning by depth or state cap and found no
    /// qualifying solutions.
    Proven,
    /// Explored up to the configured depth or state bound without finding a solution, with at
    /// least one branch pruned by those bounds.
    BoundedOk {
        depth_pruned: bool,
        state_cap_pruned: bool,
    },
    /// At least one matching goal state was yielded.
    Counterexample,
    /// Search has neither produced a solution nor finished exploring the graph.
    Incomplete,
}

/// One ordinal successor returned by [`StateGraph::get_next_state`].
pub(crate) struct GraphSuccessor {
    pub(crate) state: usize,
    /// True only when committing this rewrite result inserted a new canonical state.
    pub(crate) discovered: bool,
}

/// Outcome of requesting ordinal transition `transition` from `StateGraph`.
pub(crate) enum GetNextOutcome {
    Successor(GraphSuccessor),
    Exhausted,
    StateCapPruned,
}

struct RawSuccessorCheckpoint {
    rule_id: u32,
    term: DagId,
    enumeration_rewrites: u64,
    root: RootGuard,
}

struct StateCheckpoint {
    fwd: BTreeMap<usize, BTreeSet<u32>>,
    successor_order: Vec<usize>,
    raw: Option<Vec<RawSuccessorCheckpoint>>,
    raw_tail_rewrites: u64,
    expanded: bool,
}

struct StateGraphCheckpoint {
    states_len: usize,
    states: Vec<StateCheckpoint>,
    index: HashMap<u64, Vec<usize>>,
}

/// Shared, lazily expanded reachable-state graph used by ordinary search and LTL model checking.
pub(crate) struct StateGraph {
    states: Vec<State>,
    /// Hash-cons index: `dag_hash` → candidate state indices (resolved by `deep_equal`).
    index: HashMap<u64, Vec<usize>>,
}

impl StateGraph {
    pub(crate) fn new(root: RootGuard, term: DagId) -> Self {
        Self {
            states: vec![State {
                term,
                _root: root,
                parent: None,
                via: None,
                fwd: BTreeMap::new(),
                successor_order: Vec::new(),
                raw: None,
                raw_tail_rewrites: 0,
                depth: 0,
                expanded: false,
            }],
            index: HashMap::new(),
        }
    }

    /// Return distinct successor `transition` in first-result order, lazily committing raw rule
    /// applications until that ordinal exists, the source is exhausted, or `max_states` would be
    /// exceeded by committing a brand-new canonical state.
    pub(crate) fn get_next_state<C: GraphContext>(
        &mut self,
        context: &mut C,
        state: usize,
        transition: usize,
        max_states: Option<usize>,
    ) -> Result<GetNextOutcome, ReducerFault> {
        let Some(source) = self.states.get(state) else {
            return Ok(GetNextOutcome::Exhausted);
        };
        if let Some(&target) = source.successor_order.get(transition) {
            return Ok(GetNextOutcome::Successor(GraphSuccessor {
                state: target,
                discovered: false,
            }));
        }
        loop {
            if self.states[state].expanded {
                return Ok(GetNextOutcome::Exhausted);
            }
            if self.states[state].raw.is_none() {
                let term = self.states[state].term;
                let batch = context.graph_state_successors(term)?;
                let source = &mut self.states[state];
                source.raw = Some(batch.entries.into());
                source.raw_tail_rewrites = batch.tail_rewrites;
            }
            let (next, tail_rewrites) = {
                let source = &mut self.states[state];
                let raw = source.raw.as_mut().expect("raw successors initialized");
                if let Some(next) = raw.pop_front() {
                    (Some(next), 0)
                } else {
                    source.raw = None;
                    source.expanded = true;
                    let tail = std::mem::take(&mut source.raw_tail_rewrites);
                    (None, tail)
                }
            };
            context.graph_replay_rewrites(tail_rewrites);
            let Some(next) = next else {
                return Ok(GetNextOutcome::Exhausted);
            };
            context.graph_replay_rewrites(next.enumeration_rewrites);
            let (rule_id, successor) = (next.rule_id, next.term);

            let reduced = context.graph_reduce_successor(successor)?;
            let hash = context.graph_dag_hash(reduced);
            let existing = self.lookup(context, hash, reduced);
            let (target, discovered) = match existing {
                Some(target) => (target, false),
                None => {
                    if max_states.is_some_and(|cap| self.states.len() >= cap) {
                        return Ok(GetNextOutcome::StateCapPruned);
                    }
                    let target = self.states.len();
                    let depth = self.states[state].depth + 1;
                    let root = context.graph_root(reduced);
                    self.states.push(State {
                        term: reduced,
                        _root: root,
                        parent: Some(state),
                        via: Some(rule_id),
                        fwd: BTreeMap::new(),
                        successor_order: Vec::new(),
                        raw: None,
                        raw_tail_rewrites: 0,
                        depth,
                        expanded: false,
                    });
                    self.index.entry(hash).or_default().push(target);
                    (target, true)
                }
            };
            let distinct = !self.states[state].fwd.contains_key(&target);
            self.states[state]
                .fwd
                .entry(target)
                .or_default()
                .insert(rule_id);
            if !distinct {
                continue;
            }
            self.states[state].successor_order.push(target);
            debug_assert_eq!(self.states[state].successor_order.len() - 1, transition);
            return Ok(GetNextOutcome::Successor(GraphSuccessor {
                state: target,
                discovered,
            }));
        }
    }

    fn checkpoint<C: GraphContext>(&self, context: &C) -> StateGraphCheckpoint {
        StateGraphCheckpoint {
            states_len: self.states.len(),
            states: self
                .states
                .iter()
                .map(|state| StateCheckpoint {
                    fwd: state.fwd.clone(),
                    successor_order: state.successor_order.clone(),
                    raw: state.raw.as_ref().map(|raw| {
                        raw.iter()
                            .map(|successor| RawSuccessorCheckpoint {
                                rule_id: successor.rule_id,
                                term: successor.term,
                                enumeration_rewrites: successor.enumeration_rewrites,
                                root: context.graph_root(successor.term),
                            })
                            .collect()
                    }),
                    raw_tail_rewrites: state.raw_tail_rewrites,
                    expanded: state.expanded,
                })
                .collect(),
            index: self.index.clone(),
        }
    }

    fn restore(&mut self, checkpoint: StateGraphCheckpoint) {
        self.states.truncate(checkpoint.states_len);
        for (state, saved) in self.states.iter_mut().zip(checkpoint.states) {
            state.fwd = saved.fwd;
            state.successor_order = saved.successor_order;
            state.raw = saved.raw.map(|raw| {
                raw.into_iter()
                    .map(|successor| RawSuccessor {
                        rule_id: successor.rule_id,
                        term: successor.term,
                        enumeration_rewrites: successor.enumeration_rewrites,
                        _root: successor.root,
                    })
                    .collect()
            });
            state.raw_tail_rewrites = saved.raw_tail_rewrites;
            state.expanded = saved.expanded;
        }
        self.index = checkpoint.index;
    }

    fn discard_pending(&mut self) {
        for state in &mut self.states {
            state.raw = None;
            state.raw_tail_rewrites = 0;
        }
    }

    fn lookup<C: GraphContext>(&self, context: &C, hash: u64, term: DagId) -> Option<usize> {
        for &index in self.index.get(&hash).into_iter().flatten() {
            if context.graph_deep_equal(self.states[index].term, term) {
                return Some(index);
            }
        }
        // State 0 is seeded without its hash in `index`; check it explicitly.
        context
            .graph_deep_equal(self.states[0].term, term)
            .then_some(0)
    }

    pub(crate) fn len(&self) -> usize {
        self.states.len()
    }

    pub(crate) fn state_dag(&self, state: usize) -> Option<DagId> {
        self.states.get(state).map(|entry| entry.term)
    }

    pub(crate) fn state_depth(&self, state: usize) -> u32 {
        self.states[state].depth
    }

    pub(crate) fn fwd_arcs(&self, state: usize) -> Option<&BTreeMap<usize, BTreeSet<u32>>> {
        self.states.get(state).map(|entry| &entry.fwd)
    }

    pub(crate) fn arc_rules(&self, source: usize, target: usize) -> Option<&BTreeSet<u32>> {
        self.states.get(source)?.fwd.get(&target)
    }

    pub(crate) fn path(&self, state: usize) -> Vec<PathStep> {
        let mut steps = Vec::new();
        let mut current = state;
        if current >= self.states.len() {
            return steps;
        }
        loop {
            let entry = &self.states[current];
            steps.push(PathStep {
                state: current,
                term: entry.term,
                via: entry.via,
            });
            match entry.parent {
                Some(parent) => current = parent,
                None => break,
            }
        }
        steps.reverse();
        steps
    }

    pub(crate) fn view(&self) -> Vec<GraphState> {
        self.states
            .iter()
            .enumerate()
            .map(|(index, state)| {
                let arcs = state
                    .fwd
                    .iter()
                    .map(|(&target, rules)| (target, rules.iter().copied().collect()))
                    .collect();
                (index, state.term, arcs)
            })
            .collect()
    }
}

/// The state currently being expanded, one successor at a time (lazy generation — so a bounded
/// `search [n]` generates only as many successors as it needs, and `continue` resumes mid-expansion).
#[derive(Clone, Copy)]
struct Expanding {
    state: usize,
    cursor: usize,
}

pub struct Search {
    graph: StateGraph,
    arrow: Arrow,
    goal: LhsAutomaton,
    goal_nr_vars: u32,
    such_that: Vec<CompiledFragment>,
    max_depth: Option<u32>,
    max_states: Option<usize>,
    depth_pruned: bool,
    state_cap_pruned: bool,
    /// Discovered, not-yet-expanded state indices (BFS order = index order).
    frontier: VecDeque<usize>,
    /// The state mid-expansion (lazy successor generation), if any.
    expanding: Option<Expanding>,
    /// Goal solutions discovered but not yet yielded (a goal can match several ways).
    pending: VecDeque<Solution>,
    solution_count: u32,
    /// Whether state 0 has been tested against the goal yet (it is seeded, not discovered by expansion).
    tested_initial: bool,
    /// The first reducer fault terminally invalidates this resumable search.
    fault: Option<ReducerFault>,
}

impl Search {
    /// Seed the graph with the reduced initial term as state 0. The initial reduction's rewrites are
    /// already in the engine counter; per-solution snapshots are read live (see [`queue_solutions`]).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new_with_bounds(
        root: RootGuard,
        term: DagId,
        goal: LhsAutomaton,
        goal_nr_vars: u32,
        such_that: Vec<CompiledFragment>,
        arrow: Arrow,
        max_depth: Option<u32>,
        max_states: Option<usize>,
    ) -> Self {
        Search {
            graph: StateGraph::new(root, term),
            arrow,
            goal,
            goal_nr_vars,
            such_that,
            max_depth,
            max_states,
            depth_pruned: false,
            state_cap_pruned: false,
            frontier: VecDeque::from([0]),
            expanding: None,
            pending: VecDeque::new(),
            solution_count: 0,
            tested_initial: false,
            fault: None,
        }
    }

    pub fn states(&self) -> usize {
        self.graph.len()
    }

    pub fn max_states(&self) -> Option<usize> {
        self.max_states
    }

    pub fn set_max_states(&mut self, max_states: Option<usize>) {
        self.max_states = max_states;
    }

    pub fn depth_pruned(&self) -> bool {
        self.depth_pruned
    }

    pub fn state_cap_pruned(&self) -> bool {
        self.state_cap_pruned
    }

    pub fn is_exhausted(&self) -> bool {
        self.tested_initial
            && self.frontier.is_empty()
            && self.expanding.is_none()
            && self.pending.is_empty()
            && self.fault.is_none()
    }

    /// Classify the search outcome, distinguishing an exhaustive `Proven` result from
    /// `BoundedOk` when `max_depth` or `max_states` truncated exploration.
    pub fn verdict(&self) -> SearchVerdict {
        if self.solution_count > 0 {
            SearchVerdict::Counterexample
        } else if self.depth_pruned || self.state_cap_pruned {
            SearchVerdict::BoundedOk {
                depth_pruned: self.depth_pruned,
                state_cap_pruned: self.state_cap_pruned,
            }
        } else if self.is_exhausted() {
            SearchVerdict::Proven
        } else {
            SearchVerdict::Incomplete
        }
    }

    /// Return the next solution, generating only enough of the BFS to find it. Panics on reducer
    /// faults; embeddings should use [`try_next_solution`](Self::try_next_solution).
    pub fn next_solution(&mut self, engine: &mut Engine) -> Option<Solution> {
        self.try_next_solution(engine)
            .unwrap_or_else(|fault| panic!("{fault}"))
    }

    /// Fallible form of [`next_solution`](Self::next_solution).
    pub fn try_next_solution(
        &mut self,
        engine: &mut Engine,
    ) -> Result<Option<Solution>, ReducerFault> {
        if let Some(fault) = &self.fault {
            return Err(fault.clone());
        }
        let checkpoint = engine.semantic_checkpoint();
        let graph_checkpoint = self.graph.checkpoint(engine);
        let solution_count = self.solution_count;
        let tested_initial = self.tested_initial;
        let depth_pruned = self.depth_pruned;
        let state_cap_pruned = self.state_cap_pruned;
        match self.try_next_solution_inner(engine) {
            Ok(solution) => Ok(solution),
            Err(fault) => {
                engine.restore_semantic_checkpoint(checkpoint);
                self.graph.restore(graph_checkpoint);
                self.solution_count = solution_count;
                self.tested_initial = tested_initial;
                self.depth_pruned = depth_pruned;
                self.state_cap_pruned = state_cap_pruned;
                self.frontier.clear();
                self.expanding = None;
                self.pending.clear();
                self.graph.discard_pending();
                self.fault = Some(fault.clone());
                Err(fault)
            }
        }
    }

    fn try_next_solution_inner(
        &mut self,
        engine: &mut Engine,
    ) -> Result<Option<Solution>, ReducerFault> {
        // State 0 is seeded (not discovered by expansion); test it once — handles `=>*`'s state-0 solution.
        if !self.tested_initial {
            self.tested_initial = true;
            self.test_discovered(engine, 0)?;
        }
        loop {
            if let Some(solution) = self.pending.pop_front() {
                return Ok(Some(solution));
            }
            if !self.step(engine)? {
                return Ok(None);
            }
        }
    }

    /// Advance the lazy BFS by one quantum: generate the next successor of the state under expansion, or
    /// move on to the next frontier state. Returns `false` when the reachable space is exhausted.
    fn step(&mut self, engine: &mut Engine) -> Result<bool, ReducerFault> {
        engine.tick_step_budget(1)?;
        if self.expanding.is_none() {
            // Take the next frontier state to expand. Handle one state per call (returning `true` for
            // progress) so a queued solution is never lost to an exhaustion `false` in the same call.
            let Some(state) = self.frontier.pop_front() else {
                return Ok(false);
            };
            if !self.may_expand(state) {
                let depth = self.graph.state_depth(state);
                let stopped_by_arrow_one = self.arrow == Arrow::One && depth >= 1;
                if self.max_depth.is_some_and(|md| depth >= md) && !stopped_by_arrow_one {
                    self.depth_pruned = true;
                }
                return Ok(true);
            }
            self.expanding = Some(Expanding { state, cursor: 0 });
        }

        let expanding = self.expanding.as_mut().expect("expansion initialized");
        let source = expanding.state;
        let transition = expanding.cursor;
        match self
            .graph
            .get_next_state(engine, source, transition, self.max_states)?
        {
            GetNextOutcome::Exhausted => {
                self.expanding = None;
                if transition == 0 {
                    self.test_normal_form(engine, source)?;
                }
            }
            GetNextOutcome::StateCapPruned => {
                self.state_cap_pruned = true;
                self.expanding = None;
                self.frontier.clear();
            }
            GetNextOutcome::Successor(successor) => {
                expanding.cursor += 1;
                if successor.discovered {
                    self.frontier.push_back(successor.state);
                    self.test_discovered(engine, successor.state)?;
                }
            }
        }
        Ok(true)
    }

    /// Whether state `s` may generate successors (the depth caps of `=>1` and the `[_, max_depth]` bound).
    fn may_expand(&self, s: usize) -> bool {
        let depth = self.graph.state_depth(s);
        if self.arrow == Arrow::One && depth >= 1 {
            return false;
        }
        self.max_depth.is_none_or(|md| depth < md)
    }

    /// `=>1`/`=>+`/`=>*`: if state `s` is at a qualifying depth, match the goal and queue solutions.
    fn test_discovered(&mut self, engine: &mut Engine, state: usize) -> Result<(), ReducerFault> {
        let eligible = match self.arrow {
            Arrow::One => self.graph.state_depth(state) == 1,
            Arrow::Plus => self.graph.state_depth(state) >= 1,
            Arrow::Star => true,
            Arrow::Bang => false, // a `=>!` solution is a normal form (see `test_normal_form`)
        };
        if eligible {
            self.queue_solutions(engine, state)?;
        }
        Ok(())
    }

    /// `=>!`: state `s` has no successors (a normal form) — match the goal and queue solutions.
    fn test_normal_form(&mut self, engine: &mut Engine, state: usize) -> Result<(), ReducerFault> {
        if self.arrow == Arrow::Bang {
            self.queue_solutions(engine, state)?;
        }
        Ok(())
    }

    /// Match the goal, filtered by `such_that`, against state `s` and queue one [`Solution`] per
    /// accepted match. Each solution records the current graph size and the rewrite count after its own
    /// condition evaluation.
    ///
    /// A `=>!` state is tested only after successor exhaustion, so its counts include work performed
    /// between discovery and normal-form confirmation. The other arrows test qualifying states when
    /// they are discovered.
    fn queue_solutions(&mut self, engine: &mut Engine, state: usize) -> Result<(), ReducerFault> {
        let term = self.graph.state_dag(state).expect("search state exists");
        let states = self.graph.len();
        for (bindings, rewrites) in
            engine.eval_goal(&self.goal, self.goal_nr_vars, &self.such_that, term)?
        {
            self.solution_count += 1;
            self.pending.push_back(Solution {
                number: self.solution_count,
                state,
                bindings,
                states,
                rewrites,
            });
        }
        Ok(())
    }

    /// The path from the initial state (state 0) to state `n`, following BFS-tree `parent` links — the
    /// `show path n` reconstruction. Empty if `n` is out of range.
    pub fn path(&self, n: usize) -> Vec<PathStep> {
        self.graph.path(n)
    }

    /// The whole graph for `show search graph`: each state's term and its forward arcs (successor index →
    /// the rules reaching it), in state-index order.
    pub fn graph(&self) -> Vec<GraphState> {
        self.graph.view()
    }

    /// The term at state `n` (for `show path`/`show graph` rendering).
    pub fn state_term(&self, n: usize) -> Option<DagId> {
        self.graph.state_dag(n)
    }
}
