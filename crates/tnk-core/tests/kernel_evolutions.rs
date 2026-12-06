use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use tnk_core::dag::{DagId, NodeRepr};
use tnk_core::effect::{
    EffectDecision, HostEffectBindingError, HostEffectCatalog, HostEffectDescriptor, HostEffectId,
    HostEffectKey, HostEffectVisitor, StepBudget, TicketIdCodec, TicketSchema,
};
use tnk_core::engine::Engine;
use tnk_core::external::{DagEnvelope, DagEnvelopeError};
use tnk_core::host::{HostBindingError, HostFunctionCatalog};
use tnk_core::ltl::TemporalHooks;
use tnk_core::search::{Arrow, SearchVerdict};
use tnk_core::smt::{SmtNumber, SmtType};
use tnk_core::sort::SortId;
use tnk_core::symbol::{ModelCheckerHooks, SpecialOp, SymbolId};
use tnk_core::term::{ConditionFragment, Equation, Term};

#[test]
fn rc_signature_fork_empty_runtime_isolates_children_and_seals_bindings() {
    let mut parent = Engine::with_host_catalogs(
        HostFunctionCatalog::default(),
        HostEffectCatalog::builder()
            .register("sample.run", HostEffectDescriptor::new(1))
            .expect("valid effect key")
            .build(),
    );
    let nat = parent.add_sort("Nat");
    let str_s = parent.add_sort("Str");
    parent.close_sorts();

    let z = parent.add_op("0", vec![], nat);
    let s = parent.add_op_iter("s_", vec![nat], nat);
    let add = parent.add_op("add", vec![nat, nat], nat);
    let sample = parent.add_op("sample", vec![str_s], nat);
    let str_lit = parent.add_op("Str", vec![], str_s);
    parent.register_succ_zero(s, z);
    parent.bind_host_effect(sample, "sample.run").expect("bind sample");

    parent.add_equation(Equation {
        lhs: Term::op(add, vec![Term::op(z, vec![]), Term::var(0, nat)]),
        rhs: Term::var(0, nat),
        nr_vars: 1,
    });
    parent.add_equation(Equation {
        lhs: Term::op(
            add,
            vec![
                Term::op(s, vec![Term::var(0, nat)]),
                Term::var(1, nat),
            ],
        ),
        rhs: Term::op(
            s,
            vec![Term::op(add, vec![Term::var(0, nat), Term::var(1, nat)])],
        ),
        nr_vars: 2,
    });
    parent.prepare_var_symbols();
    parent.try_prepare_identities().expect("identities ok");

    // Pre-reduce a term in parent so parent Runtime already has nodes.
    let parent_z = parent.make_const(z);
    let parent_two = parent.make_iter(s, 2, parent_z);
    let parent_three = parent.make_iter(s, 3, parent_z);
    let parent_sum = parent.make_free(add, vec![parent_two, parent_three]);
    let parent_res = parent.try_reduce(parent_sum).expect("parent reduce");
    let _parent_guard = parent.root(parent_res);
    assert!(parent.live_nodes() > 0);

    // Fork starts with empty runtime and seals both parent and child against new host bindings.
    let mut child1 = parent.fork_empty_runtime();
    let mut child2 = parent.fork_empty_runtime();
    assert_eq!(child1.live_nodes(), 0);
    assert_eq!(child1.node_capacity(), 0);

    assert_eq!(
        parent.bind_host_effect(sample, "sample.run"),
        Err(HostEffectBindingError::SignatureSealed)
    );
    assert_eq!(
        child1.bind_host_effect(sample, "sample.run"),
        Err(HostEffectBindingError::SignatureSealed)
    );
    assert_eq!(
        child1.bind_host_function(
            add,
            "missing.fn",
            tnk_core::host::ResolvedHostHooks::default()
        ),
        Err(HostBindingError::SignatureSealed)
    );

    // Child reductions are isolated (separate arenas, rewrite counts, GC, variable lookup).
    let c1_z = child1.make_const(z);
    let c1_two = child1.make_iter(s, 2, c1_z);
    let c1_three = child1.make_iter(s, 3, c1_z);
    let c1_sum = child1.make_free(add, vec![c1_two, c1_three]);
    let c1_res = child1.try_reduce(c1_sum).expect("child1 reduce");
    let _g1 = child1.root(c1_res);
    assert!(matches!(child1.node(c1_res).repr(), NodeRepr::Iter { count, .. } if count == "5"));
    assert_eq!(child1.rewrites(), 3);
    assert_eq!(child2.rewrites(), 0);
    assert_eq!(child2.live_nodes(), 0);

    // O(1) effect binding inspection works seamlessly in forked children.
    assert!(child1.symbol(sample).host_effect_binding().is_some());
    assert!(child1.symbol(add).host_effect_binding().is_none());
    let str_node = child2.make_string(str_lit, b"hi");
    let eff = child2.make_free(sample, vec![str_node]);
    assert_eq!(child2.try_reduce(eff).expect("inert"), eff);
    assert_eq!(child2.rewrites(), 0);
}

#[test]
fn fork_empty_runtime_handles_compound_identity_and_unify_var_symbols() {
    let mut parent = Engine::new();
    let s = parent.add_sort("S");
    let sub = parent.add_sort("Sub");
    parent.add_subsort(sub, s);
    parent.close_sorts();

    let a = parent.add_op("a", vec![], s);
    let b = parent.add_op("b", vec![], s);
    let c = parent.add_op("c", vec![], sub);
    let f = parent.add_op("f", vec![s, s], s);
    let bag = parent.add_op_ac("bag", vec![s, s], s, None);
    parent.reserve_identity(bag, s);
    parent.set_identity_term(
        bag,
        Term::op(f, vec![Term::op(a, vec![]), Term::op(b, vec![])]),
    );
    parent.try_prepare_identities().expect("parent ids");
    // Pre-populate var_symbols for every sort before forking.
    parent.prepare_var_symbols();

    // 1) Even without try_fork_runtime, lazy materialization handles compound identity on make_acu!
    let mut c_lazy = parent.fork_empty_runtime();
    let id_node = {
        let ad = c_lazy.make_const(a);
        let bd = c_lazy.make_const(b);
        c_lazy.make_free(f, vec![ad, bd])
    };
    let cd = c_lazy.make_const(c);
    let reduced_acu = c_lazy.make_acu(bag, vec![(id_node, 1), (cd, 1)]);
    assert_eq!(reduced_acu, cd, "compound identity must collapse in child runtime");

    // 2) try_fork_runtime pre-populates compound identity_dags so ACU match works on bare identity subject.
    let mut c_eager = parent.try_fork_runtime().expect("fork runtime");
    let id_sym_node = {
        let ad = c_eager.make_const(a);
        let bd = c_eager.make_const(b);
        c_eager.make_free(f, vec![ad, bd])
    };
    // Match `bag(X:S, c)` doesn't collapse unless matching compound identity; test `variable_symbol` on proper & error sort!
    let _vs = c_eager.variable_symbol(s);
    let _vsub = c_eager.variable_symbol(sub);
    let err_sort = c_eager.sorts().error_sort(c_eager.sorts().kind_of(s));
    let verr = c_eager.make_var(err_sort, 0, 0);
    let _ = (id_sym_node, verr);
}

#[test]
fn restore_semantic_checkpoint_isolates_cached_normal_forms_across_siblings() {
    let mut parent = Engine::new();
    let nat = parent.add_sort("Nat");
    parent.close_sorts();

    let z = parent.add_op("0", vec![], nat);
    let s = parent.add_op_iter("s_", vec![nat], nat);
    let dbl = parent.add_op("dbl", vec![nat], nat);
    let loop_op = parent.add_op("loop", vec![nat], nat);
    parent.register_succ_zero(s, z);
    parent.add_equation(Equation {
        lhs: Term::op(dbl, vec![Term::var(0, nat)]),
        rhs: Term::op(s, vec![Term::op(s, vec![Term::var(0, nat)])]),
        nr_vars: 1,
    });
    // Partially looping equation: triggers step budget exhaustion.
    parent.add_equation(Equation {
        lhs: Term::op(loop_op, vec![Term::var(0, nat)]),
        rhs: Term::op(loop_op, vec![Term::op(s, vec![Term::var(0, nat)])]),
        nr_vars: 1,
    });

    let mut sibling_a = parent.fork_empty_runtime();
    let mut sibling_b = parent.fork_empty_runtime();

    let a_zero = sibling_a.make_const(z);
    let a_dbl = sibling_a.make_free(dbl, vec![a_zero]);
    assert!(sibling_a.try_reduce(a_dbl).is_ok());
    let rewrites_before = sibling_a.rewrites();

    let b_zero = sibling_b.make_const(z);
    let b_dbl = sibling_b.make_free(dbl, vec![b_zero]);
    let b_norm = sibling_b.try_reduce(b_dbl).expect("sibling_b reduces cleanly");
    let b_rewrites_before = sibling_b.rewrites();

    // Trip StepBudgetExceeded on sibling_a: must invalidate sibling_a's cached normal forms and roll back counters,
    // without touching sibling_b's cached normal forms!
    sibling_a.set_step_budget(Some(StepBudget::new(Some(10))));
    let a_loop = sibling_a.make_free(loop_op, vec![a_zero]);
    let err = sibling_a
        .try_reduce(a_loop)
        .expect_err("loop must hit step budget");
    assert!(err.is_step_budget_exceeded());
    assert_eq!(sibling_a.rewrites(), rewrites_before);

    // sibling_a's cached `a_dbl` lost its cache stamp so re-reducing runs again (if unlimited budget).
    sibling_a.set_step_budget(None);
    let _ = sibling_a.try_reduce(a_dbl).expect("re-reduces");
    assert!(
        sibling_a.rewrites() > rewrites_before,
        "sibling_a normal-form cache must be invalidated by its own rollback"
    );

    // sibling_b still hits its cached normal form in 0 rewrites!
    let b_again = sibling_b.try_reduce(b_dbl).expect("sibling_b hit cache");
    assert_eq!(b_again, b_norm);
    assert_eq!(
        sibling_b.rewrites(),
        b_rewrites_before,
        "sibling_b cached normal form must stay completely untouched"
    );
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct ToolScope {
    allowed_mask: u64,
    atomic: bool,
}

struct MaskVisitor {
    fault_sym: SymbolId,
    str_sym: SymbolId,
    with_tools_sym: SymbolId,
    atomic_sym: SymbolId,
    mask_codec: HashMap<SymbolId, u64>,
    visited_effect_calls: usize,
}

impl MaskVisitor {
    fn tool_bit(effect_id: HostEffectId) -> u64 {
        1u64 << effect_id.index()
    }
}

impl HostEffectVisitor for MaskVisitor {
    type Scope = ToolScope;

    fn enter_scope(
        &mut self,
        engine: &Engine,
        node: DagId,
        symbol: SymbolId,
        current: Self::Scope,
    ) -> Self::Scope {
        if symbol == self.atomic_sym {
            return ToolScope {
                allowed_mask: current.allowed_mask,
                atomic: true,
            };
        }
        if symbol == self.with_tools_sym {
            // Arg 0 is a bitmask-tag constant encoded in `mask_codec`.
            let arg0 = engine.node(node).children().next().expect("mask arg");
            let mask = self
                .mask_codec
                .get(&engine.node(arg0).symbol())
                .copied()
                .unwrap_or(0);
            return ToolScope {
                allowed_mask: current.allowed_mask & mask,
                atomic: current.atomic,
            };
        }
        current
    }

    fn visit_effect(
        &mut self,
        engine: &mut Engine,
        _call: DagId,
        _symbol: SymbolId,
        effect_id: HostEffectId,
        key: &HostEffectKey,
        scope: Self::Scope,
    ) -> EffectDecision {
        self.visited_effect_calls += 1;
        let bit = Self::tool_bit(effect_id);
        if scope.atomic || (scope.allowed_mask & bit) == 0 {
            let reason = if scope.atomic {
                format!("atomic:{key}")
            } else {
                format!("denied:{key}")
            };
            let msg = engine.make_string(self.str_sym, reason.as_bytes());
            EffectDecision::Replace(engine.make_free(self.fault_sym, vec![msg]))
        } else {
            EffectDecision::Stamp
        }
    }
}

#[test]
fn stamp_cse_de_aliasing_and_let_frozen_vs_exponential_pure_dag() {
    let mut catalog = HostEffectCatalog::builder();
    let sample_id = catalog
        .insert("sample.read", HostEffectDescriptor::new(1))
        .unwrap();
    let _write_id = catalog
        .insert("write.disk", HostEffectDescriptor::new(1))
        .unwrap();
    let catalog = catalog.build();

    let mut engine = Engine::with_host_effects(catalog);
    let val_s = engine.add_sort("Val");
    let nat_s = engine.add_sort("Nat");
    let str_s = engine.add_sort("Str");
    let mask_s = engine.add_sort("Mask");
    engine.close_sorts();

    let zero = engine.add_op("0", vec![], nat_s);
    let s = engine.add_op_iter("s_", vec![nat_s], nat_s);
    let ticket_op = engine.add_op("ticket", vec![nat_s, val_s], val_s);
    let spark_all = engine.add_op("spark_all", vec![val_s, val_s], val_s);
    let let_op = engine.add_op("let", vec![val_s, val_s, val_s], val_s);
    let pair = engine.add_op("pair", vec![val_s, val_s], val_s);
    let diamond = engine.add_op("diamond", vec![val_s, val_s], val_s);
    let pure_leaf = engine.add_op("pure", vec![], val_s);
    let sample = engine.add_op("sample", vec![str_s], val_s);
    let par_bag = engine.add_op_ac("par_bag", vec![val_s, val_s], val_s, None);
    let with_tools = engine.add_op("with_tools", vec![mask_s, val_s], val_s);
    let atomic_op = engine.add_op("atomic", vec![val_s], val_s);
    let out_of_scope = engine.add_op("out_of_scope", vec![str_s], val_s);
    let mask_read_only = engine.add_op("read_only", vec![], mask_s);
    let write_op = engine.add_op("write_disk", vec![str_s], val_s);
    let str_sym = engine.add_op("Str", vec![], str_s);
    let x_var = engine.add_op("var_x", vec![], val_s);
    let ok = engine.add_op("ok", vec![nat_s], val_s);

    assert!(engine.set_frozen(ticket_op, &[1, 2]));
    // `let(name, rhs, body)`: arg 3 (0-based index 2) is frozen!
    assert!(engine.set_frozen(let_op, &[3]));
    engine.register_succ_zero(s, zero);
    engine.bind_host_effect(sample, "sample.read").unwrap();
    engine.bind_host_effect(write_op, "write.disk").unwrap();

    // `let(var_x, V, pair(var_x, var_x)) = pair(V, V)` equationally after reduction:
    engine.add_equation(Equation {
        lhs: Term::op(
            let_op,
            vec![
                Term::op(x_var, vec![]),
                Term::var(0, val_s),
                Term::op(pair, vec![Term::op(x_var, vec![]), Term::op(x_var, vec![])]),
            ],
        ),
        rhs: Term::op(pair, vec![Term::var(0, val_s), Term::var(0, val_s)]),
        nr_vars: 1,
    });

    let schema = TicketSchema::new(ticket_op, TicketIdCodec::Nat { zero, succ: s });
    let mut visitor = MaskVisitor {
        fault_sym: out_of_scope,
        str_sym,
        with_tools_sym: with_tools,
        atomic_sym: atomic_op,
        mask_codec: HashMap::from([(mask_read_only, 1u64 << sample_id.index())]),
        visited_effect_calls: 0,
    };
    let full_scope = ToolScope {
        allowed_mask: u64::MAX,
        atomic: false,
    };

    // (a.1) CSE de-aliasing: SAME DagId `d_sample` shared in both arms of `spark_all` stamps #1 and #2!
    let p_str = engine.make_string(str_sym, b"p");
    let d_sample = engine.make_free(sample, vec![p_str]);
    let shared_spark = engine.make_free(spark_all, vec![d_sample, d_sample]);
    let mut next_id = 1u64;
    let r1 = engine.stamp_host_effects(shared_spark, &schema, &mut next_id, &mut visitor, full_scope);
    assert_eq!(r1.minted.len(), 2);
    assert_eq!(r1.minted[0].id, 1);
    assert_eq!(r1.minted[1].id, 2);
    assert_eq!(engine.live_tickets(r1.root, &schema), vec![1, 2]);
    let arms: Vec<DagId> = engine.node(r1.root).children().collect();
    assert_ne!(arms[0], arms[1], "both arms must hold distinct tickets");

    // (a.1b) ACU bag canonicalized `(d_sample, mult=2)` ALSO de-aliases and stamps #3 and #4!
    let bag_dup = engine.make_acu(par_bag, vec![(d_sample, 2)]);
    let r_bag = engine.stamp_host_effects(bag_dup, &schema, &mut next_id, &mut visitor, full_scope);
    assert_eq!(r_bag.minted.len(), 2);
    assert_eq!(engine.live_tickets(r_bag.root, &schema), vec![3, 4]);

    // (a.2) `let x = sample("p") in pair(x, x)` with arg 3 frozen stamps ONLY ONE ticket (#5),
    // and resolving #5 reduces cleanly to `pair(ok(42), ok(42))`.
    let xv = engine.make_const(x_var);
    let body = engine.make_free(pair, vec![xv, xv]);
    let let_term = engine.make_free(let_op, vec![xv, d_sample, body]);
    let r_let = engine.stamp_host_effects(let_term, &schema, &mut next_id, &mut visitor, full_scope);
    assert_eq!(r_let.minted.len(), 1);
    assert_eq!(r_let.minted[0].id, 5);
    assert_eq!(engine.live_tickets(r_let.root, &schema), vec![5]);
    let z0 = engine.make_const(zero);
    let n42 = engine.make_iter(s, 42, z0);
    let val42 = engine.make_free(ok, vec![n42]);
    let resolved_let = engine.substitute_tickets(r_let.root, &schema, &HashMap::from([(5, val42)]));
    let reduced_let = engine.try_reduce(resolved_let).unwrap();
    let pair_kids: Vec<DagId> = engine.node(reduced_let).children().collect();
    assert_eq!(pair_kids, vec![val42, val42]);

    // (a.3) Exponential shared pure DAG safety (depth 32 -> 2^32 logical paths, only 33 DAG nodes!).
    let mut deep = engine.make_const(pure_leaf);
    for _ in 0..32 {
        deep = engine.make_free(diamond, vec![deep, deep]);
    }
    let mixed = engine.make_free(spark_all, vec![deep, d_sample]);
    let t0 = Instant::now();
    let r_deep = engine.stamp_host_effects(mixed, &schema, &mut next_id, &mut visitor, full_scope);
    let elapsed = t0.elapsed();
    assert!(
        elapsed.as_millis() < 50,
        "shared pure DAG traversal must stay O(|G|), took {elapsed:?}"
    );
    assert_eq!(r_deep.minted.len(), 1);
    assert_eq!(r_deep.minted[0].id, 6);
    assert_eq!(engine.node(r_deep.root).children().next(), Some(deep));

    // Scope narrowing & `atomic` ban rewrite directly via O(1) bitset without child Engine:
    let write_path = engine.make_string(str_sym, b"/tmp/x");
    let d_write = engine.make_free(write_op, vec![write_path]);
    let ro_mask = engine.make_const(mask_read_only);
    let inner_both = engine.make_free(spark_all, vec![d_sample, d_write]);
    let scoped = engine.make_free(with_tools, vec![ro_mask, inner_both]);
    let r_scope = engine.stamp_host_effects(scoped, &schema, &mut next_id, &mut visitor, full_scope);
    assert_eq!(r_scope.minted.len(), 1);
    assert_eq!(engine.live_tickets(r_scope.root, &schema), vec![7]);
    let inner_spark = engine.node(r_scope.root).children().nth(1).unwrap();
    let sc_kids: Vec<DagId> = engine.node(inner_spark).children().collect();
    assert_eq!(engine.node(sc_kids[1]).symbol(), out_of_scope);

    // Atomic scope bans BOTH read & write effects cleanly:
    let atom = engine.make_free(atomic_op, vec![d_sample]);
    let r_atom = engine.stamp_host_effects(atom, &schema, &mut next_id, &mut visitor, full_scope);
    assert!(r_atom.minted.is_empty());
    let fault_child = engine.node(r_atom.root).children().next().unwrap();
    assert_eq!(engine.node(fault_child).symbol(), out_of_scope);
}

struct AlwaysStampVisitor;
impl HostEffectVisitor for AlwaysStampVisitor {
    type Scope = ();

    fn visit_effect(
        &mut self,
        _engine: &mut Engine,
        _call: DagId,
        _symbol: SymbolId,
        _effect_id: HostEffectId,
        _key: &HostEffectKey,
        _scope: Self::Scope,
    ) -> EffectDecision {
        EffectDecision::Stamp
    }
}

#[test]
fn async_reduction_around_inflight_ticket_preserves_reduced_epoch_and_unblocks_next() {
    let catalog = HostEffectCatalog::builder()
        .register("eff.op", HostEffectDescriptor::new(1))
        .unwrap()
        .build();
    let mut engine = Engine::with_host_effects(catalog);
    let nat = engine.add_sort("Nat");
    let str_s = engine.add_sort("Str");
    engine.close_sorts();

    let zero = engine.add_op("0", vec![], nat);
    let s = engine.add_op_iter("s_", vec![nat], nat);
    let add = engine.add_op("add", vec![nat, nat], nat);
    let pair = engine.add_op("pair", vec![nat, nat], nat);
    let seq_then = engine.add_op("seq_then", vec![nat, nat], nat);
    let tag_c = engine.add_op("c_key", vec![], str_s);
    let ticket_op = engine.add_op("ticket", vec![nat, nat], nat);
    let eff = engine.add_op("eff", vec![str_s], nat);
    let str_sym = engine.add_op("Str", vec![], str_s);

    assert!(engine.set_frozen(ticket_op, &[1, 2]));
    engine.register_succ_zero(s, zero);
    engine.bind_host_effect(eff, "eff.op").unwrap();

    // Peano add so `pure_heavy` executes non-zero rewrites when first reduced.
    engine.add_equation(Equation {
        lhs: Term::op(add, vec![Term::op(zero, vec![]), Term::var(0, nat)]),
        rhs: Term::var(0, nat),
        nr_vars: 1,
    });
    engine.add_equation(Equation {
        lhs: Term::op(
            add,
            vec![Term::op(s, vec![Term::var(0, nat)]), Term::var(1, nat)],
        ),
        rhs: Term::op(
            s,
            vec![Term::op(add, vec![Term::var(0, nat), Term::var(1, nat)])],
        ),
        nr_vars: 2,
    });
    // `seq_then(ok_value, k)` unlocks `eff(tag_c)` once ticket #1 completes to `s^3(0)` (`nat` here).
    let val3 = Term::iter_decimal(s, "3", Term::op(zero, vec![])).unwrap();
    engine.add_equation(Equation {
        lhs: Term::op(seq_then, vec![val3, Term::var(0, nat)]),
        rhs: Term::op(eff, vec![Term::op(tag_c, vec![])]),
        nr_vars: 1,
    });

    let schema = TicketSchema::new(ticket_op, TicketIdCodec::Nat { zero, succ: s });
    let mut visitor = AlwaysStampVisitor;
    let mut next_id = 1u64;

    let z0 = engine.make_const(zero);
    let n200 = engine.make_iter(s, 200, z0);
    let n150 = engine.make_iter(s, 150, z0);
    let heavy_left = engine.make_free(add, vec![n200, n150]);
    let heavy_right = engine.make_free(add, vec![n150, n200]);

    let sa = engine.make_string(str_sym, b"a");
    let eff_a = engine.make_free(eff, vec![sa]);
    let sb = engine.make_string(str_sym, b"b");
    let eff_b = engine.make_free(eff, vec![sb]);
    let left_seq = engine.make_free(seq_then, vec![eff_a, n200]);
    let left_branch = engine.make_free(pair, vec![heavy_left, left_seq]);
    let right_branch = engine.make_free(pair, vec![heavy_right, eff_b]);
    let whole = engine.make_free(pair, vec![left_branch, right_branch]);

    // Step 1: initial reduce normalizes pure `heavy_left` and `heavy_right`; effects stay inert.
    let reduced_0 = engine.try_reduce(whole).unwrap();
    let _g0 = engine.root(reduced_0);
    let heavy_reduces = engine.rewrites();
    assert!(heavy_reduces >= 300, "initial heavy arithmetic must execute");

    let left_child_0 = engine.node(reduced_0).children().next().unwrap();
    let reduced_heavy_left_id = engine.node(left_child_0).children().next().unwrap();

    // Step 2: stamp exposed effects #1 and #2. Untouched heavy arithmetic keeps exact DagIds + reduced_epoch!
    let stamped_0 = engine.stamp_host_effects(reduced_0, &schema, &mut next_id, &mut visitor, ());
    assert_eq!(engine.live_tickets(stamped_0.root, &schema), vec![1, 2]);
    let stamped_left_0 = engine.node(stamped_0.root).children().next().unwrap();
    assert_eq!(
        engine.node(stamped_left_0).children().next().unwrap(),
        reduced_heavy_left_id
    );
    let stamped_right_0 = engine.node(stamped_0.root).children().nth(1).unwrap();

    // Step 3: resolve #1 -> s^3(0) while #2 stays in-flight!
    let resolved_val = engine.make_iter(s, 3, z0);
    let after_sub =
        engine.substitute_tickets(stamped_0.root, &schema, &HashMap::from([(1u64, resolved_val)]));
    // Untouched sibling right_branch containing `<ticket #2>` AND `heavy_right` keeps EXACT SAME DagId!
    assert_eq!(
        engine.node(after_sub).children().nth(1).unwrap(),
        stamped_right_0
    );

    // Step 4: reduce around in-flight #2. Only `seq_then` fires (~1 rewrite), NOT heavy_left/right!
    engine.reset_rewrites();
    let after_reduce = engine.try_reduce(after_sub).unwrap();
    assert_eq!(
        engine.rewrites(),
        1,
        "only unlocked seq_then must rewrite; reduced_epoch on siblings avoids all redundant work"
    );
    assert_eq!(
        engine.node(after_reduce).children().nth(1).unwrap(),
        stamped_right_0
    );

    // Step 5: stamp newly exposed #3 while preserving #2!
    let stamped_1 = engine.stamp_host_effects(after_reduce, &schema, &mut next_id, &mut visitor, ());
    assert_eq!(engine.live_tickets(stamped_1.root, &schema), vec![3, 2]);
    assert_eq!(
        engine.node(stamped_1.root).children().nth(1).unwrap(),
        stamped_right_0
    );
}

#[test]
fn spark_race_orphan_drops_sibling_ticket_from_live_tickets() {
    let catalog = HostEffectCatalog::builder()
        .register("eff.sample", HostEffectDescriptor::new(1))
        .unwrap()
        .build();
    let mut engine = Engine::with_host_effects(catalog);
    let res_s = engine.add_sort("Res");
    let nat = engine.add_sort("Nat");
    let str_s = engine.add_sort("Str");
    engine.close_sorts();

    let zero = engine.add_op("0", vec![], nat);
    let s = engine.add_op_iter("s_", vec![nat], nat);
    let ok = engine.add_op("ok", vec![nat], res_s);
    let race = engine.add_op("spark_race", vec![res_s, res_s], res_s);
    let ticket_op = engine.add_op("ticket", vec![nat, res_s], res_s);
    let sample = engine.add_op("sample", vec![str_s], res_s);
    let str_sym = engine.add_op("Str", vec![], str_s);

    assert!(engine.set_frozen(ticket_op, &[1, 2]));
    engine.register_succ_zero(s, zero);
    engine.bind_host_effect(sample, "eff.sample").unwrap();

    // spark_race(ok(N), Y) = ok(N)
    engine.add_equation(Equation {
        lhs: Term::op(
            race,
            vec![Term::op(ok, vec![Term::var(0, nat)]), Term::var(1, res_s)],
        ),
        rhs: Term::op(ok, vec![Term::var(0, nat)]),
        nr_vars: 2,
    });

    let schema = TicketSchema::new(ticket_op, TicketIdCodec::Nat { zero, succ: s });
    let mut visitor = AlwaysStampVisitor;
    let mut next_id = 1u64;

    let sa = engine.make_string(str_sym, b"a");
    let eff_a = engine.make_free(sample, vec![sa]);
    let sb = engine.make_string(str_sym, b"b");
    let eff_b = engine.make_free(sample, vec![sb]);
    let raced = engine.make_free(race, vec![eff_a, eff_b]);

    let stamped = engine.stamp_host_effects(raced, &schema, &mut next_id, &mut visitor, ());
    assert_eq!(engine.live_tickets(stamped.root, &schema), vec![1, 2]);

    let z0 = engine.make_const(zero);
    let n7 = engine.make_iter(s, 7, z0);
    let winner = engine.make_free(ok, vec![n7]);
    let after_sub =
        engine.substitute_tickets(stamped.root, &schema, &HashMap::from([(1u64, winner)]));
    assert_eq!(engine.live_tickets(after_sub, &schema), vec![2]);

    let after_reduce = engine.try_reduce(after_sub).unwrap();
    assert_eq!(after_reduce, winner);
    assert!(
        engine.live_tickets(after_reduce, &schema).is_empty(),
        "resolving winner in spark_race must drop loser ticket #2 as an orphan"
    );
}

#[test]
fn stamp_and_resolve_across_all_five_theories_and_nested_tickets() {
    let catalog = HostEffectCatalog::builder()
        .register("eff.op", HostEffectDescriptor::new(1))
        .unwrap()
        .build();
    let mut engine = Engine::with_host_effects(catalog);
    let val_s = engine.add_sort("Val");
    let nat = engine.add_sort("Nat");
    let str_s = engine.add_sort("Str");
    engine.close_sorts();

    let zero = engine.add_op("0", vec![], nat);
    let s_nat = engine.add_op_iter("s_", vec![nat], nat);
    let c_id = engine.add_op("empty", vec![], val_s);
    let acu_op = engine.add_op_ac("acu", vec![val_s, val_s], val_s, Some(c_id));
    let au_op = engine.add_op_au("au", vec![val_s, val_s], val_s, Some(c_id));
    let cui_op = engine.add_op_cui("cui", vec![val_s, val_s], val_s, true, true, Some(c_id));
    let iter_val = engine.add_op_iter("step", vec![val_s], val_s);
    let ticket_op = engine.add_op("ticket", vec![nat, val_s], val_s);
    let str_sym = engine.add_op("Str", vec![], str_s);
    let eff = engine.add_op("eff", vec![str_s], val_s);
    let outer_eff = engine.add_op("outer_eff", vec![val_s], val_s);
    let outer_frozen_eff = engine.add_op("outer_frozen_eff", vec![val_s], val_s);

    assert!(engine.set_frozen(ticket_op, &[1, 2]));
    assert!(engine.set_frozen(outer_frozen_eff, &[1]));
    engine.register_succ_zero(s_nat, zero);
    engine.bind_host_effect(eff, "eff.op").unwrap();
    engine.bind_host_effect(outer_eff, "eff.op").unwrap();
    engine.bind_host_effect(outer_frozen_eff, "eff.op").unwrap();

    let schema = TicketSchema::new(ticket_op, TicketIdCodec::Nat { zero, succ: s_nat });
    let mut visitor = AlwaysStampVisitor;
    let mut next_id = 1u64;

    let s1 = engine.make_string(str_sym, b"1");
    let e1 = engine.make_free(eff, vec![s1]);
    let s2 = engine.make_string(str_sym, b"2");
    let e2 = engine.make_free(eff, vec![s2]);
    let s3 = engine.make_string(str_sym, b"3");
    let e3 = engine.make_free(eff, vec![s3]);
    let s4 = engine.make_string(str_sym, b"4");
    let e4 = engine.make_free(eff, vec![s4]);

    let s3_e1 = engine.make_iter(iter_val, 3, e1);
    let cui_n = engine.make_cui(cui_op, s3_e1, e2);
    let au_n = engine.make_au(au_op, vec![cui_n, e3]);
    let outer_eager = engine.make_free(outer_eff, vec![au_n]);
    let outer_frz = engine.make_free(outer_frozen_eff, vec![e4]);
    let top_acu = engine.make_acu(acu_op, vec![(outer_eager, 1), (outer_frz, 1)]);

    // Stamp round 1: e1, e2, e3 stamp; outer_eager holds tickets so stays unstamped!
    // outer_frozen_eff freezes e4 so outer_frozen_eff stamps immediately without visiting e4!
    let rep = engine.stamp_host_effects(top_acu, &schema, &mut next_id, &mut visitor, ());
    let live = engine.live_tickets(rep.root, &schema);
    assert_eq!(live.len(), 4);

    // Resolve all 4 tickets to distinct pure constants; `iter` count 3 on `s3_e1` must be preserved!
    let p_done = engine.add_op("done_k", vec![], val_s);
    let pd = engine.make_const(p_done);
    let mut res_map = HashMap::new();
    for id in live {
        res_map.insert(id, pd);
    }
    let resolved = engine.substitute_tickets(rep.root, &schema, &res_map);
    assert!(engine.live_tickets(resolved, &schema).is_empty());

    // Now outer_eager has zero in-flight children -> stamp round 2 mints #5 for outer_eager!
    let rep2 = engine.stamp_host_effects(resolved, &schema, &mut next_id, &mut visitor, ());
    assert_eq!(rep2.minted.len(), 1);
    assert_eq!(rep2.minted[0].symbol, outer_eff);
    assert_eq!(rep2.minted[0].id, 5);
}

#[test]
fn dag_envelope_hook_free_roundtrip_with_overloads_and_colliding_raw_ids() {
    // Build Engine A and Engine B in intentionally OPPOSITE sort/subsort/op orders and different filler allocations
    // so every raw SortId, SymbolId, KindId error name ([TopA,TopB] vs [TopB,TopA]), and DagId collides!
    fn build_engine(reverse_order: bool) -> (Engine, HashMap<&'static str, SymbolId>, HashMap<&'static str, SortId>) {
        let mut e = Engine::new();
        let mut s = HashMap::new();
        if !reverse_order {
            s.insert("Bot", e.add_sort("Bot"));
            s.insert("TopA", e.add_sort("TopA"));
            s.insert("TopB", e.add_sort("TopB"));
            s.insert("BagA", e.add_sort("BagA"));
            s.insert("BagB", e.add_sort("BagB"));
            s.insert("Str", e.add_sort("Str"));
            s.insert("Qid", e.add_sort("Qid"));
            s.insert("Flt", e.add_sort("Flt"));
            s.insert("Smt", e.add_sort("Smt"));
            e.add_subsort(s["Bot"], s["TopA"]);
            e.add_subsort(s["Bot"], s["TopB"]);
        } else {
            // Reversed order + extra filler sorts so SortIds differ AND error sort is "[TopB,TopA]"!
            e.add_sort("Filler1");
            e.add_sort("Filler2");
            s.insert("Smt", e.add_sort("Smt"));
            s.insert("Flt", e.add_sort("Flt"));
            s.insert("Qid", e.add_sort("Qid"));
            s.insert("Str", e.add_sort("Str"));
            s.insert("BagB", e.add_sort("BagB"));
            s.insert("BagA", e.add_sort("BagA"));
            s.insert("TopB", e.add_sort("TopB"));
            s.insert("TopA", e.add_sort("TopA"));
            s.insert("Bot", e.add_sort("Bot"));
            e.add_subsort(s["Bot"], s["TopB"]);
            e.add_subsort(s["Bot"], s["TopA"]);
        }
        e.close_sorts();

        let mut ops = HashMap::new();
        if !reverse_order {
            ops.insert("none_a", e.add_op("none", vec![], s["BagA"]));
            ops.insert("none_b", e.add_op("none", vec![], s["BagB"]));
            ops.insert("f_a", e.add_op("f", vec![s["Bot"]], s["TopA"]));
            ops.insert("f_b", e.add_op("f", vec![s["Bot"]], s["TopB"]));
            ops.insert("c_bot", e.add_op("cbot", vec![], s["Bot"]));
            ops.insert("s_a", e.add_op_iter("step", vec![s["TopA"]], s["TopA"]));
            ops.insert("bag_a", e.add_op_ac("bag", vec![s["BagA"], s["BagA"]], s["BagA"], Some(ops["none_a"])));
            ops.insert("pair", e.add_op("pair", vec![s["TopA"], s["BagB"]], s["TopA"]));
            ops.insert("item", e.add_op("item", vec![s["Bot"]], s["BagA"]));
            ops.insert("str", e.add_op("Str", vec![], s["Str"]));
            ops.insert("qid", e.add_op("Qid", vec![], s["Qid"]));
            ops.insert("flt", e.add_op("Flt", vec![], s["Flt"]));
            ops.insert("smt", e.add_op("Smt", vec![], s["Smt"]));
            ops.insert("wrap", e.add_op("wrap", vec![s["Str"], s["Qid"], s["Flt"], s["Smt"]], s["BagB"]));
            let err_top = e.sorts().error_sort(e.sorts().kind_of(s["Bot"]));
            ops.insert("err_op", e.add_op("e_box", vec![err_top, s["BagA"]], s["TopA"]));
            ops.insert("mk_err", e.add_op("mk_err", vec![s["TopA"]], err_top));
        } else {
            // Filler ops + reversed ad-hoc overload registration!
            e.add_op("%spacer1", vec![], s["BagB"]);
            e.add_op("%spacer2", vec![], s["BagA"]);
            let err_top = e.sorts().error_sort(e.sorts().kind_of(s["Bot"]));
            ops.insert("mk_err", e.add_op("mk_err", vec![s["TopA"]], err_top));
            ops.insert("err_op", e.add_op("e_box", vec![err_top, s["BagA"]], s["TopA"]));
            ops.insert("smt", e.add_op("Smt", vec![], s["Smt"]));
            ops.insert("flt", e.add_op("Flt", vec![], s["Flt"]));
            ops.insert("qid", e.add_op("Qid", vec![], s["Qid"]));
            ops.insert("str", e.add_op("Str", vec![], s["Str"]));
            ops.insert("wrap", e.add_op("wrap", vec![s["Str"], s["Qid"], s["Flt"], s["Smt"]], s["BagB"]));
            ops.insert("item", e.add_op("item", vec![s["Bot"]], s["BagA"]));
            ops.insert("none_b", e.add_op("none", vec![], s["BagB"]));
            ops.insert("none_a", e.add_op("none", vec![], s["BagA"]));
            ops.insert("bag_a", e.add_op_ac("bag", vec![s["BagA"], s["BagA"]], s["BagA"], Some(ops["none_a"])));
            ops.insert("pair", e.add_op("pair", vec![s["TopA"], s["BagB"]], s["TopA"]));
            ops.insert("s_a", e.add_op_iter("step", vec![s["TopA"]], s["TopA"]));
            ops.insert("f_b", e.add_op("f", vec![s["Bot"]], s["TopB"]));
            ops.insert("f_a", e.add_op("f", vec![s["Bot"]], s["TopA"]));
            ops.insert("c_bot", e.add_op("cbot", vec![], s["Bot"]));
        }
        e.register_smt_number(ops["smt"], s["Smt"], SmtType::Integer);
        e.try_prepare_identities().unwrap();
        (e, ops, s)
    }

    let (mut ea, ops_a, sorts_a) = build_engine(false);
    let (mut eb, ops_b, _sorts_b) = build_engine(true);
    assert_ne!(ops_a["none_a"], ops_b["none_a"]);
    assert_ne!(sorts_a["TopA"], _sorts_b["TopA"]);

    // Construct a rich DAG in Engine A using ad-hoc overloads across sorts & kinds + error sort + iter + ACU + NA.
    let cbot_a = ea.make_const(ops_a["c_bot"]);
    let f_top_a = ea.make_free(ops_a["f_a"], vec![cbot_a]);
    let s3_a = ea.make_iter(ops_a["s_a"], 3, f_top_a);
    let item_cbot = ea.make_free(ops_a["item"], vec![cbot_a]);
    let none_a = ea.make_const(ops_a["none_a"]);
    let bag_a = ea.make_acu(ops_a["bag_a"], vec![(item_cbot, 2), (none_a, 1)]);
    let err_a = ea.make_free(ops_a["mk_err"], vec![s3_a]);
    let boxed_a = ea.make_free(ops_a["err_op"], vec![err_a, bag_a]);
    let w_str = ea.make_string(ops_a["str"], b"hello");
    let w_qid = ea.make_qid(ops_a["qid"], "sym");
    let w_flt = ea.make_float(ops_a["flt"], 3.5);
    let w_smt = ea.make_smt_number(
        ops_a["smt"],
        SmtNumber::parse("99", SmtType::Integer).unwrap(),
    );
    let wrapped_a = ea.make_free(ops_a["wrap"], vec![w_str, w_qid, w_flt, w_smt]);
    let root_a = ea.make_free(ops_a["pair"], vec![boxed_a, wrapped_a]);
    let root_a2 = ea.make_const(ops_a["none_b"]);

    // Note: neither engine has any META-LEVEL MetaHooks!
    let env_ab = DagEnvelope::capture(&ea, &[root_a, root_a2]).expect("hook-free capture");
    // Allocate a throwaway dummy node in Engine B so DagIds collide too.
    let _dummy_b = eb.make_const(ops_b["c_bot"]);
    let (roots_b, _gb) = env_ab.rebuild(&mut eb).expect("rebuild in B");
    assert_eq!(eb.node(roots_b[1]).symbol(), ops_b["none_b"]);

    // Round-trip back from Engine B -> Engine A and verify deep structural equality!
    let env_ba = DagEnvelope::capture(&eb, &roots_b).expect("capture from B");
    let (roots_a_rt, _ga) = env_ba.rebuild(&mut ea).expect("rebuild back in A");
    assert!(ea.deep_equal(root_a, roots_a_rt[0]));
    assert!(ea.deep_equal(root_a2, roots_a_rt[1]));

    // Verify NodeTerm::Var is rejected cleanly.
    let var_dag = ea.make_var(sorts_a["Bot"], 0, 0);
    assert_eq!(
        DagEnvelope::capture(&ea, &[var_dag]).unwrap_err(),
        DagEnvelopeError::UnsupportedVariable
    );
}

#[test]
fn step_budget_aborts_reduce_conditions_search_and_ltl_with_clean_rollback() {
    // 1. Equational infinite loop & cooperative cancellation.
    let mut e = Engine::new();
    let s = e.add_sort("S");
    let b = e.add_sort("Bool");
    e.close_sorts();

    let loop_c = e.add_op("loop", vec![], s);
    let cond_c = e.add_op("cond_loop", vec![], s);
    let tr_c = e.add_op("true", vec![], b);
    let fl_c = e.add_op("false", vec![], b);
    e.add_equation(Equation {
        lhs: Term::op(loop_c, vec![]),
        rhs: Term::op(loop_c, vec![]),
        nr_vars: 0,
    });
    e.add_conditional_equation(
        Term::op(cond_c, vec![]),
        Term::op(cond_c, vec![]),
        0,
        vec![ConditionFragment::Equality {
            lhs: Term::op(cond_c, vec![]),
            rhs: Term::op(cond_c, vec![]),
        }],
    );

    let ldag = e.make_const(loop_c);
    e.set_step_budget(Some(StepBudget::new(Some(200))));
    let err = e.try_reduce(ldag).expect_err("infinite eq must exhaust budget");
    assert!(err.is_step_budget_exceeded());
    assert_eq!(e.rewrites(), 0, "SemanticCheckpoint must restore rewrites");

    // Conditional infinite loop aborts cleanly.
    e.set_step_budget(Some(StepBudget::new(Some(100))));
    let cdag = e.make_const(cond_c);
    let cerr = e.try_reduce(cdag).expect_err("infinite ceq must exhaust budget");
    assert!(cerr.is_step_budget_exceeded());
    assert_eq!(e.rewrites(), 0);

    // Cancellation token abort.
    let cancel = Arc::new(AtomicBool::new(true));
    e.set_step_budget(Some(StepBudget::new(None).with_cancel(Arc::clone(&cancel))));
    let cancel_err = e.try_reduce(ldag).expect_err("cancel flag must abort");
    assert!(cancel_err.is_cancelled());
    cancel.store(false, Ordering::Relaxed);

    // 2. Search budget abort on infinite rule cycle `rl s1 => s2`, `rl s2 => s1`, etc. (plus expanding state growth!).
    let mut es = Engine::new();
    let ns = es.add_sort("Nat");
    let bool_s = es.add_sort("Bool");
    let state_s = es.add_sort("State");
    let prop_s = es.add_sort("Prop");
    let form_s = es.add_sort("Formula");
    let trans_s = es.add_sort("Trans");
    let tlist_s = es.add_sort("TransList");
    let mc_s = es.add_sort("McResult");
    es.close_sorts();

    let z = es.add_op("0", vec![], ns);
    let sn = es.add_op_iter("s_", vec![ns], ns);
    let st = es.add_op("st", vec![ns], state_s);
    let target = es.add_op("never_hit", vec![], state_s);
    es.register_succ_zero(sn, z);
    // Expanding rule `st(N) => st(s(N))` generates infinitely many states!
    es.add_rule(
        Term::op(st, vec![Term::var(0, ns)]),
        Term::op(st, vec![Term::op(sn, vec![Term::var(0, ns)])]),
        1,
    );

    let es_z = es.make_const(z);
    let init = es.make_free(st, vec![es_z]);
    let _g = es.root(init);
    let mut search = es.search(init, Term::op(target, vec![]), 0, vec![], Arrow::Star, None);
    es.set_step_budget(Some(StepBudget::new(Some(150))));
    let serr = search
        .try_next_solution(&mut es)
        .expect_err("infinite search must exhaust step budget");
    assert!(serr.is_step_budget_exceeded());
    assert_eq!(es.rewrites(), 0, "search fault rolls back SemanticCheckpoint");
    // Repeat call replays terminal search fault.
    assert!(search.try_next_solution(&mut es).is_err());

    // 3. LTL model checker StepBudget exhaustion + SemanticCheckpoint rollback!
    let true_sym = es.add_op("true", vec![], bool_s);
    let _false_sym = es.add_op("false", vec![], bool_s);
    let sat_sym = es.add_op("_|=_", vec![state_s, prop_s], bool_s);
    let qid_sym = es.add_op("Qid", vec![], prop_s);
    let unlab_sym = es.add_op("unlabeled", vec![], tlist_s);
    let dead_sym = es.add_op("deadlock", vec![], tlist_s);
    let trans_sym = es.add_op("{_,_}", vec![state_s, tlist_s], trans_s);
    let nil_tl_sym = es.add_op("nil", vec![], tlist_s);
    let list_tl_sym = es.add_op_au("__", vec![tlist_s, tlist_s], tlist_s, Some(nil_tl_sym));
    let cex_sym = es.add_op("cex", vec![tlist_s, tlist_s], mc_s);
    let f_true = es.add_op("True", vec![], form_s);
    let f_false = es.add_op("False", vec![], form_s);
    let f_not = es.add_op("~_", vec![form_s], form_s);
    let f_next = es.add_op("O_", vec![form_s], form_s);
    let f_and = es.add_op("_/\\_", vec![form_s, form_s], form_s);
    let f_or = es.add_op("_\\/_", vec![form_s, form_s], form_s);
    let f_until = es.add_op("_U_", vec![form_s, form_s], form_s);
    let f_release = es.add_op("_R_", vec![form_s, form_s], form_s);
    let box_p = es.add_op("[]_", vec![form_s], form_s);
    let mc_op = es.add_op("modelCheck", vec![state_s, form_s], mc_s);

    // `[] f = False R f`
    es.add_equation(Equation {
        lhs: Term::op(box_p, vec![Term::var(0, form_s)]),
        rhs: Term::op(f_release, vec![Term::op(f_false, vec![]), Term::var(0, form_s)]),
        nr_vars: 1,
    });
    // Every `st(N) |= p` is true so `[] p` keeps searching infinite states!
    let p_atom = es.add_op("p_ok", vec![], prop_s);
    es.add_equation(Equation {
        lhs: Term::op(sat_sym, vec![Term::var(0, state_s), Term::op(p_atom, vec![])]),
        rhs: Term::op(true_sym, vec![]),
        nr_vars: 1,
    });
    let mc_hooks = ModelCheckerHooks {
        temporal: TemporalHooks {
            true_symbol: f_true,
            false_symbol: f_false,
            not_symbol: f_not,
            next_symbol: f_next,
            and_symbol: f_and,
            or_symbol: f_or,
            until_symbol: f_until,
            release_symbol: f_release,
        },
        satisfies_symbol: sat_sym,
        qid_symbol: qid_sym,
        unlabeled_symbol: unlab_sym,
        deadlock_symbol: dead_sym,
        transition_symbol: trans_sym,
        transition_list_symbol: list_tl_sym,
        nil_transition_list_symbol: nil_tl_sym,
        counterexample_symbol: cex_sym,
        true_term: true_sym,
    };
    es.set_special(
        mc_op,
        SpecialOp::ModelCheck {
            hooks: Rc::new(mc_hooks),
        },
    );
    let _ = (b, tr_c, fl_c, f_next, f_and, f_or, f_until);

    let p_const = es.make_const(p_atom);
    let prop_term = es.make_free(box_p, vec![p_const]);
    let mc_call = es.make_free(mc_op, vec![init, prop_term]);
    es.set_step_budget(Some(StepBudget::new(Some(120))));
    let mc_err = es
        .try_reduce(mc_call)
        .expect_err("infinite state graph modelCheck must exhaust step budget");
    assert!(mc_err.is_step_budget_exceeded());
    assert_eq!(es.rewrites(), 0, "LTL budget abort restores SemanticCheckpoint");
}

#[test]
fn search_verdict_distinguishes_proven_from_bounded_depth_and_state_cap() {
    let mut e = Engine::new();
    let s = e.add_sort("S");
    e.close_sorts();

    let a = e.add_op("a", vec![], s);
    let b = e.add_op("b", vec![], s);
    let c = e.add_op("c", vec![], s);
    let target = e.add_op("target", vec![], s);

    // Chain: a -> b -> c -> a (finite 3-state cycle, no `target`)
    e.add_rule(Term::op(a, vec![]), Term::op(b, vec![]), 0);
    e.add_rule(Term::op(b, vec![]), Term::op(c, vec![]), 0);
    e.add_rule(Term::op(c, vec![]), Term::op(a, vec![]), 0);

    let start = e.make_const(a);
    let _g = e.root(start);

    // 1. Exhausted finite graph -> Proven!
    let mut s_proven = e.search(start, Term::op(target, vec![]), 0, vec![], Arrow::Star, None);
    assert!(s_proven.next_solution(&mut e).is_none());
    assert_eq!(s_proven.verdict(), SearchVerdict::Proven);
    assert!(!s_proven.depth_pruned());
    assert!(!s_proven.state_cap_pruned());

    // 2. Arrow::One with `max_depth: None` stops at depth 1 legitimately -> Proven (not depth_pruned)!
    let mut s_one = e.search(start, Term::op(target, vec![]), 0, vec![], Arrow::One, None);
    assert!(s_one.next_solution(&mut e).is_none());
    assert_eq!(s_one.verdict(), SearchVerdict::Proven);
    assert!(!s_one.depth_pruned());

    // 3. Depth bound `max_depth: Some(1)` on `=>*` truncates -> BoundedOk { depth_pruned: true, ... }!
    let mut s_depth = e.search(start, Term::op(target, vec![]), 0, vec![], Arrow::Star, Some(1));
    assert!(s_depth.next_solution(&mut e).is_none());
    assert!(s_depth.depth_pruned());
    assert!(!s_depth.state_cap_pruned());
    assert_eq!(
        s_depth.verdict(),
        SearchVerdict::BoundedOk {
            depth_pruned: true,
            state_cap_pruned: false,
        }
    );

    // 4. `max_states: Some(1)` with `Arrow::Bang` (`=>!`) on state `a` (which HAS successor `b`!):
    // MUST NOT falsely treat `a` as a normal form, and MUST report BoundedOk { state_cap_pruned: true }!
    let mut s_cap_bang =
        e.search_with_bounds(start, Term::op(a, vec![]), 0, vec![], Arrow::Bang, None, Some(1));
    assert!(
        s_cap_bang.next_solution(&mut e).is_none(),
        "truncated state cap at transition 0 must NOT trigger test_normal_form on non-terminal state"
    );
    assert_eq!(
        s_cap_bang.verdict(),
        SearchVerdict::BoundedOk {
            depth_pruned: false,
            state_cap_pruned: true,
        }
    );

    // 5. Found solution -> Counterexample!
    let mut s_hit = e.search(start, Term::op(c, vec![]), 0, vec![], Arrow::Star, None);
    assert!(s_hit.next_solution(&mut e).is_some());
    assert_eq!(s_hit.verdict(), SearchVerdict::Counterexample);
}
