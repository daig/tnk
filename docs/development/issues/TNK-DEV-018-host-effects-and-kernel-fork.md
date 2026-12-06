# TNK-DEV-018 — Transition-level host effects, shared-signature forking, and kernel budgets

**Status:** Closed — implemented on 2026-12-06
**Type:** Kernel embedding and public extension API
**Current contract:** [`docs/manual.md` §3.2, §10, §15.1, §16.1.2, §21, §22, Appendix G.4, and Appendix I](../../manual.md#1612-transition-level-host-effects)

## Purpose

Embedders coordinating external, asynchronous, or nondeterministic work above `tnk-core` need four domain-agnostic kernel capabilities that `StrictReducer` (`TNK-DEV-017`) intentionally forbids:

1. **Transition-level host-effect declarations (`HostEffectSymbol`)** that validate arity and capability registration at build time, remain equationally inert during `reduce`, and support unfrozen spine inspection, ticket stamping, and substitution without string-matching symbol names or leaking Tokio/I/O into `tnk`.
2. **Zero-copy shared-signature forking (`Rc<Signature>` + `Rc` `CompiledGrammar`)** so scratch verification engines and isolated child scopes can fork an empty `Runtime` from a compiled `Engine` or `LoadedModule` in tens of nanoseconds without recompiling signatures or grammars.
3. **Cooperative kernel budgets (`StepBudget` and `SearchVerdict`)** so bounded equational reduction, condition solving, rule rewriting, BFS `Search`, and LTL `ModelChecker` runs can enforce step caps, `AtomicBool` cancellation, and state-space caps with atomic `SemanticCheckpoint` rollback and explicit truncation verdicts.
4. **Hook-free ground DAG transport (`DagEnvelope`)** so ground DAGs can move between independent `Engine` instances sharing compatible surface declarations without requiring `META-LEVEL` hooks.

## Shipped behavior

### 1. `Rc<Signature>` and `LoadedModule` forking

- `Engine` separates immutable compiled signature/rewrite tables (`Rc<Signature>`) from per-instance mutable execution state (`Runtime`: DAG arena, normal-form cache invalidation epoch, variable-rank tables, rewrite counters, rule cursors, and optional `StepBudget`).
- Post-build signature mutation hazards are eliminated: normal-form invalidation lives in `Runtime`, module build completion calls `Engine::prepare_var_symbols()` (with `SymbolClass::SortVariable` excluded from user operator resolution), and compound ACU/AU/CUI identity DAGs materialize lazily in child runtimes via `ensure_identity_loaded` (or eagerly via `try_fork_runtime`).
- `CompiledGrammar` wraps its immutable tables in `Rc` with copy-on-write mutation, enabling cheap `LoadedModule::clone()` and zero-copy child creation via `LoadedModule::{fork_engine, try_fork_engine, parse_command_term, build_command_dag_into, print_raw_with_engine, print_pretty_with_engine}`.

### 2. Cooperative `StepBudget`, `FaultKind`, and `SearchVerdict`

- `StepBudget` configures an optional `max_steps: Option<u64>`, an optional `Arc<AtomicBool>` cancellation flag, and an optional `max_states: Option<usize>` cap for LTL model checking.
- `Runtime::reduce` amortizes budget checks with a local stride (`BUDGET_STRIDE = 64`) so unbudgeted Peano reduction retains baseline throughput, while condition solving, `Rewriting::run_rule_fair`, `Search::step`, and `ltl::model_check` check the active budget at safe points and roll back via `SemanticCheckpoint` + `StateGraphCheckpoint` on `FaultKind::{StepBudgetExceeded, Cancelled, StateLimitExceeded}`.
- `Search` adds `max_states: Option<usize>`, `depth_pruned()`, `state_cap_pruned()`, and `SearchVerdict::{Proven, BoundedOk { depth_pruned, state_cap_pruned }, Counterexample, Incomplete}` (`Engine::{search_with_bounds, try_search_with_bounds}`). Under `=>!`, states whose outgoing transitions were truncated by `max_states` are never misclassified as terminal normal forms. Under LTL `modelCheck`, hitting `max_states` raises `FaultKind::StateLimitExceeded` rather than synthesizing a false deadlock self-loop.

### 3. `HostEffectSymbol` and unfrozen ticket spine

- `HostEffectCatalog` registers canonical dotted lowercase keys (`HostEffectKey`) with fixed-arity `HostEffectDescriptor`s. Source binds operators via `special (id-hook HostEffectSymbol (KEY))`.
- Missing capabilities, duplicate bindings, arity mismatches, `[ctor]`, `[poly]`, non-free root theories, supporting hooks, and inconsistent overload profiles fail module construction atomically. Catalogs propagate across module sums, renamings, views, `MetaDescent`, and `SessionBuilder::host_effects` child interpreters.
- `Engine::{stamp_host_effects, substitute_tickets, live_tickets, decode_ticket}` traverse only unfrozen argument positions across all five DAG representations (`Free`, `ACU`, `AU`, `CUI`, `Iter`), de-aliasing CSE-shared and ACU-multiplicity-shared effect redexes into distinct tickets, deferring outer effect calls whose unfrozen arguments still hold tickets, memoizing pure ticket-free subgraphs in $O(|G|)$ time, and preserving `reduced_epoch` on untouched sibling subtrees.

### 4. Hook-free `DagEnvelope`

- `tnk_core::external::DagEnvelope::{capture, rebuild}` serializes ground DAGs (rejecting `NodeTerm::Var` with `DagEnvelopeError::UnsupportedVariable`) using topological deduplication and reconstructs them in any target `Engine` with matching surface sort/operator declarations by resolving overloaded operators bottom-up from rebuilt child sorts.

## Constraints and non-goals

- Zero domain-specific workflow, scheduler, executor, Tokio, channel, or OS I/O code enters `tnk-core`, `tnk-frontend`, `tnk-modules`, or `tnk-session`; every Engine remains `!Send` and synchronous.
- `Session::eval` remains unchanged (`TNK-DEV-002` Phase I-C concurrent worker/Session integration remains a separate unselected item).

## Verification evidence

- Unit and integration suites in `crates/tnk-core/tests/kernel_evolutions.rs`, `crates/tnk-modules/tests/host_effects_and_fork.rs`, and `crates/tnk-session/tests/host_effects.rs`.
- Full workspace release tests (`--workspace` and `--workspace --no-default-features`), clippy (`--workspace --all-targets`), and retained conformance gates pass with zero warnings.
