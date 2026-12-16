use std::rc::Rc;
use tnk_core::dag::DagId;
use tnk_core::effect::{
    EffectDecision, HostEffectBindingError, HostEffectCatalog, HostEffectDescriptor, HostEffectId,
    HostEffectKey, HostEffectVisitor, StepBudget, TicketIdCodec, TicketSchema,
};
use tnk_core::engine::Engine;
use tnk_core::external::DagEnvelope;
use tnk_core::host::HostFunctionCatalog;
use tnk_core::symbol::SymbolId;
use tnk_frontend::lex::tokenize;
use tnk_frontend::load::{LoadedModule, load_source_with_host_catalogs};
use tnk_modules::db::ModuleDb;
use tnk_modules::load::load_program_with_host_catalogs;
use tnk_modules::meta::{MetaDescent, MetaState};
use tnk_modules::view::ViewDb;

const MINI_PRELUDE: &str = r#"
fmod BOOL is
  sort Bool .
  op true : -> Bool [ctor special (id-hook SystemTrue)] .
  op false : -> Bool [ctor special (id-hook SystemFalse)] .
endfm

fmod NAT is
  sorts Zero NzNat Nat .
  subsorts Zero NzNat < Nat .
  op 0 : -> Zero [ctor] .
  op s_ : Nat -> NzNat [ctor iter special (id-hook SuccSymbol term-hook zeroTerm (0))] .
  op _+_ : Nat Nat -> Nat [assoc comm id: 0 special (id-hook ACU_NumberOpSymbol (+) op-hook succSymbol (s_ : Nat ~> NzNat))] .
endfm

fmod STRING is
  sort String .
  op <Strings> : -> String [ctor special (id-hook StringSymbol)] .
endfm
"#;

fn harness_source() -> String {
    format!(
        r#"{MINI_PRELUDE}
fmod TASK-KERNEL is
  protecting NAT .
  protecting BOOL .
  protecting STRING .

  sort EffectCall .
  sort Outcome .
  sort OutcomePair .
  sort ToolMask .

  op ok : Nat -> Outcome [ctor] .
  op err : String -> Outcome [ctor] .
  op pair : Outcome Outcome -> OutcomePair [ctor] .

  op <ticket_,_> : Nat Outcome -> Outcome [ctor frozen (1 2)] .
  op joinAll : Outcome Outcome -> Outcome .
  op raceFirst : Outcome Outcome -> Outcome .
  op bindLet : Outcome Outcome Outcome -> Outcome [frozen (3)] .
  op slotX : -> Outcome .

  op maskAll : -> ToolMask [ctor] .
  op maskReadOnly : -> ToolMask [ctor] .
  op withMask : ToolMask Outcome -> Outcome .
  op atomicBlock : Outcome -> Outcome .
  op deniedEffect : String -> Outcome [ctor] .

  op sampleOp : String -> Outcome
    [special (id-hook HostEffectSymbol (io.sample))] .
  op writeOp : String -> Outcome
    [special (id-hook HostEffectSymbol (io.write))] .

  op fib : Nat -> Nat .
  var N : Nat .
  eq fib(0) = 0 .
  eq fib(1) = 1 .
  eq fib(s s N) = fib(s N) + fib(N) .

  vars R1 R2 V : Outcome .
  eq raceFirst(ok(N), R2) = ok(N) .
  eq bindLet(slotX, V, joinAll(slotX, slotX)) = joinAll(V, V) .
endfm

fmod TASK-OVERLAY is
  including TASK-KERNEL .
  op stepOne : -> Outcome .
  eq stepOne = joinAll(sampleOp("p"), sampleOp("p")) .

  op seqNext : Outcome -> Outcome .
  var N : Nat .
  eq seqNext(ok(N)) = sampleOp("after") .
endfm
"#
    )
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct ScopeMask {
    mask: u64,
    atomic: bool,
}

struct ScopeVisitor {
    sample_id: HostEffectId,
    write_id: HostEffectId,
    with_mask: SymbolId,
    atomic_sym: SymbolId,
    mask_all: SymbolId,
    mask_ro: SymbolId,
    denied: SymbolId,
    str_sym: SymbolId,
}

impl HostEffectVisitor for ScopeVisitor {
    type Scope = ScopeMask;

    fn enter_scope(
        &mut self,
        engine: &Engine,
        node: DagId,
        symbol: SymbolId,
        current: Self::Scope,
    ) -> Self::Scope {
        if symbol == self.atomic_sym {
            return ScopeMask {
                mask: current.mask,
                atomic: true,
            };
        }
        if symbol == self.with_mask {
            let mask_arg = engine.node(node).children().next().expect("mask arg");
            let sym = engine.node(mask_arg).symbol();
            let sub_mask = if sym == self.mask_all {
                u64::MAX
            } else if sym == self.mask_ro {
                1u64 << self.sample_id.index()
            } else {
                0
            };
            return ScopeMask {
                mask: current.mask & sub_mask,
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
        let bit = 1u64 << effect_id.index();
        let banned = scope.atomic || (scope.mask & bit) == 0;
        let _ = self.write_id;
        if banned {
            let msg = engine.make_string(self.str_sym, key.as_str().as_bytes());
            EffectDecision::Replace(engine.make_free(self.denied, vec![msg]))
        } else {
            EffectDecision::Stamp
        }
    }
}

fn make_catalog() -> (HostEffectCatalog, HostEffectId, HostEffectId) {
    let mut builder = HostEffectCatalog::builder();
    let sample_id = builder
        .insert("io.sample", HostEffectDescriptor::new(1))
        .unwrap();
    let write_id = builder
        .insert("io.write", HostEffectDescriptor::new(1))
        .unwrap();
    (builder.build(), sample_id, write_id)
}

#[test]
fn shared_loaded_module_forks_100_children_and_stamps_scoped_effects() {
    let (effects, sample_id, write_id) = make_catalog();
    let src = harness_source();
    let mut program =
        load_program_with_host_catalogs(&src, &HostFunctionCatalog::default(), &effects)
            .expect("program loads cleanly");

    let overlay_idx = program.module_index["TASK-OVERLAY"];
    let shared_overlay: Rc<LoadedModule> = Rc::new(program.modules.swap_remove(overlay_idx));

    let sym = |name: &str, arity: usize| shared_overlay.built.ops[&(name.to_string(), arity)];
    let nat_zero = shared_overlay.built.nat_zero.unwrap();
    let nat_succ = shared_overlay.built.nat_succ.unwrap();
    let ticket_op = sym("<ticket_,_>", 2);
    let schema = TicketSchema::new(
        ticket_op,
        TicketIdCodec::Nat {
            zero: nat_zero,
            succ: nat_succ,
        },
    );

    let mut visitor = ScopeVisitor {
        sample_id,
        write_id,
        with_mask: sym("withMask", 2),
        atomic_sym: sym("atomicBlock", 1),
        mask_all: sym("maskAll", 0),
        mask_ro: sym("maskReadOnly", 0),
        denied: sym("deniedEffect", 1),
        str_sym: shared_overlay.built.string_sym.unwrap(),
    };

    let toks_scoped = tokenize(
        "withMask(maskReadOnly, joinAll(stepOne, writeOp(\"f\")))",
        &mut program.interner,
    );
    let toks_step = tokenize("stepOne", &mut program.interner);
    let parsed_step = shared_overlay
        .parse_command_term(&program.interner, &toks_step)
        .expect("parse stepOne");
    let parsed_scoped = shared_overlay
        .parse_command_term(&program.interner, &toks_scoped)
        .expect("parse scoped");

    for idx in 0..100 {
        let mut child = shared_overlay.fork_engine();
        let dag = shared_overlay
            .build_command_dag_into(&mut child, &program.interner, &parsed_step)
            .unwrap();
        let reduced = child.try_reduce(dag).unwrap();
        let mut next_ticket = (idx as u64) * 10 + 1;
        let rep = child.stamp_host_effects(
            reduced,
            &schema,
            &mut next_ticket,
            &mut visitor,
            ScopeMask {
                mask: u64::MAX,
                atomic: false,
            },
        );
        assert_eq!(rep.minted.len(), 2);
        let live = child.live_tickets(rep.root, &schema);
        assert_eq!(live.len(), 2);

        let scoped_dag = shared_overlay
            .build_command_dag_into(&mut child, &program.interner, &parsed_scoped)
            .unwrap();
        let scoped_reduced = child.try_reduce(scoped_dag).unwrap();
        let scoped_rep = child.stamp_host_effects(
            scoped_reduced,
            &schema,
            &mut next_ticket,
            &mut visitor,
            ScopeMask {
                mask: u64::MAX,
                atomic: false,
            },
        );
        let rendered =
            shared_overlay.print_raw_with_engine(&child, &program.interner, scoped_rep.root);
        let pretty = shared_overlay.print_pretty_with_engine(
            &child,
            &program.interner,
            scoped_rep.root,
            false,
        );
        assert!(
            rendered.contains("deniedEffect(\"io.write\")"),
            "disallowed writeOp must rewrite inline to deniedEffect: {rendered}"
        );
        assert!(
            pretty.contains("deniedEffect(\"io.write\")"),
            "pretty output must match child DAG: {pretty}"
        );
    }
}

#[test]
fn host_effect_rejects_missing_ctor_poly_and_survives_renaming() {
    let (effects, _sample_id, _write_id) = make_catalog();

    // Missing capability fails atomically at build time.
    assert!(
        load_source_with_host_catalogs(
            r#"
            fmod BAD-MISSING is
              sort String S .
              op <Strings> : -> String [ctor special (id-hook StringSymbol)] .
              op go : String -> S [special (id-hook HostEffectSymbol (missing.cap))] .
            endfm
            "#,
            &HostFunctionCatalog::default(),
            &effects,
        )
        .is_err()
    );

    // `[ctor]` on HostEffectSymbol is rejected at build time and at kernel bind time.
    let ctor_err = load_source_with_host_catalogs(
        r#"
        fmod BAD-CTOR is
          sort String S .
          op <Strings> : -> String [ctor special (id-hook StringSymbol)] .
          op go : String -> S [ctor special (id-hook HostEffectSymbol (io.sample))] .
        endfm
        "#,
        &HostFunctionCatalog::default(),
        &effects,
    )
    .err()
    .expect("ctor HostEffectSymbol must be rejected");
    assert!(
        ctor_err.contains("cannot be declared as a constructor (`ctor`)"),
        "{ctor_err}"
    );

    let mut raw_engine = Engine::with_host_effects(effects.clone());
    let s = raw_engine.add_sort("S");
    raw_engine.close_sorts();
    let ctor_op = raw_engine.add_op("go", vec![s], s);
    raw_engine.set_ctor(ctor_op);
    assert!(matches!(
        raw_engine.bind_host_effect(ctor_op, "io.sample"),
        Err(HostEffectBindingError::InvalidOperator(msg))
            if msg.contains("cannot be declared as a constructor (`ctor`)")
    ));

    // `[poly]` on HostEffectSymbol is rejected at build time.
    let poly_err = load_source_with_host_catalogs(
        r#"
        fmod BAD-POLY is
          sort S .
          op go : Universal -> S [poly (1) special (id-hook HostEffectSymbol (io.sample))] .
        endfm
        "#,
        &HostFunctionCatalog::default(),
        &effects,
    )
    .err()
    .expect("poly HostEffectSymbol must be rejected");
    assert!(
        poly_err.contains("cannot use a polymorphic declaration"),
        "{poly_err}"
    );

    // Renaming via `tnk-modules` preserves `HostEffectSymbol` attachment.
    let renamed_src = r#"
    fmod BASE-EFF is
      sort String R .
      op <Strings> : -> String [ctor special (id-hook StringSymbol)] .
      op call : String -> R [special (id-hook HostEffectSymbol (io.sample))] .
      op wrap : R -> R .
    endfm

    fmod RENAMED-EFF is
      protecting (BASE-EFF * (op call to invoke, op wrap to box)) .
      op entry : -> R .
      eq entry = box(invoke("hi")) .
    endfm
    "#;
    let prog = load_program_with_host_catalogs(
        renamed_src,
        &HostFunctionCatalog::default(),
        &effects,
    )
    .expect("renamed HostEffectSymbol loads");
    let lm = &prog.modules[prog.module_index["RENAMED-EFF"]];
    let invoke = lm.built.ops[&("invoke".to_string(), 1)];
    assert!(lm.built.engine.symbol(invoke).host_effect_binding().is_some());

    let db = ModuleDb::new();
    let views = ViewDb::new();
    let mut state = MetaState::default();
    let mut interner = prog.interner;
    let _meta = MetaDescent::new(&mut interner, &db, &views, &mut state)
        .with_host_catalogs(HostFunctionCatalog::default(), effects);
}

#[test]
fn surface_dag_envelope_roundtrip_across_differently_ordered_modules() {
    let (effects, _s, _w) = make_catalog();
    let src_a = format!(
        r#"{MINI_PRELUDE}
    fmod MOD-A is
      protecting NAT .
      protecting STRING .
      sort Alpha Beta .
      op box : Nat -> Alpha [ctor] .
      op box : Nat -> Beta [ctor] .
      op combine : Alpha Beta -> Alpha [ctor] .
      op call : String -> Beta [special (id-hook HostEffectSymbol (io.sample))] .
    endfm
    "#
    );
    let src_b = r#"
    fmod STRING-B is
      sort String .
      op <Strings> : -> String [ctor special (id-hook StringSymbol)] .
    endfm
    fmod NAT-B is
      sorts Zero NzNat Nat .
      subsorts Zero NzNat < Nat .
      op 0 : -> Zero [ctor] .
      op s_ : Nat -> NzNat [ctor iter special (id-hook SuccSymbol term-hook zeroTerm (0))] .
      op _+_ : Nat Nat -> Nat [assoc comm id: 0 special (id-hook ACU_NumberOpSymbol (+) op-hook succSymbol (s_ : Nat ~> NzNat))] .
    endfm
    fmod MOD-B is
      protecting STRING-B .
      protecting NAT-B .
      sort Filler Beta Alpha .
      op fillerOp : Filler -> Filler [ctor] .
      op box : Nat -> Beta [ctor] .
      op box : Nat -> Alpha [ctor] .
      op call : String -> Beta [special (id-hook HostEffectSymbol (io.sample))] .
      op combine : Alpha Beta -> Alpha [ctor] .
    endfm
    "#;
    let mut pa =
        load_program_with_host_catalogs(&src_a, &HostFunctionCatalog::default(), &effects).unwrap();
    let pb =
        load_program_with_host_catalogs(src_b, &HostFunctionCatalog::default(), &effects).unwrap();

    let mod_a = &pa.modules[pa.module_index["MOD-A"]];
    let mod_b = &pb.modules[pb.module_index["MOD-B"]];
    let tok_a = tokenize("combine(box(5), call(\"hi\"))", &mut pa.interner);
    let parsed_a = mod_a.parse_command_term(&pa.interner, &tok_a).unwrap();
    let mut eng_a = mod_a.fork_engine();
    let mut eng_b = mod_b.fork_engine();

    let dag_a = mod_a
        .build_command_dag_into(&mut eng_a, &pa.interner, &parsed_a)
        .unwrap();
    let envelope = DagEnvelope::capture(&eng_a, &[dag_a]).expect("hook-free surface capture");

    let (roots_b, _gb) = envelope
        .rebuild(&mut eng_b)
        .expect("rebuild into reversed-order module B without META-LEVEL");
    let rendered_b = mod_b.print_raw_with_engine(&eng_b, &pb.interner, roots_b[0]);
    assert_eq!(rendered_b, "combine(box(5), call(\"hi\"))");
}

fn ltl_source() -> String {
    format!(
        r#"{MINI_PRELUDE}
    fmod QID is
      sort Qid .
      op <Qids> : -> Qid [special (id-hook QuotedIdentifierSymbol)] .
    endfm
    fmod LTL-MIN is
      protecting BOOL .
      sorts State Prop Formula .
      subsort Prop < Formula .
      op True : -> Formula [ctor] .
      op False : -> Formula [ctor] .
      op ~_ : Formula -> Formula [ctor] .
      op O_ : Formula -> Formula [ctor] .
      op _/\_ : Formula Formula -> Formula [ctor comm assoc] .
      op _\/_ : Formula Formula -> Formula [ctor comm assoc] .
      op _U_ : Formula Formula -> Formula [ctor] .
      op _R_ : Formula Formula -> Formula [ctor] .
      op []_ : Formula -> Formula [prec 53] .
      op <>_ : Formula -> Formula [prec 53] .
      var F G : Formula .
      eq [] F = False R F .
      eq <> F = True U F .
      eq ~ True = False .
      eq ~ False = True .
      eq ~ (F R G) = (~ F) U (~ G) .
      eq ~ (F U G) = (~ F) R (~ G) .
      eq ~ (O F) = O (~ F) .
      eq ~ (~ F) = F .
      eq ~ (F /\ G) = (~ F) \/ (~ G) .
      eq ~ (F \/ G) = (~ F) /\ (~ G) .
    endfm
    mod MODEL-CHECKER-MIN is
      protecting LTL-MIN .
      protecting QID .
      sorts RuleName Transition TransitionList ModelCheckResult .
      subsorts Qid < RuleName .
      subsort Transition < TransitionList .
      subsort Bool < ModelCheckResult .
      op _|=_ : State Prop -> Bool [frozen] .
      op unlabeled : -> RuleName [ctor] .
      op deadlock : -> RuleName [ctor] .
      op {{_,_}} : State RuleName -> Transition [ctor] .
      op nil : -> TransitionList [ctor] .
      op __ : TransitionList TransitionList -> TransitionList [ctor assoc id: nil] .
      op counterexample : TransitionList TransitionList -> ModelCheckResult [ctor] .
      op modelCheck : State Formula ~> ModelCheckResult
        [special (
          id-hook ModelCheckerSymbol
          op-hook trueSymbol (True : ~> Formula)
          op-hook falseSymbol (False : ~> Formula)
          op-hook notSymbol (~_ : Formula ~> Formula)
          op-hook nextSymbol (O_ : Formula ~> Formula)
          op-hook andSymbol (_/\_ : Formula Formula ~> Formula)
          op-hook orSymbol (_\/_ : Formula Formula ~> Formula)
          op-hook untilSymbol (_U_ : Formula Formula ~> Formula)
          op-hook releaseSymbol (_R_ : Formula Formula ~> Formula)
          op-hook satisfiesSymbol (_|=_ : State Prop ~> Bool)
          op-hook qidSymbol (<Qids> : ~> Qid)
          op-hook unlabeledSymbol (unlabeled : ~> RuleName)
          op-hook deadlockSymbol (deadlock : ~> RuleName)
          op-hook transitionSymbol ({{_,_}} : State RuleName ~> Transition)
          op-hook nilTransitionListSymbol (nil : ~> TransitionList)
          op-hook transitionListSymbol (__ : TransitionList TransitionList ~> TransitionList)
          op-hook counterexampleSymbol (counterexample : TransitionList TransitionList ~> ModelCheckResult)
          term-hook trueTerm (true))] .
    endm
    mod INF-SYS is
      protecting MODEL-CHECKER-MIN .
      protecting NAT .
      op st : Nat -> State [ctor] .
      ops safe reachedGoal : -> Prop .
      var N : Nat .
      eq st(N) |= safe = true .
      eq st(N) |= reachedGoal = false .
      rl [step] : st(N) => st(s N) .
    endm
    "#
    )
}

#[test]
fn ltl_surface_module_aborts_on_step_budget_and_state_limit_without_spurious_deadlock() {
    let full_src = ltl_source();
    let mut prog = load_program_with_host_catalogs(
        &full_src,
        &HostFunctionCatalog::default(),
        &HostEffectCatalog::default(),
    )
    .expect("inline LTL model-checker module loads");
    let idx = prog.module_index["INF-SYS"];
    let lm = &prog.modules[idx];
    assert!(
        lm.diagnostics.is_empty(),
        "unexpected module diagnostics: {:?}",
        lm.diagnostics
    );

    // 1. StepBudget max_steps aborts cleanly and rolls back rewrite counters.
    let toks_safe = tokenize("modelCheck(st(0), [] safe)", &mut prog.interner);
    let parsed_safe = lm.parse_command_term(&prog.interner, &toks_safe).unwrap();
    let mut child1 = lm.fork_engine();
    let query1 = lm
        .build_command_dag_into(&mut child1, &prog.interner, &parsed_safe)
        .unwrap();
    child1.set_step_budget(Some(StepBudget::new(Some(300))));
    let err1 = child1
        .try_reduce(query1)
        .expect_err("expected StepBudgetExceeded");
    assert!(err1.is_step_budget_exceeded());
    assert_eq!(child1.rewrites(), 0);

    // 2. StepBudget with_max_states(5) on `<> reachedGoal` MUST abort with StateLimitExceeded
    // rather than treating state 4 as a spurious deadlock self-loop counterexample!
    let toks_liveness = tokenize("modelCheck(st(0), <> reachedGoal)", &mut prog.interner);
    let parsed_liveness = lm
        .parse_command_term(&prog.interner, &toks_liveness)
        .unwrap();
    let mut child2 = lm.fork_engine();
    let query2 = lm
        .build_command_dag_into(&mut child2, &prog.interner, &parsed_liveness)
        .unwrap();
    child2.set_step_budget(Some(StepBudget::new(None).with_max_states(5)));
    let err2 = child2
        .try_reduce(query2)
        .expect_err("state cap must abort with StateLimitExceeded, not false deadlock counterexample");
    assert!(err2.is_state_limit_exceeded(), "unexpected fault: {err2}");
    assert_eq!(child2.rewrites(), 0);
}

#[test]
fn model_check_prefers_an_unassumed_prefix_and_cycle_only_when_requested() {
    let source = ltl_source()
        + r#"
    mod WITNESS is
      protecting MODEL-CHECKER-MIN .
      ops a b c d e f : -> State [ctor] .
      rl [assume-short] : a => c .
      rl [start] : a => b .
      rl [continue] : b => c .
      rl [assume-cycle] : c => c .
      rl [real-cycle] : c => c .
      rl [assume-other] : d => e .
      rl [only-loop] : e => e .
      rl [assume-repeat] : f => f .
    endm
    "#;
    let mut program = load_program_with_host_catalogs(
        &source,
        &HostFunctionCatalog::default(),
        &HostEffectCatalog::default(),
    )
    .unwrap();
    let module = &program.modules[program.module_index["WITNESS"]];
    let mut run = |start: &str, prefer: bool| {
        let tokens = tokenize(
            &format!("modelCheck({start}, False)"),
            &mut program.interner,
        );
        let parsed = module
            .parse_command_term(&program.interner, &tokens)
            .unwrap();
        let mut engine = module.fork_engine();
        if prefer {
            engine.set_model_check_assumption(Some(|label| label.starts_with("assume-")));
        }
        let dag = module
            .build_command_dag_into(&mut engine, &program.interner, &parsed)
            .unwrap();
        let result = engine.try_reduce(dag).unwrap();
        module.print_raw_with_engine(&engine, &program.interner, result)
    };
    let ordinary = run("a", false);
    assert!(
        ordinary.contains("assume-short") && ordinary.contains("assume-cycle"),
        "{ordinary}"
    );
    let concrete = run("a", true);
    for label in ["start", "continue", "real-cycle"] {
        assert!(concrete.contains(label), "{concrete}");
    }
    assert!(!concrete.contains("assume-"));
    // A state cut off by the filter must never gain a deadlock self-loop.
    assert!(run("d", true).contains("assume-other"));
    assert!(run("f", true).contains("assume-repeat"));
}
