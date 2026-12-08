//! Differential bit-equivalence tests for pre-parsed home-statement AST remapping, incremental
//! `Program::extend*` / `Program::compile_extension*` tests, and overlay throughput verification.

use std::collections::HashMap;
use std::time::Instant;
use tnk_core::effect::HostEffectCatalog;
use tnk_core::host::HostFunctionCatalog;
use tnk_core::term::ConditionFragment;
use tnk_frontend::lex::{Interner, tokenize};
use tnk_frontend::load::{
    InternerNames, LoadedModule, narrow_command, parse_command_term, reduce_command,
    rewrite_command, search_command,
};
use tnk_frontend::pretty::{print_raw, print_term};
use tnk_frontend::surface::ast::{Command, Source};
use tnk_frontend::surface::parser::Parser;
use tnk_modules::db::ModuleDb;
use tnk_modules::load::{Program, flatten_and_build_with_host_catalogs, load_program};
use tnk_modules::view::{ViewDb, validate_view_with_host_catalogs};

/// Build `src` through the exact same pipeline as [`load_program`], except each module's cached
/// pre-parsed statement ASTs are cleared right after building so every downstream importer is
/// forced onto the `remap_home_grammar` + `load_one_stmt` Earley-reparsing path.
fn load_program_without_ast_cache(src: &str) -> Result<Program, String> {
    let mut interner = Interner::new();
    let toks = tokenize(src, &mut interner);
    let Source {
        modules: pre,
        views: pre_views,
        commands,
    } = Parser::new(&toks, &interner).parse_source()?;

    let names: Vec<String> = pre.iter().map(|m| m.name.clone()).collect();
    let mut db = ModuleDb::from_modules(pre);
    let host_functions = HostFunctionCatalog::default();
    let host_effects = HostEffectCatalog::default();

    let mut views = ViewDb::new();
    for v in pre_views {
        validate_view_with_host_catalogs(
            &v,
            &db,
            &views,
            &mut interner,
            &host_functions,
            &host_effects,
        )?;
        views.insert(v);
    }

    let mut modules: Vec<LoadedModule> = Vec::with_capacity(names.len());
    let mut module_index: HashMap<String, usize> = HashMap::new();
    for (idx, name) in names.iter().enumerate() {
        let imports = db
            .get(name)
            .map(|pm| pm.imports.clone())
            .unwrap_or_default();
        tnk_modules::prelude::ensure_builtins(&imports, &mut db, &mut interner);
        let mut lm = {
            let built = &modules;
            let built_ix = &module_index;
            let home_mod = |n: &str| built_ix.get(n).map(|&ix| &built[ix]);
            flatten_and_build_with_host_catalogs(
                name,
                &db,
                &views,
                &home_mod,
                &mut interner,
                &host_functions,
                &host_effects,
            )?
        };
        lm.clear_own_parsed_statements();
        module_index.insert(name.clone(), idx);
        modules.push(lm);
    }
    Ok(Program {
        interner,
        db,
        modules,
        module_index,
        views,
        commands,
    })
}

fn assert_condition_eq(
    a: &[ConditionFragment],
    b: &[ConditionFragment],
    ctx: &str,
) {
    assert_eq!(a.len(), b.len(), "{ctx}: condition length mismatch");
    for (idx, (fa, fb)) in a.iter().zip(b).enumerate() {
        match (fa, fb) {
            (
                ConditionFragment::Equality { lhs: la, rhs: ra },
                ConditionFragment::Equality { lhs: lb, rhs: rb },
            ) => {
                assert_eq!(la, lb, "{ctx} frag {idx}: equality lhs");
                assert_eq!(ra, rb, "{ctx} frag {idx}: equality rhs");
            }
            (
                ConditionFragment::SortTest { term: ta, sort: sa },
                ConditionFragment::SortTest { term: tb, sort: sb },
            ) => {
                assert_eq!(ta, tb, "{ctx} frag {idx}: sort-test term");
                assert_eq!(sa, sb, "{ctx} frag {idx}: sort-test sort");
            }
            (
                ConditionFragment::Matching {
                    pattern: pa,
                    subject: sa,
                    fresh_vars: fa,
                },
                ConditionFragment::Matching {
                    pattern: pb,
                    subject: sb,
                    fresh_vars: fb,
                },
            ) => {
                assert_eq!(pa, pb, "{ctx} frag {idx}: matching pattern");
                assert_eq!(sa, sb, "{ctx} frag {idx}: matching subject");
                assert_eq!(fa, fb, "{ctx} frag {idx}: matching fresh_vars");
            }
            (
                ConditionFragment::Rewrite {
                    lhs: la,
                    pattern: pa,
                    fresh_vars: fa,
                },
                ConditionFragment::Rewrite {
                    lhs: lb,
                    pattern: pb,
                    fresh_vars: fb,
                },
            ) => {
                assert_eq!(la, lb, "{ctx} frag {idx}: rewrite lhs");
                assert_eq!(pa, pb, "{ctx} frag {idx}: rewrite pattern");
                assert_eq!(fa, fb, "{ctx} frag {idx}: rewrite fresh_vars");
            }
            _ => panic!("{ctx} frag {idx}: condition variant mismatch: {fa:?} vs {fb:?}"),
        }
    }
}

fn run_program_commands(prog: &mut Program) -> Vec<String> {
    let mut outputs = Vec::new();
    let cmds = std::mem::take(&mut prog.commands);
    for (default_idx, cmd) in cmds {
        match cmd {
            Command::Reduce { module, term } => {
                let idx = module
                    .as_deref()
                    .and_then(|n| prog.module_index.get(n).copied())
                    .unwrap_or(default_idx);
                let parsed = parse_command_term(&prog.modules[idx], &prog.interner, &term)
                    .expect("parse reduce term");
                let (dag, rw) =
                    reduce_command(&mut prog.modules[idx], &prog.interner, &parsed)
                        .expect("reduce");
                let lm = &prog.modules[idx];
                let sort = lm.built.engine.sorts().name(lm.built.engine.sort_of(dag));
                let rendered = print_raw(&lm.built, &prog.interner, dag);
                outputs.push(format!("reduce[{rw}]: {sort} :: {rendered}"));
            }
            Command::Rewrite {
                module,
                bound,
                term,
            } => {
                let idx = module
                    .as_deref()
                    .and_then(|n| prog.module_index.get(n).copied())
                    .unwrap_or(default_idx);
                let parsed = parse_command_term(&prog.modules[idx], &prog.interner, &term)
                    .expect("parse rewrite term");
                let mut rw =
                    rewrite_command(&mut prog.modules[idx], &prog.interner, &parsed)
                        .expect("rewrite");
                let step = rw.run(&mut prog.modules[idx].built.engine, bound);
                let lm = &prog.modules[idx];
                let sort = lm
                    .built
                    .engine
                    .sorts()
                    .name(lm.built.engine.sort_of(step.term));
                let rendered = print_raw(&lm.built, &prog.interner, step.term);
                outputs.push(format!(
                    "rewrite[{}]: {sort} :: {rendered}",
                    lm.built.engine.rewrites()
                ));
            }
            Command::Search {
                module,
                max_solutions,
                max_depth,
                subject,
                arrow,
                pattern,
                such_that,
            } => {
                let idx = module
                    .as_deref()
                    .and_then(|n| prog.module_index.get(n).copied())
                    .unwrap_or(default_idx);
                let subj = parse_command_term(&prog.modules[idx], &prog.interner, &subject)
                    .expect("parse search subject");
                let pat = parse_command_term(&prog.modules[idx], &prog.interner, &pattern)
                    .expect("parse search pattern");
                let (mut search, vars) = search_command(
                    &mut prog.modules[idx],
                    &prog.interner,
                    &subj,
                    arrow,
                    &pat,
                    such_that.as_deref(),
                    max_depth,
                )
                .expect("search");
                let limit = max_solutions.unwrap_or(32) as usize;
                let mut sols = Vec::new();
                while sols.len() < limit {
                    let Some(sol) = search.next_solution(&mut prog.modules[idx].built.engine)
                    else {
                        break;
                    };
                    let lm = &prog.modules[idx];
                    let state_dag = search
                        .state_term(sol.state)
                        .expect("solution state dag exists");
                    let state = print_raw(&lm.built, &prog.interner, state_dag);
                    let bindings: Vec<String> = (0..vars.count())
                        .map(|slot| {
                            let val = sol
                                .bindings
                                .get(slot as usize)
                                .copied()
                                .map(|d| print_raw(&lm.built, &prog.interner, d))
                                .unwrap_or_else(|| "<unbound>".into());
                            format!("{}={val}", vars.name(slot))
                        })
                        .collect();
                    sols.push(format!("{state}[{}]", bindings.join(",")));
                }
                outputs.push(format!("search: {}", sols.join(" | ")));
            }
            Command::Narrow {
                module,
                max_solutions,
                max_depth,
                subject,
                arrow,
                goal,
                fold,
                vfold,
                path,
                filter,
                delay,
                ..
            } => {
                let idx = module
                    .as_deref()
                    .and_then(|n| prog.module_index.get(n).copied())
                    .unwrap_or(default_idx);
                let mut cmd = narrow_command(
                    &mut prog.modules[idx],
                    &mut prog.interner,
                    &subject,
                    arrow,
                    &goal,
                    max_depth,
                    fold,
                    vfold,
                    path,
                    filter,
                    delay,
                )
                .expect("narrow");
                let limit = max_solutions.unwrap_or(16) as usize;
                let mut sols = Vec::new();
                while sols.len() < limit {
                    let sol = {
                        let mut names = InternerNames(&mut prog.interner);
                        let mut env = tnk_core::unify::UnifyEnv {
                            e: &mut prog.modules[idx].built.engine,
                            names: &mut names,
                        };
                        cmd.search.find_next(&mut env)
                    };
                    let Some(sol) = sol else {
                        break;
                    };
                    let lm = &prog.modules[idx];
                    let (state_dag, _, _, _) = cmd.search.state(sol.state);
                    let state_term = print_raw(&lm.built, &prog.interner, state_dag);
                    let names: Vec<String> = (0..cmd.variables.count())
                        .map(|k| cmd.variables.name(k).to_string())
                        .collect();
                    let bindings: Vec<String> = sol
                        .bindings
                        .iter()
                        .enumerate()
                        .map(|(k, &dag)| {
                            let t = print_raw(&lm.built, &prog.interner, dag);
                            format!("{}={t}", names.get(k).map_or("?", String::as_str))
                        })
                        .collect();
                    sols.push(format!("{}@{state_term}[{}]", sol.state, bindings.join(",")));
                }
                outputs.push(format!("narrow: {}", sols.join(" | ")));
            }
            other => panic!("unsupported command in differential helper: {other:?}"),
        }
    }
    outputs
}

/// Compile `src` both with home-statement AST remapping and without it, asserting exact equality
/// across all trace tables, diagnostics, OO completion diagnostics, and command outputs.
fn assert_cached_matches_uncached(src: &str) -> (Program, Vec<String>) {
    let mut cached = load_program(src).expect("load_program (cached)");
    let mut uncached = load_program_without_ast_cache(src).expect("load_program (uncached)");

    assert_eq!(cached.modules.len(), uncached.modules.len(), "module count");
    for (c, u) in cached.modules.iter().zip(&uncached.modules) {
        let mname = &c.built.name;
        assert_eq!(c.built.name, u.built.name, "module name");

        // Compare eq_traces field-by-field.
        assert_eq!(
            c.built.eq_traces.len(),
            u.built.eq_traces.len(),
            "{mname}: eq_traces len"
        );
        for (idx, (ec, eu)) in c.built.eq_traces.iter().zip(&u.built.eq_traces).enumerate() {
            let ctx = format!("{mname}.eq_traces[{idx}]");
            assert_eq!(ec.lhs, eu.lhs, "{ctx}: lhs");
            assert_eq!(ec.rhs, eu.rhs, "{ctx}: rhs");
            assert_condition_eq(&ec.condition, &eu.condition, &ctx);
            assert_eq!(ec.var_names, eu.var_names, "{ctx}: var_names");
            assert_eq!(ec.owise, eu.owise, "{ctx}: owise");
            assert_eq!(ec.variant, eu.variant, "{ctx}: variant");
            assert_eq!(ec.label, eu.label, "{ctx}: label");
            assert_eq!(ec.nonexec, eu.nonexec, "{ctx}: nonexec");
        }

        // Compare mb_traces field-by-field.
        assert_eq!(
            c.built.mb_traces.len(),
            u.built.mb_traces.len(),
            "{mname}: mb_traces len"
        );
        for (idx, (mc, mu)) in c.built.mb_traces.iter().zip(&u.built.mb_traces).enumerate() {
            let ctx = format!("{mname}.mb_traces[{idx}]");
            assert_eq!(mc.lhs, mu.lhs, "{ctx}: lhs");
            assert_eq!(mc.sort, mu.sort, "{ctx}: sort");
            assert_condition_eq(&mc.condition, &mu.condition, &ctx);
            assert_eq!(mc.var_names, mu.var_names, "{ctx}: var_names");
            assert_eq!(mc.label, mu.label, "{ctx}: label");
            assert_eq!(mc.nonexec, mu.nonexec, "{ctx}: nonexec");
        }

        // Compare rl_traces field-by-field.
        assert_eq!(
            c.built.rl_traces.len(),
            u.built.rl_traces.len(),
            "{mname}: rl_traces len"
        );
        for (idx, (rc, ru)) in c.built.rl_traces.iter().zip(&u.built.rl_traces).enumerate() {
            let ctx = format!("{mname}.rl_traces[{idx}]");
            assert_eq!(rc.lhs, ru.lhs, "{ctx}: lhs");
            assert_eq!(rc.rhs, ru.rhs, "{ctx}: rhs");
            assert_condition_eq(&rc.condition, &ru.condition, &ctx);
            assert_eq!(rc.var_names, ru.var_names, "{ctx}: var_names");
            assert_eq!(rc.label, ru.label, "{ctx}: label");
            assert_eq!(rc.nonexec, ru.nonexec, "{ctx}: nonexec");
            assert_eq!(rc.narrowing, ru.narrowing, "{ctx}: narrowing");
        }

        // Compare diagnostics and OO completion diagnostics.
        assert_eq!(
            c.diagnostics.len(),
            u.diagnostics.len(),
            "{mname}: diagnostics len"
        );
        for (idx, (dc, du)) in c.diagnostics.iter().zip(&u.diagnostics).enumerate() {
            assert_eq!(
                (dc.severity, &dc.module, dc.line, &dc.subject, &dc.message),
                (du.severity, &du.module, du.line, &du.subject, &du.message),
                "{mname}.diagnostics[{idx}]"
            );
        }
        assert_eq!(
            c.built.oo_completion_diagnostics, u.built.oo_completion_diagnostics,
            "{mname}: oo_completion_diagnostics"
        );
    }

    let cached_out = run_program_commands(&mut cached);
    let uncached_out = run_program_commands(&mut uncached);
    assert_eq!(cached_out, uncached_out, "command outputs");
    (cached, cached_out)
}

fn reduce_str(lm: &mut LoadedModule, interner: &mut Interner, expr: &str) -> (String, String, u64) {
    let toks = tokenize(expr, interner);
    let parsed = parse_command_term(lm, interner, &toks).expect("parse expr");
    let (dag, rw) = reduce_command(lm, interner, &parsed).expect("reduce expr");
    let sort = lm
        .built
        .engine
        .sorts()
        .name(lm.built.engine.sort_of(dag))
        .to_string();
    let rendered = print_raw(&lm.built, interner, dag);
    (sort, rendered, rw)
}

#[test]
fn diff_multilayer_diamond_literals_and_all_conditions() {
    let src = r#"
mod BASE is
  sorts Bool Zero NzNat Nat NzInt Int NzRat Rat Float String Qid Tag Box GoodBox .
  subsorts Zero NzNat < Nat .
  subsort NzNat < NzInt .
  subsorts Nat NzInt < Int .
  subsort NzInt < NzRat .
  subsorts Int NzRat < Rat .
  subsort GoodBox < Box .

  op true : -> Bool [ctor special (id-hook SystemTrue)] .
  op false : -> Bool [ctor special (id-hook SystemFalse)] .
  op 0 : -> Zero [ctor] .
  op s_ : Nat -> NzNat [ctor iter special (id-hook SuccSymbol term-hook zeroTerm (0))] .
  op -_ : NzNat -> NzInt [ctor special (id-hook MinusSymbol
    op-hook succSymbol (s_ : Nat ~> NzNat)
    op-hook minusSymbol (-_ : NzNat ~> Int))] .
  op -_ : NzInt -> NzInt [ditto] .
  op -_ : Int -> Int [ditto] .
  op _/_ : NzInt NzNat -> NzRat [ctor prec 31 gather (E e) special (id-hook DivisionSymbol
    op-hook succSymbol (s_ : Nat ~> NzNat)
    op-hook minusSymbol (-_ : NzNat ~> Int)
    op-hook divisionSymbol (_/_ : NzInt NzNat ~> NzRat))] .
  op _/_ : Rat NzRat -> Rat [ditto] .
  op <Floats> : -> Float [special (id-hook FloatSymbol)] .
  op <Strings> : -> String [special (id-hook StringSymbol)] .
  op <Qids> : -> Qid [special (id-hook QuotedIdentifierSymbol)] .

  op _+_ : Nat Nat -> Nat [assoc comm id: 0] .
  op tag : Nat Int Rat Float String Qid -> Tag [ctor] .
  op box : Nat -> Box [ctor] .
  op ok : Nat -> Bool .
  op bump : Nat -> Nat .
  op check-eq : Nat -> Nat .
  op check-match : Nat -> Nat .
  op check-sort : Nat -> Nat .
  op check-bool : Nat -> Nat .
  op check-lit : -> Tag .
  op big-iter : -> Nat .
  op state : Nat -> Nat .
  op step-from : Nat -> Nat .

  vars N M K : Nat .

  eq [lbl-big] : big-iter = s_^1000(0) .
  eq check-lit = tag(42, -7, -3/5, 2.5, "hi\n", 'foo) .
  eq bump(N) = s(N) [variant] .
  eq ok(s(N)) = true .
  eq ok(N) = false [owise] .

  ceq check-eq(N) = s(0) if N + 0 = 2 .
  eq check-eq(N) = 0 [owise] .

  ceq check-match(N) = M + M if s(M) := N .
  eq check-match(N) = 0 [owise] .

  cmb box(N) : GoodBox if ok(N) .
  ceq check-sort(N) = s(0) if box(N) : GoodBox .
  eq check-sort(N) = 0 [owise] .

  ceq check-bool(N) = s(s(0)) if ok(N) .
  eq check-bool(N) = 0 [owise] .

  rl [step] : state(s(N)) => state(N) .
  crl [cstep] : step-from(N) => M if state(N) => state(M) .
endm

mod LEFT is
  protecting BASE .
  op left-fn : Nat -> Nat .
  var N : Nat .
  eq left-fn(N) = check-match(N) + check-sort(N) .
endm

mod RIGHT is
  extending BASE .
  op right-fn : Nat -> Nat .
  var N : Nat .
  eq right-fn(N) = check-eq(N) + check-bool(N) .
endm

mod TOP is
  including LEFT + RIGHT .
  op top-fn : Nat -> Nat .
  var N : Nat .
  eq top-fn(N) = left-fn(N) + right-fn(N) .
endm

red in TOP : top-fn(2) .
red in TOP : check-lit .
red in TOP : big-iter .
rew in TOP : state(2) .
search in TOP : step-from(2) =>* N:Nat .
"#;

    let (_, outputs) = assert_cached_matches_uncached(src);
    assert_eq!(outputs.len(), 5);
    assert!(outputs[2].contains("1000"), "big-iter output: {}", outputs[2]);
    assert!(outputs[3].contains("state(0)"), "rewrite output: {}", outputs[3]);
}

#[test]
fn diff_edge_case_1_narrowing_rules_renormalize_in_importer() {
    let src = r#"
mod NARROW-HOME is
  sort S .
  ops a b c : -> S [ctor] .
  op e : -> S [ctor] .
  op _+_ : S S -> S [assoc comm id: e] .
  ops f g p q : S -> S .
  var X : S .
  rl [exec-n] : f(X) => X + b + a [narrowing] .
  rl [nonexec-n] : g(X) => p(X) [nonexec narrowing] .
  rl [bare-n] : X => X + b [nonexec narrowing] .
endm

mod NARROW-IMPORTER is
  including NARROW-HOME .
  var X : S .
  eq p(X) = q(X) [variant] .
endm

vu-narrow [4, 2] in NARROW-HOME : f(X:S) =>* c + b + a .
vu-narrow [4, 2] in NARROW-IMPORTER : f(X:S) =>* c + b + a .
vu-narrow [4, 2] in NARROW-IMPORTER : g(X:S) =>* q(a) .
"#;

    let (prog, outputs) = assert_cached_matches_uncached(src);
    let home = &prog.modules[prog.module_index["NARROW-HOME"]];
    let imp = &prog.modules[prog.module_index["NARROW-IMPORTER"]];
    // `normalize_narrowing_traces` canonicalizes `X + b + a` in place; both HOME and IMPORTER
    // must match uncached builds identically, and nonexec narrowing rule `g(X) => p(X)` must fire
    // in IMPORTER together with IMPORTER's new `[variant]` equation `p(X) = q(X)`.
    let home_rhs = print_term(
        &home.built,
        &prog.interner,
        &home.built.rl_traces[0].rhs,
        &home.built.rl_traces[0].var_names,
        false,
    );
    let imp_rhs = print_term(
        &imp.built,
        &prog.interner,
        &imp.built.rl_traces[0].rhs,
        &imp.built.rl_traces[0].var_names,
        false,
    );
    assert_eq!(home_rhs, "a + b + X");
    assert_eq!(imp_rhs, "a + b + X");
    assert!(!outputs[1].ends_with("narrow: "), "expected exec narrowing solution");
    assert!(
        !outputs[2].ends_with("narrow: "),
        "expected nonexec narrowing + importer variant eq solution: {}",
        outputs[2]
    );
}

#[test]
fn diff_edge_case_2_variable_shadowing_preserves_var_names() {
    let src = r#"
fmod SHADOW-A is
  sort S1 .
  op a : -> S1 [ctor] .
  var X : S1 .
endfm

fmod SHADOW-B is
  sort S2 .
  ops b1 b2 : -> S2 [ctor] .
  op f : S2 -> S2 .
  var X : S2 .
  eq f(X) = b2 .
endfm

fmod SHADOW-C is
  protecting SHADOW-A .
  protecting SHADOW-B .
endfm

red in SHADOW-C : f(b1) .
"#;

    let (prog, _) = assert_cached_matches_uncached(src);
    let b = &prog.modules[prog.module_index["SHADOW-B"]];
    let c = &prog.modules[prog.module_index["SHADOW-C"]];
    assert_eq!(b.built.eq_traces[0].var_names, vec!["X"]);
    assert_eq!(c.built.eq_traces[0].var_names, vec!["X:S2"]);
}

#[test]
fn diff_edge_case_3_nonexec_invalid_and_cursor_alignment() {
    let src = r#"
fmod MIXED-HOME is
  sort S .
  ops a b c d : -> S [ctor] .
  op f : S -> S .
  vars X Y : S .
  eq f(a) = d [nonexec] .
  eq f(b) = a .
  eq f(X) = Y .
  eq f(c) = f(b) .
endfm

fmod MIXED-IMP is
  protecting MIXED-HOME .
  eq f(d) = f(c) .
endfm

red in MIXED-IMP : f(d) .
red in MIXED-IMP : f(a) .
"#;

    let (prog, outputs) = assert_cached_matches_uncached(src);
    let imp = &prog.modules[prog.module_index["MIXED-IMP"]];
    assert!(
        imp.diagnostics
            .iter()
            .any(|d| d.message.contains("unbound variable")),
        "importer must preserve dropped-statement warning: {:?}",
        imp.diagnostics
    );
    assert!(outputs[0].contains(":: a"), "f(d)->c->b->a: {}", outputs[0]);
    assert!(outputs[1].contains("f(a)"), "nonexec skipped: {}", outputs[1]);
}

#[test]
fn diff_edge_case_4_omod_object_completion_and_empty_attrs() {
    let src = r#"
omod OBJ-BASE is
  sorts Nat .
  op 0 : -> Nat [ctor] .
  op s : Nat -> Nat [ctor] .
  class Account | bal : Nat .
  ops a1 a2 : -> Oid [ctor] .
  op ping : Oid -> Msg [ctor msg] .
  op bump : Oid -> Msg [ctor msg] .
  var O : Oid .
  var N : Nat .
  rl [inc] : < O : Account | bal : N > bump(O) => < O : Account | bal : s(N) > .
  rl [empty-attr] : < O : Account | > ping(O) => < O : Account | > .
endom

omod OBJ-SUB is
  protecting OBJ-BASE .
  class Savings .
  subclass Savings < Account .
  var O : Oid .
  op bonus : Oid -> Msg [ctor msg] .
  rl [bon] : < O : Savings | bal : 0 > bonus(O) => < O : Savings | bal : s(0) > .
endom

rew in OBJ-SUB : < a1 : Savings | bal : 0 > bonus(a1) bump(a1) ping(a1) .
"#;

    let (prog, outputs) = assert_cached_matches_uncached(src);
    let sub = &prog.modules[prog.module_index["OBJ-SUB"]];
    assert!(!sub.built.oo_completion_diagnostics.is_empty());
    assert!(outputs[0].contains("s(s(0))"), "rew output: {}", outputs[0]);
}

#[test]
fn diff_edge_case_5_renamed_import_and_anchor_overrides() {
    let src = r#"
fmod RENAME-SRC is
  sort S .
  ops a b : -> S [ctor] .
  op f : S -> S .
  eq f(a) = b .
endfm

fmod RENAME-DST is
  protecting RENAME-SRC * (op f to g) .
endfm

fmod TRUE-HOME is
  sorts Bool1 S .
  op true : -> Bool1 [ctor special (id-hook SystemTrue)] .
  ops a b : -> S [ctor] .
  op p : S -> Bool1 .
  op h : S -> S .
  var X : S .
  eq p(a) = true .
  ceq h(X) = b if p(X) .
endfm

fmod TRUE-OVERRIDE is
  sort Bool2 .
  op tt : -> Bool2 [ctor special (id-hook SystemTrue)] .
endfm

fmod TRUE-BOTH is
  protecting TRUE-HOME .
  protecting TRUE-OVERRIDE .
endfm

fmod NAT-HOME is
  sorts Zero1 NzNat1 Nat1 .
  subsorts Zero1 NzNat1 < Nat1 .
  op 0 : -> Zero1 [ctor] .
  op s_ : Nat1 -> NzNat1 [ctor iter special (id-hook SuccSymbol term-hook zeroTerm (0))] .
  op two : -> Nat1 .
  eq two = 2 .
endfm

fmod NAT-OVERRIDE is
  sorts Zero2 NzNat2 Nat2 .
  subsorts Zero2 NzNat2 < Nat2 .
  op z2 : -> Zero2 [ctor] .
  op s2_ : Nat2 -> NzNat2 [ctor iter special (id-hook SuccSymbol term-hook zeroTerm (z2))] .
endfm

fmod NAT-BOTH is
  protecting NAT-HOME .
  protecting NAT-OVERRIDE .
endfm

red in RENAME-DST : g(a) .
red in TRUE-BOTH : h(a) .
red in NAT-BOTH : two .
"#;

    let (_, outputs) = assert_cached_matches_uncached(src);
    assert!(outputs[0].contains(":: b"));
    assert!(outputs[2].contains("s_^2(0)") || outputs[2].contains("2"));
}

#[test]
fn diff_edge_case_6_kind_merging_subsort_collapses_kind_vars() {
    let src = r#"
fmod KIND-SPLIT is
  sorts S1 S2 .
  op a : -> S1 [ctor] .
  op b : -> S2 [ctor] .
  op pair : [S1] [S2] -> [S1] [ctor] .
  op pick : [S1] [S2] -> [S1] [ctor] .
  eq pair(X:[S1], X:[S2]) = pick(X:[S1], X:[S2]) .
endfm

fmod KIND-MERGED is
  protecting KIND-SPLIT .
  subsort S1 < S2 .
endfm

red in KIND-SPLIT : pair(a, b) .
red in KIND-MERGED : pair(a, a) .
red in KIND-MERGED : pair(a, b) .
"#;

    let (prog, outputs) = assert_cached_matches_uncached(src);
    let split = &prog.modules[prog.module_index["KIND-SPLIT"]];
    let merged = &prog.modules[prog.module_index["KIND-MERGED"]];
    assert_eq!(split.built.eq_traces[0].var_names.len(), 2);
    assert_eq!(merged.built.eq_traces[0].var_names.len(), 1);
    // In KIND-SPLIT X:[S1] and X:[S2] are distinct so pair(a, b) fires; in KIND-MERGED they
    // collapse into one variable so pair(a, a) fires and pair(a, b) does not!
    assert!(outputs[0].contains("pick(a, b)"));
    assert!(outputs[1].contains("pick(a, a)"));
    assert!(outputs[2].contains("pair(a, b)"));
}

#[test]
fn diff_edge_case_7_condition_connective_fallback() {
    let src = r#"
fmod CONN-HOME is
  sorts S T .
  ops a b : -> S [ctor] .
  op ok : -> T [ctor] .
  op <_:_> : S S -> T [ctor] .
  op f : S -> S .
  var X : S .
  ceq f(X) = b if < X : a > = ok .
endfm

fmod CONN-IMP is
  protecting CONN-HOME .
  sort a .
  eq < a : a > = ok .
endfm

red in CONN-IMP : f(a) .
"#;

    let (_, outputs) = assert_cached_matches_uncached(src);
    assert!(outputs[0].contains(":: b"), "output: {}", outputs[0]);
}

#[test]
fn program_extend_additive_views_redefinition_and_rollback() {
    let base_src = r#"
fth TRIV is
  sort Elt .
endfth

fmod NAT-MINI is
  sort N .
  op z : -> N [ctor] .
  op s : N -> N [ctor] .
  op val : -> N .
  eq val = s(z) .
endfm

fmod BOX{X :: TRIV} is
  sort Box{X} .
  op wrap : X$Elt -> Box{X} [ctor] .
  op unwrap : Box{X} -> X$Elt .
  var E : X$Elt .
  eq unwrap(wrap(E)) = E .
endfm

fmod UNRELATED is
  sort U .
  op u0 : -> U [ctor] .
endfm
"#;
    let mut prog = load_program(base_src).expect("load base");
    let orig_unrelated_idx = prog.module_index["UNRELATED"];
    assert!(prog.db.get("NAT-MINI").is_some());

    // Step 1: additive extension with a view and parameterized instantiation + chain M1 -> M2.
    let ext1 = r#"
view NatV from TRIV to NAT-MINI is
  sort Elt to N .
endv

fmod M1 is
  protecting BOX{NatV} .
  op m1 : -> N .
  eq m1 = unwrap(wrap(val)) .
endfm

fmod M2 is
  protecting M1 .
  op m2 : -> N .
  eq m2 = s(m1) .
endfm
"#;
    let added = prog.extend(ext1).expect("extend 1");
    assert_eq!(added.len(), 2);
    assert_eq!(prog.modules[added[0]].built.name, "M1");
    assert_eq!(prog.modules[added[1]].built.name, "M2");

    let m2_idx = prog.module_index["M2"];
    let (_, got, _) = reduce_str(&mut prog.modules[m2_idx], &mut prog.interner, "m2");
    assert_eq!(got, "s(s(z))");

    // Step 2: transactional rollback on invalid view & invalid module.
    let modules_before = prog.modules.len();
    let views_before = prog.views.contains("BAD-VIEW");
    assert!(
        prog.extend("view BAD-VIEW from TRIV to NAT-MINI is sort Elt to NOPE . endv")
            .is_err()
    );
    assert_eq!(prog.modules.len(), modules_before);
    assert_eq!(prog.views.contains("BAD-VIEW"), views_before);

    assert!(
        prog.extend("fmod BROKEN is protecting DOES-NOT-EXIST . endfm")
            .is_err()
    );
    assert_eq!(prog.modules.len(), modules_before);
    assert!(prog.db.get("BROKEN").is_none());

    // Step 3: redefine NAT-MINI so `val = s(s(z))` -> invalidates & rebuilds M1 and M2 in place!
    let redef = r#"
fmod NAT-MINI is
  sort N .
  op z : -> N [ctor] .
  op s : N -> N [ctor] .
  op val : -> N .
  eq val = s(s(z)) .
endfm

fmod M3 is
  protecting M2 .
  op m3 : -> N .
  eq m3 = s(m2) .
endfm
"#;
    let redef_indices = prog.extend(redef).expect("redefine NAT-MINI + add M3");
    assert_eq!(redef_indices[0], prog.module_index["NAT-MINI"]);
    assert_eq!(prog.module_index["M2"], m2_idx, "M2 kept its slot index");
    assert_eq!(prog.module_index["UNRELATED"], orig_unrelated_idx);

    let (_, got_m2, _) = reduce_str(&mut prog.modules[m2_idx], &mut prog.interner, "m2");
    assert_eq!(got_m2, "s(s(s(z)))");
    let m3_idx = prog.module_index["M3"];
    let (_, got_m3, _) = reduce_str(&mut prog.modules[m3_idx], &mut prog.interner, "m3");
    assert_eq!(got_m3, "s(s(s(s(z))))");

    // Step 4: redefine view `NatV` to point to a different sort -> rebuilds M1, M2, M3!
    let alt_target = r#"
fmod ALT-NAT is
  sort N2 .
  op z2 : -> N2 [ctor] .
  op s2 : N2 -> N2 [ctor] .
endfm
view NatV from TRIV to ALT-NAT is
  sort Elt to N2 .
endv
fmod M1 is
  protecting BOX{NatV} .
  op m1 : -> N2 .
  eq m1 = unwrap(wrap(s2(z2))) .
endfm
fmod M2 is
  protecting M1 .
  op m2 : -> N2 .
  eq m2 = s2(m1) .
endfm
fmod M3 is
  protecting M2 .
  op m3 : -> N2 .
  eq m3 = s2(m2) .
endfm
"#;
    prog.extend(alt_target).expect("redefine view + chain");
    let (_, got_m3_alt, _) = reduce_str(&mut prog.modules[m3_idx], &mut prog.interner, "m3");
    assert_eq!(got_m3_alt, "s2(s2(s2(z2)))");
}

#[test]
fn program_compile_extension_forked_overlay_and_target_closure() {
    let base_src = r#"
fmod BASE is
  sort N .
  op 0 : -> N [ctor] .
  op s : N -> N [ctor] .
  op _+_ : N N -> N .
  vars X Y : N .
  eq 0 + Y = Y .
  eq s(X) + Y = s(X + Y) .
endfm
"#;
    let base = load_program(base_src).expect("load base");
    let base_mod_count = base.modules.len();
    // Snapshot base symbols for strict-superset verification.
    let mut base_syms = Vec::new();
    for raw in ["BASE", "N", "0", "s", "_+_", "X", "Y"] {
        let sym = base.interner.get(raw).expect("base symbol present");
        base_syms.push((raw, sym));
    }

    // Intra-extension chain EXT-A -> EXT-B plus an unrequested broken sibling SIBLING-BAD.
    let overlay_src = r#"
fmod SIBLING-BAD is
  protecting MISSING-MOD .
endfm

fmod EXT-A is
  protecting BASE .
  op dbl : N -> N .
  var X : N .
  eq dbl(X) = X + X .
endfm

fmod EXT-B is
  protecting EXT-A .
  op quad : N -> N .
  var X : N .
  eq quad(X) = dbl(dbl(X)) .
endfm
red in EXT-B : quad(s(0)) .
"#;

    // With target_module = Some("EXT-B"), SIBLING-BAD is skipped completely!
    let mut ext = base
        .compile_extension(overlay_src, Some("EXT-B"))
        .expect("compile_extension target EXT-B");

    // Base Program is completely untouched.
    assert_eq!(base.modules.len(), base_mod_count);
    assert!(base.db.get("EXT-A").is_none());
    assert!(base.db.get("EXT-B").is_none());

    // Extension interner preserves every base Sym index identically.
    for &(raw, sym) in &base_syms {
        assert_eq!(ext.interner.resolve(sym), raw);
        assert_eq!(ext.interner.get(raw), Some(sym));
    }

    // Only EXT-A and EXT-B were built (ending with EXT-B), SIBLING-BAD skipped.
    assert_eq!(ext.modules.len(), 2);
    assert_eq!(ext.modules[0].built.name, "EXT-A");
    assert_eq!(ext.modules[1].built.name, "EXT-B");
    assert!(!ext.module_index.contains_key("SIBLING-BAD"));
    assert_eq!(ext.commands.len(), 1);

    let b_idx = ext.module_index["EXT-B"];
    let (_, got, _) = reduce_str(&mut ext.modules[b_idx], &mut ext.interner, "quad(s(0))");
    assert_eq!(got, "s(s(s(s(0))))");

    // target_module = None builds all modules in a clean overlay.
    let clean_overlay = r#"
fmod EXT-A is
  protecting BASE .
  op inc : N -> N .
  var X : N .
  eq inc(X) = s(X) .
endfm
fmod EXT-B is
  protecting EXT-A .
  op inc2 : N -> N .
  var X : N .
  eq inc2(X) = inc(inc(X)) .
endfm
"#;
    let mut ext_all = base
        .compile_extension(clean_overlay, None)
        .expect("compile_extension None");
    assert_eq!(ext_all.modules.len(), 2);
    let idx = ext_all.module_index["EXT-B"];
    let (_, got2, _) = reduce_str(&mut ext_all.modules[idx], &mut ext_all.interner, "inc2(0)");
    assert_eq!(got2, "s(s(0))");

    // target_module = Some("BASE") (existing un-invalidated base module) succeeds cleanly.
    let ext_base = base
        .compile_extension("", Some("BASE"))
        .expect("compile_extension existing BASE");
    assert!(ext_base.module_index.contains_key("BASE"));

    // target_module = Some("MISSING") errors cleanly.
    assert!(base.compile_extension("", Some("MISSING")).is_err());

    // Redefining BASE in an overlay does NOT mutate `base`, while the overlay sees the new BASE.
    let redef_overlay = r#"
fmod BASE is
  sort N .
  op 0 : -> N [ctor] .
  op s : N -> N [ctor] .
  op k : -> N .
  eq k = s(s(0)) .
endfm
fmod USE-NEW-BASE is
  protecting BASE .
endfm
"#;
    let mut ext_redef = base
        .compile_extension(redef_overlay, Some("USE-NEW-BASE"))
        .expect("redef overlay");
    let use_idx = ext_redef.module_index["USE-NEW-BASE"];
    let (_, got_k, _) = reduce_str(&mut ext_redef.modules[use_idx], &mut ext_redef.interner, "k");
    assert_eq!(got_k, "s(s(0))");
    assert_eq!(base.modules.len(), 1);
}

#[test]
fn throughput_sanity_400_eq_base_with_10_forked_overlays() {
    // Generate a base module with 400 mixfix equations.
    let mut base_src = String::from(
        "fmod BIG-BASE is\n\
           sorts Zero NzNat Nat .\n\
           subsorts Zero NzNat < Nat .\n\
           op 0 : -> Zero [ctor] .\n\
           op s_ : Nat -> NzNat [ctor iter special (id-hook SuccSymbol term-hook zeroTerm (0))] .\n\
           op _+_ : NzNat Nat -> NzNat [assoc comm special (id-hook ACU_NumberOpSymbol (+) op-hook succSymbol (s_ : Nat ~> NzNat))] .\n\
           op _+_ : Nat Nat -> Nat [ditto] .\n\
           op table : Nat -> Nat .\n\
           op mix : Nat Nat -> Nat .\n\
           vars X Y : Nat .\n",
    );
    for k in 0..400u32 {
        base_src.push_str(&format!(
            "  eq table({k}) = {k} + 1 .\n"
        ));
    }
    base_src.push_str("  eq mix(X, Y) = table(X) + table(Y) .\nendfm\n");

    let base_start = Instant::now();
    let base = load_program(&base_src).expect("load 400-eq BIG-BASE");
    let base_elapsed = base_start.elapsed();
    assert_eq!(base.modules[0].built.eq_traces.len(), 401);

    let overlay_start = Instant::now();
    for i in 0..10u32 {
        let name = format!("OVERLAY-{i}");
        let overlay_src = format!(
            "fmod {name} is\n\
               protecting BIG-BASE .\n\
               op query : -> Nat .\n\
               eq query = mix({i}, {j}) .\n\
             endfm\n",
            j = i + 10
        );
        let mut ext = base
            .compile_extension(&overlay_src, Some(&name))
            .expect("compile overlay");
        let idx = ext.module_index[&name];
        assert_eq!(ext.modules[idx].built.eq_traces.len(), 402);
        let (_, got, _) = reduce_str(&mut ext.modules[idx], &mut ext.interner, "query");
        let expected_num = (i + 1) + (i + 11);
        let expected_toks = tokenize(&expected_num.to_string(), &mut ext.interner);
        let expected_parsed =
            parse_command_term(&ext.modules[idx], &ext.interner, &expected_toks).expect("parse");
        let (expected_dag, _) =
            reduce_command(&mut ext.modules[idx], &ext.interner, &expected_parsed).expect("red");
        let expected_str = print_raw(&ext.modules[idx].built, &ext.interner, expected_dag);
        assert_eq!(got, expected_str, "overlay {i} mismatch");
    }
    let overlay_elapsed = overlay_start.elapsed();
    // Base remains completely unpolluted.
    assert_eq!(base.modules.len(), 1);
    assert!(
        overlay_elapsed.as_secs() < 30,
        "10 overlays took unexpectedly long: overlay={overlay_elapsed:?} (base={base_elapsed:?})"
    );
}
