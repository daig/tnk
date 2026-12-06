use tnk_core::effect::{HostEffectCatalog, HostEffectDescriptor};
use tnk_session::Session;

fn configured_effects() -> HostEffectCatalog {
    HostEffectCatalog::builder()
        .register("io.sample", HostEffectDescriptor::new(1))
        .expect("register io.sample")
        .register("io.pair", HostEffectDescriptor::new(2))
        .expect("register io.pair")
        .build()
}

#[test]
fn session_builder_host_effects_remain_inert_in_reduce_and_validate_atomically() {
    let mut session = Session::builder()
        .host_effects(configured_effects())
        .build();

    let ok_mod = session.eval(
        r#"fmod EFFECT-HOST is
  sort String Res .
  op <Strings> : -> String [ctor special (id-hook StringSymbol)] .
  op sample : String -> Res [special (id-hook HostEffectSymbol (io.sample))] .
  op wrap : Res -> Res [ctor] .
  op go : -> Res .
  eq go = wrap(sample("alpha")) .
endfm"#,
        false,
    );
    assert_eq!(ok_mod.output, "", "{ok_mod:?}");

    let reduced = session.eval("reduce in EFFECT-HOST : go .", false);
    assert!(
        reduced.output.contains(r#"result Res: wrap(sample("alpha"))"#),
        "{}",
        reduced.output
    );

    // Invalid redefinition (missing capability) rejects atomically and preserves EFFECT-HOST.
    let missing = session.eval(
        r#"fmod EFFECT-HOST is
  sort String Res .
  op <Strings> : -> String [ctor special (id-hook StringSymbol)] .
  op sample : String -> Res [special (id-hook HostEffectSymbol (io.missing))] .
endfm"#,
        false,
    );
    assert!(
        missing.output.contains("missing host-effect capability `io.missing`"),
        "{}",
        missing.output
    );
    let still_ok = session.eval("reduce in EFFECT-HOST : go .", false);
    assert!(
        still_ok.output.contains(r#"result Res: wrap(sample("alpha"))"#),
        "{}",
        still_ok.output
    );

    // `[ctor]` on HostEffectSymbol rejects atomically.
    let bad_ctor = session.eval(
        r#"fmod EFFECT-BAD-CTOR is
  sort String Res .
  op <Strings> : -> String [ctor special (id-hook StringSymbol)] .
  op sample : String -> Res [ctor special (id-hook HostEffectSymbol (io.sample))] .
endfm"#,
        false,
    );
    assert!(
        bad_ctor
            .output
            .contains("cannot be declared as a constructor (`ctor`)"),
        "{}",
        bad_ctor.output
    );
}

#[test]
fn session_host_effects_propagate_through_meta_descent_and_child_interpreters() {
    let mut session = Session::builder()
        .host_effects(configured_effects())
        .build();

    let prelude = session.eval(
        include_str!("../../../conformance/prelude-meta.maude"),
        false,
    );
    assert!(
        !prelude.output.contains("error in module") && !prelude.output.contains("parse error"),
        "META-LEVEL prelude: {}",
        prelude.output
    );
    let interpreter = session.eval(
        include_str!("../../../share/maude-gpl/metaInterpreter.maude"),
        false,
    );
    assert!(
        !interpreter.output.contains("error in module")
            && !interpreter.output.contains("parse error"),
        "META-INTERPRETER: {}",
        interpreter.output
    );

    let setup = session.eval(
        r#"set include BOOL off .
fmod SOURCE-EFFECT is
  sorts Arg Res .
  op a : -> Arg [ctor] .
  op wrap : Res -> Res [ctor] .
  op invoke : Arg -> Res [special (id-hook HostEffectSymbol (io.sample))] .
  op run : -> Res .
  eq run = wrap(invoke(a)) .
endfm
fmod REBUILD-EFFECT is
  protecting META-LEVEL .
  op rebuild : Qid Module -> Module .
  vars SOURCE TARGET : Qid .
  var IMPORTS : ImportList .
  var SORTS : SortSet .
  var SUBSORTS : SubsortDeclSet .
  var OPS : OpDeclSet .
  var MBS : MembAxSet .
  var EQS : EquationSet .
  eq rebuild(TARGET,
       fmod SOURCE is IMPORTS sorts SORTS . SUBSORTS OPS MBS EQS endfm)
    = fmod TARGET is IMPORTS sorts SORTS . SUBSORTS OPS MBS EQS endfm .
endfm
mod CHILD-EFFECT-USER is
  protecting META-INTERPRETER .
  op me : -> Oid .
  op User : -> Cid .
  op reply:_ : Msg -> Attribute .
  vars X Y Z : Oid .
  var AS : AttributeSet .
  var N : RewriteCount .
  var T : Term .
  var TY : Type .
  rl < X : User | AS > createdInterpreter(X, Y, Z) =>
     < X : User | AS > insertModule(Z, X, upModule('SOURCE-EFFECT, false)) .
  rl < X : User | AS > insertedModule(X, Y) =>
     < X : User | AS > reduceTerm(Y, X, 'SOURCE-EFFECT, 'run.Res) .
  rl < X : User | AS > reducedTerm(X, Y, N, T, TY) =>
     < X : User | reply: reducedTerm(X, Y, N, T, TY), AS > quit(Y, X) .
endm"#,
        false,
    );
    assert!(
        !setup.output.contains("error in module") && !setup.output.contains("parse error"),
        "{}",
        setup.output
    );

    // Generic downModule reconstruction via renamed header uses MetaDescent's host_effects catalog.
    let rebuilt = session.eval(
        r#"reduce in REBUILD-EFFECT : metaReduce(
  rebuild('SOURCE-EFFECT-REBUILT, upModule('SOURCE-EFFECT, false)),
  'run.Res) ."#,
        false,
    );
    assert!(
        rebuilt.output.contains("'wrap['invoke['a.Arg]]"),
        "{}",
        rebuilt.output
    );

    // Child local interpreter inherits host_effects from parent Session.
    let child = session.eval(
        r#"erewrite in CHILD-EFFECT-USER :
  <> < me : User | none >
  createInterpreter(interpreterManager, me, none) ."#,
        false,
    );
    assert!(
        child.output.contains("'wrap['invoke['a.Arg]]"),
        "{}",
        child.output
    );
}
