//! `Program::validate`: the checks lowering and the codec rely on.

use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_rt::ir::{Expr, GlobalKind, Program};
use stitchwort_rt::{Limits, decode, encode};

const STACK: usize = 256 * 1024 * 1024;

const SOURCE: &str = r#"import Std (IO, Nat, Text)

type Pair = { a: Nat, b: Nat }

def first: Pair → Nat
  | { a, .. } => a

def main(): {IO} () := IO.print (Nat.toText (first { a = 1, b = 2 }))
"#;

fn lowered() -> (Program, Limits) {
    let mut session = Session::for_stack(STACK);
    session.use_test_std_cache();
    session
        .load("test.sw", SOURCE)
        .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
    let main = session.main().expect("main");
    let limits = Limits::from_core(session.elab.options.limits);
    let program = crate::lower_unpruned(
        &session.elab.ev(),
        session.elab.options.limits,
        main.term(),
        main.row,
    )
    .expect("lowers");
    (program, limits)
}

/// Two globals of one name are rejected, naming it: native code declares a
/// symbol by name (SW-7294).
#[test]
fn two_globals_of_one_name_are_rejected() {
    with_stack(STACK, || {
        let (mut program, _) = lowered();
        assert_eq!(program.validate(), Ok(()));
        let name = program.globals[1].name.to_string();
        program.globals[0].name = program.globals[1].name.clone();
        let err = program.validate().expect_err("accepted a repeated name");
        assert!(
            err.contains(&format!("two globals are named {name}")),
            "{err}"
        );
    });
}

/// An arm that binds one field twice is rejected: `Unpack` moves the field
/// into the first slot and the second would read `Erased`.
#[test]
fn a_field_bound_twice_is_rejected() {
    with_stack(STACK, || {
        let (mut program, limits) = lowered();
        assert_eq!(program.validate(), Ok(()));
        let body = program
            .globals
            .iter_mut()
            .find_map(|g| match &mut g.kind {
                GlobalKind::Function { body, .. } => match &body.expr {
                    Expr::Match(_, _, arms) if arms.iter().any(|a| !a.fields.is_empty()) => {
                        Some(body)
                    }
                    _ => None,
                },
                _ => None,
            })
            .expect("a function whose body is a field-binding match");
        let Expr::Match(_, _, arms) = &mut body.expr else {
            unreachable!()
        };
        let arm = arms.first_mut().expect("an arm");
        let field = arm.fields.first().expect("a bound field").0;
        let slot = body.frame;
        body.frame += 1;
        arm.fields.push((field, slot));
        let err = program
            .validate()
            .expect_err("accepted a field bound twice");
        assert!(err.contains(&format!("binds field {field} twice")), "{err}");
        let err = decode(&encode(&program, &limits))
            .err()
            .expect("the codec accepted it");
        assert!(err.to_string().contains("binds field"), "{err}");
    });
}

/// A constructor the optimiser splits into `let`s is built from the slots
/// those bind, even when a field's `let` becomes an alias: here a projection
/// out of a parameter, whose `let` the match arm absorbs (SW-7390). The
/// split read the field's own slot, which nothing bound any more.
#[test]
fn a_split_constructor_names_the_fields_aliases() {
    use stitchwort_rt::ir::{Arm, Body, Global, Lambda, LambdaId, MatchKind, Reuse, TypeId};
    with_stack(STACK, || {
        let (mut program, _) = lowered();
        let pair = program
            .types
            .iter()
            .position(|t| t.name.ends_with("Pair"))
            .map(|i| TypeId(u32::try_from(i).expect("fits")))
            .expect("the Pair type");
        program.lambdas.push(Lambda {
            params: 1,
            captures: 0,
            body: Body {
                frame: 1,
                expr: Expr::Local(0),
            },
            dispatch: false,
            origin: None,
        });
        let lambda = LambdaId(u32::try_from(program.lambdas.len() - 1).expect("fits"));
        // fun p => let r = { closure, match p { { a, .. } => a } }; r
        let projection = Expr::Match(
            Box::new(Expr::Local(0)),
            MatchKind::Data(pair),
            vec![Arm {
                ctor: 0,
                fields: vec![(0, 2)],
                body: Expr::Local(2),
            }],
        );
        let record = Expr::Ctor(pair, 0, vec![Expr::Closure(lambda, Vec::new()), projection]);
        let def = program.globals[0].def;
        program.globals.push(Global {
            name: "Test.splitRecord".into(),
            def,
            kind: GlobalKind::Function {
                params: 1,
                body: Body {
                    frame: 3,
                    expr: Expr::Let(1, Box::new(record), Box::new(Expr::Local(1))),
                },
            },
            reuse: Reuse::None,
        });
        assert_eq!(program.validate(), Ok(()));
        let types = stitchwort_rt::opt::Types {
            bool_: None,
            comp: None,
            char_: None,
        };
        stitchwort_rt::opt::optimize(&mut program, types);
        assert_eq!(program.validate(), Ok(()));
    });
}
