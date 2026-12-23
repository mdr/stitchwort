//! The caps of the pass that carries a loop's record as its fields
//! (crates/rt/src/loop_records.rs), on programs built here. What it does to
//! checked programs is tested in `crates/native/tests/it/loop_records.rs`.

use stitchwort_core::{DataId, DefId};
use stitchwort_rt::ir::{
    Arm, Body, CtorInfo, Expr, FileShapes, Global, GlobalId, GlobalKind, MainRow, MatchKind,
    Program, Reuse, Shapes, TypeId, TypeInfo,
};
use stitchwort_rt::loop_records::{HELPER_DEPTH, MAX_COPIES, MIN_GROWTH, apply};

const PAIR: TypeId = TypeId(0);

fn id(g: usize) -> GlobalId {
    GlobalId(u32::try_from(g).expect("fits"))
}

fn function(name: String, params: u32, frame: u32, expr: Expr) -> Global {
    Global {
        name: name.into(),
        def: DefId(0),
        kind: GlobalKind::Function {
            params,
            body: Body { frame, expr },
        },
        reuse: Reuse::None,
    }
}

/// `match p { mk(a, b) => body }`, `a` and `b` in slots `at` and `at + 1`.
fn apart(p: u32, at: u32, body: Expr) -> Expr {
    Expr::Match(
        Box::new(Expr::Local(p)),
        MatchKind::Data(PAIR),
        vec![Arm {
            ctor: 0,
            fields: vec![(0, at), (1, at + 1)],
            body,
        }],
    )
}

/// `go(n, p) = match n { Zero => p, Succ m => match p { mk(a, b) =>
/// go(m, mk(b, first)) } }`, `first` being `a`, or `helper(p)`.
fn a_loop(own: usize, helper: Option<usize>) -> Global {
    let first = match helper {
        Some(h) => Expr::Call(id(h), vec![Expr::Local(1)]),
        None => Expr::Local(3),
    };
    let turn = Expr::Call(
        id(own),
        vec![
            Expr::Local(2),
            Expr::Ctor(PAIR, 0, vec![Expr::Local(4), first]),
        ],
    );
    let expr = Expr::Match(
        Box::new(Expr::Local(0)),
        MatchKind::Nat,
        vec![
            Arm {
                ctor: 0,
                fields: vec![],
                body: Expr::Local(1),
            },
            Arm {
                ctor: 1,
                fields: vec![(0, 2)],
                body: apart(1, 3, turn),
            },
        ],
    );
    function(format!("loop{own}"), 2, 5, expr)
}

fn program(globals: Vec<Global>) -> Program {
    let zero = 0;
    Program {
        globals,
        lambdas: Vec::new(),
        types: vec![TypeInfo {
            data: DataId(0),
            name: "Pair".into(),
            record: true,
            ctors: vec![CtorInfo {
                name: "mk".into(),
                fields: vec!["a".into(), "b".into()],
                #[cfg(feature = "value-census")]
                enum_fields: vec![false; 2],
            }],
        }],
        entry: Body {
            frame: 0,
            expr: Expr::Erased,
        },
        main_row: MainRow::IO,
        shapes: Shapes {
            false_: zero,
            true_: zero,
            none: zero,
            some: zero,
            nil: zero,
            cons: zero,
            pair: zero,
            char_: zero,
            unit: zero,
            done: zero,
            call: zero,
            bind_node: zero,
            row_empty: zero,
            left: zero,
            right: zero,
            recur: zero,
            sig_map: zero,
            print: zero,
            read_line: zero,
            read_all: zero,
            console: zero,
            keys_mode: zero,
            read_bytes: zero,
            write: zero,
            random_seed: zero,
            args: zero,
            print_error: zero,
            host: zero,
            wire_absent: zero,
            wire_number: zero,
            wire_words: zero,
            wire_items: zero,
            wire_bytes: zero,
            bytes_buffered: zero,
            console_record: zero,
            stop: zero,
            files: FileShapes::NONE,
        },
    }
}

/// The names of the copies `apply` makes, after checking that the program
/// it leaves is well formed.
fn copies(mut program: Program) -> Vec<String> {
    let before = program.globals.len();
    let mut partial = vec![false; before];
    apply(&mut program, &mut partial);
    program.validate().expect("well formed");
    assert_eq!(partial.len(), program.globals.len());
    (program.globals[before..].iter())
        .map(|g| g.name.to_string())
        .collect()
}

/// A constant of `nodes` nodes, so that the cap on growth is far off.
fn padding(nodes: usize) -> Global {
    let expr = Expr::Closure(
        stitchwort_rt::ir::LambdaId(0),
        vec![Expr::Erased; nodes - 1],
    );
    let kind = GlobalKind::Constant {
        body: Body { frame: 0, expr },
    };
    Global {
        kind,
        ..function("padding".into(), 0, 0, Expr::Erased)
    }
}

/// `program`, with the lambda [`padding`] makes a closure of.
fn padded(mut globals: Vec<Global>, nodes: usize) -> Program {
    globals.push(padding(nodes));
    let mut program = program(globals);
    program.lambdas.push(stitchwort_rt::ir::Lambda {
        params: 1,
        captures: u32::try_from(nodes - 1).expect("fits"),
        body: Body {
            frame: 1,
            expr: Expr::Erased,
        },
        dispatch: false,
        origin: None,
    });
    program
}

#[test]
fn copies_stop_at_the_most_for_a_program() {
    let loops = |n: usize| (0..n).map(|i| a_loop(i, None)).collect::<Vec<_>>();
    assert_eq!(copies(padded(loops(3), 100_000)).len(), 3);
    let most = copies(padded(loops(MAX_COPIES + 50), 100_000));
    assert_eq!(most.len(), MAX_COPIES);
    // Each loop has at least 8 nodes, so a small program stops sooner.
    let small = copies(program(loops(MAX_COPIES + 50)));
    assert!(small.len() > 10, "{}", small.len());
    assert!(small.len() * 8 <= MIN_GROWTH, "{}", small.len());
}

/// `helper1` passes the record to `helper2`, and so on to the last, which
/// takes it apart.
fn a_chain(helpers: usize) -> Vec<Global> {
    let mut globals = vec![a_loop(0, Some(1))];
    for h in 1..=helpers {
        let body = if h == helpers {
            apart(0, 1, Expr::Local(2))
        } else {
            Expr::Call(id(h + 1), vec![Expr::Local(0)])
        };
        globals.push(function(format!("helper{h}"), 1, 3, body));
    }
    globals
}

#[test]
fn a_record_is_followed_only_so_deep() {
    let deepest = HELPER_DEPTH as usize;
    assert_eq!(copies(program(a_chain(deepest))).len(), 1 + deepest);
    assert_eq!(copies(program(a_chain(deepest + 1))), Vec::<String>::new());
}

/// A helper that comes back to the loop would need the record there.
#[test]
fn a_helper_that_reaches_the_loop_is_refused() {
    let again = Expr::Call(id(0), vec![Expr::Local(1), Expr::Local(0)]);
    let back = apart(0, 1, apart_of(again));
    let globals = vec![a_loop(0, Some(1)), function("back".into(), 1, 5, back)];
    assert_eq!(copies(program(globals)), Vec::<String>::new());
}

/// A field of what `e` gives.
fn apart_of(e: Expr) -> Expr {
    Expr::Match(
        Box::new(e),
        MatchKind::Data(PAIR),
        vec![Arm {
            ctor: 0,
            fields: vec![(0, 3), (1, 4)],
            body: Expr::Local(3),
        }],
    )
}

/// The helper is written in the loop. Its second argument binds a variable
/// of its own, which mustn't take the slot of the first argument's.
#[test]
fn a_helper_is_written_in_with_arguments_that_bind_variables() {
    let nested = |s: u32| {
        Expr::Let(
            s,
            Box::new(Expr::Ctor(PAIR, 0, vec![Expr::Local(3), Expr::Local(4)])),
            Box::new(Expr::Ctor(PAIR, 0, vec![Expr::Local(s), Expr::Local(s)])),
        )
    };
    let mut the_loop = a_loop(0, Some(1));
    let GlobalKind::Function { body, .. } = &mut the_loop.kind else {
        unreachable!()
    };
    body.frame = 6;
    let add = |e: &mut Expr| {
        if let Expr::Call(g, args) = e
            && *g == id(1)
        {
            args.extend([nested(5), nested(5)]);
        }
    };
    each_mut(&mut body.expr, &add);
    let both = Expr::Ctor(PAIR, 0, vec![Expr::Local(1), Expr::Local(2)]);
    let helper = function("helper".into(), 3, 5, apart(0, 3, both));
    assert_eq!(copies(program(vec![the_loop, helper])).len(), 2);
}

/// Calls `f` on `e` and all in it, of the forms the loops here have.
fn each_mut(e: &mut Expr, f: &impl Fn(&mut Expr)) {
    f(e);
    match e {
        Expr::Call(_, a) | Expr::Ctor(_, _, a) => a.iter_mut().for_each(|x| each_mut(x, f)),
        Expr::Match(_, _, arms) => arms.iter_mut().for_each(|a| each_mut(&mut a.body, f)),
        _ => {}
    }
}
