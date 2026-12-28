//! A body that checks and left a row in another order than a written row
//! has is checked once more, with the row given its abilities sorted
//! (`Elaborator::rows_in_order`, `row_order` in `STITCHWORT_RETRY_METRICS`;
//! SW-7986). One second check for the whole body, however deep the rows
//! are nested; a body that failed gets one too, and is then reported as it
//! first failed: three checks for each one there was before, at most.

use stitchwort_core::{Icit, Term};
use stitchwort_driver::driver::Session;

use crate::diagnostics::error_codes;
use stitchwort_syntax::Diagnostic;

/// Stack for the thread the source is checked on, so that a debug build has
/// room as a release build does.
const STACK: usize = 64 << 20;

/// Loads `source` in a fresh session on a thread of its own, collecting the
/// retry outcome lines: its errors, and those lines.
fn load_collecting(source: &str) -> (Vec<Diagnostic>, Vec<String>) {
    let source = source.to_string();
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            stitchwort_elab::metrics::start_collecting();
            let loaded = session.load("test.sw", &source);
            let lines = stitchwort_elab::metrics::finish_collecting();
            (loaded.err().unwrap_or_default(), lines)
        })
        .unwrap()
        .join()
        .unwrap()
}

fn count(lines: &[String], outcome: &str) -> usize {
    let line = format!("retry row_order: {outcome}");
    lines.iter().filter(|l| **l == line).count()
}

/// `levels` local functions with no type written, each inside the last,
/// each performing `first` and then `second` and ending in `last`.
fn nested(levels: usize, first: &str, second: &str, last: &str) -> String {
    let mut source =
        String::from("import Std (Emit, State)\n\ndef nested: {State Nat, Emit Text} Nat :=\n");
    for level in 0..levels {
        let indent = "  ".repeat(level + 1);
        source += &format!("{indent}let level{level} := () =>\n");
        source += &format!("{indent}  {first}\n{indent}  {second}\n");
    }
    source += &format!("{}{last}\n", "  ".repeat(levels + 1));
    for level in (0..levels).rev() {
        source += &format!("{}level{level} ()\n", "  ".repeat(level + 1));
    }
    source
}

const PUT: &str = "State.put 1";
const EMIT: &str = "Emit.emit \"line\"";
/// The last line of a body that fails. Not a misspelt name, which ends the
/// tries.
const SLIP: &str = "1 + \"text\"";

/// `State` before `Emit` at every level: each function's row comes out as
/// `{State Nat, Emit Text}`, where a written row has `Emit` first. The body
/// is checked a second time once, not once per level, and that check is
/// the one kept.
#[test]
fn rows_out_of_order_cost_one_second_check_however_deep() {
    for levels in [3, 6, 9] {
        let (errors, lines) = load_collecting(&nested(levels, PUT, EMIT, "0"));
        assert!(errors.is_empty(), "{levels} levels: {errors:#?}");
        assert_eq!(count(&lines, "fired"), 1, "{levels} levels: {lines:#?}");
        assert_eq!(count(&lines, "rescued"), 1, "{levels} levels: {lines:#?}");
    }
}

/// `Emit` before `State`: the rows come out as a written row has them, and
/// nothing is checked again.
#[test]
fn rows_in_order_are_checked_once() {
    let (errors, lines) = load_collecting(&nested(9, EMIT, PUT, "0"));
    assert!(errors.is_empty(), "{errors:#?}");
    assert_eq!(count(&lines, "fired"), 0, "{lines:#?}");
}

/// A body that fails with its rows out of order is tried once with them
/// sorted, since the order may be what it failed by; here it isn't, so the
/// first check is run again and its error is the one reported. Three
/// checks for this body at any depth, not more with each level.
#[test]
fn a_body_that_fails_is_tried_once_more_and_reported_as_it_failed() {
    for levels in [3, 6, 9] {
        let (errors, lines) = load_collecting(&nested(levels, PUT, EMIT, SLIP));
        assert_eq!(error_codes(&errors), ["E-TYPE-MISMATCH"], "{errors:#?}");
        assert_eq!(count(&lines, "fired"), 1, "{levels} levels: {lines:#?}");
        assert_eq!(
            count(&lines, "failed again"),
            1,
            "{levels} levels: {lines:#?}"
        );
    }
}

/// A body that fails with its rows in order is checked once.
#[test]
fn a_body_that_fails_with_rows_in_order_is_checked_once() {
    let (errors, lines) = load_collecting(&nested(9, EMIT, PUT, SLIP));
    assert_eq!(error_codes(&errors), ["E-TYPE-MISMATCH"], "{errors:#?}");
    assert_eq!(count(&lines, "fired"), 0, "{lines:#?}");
}

/// A loop whose turn catches a `Fail` in a function that may itself fail:
/// the row argument of `Fail.toResult`, in `{Fail | e}`, comes out holding
/// `Fail` too. Given that whole row, the second check would be refused as
/// naming `Fail` twice, and the loop's row would stay out of order (SW-8287).
#[test]
fn a_handler_of_an_ability_around_it_does_not_undo_the_second_check() {
    let (errors, lines) = load_collecting(
        "import Std (Emit, Fail, State)

def counted (xs: List Nat): {Fail, Emit Text, State Nat} Nat :=
  xs.foldLeft 0 (total x =>
    State.put x
    Emit.emit \"seen\"
    match Fail.toResult (() => if State.get () = 3 then Fail.fail \"three\" else x) with
      | Ok n => total + n
      | Err _ => Fail.fail \"stopped\")
",
    );
    assert!(errors.is_empty(), "{errors:#?}");
    assert_eq!(count(&lines, "rescued"), 1, "{lines:#?}");
    assert_eq!(count(&lines, "failed again"), 0, "{lines:#?}");
}

/// A row variable that stands for known abilities is part of the row it is in:
/// `{Store | e}` with `{Timer}` for `e` prints as `{Store, Timer}`, and `{e}` as
/// `{Timer}` (SW-8781). A message that shows moves between rows prints such
/// types before they are computed.
#[test]
fn a_known_row_inside_a_row_prints_flat() {
    let source = "import Std (Nat)\nimport Std.Effect (Effects)\n\n\
                  ability Store where\n  put: Nat → {Store} ()\n\n\
                  ability Timer where\n  tick: () → {Timer} Nat\n\n\
                  def wide [e: Effects] (program: () → {Store | e} Nat) (rest: () → {e} Nat): Nat := 1\n\n\
                  def use (program: () → {Store, Timer} Nat) (rest: () → {Timer} Nat): Nat :=\n  \
                  wide program rest\n";
    let mut session = Session::new();
    session.load("test.sw", source).unwrap();
    let g = &session.elab.ev();
    let find = |name: &str| {
        let defs = g.env.defs();
        &defs[defs
            .iter()
            .rposition(|d| &**d.name() == name)
            .expect("declared")]
    };
    // The row that `use` gives `wide` for `e`.
    let wide = find("wide");
    let given = (find("use").body().expect("a body").subterms())
        .find_map(|(t, _)| match t {
            Term::App(f, row, Icit::Implicit)
                if matches!(f.strip_loc(), Term::Def(id) if g.def(*id).name() == wide.name()) =>
            {
                Some(Term::clone(row))
            }
            _ => None,
        })
        .expect("the call's row");
    let Term::Pi(_, Icit::Implicit, _, rest, _) = wide.ty().strip_loc() else {
        panic!("no row parameter");
    };
    let shown = stitchwort_core::pretty::term(g, &[], &rest.instantiate(g, &given).unwrap());
    assert_eq!(
        shown,
        "(() → {Store, Timer} Nat) → (() → {Timer} Nat) → Nat"
    );
}
