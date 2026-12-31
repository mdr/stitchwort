//! The arms that the error for a missing case says to write with
//! `arithmetic` (SW-9285) check once they are written.

use stitchwort_driver::at::offset_at;
use stitchwort_driver::driver::Session;
use stitchwort_driver::fixes::fixes_of;
use stitchwort_syntax::Diagnostic;

const PROGRAM: &str = include_str!("../../../../examples/reject/missing-arm-by-arithmetic.sw");

fn errors(text: &str) -> (Session, Vec<Diagnostic>) {
    let mut session = Session::new();
    let errors = session.load("missing-arm.sw", text).err();
    (session, errors.unwrap_or_default())
}

/// Every arm that the errors offer is written, those with a `?` too, which is
/// a goal and no error.
#[test]
fn the_arms_that_arithmetic_is_said_to_prove_check() {
    let (session, found) = errors(PROGRAM);
    assert_eq!(found.len(), 5, "{found:#?}");
    let mut edits = Vec::new();
    for error in &found {
        let fix = (fixes_of(&session.sources, error).into_iter())
            .next()
            .expect("the arms to add");
        edits.extend(fix.edits);
    }
    let mut text = PROGRAM.to_string();
    edits.sort_by_key(|e| (e.range[0], e.range[1]));
    for edit in edits.iter().rev() {
        let [from_line, from, to_line, to] = edit.range;
        let at = offset_at(PROGRAM, from_line, from)..offset_at(PROGRAM, to_line, to);
        text.replace_range(at, &edit.new_text);
    }
    assert_eq!(text.matches("=> arithmetic").count(), 4, "{text}");
    assert_eq!(text.matches("=> ?").count(), 2, "{text}");
    let (_, left) = errors(&text);
    assert!(left.is_empty(), "{text}\n{left:#?}");
}
