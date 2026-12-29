//! A body's `match`es admitted early, after an attempt at the body failed
//! (`Elaborator::preadmit`), and the attempt that drafts them afresh
//! instead (`Preadmitted::declining`, crates/elab/src/lift.rs).

use stitchwort_driver::driver::Session;

use crate::diagnostics::error_codes;
use stitchwort_syntax::Diagnostic;

/// Stack for the thread the source is checked on, so that a debug build has
/// room as a release build does.
const STACK: usize = 64 << 20;

/// Loads `source` in a fresh session on a thread of its own, collecting the
/// retry outcome lines (`STITCHWORT_RETRY_METRICS`): its errors, and those
/// lines.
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

/// The first attempt fails at `wrong`, and the clause lambda, finished
/// before it, is admitted early. The second calls it where its ability row
/// (`apply`'s `e`) isn't known yet, so the comparison waits, and fails at
/// `wrong` again with nothing more to admit. Since it waited, a third
/// attempt drafts the lambda afresh, as if it hadn't been admitted, before
/// the error is reported. The program uses no library, whose own
/// declarations would add retry lines.
///
/// Once the body has failed for good, `both_branches` checks it again for the
/// mistakes below `wrong`, with the same attempts inside: the count is of
/// those before that.
///
/// The comparison here waits in the attempt's own elaboration, not only in
/// a trial undone around it (SW-6882's case, which no program was found to
/// reach), so this holds with or without an undo restoring
/// `Preadmitted::deferred`.
#[test]
fn an_attempt_that_called_an_admitted_match_before_its_row_was_known_is_followed_by_one_declining_it()
 {
    let (errors, lines) = load_collecting(
        "def apply (p: Nat → {e} Bool) (n: Nat): {e} Bool := p n\n\
         \n\
         def probe (n: Nat): Bool :=\n  \
           let ok := apply (match | Zero => True | Succ _ => False) n\n  \
           let wrong: 1 = 2 := byComputing\n  \
           ok\n",
    );
    assert_eq!(error_codes(&errors), ["E-REFL"], "{errors:#?}");
    let fired = |site: &str| {
        let line = format!("retry {site}: fired");
        (lines.iter())
            .take_while(|l| *l != "retry both_branches: fired")
            .filter(|l| **l == line)
            .count()
    };
    // The second attempt (after the admission) and the third (declining).
    assert_eq!(fired("local_retries"), 2, "{lines:#?}");
}

/// The same body with a named function in place of the lambda: nothing is
/// admitted, so the first failure is the only attempt.
#[test]
fn a_failed_attempt_with_no_match_to_admit_is_not_retried() {
    let (errors, lines) = load_collecting(
        "def apply (p: Nat → {e} Bool) (n: Nat): {e} Bool := p n\n\
         \n\
         def isZero: Nat → Bool\n  \
           | Zero => True\n  \
           | Succ _ => False\n\
         \n\
         def probe (n: Nat): Bool :=\n  \
           let ok := apply isZero n\n  \
           let wrong: 1 = 2 := byComputing\n  \
           ok\n",
    );
    assert_eq!(error_codes(&errors), ["E-REFL"], "{errors:#?}");
    assert!(
        !lines.iter().any(|l| l.starts_with("retry local_retries:")),
        "{lines:#?}"
    );
}
