//! The retry counts of a call whose lambdas are held for its goal
//! (`fallback_holding_lambdas`, `held_whole` / `held_first` / `held_lambda`
//! in `STITCHWORT_RETRY_METRICS`; docs/proposals/retry-cost.md §4 (5)).
//! Holding must never reject what the ordinary order accepts: a held
//! failure is followed by the ordinary order, and these tests see its
//! outcome.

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

const PARSER: &str = "import Std (Char, List, Parse)\n\
    \n\
    def p(): {Parse Char} List Nat :=\n  \
      let x0 := Parse.nat()\n  \
      let x1 := Parse.nat()\n  \
      [x0, x1]\n\
    \n\
    def Spec (read: List Char) (made: List Nat): Prop := made.length = 2\n\
    \n";

fn count(lines: &[String], site: &str, outcome: &str) -> usize {
    let line = format!("retry {site}: {outcome}");
    lines.iter().filter(|l| **l == line).count()
}

/// A chain that checks is accepted by the held order alone: no held retry
/// fires.
#[test]
fn a_chain_the_held_order_accepts_has_no_held_retry() {
    let (errors, lines) = load_collecting(&format!(
        "{PARSER}theorem readsP: Parse.Reads p Spec := Parse.readsThen Parse.readsNat (r0 x0 h0 =>\n  \
           Parse.readsThen Parse.readsNat (r1 x1 h1 => Parse.readsDone [x0, x1] byComputing))\n"
    ));
    assert!(errors.is_empty(), "{errors:#?}");
    for site in ["held_whole", "held_first", "held_lambda"] {
        assert_eq!(count(&lines, site, "fired"), 0, "{site}: {lines:#?}");
    }
}

/// A slip inside the last lambda fails the held order inside a lambda, and
/// the ordinary order, run after it, fails too: each held retry that
/// fires is followed by a failure, none by a rescue. If a program ever
/// shows a rescue here, holding rejected what the ordinary order accepts.
/// The slip isn't a misspelt name, which ends the tries.
#[test]
fn a_slip_inside_a_held_lambda_is_not_rescued_by_the_ordinary_order() {
    let (errors, lines) = load_collecting(&format!(
        "{PARSER}theorem readsP: Parse.Reads p Spec := Parse.readsThen Parse.readsNat (r0 x0 h0 =>\n  \
           Parse.readsThen Parse.readsNat (r1 x1 h1 => Parse.readsDone [x0, \"b\"] byComputing))\n"
    ));
    assert_eq!(error_codes(&errors), ["E-TYPE-MISMATCH"], "{errors:#?}");
    let fired = count(&lines, "held_lambda", "fired");
    assert!(fired > 0, "{lines:#?}");
    assert_eq!(count(&lines, "held_lambda", "rescued"), 0, "{lines:#?}");
    assert_eq!(
        count(&lines, "held_lambda", "failed again"),
        fired,
        "{lines:#?}"
    );
}
