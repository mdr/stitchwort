//! `STITCHWORT_CASES_RESTS`: what `cases` does where it would split what is
//! left of an unknown program a second time on the way to one case (SW-8870).
//!
//! `count` has it go on as if there were no early look inside
//! (`cases::inside_early`), and prints a line for each try that made such a
//! split and how it ended, which says what the early look would cost or save;
//! `off` only has it go on. It isn't in the check cache's key: use `--no-cache`.

use std::cell::Cell;
use std::sync::OnceLock;

use crate::check::Ctx;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    On,
    Off,
    Count,
}

fn mode() -> Mode {
    static MODE: OnceLock<Mode> = OnceLock::new();
    *MODE.get_or_init(
        || match std::env::var("STITCHWORT_CASES_RESTS").as_deref() {
            Ok("count") => Mode::Count,
            Ok("off") => Mode::Off,
            _ => Mode::On,
        },
    )
}

/// Whether the first try goes on at such a split.
pub(crate) fn off() -> bool {
    mode() != Mode::On
}

/// Whether lines are printed, so that the declaration's name is to be kept.
pub(crate) fn counting() -> bool {
    mode() == Mode::Count
}

thread_local! {
    /// The steps at the first such split of the try being made.
    static FIRST: Cell<Option<u64>> = const { Cell::new(None) };
}

/// A try before it began: the steps then, and what the one around it met.
pub(crate) struct Begun {
    steps: u64,
    outer: Option<u64>,
}

pub(crate) fn begin(cx: &Ctx) -> Option<Begun> {
    counting().then(|| Begun {
        steps: cx.g().machine.budget.total_work(),
        outer: FIRST.take(),
    })
}

/// Such a split is made.
pub(crate) fn again(cx: &Ctx) {
    if counting() && FIRST.get().is_none() {
        FIRST.set(Some(cx.g().machine.budget.total_work()));
    }
}

/// The try `name` ended.
pub(crate) fn end(cx: &Ctx, begun: Option<Begun>, name: &str, closed: bool) {
    let Some(Begun { steps, outer }) = begun else {
        return;
    };
    if let Some(at) = FIRST.replace(outer) {
        let inner = if cx.cases.as_ref().is_some_and(|run| run.is_inner()) {
            ", in another's `t`"
        } else {
            ""
        };
        stitchwort_core::budget::with_current_declaration(|decl| {
            eprintln!(
                "[rests] {}: try ({name}{inner}) {} after {} steps, its second such split at {}",
                decl.unwrap_or("?"),
                if closed { "CLOSED" } else { "failed" },
                cx.g().machine.budget.total_work() - steps,
                at - steps,
            );
        });
    }
}
