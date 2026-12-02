//! `STITCHWORT_TRACE_UNIFY` and `STITCHWORT_TRACE_ROWS`: a stderr trace of
//! what the unifier compares and what the effect rows decide, for finding
//! out why an inference went the way it did (docs/testing.md, "Debugging
//! inference").
//!
//! Each variable is `1` (or any other flag value) to trace every
//! declaration, or a name to trace only while a declaration whose label
//! contains it is checked (`STITCHWORT_TRACE_UNIFY=Fold.compose`). Each is
//! read once; with it unset every hook is a load of a cached flag, and
//! nothing is formatted.
//!
//! The unifier's trace indents by nesting: a pair's parts, and a comparison
//! nested inside another, are one level deeper than the pair that made them.

use std::cell::Cell;
use std::sync::OnceLock;

use stitchwort_core::{Ev, Name, Value, pretty};

/// One switch: whether it is on, and the declaration filter, if it has one.
struct Switch {
    on: bool,
    filter: Option<String>,
}

impl Switch {
    fn read(var: &str) -> Switch {
        let value = std::env::var(var).unwrap_or_default();
        match value.as_str() {
            "" | "0" | "false" => Switch {
                on: false,
                filter: None,
            },
            "1" | "true" | "yes" | "all" => Switch {
                on: true,
                filter: None,
            },
            name => Switch {
                on: true,
                filter: Some(name.to_string()),
            },
        }
    }

    /// Whether the switch is on and the declaration being checked passes
    /// its filter.
    fn active(&self) -> bool {
        self.on
            && self.filter.as_ref().is_none_or(|f| {
                stitchwort_core::budget::with_current_declaration(|d| {
                    d.is_some_and(|d| d.contains(f.as_str()))
                })
            })
    }
}

static UNIFY: OnceLock<Switch> = OnceLock::new();
static ROWS: OnceLock<Switch> = OnceLock::new();

fn unify_switch() -> &'static Switch {
    UNIFY.get_or_init(|| Switch::read("STITCHWORT_TRACE_UNIFY"))
}

fn rows_switch() -> &'static Switch {
    ROWS.get_or_init(|| Switch::read("STITCHWORT_TRACE_ROWS"))
}

/// Whether either trace is on for some declaration: the elaborator then
/// keeps the name of the declaration it is checking, for the filters.
pub fn wanted() -> bool {
    unify_switch().on || rows_switch().on
}

/// Whether the unifier's trace is on for some declaration: nested
/// comparisons then keep their depth ([`Nested`]).
#[inline]
pub(crate) fn unify_wanted() -> bool {
    unify_switch().on
}

/// Whether the unifier's trace is on, for the declaration being checked.
#[inline]
pub(crate) fn unify_on() -> bool {
    let s = unify_switch();
    s.on && s.active()
}

/// Whether the row trace is on, for the declaration being checked.
#[inline]
pub(crate) fn rows_on() -> bool {
    let s = rows_switch();
    s.on && s.active()
}

thread_local! {
    /// How deeply comparisons are nested, outside the current run's own
    /// work list.
    static NESTING: Cell<usize> = const { Cell::new(0) };
    /// The depth of the pair being compared, for the lines that report
    /// what it solved.
    static HERE: Cell<usize> = const { Cell::new(0) };
}

/// A comparison nested inside another, for as long as this lives: its
/// pairs start one level below the pair that began it.
pub(crate) struct Nested(Option<(usize, usize)>);

impl Nested {
    #[inline]
    pub(crate) fn enter() -> Nested {
        if !unify_switch().on {
            return Nested(None);
        }
        let here = HERE.with(Cell::get);
        let before = NESTING.with(|n| n.replace(here + 1));
        Nested(Some((before, here)))
    }
}

impl Drop for Nested {
    fn drop(&mut self) {
        if let Some((nesting, here)) = self.0 {
            NESTING.with(|n| n.set(nesting));
            HERE.with(|h| h.set(here));
        }
    }
}

/// The depth a run's first pair is at.
pub(crate) fn base_depth() -> usize {
    NESTING.with(Cell::get)
}

/// Sets the depth `solved` lines are printed at.
pub(crate) fn set_here(depth: usize) {
    HERE.with(|h| h.set(depth));
}

fn names(level: usize) -> Vec<Name> {
    (0..level).map(|i| format!("x{i}").into()).collect()
}

fn show(g: &Ev, level: usize, v: &Value) -> String {
    pretty::value(g, &names(level), v)
}

fn line(depth: usize, text: &str) {
    eprintln!(
        "[unify] {:indent$}{text}",
        "",
        indent = depth.saturating_sub(1) * 2
    );
}

/// A pair about to be compared, with `level` variables in scope (named
/// `x0`, `x1`, … in order).
pub(crate) fn compare(g: &Ev, depth: usize, level: usize, a: &Value, b: &Value) {
    line(
        depth,
        &format!("{} ≟ {}", show(g, level, a), show(g, level, b)),
    );
}

/// How the pair most recently printed was resolved.
pub(crate) fn resolved(depth: usize, how: &str) {
    line(depth, &format!("=> {how}"));
}

/// A pair put aside, to compare again if something is solved meanwhile.
pub(crate) fn put_aside(g: &Ev, depth: usize, level: usize, a: &Value, b: &Value) {
    line(
        depth,
        &format!(
            "   postponed (stuck on an unknown): {} ≟ {}",
            show(g, level, a),
            show(g, level, b)
        ),
    );
}

/// Metavariable `m` solved with `value`, `level` variables in scope.
pub(crate) fn solved(g: &Ev, level: usize, m: usize, value: &Value) {
    line(
        HERE.with(Cell::get),
        &format!("   solved ?{m} := {}", show(g, level, value)),
    );
}

/// A row decision, with no nesting.
pub(crate) fn row(text: &str) {
    eprintln!("[rows] {text}");
}

/// [`row`] for a decision about two values: prints them with `what`.
pub(crate) fn row_values(g: &Ev, level: usize, what: &str, a: &Value, b: &Value) {
    row(&format!(
        "{what}: {} ≟ {}",
        show(g, level, a),
        show(g, level, b)
    ));
}

/// [`row`] for a decision about one value.
pub(crate) fn row_value(g: &Ev, level: usize, what: &str, v: &Value) {
    row(&format!("{what}: {}", show(g, level, v)));
}
