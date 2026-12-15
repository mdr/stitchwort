//! `STITCHWORT_TRACE_UNIFY`, `STITCHWORT_TRACE_ROWS`,
//! `STITCHWORT_TRACE_MATCH` and `STITCHWORT_TRACE_REWRITE`: a stderr trace of what the unifier compares,
//! what the effect rows decide and what a proof `match` generalises (the
//! scrutinees, the proofs taken out, the motive and whether it is
//! well-formed), for finding out why an inference went the way it did (docs/testing.md, "Debugging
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

use stitchwort_core::collections::HashSet;
use stitchwort_core::value::{Elim, Head, Shared, Spine};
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

static MATCH: OnceLock<Switch> = OnceLock::new();

fn match_switch() -> &'static Switch {
    MATCH.get_or_init(|| Switch::read("STITCHWORT_TRACE_MATCH"))
}

static REWRITE: OnceLock<Switch> = OnceLock::new();

fn rewrite_switch() -> &'static Switch {
    REWRITE.get_or_init(|| Switch::read("STITCHWORT_TRACE_REWRITE"))
}

/// Whether any trace is on for some declaration: the elaborator then
/// keeps the name of the declaration it is checking, for the filters.
pub fn wanted() -> bool {
    unify_switch().on || rows_switch().on || match_switch().on || rewrite_switch().on
}

/// Whether the `rewrite` trace is on, for the declaration being checked.
#[inline]
pub(crate) fn rewrite_on() -> bool {
    let s = rewrite_switch();
    s.on && s.active()
}

/// A line of the `rewrite` trace.
pub(crate) fn rewrite_line(text: &str) {
    eprintln!("[rewrite] {text}");
}

/// Whether the proof `match` trace is on, for the declaration being
/// checked.
#[inline]
pub(crate) fn match_on() -> bool {
    let s = match_switch();
    s.on && s.active()
}

thread_local! {
    /// Which attempt at binding a `match`'s scrutinees is running, for the
    /// header the next [`match_attempt`] prints.
    static PASS: Cell<&'static str> = const { Cell::new("") };
}

/// Names the attempt about to bind a `match`'s scrutinees (`first`, `hidden
/// equation`, `proofs taken by place`, …). A store, so it is set without
/// checking the switch.
#[inline]
pub(crate) fn match_pass(pass: &'static str) {
    PASS.with(|p| p.set(pass));
}

/// `names` (the variables in scope, outermost first) followed by `under`,
/// the binders a term sits below, for printing it.
fn scope(names: &[Name], under: &[Name]) -> Vec<Name> {
    names.iter().chain(under).cloned().collect()
}

/// `term`, in the context `names` plus `under`.
pub(crate) fn match_term(
    g: &Ev,
    names: &[Name],
    under: &[Name],
    term: &stitchwort_core::Term,
) -> String {
    pretty::term(g, &scope(names, under), term)
}

/// `value`, in the context `names`, as the unifier's trace shows values.
pub(crate) fn match_value(g: &Ev, names: &[Name], value: &Value) -> String {
    if outside(names.len(), value) {
        return "…".into();
    }
    pretty::value(g, names, value)
}

/// A line of the proof `match` trace. Indented under its attempt's header.
pub(crate) fn match_line(text: &str) {
    eprintln!("[match]   {text}");
}

/// The header of an attempt: which pass it is, and what it matches on.
pub(crate) fn match_attempt(scrutinees: &[String]) {
    let pass = PASS.with(Cell::get);
    eprintln!("[match] attempt ({pass}) on {}", scrutinees.join(", "));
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

/// Whether reading `value` back with `level` variables in scope would meet a
/// variable outside them, which [`pretty::value`] refuses to do. A value can
/// come from a deeper context than the comparison it's printed in: a
/// metavariable's recorded type does, for instance. The printer walks
/// closures' environments, spines and shared parts, so this does too,
/// without forcing or applying anything.
fn outside(level: usize, value: &Value) -> bool {
    fn push_spine(spine: &Spine, work: &mut Vec<Value>) {
        for elim in spine.iter() {
            match elim {
                Elim::App(v, _) => work.push(v.clone()),
                Elim::Proj(..) => {}
                Elim::J {
                    motive, base, ends, ..
                } => {
                    work.push((**motive).clone());
                    work.push((**base).clone());
                    if let Some(ends) = ends {
                        work.extend([ends.ty.clone(), ends.x.clone(), ends.y.clone()]);
                    }
                }
            }
        }
    }

    fn push_shared(shared: &Shared, work: &mut Vec<Value>, seen: &mut HashSet<usize>) {
        if seen.insert(std::rc::Rc::as_ptr(shared.rc()) as usize) {
            work.push((**shared.rc()).clone());
        }
    }

    let mut seen: HashSet<usize> = HashSet::default();
    let mut work = vec![value.clone()];
    while let Some(value) = work.pop() {
        match &value {
            Value::Sort(_) | Value::Nat(_) | Value::Chars(_) | Value::Refl => {}
            Value::Pi(_, _, dom, cod, _) => {
                push_shared(dom, &mut work, &mut seen);
                if seen.insert(cod.env.as_ptr() as usize) {
                    work.extend(cod.env.iter().cloned());
                }
            }
            Value::Lam(_, _, body, _) => {
                if seen.insert(body.env.as_ptr() as usize) {
                    work.extend(body.env.iter().cloned());
                }
            }
            Value::Data(_, args) => work.extend(args.iter().cloned()),
            Value::Ctor(_, _, fields) => {
                if seen.insert(fields.as_ptr() as usize) {
                    work.extend(fields.iter().cloned());
                }
            }
            Value::NatAdd(_, base) => push_shared(base, &mut work, &mut seen),
            Value::Eq(ty, a, b) => {
                for part in [ty, a, b] {
                    push_shared(part, &mut work, &mut seen);
                }
            }
            Value::Neutral(head, spine) => {
                if let Head::Var(l, _, _) = head
                    && *l >= level
                    && !stitchwort_core::erase::is_erased(&value)
                {
                    return true;
                }
                if let Some(addr) = spine.shared_key()
                    && !seen.insert(addr as usize)
                {
                    continue;
                }
                push_spine(spine, &mut work);
            }
            Value::Call(_, spine, _) => {
                if let Some(addr) = spine.shared_key()
                    && !seen.insert(addr as usize)
                {
                    continue;
                }
                push_spine(spine, &mut work);
            }
            // A resumption's captured values aren't reachable here, and it
            // never reaches the unifier anyway.
            Value::Resumption(_) => return true,
        }
    }
    false
}

fn show(g: &Ev, level: usize, v: &Value) -> String {
    // An unsolved unknown shows as itself, `?7`, not as the type the
    // elaborator would search an instance of: a dictionary printed as its
    // type reads as a pair of equal sides and hides that the comparison
    // was about a metavariable (SW-6338).
    if let Value::Neutral(Head::Meta(m), _) = v
        && g.meta_solution(*m).is_none()
    {
        return format!("?{m}");
    }
    if outside(level, v) {
        return "…".into();
    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Elaborator;
    use crate::check::Ctx;
    use stitchwort_core::{Sort, Term};
    use stitchwort_syntax::{SourceMap, Span};

    fn span() -> Span {
        let mut sources = SourceMap::new();
        Span::point(sources.add("test", ""), 0)
    }

    /// An unsolved unknown of interface type prints as the unknown it is,
    /// not as the type instance search would look for (SW-6338).
    #[test]
    fn an_unsolved_dictionary_prints_as_an_unknown() {
        let e = Elaborator::new();
        let cx = Ctx::from_parts(&e, Vec::new(), Vec::new(), Vec::new(), span());
        let meta = cx.fresh_meta();
        let Term::Meta(m) = *meta.spine().0 else {
            panic!("an unknown")
        };
        cx.metas().set_meta_instance(m, Value::Sort(Sort::Type(0)));
        let value = cx.eval(&meta).expect("evaluates");
        assert_eq!(show(&e.ev(), 0, &value), format!("?{m}"));
    }
}
