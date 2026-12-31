//! What a message says of two calls that are shown alike, though a part of
//! them that isn't shown differs.
//!
//! - `(match s with …)` is a call of the `match`'s lifted helper, which takes
//!   the variables its arms may use beside what it tests ([`captured`],
//!   SW-7837).
//! - `(handle c with …)` is a fold over `c`, whose clauses are functions of
//!   the compiler's own ([`handlers`], SW-7937).
//!
//! Only parts outside every binder are looked at: the names of those in scope
//! are what a message can say. For display alone.

use stitchwort_core::ev::Ev;
use stitchwort_core::pretty::{self, Difference, NameScope};
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Elim, Head, conv, force};
use stitchwort_core::{Icit, Name, Term, Value};

use crate::check::{Ctx, Result};
use crate::matching::same;

/// The most nodes looked at in one term, and the most calls kept of one.
const NODES: usize = 50_000;
const CALLS: usize = 32;

/// The most captured variables that are named.
const NAMED: usize = 3;

/// The calls in `term`, outside every binder, that `which` picks.
fn calls(term: &Term, which: impl Fn(&Term) -> bool) -> Vec<&Term> {
    let mut found: Vec<&Term> = Vec::new();
    for (part, under) in term.subterms().take(NODES) {
        if under == 0 && found.len() < CALLS && which(part) {
            found.push(part);
        }
    }
    found
}

/// The note for `a` and `b`, two sides that aren't equal, where each has a
/// call of one `match` that tests the same and is given another value of a
/// variable its arms may use.
pub(crate) fn captured(cx: &Ctx, a: &Term, b: &Term) -> Option<String> {
    let g = cx.g();
    let columns = |t: &Term| match t.spine().0 {
        Term::Def(id) if g.def(*id).name().contains(".%match") => {
            g.shown.match_columns(*id).map(|columns| (*id, columns))
        }
        _ => None,
    };
    let whole = |t: &Term| matches!(t.strip_loc(), Term::App(..)) && columns(t).is_some();
    let others = calls(b, whole);
    for call in calls(a, whole) {
        let (id, tests) = columns(call)?;
        let args = call.spine().1;
        if args.len() != g.def(id).arity() || tests.is_empty() {
            continue;
        }
        for other in &others {
            let theirs = other.spine().1;
            if columns(other).is_none_or(|(i, _)| i != id) || theirs.len() != args.len() {
                continue;
            }
            let same_tests = (tests.iter())
                .all(|&t| (args.get(t).zip(theirs.get(t))).is_some_and(|(x, y)| same(x, y)));
            if !same_tests {
                continue;
            }
            let apart = captured_apart(cx, g.def(id).ty_value().clone(), &args, &theirs).ok()?;
            if apart.is_empty() {
                continue;
            }
            let tested: Vec<String> = (tests.iter())
                .map(|&t| format!("`{}`", cx.show_term(args[t])))
                .collect();
            return Some(format!(
                "the two `match`es are shown alike, but a `match` is also given what its arms may \
                 use, which isn't shown: {}. Split what it tests, {}, with a `match` of the \
                 proof's own, and each arm computes",
                crate::opaque::join_and(&apart, "and"),
                crate::opaque::join_and(&tested, "and"),
            ));
        }
    }
    None
}

/// The arguments of one helper of type `ty` in which `args` and `theirs`
/// differ, as "`searched` is `a` in one and `b` in the other". Not a proof's,
/// which make no difference, nor those with no name a program wrote.
fn captured_apart(
    cx: &Ctx,
    mut ty: Value,
    args: &[&Term],
    theirs: &[&Term],
) -> Result<Vec<String>> {
    let g = cx.g();
    let mut apart = Vec::new();
    for (x, y) in args.iter().zip(theirs) {
        let Value::Pi(name, icit, dom, cod, _) = force(&g, ty)? else {
            break;
        };
        if apart.len() < NAMED
            && !same(x, y)
            && icit == Icit::Explicit
            && !name.contains('%')
            && !crate::rewrite::is_proof_type(cx, &dom)?
        {
            let (x, y) = (cx.show_term(x), cx.show_term(y));
            if x != y {
                apart.push(format!("`{name}` is `{x}` in one and `{y}` in the other"));
            }
        }
        ty = cod.apply(&g, cx.eval(x)?)?;
    }
    Ok(apart)
}

/// The most layers of two values that [`first_apart`] goes into.
const LAYERS: usize = 1_000;

/// Where `a` and `b`, two sides that aren't equal, first differ, found without
/// reading either back whole: `["${date.text} x", ..texts ++ [""]] ++ rest`
/// computes to a list whose first item is too large to read, and the two sides
/// differ in what follows it (SW-9291). `None` where that is their outermost
/// layer, or where it takes too long to find.
pub(crate) fn first_apart(cx: &Ctx, a: &Value, b: &Value) -> Option<Difference> {
    crate::check::within_read_work(&cx.g(), || apart_within(cx, a, b))
        .ok()
        .flatten()
        .flatten()
}

fn apart_within(cx: &Ctx, a: &Value, b: &Value) -> Result<Option<Difference>> {
    let g = cx.g();
    // The two parts looked at, as written, and the nearest call around them.
    let mut parts = (a.clone(), b.clone());
    let mut within: Option<Value> = None;
    for layer in 0..LAYERS {
        let (x, y) = (force(&g, parts.0.clone())?, force(&g, parts.1.clone())?);
        let mut further = None;
        for (x, y) in inside(&x, &y) {
            if !conv(&g, cx.level(), x, y)? {
                further = Some((x.clone(), y.clone()));
                break;
            }
        }
        let Some(further) = further else {
            return Ok((layer > 0).then(|| Difference {
                left: cx.show(&parts.0),
                right: cx.show(&parts.1),
                within: within.map(|call| cx.show(&call)),
            }));
        };
        if matches!(x, Value::Neutral(..)) {
            within = Some(x);
        }
        parts = further;
    }
    Ok(None)
}

/// What `a` and `b`, computed, hold at the same places, if they are the same
/// constructor or calls of the same definition: not the arguments the compiler
/// fills in.
fn inside<'v>(a: &'v Value, b: &'v Value) -> Vec<(&'v Value, &'v Value)> {
    match (a, b) {
        (Value::Ctor(d, c, xs), Value::Ctor(e, k, ys))
            if d == e && c == k && xs.len() == ys.len() =>
        {
            xs.iter().zip(ys.iter()).collect()
        }
        (Value::Neutral(Head::Def(f), xs), Value::Neutral(Head::Def(h), ys))
            if f == h && xs.len() == ys.len() =>
        {
            (xs.iter().zip(ys.iter()))
                .filter_map(|pair| match pair {
                    (Elim::App(x, Icit::Explicit), Elim::App(y, Icit::Explicit)) => Some((x, y)),
                    _ => None,
                })
                .collect()
        }
        _ => Vec::new(),
    }
}

/// A proposition a goal shows: whose it is, for a message, and its terms, as
/// written and as computed.
pub(crate) struct Stated {
    pub(crate) whose: String,
    pub(crate) terms: Vec<Term>,
}

/// The note for a goal that shows two handlers alike which have started on the
/// same computation and answer differently: whose they are, and where their
/// clauses first differ.
pub(crate) fn handlers(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    stated: &[Stated],
    lines: &[String],
) -> Option<String> {
    let registry = g.env.registry();
    let started = |t: &Term| {
        let (head, args) = t.spine_icit();
        // Written `done call comp`, and before them what a fold over a delayed
        // computation takes ([`Builtin::FoldCompD`]).
        let takes = match head {
            Term::Def(id) if registry.is_def(Builtin::FoldComp, *id) => 3,
            Term::Def(id) if registry.is_def(Builtin::FoldD, *id) => 3,
            Term::Def(id) if registry.is_def(Builtin::FoldCompD, *id) => 5,
            _ => return false,
        };
        args.iter()
            .filter(|(_, icit)| *icit == Icit::Explicit)
            .count()
            == takes
    };
    let mut shown: Vec<(&str, String, &Term)> = Vec::new();
    for s in stated {
        for call in s.terms.iter().flat_map(|t| calls(t, started)) {
            let text = pretty::term_in(g, scope, names, call);
            if text.contains(" with …)") && lines.iter().any(|line| line.contains(&text)) {
                shown.push((&s.whose, text, call));
            }
        }
    }
    for (i, (whose, text, call)) in shown.iter().enumerate() {
        for (other, same_text, theirs) in &shown[i + 1..] {
            if text != same_text || same(call, theirs) {
                continue;
            }
            let found = pretty::first_difference_in(g, scope, names, call, theirs);
            let Some(Difference { left, right, .. }) = found else {
                continue;
            };
            if left == right || left == "…" || right == "…" {
                continue;
            }
            let place = match whose == other {
                true => format!("two handlers in {whose}"),
                false => format!("a handler in {whose} and one in {other}"),
            };
            return Some(format!(
                "{place} are shown alike and differ in their clauses: `{left}` in the first, \
                 `{right}` in the second"
            ));
        }
    }
    None
}
