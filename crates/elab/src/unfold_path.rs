//! The middle step of the searches of `match`, `cases`, `rewrite` and the
//! transport along a `match`'s equation (docs/proposals/partial-unfold.md):
//! the target as written, with only the calls on the path to an occurrence
//! hidden inside them unfolded.
//!
//! The search as written ([`crate::matching`]'s and [`crate::rewrite`]'s
//! `as_written`) finds nothing where the term is only inside a call kept
//! folded, and the search after it reads the whole target back unfolded, so
//! the arms (or the next goal) have every definition unfolded: a
//! `Parse.Follows` around two parsers becomes the runs of both, already
//! applied to a state. [`opened`] reads the target back folded and walks it,
//! arguments before bodies:
//!
//! 1. A subterm the site's own test accepts ([`Oracle`]) is an occurrence,
//!    and is kept as it is.
//! 2. A call `f a₁ … aₙ` has its arguments walked first. If none of them,
//!    outside the occurrences found in them, mentions a variable the term
//!    looked for mentions, its unfolding can't hold a further occurrence
//!    (definitions are closed), and it is kept. Otherwise it is unfolded one
//!    step ([`unfold_once`]), read back folded and walked; if that finds an
//!    occurrence, the call is on the path and the unfolding replaces it,
//!    and otherwise the call is kept, its unfolding thrown away.
//! 3. Anything else is walked part by part.
//!
//! In step 2, where every term looked for is a call (or a definition), a
//! call is opened only if one of their definitions can be reached from it:
//! from its own definition's body, or from a definition its arguments
//! mention (a function passed in), following the definitions each body
//! mentions. Otherwise its unfolding, at any depth, never calls them, so it
//! can't hold an occurrence. Without this, a call whose arguments mention
//! the variable but which builds something unrelated (`Board.ofGrid grid`,
//! looking for `(Board.ofGrid grid).asConstraintProblem.deduce`) spent the
//! walk's [`MAX_TRIES`] opening its own calls before the one on the path
//! was reached, and the search fell back to reading the whole target back
//! unfolded (SW-6765).
//!
//! So `Follows (() => rowStart … lower second) …`, looking for `lower &&
//! isSome Colon second`, opens `rowStart` (its arguments mention `lower`),
//! finds the scrutinee as its `if`'s condition, and keeps `Follows` folded:
//! its arguments then mention `lower` only inside the occurrence.
//!
//! The result is a term convertible with the target, which the caller hands
//! to the search as written in place of the target read back folded: every
//! check that search makes (agreement with the usual search, no copy left
//! hidden, today's instance, the motive's type) is made on it unchanged, and
//! any failure falls back to the usual search. A call already being opened
//! further out is not opened again inside itself, so a recursive definition
//! is opened once on each path, and at most [`MAX_TRIES`] calls are opened
//! in all.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::value::{eval, unfold_once};
use stitchwort_core::{DefId, Ev, Icit, Term, Value};
use stitchwort_syntax::Diagnostic;

use crate::check::{Ctx, Result, quote_folded};
use crate::known_arms::{Fate, undone_if_failed};
use crate::lift::{replace_with, replace_with_under};
use crate::rewrite::{Key, key, mentions_bound};

thread_local! {
    /// Set while a `rewrite` or `match` is elaborated again without the
    /// step ([`without`], [`retried`]).
    static OFF: Cell<bool> = const { Cell::new(false) };
    /// How many results of the step have been kept on this thread.
    static KEPT: Cell<u64> = const { Cell::new(0) };
}

/// Whether the step may run: not inside [`without`].
pub(crate) fn enabled() -> bool {
    !OFF.with(Cell::get)
}

/// How many of the step's results have been kept on this thread so far, to
/// tell whether an attempt used it.
pub(crate) fn kept() -> u64 {
    KEPT.with(Cell::get)
}

/// Counts a result of the step that its caller kept.
pub(crate) fn note_kept() {
    KEPT.with(|k| k.set(k.get() + 1));
}

/// `f` with the step off, as before it existed. The switch is put back even
/// if `f` panics: a test sweep or the command line catches the panic and
/// goes on checking other files on the same thread, which must not find the
/// step still off.
pub(crate) fn without<T>(f: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            OFF.with(|o| o.set(self.0));
        }
    }
    let _restore = Restore(OFF.with(|o| o.replace(true)));
    f()
}

/// `once`, and if it fails after a result of the step was kept during it,
/// `once` again from where it started with the step off, as before the step
/// existed; that second outcome stands, success or error. `retrying` runs
/// just before the second attempt (it prints the metrics line).
///
/// A site's checks see only its own step, but what it leaves is partly
/// folded, and something later in the same `rewrite` or `match` (a later
/// rule, an arm, the term after `then`) can fail on it where it passed on
/// the computed goal (SW-4419, docs/proposals/partial-unfold.md §3). So a
/// `rewrite` or `match` that checked before the step still checks. Running
/// out of resources is passed on, not retried. A retry inside a retry has
/// the step off already, so nesting costs at most one extra attempt per
/// level.
pub(crate) fn retried<T>(
    cx: &mut Ctx,
    mut once: impl FnMut(&mut Ctx) -> Result<T>,
    retrying: impl FnOnce(),
) -> Result<T> {
    if !enabled() {
        return once(cx);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let written = cx.written_goal.clone();
    let before = kept();
    let first = undone_if_failed(cx, Fate::UndoneIfUnfolded(before), &mut once);
    match first {
        Err(e) if !crate::undo::fatal(&e) && kept() > before => {
            snapshot.restore(cx);
            cx.written_goal = written;
            retrying();
            let _noted = crate::progress::retrying(cx.e, &e);
            let fired = crate::retries::fire(crate::retries::Site::UnfoldPath, None, &e);
            let result = without(|| once(cx));
            fired.outcome(&result);
            result
        }
        done => done,
    }
}

/// Whether a candidate, under the given number of binders of the target, is
/// an occurrence: the site's own comparison, which leaves the context as it
/// found it. In the context's own lifetime, so that it can keep what it
/// builds from the context between calls (a kernel context).
pub(crate) type Oracle<'o, 'e> = dyn Fn(&mut Ctx<'e>, &Term, usize) -> Result<bool> + 'o;

/// The calls one walk may unfold, whether or not they turn out to be on the
/// path: each costs an unfolding, a read-back and a walk of it.
const MAX_TRIES: usize = 64;

/// The type of the annotation that marks an occurrence during the walk:
/// never a real unknown, and stripped before the term is returned.
const OCCURRENCE: usize = usize::MAX - 1;

/// `target` (read back folded, in `cx`'s context) with the calls on the path
/// to an occurrence unfolded, as the module describes; `None` if there are
/// none, so that the result would be `target` itself. `keys` are the heads
/// worth asking `oracle` about, and `relevant` the levels of the variables
/// that the terms looked for mention.
pub(crate) fn opened<'e>(
    cx: &mut Ctx<'e>,
    target: &Term,
    keys: &[Key],
    relevant: &[usize],
    oracle: &Oracle<'_, 'e>,
) -> Result<Option<Term>> {
    let level = cx.level();
    let mut is_relevant = vec![false; level];
    for &l in relevant {
        if l < level {
            is_relevant[l] = true;
        }
    }
    if !is_relevant.iter().any(|&r| r) {
        return Ok(None);
    }
    let g = cx.g();
    let heads = keys
        .iter()
        .map(|k| match k {
            Key::Def(id, _) => Some(*id),
            _ => None,
        })
        .collect::<Option<Vec<_>>>();
    let walk = Walk {
        cx: RefCell::new(cx),
        keys,
        heads,
        reaches: RefCell::new(Default::default()),
        relevant: is_relevant,
        oracle,
        level,
        opening: RefCell::new(Vec::new()),
        opened: Cell::new(0),
        tries: Cell::new(0),
        error: RefCell::new(None),
    };
    let walked = walk.walk(target, 0)?;
    if walk.opened.get() == 0 {
        return Ok(None);
    }
    let stripped = replace_with(
        &g,
        &walked,
        level,
        &|l| Ok(Term::Var(level - 1 - l)),
        &|t, _| marked(t).cloned(),
    )?;
    debug_assert!(
        !stripped
            .subterms()
            .any(|(t, _)| matches!(t, Term::Meta(OCCURRENCE))),
        "an occurrence's mark survived the walk"
    );
    Ok(Some(stripped))
}

struct Walk<'c, 'e, 'k, 'o> {
    cx: RefCell<&'c mut Ctx<'e>>,
    keys: &'k [Key],
    /// The definitions heading the terms looked for, when every one is a
    /// definition's call: only a call that can reach one is opened.
    heads: Option<Vec<DefId>>,
    /// Whether each definition met so far can reach one of [`Walk::heads`].
    reaches: RefCell<HashMap<DefId, bool>>,
    /// By level, below `level`.
    relevant: Vec<bool>,
    oracle: &'o Oracle<'o, 'e>,
    level: usize,
    /// The definitions whose calls are being opened, outermost first.
    opening: RefCell<Vec<DefId>>,
    /// Calls opened and kept open: on the path.
    opened: Cell<usize>,
    tries: Cell<usize>,
    error: RefCell<Option<Diagnostic>>,
}

impl Walk<'_, '_, '_, '_> {
    /// `term`, under `under` binders of the target, walked: its occurrences
    /// marked ([`OCCURRENCE`]), the calls on the path to one unfolded.
    fn walk(&self, term: &Term, under: usize) -> Result<Term> {
        let g = self.cx.borrow().g();
        let level = self.level;
        let walked = replace_with_under(
            &g,
            term,
            level,
            under,
            &|l| Ok(Term::Var(level - 1 - l)),
            &|t, under| self.visit(t, under),
        );
        if let Some(e) = self.error.take() {
            return Err(e);
        }
        walked
    }

    fn visit(&self, t: &Term, under: usize) -> Option<Term> {
        if self.error.borrow().is_some() {
            return Some(t.clone());
        }
        let found = (|| -> Result<Option<Term>> {
            if let Some(k) = key(t, under)
                && self.keys.contains(&k)
                && !mentions_bound(t, under)
            {
                let mut cx = self.cx.borrow_mut();
                if (self.oracle)(&mut cx, t, under)? {
                    return Ok(Some(mark(t)));
                }
            }
            if let (Term::Def(id), _) = t.spine()
                && matches!(t.strip_loc(), Term::App(..))
            {
                return self.call(*id, t, under).map(Some);
            }
            Ok(None)
        })();
        match found {
            Ok(found) => found,
            Err(e) => {
                *self.error.borrow_mut() = Some(e);
                Some(t.clone())
            }
        }
    }

    /// The call `t` of `id`, under `under` binders: its arguments walked,
    /// then opened if it is on the path.
    fn call(&self, id: DefId, t: &Term, under: usize) -> Result<Term> {
        let mut args: Vec<(&Term, Icit)> = Vec::new();
        let mut node = t.strip_loc();
        while let Term::App(f, a, i) = node {
            args.push((a, *i));
            node = f.strip_loc();
        }
        args.reverse();
        let mut walked = Vec::with_capacity(args.len());
        for (a, i) in args {
            walked.push((self.walk(a, under)?, i));
        }
        let mentions = walked.iter().any(|(a, _)| self.mentions(a, under));
        let mut call = Term::Def(id);
        for (a, i) in walked {
            call = Term::App(Rc::new(call), Rc::new(a), i);
        }
        if !mentions
            || self.tries.get() >= MAX_TRIES
            || self.opening.borrow().contains(&id)
            || !self.may_reach(id, &call)
        {
            return Ok(call);
        }
        self.tries.set(self.tries.get() + 1);
        let (opened_id, body) = {
            let cx = self.cx.borrow();
            let g = cx.g();
            let mut env = cx.env.clone();
            env.extend((0..under).map(|k| Value::var_unmarked(self.level + k)));
            let Value::Call(opened_id, spine, _) = eval(&g, &env, &call)? else {
                return Ok(call);
            };
            let step = unfold_once(&g, opened_id, spine)?;
            (opened_id, quote_folded(&g, self.level + under, &step)?)
        };
        // Both the call as written and the one it evaluated to: they differ
        // for a definition that is another's call.
        self.opening.borrow_mut().extend([id, opened_id]);
        let inside = self.walk(&body, under);
        {
            let mut opening = self.opening.borrow_mut();
            let kept = opening.len() - 2;
            opening.truncate(kept);
        }
        let inside = inside?;
        if !inside.subterms().any(|(t, _)| marked(t).is_some()) {
            return Ok(call);
        }
        self.opened.set(self.opened.get() + 1);
        Ok(inside)
    }

    /// Whether the call `call` of `id` may unfold to a call of one of
    /// [`Walk::heads`]: one of them is reachable from `id` or from a
    /// definition the arguments mention. Always, when the terms looked for
    /// aren't all calls.
    fn may_reach(&self, id: DefId, call: &Term) -> bool {
        let Some(heads) = &self.heads else {
            return true;
        };
        let mut starts = vec![id];
        starts.extend(call.subterms().filter_map(|(t, _)| match t {
            Term::Def(d) => Some(*d),
            _ => None,
        }));
        starts.into_iter().any(|start| self.reaches(start, heads))
    }

    /// Whether one of `heads` is `start` or mentioned in the body of a
    /// definition reachable from it through the bodies' mentions.
    fn reaches(&self, start: DefId, heads: &[DefId]) -> bool {
        let g = self.cx.borrow().g();
        reaches(&g, &mut self.reaches.borrow_mut(), start, heads)
    }

    /// Whether `t`, under `under` binders of the target, mentions a relevant
    /// variable outside the occurrences marked in it.
    fn mentions(&self, t: &Term, under: usize) -> bool {
        // A work list: a term read back can nest too deeply to recurse.
        let mut pending = vec![(t, under)];
        while let Some((t, under)) = pending.pop() {
            if marked(t).is_some() {
                continue;
            }
            if let Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) = t
                && *ix >= under
                && *ix - under < self.level
                && self.relevant[self.level - 1 - (ix - under)]
            {
                return true;
            }
            t.for_each_child(|child, binders| pending.push((child, under + binders)));
        }
        false
    }
}

/// Whether one of `heads` is `start` or mentioned in the body of a definition
/// reachable from it through the bodies' mentions. `known` keeps the answers
/// for these `heads`.
fn reaches(g: &Ev, known: &mut HashMap<DefId, bool>, start: DefId, heads: &[DefId]) -> bool {
    if let Some(&known) = known.get(&start) {
        return known;
    }
    let mut seen = HashSet::default();
    let mut pending = vec![start];
    let mut found = false;
    while let Some(d) = pending.pop() {
        if heads.contains(&d) || known.get(&d) == Some(&true) {
            found = true;
            break;
        }
        if !seen.insert(d) {
            continue;
        }
        if let Some(body) = g.def(d).computing_body() {
            pending.extend(body.subterms().filter_map(|(t, _)| match t {
                Term::Def(other) => Some(*other),
                _ => None,
            }));
        }
    }
    known.insert(start, found);
    found
}

/// Whether some call in one of `targets` may unfold, at any depth, to a call
/// of one of `heads`: always where a target holds an unknown, whose solution
/// may.
pub(crate) fn may_hold<'t>(
    g: &Ev,
    targets: impl IntoIterator<Item = &'t Term>,
    heads: &[DefId],
) -> bool {
    let mut known = HashMap::default();
    targets.into_iter().any(|target| {
        target.subterms().any(|(t, _)| match t {
            Term::Def(d) => reaches(g, &mut known, *d, heads),
            Term::Meta(_) => true,
            _ => false,
        })
    })
}

fn mark(t: &Term) -> Term {
    Term::Ann(Rc::new(t.clone()), Rc::new(Term::Meta(OCCURRENCE)))
}

/// The occurrence `t` marks, if it is a mark.
fn marked(t: &Term) -> Option<&Term> {
    match t {
        Term::Ann(e, ty) if matches!(**ty, Term::Meta(OCCURRENCE)) => Some(e),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{enabled, without};

    /// A panic inside [`without`] leaves the step on for whatever the thread
    /// checks next (SW-6103).
    #[test]
    fn the_step_is_back_on_after_a_panic_inside_without() {
        let caught = std::panic::catch_unwind(|| without(|| panic!("inside")));
        assert!(caught.is_err());
        assert!(enabled());
    }
}
