//! What the goal has in place of a `match`'s scrutinee.
//!
//! `match h: f x y with` replaces `f x y` where the goal has it. Two
//! questions are asked of a goal that may have another call of `f`:
//!
//! - [`explained`]: a `match` failed, and the goal has no `f x y` but does
//!   have `f z y`. The error says so. It says what is the case, not that it
//!   is the cause.
//! - [`solve_holes`]: the scrutinee is written `f _ y`, and nothing else can
//!   say what the `_` is. It is what the one such call of the goal has there.
//!
//! Both come down to one search. The goal is read back folded, with the calls
//! that hide a call of `f` opened ([`crate::unfold_path`]), as the search as
//! written reads it ([`super::as_written`]); each call of `f` met is a
//! candidate, and it fits if the scrutinee, with an unknown in the open place,
//! unifies with it argument by argument and solves nothing made before the
//! scrutinee ([`Search::fit`]). For [`explained`] the open place is each
//! argument in turn, so the difference is always one argument, and the term
//! shown is the scrutinee as written with that argument changed.
//!
//! Every comparison is undone. Only [`solve_holes`] keeps a solution, once it
//! knows that there is exactly one.

use stitchwort_core::value::force;
use stitchwort_core::{Icit, Term, Value};
use stitchwort_syntax::ast::{Expr, MatchKind, Scrutinee};
use stitchwort_syntax::{Diagnostic, Span};

use super::{free_levels, parts, same};
use crate::check::{Ctx, Mark, Result, infer, insert};
use crate::kernel;
use crate::lift::replace_with;
use crate::rewrite::{Key, kernel_context, key, mentions_bound};
use crate::state::Later;
use crate::undo::Snapshot;

/// The most steps one search takes: a goal that needs more to be read is
/// left as it was: a failed `match` gets no note, and a `_` is said to be in
/// too large a goal.
const STEPS: u64 = 1_000_000;

/// The most arguments of a failed `match`'s scrutinee that are tried as the
/// one that differs.
const PLACES: usize = 12;

/// How deep in calls inside calls an argument may be to be tried:
/// `(jobById id).first.means way now` has `id` three deep.
const DEEPEST: usize = 3;

/// The calls a goal has, and the test of one against a scrutinee.
struct Search<'c, 'e> {
    cx: &'c mut Ctx<'e>,
    kcx: kernel::Ctx<'e>,
    /// The goal read back folded.
    goal: Term,
    /// The calls found so far, by what was looked for.
    found: Vec<(Key, Vec<Term>)>,
    /// How many unknowns there were before the scrutinee's own.
    first: usize,
}

impl<'c, 'e> Search<'c, 'e> {
    fn new(cx: &'c mut Ctx<'e>, goal: &Value, first: usize) -> Result<Search<'c, 'e>> {
        Ok(Search {
            kcx: kernel_context(cx)?,
            goal: cx.quote_folded(goal)?,
            cx,
            found: Vec::new(),
            first,
        })
    }

    /// The goal's calls headed as `scrutinee` is once it is evaluated, in
    /// `cx`'s context.
    fn calls(&mut self, scrutinee: &Term) -> Result<Vec<Term>> {
        let written = self.cx.quote_folded(&self.cx.eval(scrutinee)?)?;
        let Some(key @ (Key::Def(_, 1..) | Key::Var(_, 1..))) = key(&written, 0) else {
            return Ok(Vec::new());
        };
        if let Some((_, calls)) = self.found.iter().find(|(k, _)| *k == key) {
            return Ok(calls.clone());
        }
        let mut calls = Vec::new();
        collect(self.cx, &self.goal, &key, &mut calls)?;
        let level = self.cx.level();
        let relevant = match known_levels(&written, level) {
            // `f _ 3`: the call may be about any variable.
            known if known.is_empty() => (0..level).collect(),
            known => known,
        };
        let keys = [key.clone()];
        let any = |_: &mut Ctx<'e>, _: &Term, _: usize| Ok(true);
        let opened = crate::unfold_path::opened(self.cx, &self.goal, &keys, &relevant, &any)?;
        if let Some(opened) = opened {
            collect(self.cx, &opened, &key, &mut calls)?;
        }
        self.found.push((key, calls.clone()));
        Ok(calls)
    }

    /// `scrutinee`, of type `ty`, with its unknowns solved so that it is
    /// `call`. What that solved is undone unless `keep`.
    fn fit(
        &mut self,
        scrutinee: &Term,
        ty: &Value,
        call: &Term,
        keep: bool,
    ) -> Result<Option<Term>> {
        let cx = &mut *self.cx;
        let kcx = &mut self.kcx;
        let before = Snapshot::take(cx);
        let later = cx.e.attempt.later();
        let fits = (|| {
            // Values are compared at one type only.
            let (_, found) = kernel::without_glue(&cx.g(), || kernel::infer(kcx, call))?;
            if !crate::undo::unify(cx, &found, ty)? {
                return Ok(None);
            }
            let (a, b) = (cx.eval(scrutinee)?, cx.eval(call)?);
            if !crate::undo::unify_solving_arguments(cx, &a, &b)?
                || cx.e.attempt.later() != later
                || before.solved_since(cx).iter().any(|&m| m < self.first)
            {
                return Ok(None);
            }
            let solved = cx.e.zonk_keeping(scrutinee, cx.level(), &|_| true)?;
            Ok((!has_unknown(&solved)).then_some(solved))
        })();
        if !(keep && matches!(fits, Ok(Some(_)))) {
            before.restore(cx);
        }
        match fits {
            Err(e) if !crate::undo::fatal(&e) => Ok(None),
            fits => fits,
        }
    }

    /// Whether the goal has `scrutinee`, as it is or equal once computed.
    fn has(&mut self, scrutinee: &Term, ty: &Value) -> Result<bool> {
        for call in self.calls(scrutinee)? {
            if self.fit(scrutinee, ty, &call, false)?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Every call of the goal that `scrutinee`, with unknowns in it, fits
    /// argument by argument, with the scrutinee as it then is: each
    /// different one once. Not one it is only equal to once both are
    /// computed: `look xs.reverse True` is `look xs False` then, but nobody
    /// would look for it as that.
    fn fitting(&mut self, scrutinee: &Term, ty: &Value) -> Result<Vec<(Term, Term)>> {
        let mut out: Vec<(Term, Term)> = Vec::new();
        for call in self.calls(scrutinee)? {
            let Some(solved) = self.fit(scrutinee, ty, &call, false)? else {
                continue;
            };
            let written = self.cx.quote_folded(&self.cx.eval(&solved)?)?;
            if !self.same_arguments(&written, &call)? {
                continue;
            }
            let mut seen = false;
            for (_, other) in &out {
                seen = seen || self.alike(&solved, other)?;
            }
            if !seen {
                out.push((call, solved));
            }
        }
        Ok(out)
    }

    /// Whether `a` and `b` are calls of the same function with equal
    /// arguments.
    fn same_arguments(&self, a: &Term, b: &Term) -> Result<bool> {
        let ((f, xs), (h, ys)) = (a.spine(), b.spine());
        if !same(f, h) || xs.len() != ys.len() {
            return Ok(false);
        }
        for (x, y) in xs.iter().zip(ys) {
            if !(self.cx).conv_now(&self.cx.eval(x)?, &self.cx.eval(y)?)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether two calls written alike but for some arguments have equal
    /// arguments. Not whether they are equal: `f 1 y` and `f 2 y` are where
    /// `f` ignores its first argument, and are still two ways to fill `f _ y`.
    ///
    /// Depth: the calls' own, which are the source's.
    fn alike(&self, a: &Term, b: &Term) -> Result<bool> {
        if same(a, b) {
            return Ok(true);
        }
        let ((f, xs), (h, ys)) = (a.spine(), b.spine());
        if !xs.is_empty() && xs.len() == ys.len() && same(f, h) {
            for (x, y) in xs.iter().zip(ys) {
                if !self.alike(x, y)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        self.cx.conv_now(&self.cx.eval(a)?, &self.cx.eval(b)?)
    }

    /// `other`, which differs from `written` in one argument, with that
    /// argument as one would write it: a record that a function of its type's
    /// namespace makes of the argument written is that function's call. The
    /// goal has `{ way | orders = way.orders.drop 1 }` once computed, where
    /// the program and its reader have `way.asked`.
    ///
    /// Depth: the calls' own, which are the source's.
    fn named(&mut self, written: &Term, other: &Term) -> Result<Term> {
        if same(written, other) {
            return Ok(other.clone());
        }
        let ((f, xs), (h, ys)) = (written.spine(), other.spine_icit());
        if !xs.is_empty() && xs.len() == ys.len() && same(f, h) {
            let mut out = h.clone();
            for (x, (y, icit)) in xs.iter().zip(ys) {
                out = Term::app_icit(out, self.named(x, y)?, icit);
            }
            return Ok(out);
        }
        let g = self.cx.g();
        let Term::Ctor(data, ..) = h else {
            return Ok(other.clone());
        };
        if !self.cx.e.kernel.data(*data).record() {
            return Ok(other.clone());
        }
        let kcx = &mut self.kcx;
        let ty = kernel::without_glue(&g, || kernel::infer(kcx, written))?.1;
        let prefix = format!("{}.", self.cx.e.data_key(*data));
        let mut keys: Vec<String> = (self.cx.e.scope.keys())
            .filter(|k| k.strip_prefix(&prefix).is_some_and(|m| !m.contains('.')))
            .cloned()
            .collect();
        keys.sort();
        let value = self.cx.eval(other)?;
        for key in keys {
            let Some((crate::Global::Def(id), _)) = self.cx.e.scope.get(&key) else {
                continue;
            };
            let Term::Pi(_, Icit::Explicit, dom, cod, _) = g.def(id).ty().strip_loc() else {
                continue;
            };
            // Closed, as the first type of a signature is; and the result's
            // is the same one.
            if !same(dom, cod) || !self.cx.conv_now(&self.cx.eval(dom)?, &ty)? {
                continue;
            }
            let call = Term::app_icit(Term::Def(id), written.clone(), Icit::Explicit);
            if self.cx.conv_now(&self.cx.eval(&call)?, &value)? {
                return Ok(call);
            }
        }
        Ok(other.clone())
    }

    /// `scrutinee` with each explicit argument of its calls in turn made an
    /// unknown, if a variable is still written beside it: `n == 0` and `m ==
    /// 0` have only the number in common, which says nothing.
    ///
    /// Depth: `depth` counts down from [`DEEPEST`].
    fn opened(
        &mut self,
        scrutinee: &Term,
        beside: bool,
        depth: usize,
        out: &mut Vec<Term>,
    ) -> Result<()> {
        let (head, args) = scrutinee.spine_icit();
        if !matches!(head, Term::Def(_) | Term::Var(_)) {
            return Ok(());
        }
        let g = self.cx.g();
        let level = self.cx.level();
        let mentions: Vec<bool> = (args.iter())
            .map(|(a, icit)| *icit == Icit::Explicit && !free_levels(a, level).is_empty())
            .collect();
        let with = |i: usize, given: Term| {
            args.iter()
                .enumerate()
                .fold(head.clone(), |f, (j, (a, icit))| {
                    let a = if i == j { given.clone() } else { (*a).clone() };
                    Term::app_icit(f, a, *icit)
                })
        };
        let mut before = head.clone();
        for (i, (arg, icit)) in args.iter().enumerate() {
            let beside = beside || (mentions.iter().enumerate()).any(|(j, m)| *m && j != i);
            if *icit == Icit::Explicit {
                if depth > 0 {
                    let mut inside = Vec::new();
                    self.opened(arg, beside, depth - 1, &mut inside)?;
                    out.extend(inside.into_iter().map(|a| with(i, a)));
                }
                let kcx = &mut self.kcx;
                let of = kernel::without_glue(&g, || kernel::infer(kcx, &before))?.1;
                if beside && let Value::Pi(_, _, dom, _, _) = force(&g, of)? {
                    out.push(with(i, self.cx.fresh_meta_of(&dom)));
                }
            }
            before = Term::app_icit(before, (*arg).clone(), *icit);
        }
        Ok(())
    }
}

/// The calls in `term` with the key `key`, in `cx`'s context: not one that
/// mentions a variable `term` binds itself.
fn collect(cx: &Ctx, term: &Term, key: &Key, out: &mut Vec<Term>) -> Result<()> {
    let level = cx.level();
    for (t, under) in term.subterms() {
        if self::key(t, under).as_ref() != Some(key) || mentions_bound(t, under) {
            continue;
        }
        let call = replace_with(
            &cx.g(),
            t,
            level + under,
            &|l| Ok(Term::Var(level - 1 - l)),
            &|_, _| None,
        )?;
        if !out.iter().any(|seen| same(seen, &call)) {
            out.push(call);
        }
    }
    Ok(())
}

fn has_unknown(term: &Term) -> bool {
    term.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
}

/// The variables of `term`, by level, but not those an unknown in it is only
/// applied to because they are in scope.
fn known_levels(term: &Term, level: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut pending = vec![(term, 0)];
    while let Some((t, under)) = pending.pop() {
        if matches!(t.spine().0, Term::Meta(_)) {
            continue;
        }
        if let Term::Var(ix) = t
            && *ix >= under
        {
            out.push(level + under - 1 - ix);
        }
        t.for_each_child(|child, binders| pending.push((child, under + binders)));
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// `search` within [`STEPS`]: `None` where it needs more.
fn within_steps<T>(cx: &mut Ctx, search: impl FnOnce(&mut Ctx) -> Result<T>) -> Result<Option<T>> {
    let g = cx.g();
    match g.machine.budget.limited_work(STEPS, || search(cx)) {
        Err(e) if crate::undo::fatal(&e) && crate::undo::recoverable(cx, &e) => {
            crate::undo::recovered(cx);
            Ok(None)
        }
        done => done,
    }
}

/// `result`, or its error `e` from the `match` `expr` checked against `goal`,
/// saying for each scrutinee that the goal hasn't got that it has the same
/// call with one other argument, where it has. `mark` is the context the
/// `match` is in.
#[cold]
#[inline(never)]
pub(super) fn explained(
    cx: &mut Ctx,
    expr: &Expr,
    goal: &Value,
    mark: Mark,
    e: Diagnostic,
) -> Diagnostic {
    if crate::undo::fatal(&e) || cx.e.only_tested() || cx.e.decl.known_arms.failure_undone() {
        return e;
    }
    let (scrutinees, _, _, kind) = parts(expr);
    if !matches!(kind, MatchKind::Match) {
        return e;
    }
    cx.reset(mark);
    let before = Snapshot::take(cx);
    let noted = crate::Elaborator::unnoted_in(cx, |cx| {
        crate::check::only_tested(cx, |cx| {
            let mut noted = Vec::new();
            for s in scrutinees {
                let at = s.expr.span();
                if e.labels.iter().any(|label| label.span == at) {
                    continue;
                }
                if let Ok(Some(Some(text))) = within_steps(cx, |cx| near_miss(cx, s, goal)) {
                    noted.push((at, text));
                }
            }
            noted
        })
    });
    before.restore(cx);
    noted
        .into_iter()
        .fold(e, |e, (at, text)| e.with_label(at, text))
}

/// What to say of the scrutinee `s` if the goal hasn't got it, but has it
/// with one other argument.
fn near_miss(cx: &mut Ctx, s: &Scrutinee, goal: &Value) -> Result<Option<String>> {
    if matches!(s.expr, Expr::Var(_)) {
        return Ok(None);
    }
    let first = Snapshot::take(cx).metas();
    let (term, ty) = infer(cx, &s.expr)?;
    let (term, ty) = insert(cx, term, ty)?;
    let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
    if has_unknown(&term)
        || crate::patlet::proposition(cx, &ty)?
        || !crate::cases::is_proposition(cx, goal)?
    {
        return Ok(None);
    }
    let level = cx.level();
    let mut search = Search::new(cx, goal, first)?;
    // Found: the `match` replaces it.
    if search.has(&term, &ty)? {
        return Ok(None);
    }
    // A hypothesis has it: that is what the `match` is for.
    let written = search.cx.quote_folded(&search.cx.eval(&term)?)?;
    for l in 0..level {
        let ty = search.cx.quote_folded(&search.cx.types[l])?;
        if super::occurs(&written, &ty) {
            return Ok(None);
        }
    }
    let mut places = Vec::new();
    search.opened(&term, false, DEEPEST, &mut places)?;
    let mut others: Vec<Term> = Vec::new();
    for place in places.iter().take(PLACES) {
        for (_, other) in search.fitting(place, &ty)? {
            let mut seen = false;
            for o in others.iter() {
                seen = seen || search.alike(&other, o)?;
            }
            if !seen {
                others.push(search.named(&term, &other)?);
            }
        }
    }
    let cx = search.cx;
    Ok(some_of(cx, &others).map(|has| format!("not in the goal, which has {has}")))
}

/// `terms` for a message, two of them where there are more.
fn some_of(cx: &Ctx, terms: &[Term]) -> Option<String> {
    let shown = |t: &Term| format!("`{}`", cx.show_term(t));
    match terms {
        [] => None,
        [one] => Some(shown(one)),
        [one, two] => Some(format!("{} and {}", shown(one), shown(two))),
        [one, two, ..] => Some(format!("{}, {} and others", shown(one), shown(two))),
    }
}

/// The state before a named scrutinee is elaborated, for [`solve_holes`].
pub(super) struct Since {
    before: Snapshot,
    later: Later,
}

impl Since {
    pub(super) fn take(cx: &Ctx) -> Box<Since> {
        Box::new(Since {
            before: Snapshot::take(cx),
            later: cx.e.attempt.later(),
        })
    }

    /// Whether something may still solve `unsolved`, the unknowns of a
    /// scrutinee elaborated since, other than the goal: a check, an instance,
    /// a proof or a comparison of it that was put aside, a `rewrite` whose
    /// rule it is in, an unknown made before it, or a solution kept for the
    /// end. A proof counts too: which one it is says nothing of the call.
    ///
    /// Every doubt is a yes: then the `match` waits, and is refused in the
    /// end if nothing came of it. A wrong no refuses a program that checks.
    fn settled_later(&self, cx: &Ctx, unsolved: &[usize]) -> Result<bool> {
        let first = self.before.metas();
        for &m in unsolved {
            if m < first
                || cx.metas().metas.borrow()[m].fallback.is_some()
                || crate::unify::meta_mark(&cx.u(), m)?.is_proof()
            {
                return Ok(true);
            }
        }
        let attempt = &cx.e.attempt;
        let Later {
            queue: _,
            obligations: _,
            row_constraints,
            awaiting_helpers,
            kept_motives,
            drafts,
        } = attempt.later();
        // The comparisons are taken out and put back as they are retried, so
        // how many there are says nothing of which: any at all counts.
        Ok(row_constraints > 0
            || awaiting_helpers > 0
            || cx.e.decl.hole_log.borrow().is_some()
            || cx.e.row_open_since(first)
            || kept_motives > self.later.kept_motives
            || drafts > self.later.drafts
            || crate::queue::waiting_since(cx, self.later.queue)
            || (attempt.obligations.borrow().iter())
                .any(|ob| matches!(ob.meta.spine().0, Term::Meta(m) if *m >= first))
            || self.before.solved_since(cx).iter().any(|&m| m < first))
    }
}

/// Solves the `_`s written in a named scrutinee, elaborated as `term` of type
/// `ty` since `since`, by the one call of the goal that it fits. An error if
/// the goal has two different ones, or none.
///
/// Only where nothing else can solve them, so that a `_` that is worked out
/// later is what it always was. The alternatives can't: a `match` whose
/// scrutinee holds an unknown waits for it before it reads them
/// ([`super::blocker`]). What is left is what was put aside
/// ([`Since::settled_later`]). With none of it, such a `match` was always
/// refused in the end.
#[inline(never)]
pub(super) fn solve_holes(
    cx: &mut Ctx,
    since: &Since,
    term: &Term,
    ty: &Value,
    goal: &Value,
) -> Result<()> {
    let first = since.before.metas();
    if !(cx.e.attempt.written_holes.borrow().iter()).any(|&m| m >= first) {
        return Ok(());
    }
    let term = cx.e.zonk_keeping(term, cx.level(), &|_| true)?;
    let unsolved: Vec<usize> = (term.subterms())
        .filter_map(|(t, _)| match t {
            Term::Meta(m) => Some(*m),
            _ => None,
        })
        .collect();
    let written = |m: &usize| cx.e.attempt.written_holes.borrow().contains(m);
    let Some(hole) = unsolved.iter().copied().find(written) else {
        return Ok(());
    };
    if since.settled_later(cx, &unsolved)? {
        return Ok(());
    }
    let at: Span = cx.metas().metas.borrow()[hole].span;
    let error = Diagnostic::error("E-UNSOLVED", "can't work out what `_` stands for");
    let found = within_steps(cx, |cx| {
        let mut search = Search::new(cx, goal, first)?;
        let found = search.fitting(&term, ty)?;
        if let [(call, _)] = &found[..] {
            search.fit(&term, ty, call, true)?;
            return Ok(None);
        }
        // A goal still to be worked out, or that isn't a proposition, says
        // nothing yet: the `match` waits, as it did.
        let settled = !has_unknown(&search.goal);
        Ok((settled && crate::cases::is_proposition(cx, goal)?).then_some(found))
    });
    let found = match found {
        Ok(Some(Some(found))) => found,
        Ok(Some(None)) => return Ok(()),
        Ok(None) => {
            return Err(error
                .with_label(at, "the goal is too large to look for this in")
                .with_note("write out what stands there"));
        }
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => return Ok(()),
    };
    let calls: Vec<Term> = found.into_iter().map(|(_, solved)| solved).collect();
    Err(match some_of(cx, &calls) {
        Some(has) => error
            .with_label(at, format!("the goal has {has}"))
            .with_note("write out the one this `match` is on"),
        None => error
            .with_label(at, "nothing in the goal fits this")
            .with_note(format!(
                "a `_` in what a named `match` is on is worked out from the goal: `{}`",
                cx.show(goal)
            )),
    })
}
