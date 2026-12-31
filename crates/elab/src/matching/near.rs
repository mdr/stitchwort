//! What the goal has in place of a `match`'s scrutinee.
//!
//! `match h: f x y with` replaces `f x y` where the goal has it. Where a
//! `match` failed, and the goal has no `f x y` but does have `f z y`, the
//! error says so ([`explained`]). It says what is the case, not that it is
//! the cause.
//!
//! The goal is read back folded, with the calls that hide a call of `f`
//! opened ([`crate::unfold_path`]), as the search as written reads it
//! ([`super::as_written`]); each call of `f` met is a candidate, and it fits
//! if the scrutinee, with an unknown in the open place, unifies with it
//! argument by argument and solves nothing made before the scrutinee
//! ([`Search::fit`]). The open place is each argument in turn, so the
//! difference is always one argument, and the term shown is the scrutinee as
//! written with that argument changed. Every comparison is undone.
//!
//! A goal that was computed has the call opened, and an unknown in it can't be
//! read off. There the arguments that the functions of an argument's own type
//! make of it are tried, `way.asked` for `way` ([`Search::changed`]).
//!
//! A test `a < b` is a proposition, and a `match` on it is on the `Bool` that
//! decides it. A goal has either: the proposition where the program's `if` is
//! still as written, what the decision computes to where a step before it was
//! computed. So both are looked for ([`decided`]). A test of what the program
//! reads is in neither form while the read is still to come; it is there once
//! the goal is computed as far as it can be, which is then its next decision
//! ([`Search::waits_for`]).
//!
//! `STITCHWORT_TRACE_NEAR` prints what a search looked at, and why it says
//! nothing (docs/testing.md, "Debugging inference").

use stitchwort_core::value::{Elim, Head, eval, force};
use stitchwort_core::{DefId, Icit, Term, Value};
use stitchwort_syntax::ast::{Alt, Expr, MatchKind};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use super::{free_levels, parts, same};
use crate::check::{Ctx, Mark, Result, infer, insert};
use crate::kernel;
use crate::lift::replace_with;
use crate::rewrite::{Key, kernel_context, key, mentions_bound};
use crate::said_where::Asked;
use crate::trace;
use crate::undo::Snapshot;

/// The most steps one search takes: a goal that needs more to be read is
/// left as it was, with no note.
const STEPS: u64 = 3_000_000;

/// The most arguments of a failed `match`'s scrutinee that are tried as the
/// one that differs.
const PLACES: usize = 12;

/// How deep in calls inside calls an argument may be to be tried:
/// `(jobById id).first.means way now` has `id` three deep.
const DEEPEST: usize = 3;

/// How many calls in a row [`Search::named`] writes a record as: the fifth
/// read of a handler is answered `way.asked.asked.asked.asked`.
const CHAIN: usize = 5;

/// How many in a row [`Search::changed`] tries, each against every call.
const TRIED: usize = 3;

/// The most later `match`es tried as the one that the goal waits for.
const LATER: usize = 12;

/// The most definitions of a program that [`Search::program`] reads.
const CALLED: usize = 200;

/// How many such rows of one length [`Search::chains`] goes on from.
const CHAINS: usize = 100;

/// A scrutinee with one argument made an unknown.
struct Place {
    term: Term,
    /// The unknown, as it stands in `term`.
    open: Term,
    /// Its type.
    ty: Value,
    /// The argument that was there.
    written: Term,
}

/// The calls a goal has, and the test of one against a scrutinee.
struct Search<'c, 'e> {
    cx: &'c mut Ctx<'e>,
    kcx: kernel::Ctx<'e>,
    /// The goal read back folded; `None` where it is too large for that.
    goal: Option<Term>,
    /// The calls found so far, by what was looked for.
    found: Vec<(Key, Vec<Term>)>,
    /// What the goal waits for ([`Search::waits_for`]), once it has been
    /// worked out: one more call that the goal has.
    next: Option<Term>,
    /// How many unknowns there were before the scrutinee's own.
    first: usize,
}

impl<'c, 'e> Search<'c, 'e> {
    fn new(cx: &'c mut Ctx<'e>, goal: &Value, first: usize) -> Result<Search<'c, 'e>> {
        let goal = match cx.quote_folded(goal) {
            Ok(goal) => {
                trace::near(cx, || {
                    let nodes = goal.subterms().count();
                    format!("  goal of {nodes} nodes: {}", cut(&shown(cx, &goal)))
                });
                Some(goal)
            }
            Err(e) if crate::undo::recoverable(cx, &e) => {
                trace::near(cx, || format!("  goal too large to read: {}", e.message));
                crate::undo::recovered(cx);
                None
            }
            Err(e) => return Err(e),
        };
        Ok(Search {
            kcx: kernel_context(cx)?,
            goal,
            cx,
            found: Vec::new(),
            next: None,
            first,
        })
    }

    /// The goal's calls headed as `scrutinee` is once it is evaluated, in
    /// `cx`'s context.
    fn calls(&mut self, scrutinee: &Term) -> Result<Vec<Term>> {
        let written = self.cx.quote_folded(&self.cx.eval(scrutinee)?)?;
        let Some(key @ (Key::Def(_, 1..) | Key::Var(_, 1..))) = key(&written, 0) else {
            trace::near(self.cx, || {
                format!("  {} is no call to look for", shown(self.cx, &written))
            });
            return Ok(Vec::new());
        };
        let next = (self.next.clone()).filter(|next| self::key(next, 0).as_ref() == Some(&key));
        if let Some((_, calls)) = self.found.iter().find(|(k, _)| *k == key) {
            return Ok(calls.iter().cloned().chain(next).collect());
        }
        let Some(goal) = &self.goal else {
            return Ok(next.into_iter().collect());
        };
        let mut calls = Vec::new();
        collect(self.cx, goal, &key, &mut calls)?;
        let as_written = calls.len();
        let level = self.cx.level();
        let relevant = match known_levels(&written, level) {
            // `f _ 3`: the call may be about any variable.
            known if known.is_empty() => (0..level).collect(),
            known => known,
        };
        let keys = [key.clone()];
        let any = |_: &mut Ctx<'e>, _: &Term, _: usize| Ok(true);
        let (opened, stopped) =
            crate::unfold_path::opened_or_stopped(self.cx, goal, &keys, &relevant, &any)?;
        if let Some(opened) = opened {
            collect(self.cx, &opened, &key, &mut calls)?;
        }
        trace::near(self.cx, || {
            let more = match stopped {
                true => format!(
                    "; stopped after opening {} calls, so there may be others",
                    crate::unfold_path::MAX_TRIES
                ),
                false => String::new(),
            };
            format!(
                "  calls of {}: {as_written} in the goal, {} more once the calls that hide them \
                 are opened{more}",
                shown(self.cx, written.spine().0),
                calls.len() - as_written
            )
        });
        self.found.push((key, calls.clone()));
        calls.extend(next);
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
        let queued = crate::queue::queued(cx);
        // For the trace: what the comparison came to.
        let mut came_to = "of another type";
        let fits = (|| {
            // Values are compared at one type only.
            let (_, found) = kernel::without_glue(&cx.g(), || kernel::infer(kcx, call))?;
            if !crate::undo::unify(cx, &found, ty)? {
                return Ok(None);
            }
            let (a, b) = (cx.eval(scrutinee)?, cx.eval(call)?);
            came_to = "different";
            if !crate::undo::unify_solving_arguments(cx, &a, &b)? {
                return Ok(None);
            }
            came_to = "equal only if something put aside is";
            if crate::queue::queued(cx) != queued {
                return Ok(None);
            }
            came_to = "equal only if an unknown of the program's is solved";
            if before.solved_since(cx).iter().any(|&m| m < self.first) {
                return Ok(None);
            }
            let solved = cx.e.zonk_keeping(scrutinee, cx.level(), &|_| true)?;
            came_to = match has_unknown(&solved) {
                true => "fits, but leaves an unknown",
                false => "fits",
            };
            Ok((!has_unknown(&solved)).then_some(solved))
        })();
        if !(keep && matches!(fits, Ok(Some(_)))) {
            before.restore(cx);
        }
        trace::near(cx, || {
            let came_to = match &fits {
                Err(e) => failure(e),
                Ok(_) => came_to.to_string(),
            };
            let (of, call) = (shown(cx, scrutinee), shown(cx, call));
            format!("    {} with the goal's {}: {came_to}", cut(&of), cut(&call))
        });
        match fits {
            Err(e) if !crate::undo::fatal(&e) => Ok(None),
            fits => fits,
        }
    }

    /// Whether the goal has `scrutinee`, as it is or equal once computed.
    fn has(&mut self, scrutinee: &Term, ty: &Value) -> Result<bool> {
        // Those the goal shows first: opening its calls costs more.
        let written = self.cx.quote_folded(&self.cx.eval(scrutinee)?)?;
        let mut shown = Vec::new();
        if let Some(goal) = &self.goal
            && let Some(key @ (Key::Def(_, 1..) | Key::Var(_, 1..))) = key(&written, 0)
        {
            collect(self.cx, goal, &key, &mut shown)?;
        }
        for call in &shown {
            if self.fit(scrutinee, ty, call, false)?.is_some() {
                return Ok(true);
            }
        }
        for call in self.calls(scrutinee)? {
            if !shown.iter().any(|s| same(s, &call))
                && self.fit(scrutinee, ty, &call, false)?.is_some()
            {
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
                trace::near(self.cx, || {
                    "      but its arguments differ: equal only once computed".into()
                });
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
        if !matches!(h, Term::Ctor(..)) {
            return Ok(other.clone());
        }
        let value = self.cx.eval(other)?;
        for call in self.chains(written, CHAIN)? {
            if self.cx.conv_now(&self.cx.eval(&call)?, &value)? {
                return Ok(call);
            }
        }
        Ok(other.clone())
    }

    /// What the functions of a record's own type, from the type to itself,
    /// make of `written`, up to `most` of them in a row: `way.asked`,
    /// `way.next`, `way.asked.asked`, the fewest first. None if `written` is
    /// no record.
    fn chains(&mut self, written: &Term, most: usize) -> Result<Vec<Term>> {
        let g = self.cx.g();
        let kcx = &mut self.kcx;
        let ty = kernel::without_glue(&g, || kernel::infer(kcx, written))?.1;
        let Value::Data(data, _) = force(&g, ty.clone())? else {
            return Ok(Vec::new());
        };
        if !self.cx.e.kernel.data(data).record() {
            return Ok(Vec::new());
        }
        let prefix = format!("{}.", self.cx.e.data_key(data));
        let mut keys: Vec<String> = (self.cx.e.scope.keys())
            .filter(|k| k.strip_prefix(&prefix).is_some_and(|m| !m.contains('.')))
            .cloned()
            .collect();
        keys.sort();
        let mut steps = Vec::new();
        for key in keys {
            let Some((crate::Global::Def(id), _)) = self.cx.e.scope.get(&key) else {
                continue;
            };
            let Term::Pi(_, Icit::Explicit, dom, cod, _) = g.def(id).ty().strip_loc() else {
                continue;
            };
            // Closed, as the first type of a signature is; and the result's
            // is the same one.
            if same(dom, cod) && self.cx.conv_now(&self.cx.eval(dom)?, &ty)? {
                steps.push(Term::Def(id));
            }
        }
        let mut out = Vec::new();
        let mut last = vec![written.clone()];
        for _ in 0..most {
            last = (last.iter())
                .flat_map(|of| steps.iter().map(move |step| (step, of)))
                .take(CHAINS)
                .map(|(step, of)| Term::app_icit(step.clone(), of.clone(), Icit::Explicit))
                .collect();
            out.extend(last.iter().cloned());
        }
        Ok(out)
    }

    /// `scrutinee`, of type `ty`, with one argument changed as
    /// [`Search::chains`] says, where the goal has that: for each call of the
    /// goal the first that is equal to it, two at the most.
    fn changed(&mut self, places: &[Place], ty: &Value) -> Result<Vec<Term>> {
        let mut out = Vec::new();
        let mut met: Vec<Term> = Vec::new();
        for place in places {
            for argument in self.chains(&place.written, TRIED)? {
                let changed = filled(&place.term, &place.open, &argument);
                for call in self.calls(&changed)? {
                    if met.iter().any(|m| same(m, &call))
                        || self.fit(&changed, ty, &call, false)?.is_none()
                    {
                        continue;
                    }
                    met.push(call);
                    if !out.iter().any(|o| same(o, &changed)) {
                        out.push(changed.clone());
                    }
                    if out.len() == 2 {
                        return Ok(out);
                    }
                }
            }
        }
        Ok(out)
    }

    /// `on`, what the goal waits for ([`Search::waits_for`]), as `term`, of
    /// type `ty`, with one call in it exchanged for a call of another
    /// definition of the program's: `(taken shelf).any.value store` for
    /// `(others id shelf).any.value store`. A goal that was computed has only
    /// what the query comes to, which nobody wrote.
    fn as_asked(&mut self, on: &Term, term: &Term, ty: &Value) -> Result<Option<Term>> {
        let mut places = Vec::new();
        self.opened(term, false, DEEPEST, &mut places)?;
        places.truncate(PLACES);
        places.retain(|place| {
            let (head, args) = place.written.spine();
            matches!(head, Term::Def(_)) && !args.is_empty()
        });
        if places.is_empty() {
            return Ok(None);
        }
        let g = self.cx.g();
        let program = self.program()?;
        for place in &places {
            for &id in &program {
                let before = Snapshot::take(self.cx);
                let (call, made) = self.applied(Term::Def(id), self.cx.eval(g.def(id).ty())?)?;
                let asked = match crate::undo::unify(self.cx, &made, &place.ty) {
                    Ok(true) => self.fit(&filled(&place.term, &place.open, &call), ty, on, false),
                    Ok(false) => Ok(None),
                    Err(e) => Err(e),
                };
                before.restore(self.cx);
                match asked {
                    Ok(None) => {}
                    Err(e) if !crate::undo::fatal(&e) => {}
                    asked => return asked,
                }
            }
        }
        Ok(None)
    }

    /// What the goal has in place of `term`, of type `ty`, which it hasn't got:
    /// `term` with one other argument, each different one once.
    fn others(&mut self, term: &Term, ty: &Value) -> Result<Vec<Term>> {
        let mut places = Vec::new();
        self.opened(term, false, DEEPEST, &mut places)?;
        places.truncate(PLACES);
        // Each with whether it is the goal's call as written: `(n + 1).toInt <
        // m` fits `n.toInt + 1 < m`, and isn't what the program says.
        let mut met: Vec<(Term, bool)> = Vec::new();
        for place in &places {
            for (call, other) in self.fitting(&place.term, ty)? {
                let as_written = same(&self.cx.quote_folded(&self.cx.eval(&other)?)?, &call);
                let mut seen = None;
                for (i, (o, _)) in met.iter().enumerate() {
                    if seen.is_none() && self.alike(&other, o)? {
                        seen = Some(i);
                    }
                }
                match seen {
                    None => met.push((self.named(term, &other)?, as_written)),
                    Some(i) if as_written && !met[i].1 => {
                        met[i] = (self.named(term, &other)?, true);
                    }
                    Some(_) => {}
                }
            }
        }
        let mut others: Vec<Term> = met.into_iter().map(|(other, _)| other).collect();
        // The goal's call computed, with an argument opened in it, is better
        // written with the function that made it: `way.asked`.
        if others.is_empty() {
            return self.changed(&places, ty);
        }
        let budget = &self.cx.g().machine.budget;
        let changed = budget
            .limited_work(STEPS / 3, || self.changed(&places, ty))?
            .unwrap_or_default();
        for other in &mut others {
            let value = self.cx.eval(other)?;
            for one in &changed {
                if self.cx.conv_now(&self.cx.eval(one)?, &value)? {
                    *other = one.clone();
                    break;
                }
            }
        }
        Ok(others)
    }

    /// What the first `match` or `if` the goal waits for is on: the goal
    /// computes as far as that, and goes on once this is decided. A goal about
    /// a program is so at the program's next step, `(byId job.after).first.means
    /// way.asked shop` for a handler's second read. `None` where the goal waits
    /// for nothing or for no `match`.
    fn waits_for(&self, goal: &Value) -> Result<Option<Term>> {
        let g = self.cx.g();
        let mut at = force(&g, goal.clone())?;
        loop {
            if stitchwort_core::value::is_folded(&g, &at)
                && let Some(unfolded) = stitchwort_core::value::unfold_folded(&g, &at)?
            {
                at = unfolded;
            }
            let Value::Neutral(Head::Def(id), _) = &at else {
                return Ok(None);
            };
            let lifted = crate::lift::is_match(g.def(*id).path());
            let Some(next) = crate::cases::waits_for(self.cx, &at)? else {
                return Ok(None);
            };
            // An `if` is on a `Bool`: the test itself is what is decided, not
            // what the test waits for.
            let decides = lifted
                || (g.env.registry()).is_def(stitchwort_core::registry::Builtin::IfThenElse, *id);
            if decides {
                let on = self.cx.quote_folded(&next)?;
                return Ok((!has_unknown(&on)).then_some(on));
            }
            at = force(&g, next)?;
        }
    }

    /// What the goal's own definition has its first `match` on, where that is
    /// what the goal waits for: `busy n m` for `Says (busy n m) tree`, with `Says`
    /// defined by the cases of its first argument. [`Search::waits_for`] looks
    /// past it, as most definitions with cases aren't tests; but a call of the
    /// function that a `match` is on is one.
    fn own_test(&self, goal: &Value) -> Result<Option<Term>> {
        let g = self.cx.g();
        let mut at = force(&g, goal.clone())?;
        if stitchwort_core::value::is_folded(&g, &at)
            && let Some(unfolded) = stitchwort_core::value::unfold_folded(&g, &at)?
        {
            at = unfolded;
        }
        let Some(next) = crate::cases::waits_for(self.cx, &at)? else {
            return Ok(None);
        };
        let on = self.cx.quote_folded(&next)?;
        Ok((!has_unknown(&on)).then_some(on))
    }

    /// [`Search::waits_for`], also where the goal says something of what waits
    /// that isn't known, `rule (run program shop)` for any `rule`.
    fn asks(&self, goal: &Value) -> Result<Option<Term>> {
        let Value::Neutral(Head::Var(..), spine) = force(&self.cx.g(), goal.clone())? else {
            return self.waits_for(goal);
        };
        for elim in spine.iter() {
            if let Elim::App(arg, _) = elim
                && let Some(on) = self.waits_for(arg)?
            {
                return Ok(Some(on));
            }
        }
        Ok(None)
    }

    /// `on`, what the goal waits for ([`Search::waits_for`]), as one would
    /// write it, and whether that has nothing of what the program computes to.
    /// `later`: see [`Search::as_later`].
    fn worded(&mut self, on: &Term, later: &[&Expr]) -> Result<(Term, bool)> {
        if let Some(on) = self.as_later(on, later)? {
            return Ok((on, true));
        }
        let g = self.cx.g();
        let budget = &g.machine.budget;
        if let Some(Some(on)) = budget.limited_work(STEPS / 3, || self.as_field(on))? {
            return Ok((on, true));
        }
        let on = self.written(on)?;
        let computed = |t: &Term| matches!(t, Term::Lam(..));
        let plain = !on.subterms().any(|(t, _)| computed(t));
        Ok((on, plain))
    }

    /// What the goal waits for ([`Search::waits_for`]) where that is the test
    /// `written`, which it hasn't got, with several arguments changed: `most - 1 <
    /// held + 1` for `most < held`. Both are calls of one function, and have a
    /// part with a variable in common; and it is none of `later`, the `match`es in
    /// the alternatives, or this one is there for a reason of its own.
    fn changed_test(&mut self, written: &Term, later: &[&Expr]) -> Result<Option<Term>> {
        let Some(next) = self.next.clone() else {
            return Ok(None);
        };
        if key(written, 0) != key(&next, 0) || self.as_later(&next, later)?.is_some() {
            return Ok(None);
        }
        let mut parts = Vec::new();
        self.parts_of(written, DEEPEST, &mut parts)?;
        let mut met = false;
        let next = self.borrowed(&next, &parts, DEEPEST, &mut met)?;
        Ok(met.then_some(next))
    }

    /// The calls and variables that `term`'s calls are given, each with its
    /// type, the outer ones first.
    ///
    /// Depth: `depth` counts down from [`DEEPEST`].
    fn parts_of(&mut self, term: &Term, depth: usize, out: &mut Vec<(Term, Value)>) -> Result<()> {
        let g = self.cx.g();
        let level = self.cx.level();
        for (arg, icit) in term.spine_icit().1 {
            if icit != Icit::Explicit || free_levels(arg, level).is_empty() {
                continue;
            }
            let kcx = &mut self.kcx;
            if let Ok((_, ty)) = kernel::without_glue(&g, || kernel::infer(kcx, arg)) {
                out.push((arg.clone(), ty));
            }
            if depth > 0 {
                self.parts_of(arg, depth - 1, out)?;
            }
        }
        Ok(())
    }

    /// `term`, which a goal has computed, with what its calls are given written
    /// as the one of `parts` that it equals. `met` is set where there is one.
    ///
    /// Depth: `depth` counts down from [`DEEPEST`].
    fn borrowed(
        &mut self,
        term: &Term,
        parts: &[(Term, Value)],
        depth: usize,
        met: &mut bool,
    ) -> Result<Term> {
        let g = self.cx.g();
        let (head, args) = term.spine_icit();
        let mut out = head.clone();
        for (arg, icit) in args {
            let mut written = None;
            let kcx = &mut self.kcx;
            if icit == Icit::Explicit
                && let Ok((_, of)) = kernel::without_glue(&g, || kernel::infer(kcx, arg))
            {
                let value = self.cx.eval(arg)?;
                for (part, ty) in parts {
                    // Values are compared at one type only.
                    if self.cx.conv_now(ty, &of)?
                        && self.cx.conv_now(&self.cx.eval(part)?, &value)?
                    {
                        *met = true;
                        written = Some(part.clone());
                        break;
                    }
                }
            }
            let arg = match written {
                Some(written) => written,
                None if depth > 0 => self.borrowed(arg, parts, depth - 1, met)?,
                None => arg.clone(),
            };
            out = Term::app_icit(out, arg, icit);
        }
        Ok(out)
    }

    /// Whether `on`, what the goal waits for, is what one of `readings`
    /// computes to.
    fn is_one_of(&mut self, on: &Term, readings: &[(Term, Value)]) -> Result<bool> {
        let g = self.cx.g();
        let kcx = &mut self.kcx;
        let of = kernel::without_glue(&g, || kernel::infer(kcx, on))?.1;
        let value = self.cx.eval(on)?;
        for (term, ty) in readings {
            // Values are compared at one type only.
            if self.cx.conv_now(ty, &of)? && self.cx.conv_now(&self.cx.eval(term)?, &value)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `on`, what the goal waits for ([`Search::waits_for`]), as one of
    /// `later`, the scrutinees of the `match`es in the alternatives, writes
    /// it: where a proof has a decision that the program hasn't, the program's
    /// next step is one of the proof's later ones. Not one about an
    /// alternative's own variables.
    fn as_later(&mut self, on: &Term, later: &[&Expr]) -> Result<Option<Term>> {
        let value = self.cx.eval(on)?;
        let g = self.cx.g();
        let kcx = &mut self.kcx;
        let Ok((_, of)) = kernel::without_glue(&g, || kernel::infer(kcx, on)) else {
            return Ok(None);
        };
        for expr in later {
            let before = Snapshot::take(self.cx);
            let read = (|| {
                let (term, ty) = infer(self.cx, expr)?;
                let (term, ty) = insert(self.cx, term, ty)?;
                let term = self.cx.e.zonk_keeping(&term, self.cx.level(), &|_| true)?;
                // Values are compared at one type only.
                let same = !has_unknown(&term)
                    && self.cx.conv_now(&ty, &of)?
                    && self.cx.conv_now(&self.cx.eval(&term)?, &value)?;
                Ok(same.then_some(term))
            })();
            before.restore(self.cx);
            match read {
                Ok(None) => {}
                Err(e) if !crate::undo::fatal(&e) => {}
                read => return read,
            }
        }
        Ok(None)
    }

    /// `on`, what the goal waits for, where it is a hidden `match` that a
    /// field of a record computed to: as that field of the call that makes the
    /// record in the program the theorem is about, `(finish id).apply shop`.
    /// Only where one definition of the program's gives it.
    fn as_field(&mut self, on: &Term) -> Result<Option<Term>> {
        let g = self.cx.g();
        let hidden =
            matches!(on.spine().0, Term::Def(id) if crate::lift::is_match(g.def(*id).path()));
        if !hidden {
            return Ok(None);
        }
        let kcx = &mut self.kcx;
        let of = kernel::without_glue(&g, || kernel::infer(kcx, on))?.1;
        let mut found = None;
        for id in self.program()? {
            let (call, made) = self.applied(Term::Def(id), self.cx.eval(g.def(id).ty())?)?;
            let Value::Data(record, args) = made else {
                continue;
            };
            let data = g.data(record);
            if !data.record() || !data.eta() {
                continue;
            }
            let mut env = args.to_vec();
            for i in 0..data.ctors()[0].fields.len() {
                let field = Term::Proj(record, i, std::rc::Rc::new(call.clone()));
                // Its type is under the record's parameters and the fields
                // before it.
                let ty = eval(&g, &env, &data.ctors()[0].fields[i].1)?;
                env.push(self.cx.eval(&field)?);
                let (field, _) = self.applied(field, ty)?;
                let Some(written) = self.fit(&field, &of, on, false)? else {
                    continue;
                };
                if found.is_some() {
                    return Ok(None);
                }
                found = Some(written);
            }
        }
        Ok(found)
    }

    /// `f`, of type `ty`, given an unknown for each parameter, and the type of
    /// that.
    fn applied(&self, mut f: Term, ty: Value) -> Result<(Term, Value)> {
        let g = self.cx.g();
        let mut ty = force(&g, ty)?;
        while let Value::Pi(_, icit, dom, cod, _) = &ty {
            let open = self.cx.fresh_meta_of(dom);
            let next = cod.apply(&g, self.cx.eval(&open)?)?;
            f = Term::app_icit(f, open, *icit);
            ty = force(&g, next)?;
        }
        Ok((f, ty))
    }

    /// The definitions of the program's own, not the library's, that the
    /// theorem's statement calls, and those that they call.
    fn program(&self) -> Result<Vec<DefId>> {
        let Some((statement, _)) = self.cx.e.decl.body_type.borrow().clone() else {
            return Ok(Vec::new());
        };
        let g = self.cx.g();
        let mut called: Vec<DefId> = Vec::new();
        let add = |term: &Term, called: &mut Vec<DefId>| {
            for (t, _) in term.subterms() {
                if let Term::Def(id) = t
                    && called.len() < CALLED
                    && !called.contains(id)
                    && !g.def(*id).proof()
                    && !g.def(*id).path().starts_with("Std.")
                {
                    called.push(*id);
                }
            }
        };
        add(&self.cx.quote_folded(&statement)?, &mut called);
        let mut next = 0;
        while let Some(id) = called.get(next).copied() {
            next += 1;
            if let Some(body) = g.def(id).computing_body() {
                add(body, &mut called);
            }
        }
        called.retain(|id| !g.def(*id).name().contains('%'));
        Ok(called)
    }

    /// `term` with each record in its calls' arguments that the functions of
    /// its type make of a variable written as their call ([`Search::named`]).
    ///
    /// Depth: the calls' own, which are the source's.
    fn written(&mut self, term: &Term) -> Result<Term> {
        let (head, args) = term.spine_icit();
        let Term::Ctor(data, ..) = head else {
            return (args.into_iter()).try_fold(head.clone(), |f, (a, icit)| {
                Ok(Term::app_icit(f, self.written(a)?, icit))
            });
        };
        let level = self.cx.level();
        let g = self.cx.g();
        for l in (0..level).rev() {
            if !matches!(force(&g, self.cx.types[l].clone())?, Value::Data(d, args) if d == *data && args.is_empty())
            {
                continue;
            }
            let named = self.named(&Term::Var(level - 1 - l), term)?;
            if !same(&named, term) {
                return Ok(named);
            }
        }
        Ok(term.clone())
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
        out: &mut Vec<Place>,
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
                    out.extend(inside.into_iter().map(|place| Place {
                        term: with(i, place.term),
                        ..place
                    }));
                }
                let kcx = &mut self.kcx;
                let of = kernel::without_glue(&g, || kernel::infer(kcx, &before))?.1;
                if beside && let Value::Pi(_, _, dom, _, _) = force(&g, of)? {
                    let open = self.cx.fresh_meta_of(&dom);
                    out.push(Place {
                        term: with(i, open.clone()),
                        open,
                        ty: (*dom).clone(),
                        written: (*arg).clone(),
                    });
                }
            }
            before = Term::app_icit(before, (*arg).clone(), *icit);
        }
        Ok(())
    }
}

/// `term`, a [`Place`]'s, with `by` where `open` stands.
///
/// Depth: at most [`DEEPEST`] calls inside calls.
fn filled(term: &Term, open: &Term, by: &Term) -> Term {
    if same(term, open) {
        return by.clone();
    }
    let (head, args) = term.spine_icit();
    if args.is_empty() || !has_unknown(term) {
        return term.clone();
    }
    (args.into_iter()).fold(head.clone(), |f, (a, icit)| {
        Term::app_icit(f, filled(a, open, by), icit)
    })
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

/// `term` for `STITCHWORT_TRACE_NEAR`.
#[cold]
fn shown(cx: &Ctx, term: &Term) -> String {
    stitchwort_core::pretty::term(&cx.g(), &super::trace_names(cx, cx.level()), term)
}

/// The most characters of a term that `STITCHWORT_TRACE_NEAR` prints.
const PRINTED: usize = 400;

#[cold]
fn cut(text: &str) -> String {
    match text.char_indices().nth(PRINTED) {
        Some((end, _)) => format!("{}…", &text[..end]),
        None => text.to_string(),
    }
}

/// `e` for `STITCHWORT_TRACE_NEAR`: an error that the search drops.
#[cold]
fn failure(e: &Diagnostic) -> String {
    format!("failed with {}: {}", e.code, e.message)
}

/// Says in the trace why a search has nothing to say, which it gives.
fn nothing<T>(cx: &Ctx, why: &str) -> Result<Option<T>> {
    trace::near(cx, || format!("  nothing to say: {why}"));
    Ok(None)
}

fn has_unknown(term: &Term) -> bool {
    term.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
}

/// The variables of `term`, by level, but not those an unknown in it is only
/// applied to because they are in scope.
pub(super) fn known_levels(term: &Term, level: usize) -> Vec<usize> {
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

/// What `search` finds, on a budget of its own: `None` where that doesn't
/// do, or where it fails. The error it is for may be caught and the
/// declaration accepted some other way, so it takes nothing from the
/// declaration's limits.
pub(crate) fn aside<T>(
    cx: &mut Ctx,
    search: impl FnOnce(&mut Ctx) -> Result<Option<T>>,
) -> Option<T> {
    let g = cx.g();
    let budget = &g.machine.budget;
    let limits = stitchwort_core::Limits {
        work: STEPS,
        ..crate::assume::side_limits()
    };
    let before = budget.steps_so_far();
    let found = budget.aside(limits, || budget.limited_work(STEPS, || search(cx)));
    trace::near(cx, || {
        let steps = budget.steps_so_far().saturating_sub(before);
        let steps = stitchwort_core::budget::with_commas(steps);
        match &found {
            Err(e) => format!("  gave up after {steps} steps: {}", failure(e)),
            Ok(None) => format!("  gave up: out of its own steps after {steps}"),
            Ok(Some(None)) => format!("  found nothing in {steps} steps"),
            Ok(Some(Some(_))) => format!("  found something in {steps} steps"),
        }
    });
    if let Err(e) = &found {
        trace::error_dropped(e, "looking for what a goal has");
        crate::undo::recovered(cx);
    }
    found.ok().flatten().flatten()
}

/// What a failed `match` is on, for [`noted`].
struct On<'a> {
    at: Span,
    /// Its equation's name.
    name: Option<&'a str>,
    read: ReadAs<'a>,
}

enum ReadAs<'a> {
    Written(&'a Expr),
    /// Elaborated already, with its type.
    Term(&'a Term, &'a Value),
}

/// The error `e` from the `match` `expr` checked against `goal`, saying for
/// each scrutinee that the goal hasn't got what the goal has in its place, or
/// what comes next in it ([`near_miss`]). `mark` is the context the `match` is
/// in.
#[cold]
#[inline(never)]
pub(super) fn explained(
    cx: &mut Ctx,
    expr: &Expr,
    goal: &Value,
    mark: Mark,
    e: Diagnostic,
) -> Diagnostic {
    let (scrutinees, alts, _, kind) = parts(expr);
    let on: Vec<On> = (scrutinees.iter())
        .map(|s| On {
            at: s.expr.span(),
            name: s.name.as_ref().map(|n| n.text.as_str()),
            read: ReadAs::Written(&s.expr),
        })
        .collect();
    noted(cx, &on, alts, kind, goal, mark, e)
}

/// [`explained`] for a `match` that waited for an unknown and was checked
/// once it was known, whose scrutinees are elaborated: its error doesn't come
/// back through the check that put it aside.
#[cold]
#[inline(never)]
pub(super) fn explained_waiting(
    cx: &mut Ctx,
    waited: &super::WaitingMatch,
    exprs: &[super::Scrut],
    goal: &Value,
    mark: Mark,
    e: Diagnostic,
) -> Diagnostic {
    let on: Vec<On> = (exprs.iter())
        .map(|s| On {
            at: s.span,
            name: s.name.as_ref().map(|n| n.text.as_str()),
            read: ReadAs::Term(&s.term, &s.ty),
        })
        .collect();
    noted(cx, &on, &waited.alts, waited.kind, goal, mark, e)
}

fn noted(
    cx: &mut Ctx,
    on: &[On],
    alts: &[Alt],
    kind: MatchKind,
    goal: &Value,
    mark: Mark,
    e: Diagnostic,
) -> Diagnostic {
    // A certain error, a name that means nothing, ends the tries but not this:
    // the `match` may be the reader's next mistake.
    let not_looked = if crate::undo::stops_arms(&e) {
        Some("this error stops the check")
    } else if cx.e.only_tested() {
        Some("the check is only a test, whose error nobody reads")
    } else if cx.e.decl.known_arms.failure_undone() && !e.is_certain() {
        Some("the `match` is undone and tried another way")
    } else if !matches!(kind, MatchKind::Match) {
        Some("it isn't written as a `match`")
    } else {
        None
    };
    if let Some(why) = not_looked {
        trace::near(cx, || {
            let at = on.first().map(|on| on.at);
            let at = crate::retries::place(at);
            format!("`match` at {at}, after {}: not looked for: {why}", e.code)
        });
        return e;
    }
    let others = &cx.e.attempt.branch_errors;
    let idle = unused(on, alts, &e) || others.borrow().iter().any(|e| unused(on, alts, e));
    let later = later(alts);
    cx.reset(mark);
    let found = unnoticed(cx, |cx| {
        let mut found = Vec::new();
        for on in on {
            trace::near(cx, || {
                let at = crate::retries::place(Some(on.at));
                format!("scrutinee at {at}, after {}: {}", e.code, e.message)
            });
            if let Some(place) = aside(cx, |cx| near_miss(cx, &on.read, goal, idle, &later)) {
                found.push((on.at, place));
            }
        }
        found
    });
    if !found.is_empty() {
        let arms = (alts.iter()).filter_map(|alt| Some(alt.body.as_ref()?.span()));
        cx.e.decl.said_where.elsewhere(arms);
    }
    let mut e = e;
    // An error that lists the `match`'s missing cases points at the warning.
    let warned_of = e.missing_data().is_some() && alternative(alts, &e).is_none();
    let arms = || -> Vec<Span> {
        (alts.iter())
            .filter_map(|alt| Some(alt.body.as_ref()?.span()))
            .collect()
    };
    // One on another expression too may still decide that.
    let alone = on.len() == 1;
    let look_again =
        |at: Span, said: Option<String>| cx.e.decl.said_where.note(at, arms(), said, alone);
    for (at, place) in found {
        let mut said = false;
        if let InPlace::Next { text, plain: false } = &place {
            look_again(at, Some(text.clone()));
        }
        // The errors of the other alternatives are reported beside `e`, in
        // the source's order.
        let mut branches = cx.e.attempt.branch_errors.borrow_mut();
        let others = (branches.iter_mut()).filter(|e| alternative(alts, e).is_some());
        for e in others.chain([&mut e]) {
            match &place {
                InPlace::Other(text) => label(e, at, text),
                InPlace::Next { text, .. } if unused(on, alts, e) => label(e, at, text),
                InPlace::Next { .. } => continue,
                InPlace::Given => {
                    look_again(at, None);
                    break;
                }
            }
            said = true;
        }
        if said && !warned_of {
            let mut warnings = cx.e.attempt.lambda_warnings.borrow_mut();
            trace::retain(&mut warnings, |w| {
                w.kind != Kind::MatchNotFound || w.primary_span() != Some(at)
            });
            if alone {
                crate::said_where::follows_from_outer(&mut warnings, &arms(), || {
                    branches.iter().chain([&e])
                });
            }
        }
    }
    e
}

/// What [`near_miss`] says of a scrutinee that the goal hasn't got.
enum InPlace {
    /// The goal has the same call with one other argument, or, where it is too
    /// large to be read, its next test is that.
    Other(String),
    /// Nothing close: what the goal has next. Said only of an alternative
    /// that uses nothing of the `match` ([`unused`]).
    Next {
        text: String,
        /// Whether that is written as the program or the proof writes it, not
        /// as what it computes to.
        plain: bool,
    },
    /// A hypothesis has it, which is reason enough for the `match`: nothing to
    /// say here ([`crate::said_where`]).
    Given,
}

/// Runs `search`, which is only for a message, and leaves no trace of it in
/// the check.
pub(crate) fn unnoticed<'e, T>(cx: &mut Ctx<'e>, search: impl FnOnce(&mut Ctx<'e>) -> T) -> T {
    let before = Snapshot::take(cx);
    let left = crate::undo::LeftForRetries::note(cx);
    let found = crate::known_arms::uncounted(cx, |cx| {
        crate::Elaborator::unnoted_in(cx, |cx| crate::check::only_tested(cx, search))
    });
    before.restore(cx);
    left.put_back(cx);
    found
}

/// Where the body is being checked only to look at the `match` `expr`
/// ([`crate::said_where`]): looks for what `goal` asks in place of what it is
/// on, and stops the check once there is no more to look at.
#[inline]
pub(super) fn looked_at(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<()> {
    let (scrutinees, ..) = parts(expr);
    match (scrutinees.iter()).any(|s| cx.e.decl.said_where.wants(s.expr.span())) {
        true => look(cx, expr, goal),
        false => Ok(()),
    }
}

#[cold]
#[inline(never)]
fn look(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<()> {
    let (scrutinees, alts, ..) = parts(expr);
    let later = later(alts);
    let decided =
        cx.e.decl
            .said_where
            .blamed()
            .is_some_and(|at| decided_there(alts, at));
    for s in scrutinees {
        let at = s.expr.span();
        if !cx.e.decl.said_where.wants(at) {
            continue;
        }
        if decided {
            if cx.e.decl.said_where.looked(at, None, false) {
                return Err(crate::said_where::done(at));
            }
            continue;
        }
        trace::near(cx, || {
            let at = crate::retries::place(Some(at));
            format!("scrutinee at {at}, looked at for what the goal asks instead")
        });
        let mut unsettled = false;
        let found = unnoticed(cx, |cx| {
            aside(cx, |cx| {
                asked_instead(cx, &s.expr, goal, &later, &mut unsettled)
            })
        });
        if cx.e.decl.said_where.looked(at, found, unsettled) {
            return Err(crate::said_where::done(at));
        }
    }
    Ok(())
}

/// Whether the error at `at` is of a `cases` or a `byWalking` in one of
/// `alts`, or in what is given to one: those decide what the goal asks by
/// themselves.
fn decided_there(alts: &[Alt], at: Span) -> bool {
    let mut pending: Vec<&Expr> = alts.iter().filter_map(|alt| alt.body.as_ref()).collect();
    while let Some(expr) = pending.pop() {
        if !holds(expr.span(), at) {
            continue;
        }
        match expr {
            Expr::Cases { targets, .. } if targets.is_empty() => return true,
            Expr::Walk(_) => return true,
            _ => {}
        }
        crate::proof_chain::sub_expressions(expr, &mut pending);
    }
    false
}

/// What to say of the `match` on `expr`, which is no part of `goal` that was
/// found: what the goal asks instead. `None` if it asks nothing, or something
/// that one of `later`, the `match`es in the alternatives, is on: then this one
/// is there for what it says of a hypothesis. `unsettled` is set where an
/// unknown keeps the goal from being read.
fn asked_instead(
    cx: &mut Ctx,
    expr: &Expr,
    goal: &Value,
    later: &[&Expr],
    unsettled: &mut bool,
) -> Result<Option<Asked>> {
    if matches!(expr, Expr::Var(_)) {
        return nothing(cx, VARIABLE);
    }
    if !proposition(cx, goal)? {
        return nothing(cx, NO_PROPOSITION);
    }
    let first = Snapshot::take(cx).metas();
    let (term, ty) = infer(cx, expr)?;
    let (term, ty) = insert(cx, term, ty)?;
    let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
    if has_unknown(&term) || crate::patlet::proposition(cx, &ty)? {
        return nothing(cx, UNKNOWN_OR_PROOF);
    }
    let term = term.beta_normal(&cx.g())?;
    let mut readings = vec![(term, ty)];
    readings.extend(decided(cx, expr, &readings[0].1)?);
    // As the hypothesis has it: a name for the message.
    let mut given = None;
    'readings: for (term, _) in &readings {
        let written = cx.quote_folded(&cx.eval(term)?)?;
        for l in (0..cx.level()).rev() {
            if super::occurs(&written, &cx.quote_folded(&cx.types[l])?) {
                given = Some(cx.name_of_level(l).map(|name| format!("`{name}`")));
                break 'readings;
            }
        }
    }
    let mut search = Search::new(cx, goal, first)?;
    *unsettled = search.goal.as_ref().is_some_and(has_unknown);
    for (term, ty) in &readings {
        if search.has(term, ty)? {
            return nothing(search.cx, HAS_IT);
        }
    }
    let Some(next) = search.asks(goal)? else {
        return nothing(search.cx, "the goal waits for no decision");
    };
    if search.is_one_of(&next, &readings)? || search.as_later(&next, later)?.is_some() {
        return nothing(
            search.cx,
            "the goal waits for this, or for what a `match` in an alternative is on",
        );
    }
    let mut asked = None;
    for (term, ty) in &readings {
        if asked.is_none() {
            asked = search.as_asked(&next, term, ty)?;
        }
    }
    let asked = match asked {
        Some(asked) => asked,
        None => {
            let mut parts = Vec::new();
            for (term, _) in &readings {
                search.parts_of(term, DEEPEST, &mut parts)?;
            }
            let (asked, _) = search.worded(&next, &[])?;
            search.borrowed(&asked, &parts, DEEPEST, &mut false)?
        }
    };
    let asked = search.cx.show_term(&asked);
    let idle = given.is_none();
    let text = match given {
        Some(name) => format!(
            "in {}, but the goal's next decision is on `{asked}`, which this `match` leaves open",
            name.as_deref().unwrap_or("a hypothesis")
        ),
        None => format!(
            "not in the goal, so this `match` decides nothing there: the goal's next decision is \
             on `{asked}`"
        ),
    };
    Ok(Some(Asked { text, idle }))
}

fn label(e: &mut Diagnostic, at: Span, text: &str) {
    e.labels.push(stitchwort_syntax::Label {
        span: at,
        message: text.into(),
    });
}

/// The alternative that `e` is in, and its right-hand side.
fn alternative<'a>(alts: &'a [Alt], e: &Diagnostic) -> Option<(&'a Alt, &'a Expr)> {
    let at = e.primary_span()?;
    (alts.iter())
        .filter_map(|alt| Some((alt, alt.body.as_ref()?)))
        .find(|(_, body)| holds(body.span(), at))
}

fn holds(span: Span, at: Span) -> bool {
    span.file == at.file && span.start <= at.start && at.end <= span.end
}

/// Whether `e` is in an alternative, not in a `match` inside it, that uses
/// nothing the `match` gives it: no variable of its patterns, and no
/// equation. Where the goal hasn't got the scrutinees either, the `match` did
/// nothing for that alternative.
fn unused(on: &[On], alts: &[Alt], e: &Diagnostic) -> bool {
    let (Some(at), Some((alt, body))) = (e.primary_span(), alternative(alts, e)) else {
        return false;
    };
    if alt.guard.is_some() {
        return false;
    }
    let mut pending = vec![body];
    while let Some(expr) = pending.pop() {
        if matches!(expr, Expr::Match { .. }) && holds(expr.span(), at) {
            return false;
        }
        crate::proof_chain::sub_expressions(expr, &mut pending);
    }
    let mut given: Vec<String> = (on.iter())
        .filter_map(|on| Some(on.name?.to_string()))
        .collect();
    for pattern in &alt.patterns {
        crate::autobind::pattern_vars(pattern, &mut given);
    }
    !(given.iter()).any(|name| crate::lint::mentions_variable(body, name))
}

/// The names that patterns bind on the way to an expression.
type Bound = std::rc::Rc<Vec<String>>;

/// Adds the right-hand sides of `alts` to `pending`, the first one last, each
/// with `bound` and the names of its own patterns.
fn past<'a>(alts: &'a [Alt], bound: &Bound, pending: &mut Vec<(&'a Expr, Bound)>) {
    for alt in alts.iter().rev() {
        if let Some(body) = &alt.body {
            let mut names = Vec::clone(bound);
            for pattern in &alt.patterns {
                crate::autobind::pattern_vars(pattern, &mut names);
            }
            pending.push((body, Bound::new(names)));
        }
    }
}

/// What the `match`es in the alternatives `alts` are on, in the source's order,
/// [`LATER`] of them at the most. Not one that names what a pattern on the way
/// to it binds: it means nothing where the search is made.
fn later(alts: &[Alt]) -> Vec<&Expr> {
    let mut out = Vec::new();
    let mut pending = Vec::new();
    past(alts, &Bound::default(), &mut pending);
    while let Some((expr, bound)) = pending.pop() {
        if let Expr::Match {
            scrutinees, alts, ..
        } = expr
        {
            let scrutinees = scrutinees.iter().map(|s| &s.expr);
            out.extend(
                (scrutinees.clone()).filter(|on| {
                    !(bound.iter()).any(|name| crate::lint::mentions_variable(on, name))
                }),
            );
            past(alts, &bound, &mut pending);
            pending.extend(scrutinees.rev().map(|on| (on, bound.clone())));
            continue;
        }
        let mut inside = Vec::new();
        crate::proof_chain::sub_expressions(expr, &mut inside);
        pending.extend(inside.into_iter().rev().map(|e| (e, bound.clone())));
    }
    out.truncate(LATER);
    out
}

/// The `Bool` that decides the scrutinee `expr` of type `ty`, where that is a
/// proposition: `Int.less a b` for `a < b`.
fn decided(cx: &mut Ctx, expr: &Expr, ty: &Value) -> Result<Option<(Term, Value)>> {
    let ty = force(&cx.g(), ty.clone())?;
    if !matches!(ty, Value::Sort(stitchwort_core::Sort::Prop)) {
        return Ok(None);
    }
    let test = crate::logic::stated_operand(cx, expr, "match")?.0;
    let test = cx.e.zonk_keeping(&test, cx.level(), &|_| true)?;
    let test = test.beta_normal(&cx.g())?;
    if has_unknown(&test) {
        return Ok(None);
    }
    let bool_data = crate::check::builtin_data(cx, stitchwort_core::registry::Builtin::Bool)?;
    Ok(Some((test, Value::Data(bool_data, Vec::new().into()))))
}

/// Whether `goal` is a proposition: by the declared type of what it is a call
/// of where that says so, or the type an `if` says that it has, which needs no
/// reading of a goal that may be too large for it.
pub(crate) fn proposition(cx: &Ctx, goal: &Value) -> Result<bool> {
    let g = cx.g();
    if let Value::Neutral(Head::Def(id), spine) = force(&g, goal.clone())? {
        let mut result = g.def(id).ty().strip_loc();
        while let Term::Pi(_, _, _, cod, _) = result {
            result = cod.strip_loc();
        }
        if matches!(result, Term::Sort(stitchwort_core::Sort::Prop)) {
            return Ok(true);
        }
        let is_if = (g.env.registry()).is_def(stitchwort_core::registry::Builtin::IfThenElse, id);
        if is_if
            && let Some(Elim::App(of, _)) = spine.iter().next()
            && matches!(
                force(&g, of.clone())?,
                Value::Sort(stitchwort_core::Sort::Prop)
            )
        {
            return Ok(true);
        }
    }
    crate::cases::is_proposition(cx, goal)
}

fn is_bool(cx: &Ctx, ty: &Value) -> Result<bool> {
    let bool_data = crate::check::builtin_data(cx, stitchwort_core::registry::Builtin::Bool)?;
    Ok(matches!(force(&cx.g(), ty.clone())?, Value::Data(data, _) if data == bool_data))
}

/// Why a search has nothing to say, for `STITCHWORT_TRACE_NEAR`.
const VARIABLE: &str = "the scrutinee is a variable";
const NO_PROPOSITION: &str = "the goal is no proposition";
const UNKNOWN_OR_PROOF: &str = "the scrutinee has an unknown, or is a proof";
const HAS_IT: &str = "the goal has the scrutinee";

/// What to say of the scrutinee `on` if the goal hasn't got it: that it has it
/// with one other argument, or as a test with several ([`Search::changed_test`]),
/// or, where the failed alternative uses nothing of the `match` ([`unused`]:
/// `idle`), what the goal waits for. `later`: what the `match`es in the
/// alternatives are on.
fn near_miss(
    cx: &mut Ctx,
    on: &ReadAs,
    goal: &Value,
    idle: bool,
    later: &[&Expr],
) -> Result<Option<InPlace>> {
    let variable = match on {
        ReadAs::Written(expr) => matches!(expr, Expr::Var(_)),
        ReadAs::Term(term, _) => matches!(term.strip_loc(), Term::Var(_)),
    };
    if variable {
        return nothing(cx, VARIABLE);
    }
    if !proposition(cx, goal)? {
        return nothing(cx, NO_PROPOSITION);
    }
    let first = Snapshot::take(cx).metas();
    let (term, ty) = match on {
        ReadAs::Written(expr) => {
            let (term, ty) = infer(cx, expr)?;
            insert(cx, term, ty)?
        }
        ReadAs::Term(term, ty) => ((*term).clone(), (*ty).clone()),
    };
    let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
    if has_unknown(&term) || crate::patlet::proposition(cx, &ty)? {
        return nothing(cx, UNKNOWN_OR_PROOF);
    }
    let level = cx.level();
    // `a > b` with an `a` that is computed is `(x => b < x) a`.
    let term = term.beta_normal(&cx.g())?;
    let mut readings = vec![(term, ty)];
    // One elaborated already is read as its decision.
    if let ReadAs::Written(expr) = on {
        readings.extend(decided(cx, expr, &readings[0].1)?);
    }
    let test = is_bool(cx, &readings[readings.len() - 1].1)?;
    let mut search = Search::new(cx, goal, first)?;
    for (term, ty) in &readings {
        // Found: the `match` replaces it.
        if search.has(term, ty)? {
            return nothing(search.cx, HAS_IT);
        }
        // A hypothesis has it: that is what the `match` is for.
        let written = search.cx.quote_folded(&search.cx.eval(term)?)?;
        for l in 0..level {
            let ty = search.cx.quote_folded(&search.cx.types[l])?;
            if super::occurs(&written, &ty) {
                trace::near(search.cx, || {
                    let name = &super::trace_names(search.cx, level)[l];
                    format!("  not in the goal, but in the type of {name}")
                });
                return Ok(Some(InPlace::Given));
            }
        }
    }
    let read = search.goal.is_some();
    let mut others = Vec::new();
    for (term, ty) in readings.iter().filter(|_| read) {
        others = search.others(term, ty)?;
        if !others.is_empty() {
            break;
        }
    }
    if others.is_empty() && (test || read && idle) {
        search.next = search.waits_for(goal)?;
        trace::near(search.cx, || match &search.next {
            Some(next) => format!("  the goal waits for {}", cut(&shown(search.cx, next))),
            None => "  the goal waits for no decision".into(),
        });
        if test
            && search.next.is_some()
            && let Some((term, ty)) = readings.last()
        {
            if search.has(term, ty)? {
                return nothing(search.cx, HAS_IT);
            }
            others = search.others(term, ty)?;
            // An alternative that uses nothing of the `match` is told more
            // below.
            if read && !idle && others.is_empty() {
                others.extend(search.changed_test(term, later)?);
            }
        }
    }
    // The calls of a goal too large to read aren't looked through, so its own
    // definition's `match` is looked at too.
    if others.is_empty()
        && !read
        && test
        && let Some((term, ty)) = readings.last()
    {
        search.next = search.own_test(goal)?;
        trace::near(search.cx, || match &search.next {
            Some(next) => format!(
                "  the goal's definition is by the cases of {}",
                cut(&shown(search.cx, next))
            ),
            None => "  the goal's definition is by no cases it waits for".into(),
        });
        if search.next.is_some() {
            if search.has(term, ty)? {
                return nothing(search.cx, HAS_IT);
            }
            others = search.others(term, ty)?;
        }
    }
    if !read {
        // The test may be further on in the goal, so not that it isn't there.
        let next = some_of(search.cx, &others);
        return Ok(next
            .map(|next| InPlace::Other(format!("the goal's next test is {next}, not this one"))));
    }
    if others.is_empty()
        && idle
        && let Some(next) = search.next.clone()
    {
        let (next, plain) = search.worded(&next, later)?;
        return Ok(Some(InPlace::Next {
            text: format!(
                "not in the goal, so this `match` decides nothing there: the goal's next decision \
                 is on `{}`",
                search.cx.show_term(&next)
            ),
            plain,
        }));
    }
    if others.is_empty() {
        return nothing(
            search.cx,
            match idle {
                true => "the goal has nothing like it",
                false => "the goal has nothing like it, and the failed arm uses the `match`",
            },
        );
    }
    let cx = search.cx;
    Ok(some_of(cx, &others).map(|has| InPlace::Other(format!("not in the goal, which has {has}"))))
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
