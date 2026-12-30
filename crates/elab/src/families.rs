//! Indexed families in the elaborator (docs/proposals/indexed-families.md
//! §7): constructors with result types and implicit fields, written
//! (`[n: Nat]`) or automatic (an unknown lowercase name in a constructor of
//! an indexed family, D144).

use std::borrow::Cow;
use std::rc::Rc;

use num_bigint::BigUint;

use crate::Recheck;
use crate::kernel;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::Branch;
use stitchwort_core::unify_index::{Constraint, Outcome, Reason, Scope, unify};
use stitchwort_core::value::{Elim, Head, eval, force};
use stitchwort_core::{DataId, Name, Sort, Term, Value, pretty};
use stitchwort_syntax::ast::{self, Expr, Pattern};
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::{Ctx, check_type};
use crate::{Elaborator, Pat, Result, Tree, autobind, check_tree, error, name};

impl Elaborator {
    /// Elaborates constructor `ctor` of data type `d`, which has indices, a
    /// written result type or implicit fields. Automatic implicit fields go
    /// at the front, ordered by their dependencies on each other (the order
    /// of first use when that works, else the first other order that does);
    /// one whose type would mention a written field is `E-IMPLICIT-FIELD`.
    pub(crate) fn family_ctor(
        &self,
        d: DataId,
        ctor: &ast::CtorDecl,
        span: Span,
    ) -> Result<kernel::CtorDecl> {
        for (k, binder) in ctor.fields.iter().enumerate() {
            if let Some(earlier) = ctor.fields[..k]
                .iter()
                .map(|b| &b.name)
                .find(|e| binder.name.text == e.text)
            {
                return Err(error(
                    "E-DUPLICATE",
                    binder.name.span,
                    format!("there's already a field `{}`", earlier.text),
                )
                .with_label(earlier.span, "first declared here"));
            }
        }
        let auto = match self.kernel.data(d).indices().is_empty() {
            true => None,
            false => Some(self.ctor_autos(d, ctor)?),
        };
        let autos = auto.as_ref().map_or(&[][..], |auto| &auto.names);
        let mut first_error = None;
        for order in orders(autos.len()) {
            let ordered: Vec<&ast::Name> = order.iter().map(|&i| &autos[i]).collect();
            match self.ctor_attempt(d, ctor, span, &ordered, true) {
                Ok(decl) => return Ok(decl),
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(e) => {
                    first_error.get_or_insert(e);
                }
            }
        }
        let first_error = first_error.expect("at least one order");
        if !autos.is_empty()
            && let Some(e) = self.implicit_field_error(d, ctor, span, autos)?
        {
            return Err(e);
        }
        Err(match auto {
            Some(auto) => auto.explain(self, first_error),
            None => first_error,
        })
    }

    /// The names a constructor of an indexed family binds automatically:
    /// as for a signature, but over its fields and result type, with the
    /// type's parameters in scope.
    fn ctor_autos(&self, d: DataId, ctor: &ast::CtorDecl) -> Result<autobind::AutoBound> {
        let params: Vec<String> = (self.kernel.data(d).params().iter())
            .map(|(x, _)| x.to_string())
            .collect();
        let span = ctor.name.span;
        let mut ty = ctor.result.clone().unwrap_or(Expr::Hole(span));
        for (binder, implicit) in ctor.fields.iter().zip(implicits(ctor)).rev() {
            ty = Expr::Pi {
                name: binder.name.clone(),
                implicit,
                auto: false,
                dom: Box::new(binder.ty.clone()),
                cod: Box::new(ty),
                span,
            };
        }
        Ok(autobind::auto_bound_in(self, &ty, params)?)
    }

    /// One attempt at constructor `ctor`, with the automatic fields `autos`
    /// at the front (`front`) or after the written ones.
    fn ctor_attempt(
        &self,
        d: DataId,
        ctor: &ast::CtorDecl,
        span: Span,
        autos: &[&ast::Name],
        front: bool,
    ) -> Result<kernel::CtorDecl> {
        self.clear_metas();
        let g = &self.ev();
        let data = g.data(d);
        let np = data.params().len();
        let mut cx = Ctx::new(self, span);
        for (x, ty) in data.params() {
            let value = cx.eval(ty)?;
            cx.bind(x, value);
        }
        // Each field: its name, unfinished type, span and implicitness.
        let mut fields: Vec<(Name, Term, Span, bool)> = Vec::new();
        let bind_autos = |cx: &mut Ctx, fields: &mut Vec<(Name, Term, Span, bool)>| {
            for n in autos {
                cx.span = n.span;
                let dom = cx.fresh_meta();
                let value = cx.eval(&dom)?;
                fields.push((name(n), dom, n.span, true));
                cx.bind(&n.text, value);
            }
            cx.span = span;
            Ok::<_, Diagnostic>(())
        };
        if front {
            bind_autos(&mut cx, &mut fields)?;
        }
        for (binder, implicit) in ctor.fields.iter().zip(implicits(ctor)) {
            let (ty, _) = check_type(&mut cx, &binder.ty)?;
            let value = cx.eval(&ty)?;
            fields.push((name(&binder.name), ty, binder.ty.span(), implicit));
            cx.bind(&binder.name.text, value);
        }
        if !front {
            bind_autos(&mut cx, &mut fields)?;
        }
        let result = self.ctor_result(&mut cx, d, ctor)?;
        let mut out = Vec::new();
        for (i, (x, ty, span, _)) in fields.iter().enumerate() {
            out.push((x.clone(), self.finish(ty, np + i)?, *span));
        }
        let result = (result.iter())
            .map(|r| self.finish(r, np + fields.len()))
            .collect::<Result<Vec<_>>>()?;
        Ok(kernel::CtorDecl {
            name: name(&ctor.name),
            fields: out,
            result,
            implicit: fields.iter().map(|f| f.3).collect(),
            braced: ctor.braced,
        })
    }

    /// The result indices of constructor `ctor` of `d`, in `cx` (the
    /// parameters and the fields), from its result type: `d` applied to
    /// exactly its own parameters, then indices.
    fn ctor_result(&self, cx: &mut Ctx, d: DataId, ctor: &ast::CtorDecl) -> Result<Vec<Term>> {
        let g = &self.ev();
        let data = g.data(d);
        let (np, ni) = (data.params().len(), data.indices().len());
        let own = || {
            let params: Vec<&str> = data.params().iter().map(|(x, _)| &**x).collect();
            std::iter::once(&**data.name())
                .chain(params)
                .collect::<Vec<_>>()
                .join(" ")
        };
        let Some(written) = &ctor.result else {
            if ni == 0 {
                return Ok(Vec::new());
            }
            return Err(error(
                "E-TYPE-MISMATCH",
                ctor.name.span,
                format!(
                    "`{}` needs a result type, since `{}` has indices",
                    ctor.name.text,
                    data.name()
                ),
            )
            .with_note(format!(
                "write it after the fields: `| {} …: {} …`",
                ctor.name.text,
                own()
            )));
        };
        cx.span = written.span();
        let (ty, _) = check_type(cx, written)?;
        let value = force(g, cx.eval(&ty)?)?;
        let wrong = |cx: &Ctx, value: &Value| {
            error(
                "E-TYPE-MISMATCH",
                written.span(),
                format!(
                    "`{}`'s result must be `{}` applied to its indices, but this is `{}`",
                    ctor.name.text,
                    own(),
                    cx.show(value)
                ),
            )
            .with_note(
                "a constructor's result has the type's own parameters, as they're declared; \
                 only the indices may differ",
            )
        };
        let Value::Data(d2, args) = &value else {
            return Err(wrong(cx, &value));
        };
        if *d2 != d || args.len() != np + ni {
            return Err(wrong(cx, &value));
        }
        for (i, arg) in args[..np].iter().enumerate() {
            if !cx.unify(arg, &cx.env[i])? {
                return Err(wrong(cx, &value));
            }
        }
        args[np..].iter().map(|a| cx.quote_or_written(a)).collect()
    }

    /// For a constructor that failed with its automatic fields at the front:
    /// `E-IMPLICIT-FIELD` if, put after the written fields instead, it
    /// checks and one of them has a type mentioning a written field.
    fn implicit_field_error(
        &self,
        d: DataId,
        ctor: &ast::CtorDecl,
        span: Span,
        autos: &[ast::Name],
    ) -> Result<Option<Diagnostic>> {
        let ordered: Vec<&ast::Name> = autos.iter().collect();
        let Ok(decl) = self.ctor_attempt(d, ctor, span, &ordered, false) else {
            return Ok(None);
        };
        let g = &self.ev();
        let written = decl.fields.len() - autos.len();
        for (j, auto) in autos.iter().enumerate() {
            let ty = &decl.fields[written + j].1;
            let Some(k) = (0..written).find(|&k| ty.mentions(written + j - 1 - k)) else {
                continue;
            };
            let mut names: Vec<Name> = g.data(d).params().iter().map(|(x, _)| x.clone()).collect();
            names.extend(decl.fields[..written + j].iter().map(|(x, _, _)| x.clone()));
            let shown = pretty::term(g, &names, ty);
            let field = &decl.fields[k].0;
            return Ok(Some(
                error(
                    "E-IMPLICIT-FIELD",
                    auto.span,
                    format!("`{}` needs to be written as a field", auto.text),
                )
                .with_note(format!(
                    "`{}` isn't declared, so it's an automatic implicit field, of type `{shown}`, \
                     which mentions the field `{field}`. Automatic fields go before the written \
                     ones",
                    auto.text
                ))
                .with_note(format!("write `[{}: {shown}]` after `{field}`", auto.text)),
            ));
        }
        Ok(None)
    }
}

/// Whether each binder of `ctor` is implicit.
fn implicits(ctor: &ast::CtorDecl) -> Vec<bool> {
    (0..ctor.fields.len())
        .map(|i| ctor.implicit.get(i).copied().unwrap_or(false))
        .collect()
}

/// The orders to try `n` automatic fields in: the order of first use, then
/// (for up to four) every other, in lexicographic order.
fn orders(n: usize) -> Vec<Vec<usize>> {
    let first: Vec<usize> = (0..n).collect();
    if n > 4 {
        return vec![first];
    }
    let mut out = Vec::new();
    let mut current = first;
    loop {
        out.push(current.clone());
        // The next permutation, lexicographically.
        let Some(i) = (1..current.len())
            .rev()
            .find(|&i| current[i - 1] < current[i])
        else {
            break;
        };
        let j = (i..current.len())
            .rev()
            .find(|&j| current[j] > current[i - 1])
            .expect("a larger element");
        current.swap(i - 1, j);
        current[i..].reverse();
    }
    out
}

// Matching (docs/proposals/indexed-families.md §7.3)

impl Elaborator {
    /// The patterns for every field of constructor `c` of `d`, from a
    /// constructor pattern's arguments `args`: positional ones for the
    /// explicit fields, in order, `[n := p]` for implicit field `n`, and
    /// `_` for the implicit fields not named. Adding an implicit field
    /// never shifts a pattern (D146).
    pub(crate) fn ctor_pattern_args<'a>(
        &self,
        d: DataId,
        c: usize,
        args: Vec<Pat<'a>>,
        span: Span,
    ) -> Result<Vec<Pat<'a>>> {
        let ctor = &self.kernel.data(d).ctors()[c];
        let k = ctor.fields.len();
        let implicit: Vec<bool> = (0..k)
            .map(|i| ctor.implicit.get(i).copied().unwrap_or(false))
            .collect();
        let explicit = implicit.iter().filter(|i| !**i).count();
        let braces = match args.first().map(|p| &**p) {
            Some(Pattern::Record {
                after: Some(_),
                fields,
                ..
            }) => Some(self.pattern_braces_note(d, c, fields, span)),
            _ => None,
        };
        let mut out: Vec<Option<Pat<'a>>> = vec![None; k];
        let mut positional = Vec::new();
        for arg in args {
            let (field, inner) = match &arg {
                Cow::Borrowed(Pattern::Named(n, p, _)) => (n, Cow::Borrowed(&**p)),
                Cow::Owned(Pattern::Named(n, p, _)) => (n, Cow::Owned((**p).clone())),
                _ => {
                    positional.push(arg);
                    continue;
                }
            };
            let Some(i) = (0..k).find(|&i| implicit[i] && *ctor.fields[i].0 == *field.text) else {
                let mut e = error(
                    "E-UNKNOWN-NAME",
                    field.span,
                    format!("`{}` has no implicit field `{}`", ctor.name, field.text),
                )
                .with_kind(stitchwort_syntax::Kind::UnknownName);
                // `[a := …]` names a type parameter in an expression, but a
                // pattern matches only what the constructor holds.
                let data = self.kernel.data(d);
                if data.params().iter().any(|(p, _)| **p == *field.text) {
                    e = e.with_note(format!(
                        "`{}` is a parameter of `{}`, which the type of what is matched fixes: a \
                         pattern can't match it",
                        field.text,
                        data.name()
                    ));
                }
                return Err(e);
            };
            if out[i].replace(inner).is_some() {
                return Err(error(
                    "E-DUPLICATE",
                    field.span,
                    format!("the field `{}` is matched twice", field.text),
                ));
            }
        }
        if positional.len() != explicit {
            let mut e = error(
                "E-ARITY",
                span,
                format!(
                    "`{}` has {explicit} fields, but this pattern has {}",
                    self.ctor_told(d, c),
                    positional.len()
                ),
            );
            if let Some(note) = braces {
                e = e.with_note(note);
            }
            if explicit != k {
                e = e.with_note(
                    "implicit fields are skipped in a pattern; match one by name with `[n := p]`",
                );
            }
            return Err(e);
        }
        let mut positional = positional.into_iter();
        Ok(out
            .into_iter()
            .enumerate()
            .map(|(i, p)| match p {
                Some(p) => p,
                None if implicit[i] => Cow::Owned(Pattern::Wildcard(span)),
                None => positional.next().expect("one per explicit field"),
            })
            .collect())
    }
}

/// The arms of the definition being checked that a case dropped (each with
/// why) and those it reached (see `state::Decl::arm_reach`).
#[derive(Default)]
pub(crate) struct ArmReach {
    dropped: Vec<(Span, String)>,
    reached: Vec<Span>,
    /// The arms with a body whose case was impossible where one of their
    /// leaves was checked (with why, whether the span is an or-pattern's
    /// alternative rather than the whole arm, and the later rows that would
    /// take the case without it), and the arms with a leaf that wasn't. An
    /// arm may warn when it is in the first and not the second: every case
    /// it covers is ruled out.
    impossible: Vec<(Span, String, bool, Vec<Span>)>,
    possible: Vec<Span>,
}

impl ArmReach {
    pub(crate) fn is_empty(&self) -> bool {
        self.dropped.is_empty()
            && self.reached.is_empty()
            && self.impossible.is_empty()
            && self.possible.is_empty()
    }
}

/// Records that the arm at `span` is reached.
pub(crate) fn reached(cx: &Ctx, span: Span) {
    cx.e.decl.arm_reach.borrow_mut().reached.push(span);
}

/// Records whether the arm at `span` (an or-pattern's alternative if
/// `alternative`), whose body is checked now, covers this case though a
/// hypothesis rules it out (`why`); `later` are the rows after it that
/// would take the case without it.
pub(crate) fn note_arm_case(
    cx: &Ctx,
    span: Span,
    alternative: bool,
    why: Option<String>,
    later: &[Span],
) {
    let mut reach = cx.e.decl.arm_reach.borrow_mut();
    match why {
        Some(why) => reach
            .impossible
            .push((span, why, alternative, later.to_vec())),
        None => reach.possible.push(span),
    }
}

const CANT_HAPPEN: &str = "this case can't happen";

/// Runs `f`, which checks a compiled pattern match, then warns
/// (`W-UNREACHABLE`) about each arm a case dropped because its constructor
/// can't be there, and that no other branch reached. An arm that's dropped
/// isn't checked, so it may not even be well typed. `recheck` is what the
/// match was compiled from, to tell which arms a hypothesis rules out can
/// be deleted.
pub(crate) fn warn_unreachable<T>(
    cx: &mut Ctx,
    recheck: &Recheck,
    f: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    warn_unreachable_unless(cx, false, recheck, f)
}

/// [`warn_unreachable`], but with no warning for an arm whose case a
/// hypothesis rules out when `as_written`: in a `match` refined as written
/// (`W-MATCH-UNCONFIRMED`), a hypothesis too large to compute can make the
/// proof the checker fills in for a missing case too large to check, where
/// the arm's own proof isn't.
pub(crate) fn warn_unreachable_unless<T>(
    cx: &mut Ctx,
    as_written: bool,
    recheck: &Recheck,
    f: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    let outer = enter_reach(cx);
    let result = f(cx);
    leave_reach(cx, outer, as_written, recheck, result)
}

/// What [`enter_reach`] put aside: the reach of the `match` around this one,
/// and how many errors of failed branches there were. Boxed, as the checks of
/// the arms, and the matches nested in them, stand on the frame that holds it
/// (SW-6814).
pub(crate) struct OuterReach {
    saved: ArmReach,
    errors: usize,
}

/// [`warn_unreachable_unless`] before the arms are checked.
#[inline(never)]
pub(crate) fn enter_reach(cx: &Ctx) -> Box<OuterReach> {
    Box::new(OuterReach {
        saved: cx.e.decl.arm_reach.take(),
        errors: cx.e.attempt.branch_errors.borrow().len(),
    })
}

/// [`warn_unreachable_unless`] once checking the arms gave `result`.
pub(crate) fn leave_reach<T>(
    cx: &mut Ctx,
    outer: Box<OuterReach>,
    as_written: bool,
    recheck: &Recheck,
    result: Result<T>,
) -> Result<T> {
    let result = crate::missing::merge(cx, outer.errors, result);
    warn_unreached(cx, outer, as_written, recheck, result.is_ok())?;
    result
}

/// [`warn_unreachable_unless`]'s warnings, once `f` has checked the match
/// (`checked` if it succeeded), with `outer` the reach the match's own
/// replaced. Out of line and not generic, so that the checks of the arms,
/// and the matches nested in them, don't stand on its frame (SW-6809).
#[allow(clippy::boxed_local)]
#[inline(never)]
fn warn_unreached(
    cx: &mut Ctx,
    outer: Box<OuterReach>,
    as_written: bool,
    recheck: &Recheck,
    checked: bool,
) -> Result<()> {
    let mut here = cx.e.decl.arm_reach.replace(outer.saved);
    if as_written {
        here.impossible.clear();
    }
    if checked {
        // A `match reify` clause is required however its case goes, so it
        // is never warned about as deletable.
        let keep = cx.e.decl.keep_arms.borrow().clone();
        {
            let mut warnings = cx.e.attempt.lambda_warnings.borrow_mut();
            for (span, why) in here.dropped {
                let warned =
                    (warnings.iter()).any(|w| w.labels.first().is_some_and(|l| l.span == span));
                if here.reached.contains(&span) || warned || keep.contains(&span) {
                    continue;
                }
                warnings.push(
                    Diagnostic::warning("W-UNREACHABLE", "this arm can never match")
                        .with_label(span, why),
                );
            }
        }
        let deleted = deletable_arms(
            cx,
            &keep,
            &here.reached,
            &here.possible,
            &here.impossible,
            recheck,
        )?;
        // Each arm offered by every check of it, and no other.
        let mut blocked = cx.e.decl.kept_by_a_check.borrow_mut();
        let spans = (here.possible.iter().copied())
            .chain(here.impossible.iter().map(|(s, ..)| *s))
            .filter(|s| !deleted.contains(s) || here.possible.contains(s));
        for span in spans.collect::<Vec<_>>() {
            if !blocked.contains(&span) {
                blocked.push(span);
            }
        }
        let mut warnings = cx.e.attempt.lambda_warnings.borrow_mut();
        crate::trace::retain(&mut warnings, |w| {
            let held = w.labels.first().is_some_and(|l| blocked.contains(&l.span));
            !(held && w.message == CANT_HAPPEN)
        });
        let needs = |span: Span| arms_needed(&here.impossible, span);
        for (span, why, alternative, _) in &here.impossible {
            let (span, alternative) = (*span, *alternative);
            let warned =
                (warnings.iter()).any(|w| w.labels.first().is_some_and(|l| l.span == span));
            if !deleted.contains(&span) || blocked.contains(&span) || warned {
                continue;
            }
            let what = match alternative {
                true => "this alternative of the pattern can be deleted",
                false => "the arm can be deleted",
            };
            let mut warning =
                Diagnostic::warning("W-UNREACHABLE", CANT_HAPPEN).with_label(span, why.clone());
            let needs = needs(span);
            for later in &needs {
                warning = warning.with_label(*later, "would take its case");
            }
            warnings.push(match needs.is_empty() {
                true => warning.with_note(what),
                false => warning.with_note(format!(
                    "{what} together with what is marked after it, which would otherwise take its \
                     case and may not check for it"
                )),
            });
        }
    }
    Ok(())
}

/// The arms that have to go with the one at `span` when it is deleted, in
/// the order they are written: the later ones that would take a case it
/// covers, and those that would then take theirs. Such an arm may be right
/// only for the cases it has now (`| _, never => never.impossible`), so the
/// one at `span` deleted alone can leave a `match` that doesn't check.
fn arms_needed(impossible: &[(Span, String, bool, Vec<Span>)], span: Span) -> Vec<Span> {
    let mut needed = vec![span];
    let mut next = 0;
    while let Some(&at) = needed.get(next) {
        next += 1;
        for (_, _, _, later) in impossible.iter().filter(|(s, ..)| *s == at) {
            for l in later {
                if !needed.contains(l) {
                    needed.push(*l);
                }
            }
        }
    }
    needed.remove(0);
    needed.sort_by_key(|s| (s.start, s.end));
    needed
}

/// The arms (or or-pattern alternatives) a hypothesis rules out that
/// `W-UNREACHABLE` says can be deleted: every case each covers is ruled
/// out, and the `match` without all of them still checks
/// ([`crate::deletable`]), so deleting every one warned about leaves a
/// `match` that checks. An arm whose case a later row would take without it
/// goes only with that row. When they can't all go, the most that can are
/// chosen from the last arm up, each kept only if those chosen with it can
/// go too: two arms that leave a case the checker won't split when both
/// are gone (`[], []` and `[], [x, ..xs]` leave `[], _`) warn one at a
/// time.
fn deletable_arms(
    cx: &mut Ctx,
    required: &[Span],
    reached: &[Span],
    possible: &[Span],
    impossible: &[(Span, String, bool, Vec<Span>)],
    recheck: &Recheck,
) -> Result<Vec<Span>> {
    // An arm the syntax requires (a `match reify` clause) can't be deleted
    // however its case goes, so it never counts as ruled out.
    let ruled_out = |span: &Span| {
        !required.contains(span)
            && !possible.contains(span)
            && impossible.iter().any(|(s, ..)| s == span)
    };
    // When every arm reached is ruled out, deleting them all would leave
    // a `match` with no arms, which can't be written: the last one stays.
    let kept = match reached.iter().all(ruled_out) {
        true => reached.iter().max_by_key(|s| (s.start, s.end)).copied(),
        false => None,
    };
    let mut arms: Vec<(Span, Vec<Span>)> = Vec::new();
    for (span, _, _, later) in impossible {
        if !ruled_out(span) || kept == Some(*span) {
            continue;
        }
        match arms.iter_mut().find(|(s, _)| s == span) {
            Some((_, needs)) => needs.extend(later.iter().copied()),
            None => arms.push((*span, later.clone())),
        }
    }
    // An arm goes only with the rows that would take its cases.
    loop {
        let before = arms.len();
        let chosen: Vec<Span> = arms.iter().map(|(s, _)| *s).collect();
        arms.retain(|(_, needs)| needs.iter().all(|n| chosen.contains(n)));
        if arms.len() == before {
            break;
        }
    }
    if arms.is_empty() {
        return Ok(Vec::new());
    }
    let all: Vec<Span> = arms.iter().map(|(s, _)| *s).collect();
    if crate::deletable(cx, recheck, &all)? {
        return Ok(all);
    }
    arms.sort_by_key(|(s, _)| std::cmp::Reverse((s.start, s.end)));
    let mut chosen = Vec::new();
    for (span, needs) in arms {
        if !needs.iter().all(|n| chosen.contains(n)) {
            continue;
        }
        chosen.push(span);
        if !crate::deletable(cx, recheck, &chosen)? {
            chosen.pop();
        }
    }
    Ok(chosen)
}

/// The spans of the arms a compiled match's leaves come from.
fn leaf_spans(tree: &Tree, out: &mut Vec<Span>) {
    match tree {
        Tree::Leaf { span, .. } => out.push(*span),
        Tree::Absurd { .. } | Tree::Missing { .. } => {}
        Tree::Guard {
            leaf, otherwise, ..
        } => {
            leaf_spans(leaf, out);
            leaf_spans(otherwise, out);
        }
        Tree::Case { branches, .. } => branches.iter().for_each(|(_, t)| leaf_spans(t, out)),
        Tree::NumCase { arms, default, .. } => {
            arms.iter().for_each(|(_, t)| leaf_spans(t, out));
            leaf_spans(default, out);
        }
        Tree::FinNumbers { numbers, .. } => numbers.subtrees().for_each(|t| leaf_spans(t, out)),
    }
}

/// A case on variable `x`, of the indexed family `d` applied to `args`
/// (docs/proposals/indexed-families.md §6.3, §7.3). In each branch, the
/// constructor's result indices are unified with `args`' by the kernel's
/// unifier (`unify_index`, D149): a conflict makes the branch impossible
/// (its arms are dropped, with `W-UNREACHABLE` if never reached otherwise),
/// a stuck problem is `E-INDEX-STUCK`, and a solution refines the context
/// and the goal, as the kernel will. A constructor no arm matches is
/// accepted if it's impossible, or if one of the variables still to be
/// matched has a type whose every constructor is: the branch is then a case
/// on it with no possible branch.
pub(crate) fn check_case(
    cx: &mut Ctx,
    x: usize,
    d: DataId,
    args: &[Value],
    branches: &[(Vec<Option<Name>>, Tree)],
    goal: &Value,
    span: Span,
) -> Result<Term> {
    // The goal each branch starts from: read back and evaluated again here,
    // in the context every branch starts from.
    let goal = kernel::reread_in(&cx.g(), &cx.env, std::slice::from_ref(goal))?
        .pop()
        .expect("one value in, one out");
    let mut out = Vec::new();
    let mut failed: Vec<Diagnostic> = Vec::new();
    let told_before = cx.e.attempt.branch_errors.borrow().len();
    let scrutinee = cx.show(&Value::Data(d, args.to_vec().into()));
    let split_start = crate::arm_display::root_of(cx, &goal);
    let branch = |cx: &mut Ctx, c: usize| {
        let (names, subtree) = &branches[c];
        let names: Vec<Name> = names
            .iter()
            .zip(&cx.g().data(d).ctors()[c].fields)
            .map(|(name, (field, _))| name.clone().unwrap_or_else(|| field.clone()))
            .collect();
        let mark = cx.mark();
        let saved = cx.save_values();
        cx.e.decl.leaf_log.borrow_mut().path.push(c as u32);
        let split = (&split_start, saved.env());
        let result = case_branch(
            cx, x, d, c, args, &names, subtree, &goal, span, &scrutinee, split,
        );
        cx.e.decl.leaf_log.borrow_mut().path.pop();
        cx.reset(mark);
        cx.restore_values(saved);
        result.map(|body| Branch {
            names,
            body: body.map(Rc::new),
        })
    };
    for c in 0..branches.len() {
        match branch(cx, c) {
            Ok(checked) => out.push(checked),
            Err(e) => {
                if let Err(stop) = crate::branch_failed(cx, e, &mut failed) {
                    // The branches after it are looked at only for their
                    // mistakes.
                    let after = c + 1..branches.len();
                    return Err(crate::arms_after_stop::looked_at(
                        cx,
                        stop,
                        after,
                        &mut |cx, c| branch(cx, c).map(|_| ()),
                    ));
                }
                // What is wrong with the `match` itself, other than a case to
                // list with the rest, would be so again for each constructor.
                let of_match =
                    |e: &Diagnostic| e.primary_span() == Some(span) && !crate::missing::listed(e);
                let others = cx.e.attempt.branch_errors.borrow();
                if failed.last().is_some_and(of_match)
                    || others.iter().skip(told_before).any(of_match)
                {
                    break;
                }
            }
        }
    }
    // Every constructor no arm matches is listed together.
    crate::report_failed_branches(cx, crate::missing::fold(failed))?;
    Ok(Term::Case(cx.level() - 1 - x, d, out.into()))
}

#[allow(clippy::too_many_arguments)]
fn case_branch(
    cx: &mut Ctx,
    x: usize,
    d: DataId,
    c: usize,
    args: &[Value],
    names: &[Name],
    subtree: &Tree,
    goal: &Value,
    span: Span,
    scrutinee: &str,
    split: SplitStart,
) -> Result<Option<Term>> {
    let g = cx.g();
    let ctor_name = g.data(d).ctors()[c].name.clone();
    let goal = goal.clone();
    // Before entering, while `x` is still a variable in the context.
    let number = match subtree {
        Tree::Missing { .. } => fin_missing(cx, x, d, c)?,
        _ => None,
    };
    match enter(cx, x, d, c, args, names, goal)? {
        Entered::Conflict(k) => {
            if !matches!(subtree, Tree::Missing { .. }) {
                let mut spans = Vec::new();
                leaf_spans(subtree, &mut spans);
                let why = format!(
                    "`{ctor_name}` can't be here: {} has type `{scrutinee}`, and matching \
                     `{ctor_name}` would need `{} = {}`",
                    subject(cx, x),
                    cx.show(&k.lhs),
                    cx.show(&k.rhs)
                );
                let mut reach = cx.e.decl.arm_reach.borrow_mut();
                reach
                    .dropped
                    .extend(spans.into_iter().map(|s| (s, why.clone())));
            }
            Ok(None)
        }
        Entered::Stuck(k, reason) => {
            Err(index_stuck(cx, x, &ctor_name, &k, &reason, span, scrutinee))
        }
        Entered::Solved(goal) => {
            // Recorded for the display of the arms below ([`crate::arm_display`]).
            let _split = crate::arm_display::enter_family_split(cx, split.0, x, split.1);
            match subtree {
                Tree::Missing { columns, span, arm } => {
                    if let Some(term) = crate::impossible_case(cx, columns, &goal)? {
                        return Ok(Some(term));
                    }
                    if let Some(missing) = number {
                        return Err(missing.diagnostic(*span));
                    }
                    let ctor = &g.data(d).ctors()[c];
                    // A `Vec`'s cases are written in brackets, as a list's.
                    let brackets = match c {
                        0 if g.env.registry().loaded_data(Builtin::Vec) == Some(d) => {
                            ", written `[]`,"
                        }
                        1 if g.env.registry().loaded_data(Builtin::Vec) == Some(d) => {
                            ", written `[x, ..xs]`,"
                        }
                        _ => "",
                    };
                    Err(crate::missing::diagnostic(
                        *span,
                        vec![(arm.order.clone(), arm.pattern.clone())],
                    )
                    .with_note(format!(
                        "here {} has type `{scrutinee}`, and `{}`{brackets} can be one",
                        subject(cx, x),
                        ctor.name
                    )))
                }
                Tree::Guard { .. }
                    if let Some(Tree::Missing { columns, .. }) =
                        crate::guard_chain_missing(subtree)
                        && let Some(term) = crate::impossible_case(cx, columns, &goal)? =>
                {
                    // The arms are still checked, for their own errors.
                    crate::check_for_errors(cx, subtree, &goal)?;
                    Ok(Some(term))
                }
                tree => check_tree(cx, tree, &goal).map(Some),
            }
        }
    }
}

/// Where the splits of a case start, and the context before this one.
type SplitStart<'a> = (
    &'a (
        Option<Rc<crate::arm_display::Split>>,
        Rc<crate::arm_display::Root>,
    ),
    &'a [Value],
);

/// A missing case on a `Fin`, as a number (D1079): just `number` when
/// `exact` (`FSucc` k times around `FZero` is k), else every number above
/// it (`FSucc` k times around `FSucc _`: above k).
struct FinMissing {
    number: usize,
    exact: bool,
    subject: String,
    ty: String,
}

impl FinMissing {
    fn diagnostic(&self, span: Span) -> Diagnostic {
        let k = self.number;
        if self.exact {
            let what = k.to_string();
            crate::missing::in_words(span, what).with_note(format!(
                "here {} has type `{}`, so it can be {k}",
                self.subject, self.ty
            ))
        } else {
            let listed = crate::list_numbers((0..=k).map(|i| i.to_string()), k + 1);
            let what = format!("numbers other than {listed}, such as {}", k + 1);
            crate::missing::in_words(span, what)
                .with_note("add an arm with a variable or `_` in that position")
        }
    }
}

/// If constructor `c` of `d`, missing from a case on `x`, is a number on a
/// `Fin`: `x` is the library's `Fin`, reached from a column through
/// `FSucc`s' last fields. Read before the branch is entered, while `x` and
/// the fields above it are still variables.
fn fin_missing(cx: &Ctx, x: usize, d: DataId, c: usize) -> Result<Option<FinMissing>> {
    let g = cx.g();
    let (Some(fin), Some((_, fsucc))) = (
        g.env.registry().loaded_data(Builtin::Fin),
        g.env.registry().loaded_ctor(Builtin::FSucc),
    ) else {
        return Ok(None);
    };
    if d != fin {
        return Ok(None);
    }
    // The column above: whose value is `FSucc` around `FSucc` … around `x`,
    // with the most `FSucc`s.
    let (mut root, mut below) = (x, 0);
    for y in 0..x {
        let mut value = force(&g, cx.env[y].clone())?;
        let mut count = 0;
        while let Value::Ctor(d2, c2, fields) = &value
            && *d2 == fin
            && *c2 == fsucc
            && let Some(last) = fields.last()
        {
            count += 1;
            value = force(&g, last.clone())?;
        }
        if count > below
            && let Value::Neutral(Head::Var(l, _, _), spine) = &value
            && *l == x
            && spine.is_empty()
        {
            (root, below) = (y, count);
        }
    }
    let ty = cx.types[root].clone();
    // With the bound known, `FSucc _` may leave one number.
    let only = match crate::numbers::fin_bound(&g, &ty)? {
        Some(Some(n)) if c == fsucc && n == BigUint::from(below + 2) => Some(below + 1),
        _ => None,
    };
    Ok(Some(FinMissing {
        number: only.unwrap_or(below),
        exact: c != fsucc || only.is_some(),
        subject: subject(cx, root),
        ty: cx.show(&ty),
    }))
}

/// What entering a branch found.
enum Entered {
    /// The branch is possible: this is its goal.
    Solved(Value),
    Conflict(Constraint),
    Stuck(Constraint, Reason),
}

/// Enters the branch for constructor `c` of a case on `x`, of type `d`
/// applied to `args`, as the kernel does (§6.3.4): binds the fields as
/// `names`, unifies the result indices with the scrutinee's, and if that
/// succeeds, substitutes `x := c fields` through the context and `goal`.
/// The caller restores the context.
#[allow(clippy::too_many_arguments)]
fn enter(
    cx: &mut Ctx,
    x: usize,
    d: DataId,
    c: usize,
    args: &[Value],
    names: &[Name],
    goal: Value,
) -> Result<Entered> {
    let g = cx.g();
    let data = g.data(d);
    let ctor = &data.ctors()[c];
    let (params, indices) = args.split_at(data.params().len());
    let base = cx.level();
    let mut field_env = params.to_vec();
    for ((_, field_ty), name) in ctor.fields.iter().zip(names) {
        let ty = eval(&g, &field_env, field_ty)?;
        field_env.push(cx.fresh_var(&ty));
        cx.bind_hidden(name.clone(), ty);
    }
    let level = cx.level();
    let result = (ctor.result.iter())
        .map(|r| eval(&g, &field_env, r))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    // The unifier compares with the kernel's conversion, which doesn't look
    // inside solved metavariables: they're substituted first, each group in
    // one call, so what its values share is done once. Only the parameters
    // and the indices are compared and taken apart, so only they are read
    // back unfolded. The context and the goal are read back as written,
    // so a call in them that steps at once stays the call, where reading it
    // back unfolded would compute it (`b: Big (tower 6 3 % 7)`, SW-7439,
    // SW-7440): the unifier only substitutes into them, asks of a context
    // value only whether it is still its own variable (as written or
    // unfolded, a variable reads back as itself), and finds a type's
    // variables by reading it back unfolded itself (`occurs`). A value too
    // large to write out as written is read back unfolded.
    let parts = [params, indices, &result];
    let mut solved = kernel::reread(&g, level, &parts.concat())?.into_iter();
    let mut take = |n: usize| solved.by_ref().take(n).collect::<Vec<_>>();
    let (params, indices, result) = (take(params.len()), take(indices.len()), take(result.len()));
    let parts = [&cx.env[..], &cx.types_to_refine(), &[goal]].concat();
    let mut written = kernel::reread_kept(&g, level, &parts)?.into_iter();
    let env: Vec<Value> = written.by_ref().take(cx.env.len()).collect();
    let types: Vec<Value> = written.by_ref().take(cx.types.len()).collect();
    let extra: Vec<Value> = written.collect();
    let mut scope = Scope {
        env,
        types,
        extra,
        rigid: vec![x],
    };
    let outcome = unify(&g, &mut scope, data.indices(), params, indices, result)?;
    match outcome {
        Outcome::Solved(_) => {}
        Outcome::Conflict(k) => return Ok(Entered::Conflict(k)),
        Outcome::Stuck(k, reason) => return Ok(Entered::Stuck(k, reason)),
    }
    let goal = scope.extra.pop().expect("the goal");
    let value = Value::Ctor(d, c, scope.env[base..].to_vec().into());
    // In one call, so the parts these share are substituted into once.
    let parts = [&scope.env[..base], &scope.types[..base], &[goal]].concat();
    let mut done = kernel::substitute_folded(&g, &scope.env, x, &value, &parts)?.into_iter();
    let mut env: Vec<Value> = done.by_ref().take(base).collect();
    env[x] = value.clone();
    env.extend_from_slice(&scope.env[base..]);
    let mut types: Vec<Value> = done.by_ref().take(base).collect();
    types.extend_from_slice(&scope.types[base..]);
    cx.put_back_unrefined(&mut types);
    let goal = done.next().expect("the goal");
    cx.set_values(env, types);
    Ok(Entered::Solved(goal))
}

/// If the variable at `level` has an indexed family's type, every one of
/// whose constructors conflicts with it: the case on it with every branch
/// impossible. For `()`, and for a missing arm (§7.3).
pub(crate) fn empty_case(
    cx: &mut Ctx,
    level: usize,
    stuck_at: Option<Span>,
) -> Result<Option<Term>> {
    let g = cx.g();
    let Value::Data(d, args) = force(&g, cx.types[level].clone())? else {
        return Ok(None);
    };
    let data = g.data(d);
    if data.indices().is_empty() {
        return Ok(None);
    }
    let scrutinee = cx.show(&Value::Data(d, args.clone()));
    let mut branches = Vec::new();
    for (c, ctor) in data.ctors().iter().enumerate() {
        let names: Vec<Name> = ctor.fields.iter().map(|(x, _)| x.clone()).collect();
        let mark = cx.mark();
        let saved = cx.save_values();
        let entered = enter(cx, level, d, c, &args, &names, Value::Sort(Sort::Prop));
        // For `()`, a stuck constructor is an error: it may be possible.
        let stuck = match (&entered, stuck_at) {
            (Ok(Entered::Stuck(k, reason)), Some(span)) => Some(index_stuck(
                cx, level, &ctor.name, k, reason, span, &scrutinee,
            )),
            _ => None,
        };
        cx.reset(mark);
        cx.restore_values(saved);
        if let Some(stuck) = stuck {
            return Err(stuck);
        }
        if !matches!(entered?, Entered::Conflict(_)) {
            return Ok(None);
        }
        branches.push(Branch { names, body: None });
    }
    Ok(Some(Term::Case(cx.level() - 1 - level, d, branches.into())))
}

/// Whether the variable at `level`, of an indexed family, surely may have a
/// value: a constructor can be here, and there is one for each of its fields.
pub(crate) fn has_value(cx: &mut Ctx, level: usize) -> Result<bool> {
    let g = cx.g();
    let Value::Data(d, args) = force(&g, cx.types[level].clone())? else {
        return Ok(false);
    };
    for (c, ctor) in g.data(d).ctors().iter().enumerate() {
        let names: Vec<Name> = ctor.fields.iter().map(|(x, _)| x.clone()).collect();
        let mark = cx.mark();
        let saved = cx.save_values();
        let base = cx.level();
        let entered = enter(cx, level, d, c, &args, &names, Value::Sort(Sort::Prop));
        let fields = cx.types[base..].to_vec();
        let end = cx.level();
        cx.reset(mark);
        cx.restore_values(saved);
        if !matches!(entered?, Entered::Solved(_)) {
            continue;
        }
        let mut sure = true;
        for ty in &fields {
            sure = sure && crate::not_empty::sure_value(&g, end, ty)?;
        }
        if sure {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `E-INDEX-STUCK`, with hints for `n + 1` (D145).
fn index_stuck(
    cx: &Ctx,
    x: usize,
    ctor: &Name,
    k: &Constraint,
    reason: &Reason,
    span: Span,
    scrutinee: &str,
) -> Diagnostic {
    let (lhs, rhs) = (cx.show(&k.lhs), cx.show(&k.rhs));
    let note = match reason {
        Reason::NotConstructor => {
            "matching works when each index is a variable or built from constructors".to_string()
        }
        Reason::TypeFormer => "types aren't taken apart by matching; matching works when the \
                               index is a variable"
            .to_string(),
        Reason::Occurs => format!(
            "solving `{lhs} = {rhs}` would make a variable contain itself (or its own type)"
        ),
        Reason::Proof => format!(
            "they're proofs of `{}`, and matching never takes proofs apart",
            cx.show(&k.ty)
        ),
        Reason::TypesDiffer { ty_right } => format!(
            "their types, `{}` and `{}`, aren't known to be the same",
            cx.show(&k.ty),
            cx.show(ty_right)
        ),
    };
    let d = Diagnostic::error(
        "E-INDEX-STUCK",
        format!("can't tell whether `{ctor}` can be here"),
    )
    .with_label(
        span,
        format!(
            "{} has type `{scrutinee}`; matching `{ctor}` needs `{lhs} = {rhs}`",
            subject(cx, x)
        ),
    );
    let d = cx.with_opaque_notes(d, &[&k.lhs, &k.rhs]);
    // A stuck `a + b`: neither side is a number or a `Succ` (`+` computes
    // on both sides, `nat_add.rs`). On the scrutinee's side, match on `a`
    // first.
    if let Some((a, b)) = plus(cx, &k.rhs) {
        d.with_note(format!(
            "`+` computes only when one side is a number or a `Succ`, so `{a} + {b}` doesn't \
             compute while both are unknown"
        ))
    } else if let Some((a, b)) = plus(cx, &k.lhs) {
        d.with_note(format!(
            "`+` computes only when one side is a number or a `Succ`, so `{a} + {b}` doesn't \
             compute while both are unknown: match on `{a}` first"
        ))
    } else {
        d.with_note(note)
    }
}

/// How a message refers to the matched variable `x`: by its name, or as
/// "the argument" if it has none.
fn subject(cx: &Ctx, x: usize) -> String {
    match &*cx.names[x] {
        n if n == "_" || n.starts_with('%') => "the argument".to_string(),
        n => format!("`{n}`"),
    }
}

/// If `value` is a stuck `a + b` (the prelude's `Nat.add`): `a` and `b`,
/// shown.
fn plus(cx: &Ctx, value: &Value) -> Option<(String, String)> {
    let g = cx.g();
    let Value::Neutral(Head::Def(id), spine) = value else {
        return None;
    };
    if !g.env.registry().is_def(Builtin::Add, *id) {
        return None;
    }
    let [Elim::App(a, _), Elim::App(b, _)] = &spine[..] else {
        return None;
    };
    if matches!(a, Value::Nat(_)) {
        return None;
    }
    Some((cx.show(a), cx.show(b)))
}
