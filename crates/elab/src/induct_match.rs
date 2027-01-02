//! `match induct (f args) with | eqK … => …` (docs/proposals/function-equations.md
//! §5.3, stage 2b; D2182): functional induction written as a `match`.
//!
//! ```text
//! match induct (countAbove k xs) with
//!   | eq1 => …
//!   | eq2IfTrue x rest h ih => …
//!   | eq2IfFalse x rest h ih => …
//! ```
//!
//! is the application of `countAbove.induct` (stage 2a, `equations/induct.rs`)
//! with the motive worked out from the goal and one case for each
//! alternative:
//!
//! - the call's arguments in the motive's places (after the fixed prefix) are
//!   distinct variables of the context; the **motive** is the goal with the
//!   call replaced by the motive's result parameter and those variables by the
//!   motive's other parameters. An implicit or `auto` argument there, given
//!   by name or left out, is the elaborated call's: a variable too, but a
//!   proof may be any term, as nothing depends on which it is
//!   ([`hidden_target`]);
//! - the variables in scope whose types mention the call or one of those
//!   variables (and, in turn, those whose types mention one of them) are
//!   **generalised** as a `match` on an expression generalises
//!   (`matching.rs`): the motive takes them as premises, so each case is given
//!   them refined (under their own names, not bound by the alternative) and
//!   each `ih` takes them as premises;
//! - an alternative is named after its case and binds the case's variables,
//!   hypotheses and induction hypotheses by position (`_` ignores one); the
//!   alternatives may come in any order and all are required.
//!
//! The term it writes is `f.induct` applied to the fixed prefix, the motive,
//! the cases, the variables and the generalised ones; the kernel checks it.

use std::rc::Rc;
use stitchwort_core::Ev;
use stitchwort_core::ProofMark;

use stitchwort_core::collections::HashMap;
use stitchwort_core::value::{DUMMY_LEVEL, Head, force};
use stitchwort_core::{Icit, Name, Term, Value};
use stitchwort_syntax::ast::{Bracket, Expr, InductAlt};
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::{
    Ctx, Result, check, infer, insert, quote_folded, quote_unfolded, within_read_work,
};
use crate::lift;
use crate::matching::{free_levels, is_var, same_shifted, same_shifted_but_proofs};

/// `match induct …` where no type is expected: its type is a new unknown,
/// which the motive then can't be worked out from.
pub(crate) fn infer_induct(_cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    Err(
        Diagnostic::match_motive("`match induct` needs a goal to work from")
            .with_label(expr.span(), "no type is expected here")
            .with_note(
                "the motive is the goal with the call abstracted: use `match induct` as the body \
                 of a theorem, or where a proposition is expected",
            ),
    )
}

fn motive_error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::match_motive(message)
        .with_label(span, "this `match induct`")
        .with_note(
            "the explicit `f.induct`, with the motive written out, is the fallback \
             (docs/proposals/function-equations.md §5.3)",
        )
}

/// The binders of a telescope of function types, by name and mode.
fn telescope(cx: &Ctx, ty: &Value) -> Result<Vec<(Name, Icit)>> {
    let g = cx.g();
    let mut out = Vec::new();
    let mut cur = ty.clone();
    while let Value::Pi(name, icit, _, cod, _) = force(&g, cur.clone())? {
        out.push((name, icit));
        cur = cod.apply(&g, Value::dummy_var())?;
    }
    Ok(out)
}

/// The call as `f a b …`: the function's name and the arguments written.
/// `xs.f a` (dot form) reads as `f xs a`, as an ordinary call does, with
/// `f`'s full name for the dot's namespace lookup.
fn spine(cx: &mut Ctx, call: &Expr) -> Result<Option<(stitchwort_syntax::ast::Name, Vec<Expr>)>> {
    let mut args = Vec::new();
    let mut e = call;
    loop {
        match e {
            Expr::App(f, a) => {
                args.push((**a).clone());
                e = f;
            }
            Expr::Bracketed(inner, _) => e = inner,
            Expr::Var(name) => {
                args.reverse();
                return Ok(Some((name.clone(), args)));
            }
            Expr::Field(recv, field, id) => {
                args.reverse();
                let written: Vec<crate::check::Arg<'_>> =
                    args.iter().map(crate::check::Arg::Explicit).collect();
                let Some(((Term::Def(f), _), full)) =
                    crate::dot::prefix_form(cx, recv, field, id, &written)?
                else {
                    return Ok(None);
                };
                let mut all = Vec::new();
                for arg in full {
                    let crate::check::Arg::Explicit(e) = arg else {
                        return Ok(None);
                    };
                    all.push(e.clone());
                }
                let name = stitchwort_syntax::ast::Name {
                    text: cx.g().def(f).name().to_string(),
                    span: field.span,
                };
                return Ok(Some((name, all)));
            }
            _ => return Ok(None),
        }
    }
}

fn list(names: impl IntoIterator<Item = impl AsRef<str>>) -> String {
    let names: Vec<String> = names
        .into_iter()
        .map(|n| format!("`{}`", n.as_ref()))
        .collect();
    names.join(", ")
}

/// Maps the context's variables and the call to the motive's: a term in the
/// `base` variables of the `match induct`, to one in `depth`.
struct Abstract<'a> {
    base: usize,
    depth: usize,
    call: &'a Term,
    /// Whether the call is found up to its proofs ([`is_call`]).
    but_proofs: bool,
    /// The level of the motive's result parameter.
    result: usize,
    /// Where each variable that is replaced goes.
    map: &'a HashMap<usize, usize>,
}

impl Abstract<'_> {
    fn apply(&self, g: &Ev, term: &Term) -> Result<Term> {
        let hook = |t: &Term, under: usize| {
            is_call(g, self.call, t, under, self.but_proofs)
                .then(|| Term::Var(self.depth + under - 1 - self.result))
        };
        lift::replace_with(
            g,
            term,
            self.base,
            &|l| {
                let new = self.map.get(&l).copied().unwrap_or(l);
                Ok(Term::Var(self.depth - 1 - new))
            },
            &hook,
        )
    }
}

/// `abstracted`, which [`Abstract`] made of `ty` read back unfolded, with the
/// definitions in it as `ty` has them where that is the same type: `x ∈ s`,
/// not the `match` it stands for, which has no reading and which no one wrote.
///
/// The call is looked for in the unfolded type, since a definition may hide
/// one. So the type as written, abstracted in the same way, is taken only if
/// unfolding it gives `abstracted`, and where that is found within the steps
/// of a read-back ([`within_read_work`]).
fn as_written(
    cx: &Ctx,
    abs: &Abstract<'_>,
    call: &Term,
    ty: &Value,
    abstracted: Term,
) -> Result<Term> {
    let g = cx.g();
    let budget = &g.machine.budget;
    let too_large = budget.take_too_large();
    let written = within_read_work(&g, || -> Result<Option<Term>> {
        let written = Abstract { call, ..*abs }.apply(&g, &quote_folded(&g, abs.base, ty)?)?;
        let unfolded = quote_unfolded(&g, abs.depth, &cx.eval(&written)?)?;
        Ok(same_shifted(&unfolded, &abstracted, 0, 0).then_some(written))
    });
    budget.take_too_large();
    budget.set_too_large(too_large);
    match written {
        Ok(written) => Ok(written.flatten().unwrap_or(abstracted)),
        Err(_) if budget.exhausted().is_none() => Ok(abstracted),
        Err(e) => Err(e),
    }
}

/// Whether `t`, under `under` binders, is `call`; with `but_proofs`, up to
/// its proof arguments: the call's own may be one the search found, and the
/// goal's another.
fn is_call(g: &Ev, call: &Term, t: &Term, under: usize, but_proofs: bool) -> bool {
    match but_proofs {
        true => same_shifted_but_proofs(g, call, t, under, 0),
        false => same_shifted(call, t, under, 0),
    }
}

/// What the call has in one of the motive's places.
struct Target {
    term: Term,
    /// The variable it is, which the motive abstracts; a proof may be none.
    level: Option<usize>,
}

/// Which of `f`'s arguments is in each of the last `k` places of `f.induct`,
/// the motive's, read off its conclusion `motive … (f …)`.
fn argument_places(induct_ty: &Term, k: usize) -> Vec<Option<usize>> {
    let (mut conclusion, mut params) = (induct_ty.strip_loc(), 0);
    while let Term::Pi(_, _, _, cod, _) = conclusion {
        conclusion = cod.strip_loc();
        params += 1;
    }
    let mut places = vec![None; k];
    if let Some(call) = conclusion.spine().1.last() {
        for (i, arg) in call.spine().1.into_iter().enumerate() {
            if let Term::Var(ix) = arg.strip_loc()
                && *ix < k
                && *ix < params
            {
                places[k - 1 - ix] = Some(i);
            }
        }
    }
    places
}

/// The target for `f`'s implicit or `auto` parameter `name`, of type `ty`,
/// for which the elaborated call has `arg`; `taken` are the variables that
/// are targets already.
fn hidden_target(
    cx: &Ctx,
    (name, ty): (&Name, &Value),
    arg: Option<&Term>,
    taken: &[Target],
    (span, call): (Span, Span),
) -> Result<Target> {
    let unknown = || {
        motive_error(
            span,
            format!("`match induct` needs the call's argument `{name}`, which isn't known here"),
        )
        .with_label(call, format!("`{name}` is left out of this call"))
        .with_note(format!("give it by name: `[{name} := …]`"))
    };
    let term = arg.ok_or_else(unknown)?.clone();
    let level = match force(&cx.g(), cx.eval(&term)?)? {
        Value::Neutral(Head::Meta(_), _) => {
            return Err(unknown());
        }
        Value::Neutral(Head::Var(l, _, _), spine) if spine.is_empty() => Some(l),
        _ => None,
    }
    .filter(|l| is_var(&cx.env[*l], *l) && taken.iter().all(|t| t.level != Some(*l)));
    if level.is_none() && !crate::rewrite::is_proof_type(cx, ty)? {
        return Err(motive_error(
            span,
            "the arguments of the call in the motive's places must be distinct variables",
        )
        .with_label(
            call,
            format!("the argument `{name}` isn't a variable of its own here"),
        )
        .with_note(
            "the motive abstracts them, which a term can't be; generalise them first \
             (a fixed prefix and a proof may be any terms)",
        ));
    }
    Ok(Target { term, level })
}

/// `match induct …` checked against `goal`.
pub(crate) fn check_induct(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Term> {
    let Expr::Induct { call, alts, span } = expr else {
        unreachable!("only called on `match induct`")
    };
    let outer = *span;
    let written = Span::new(span.file, span.start, call.span().end);
    let span = written;
    let g = cx.g();
    let base = cx.level();
    // By its type, so a stuck call of a definition into `Prop`
    // (`FullyReacted (react polymer)`) is one.
    if !crate::cases::is_proposition(cx, goal)? {
        return Err(Diagnostic::match_motive(
            "`match induct` proves a proposition, and this isn't one",
        )
        .with_label(span, "the goal here isn't a proposition")
        .with_note(
            "the motive of `f.induct` is a proposition; for a definition that computes data, \
             state what it should satisfy as a theorem and use `match induct` there",
        ));
    }
    let Some((head, owned_args)) = spine(cx, call)? else {
        return Err(motive_error(
            call.span(),
            "`match induct` takes a call of a function written as `f a b …`",
        )
        .with_label(call.span(), "this isn't a function applied to arguments"));
    };
    let args: Vec<&Expr> = (owned_args.iter())
        .filter(|a| !matches!(a, Expr::NamedArg(_, _, _, Bracket::Square)))
        .collect();
    // The call, as the goal says it, for the occurrence test.
    let (call_term, call_ty) = infer(cx, call)?;
    let (call_term, _) = insert(cx, call_term, call_ty)?;
    let mut call_normal = quote_unfolded(&g, base, &cx.eval(&call_term)?)?;
    if let Term::Def(f) = call_term.spine().0.strip_loc()
        && cx.e.has_error(*f)
    {
        return Err(crate::module::failed_name(&head));
    }
    // `f.induct`.
    let induct_name = stitchwort_syntax::ast::Name {
        text: format!("{}.induct", head.text),
        span: head.span,
    };
    // `f.induct` is the compiler's, at the span of the `f` the call (inferred
    // above) already noted: noting it too would replace that reference.
    let looked_up =
        crate::Elaborator::unnoted_in(cx, |cx| infer(cx, &Expr::Var(induct_name.clone())));
    // Only its telescope is read, so its implicit and instance arguments are
    // left uninserted: inserted here, they would be unknowns that nothing
    // solves, and an instance argument's search would fail on its unknown
    // type (`Ord _v`; SW-6249).
    let (induct_term, induct_ty) = match looked_up {
        Ok(found) => found,
        Err(d) => return Err(no_induct(d, &head.text, call.span())),
    };
    // The fixed prefix: the explicit parameters before the motive.
    let mut prefix = 0;
    let mut fixed_names: Vec<Name> = Vec::new();
    for (name, icit) in telescope(cx, &induct_ty)? {
        if &*name == "motive" {
            break;
        }
        if icit == Icit::Explicit {
            prefix += 1;
        } else {
            fixed_names.push(name);
        }
    }
    if args.len() < prefix {
        return Err(motive_error(
            call.span(),
            format!(
                "`{}` is given {} argument{}, but the fixed prefix of `{}` takes {prefix}",
                head.text,
                args.len(),
                if args.len() == 1 { "" } else { "s" },
                induct_name.text
            ),
        ));
    }
    let mut applied = Expr::Var(induct_name.clone());
    let mut explicit = 0;
    for a in &owned_args {
        let fixed = match a {
            Expr::NamedArg(x, _, _, Bracket::Square) => fixed_names.iter().any(|n| **n == *x.text),
            _ => {
                explicit += 1;
                explicit <= prefix
            }
        };
        if fixed {
            applied = Expr::App(Box::new(applied), Box::new(a.clone()));
        }
    }
    let (with_prefix, ty) = crate::Elaborator::unnoted_in(cx, |cx| infer(cx, &applied))?;
    let (with_prefix, ty) = insert(cx, with_prefix, ty)?;
    let Value::Pi(_, _, motive_ty, rest, _) = force(&g, ty)? else {
        return Err(motive_error(span, "`f.induct` has no motive"));
    };
    // The motive's parameters: the targets, then the result.
    let params = telescope(cx, &motive_ty)?;
    let k = params.len().saturating_sub(1);
    // The cases, and the targets after them, with the cases' own binders.
    let rest_dummy = rest.apply(&g, Value::dummy_var())?;
    let after = telescope(cx, &rest_dummy)?;
    let ncases = after.len().saturating_sub(k);
    let mut cases: Vec<(Name, Vec<Name>)> = Vec::new();
    {
        let mut cur = rest_dummy.clone();
        for _ in 0..ncases {
            let Value::Pi(name, _, dom, cod, _) = force(&g, cur)? else {
                unreachable!("counted")
            };
            let own = telescope(cx, &dom)?;
            cases.push((name, own.into_iter().map(|(n, _)| n).collect()));
            cur = cod.apply(&g, Value::dummy_var())?;
        }
    }
    // The targets are distinct variables.
    let written = &args[prefix..];
    let icits: Vec<Icit> = after[ncases..].iter().map(|(_, icit)| *icit).collect();
    let taken = icits.iter().filter(|i| **i == Icit::Explicit).count();
    let hidden = taken < k;
    if written.len() != taken {
        return Err(motive_error(
            call.span(),
            format!(
                "`{}` is given {} argument{} after the fixed prefix, but it takes {taken}",
                head.text,
                written.len(),
                if written.len() == 1 { "" } else { "s" },
            ),
        ));
    }
    // An `auto` proof left out of the call is still to be searched for.
    if hidden {
        let value = cx.eval(&call_term)?;
        cx.e.settle(cx, [&value], &mut Default::default())?;
        call_normal = quote_unfolded(&g, base, &cx.eval(&call_term)?)?;
    }
    let places = match induct_term.strip_loc() {
        Term::Def(id) if hidden => argument_places(g.def(*id).ty(), k),
        _ => vec![None; k],
    };
    let call_args = call_term.spine().1;
    let mut written = written.iter();
    let mut targets: Vec<Target> = Vec::new();
    let mut place_ty = (*motive_ty).clone();
    for (icit, place) in icits.iter().zip(places) {
        let Value::Pi(name, _, dom, cod, _) = force(&g, place_ty)? else {
            unreachable!("counted")
        };
        let target = if *icit == Icit::Explicit {
            let a = written.next().expect("counted");
            let level = match a {
                Expr::Var(name) => cx.lookup(&name.text).filter(|&l| is_var(&cx.env[l], l)),
                _ => None,
            };
            match level {
                Some(l) if targets.iter().all(|t| t.level != Some(l)) => Target {
                    term: Term::Var(base - 1 - l),
                    level,
                },
                Some(_) => {
                    return Err(motive_error(
                        span,
                        "the arguments of the call in the motive's places must be distinct \
                         variables",
                    )
                    .with_label(a.span(), "this variable is already one of them")
                    .with_note(
                        "generalise them first: state the theorem for a fresh variable and \
                         apply it",
                    ));
                }
                None => {
                    return Err(motive_error(
                        span,
                        "the arguments of the call in the motive's places must be distinct \
                         variables",
                    )
                    .with_label(a.span(), "this isn't a variable of the context")
                    .with_note(
                        "the motive abstracts them, which a term can't be; generalise them \
                         first (a fixed prefix may be any terms)",
                    ));
                }
            }
        } else {
            let arg = place.and_then(|i| call_args.get(i).copied());
            hidden_target(cx, (&name, &dom), arg, &targets, (span, call.span()))?
        };
        place_ty = cod.apply(&g, cx.eval(&target.term)?)?;
        targets.push(target);
    }
    let levels: Vec<usize> = targets.iter().filter_map(|t| t.level).collect();
    // `with ?`: an alternative for every case, naming its binders, whose
    // body is a hole, so each case's goal is listed.
    let listing = alts.is_empty();
    let hole_at = Span::new(outer.file, outer.end.saturating_sub(1), outer.end);
    let synthesized: Vec<InductAlt> = cases
        .iter()
        .enumerate()
        .map(|(arm, (case, own))| {
            let at = |text: &str| stitchwort_syntax::ast::Name {
                text: text.to_string(),
                span: hole_at,
            };
            InductAlt {
                case: at(case),
                binders: own
                    .iter()
                    .map(|n| at(if n.starts_with('%') { "_" } else { n }))
                    .collect(),
                body: Expr::Goal(hole_at),
                span: hole_at,
                arm,
                of: 1,
            }
        })
        .collect();
    let alts: &[InductAlt] = if listing { &synthesized } else { alts };
    same_names_in_each_case(alts)?;
    // The cases of the alternatives.
    let expected: Vec<String> = cases.iter().map(|(n, _)| n.to_string()).collect();
    let mut chosen: Vec<Option<&InductAlt>> = vec![None; cases.len()];
    for alt in alts {
        match cases.iter().position(|(n, _)| **n == *alt.case.text) {
            None => {
                return Err(Diagnostic::error(
                    "E-INDUCT-CASE",
                    format!("`{}` isn't a case of `{}`", alt.case.text, induct_name.text),
                )
                .with_label(alt.case.span, "no case has this name")
                .with_note(format!("the cases are {}", list(&expected))));
            }
            Some(i) => {
                if let Some(first) = chosen[i] {
                    return Err(Diagnostic::error(
                        "E-INDUCT-CASE",
                        format!("the case `{}` has two alternatives", alt.case.text),
                    )
                    .with_label(alt.case.span, "this one")
                    .with_label(first.case.span, "and this one"));
                }
                chosen[i] = Some(alt);
            }
        }
    }
    let missing: Vec<&str> = chosen
        .iter()
        .zip(&expected)
        .filter(|(c, _)| c.is_none())
        .map(|(_, n)| n.as_str())
        .collect();
    if !missing.is_empty() {
        return Err(Diagnostic::error(
            "E-NONEXHAUSTIVE",
            format!("this `match induct` has no arm for {}", list(&missing)),
        )
        .with_label(span, "every case of `f.induct` needs one")
        .with_note(format!("the cases are {}", list(&expected))));
    }
    // The motive.
    let call_written = quote_folded(&g, base, &cx.eval(&call_term)?)?;
    let goal_term = quote_unfolded(&g, base, goal)?;
    let type_terms: Vec<Term> = (0..base)
        .map(|l| quote_unfolded(&g, base, &cx.types[l]))
        .collect::<std::result::Result<_, _>>()?;
    // The variables to generalise: those whose types mention the call or a
    // target, and those whose types mention one generalised.
    let mut copied: Vec<usize> = Vec::new();
    for (l, ty) in type_terms.iter().enumerate() {
        if levels.contains(&l) {
            continue;
        }
        let free = free_levels(ty, base);
        let unrefined = is_var(&cx.env[l], l) || cx.lets[l].is_some();
        if unrefined
            && (ty
                .subterms()
                .any(|(t, under)| is_call(&g, &call_normal, t, under, hidden))
                || free
                    .iter()
                    .any(|f| levels.contains(f) || copied.contains(f)))
        {
            copied.push(l);
        }
    }
    // Those that stay as they are in every case, which the hypotheses that the
    // cases are given mention.
    let mut fixed: Vec<usize> = (copied.iter().map(|&l| &type_terms[l]))
        .chain([&goal_term])
        .flat_map(|t| free_levels(t, base))
        .filter(|l| !levels.contains(l) && !copied.contains(l) && is_var(&cx.env[*l], *l))
        .collect();
    fixed.sort_unstable();
    fixed.dedup();
    let fixed: Rc<[usize]> = fixed.into();
    let mark = cx.mark();
    // The statement as written, where the goal is it ([`Ctx::statement`]).
    // Without one, the goal as written: a case's own type is the motive at
    // the equation's right side (`0 ≤ [].length` for `countAbove k []`), so
    // only a term with the call in it can show the call for each case.
    let stated = match (cx.statement.as_ref()).filter(|s| s.at == expr.span() && s.level == base) {
        Some(s) => Some(s.term.clone()),
        None => stitchwort_core::value::quote_as_written(&g, base, goal)
            .ok()
            .map(Rc::new),
    };
    let built = (|| -> Result<(Term, Value, Option<Term>)> {
        // The motive's parameters, bound; the targets map onto them.
        let mut cur = (*motive_ty).clone();
        let mut names: Vec<Name> = Vec::new();
        for _ in 0..params.len() {
            let Value::Pi(name, _, dom, cod, binder) = force(&g, cur)? else {
                unreachable!("counted")
            };
            cx.bind_hidden(name.clone(), (*dom).clone());
            names.push(name);
            cur = cod.open(&g, cx.level() - 1, binder)?;
        }
        let mut map: HashMap<usize, usize> = HashMap::default();
        for (i, target) in targets.iter().enumerate() {
            if let Some(l) = target.level {
                map.insert(l, base + i);
            }
        }
        let result = base + k;
        let mut copy_types: Vec<(Name, Term)> = Vec::new();
        for &l in &copied {
            let depth = cx.level();
            let abs = Abstract {
                base,
                depth,
                call: &call_normal,
                but_proofs: hidden,
                result,
                map: &map,
            };
            let ty = abs.apply(&g, &type_terms[l])?;
            let ty = as_written(cx, &abs, &call_written, &cx.types[l].clone(), ty)?;
            let value = cx.eval(&ty)?;
            cx.bind_hidden(cx.names[l].clone(), value);
            map.insert(l, depth);
            copy_types.push((cx.names[l].clone(), ty));
        }
        let depth = cx.level();
        let abs = Abstract {
            base,
            depth,
            call: &call_normal,
            but_proofs: hidden,
            result,
            map: &map,
        };
        let body = abs.apply(&g, &goal_term)?;
        let mut body = as_written(cx, &abs, &call_written, goal, body)?;
        // Only the targets and the premises are replaced: the call stays,
        // with the case's targets in it (`countAbove k [x, ..xs]`).
        let stated_body = stated.as_ref().and_then(|t| {
            let to = |l: usize| Ok(Term::Var(depth - 1 - map.get(&l).copied().unwrap_or(l)));
            lift::replace_with(&g, t, base, &to, &|_, _| None).ok()
        });
        for (name, ty) in copy_types.into_iter().rev() {
            body = Term::Pi(
                name,
                Icit::Explicit,
                Rc::new(ty),
                Rc::new(body),
                ProofMark::Unknown,
            );
        }
        for name in names.into_iter().rev() {
            body = Term::Lam(name, Icit::Explicit, Rc::new(body), ProofMark::Unknown);
        }
        Ok((body, cur, stated_body))
    })();
    cx.reset(mark);
    let (motive_term, _, stated_body) = built?;
    let shape = Shape {
        stated: stated_body,
        base,
        k,
    };
    let motive = cx.eval(&motive_term)?;
    // `f.induct` with the motive; its cases are the alternatives.
    let ty = rest.apply(&g, motive.clone())?;
    let mut term = Term::app(with_prefix, motive_term);
    let mut cur = ty;
    let mut cur_shape = rest_dummy.clone();
    for (i, alt) in chosen.iter().enumerate() {
        let alt = alt.expect("none missing");
        let Value::Pi(_, _, dom, cod, _) = force(&g, cur)? else {
            unreachable!("counted")
        };
        // The same case with an unknown motive: its conclusion keeps the
        // targets the case is for.
        let Value::Pi(_, _, dom_shape, cod_shape, _) = force(&g, cur_shape)? else {
            unreachable!("counted")
        };
        cur_shape = cod_shape.apply(&g, Value::dummy_var())?;
        let shown = (listing || alt.of > 1).then(|| shown_alternative(alt));
        let saved = std::mem::replace(
            &mut cx.e.goals.borrow_mut().alternative,
            shown.as_deref().map(Into::into),
        );
        let case = alternative(
            cx,
            alt,
            &cases[i],
            &induct_name.text,
            (&dom, &dom_shape),
            (&copied, &fixed),
            &shape,
        );
        cx.e.goals.borrow_mut().alternative = saved;
        let case = case.map_err(|e| match &shown {
            Some(shown) if !listing => in_alternative(e, shown, alt),
            _ => e,
        })?;
        cur = cod.apply(&g, cx.eval(&case)?)?;
        term = Term::app(term, case);
    }
    for target in targets {
        let Value::Pi(_, icit, _, cod, binder) = force(&g, cur)? else {
            unreachable!("counted")
        };
        cur = match target.level {
            Some(l) => cod.open(&g, l, binder)?,
            None => cod.apply(&g, cx.eval(&target.term)?)?,
        };
        term = Term::app_icit(term, target.term, icit);
    }
    // Applied to the variables the motive took as premises.
    for &l in &copied {
        let Value::Pi(_, _, _, cod, binder) = force(&g, cur)? else {
            return Err(motive_error(
                span,
                "the motive's premises aren't as expected",
            ));
        };
        cur = cod.open(&g, l, binder)?;
        term = Term::app(term, Term::Var(base - 1 - l));
    }
    if !cx.unify(&cur, goal)? {
        let shown = crate::pretty::term_for_message_in(
            &g,
            cx.e,
            &cx.shown_names(false),
            &cx.quote_unfolded(&cur)?,
        );
        return Err(motive_error(
            span,
            "the motive worked out from the goal doesn't give the goal back",
        )
        .with_label(call.span(), format!("this call gives `{shown}`"))
        .with_note(
            "the goal mentions the call or its variables where abstracting them isn't \
             type-correct, as `match` on an expression can't generalise either",
        ));
    }
    Ok(term)
}

/// What a case of a `match induct` has that is about variables bound outside
/// it, by level: for the note of [`fixed_note`].
pub(crate) struct Fixed {
    /// The variables that the induction leaves as they are in every case, and
    /// that its hypotheses may mention.
    variables: Rc<[usize]>,
    /// The case's induction hypotheses.
    hypotheses: Vec<usize>,
}

/// The note where something of type `found` was given for `expected`, a
/// premise of an induction hypothesis about one of the variables that stay
/// fixed, and differs from it just there: `… = Some out` is wanted, and the
/// inner call gave `Some inner`. The hypothesis holds only for that variable,
/// as it was bound outside the induction (SW-9447).
pub(crate) fn fixed_note(cx: &Ctx, expected: &Value, found: &Value) -> Option<String> {
    let fixed = cx.fixed_in_case.as_ref()?;
    let (g, level) = (cx.g(), cx.level());
    let folded = |value: &Value| quote_folded(&g, level, value).ok();
    let (wanted, given) = (folded(expected)?, folded(found)?);
    let Term::Var(ix) = only_difference(&wanted, &given)?.0 else {
        return None;
    };
    let l = level.checked_sub(*ix + 1)?;
    if !fixed.variables.contains(&l) {
        return None;
    }
    let of = fixed.hypotheses.iter().copied().find(|&h| {
        let mut ty = cx.types[h].clone();
        while let Ok(Value::Pi(_, _, premise, rest, _)) = force(&g, ty) {
            if folded(&premise).is_some_and(|premise| same_shifted(&premise, &wanted, 0, 0)) {
                return true;
            }
            let Ok(rest) = rest.apply(&g, Value::dummy_var()) else {
                return false;
            };
            ty = rest;
        }
        false
    })?;
    let names = cx.shown_names(false);
    let (v, hypothesis) = (&names[l], &names[of]);
    Some(format!(
        "`{v}` was bound before this `match induct`, so it is the same in every case, and \
         `{hypothesis}` is about that `{v}` only. To have it for any, say so in the statement: \
         move `{v}` and the hypotheses about it into what is proved, `∀ ({v}: …) => … → …`, and \
         take them in each case with `{v} … =>`"
    ))
}

/// The parts of `a` and `b` where alone they differ: the smallest, going down
/// through calls, constructors and equations. `None` if they are the same.
fn only_difference<'a>(a: &'a Term, b: &'a Term) -> Option<(&'a Term, &'a Term)> {
    let (mut a, mut b) = (a.strip_loc(), b.strip_loc());
    if same_shifted(a, b, 0, 0) {
        return None;
    }
    loop {
        let pairs: Vec<(&Term, &Term)> = match (a, b) {
            (Term::App(f, x, _), Term::App(h, y, _)) => vec![(f, h), (x, y)],
            (Term::Ctor(d, c, xs), Term::Ctor(e, k, ys)) if (d, c) == (e, k) => {
                xs.iter().zip(ys).map(|(x, y)| (&**x, &**y)).collect()
            }
            (Term::Eq(_, l, r), Term::Eq(_, m, s)) => vec![(l, m), (r, s)],
            _ => return Some((a, b)),
        };
        let mut apart = pairs.into_iter().filter(|(x, y)| !same_shifted(x, y, 0, 0));
        match (apart.next(), apart.next()) {
            (Some((x, y)), None) => (a, b) = (x.strip_loc(), y.strip_loc()),
            _ => return Some((a, b)),
        }
    }
}

/// An alternative as written, `` `eq3 _ ih` ``.
fn shown_alternative(alt: &InductAlt) -> String {
    let mut shown = format!("`{}", alt.case.text);
    for b in &alt.binders {
        shown.push(' ');
        shown.push_str(&b.text);
    }
    shown.push('`');
    shown
}

/// `error`, from the body of an arm with several cases, with a note naming
/// the alternative it is in: the body is checked once per case, as an
/// or-pattern's is (D3694).
fn in_alternative(mut error: Diagnostic, shown: &str, alt: &InductAlt) -> Diagnostic {
    if error.code == crate::goals::UNFINISHED
        || crate::undo::fatal(&error)
        || error
            .detail
            .as_ref()
            .is_some_and(|d| d.alternative.is_some())
    {
        return error;
    }
    let note = format!("this error is in the alternative {shown}");
    error.add_note(note.clone());
    error.detail_mut().alternative = Some(stitchwort_syntax::AlternativeError {
        arm: alt.span,
        shown: vec![shown.to_string()],
        cases: alt.of,
        note,
    });
    error
}

/// Every alternative of an arm with several cases binds the same names
/// (D3694); `_` binds none.
fn bound(alt: &InductAlt) -> Vec<&str> {
    (alt.binders.iter())
        .map(|b| b.text.as_str())
        .filter(|t| *t != "_")
        .collect()
}

fn same_names_in_each_case(alts: &[InductAlt]) -> Result<()> {
    for alt in alts.iter().filter(|a| a.of > 1) {
        let mine = bound(alt);
        for other in alts.iter().filter(|o| o.arm == alt.arm && o.of > 1) {
            if let Some(name) = mine.iter().find(|n| !bound(other).contains(n)) {
                return Err(Diagnostic::error(
                    "E-OR-PATTERN-BINDS",
                    format!(
                        "`{name}` is bound in {} but not in {}",
                        shown_alternative(alt),
                        shown_alternative(other)
                    ),
                )
                .with_label(alt.case.span, format!("`{name}` is bound here"))
                .with_label(other.case.span, "this alternative doesn't bind it")
                .with_note(
                    "every alternative of an arm binds the same names; use `_` in the \
                     alternatives that don't use one",
                ));
            }
        }
    }
    Ok(())
}

/// The statement of a `match induct` as written, with the call and the
/// targets abstracted, to show a case's goal as written.
struct Shape {
    /// In the context of `base` variables, then the motive's parameters
    /// (`k` targets and the result) and the premises it takes.
    stated: Option<Term>,
    base: usize,
    k: usize,
}

impl Shape {
    /// The statement for one case: its targets put in place of the motive's
    /// parameters. `shape` is the case's conclusion for an unknown motive,
    /// `premises` the levels of the premises bound for `copied`. Display only,
    /// so a case it can't be made for has none.
    fn for_case(
        &self,
        cx: &Ctx,
        shape: &Value,
        copied: &[usize],
        premises: &[usize],
        at: Span,
    ) -> Option<crate::check::Statement> {
        let g = cx.g();
        let stated = self.stated.as_ref()?;
        let Value::Neutral(stitchwort_core::value::Head::Var(DUMMY_LEVEL, _, _), spine) =
            force(&g, shape.clone()).ok()?
        else {
            return None;
        };
        let args: Vec<Term> = spine
            .into_vec()
            .into_iter()
            .map(|e| match e {
                stitchwort_core::value::Elim::App(v, _) => cx.quote_folded(&v).ok(),
                _ => None,
            })
            .collect::<Option<_>>()?;
        if args.len() != self.k + 1 {
            return None;
        }
        let depth = cx.level();
        let params = self.base + self.k + 1;
        let term = lift::replace_with(
            &g,
            stated,
            params + copied.len(),
            &|l| {
                let level = if l < self.base {
                    match copied.iter().position(|&c| c == l) {
                        Some(j) => premises[j],
                        None => l,
                    }
                } else if l < params {
                    return Ok(args[l - self.base].clone());
                } else {
                    premises[l - params]
                };
                Ok(Term::Var(depth - 1 - level))
            },
            &|_, _| None,
        )
        .ok()?;
        Some(crate::check::Statement {
            term: Rc::new(term),
            level: depth,
            at,
            outer: None,
        })
    }
}

/// One alternative: its binders, the generalised variables refined, and the
/// body, as a function of both, against the case's type `ty`.
fn alternative(
    cx: &mut Ctx,
    alt: &InductAlt,
    case: &(Name, Vec<Name>),
    induct: &str,
    (ty, shape_ty): (&Value, &Value),
    (copied, fixed): (&[usize], &Rc<[usize]>),
    shape: &Shape,
) -> Result<Term> {
    let (_, own) = case;
    if alt.binders.len() != own.len() {
        let n = own.len();
        return Err(Diagnostic::error(
            "E-INDUCT-CASE",
            format!(
                "the case `{}` of `{induct}` binds {n} name{}, but this alternative has {}",
                alt.case.text,
                if n == 1 { "" } else { "s" },
                alt.binders.len()
            ),
        )
        .with_label(alt.case.span, format!("binds {}", list(own)))
        .with_note(
            "an alternative names the case's variables, then its hypotheses, then its \
             induction hypotheses, in order; `_` ignores one",
        ));
    }
    let g = cx.g();
    let mark = cx.mark();
    let result = (|| -> Result<Term> {
        let mut lams: Vec<(Name, Icit)> = Vec::new();
        let mut cur = ty.clone();
        let mut cur_shape = shape_ty.clone();
        let mut named = Vec::new();
        let mut hypotheses = Vec::new();
        for (b, own) in alt.binders.iter().zip(own) {
            let Value::Pi(name, icit, dom, cod, _) = force(&g, cur)? else {
                unreachable!("counted")
            };
            let shown: Name = if b.text == "_" {
                name
            } else {
                b.text.as_str().into()
            };
            if b.text == "_" {
                cx.bind_hidden(shown.clone(), (*dom).clone());
            } else {
                cx.bind(&b.text, (*dom).clone());
                named.push((cx.level() - 1, b.span));
                if own.starts_with("ih") {
                    hypotheses.push(cx.level() - 1);
                }
            }
            lams.push((shown, icit));
            cur = cod.apply(&g, cx.last_var())?;
            if let Value::Pi(_, _, _, cod, binder) = force(&g, cur_shape.clone())? {
                cur_shape = cod.open(&g, cx.level() - 1, binder)?;
            }
        }
        cx.e.note_pattern_binders(cx, &named);
        let mut premises = Vec::new();
        for &l in copied {
            let Value::Pi(name, icit, dom, cod, binder) = force(&g, cur)? else {
                return Err(motive_error(
                    alt.span,
                    "the case's premises aren't as the motive made them",
                ));
            };
            cx.bind_hidden(name.clone(), (*dom).clone());
            let level = cx.level() - 1;
            cx.rebind(l, level);
            premises.push(level);
            lams.push((name, icit));
            cur = cod.open(&g, level, binder)?;
        }
        let for_case =
            (shape.for_case(cx, &cur_shape, copied, &premises, alt.body.span())).map(Rc::new);
        let saved = std::mem::replace(&mut cx.statement, for_case);
        let in_case = Some(Rc::new(Fixed {
            variables: fixed.clone(),
            hypotheses,
        }));
        let outside = std::mem::replace(&mut cx.fixed_in_case, in_case);
        let checked = check(cx, &alt.body, &cur);
        cx.fixed_in_case = outside;
        cx.statement = saved;
        let mut body = checked?;
        for (name, icit) in lams.into_iter().rev() {
            body = Term::Lam(name, icit, Rc::new(body), ProofMark::Unknown);
        }
        Ok(body)
    })();
    cx.reset(mark);
    result
}

/// The error for a function without `f.induct`: the reason `E-NO-EQUATION`
/// gives, or that the function isn't recursive.
fn no_induct(d: Diagnostic, function: &str, call: Span) -> Diagnostic {
    let reason = d.labels.first().map(|l| l.message.clone());
    let mut out = Diagnostic::error(
        "E-NO-INDUCT",
        format!("`match induct` needs `{function}.induct`, and `{function}` has none"),
    )
    .with_label(call, "this call");
    out = match (d.code, reason) {
        ("E-NO-EQUATION", Some(why)) => out.with_note(format!("why: {why}")),
        _ => out,
    };
    for note in d.into_data().notes {
        out = out.with_note(note);
    }
    out
}
