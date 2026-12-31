//! `L-PROOF-CHAIN` (D3656, docs/research/readable-proofs.md R1): a proof
//! that chains equalities by nesting `trans`, `Eq.trans a (Eq.trans b c)`
//! or `(a.trans b).trans c`, where a `calc` would state each intermediate
//! term.
//!
//! It is found in the written syntax of a declaration's body, so the
//! `Eq.trans` a `calc` or a `rewrite` produces never counts. Only the
//! outermost call of a nest is reported, once. The shape counts, not the
//! layout: a nest that fits on one line warns too (SW-3697).
//!
//! The `calc` it could be is worked out as the nest is checked
//! ([`note_calc`]): the terms between the steps are what the types of the
//! proofs it joins say, printed, and it is offered only if the `calc` read back
//! from that text proves the same goal there.

use stitchwort_core::Value;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::force;
use stitchwort_syntax::ast::{Decl, Expr, Guard};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Elaborator;
use crate::check::{Arg, Ctx, Result, check, infer, insert, spine};

pub(crate) const CODE: &str = "L-PROOF-CHAIN";

/// The operands of `e` if it is a call of `trans`: the proofs it joins.
fn trans_operands(e: &Expr) -> Option<Vec<&Expr>> {
    let mut e = e;
    while let Expr::Bracketed(inner, _) = e {
        e = inner;
    }
    let (head, args) = match e {
        Expr::Pipe(left, right) => {
            let (head, mut args) = spine(right);
            args.insert(0, Arg::Explicit(left));
            (head, args)
        }
        _ => spine(e),
    };
    let mut operands: Vec<&Expr> = args
        .iter()
        .filter_map(|a| match a {
            Arg::Explicit(x) | Arg::NamedExplicit(_, x) => Some(*x),
            _ => None,
        })
        .collect();
    match head {
        Expr::Var(name) if name.text == "Eq.trans" || name.text.ends_with(".trans") => {}
        Expr::Field(receiver, name, _) if name.text == "trans" => operands.insert(0, receiver),
        _ => return None,
    }
    Some(operands)
}

/// Whether `e`, however it is bracketed or ascribed, is a call of `trans`.
fn is_trans(e: &Expr) -> bool {
    match e {
        Expr::Bracketed(inner, _) | Expr::Ann(inner, _, _) => is_trans(inner),
        _ => trans_operands(e).is_some_and(|ops| !ops.is_empty()),
    }
}

/// The outermost calls of the nests in the bodies of `equations`.
pub(crate) fn nests(equations: &[Decl]) -> Vec<&Expr> {
    let mut out = Vec::new();
    // Each expression with whether it is inside a `trans` call already
    // reported (or about to be).
    let mut stack: Vec<(&Expr, bool)> = Vec::new();
    for equation in equations {
        if let Decl::Equation { guard, rhs, .. } = equation {
            if let Some(Guard { cond, .. }) = guard {
                stack.push((cond, false));
            }
            if let Some(rhs) = rhs {
                stack.push((rhs, false));
            }
        }
    }
    let mut children: Vec<&Expr> = Vec::new();
    while let Some((e, inside)) = stack.pop() {
        let trans = is_trans(e) && !matches!(e, Expr::Bracketed(..) | Expr::Ann(..));
        if trans && !inside {
            let nested = trans_operands(e).is_some_and(|ops| ops.iter().any(|o| is_trans(o)));
            if nested {
                out.push(e);
            }
        }
        children.clear();
        sub_expressions(e, &mut children);
        stack.extend(children.iter().map(|c| (*c, trans && is_trans(c))));
    }
    out.sort_by_key(|e| e.span().start);
    out
}

/// The hint for the nest `e`, with the `calc` it can be written as
/// ([`note_calc`]), if one was found.
pub(crate) fn hint(e: &Expr, calc: Option<String>) -> Diagnostic {
    let hint = diagnostic(e);
    match calc {
        Some(calc) => hint.with_replacement(calc),
        None => hint,
    }
}

/// The proofs the nest `e` joins, in order; `None` if a call in it doesn't
/// have both of its proofs.
fn steps<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) -> Option<()> {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !is_trans(e) || matches!(e, Expr::Ann(..)) {
            out.push(e);
            continue;
        }
        let [left, right] = trans_operands(e)?[..] else {
            return None;
        };
        stack.extend([right, left]);
    }
    Some(())
}

/// The sides of `a = b`, or with `iff` of `p ↔ q`.
fn sides(cx: &Ctx, prop: &Value, iff: bool) -> Result<Option<(Value, Value)>> {
    Ok(match force(&cx.g(), prop.clone())? {
        Value::Eq(_, a, b) if !iff => Some(((*a).clone(), (*b).clone())),
        Value::Data(d, args)
            if iff && args.len() == 2 && cx.g().env.registry().is_data(Builtin::Iff, d) =>
        {
            Some((args[0].clone(), args[1].clone()))
        }
        _ => None,
    })
}

/// Notes the `calc` that `expr`, which proves `goal`, can be written as, if it
/// is a nest that the lint reports ([`LintFacts::nests`]). The checker's state
/// is left as it was, and what this takes isn't counted.
///
/// [`LintFacts::nests`]: crate::lint::LintFacts
#[inline(never)]
pub(crate) fn note_calc(cx: &mut Ctx, expr: &Expr, goal: &Value) {
    let at = expr.span();
    if !cx.e.reports_nest(at) || cx.e.decl.in_hint_trial.get() {
        return;
    }
    cx.e.decl.in_hint_trial.set(true);
    let found = crate::lint_fact_hints::apart(cx, |cx| {
        crate::undo::only_to_say(cx, |cx| {
            Elaborator::unnoted_in(cx, |cx| {
                crate::undo::attempt(cx, |cx| as_calc(cx, expr, goal))
            })
        })
    });
    cx.e.decl.in_hint_trial.set(false);
    // Any error means no fix: the proof checked without this.
    let calc = found.ok().flatten().flatten();
    cx.e.note_lint_calc(at, calc);
}

/// The `calc` through the terms `texts`, each step with a name for its proof, if
/// it can be read back as that.
fn calc_of(rel: &str, texts: &[String]) -> Option<Expr> {
    let mut written = format!("calc {}", texts[0]);
    for text in &texts[1..] {
        written.push_str(&format!("\n  _ {rel} {text} := proof"));
    }
    let file = stitchwort_syntax::FileId::SCRATCH;
    let calc = stitchwort_syntax::parse_expression(file, &written).ok()?;
    matches!(&calc, Expr::Calc { steps, .. } if steps.len() == texts.len() - 1).then_some(calc)
}

/// The nest `expr`, which proves `goal`, as the parts of a `calc`: a line with
/// its relation, one with its first term, and for each step one with where its
/// proof is written, as offsets from the start of `expr`, and the term it leads
/// to.
fn as_calc(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Option<String>> {
    let mut proofs = Vec::new();
    if steps(expr, &mut proofs).is_none() {
        return Ok(None);
    }
    let metas = cx.metas().metas.borrow().len();
    let queued = cx.e.attempt.queue.len();
    let asked = cx.e.obligations_queued();
    let iff = matches!(force(&cx.g(), goal.clone())?, Value::Data(..));
    let Some((first, last)) = sides(cx, goal, iff)? else {
        return Ok(None);
    };
    // The terms between: what a step says it goes to, or, where it doesn't
    // say (`byComputing`), what the next one starts from.
    let mut terms = vec![Some(first)];
    for (i, proof) in proofs.iter().enumerate() {
        let said = crate::undo::attempt(cx, |cx| {
            let (term, ty) = infer(cx, proof)?;
            let (_, ty) = insert(cx, term, ty)?;
            sides(cx, &ty, iff)
        })?;
        let (from, to) = said.flatten().unzip();
        if let Some(from) = from {
            match &terms[i] {
                Some(term) if !cx.unify(term, &from)? => return Ok(None),
                Some(_) => {}
                None => terms[i] = Some(from),
            }
        }
        terms.push(to);
    }
    let Some(end) = terms.pop() else {
        return Ok(None);
    };
    if let Some(end) = end
        && !cx.unify(&end, &last)?
    {
        return Ok(None);
    }
    terms.push(Some(last));
    if !cx.e.settles_from(queued, metas)? {
        return Ok(None);
    }
    let rel = if iff { "↔" } else { "=" };
    let mut texts = Vec::new();
    for term in &terms {
        let Some(term) = term else {
            return Ok(None);
        };
        let term = cx.quote_or_written(term)?;
        let text = stitchwort_core::pretty::term_for_message_in(
            &cx.g(),
            cx.e,
            &cx.shown_names(false),
            &term,
        );
        if text.contains('\n') {
            return Ok(None);
        }
        // `x => x + 1` and `a = b` take brackets there.
        texts.push(match calc_of(rel, &[text.clone(), text.clone()]) {
            Some(_) => text,
            None => format!("({text})"),
        });
    }

    // Read back from the text the fix writes, with the proofs as they are.
    let Some(mut calc) = calc_of(rel, &texts) else {
        return Ok(None);
    };
    let Expr::Calc { steps, .. } = &mut calc else {
        return Ok(None);
    };
    for (step, proof) in steps.iter_mut().zip(&proofs) {
        step.proof = Some((*proof).clone());
    }
    let queued = cx.e.attempt.queue.len();
    let metas = cx.metas().metas.borrow().len();
    check(cx, &calc, goal)?;
    if !cx.e.settles_from(queued, metas)? {
        return Ok(None);
    }
    if cx.e.unprovable_since(asked, true)?.is_some() {
        return Ok(None);
    }

    let start = expr.span().start;
    let mut parts = format!("{rel}\n{}", texts[0]);
    for (proof, text) in proofs.iter().zip(&texts[1..]) {
        let Span {
            start: a, end: b, ..
        } = proof.span();
        let (Some(a), Some(b)) = (a.checked_sub(start), b.checked_sub(start)) else {
            return Ok(None);
        };
        parts.push_str(&format!("\n{a} {b} {text}"));
    }
    Ok(Some(parts))
}

fn diagnostic(e: &Expr) -> Diagnostic {
    // Only the name tells: `.trans` on a proof could be either.
    let iff = matches!(head_name(e), Some(name) if name.ends_with("Iff.trans"));
    let (chain, start, step) = if iff {
        ("a chain of `↔`", "`calc p`", "`_ ↔ q := proof`")
    } else {
        ("a chain of equalities", "`calc a`", "`_ = b := proof`")
    };
    Diagnostic::hint(
        CODE,
        format!("{chain} is written with `trans` nested; a `calc` states each step"),
    )
    .with_label(e.span(), "write this chain as a `calc`")
    .with_note(format!(
        "{start} followed by one line {step} per step names every intermediate term, so a \
         broken step is reported on its own line, and the goal at each step can be read \
         (docs/proving-guide.md, \"State, don't chain\")"
    ))
}

/// The name `e` calls, if it is a call of a named function.
fn head_name(e: &Expr) -> Option<&str> {
    let mut e = e;
    while let Expr::Bracketed(inner, _) = e {
        e = inner;
    }
    let head = match e {
        Expr::Pipe(_, right) => spine(right).0,
        _ => spine(e).0,
    };
    match head {
        Expr::Var(name) => Some(&name.text),
        _ => None,
    }
}

/// The expressions directly inside `e`.
pub(crate) fn sub_expressions<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Var(_)
        | Expr::Num(..)
        | Expr::Float(..)
        | Expr::Str(..)
        | Expr::Include(..)
        | Expr::Char(..)
        | Expr::Type(..)
        | Expr::Prop(_)
        | Expr::Hole(_)
        | Expr::Goal(_)
        | Expr::Missing(_)
        | Expr::Unit(_) => {}
        Expr::App(a, b)
        | Expr::Arrow(a, b)
        | Expr::Pipe(a, b)
        | Expr::Seq(a, b)
        | Expr::Binary(_, a, b, _)
        | Expr::Ann(a, b, _)
        | Expr::Tuple(a, b, _) => out.extend([&**a, &**b]),
        Expr::Bracketed(a, _)
        | Expr::Lam(_, a, _)
        | Expr::Neg(a, _, _)
        | Expr::Interpolated(a, _)
        | Expr::Spread(a, _)
        | Expr::NamedArg(_, a, _, _)
        | Expr::Field(a, _, _) => out.push(a),
        Expr::TypedLam(_, _, ty, body, _) => out.extend([&**ty, &**body]),
        Expr::Pi { dom, cod, .. } => out.extend([&**dom, &**cod]),
        Expr::Effect(row, body) => {
            out.extend(row.abilities.iter());
            out.push(body);
        }
        Expr::If {
            cond,
            then,
            otherwise,
            ..
        } => out.extend([&**cond, &**then, &**otherwise]),
        Expr::IfLine {
            cond, then, rest, ..
        } => out.extend([&**cond, &**then, &**rest]),
        Expr::List(items, _) => out.extend(items.iter()),
        Expr::Let {
            ty, value, body, ..
        } => {
            out.extend(ty.as_deref());
            out.extend([&**value, &**body]);
        }
        Expr::LocalDefs { defs, body, .. } => {
            for def in defs {
                for decl in std::iter::once(&def.signature).chain(&def.equations) {
                    if let Decl::Equation { guard, rhs, .. } = decl {
                        out.extend(guard.iter().map(|g| &g.cond));
                        out.extend(rhs.iter());
                    }
                }
            }
            out.push(body);
        }
        Expr::Handle { body, clauses, .. } => {
            out.push(body);
            clause_bodies(clauses, out);
        }
        Expr::Reify { thunk, clauses, .. } => {
            out.push(thunk);
            clause_bodies(clauses, out);
        }
        Expr::Induct { call, alts, .. } => {
            out.push(call);
            out.extend(alts.iter().map(|a| &a.body));
        }
        Expr::Match {
            scrutinees, alts, ..
        } => {
            out.extend(scrutinees.iter().map(|s| &s.expr));
            for alt in alts {
                out.extend(alt.guard.iter().map(|g| &g.cond));
                out.extend(alt.body.iter());
            }
        }
        Expr::Record { base, fields, .. } => {
            out.extend(base.as_deref());
            out.extend(fields.iter().map(|(_, v)| v));
        }
        Expr::CtorFields { base, fields, .. } => {
            out.extend(base.as_deref());
            out.extend(fields.iter().map(|(_, v)| v));
        }
        Expr::Calc { first, steps, .. } => {
            out.push(first);
            for step in steps {
                out.push(&step.rhs);
                out.extend(step.proof.iter());
            }
        }
        Expr::Rewrite {
            rules,
            target,
            body,
            ..
        } => {
            out.extend(rules.iter().map(|r| &r.proof));
            out.extend(target.as_deref());
            out.extend(body.as_deref());
        }
        Expr::Omega { facts, .. } | Expr::Ring { facts, .. } => out.extend(facts.iter()),
        Expr::Cases { body, .. } => out.extend(body.as_deref()),
        Expr::Walk(w) => out.extend(w.items.iter().chain(&w.body)),
        Expr::Facts(f) => out.extend(f.items.iter().chain(&f.body)),
    }
}

fn clause_bodies<'a>(clauses: &'a [stitchwort_syntax::ast::Clause], out: &mut Vec<&'a Expr>) {
    use stitchwort_syntax::ast::Clause;
    for clause in clauses {
        match clause {
            Clause::Return { body, .. } | Clause::Op { body, .. } => out.push(body),
        }
    }
}
