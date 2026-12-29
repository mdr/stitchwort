//! What the arms and tests around an `arithmetic` say of a test that a fact
//! listed in it has: `arithmetic [law each]`, for `law each: total = (if show ==
//! each then seats else 0)`, below `match same: show == each with | True => …`.
//! The `match` replaces the test in the goal and in what was in scope, not in
//! a fact stated after it. Here it is replaced by what `same` says, as
//! `rewrite same at law each` would, and the `if` computes (SW-8349).
//!
//! Only where the definition fails without and has nothing else to try
//! ([`crate::further::Checks::allowed_alone`]): the `if` was an atom, and what
//! is proved so keeps its proof.

use super::*;

/// The most tests that are looked for in the listed facts, nearest first.
const TESTS: usize = 8;

/// `prove`, and if it fails, `again` with the listed facts `extra` as the tests
/// known around them leave them, where one has such a test.
pub(super) fn knowing_tests(
    cx: &mut Ctx,
    at: Span,
    facts: &[Expr],
    extra: &[Extra],
    prove: impl FnOnce(&mut Ctx) -> Result<Term>,
    again: impl Fn(&mut Ctx, &[Extra]) -> Result<Term>,
) -> Result<Term> {
    if extra.is_empty() || extra.len() != facts.len() {
        return prove(cx);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let first = match prove(cx) {
        Err(e) if !crate::undo::fatal(&e) => e,
        settled => return settled,
    };
    let tests = known_tests(cx)?;
    if tests.is_empty() || crate::cases::left_to_last_try(cx) {
        return Err(first);
    }
    let total = crate::known_arms::steps(cx.e);
    let Some(work) = (cx.e.decl.further).allowed_alone(at, total, HINT_TRY.work) else {
        return Err(first);
    };
    let before = cx.g().machine.budget.total_work();
    let tried = within_try(cx, Limits { work, ..HINT_TRY }, |cx| {
        snapshot.restore(cx);
        let mut extra = extra.to_vec();
        let mut changed = false;
        for (fact, extra) in facts.iter().zip(&mut extra) {
            changed |= with_tests(cx, &tests, fact, extra)?;
        }
        if !changed {
            return Ok(None);
        }
        match again(cx, &extra) {
            Err(e) if !crate::undo::fatal(&e) => Ok(None),
            settled => settled.map(Some),
        }
    });
    let took = cx.g().machine.budget.total_work() - before;
    let found = matches!(tried, Some(Ok(Some(_))));
    (cx.e.decl.further).tried(at, found, took);
    match tried {
        Some(Ok(Some(proof))) => Ok(proof),
        Some(Err(e)) => Err(e),
        Some(Ok(None)) => Err(first),
        None => {
            cx.e.decl.further.ran_out();
            Err(first)
        }
    }
}

/// What a fact in scope says a test is.
struct Known {
    proof: Term,
    says: Value,
}

/// The facts in scope that say what a `Bool` is, nearest first.
fn known_tests(cx: &mut Ctx) -> Result<Vec<Known>> {
    let g = cx.g();
    let bool_type = builtin_data(cx, Builtin::Bool)?;
    let mut tests = Vec::new();
    for level in (0..cx.level()).rev() {
        let proof = Term::Var(cx.level() - 1 - level);
        let ty = cx.types[level].clone();
        let known = match force(&g, ty.clone())? {
            Value::Eq(of, _, is)
                if matches!(force(&g, (*of).clone())?, Value::Data(d, _) if d == bool_type)
                    && matches!(force(&g, (*is).clone())?, Value::Ctor(..)) =>
            {
                Some((proof, ty))
            }
            // `¬(e = True)`, as an `else` has it.
            Value::Pi(..) => {
                crate::facts::other_value(cx, proof, &ty)?.map(|(proof, says, _)| (proof, says))
            }
            _ => None,
        };
        if let Some((proof, says)) = known {
            tests.push(Known { proof, says });
            if tests.len() == TESTS {
                break;
            }
        }
    }
    Ok(tests)
}

/// Makes `extra`, the listed `fact`, what it is with each of `tests` replaced in
/// it that it has; whether it has one. Each test is a `let` around the fact, so
/// that `rewrite` can name it.
fn with_tests(cx: &mut Ctx, tests: &[Known], fact: &Expr, extra: &mut Extra) -> Result<bool> {
    let span = fact.span();
    let mark = cx.mark();
    let mut lets = Vec::new();
    for (i, test) in tests.iter().enumerate() {
        let name = Name::from(format!("%known{i}"));
        let ty = cx.quote_folded(&test.says)?;
        let proof = test.proof.shift(&cx.g(), i, 0)?;
        cx.define(
            Some(&name),
            name.clone(),
            test.says.clone(),
            ty.clone(),
            proof.clone(),
        )?;
        lets.push((name, ty, proof));
    }
    let mut written = fact.clone();
    let mut found = None;
    for (name, ..) in &lets {
        let rule = ast::RewriteRule {
            reverse: false,
            proof: Expr::Var(ast::Name {
                text: name.to_string(),
                span,
            }),
            unfold: false,
            // Empty: not a step that the proof wrote.
            span: Span {
                end: span.start,
                ..span
            },
        };
        let rewrite = Expr::Rewrite {
            rules: vec![rule],
            target: Some(Box::new(written.clone())),
            body: None,
            keyword: span,
            repeatedly: None,
            at: Some(span),
            end: ast::RewriteEnd::WithoutThen { bracketed: false },
            span,
        };
        let snapshot = crate::undo::Snapshot::take(cx);
        match crate::Elaborator::settled_fact(cx, &rewrite) {
            Ok(made) => {
                found = Some(made);
                written = rewrite;
            }
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => snapshot.restore(cx),
        }
    }
    cx.reset(mark);
    let Some((term, ty)) = found else {
        return Ok(false);
    };
    extra.ty = ty;
    extra.term = (lets.into_iter().rev()).fold(term, |term, (name, ty, proof)| {
        Term::let_(name, ty, proof, term)
    });
    Ok(true)
}
