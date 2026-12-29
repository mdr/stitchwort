//! `k * t` for a number `k` over [`MUL_LEFT_LIMIT`] (SW-9135).
//!
//! `1000000 * xs.length` computes to a million copies of `xs.length`, added up:
//! `*` computes on its first argument. Reading that, or comparing it with what
//! the proof's checker makes, takes steps and stack by the number. `xs.length *
//! 1000000` stays as it is. So the goal and the facts are read with each such
//! `k * t` turned round, and carried to and from what was written by
//! `Nat.mulComm k t`, where it is only replaced, not computed.
//!
//! Only where the definition fails without and has nothing else to try
//! ([`crate::further::Checks::allowed_alone`]): the copies of a smaller number
//! are read, and a proof from them stays as it is.

use super::*;
use crate::lift::replace_with;
use crate::matching::same_shifted;
use crate::undo::Snapshot;
use stitchwort_core::value::quote_as_written;

/// The most different multiples one `arithmetic` turns round.
const MULTIPLES: usize = 8;

/// `k * t` with a large `k`, in the context of the `arithmetic`.
struct Multiple {
    written: Term,
    k: Term,
    t: Term,
}

/// `usual`, or in the last check of a definition that failed with a large
/// multiple met, the proof with those of the goal, the hypotheses and `extra`
/// turned round.
pub(super) fn turning_multiples(
    cx: &mut Ctx,
    lib: &Lib,
    at: Span,
    expected: &Value,
    extra: &[Extra],
    usual: impl FnOnce(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    if cx.e.decl.further.alone() && !crate::cases::left_to_last_try(cx) {
        let snapshot = Snapshot::take(cx);
        let total = crate::known_arms::steps(cx.e);
        let work = (cx.e.decl.further).allowed_alone(at, total, HINT_TRY.work);
        let limits = Limits {
            work: work.unwrap_or_default(),
            ..HINT_TRY
        };
        let before = cx.g().machine.budget.total_work();
        let tried = within_try(cx, limits, |cx| turned(cx, lib, at, expected, extra));
        lib.turned.take();
        let took = cx.g().machine.budget.total_work() - before;
        match tried {
            Some(Ok(None)) => {}
            Some(Ok(Some(Ok(proof)))) => {
                (cx.e.decl.further).tried(at, true, took);
                return Ok(proof);
            }
            Some(Ok(Some(Err(e)))) => {
                (cx.e.decl.further).tried(at, false, took);
                (cx.e.decl.further).says_more(at);
                return Err(e);
            }
            Some(Err(e)) if crate::undo::fatal(&e) => return Err(e),
            Some(Err(_)) => (cx.e.decl.further).tried(at, false, took),
            None => {
                (cx.e.decl.further).tried(at, false, took);
                cx.e.decl.further.ran_out();
            }
        }
        snapshot.restore(cx);
        return usual(cx);
    }
    let result = usual(cx);
    let met = lib.large_met.get()
        || matches!(&result, Err(e) if matches!(e.kind, stitchwort_syntax::Kind::Resource(_)));
    if met {
        let total = crate::known_arms::steps(cx.e);
        let _ = (cx.e.decl.further).allowed_alone(at, total, 0);
    }
    result
}

/// The proof of `expected` with the large multiples turned round; `None` if
/// there are none.
fn turned(
    cx: &mut Ctx,
    lib: &Lib,
    at: Span,
    expected: &Value,
    extra: &[Extra],
) -> Result<Option<Result<Term>>> {
    let mut multiples = Vec::new();
    look_for(cx, lib, expected, &mut multiples)?;
    for e in extra {
        look_for(cx, lib, &e.ty, &mut multiples)?;
    }
    for level in 0..cx.level() {
        let ty = cx.types[level].clone();
        look_for(cx, lib, &ty, &mut multiples)?;
    }
    if multiples.is_empty() {
        return Ok(None);
    }
    let mut facts = Vec::new();
    for e in extra {
        let (term, ty, _) = turn(cx, lib, &multiples, e.term.clone(), &e.ty)?;
        facts.push(Extra {
            term,
            ty,
            ..e.clone()
        });
    }
    let mut left_out = Vec::new();
    for level in 0..cx.level() {
        let ty = cx.types[level].clone();
        if !crate::rewrite::is_proof_type(cx, &ty)? {
            continue;
        }
        let proof = Term::Var(cx.level() - 1 - level);
        let (term, ty, changed) = turn(cx, lib, &multiples, proof, &ty)?;
        if changed {
            left_out.push(level);
            let name = (cx.name_of_level(level))
                .map_or_else(|| cx.names[level].to_string(), str::to_string);
            facts.push(Extra {
                term,
                ty,
                name,
                written: None,
            });
        }
    }
    // The goal's steps, each from what it is turned to back to what it was.
    let mut goal = expected.clone();
    let mut back = Vec::new();
    for multiple in &multiples {
        if let Some((motive, turned)) = replaced(cx, lib, multiple, &goal)? {
            let round = Term::app(
                Term::app(Term::Def(lib.mul_comm), multiple.t.clone()),
                multiple.k.clone(),
            );
            back.push((motive, round));
            goal = turned;
        }
    }
    lib.turned.replace(left_out);
    let prove = |cx: &mut Ctx| prove_with_chains(cx, lib, &goal, &facts, at);
    let proof = knowing_products(cx, lib, at, prove, prove);
    Ok(Some(proof.map(|proof| {
        back.into_iter()
            .rev()
            .fold(proof, |proof, (motive, round)| {
                Term::transport(motive, proof, round, ProofMark::Unknown)
            })
    })))
}

/// Adds the large multiples in `value` that mention nothing bound inside it to
/// `found`, an outer one before those inside it.
fn look_for(cx: &Ctx, lib: &Lib, value: &Value, found: &mut Vec<Multiple>) -> Result<()> {
    let g = cx.g();
    let level = cx.level();
    let term = quote_as_written(&g, level, value)?;
    for (part, under) in term.subterms() {
        let (head, args) = part.spine_icit();
        let (Term::Def(def), [(k, _), (t, _)]) = (head, &args[..]) else {
            continue;
        };
        let number = matches!(k.strip_loc(), Term::Nat(k) if **k > BigUint::from(MUL_LEFT_LIMIT));
        if *def != lib.mul || !number || (0..under).any(|ix| t.mentions(ix)) {
            continue;
        }
        let known = |m: &Multiple| same_shifted(&m.written, part, under, 0);
        if found.len() == MULTIPLES || found.iter().any(known) {
            continue;
        }
        let out = |t: &Term| {
            let var = |l: usize| Ok(Term::Var(level - 1 - l));
            replace_with(&g, t, level + under, &var, &|_, _| None)
        };
        found.push(Multiple {
            written: out(part)?,
            k: (*k).clone(),
            t: out(t)?,
        });
    }
    Ok(())
}

/// `proof: ty` with each of `multiples` in `ty` turned round, and whether it
/// has any.
fn turn(
    cx: &Ctx,
    lib: &Lib,
    multiples: &[Multiple],
    mut proof: Term,
    ty: &Value,
) -> Result<(Term, Value, bool)> {
    let mut ty = ty.clone();
    let mut changed = false;
    for multiple in multiples {
        if let Some((motive, turned)) = replaced(cx, lib, multiple, &ty)? {
            let round = Term::app(
                Term::app(Term::Def(lib.mul_comm), multiple.k.clone()),
                multiple.t.clone(),
            );
            proof = Term::transport(motive, proof, round, ProofMark::Unknown);
            ty = turned;
            changed = true;
        }
    }
    Ok((proof, ty, changed))
}

/// `y _ => G[y]`, for `value` as `G[k * t]`, and `G[t * k]`; `None` if it
/// doesn't have `multiple`.
fn replaced(
    cx: &Ctx,
    lib: &Lib,
    multiple: &Multiple,
    value: &Value,
) -> Result<Option<(Term, Value)>> {
    let g = cx.g();
    let level = cx.level();
    let term = quote_as_written(&g, level, value)?;
    let met = std::cell::Cell::new(false);
    let body = replace_with(
        &g,
        &term,
        level,
        // Under the motive's two binders.
        &|l| Ok(Term::Var(level + 1 - l)),
        &|part, under| {
            same_shifted(&multiple.written, part, under, 0).then(|| {
                met.set(true);
                Term::Var(under + 1)
            })
        },
    )?;
    if !met.get() {
        return Ok(None);
    }
    let lambda = |name: &str, body: Term| {
        Term::Lam(
            name.into(),
            Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        )
    };
    let motive = lambda("y", lambda("q", body));
    let turned = Term::app(
        Term::app(Term::Def(lib.mul), multiple.t.clone()),
        multiple.k.clone(),
    );
    let at_turned = apply(&g, cx.eval(&motive)?, cx.eval(&turned)?)?;
    Ok(Some((motive, apply(&g, at_turned, Value::Refl)?)))
}
