//! Lambdas applied to a variable, reduced for the termination checker.
//!
//! `x |> y => body`, and so `x |> matches | …`, `x |> match some | …` and
//! `x |> match | …`, is the lambda applied to `x` (`pipe.rs`). The kernel's
//! termination checker knows nothing about a lambda's variable (it is
//! "unknown", `stitchwort_core::termination`), so a call to a member of the
//! group in the lambda's body, made with `y` or a part matched out of it,
//! isn't seen as smaller than anything, though `y` is `x`. Where `x` is a
//! variable, the group goes to the kernel with such a redex reduced: the
//! body with `x` in place of `y`, exactly what `match x with …` written out
//! gives (for a clause lambda, a call of its lifted `match` on `x`).
//!
//! Only redexes whose lambda mentions a member of the group are reduced, so
//! a definition that calls no member is given to the kernel as it was
//! elaborated. The reduced body is the original's beta-reduct, so it has the
//! same type and value; the kernel checks it as it checks any body, and its
//! termination checker is unchanged.

use stitchwort_core::{DefId, Ev, Term};
use stitchwort_syntax::Diagnostic;

type Result<T> = std::result::Result<T, Diagnostic>;

/// `members` with every lambda that mentions a member and is applied to a
/// variable reduced. Unchanged bodies are returned as they were.
pub fn reduce(g: &Ev, members: &[(DefId, Term)]) -> Result<Vec<(DefId, Term)>> {
    let ids: Vec<DefId> = members.iter().map(|(id, _)| *id).collect();
    let mut out = Vec::with_capacity(members.len());
    for (id, body) in members {
        if !body.subterms().any(|(t, _)| reducible(t, &ids).is_some()) {
            out.push((*id, body.clone()));
            continue;
        }
        let reduced = body.rewrite_up(g, &mut |t| match reducible(t, &ids) {
            Some((lambda_body, ix)) => Ok(Some(lambda_body.instantiate_var(g, ix)?)),
            None => Ok(None),
        })?;
        out.push((*id, reduced));
    }
    Ok(out)
}

/// For `(y => body) x`, the lambda perhaps annotated, `x` a variable and
/// `body` mentioning one of `members`: `body` (under `y`'s binder) and
/// `x`'s index.
fn reducible<'t>(t: &'t Term, members: &[DefId]) -> Option<(&'t Term, usize)> {
    let Term::App(f, a, _) = t else {
        return None;
    };
    let Term::Var(ix) = a.strip_loc() else {
        return None;
    };
    let lambda = match f.strip_loc() {
        Term::Ann(inner, _) => inner.strip_loc(),
        other => other,
    };
    let Term::Lam(_, _, body, _) = lambda else {
        return None;
    };
    body.subterms()
        .any(|(t, _)| matches!(t, Term::Def(d) if members.contains(d)))
        .then_some((body.as_ref(), *ix))
}
