//! `L-LET-ELSE` for a two-arm `match` in a block-line position whose first
//! arm is the rest of the block and whose second, `_ => x`, is the way out:
//! written `let p := e else x`, the rest is no longer a nested arm. Only that
//! order and that second arm, since `let … else` is exactly `| p => rest | _
//! => x`: with the way out first, or `None` or `Err _` for the `_`, the new
//! term is another match (its hash differs) and the definition's generated
//! equations change (`f.eq.none` becomes `f.eq.alt2`, which proofs name).

use stitchwort_syntax::ast::{Expr, MatchKind, Pattern};

use crate::scope::Resolved;
use crate::{Elaborator, Global};

/// The expressions that are the last line of a block when `expr` is: a
/// `let`'s or a sequence's rest, an `if` line's rest, the local definitions'
/// body, and a `match`'s arms' results (the first arm's only for a `let …
/// else`, whose second is the way out).
pub(crate) fn block_tails<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Let { body, .. } | Expr::LocalDefs { body, .. } => out.push(body),
        Expr::Seq(_, rest) | Expr::IfLine { rest, .. } => out.push(rest),
        Expr::Match { alts, kind, .. } => match kind {
            MatchKind::Match => out.extend(alts.iter().filter_map(|a| a.body.as_ref())),
            MatchKind::Let | MatchKind::LetElse => {
                out.extend(alts.first().and_then(|a| a.body.as_ref()));
            }
            _ => {}
        },
        _ => {}
    }
}

/// Whether `expr` is written as more than a line: a block's `let`s and lines,
/// or another `match`. The rule for a rest worth hoisting out of its arm.
pub fn is_rest_shaped(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Let { .. }
            | Expr::Seq(..)
            | Expr::LocalDefs { .. }
            | Expr::IfLine { .. }
            | Expr::Match { .. }
    )
}

impl Elaborator {
    /// Whether `expr` is a two-arm `match` that `let p := e else x` writes
    /// flat: one scrutinee, no guards, a refutable pattern first whose result
    /// is shaped like a block ([`is_rest_shaped`]), and `_ => x` second with
    /// `x` on a line of its own.
    pub(crate) fn let_else_match(&self, expr: &Expr) -> bool {
        let Expr::Match {
            scrutinees,
            alts,
            kind: MatchKind::Match,
            ..
        } = expr
        else {
            return false;
        };
        let ([s], [taken, out]) = (&scrutinees[..], &alts[..]) else {
            return false;
        };
        s.name.is_none()
            && [taken, out]
                .iter()
                .all(|a| a.guard.is_none() && a.patterns.len() == 1)
            && taken.body.as_ref().is_some_and(is_rest_shaped)
            && out.body.as_ref().is_some_and(|b| !is_rest_shaped(b))
            && matches!(out.patterns[0], Pattern::Wildcard(_))
            && self.refutable(&taken.patterns[0])
    }

    /// Whether some value doesn't match `pattern`: a name that binds the
    /// value, a `_` and a single-constructor type's constructor match every
    /// one (and a `let … else` with such a pattern warns that its `else` can
    /// never happen).
    fn refutable(&self, pattern: &Pattern) -> bool {
        let name = match pattern {
            Pattern::Var(n) | Pattern::Ctor(n, ..) => n,
            Pattern::Num(..)
            | Pattern::NegNum(..)
            | Pattern::Char(..)
            | Pattern::Text(..)
            | Pattern::Nil(_)
            | Pattern::Cons(..) => return true,
            _ => return false,
        };
        matches!(
            self.resolve(&name.text),
            Resolved::Found { global: Global::Ctor(d, _), rest, .. }
                if rest.is_empty() && self.kernel.data(d).ctors().len() > 1
        )
    }
}
