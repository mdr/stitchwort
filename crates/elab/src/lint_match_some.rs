//! `L-MATCH-SOME` for a `match … with` whose arms all give `Some e` or
//! `None`, with at least one of each, wherever it is written. Dropping the
//! `None` arms, and the `Some`s, leaves `match some | p => e`, whose own
//! last arm `_ => None` takes the values they matched; that is the same
//! match when no value that a `None` arm took would, without it, reach a
//! `Some` arm below it, which is when their patterns are disjoint. A `None`
//! arm below every `Some` arm it overlaps is harmless: the `Some` arm took
//! the value first.

use num_bigint::BigUint;
use stitchwort_core::DataId;
use stitchwort_core::registry::Builtin;
use stitchwort_syntax::ast::{Alt, Expr, MatchKind, Pattern};

use crate::scope::Resolved;
use crate::{Elaborator, Global};

/// An arm of a `match` or of a definition: its patterns, whether it has a
/// guard, and its body.
pub(crate) type SomeNoneArm<'a> = (&'a [Pattern], bool, Option<&'a Expr>);

impl Elaborator {
    /// Whether the alternatives are only `Some e` and `None` as written,
    /// with some of each, none guarded, and no `None` arm that takes a
    /// value a later `Some` arm would (see the module).
    pub(crate) fn some_none_arms(&self, alts: &[Alt]) -> bool {
        let arms: Vec<SomeNoneArm> = alts
            .iter()
            .map(|alt| (&alt.patterns[..], alt.guard.is_some(), alt.body.as_ref()))
            .collect();
        self.some_none_arm_list(&arms)
    }

    /// [`Self::some_none_arms`] for arms given as their patterns, whether
    /// they have a guard, and their body: a definition's own arms as well as
    /// a `match`'s.
    pub(crate) fn some_none_arm_list(&self, arms: &[SomeNoneArm]) -> bool {
        let written = |expr: &Expr| expr.span().start != expr.span().end;
        let is_ctor = |expr: &Expr, b: Builtin| matches!(expr, Expr::Var(n) if self.names_builtin_ctor(&n.text, b));
        let mut nones = 0;
        let mut somes = 0;
        // 0 for a `Some` arm, 1 for a `None` arm.
        let mut kinds = Vec::new();
        for (_, guarded, body) in arms {
            let Some(body) = body else {
                return false;
            };
            if *guarded {
                return false;
            }
            match body {
                Expr::App(f, _) if is_ctor(f, Builtin::Some) && written(f) => {
                    somes += 1;
                    kinds.push(0);
                }
                other if is_ctor(other, Builtin::None) && written(other) => {
                    nones += 1;
                    kinds.push(1);
                }
                _ => return false,
            }
        }
        if nones == 0 || somes == 0 {
            return false;
        }
        for (i, none) in arms.iter().enumerate() {
            if kinds[i] != 1 {
                continue;
            }
            for (j, some) in arms.iter().enumerate().skip(i + 1) {
                if kinds[j] == 0 && self.pattern_lists_overlap(none.0, some.0) {
                    return false;
                }
            }
        }
        true
    }

    /// Whether the arms' patterns are those of a match on an `Option`
    /// (`L-OPTION-MAP`'s: `.map` reads better than `match some`).
    pub(crate) fn patterns_name_option<'p>(
        &self,
        mut patterns: impl Iterator<Item = &'p Pattern>,
    ) -> bool {
        patterns.any(|p| match p {
            Pattern::Var(n) | Pattern::Ctor(n, ..) => {
                self.names_builtin_ctor(&n.text, Builtin::Some)
                    || self.names_builtin_ctor(&n.text, Builtin::None)
            }
            _ => false,
        })
    }

    /// Whether some value could match both lists of patterns, as far as
    /// can be told from the patterns as written: `true` when unsure.
    fn pattern_lists_overlap(&self, a: &[Pattern], b: &[Pattern]) -> bool {
        a.len() != b.len() || a.iter().zip(b).all(|(p, q)| self.patterns_overlap(p, q))
    }

    /// The constructor a pattern names, if it does: a bare name that is a
    /// constructor is a pattern with no arguments.
    fn ctor_of<'p>(&self, pattern: &'p Pattern) -> Option<(&'p [Pattern], (DataId, usize))> {
        let (name, args): (_, &[Pattern]) = match pattern {
            Pattern::Var(n) => (n, &[]),
            Pattern::Ctor(n, args, _) => (n, args),
            _ => return None,
        };
        match self.resolve(&name.text) {
            Resolved::Found {
                global: Global::Ctor(d, i),
                rest,
                ..
            } if rest.is_empty() => Some((args, (d, i))),
            _ => None,
        }
    }

    /// Whether some value could match both patterns, as far as can be told
    /// from them as written. A work list of the sub-pattern pairs that must
    /// all overlap, since a list pattern nests as deep as it is long.
    fn patterns_overlap(&self, a: &Pattern, b: &Pattern) -> bool {
        let mut work = vec![(a, b)];
        while let Some((a, b)) = work.pop() {
            if !self.pair_overlaps(a, b, &mut work) {
                return false;
            }
        }
        true
    }

    /// `false` if `a` and `b` are disjoint at their own heads; otherwise
    /// `true`, with the pairs of their parts that must overlap too pushed
    /// on `work`.
    fn pair_overlaps<'p>(
        &self,
        a: &'p Pattern,
        b: &'p Pattern,
        work: &mut Vec<(&'p Pattern, &'p Pattern)>,
    ) -> bool {
        use Pattern::*;
        let ctor_a = self.ctor_of(a);
        let ctor_b = self.ctor_of(b);
        match (a, b) {
            (Wildcard(_) | TextRest(_), _) | (_, Wildcard(_) | TextRest(_)) => true,
            // Depth: one frame for each or-pattern nested in another.
            (Or(alternatives, _), other) | (other, Or(alternatives, _)) => alternatives
                .iter()
                .any(|alternative| self.patterns_overlap(alternative, other)),
            _ if ctor_a.is_some() && ctor_b.is_some() => {
                let ((xs, x), (ys, y)) = (ctor_a.unwrap(), ctor_b.unwrap());
                if x != y {
                    return false;
                }
                if xs.len() == ys.len() {
                    work.extend(xs.iter().zip(ys));
                }
                true
            }
            // A bare name that isn't a constructor binds the whole value.
            (Var(_), _) if ctor_a.is_none() => true,
            (_, Var(_)) if ctor_b.is_none() => true,
            (Num(m, _), Num(n, _)) | (NegNum(m, _), NegNum(n, _)) => m == n,
            (Num(n, _), _) if ctor_b.is_some() => self.number_meets_ctor(n, b),
            (_, Num(n, _)) if ctor_a.is_some() => self.number_meets_ctor(n, a),
            (Char(x, _), Char(y, _)) => x == y,
            (Text(x, _), Text(y, _)) => x == y,
            (Nil(_), Cons(..)) | (Cons(..), Nil(_)) => false,
            (Tuple(a1, a2, _), Tuple(b1, b2, _)) | (Cons(a1, a2, _), Cons(b1, b2, _)) => {
                work.push((a1, b1));
                work.push((a2, b2));
                true
            }
            _ => true,
        }
    }

    /// Whether the number `n` could be what the constructor pattern `ctor`
    /// matches: `Zero` takes `0`, `Succ _` the rest.
    fn number_meets_ctor(&self, n: &BigUint, ctor: &Pattern) -> bool {
        let name = match ctor {
            Pattern::Var(c) | Pattern::Ctor(c, ..) => &c.text,
            _ => return true,
        };
        let zero = n == &BigUint::from(0u32);
        if self.names_builtin_ctor(name, Builtin::Zero) {
            zero
        } else if self.names_builtin_ctor(name, Builtin::Succ) {
            !zero
        } else {
            true
        }
    }

    /// Whether `expr` is a `match … with` of one scrutinee that
    /// [`Self::some_none_arms`] says is `x |> match some | …`.
    pub(crate) fn match_some_expr(&self, expr: &Expr) -> bool {
        let Expr::Match {
            scrutinees,
            alts,
            kind: MatchKind::Match,
            ..
        } = expr
        else {
            return false;
        };
        // A match on an `Option` is `L-OPTION-MAP`'s: `.map` reads better.
        let on_option = self.patterns_name_option(alts.iter().flat_map(|alt| &alt.patterns));
        matches!(&scrutinees[..], [s] if s.name.is_none())
            && !on_option
            && self.some_none_arms(alts)
    }
}

impl Elaborator {
    /// Whether the match calls the definition it is in: lifting it into a
    /// helper would hide the call from the structural recursion check.
    pub(crate) fn match_calls(&self, site: &crate::lint::Site, expr: &Expr) -> bool {
        let Some(name) = site.name else {
            return false;
        };
        let last = name.rsplit('.').next().unwrap_or("");
        crate::module::free_names_of(expr).iter().any(|r| match r {
            crate::module::Ref::Name(n) => n.text.rsplit('.').next() == Some(last),
            crate::module::Ref::Dot(_, field, _) => field.rsplit('.').next() == Some(last),
        })
    }
}
