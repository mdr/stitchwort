//! Matching: `match … with`, its `induct` and `reify` forms, and `handle`.

use crate::Span;
use crate::ast::{Alt, Clause, Expr, Guard, InductAlt, MatchKind, Name, Pattern, Scrutinee};
use crate::lexer::Tok;
use crate::tree::{Element, Leaf, Node, NodeKind};

use super::access::required;
use super::decls::name;
use super::repeats::{RepeatPlace, equate_repeats, no_repeat, no_repeated_name};
use super::{Lower, Lowering, Unsupported};

impl<'f> Lower<'f> {
    /// `match e, h: f with | p, q => body | …`
    #[inline(never)]
    pub(super) fn match_expr(&self, node: Node<'f>) -> Lowering<Expr> {
        let scrutinees = node
            .child_nodes()
            .filter(|child| child.kind() == NodeKind::Scrutinee)
            .map(|scrutinee| self.scrutinee(scrutinee))
            .collect::<Lowering<Vec<_>>>()?;
        let alts = node
            .child_nodes()
            .filter(|child| child.kind() == NodeKind::Arm)
            .map(|arm| self.alt(arm))
            .collect::<Lowering<Vec<_>>>()?;
        Ok(Expr::Match {
            scrutinees,
            alts,
            span: whole(node)?,
            kind: MatchKind::Match,
        })
    }

    /// `e`, or `h: e` naming its equation.
    fn scrutinee(&self, node: Node<'f>) -> Lowering<Scrutinee> {
        let kind = NodeKind::Scrutinee;
        if node.leaf(&Tok::Colon).is_some() {
            let label = node.own_leaves().next().and_then(name);
            let expr = required(node.after(&Tok::Colon), kind, "its expression")?;
            return Ok(Scrutinee {
                name: Some(required(label, kind, "its name")?),
                expr: self.expr(expr)?,
            });
        }
        let mut parts = node.children();
        match (parts.next(), parts.next()) {
            (Some(expr), None) => Ok(Scrutinee {
                name: None,
                expr: self.expr(expr)?,
            }),
            _ => Err(Unsupported::Missing(kind, "one expression")),
        }
    }

    /// An alternative of a `match`, spanning its `|` to its end.
    fn alt(&self, arm: Node<'f>) -> Lowering<Alt> {
        let (patterns, guard, body) = self.arm_parts(arm)?;
        no_guard_without_body(guard.as_ref(), body.as_ref())?;
        Ok(Alt {
            patterns,
            guard,
            body,
            span: whole(arm)?,
        })
    }

    /// `| p, q if c => body`: its patterns, its condition, and its body,
    /// which an arm with an absurd pattern `()` may leave out.
    pub(crate) fn arm_parts(
        &self,
        arm: Node<'f>,
    ) -> Lowering<(Vec<Pattern>, Option<Guard>, Option<Expr>)> {
        let kind = NodeKind::Arm;
        let mut patterns = Vec::new();
        let (mut guard, mut body) = (None, None);
        let mut parts = arm.children();
        required(parts.next().filter(|bar| is(bar, &Tok::Pipe)), kind, "`|`")?;
        while let Some(part) = parts.next() {
            match part {
                Element::Leaf(leaf) if *leaf.tok() == Tok::Comma => {}
                Element::Leaf(leaf) if *leaf.tok() == Tok::FatArrow => {
                    let rhs = required(parts.next(), kind, "its body")?;
                    body = Some(self.expr(rhs)?);
                    break;
                }
                Element::Node(node) if node.kind() == NodeKind::Guard => {
                    guard = Some(self.guard(node)?);
                }
                pattern => patterns.push(self.pattern(pattern)?),
            }
        }
        let guard = equate_repeats(&mut patterns, guard, body.is_none())?;
        Ok((patterns, guard, body))
    }

    /// `handle e with | return x => … | op p, k => …`
    #[inline(never)]
    pub(super) fn handle(&self, node: Node<'f>) -> Lowering<Expr> {
        let body = required(node.after(&Tok::KwHandle), NodeKind::Handle, "its body")?;
        Ok(Expr::Handle {
            body: Box::new(self.expr(body)?),
            clauses: self.clauses(node)?,
            span: whole(node)?,
        })
    }

    /// `match reify t with | return x => … | op p, k => …`
    #[inline(never)]
    pub(super) fn reify(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::Reify;
        let thunk = required(after_word(node, "reify"), kind, "its computation")?;
        Ok(Expr::Reify {
            thunk: Box::new(self.expr(thunk)?),
            clauses: self.clauses(node)?,
            span: whole(node)?,
        })
    }

    /// The handler clauses of a `handle` or `match reify`.
    fn clauses(&self, node: Node<'f>) -> Lowering<Vec<Clause>> {
        node.child_nodes()
            .filter(|child| child.kind() == NodeKind::HandlerClause)
            .map(|clause| self.clause(clause))
            .collect()
    }

    /// `| return x => body`, `| return _ => body` or `| op p, k => body`.
    fn clause(&self, node: Node<'f>) -> Lowering<Clause> {
        let kind = NodeKind::HandlerClause;
        let body = required(node.after(&Tok::FatArrow), kind, "its body")?;
        if node.leaf(&Tok::KwReturn).is_some() {
            let var = as_leaf(node.after(&Tok::KwReturn)).and_then(binder_name);
            return Ok(Clause::Return {
                var: required(var, kind, "a name for the result")?,
                body: self.expr(body)?,
            });
        }
        let op = as_leaf(node.after(&Tok::Pipe));
        let op = required(op.and_then(name), kind, "its operation")?;
        let mut parts = node.children().skip(2);
        let arg = required(parts.next(), kind, "its argument")?;
        let arg = self.pattern(arg)?;
        let k = as_leaf(node.after(&Tok::Comma)).and_then(binder_name);
        let k = required(k, kind, "its continuation")?;
        // In `| op n, n => …` the continuation hides the argument, which
        // `L-SHADOW` reports.
        if !matches!(arg, Pattern::Var(_)) {
            no_repeat(
                &[arg.clone(), Pattern::Var(k.clone())],
                RepeatPlace::HandlerClause,
            )?;
        }
        Ok(Clause::Op {
            op,
            arg,
            k,
            body: self.expr(body)?,
        })
    }

    /// `match induct (f args) with | eqK x y ih => … | …`
    #[inline(never)]
    pub(super) fn induct(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::Induct;
        let call = required(after_word(node, "induct"), kind, "its call")?;
        let mut alts = Vec::new();
        let arms = node
            .child_nodes()
            .filter(|child| child.kind() == NodeKind::InductArm);
        for (index, arm) in arms.enumerate() {
            alts.extend(self.induct_alts(arm, index)?);
        }
        Ok(Expr::Induct {
            call: Box::new(self.expr(call)?),
            alts,
            span: whole(node)?,
        })
    }

    /// `| eqK x _ ih => body`, or `| eq1 x | eq3 y => body`: one alternative
    /// for each case, all with the body.
    fn induct_alts(&self, node: Node<'f>, arm: usize) -> Lowering<Vec<InductAlt>> {
        let kind = NodeKind::InductArm;
        let mut heads: Vec<(Name, Vec<Name>)> = Vec::new();
        let mut leaves = node.own_leaves().peekable();
        while leaves.next_if(|leaf| leaf.tok() == &Tok::Pipe).is_some() {
            let case = required(leaves.next().and_then(name), kind, "its case")?;
            let mut binders = Vec::new();
            while let Some(leaf) = leaves.next_if(|l| !matches!(l.tok(), Tok::FatArrow | Tok::Pipe))
            {
                binders.push(required(binder_name(leaf), kind, "a binder")?);
            }
            no_repeated_name(&binders, RepeatPlace::Induct)?;
            heads.push((case, binders));
        }
        let body = required(node.after(&Tok::FatArrow), kind, "its body")?;
        let body = self.expr(body)?;
        let span = whole(node)?;
        let of = heads.len();
        Ok(heads
            .into_iter()
            .map(|(case, binders)| InductAlt {
                case,
                binders,
                body: body.clone(),
                span,
                arm,
                of,
            })
            .collect())
    }
}

/// A name, or `_`.
fn binder_name(leaf: Leaf<'_>) -> Option<Name> {
    match leaf.tok() {
        Tok::Underscore => Some(Name {
            text: "_".to_string(),
            span: leaf.span(),
        }),
        _ => name(leaf),
    }
}

/// The part after a node's own name token `word` (`reify`, `induct`: names
/// anywhere but after `match`).
fn after_word<'f>(node: Node<'f>, word: &str) -> Option<Element<'f>> {
    let mut children = node.children();
    children.find(|child| {
        matches!(child, Element::Leaf(leaf) if matches!(leaf.tok(), Tok::Lower(w) if w == word))
    })?;
    children.next()
}

fn as_leaf(element: Option<Element<'_>>) -> Option<Leaf<'_>> {
    match element? {
        Element::Leaf(leaf) => Some(leaf),
        Element::Node(_) => None,
    }
}

fn is(element: &Element<'_>, tok: &Tok) -> bool {
    matches!(element, Element::Leaf(leaf) if leaf.tok() == tok)
}

fn whole(node: Node<'_>) -> Lowering<Span> {
    required(node.span(), node.kind(), "tokens")
}

/// An arm with an absurd pattern and no body can't have a condition:
/// `E-PARSE` at the condition, if it has one and no body.
pub(super) fn no_guard_without_body(guard: Option<&Guard>, body: Option<&Expr>) -> Lowering<()> {
    match (guard, body) {
        (Some(guard), None) => Err(Unsupported::Invalid(Box::new(
            crate::parser::error(
                guard.span,
                "an arm with `()` and no body can't have a condition",
            )
            .with_note("the condition would test nothing: the pattern can't match"),
        ))),
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use crate::lower::coverage::report;

    /// Every pattern and match kind lowers whole: every pattern kind in the places whose
    /// spans differ (brackets round a constructor or a negative number,
    /// the cells of lists and tuples), `match` with named scrutinees,
    /// guards and absurd arms, `handle`, `match reify`, `match induct`,
    /// `calc` in both directions, `rewrite` with each optional part,
    /// `arithmetic`, `algebra` and `cases`.
    #[test]
    fn matching_and_proofs_lower() {
        let text = "\
def p (x: T): Nat := match x, h: y with
  | Some (Pair a b), _ => a
  | (Some x), ((Some y)) => 1
  | (-1), ((-2)) => 2
  | Some -1, (-3, a) => 3
  | [], [..r] => 4
  | [a, b,], [A | B, ..r] => 5
  | (a, b, c), (Some d, (e, f)) => 6
  | { x, y = Some z, .. }, C { x = p, y } => 7
  | (C { x }), D [n := (Succ m)] y => 8
  | A | B, 'c' if h: q => 9
  | Quot.mk, n if n => 10
  | Rock, ()
  | (A | B), (Some _ | None) => match x with
    | 0 => 1
def h: Nat := handle f () with
  | return x => x
  | State.get (), k => k 0
  | put _, _ => 1
theorem r: P := match reify t with
  | return x => x
  | Fail.stop msg, k => k
theorem i: P := match induct (f a b) with
  | eq1 x _ ih => ih
  | eq2 => byComputing
theorem c: a = d := calc a
  _ = b := p
  _ <= c
  _ < (d) := q
theorem c2: a > d := calc a
  _ > b := p
  _ = (c) := (q)
  _ >= d
theorem w: P := rewrite h, <- (g x) at k then t
theorem w2: P := rewrite h at (k)
theorem w3: P := rewrite <- h
  then t
theorem w4: P := rewrite at, h at at then at
theorem o: P := arithmetic [h, (0 ..< n)] && algebra [(a)] && algebra && arithmetic
theorem s: P := cases then (t)
theorem s2: P := f cases
";
        let report = report(text);
        assert_eq!(report.errors, []);
        assert!(report.unsupported.is_empty(), "{:?}", report.unsupported);
        assert_eq!(report.lowered.len(), 13);
        assert!(!report.lowered.contains(&crate::tree::NodeKind::Error));
        assert!(report.expressions.unsupported.is_empty());
    }
}
