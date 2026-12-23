//! Slot compaction (SW-7250): a body whose frame is large gets its slots
//! renumbered by scope, so that branches share them.
//!
//! The lowerer numbers slots this way already, but a pass that inlines
//! takes fresh slots past the frame for each copy: the direct pass above
//! all ([`crate::direct`]), where every clause and continuation inlined
//! into a twin has its own. A parser's twin then has hundreds of slots
//! with a few dozen in scope at once, and native code keeps the registers
//! of a body with more than 128 in a file on the heap, made, erased and
//! released on every call (`stitchwort_native::n1`, "Large bodies"): on
//! Day 18 of 2020 that was 60% of the run.
//!
//! Each binder takes the lowest slot past the parameters that no variable
//! in scope holds. That is the rule [`Program::validate`] checks (a slot
//! isn't bound again while its variable is in scope), so the passes and
//! the bytecode compiler see nothing new. Sharing with a variable that is
//! dead but still in scope would save more (about a third of the slots
//! again on Day 18's twins), and breaks that rule.
//!
//! Runs last, after `reuse`. Parameters keep their slots: one may be lent,
//! or be a reuse token.

use crate::ir::{Body, Expr, GlobalKind, Program, Slot};

/// Bodies with a frame of at most this many slots are left as they are:
/// ordinary bodies, whose registers native code keeps in variables
/// whatever their numbers.
const LARGE: u32 = 100;

pub fn apply(program: &mut Program) {
    for global in &mut program.globals {
        match &mut global.kind {
            // The twins of a handler around partial code have had no
            // optimiser to drop the names inlining gave them
            // ([`crate::direct::handlers`]), and each level of a recursion
            // that isn't a tail call holds a frame of them.
            GlobalKind::Function { params, body } => {
                let ticking = crate::direct::is_twin(&global.name)
                    && global.name.contains(crate::direct::handlers::MARK);
                compact(body, *params, if ticking { 0 } else { LARGE })
            }
            GlobalKind::Constant { body } => compact(body, 0, LARGE),
            GlobalKind::Native(_) => {}
        }
    }
    for lambda in &mut program.lambdas {
        compact(&mut lambda.body, lambda.params, LARGE);
    }
}

/// Renumbers `body`'s slots if its frame has more than `over`.
fn compact(body: &mut Body, params: u32, over: u32) {
    if body.frame <= over {
        return;
    }
    let mut cx = Compact {
        map: (0..body.frame).collect(),
        held: vec![false; body.frame as usize],
        params,
        frame: params,
    };
    cx.walk(&mut body.expr);
    body.frame = cx.frame;
}

struct Compact {
    /// Each old slot's new one, for the variable in scope.
    map: Vec<Slot>,
    /// The new slots that hold a variable in scope.
    held: Vec<bool>,
    params: u32,
    frame: u32,
}

impl Compact {
    /// Binds old slot `slot` to the lowest free new one, and gives what to
    /// hand [`Compact::unbind`] when its scope ends.
    fn bind(&mut self, slot: &mut Slot) -> (Slot, Slot) {
        let mut new = self.params;
        while self.held[new as usize] {
            new += 1;
        }
        self.held[new as usize] = true;
        self.frame = self.frame.max(new + 1);
        let old = *slot;
        *slot = new;
        (old, std::mem::replace(&mut self.map[old as usize], new))
    }

    fn unbind(&mut self, (old, before): (Slot, Slot)) {
        let new = std::mem::replace(&mut self.map[old as usize], before);
        self.held[new as usize] = false;
    }

    fn walk(&mut self, e: &mut Expr) {
        match e {
            Expr::Local(s) => *s = self.map[*s as usize],
            Expr::Captured(_)
            | Expr::Global(_)
            | Expr::Erased
            | Expr::Lit(_)
            | Expr::DoneK
            | Expr::Unreachable => {}
            Expr::Call(_, args)
            | Expr::Prim(_, args)
            | Expr::PartialApp(_, args)
            | Expr::Closure(_, args)
            | Expr::Ctor(_, _, args) => args.iter_mut().for_each(|a| self.walk(a)),
            Expr::Apply(f, args) => {
                self.walk(f);
                args.iter_mut().for_each(|a| self.walk(a));
            }
            Expr::Let(slot, value, body) => {
                // The value is walked before the slot is taken, as it reads
                // the variables of the scope outside; a `let` inside it may
                // then take the same slot, which the IR allows (the value
                // is written to the slot only when it is done).
                self.walk(value);
                let bound = self.bind(slot);
                self.walk(body);
                self.unbind(bound);
            }
            Expr::Match(scrutinee, _, arms) => {
                self.walk(scrutinee);
                for arm in arms {
                    let bound: Vec<(Slot, Slot)> =
                        (arm.fields.iter_mut()).map(|(_, s)| self.bind(s)).collect();
                    self.walk(&mut arm.body);
                    for b in bound.into_iter().rev() {
                        self.unbind(b);
                    }
                }
            }
            Expr::NumSwitch(scrutinee, arms, default) => {
                self.walk(scrutinee);
                arms.iter_mut().for_each(|(_, body)| self.walk(body));
                self.walk(default);
            }
            Expr::If(cond, then, otherwise) => {
                self.walk(cond);
                self.walk(then);
                self.walk(otherwise);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::TypeId;

    /// 150 branches, each binding two slots of its own, as inlining leaves
    /// them: after, every branch uses the same two, the second `let` not
    /// sharing with the first, which is still in scope.
    #[test]
    fn branches_share_slots_and_nested_lets_dont() {
        let branch = |a: Slot, b: Slot| {
            let pair = Expr::Ctor(TypeId(0), 0, vec![Expr::Local(a), Expr::Local(b)]);
            let inner = Expr::Let(b, Box::new(Expr::Local(a)), Box::new(pair));
            Expr::Let(a, Box::new(Expr::Erased), Box::new(inner))
        };
        let mut expr = Expr::Unreachable;
        for k in (1..=150).rev() {
            expr = Expr::If(
                Box::new(Expr::Local(0)),
                Box::new(branch(k, k + 150)),
                Box::new(expr),
            );
        }
        let mut body = Body { frame: 301, expr };
        compact(&mut body, 1, LARGE);
        assert_eq!(body.frame, 3);
        let mut rest = &body.expr;
        let mut branches = 0;
        while let Expr::If(cond, then, otherwise) = rest {
            assert!(matches!(**cond, Expr::Local(0)));
            assert_eq!(format!("{then:?}"), format!("{:?}", branch(1, 2)));
            branches += 1;
            rest = otherwise;
        }
        assert_eq!(branches, 150);
    }

    /// A body under the size that matters keeps its numbering.
    #[test]
    fn a_small_body_is_left_alone() {
        let expr = Expr::Let(7, Box::new(Expr::Erased), Box::new(Expr::Local(7)));
        let mut body = Body { frame: 8, expr };
        compact(&mut body, 1, LARGE);
        assert_eq!(body.frame, 8);
        assert!(matches!(body.expr, Expr::Let(7, _, _)));
    }
}
