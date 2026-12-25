#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Arm, Body, Global, Reuse};
    use stitchwort_core::DefId;

    const PLUS: TypeId = TypeId(0);
    const MAP: TypeId = TypeId(1);
    const L: u32 = 0;
    const R: u32 = 1;
    /// `inject`, `reply` and the constants under test, by place.
    const INJECT: GlobalId = GlobalId(0);
    const REPLY: GlobalId = GlobalId(1);
    const FIRST: GlobalId = GlobalId(2);
    const SECOND: GlobalId = GlobalId(3);

    fn of(t: TypeId, tag: u32, fields: Vec<Expr>) -> Expr {
        Expr::Ctor(t, tag, fields)
    }

    fn look(x: Expr, t: TypeId, arms: Vec<(u32, Vec<(u32, Slot)>, Expr)>) -> Expr {
        let arms = arms
            .into_iter()
            .map(|(ctor, fields, body)| Arm { ctor, fields, body })
            .collect();
        Expr::Match(Box::new(x), MatchKind::Data(t), arms)
    }

    /// How `MkSigMap inject reply` reads: `inject` of `inject`'s operation
    /// in slot 0, `reply` giving its answer back, among `constants`.
    fn read(inject: Expr, constants: Vec<Expr>) -> Option<Vec<Rule>> {
        read_with(inject, Expr::Local(1), constants)
    }

    fn read_with(inject: Expr, reply: Expr, constants: Vec<Expr>) -> Option<Vec<Rule>> {
        let global = |kind| Global {
            name: "g".into(),
            def: DefId(0),
            kind,
            reuse: Reuse::None,
        };
        let body = |expr| Body { frame: 200, expr };
        let function = |params, e| {
            global(GlobalKind::Function {
                params,
                body: body(e),
            })
        };
        let mut globals = vec![function(1, inject), function(2, reply)];
        globals.extend(
            (constants.into_iter()).map(|e| global(GlobalKind::Constant { body: body(e) })),
        );
        let mut program = crate::opt::tests::program(globals);
        program.shapes.right = R;
        let map = of(MAP, 0, vec![Expr::Global(INJECT), Expr::Global(REPLY)]);
        rules(&program, PLUS, &map)
    }

    /// `e` where the constant `c` is a `MkSigMap`.
    fn after(c: GlobalId, e: Expr) -> Expr {
        look(Expr::Global(c), MAP, vec![(0, vec![], e)])
    }

    fn good() -> Expr {
        of(MAP, 0, vec![Expr::Global(INJECT), Expr::Global(REPLY)])
    }

    /// `e` under `n` `let`s of nothing.
    fn deep(n: u32, e: Expr) -> Expr {
        (0..n).fold(e, |e, i| {
            Expr::Let(100 + i, Box::new(Expr::Global(REPLY)), Box::new(e))
        })
    }

    #[test]
    fn a_constant_that_is_only_itself_is_not_read() {
        let named = |g| Expr::Global(g);
        assert_eq!(read(after(FIRST, Expr::Local(0)), vec![named(FIRST)]), None);
        assert_eq!(
            read(
                after(FIRST, Expr::Local(0)),
                vec![named(SECOND), named(FIRST)]
            ),
            None
        );
        // One that looks into itself.
        assert_eq!(
            read(after(FIRST, Expr::Local(0)), vec![after(FIRST, good())]),
            None
        );
    }

    #[test]
    fn a_constant_that_holds_itself_is_read_as_far_as_it_is_looked_into() {
        let ring = of(PLUS, L, vec![Expr::Global(FIRST)]);
        let peel = |x, slot, e| look(x, PLUS, vec![(L, vec![(0, slot)], e)]);
        let twice = peel(
            Expr::Global(FIRST),
            1,
            peel(Expr::Local(1), 2, Expr::Local(0)),
        );
        assert_eq!(read(twice, vec![ring.clone()]), Some(identity()));
        // As the operation, or the answer, it is neither.
        assert_eq!(read(Expr::Global(FIRST), vec![ring.clone()]), None);
        let wrapped = of(PLUS, L, vec![Expr::Global(FIRST)]);
        assert_eq!(read(wrapped, vec![ring.clone()]), None);
        assert_eq!(
            read_with(Expr::Local(0), Expr::Global(FIRST), vec![ring]),
            None
        );
    }

    #[test]
    fn a_constant_no_operation_looks_into_is_not_worked_out() {
        let unread = Expr::Let(5, Box::new(Expr::Global(FIRST)), Box::new(Expr::Local(0)));
        assert_eq!(read(unread, vec![Expr::Unreachable]), Some(identity()));
        assert_eq!(
            read(after(FIRST, Expr::Local(0)), vec![Expr::Unreachable]),
            None
        );
    }

    #[test]
    fn a_function_that_holds_a_constant_is_the_same_wherever_it_is_applied() {
        // `held op` puts `op` in the side that the constant it holds has.
        let held = |c| Expr::PartialApp(REPLY, vec![Expr::Global(c)]);
        let sides = look(
            Expr::Local(0),
            PLUS,
            vec![
                (L, vec![(0, 1)], of(PLUS, R, vec![Expr::Local(1)])),
                (
                    R,
                    vec![(0, 1)],
                    Expr::Apply(Box::new(held(FIRST)), vec![Expr::Local(1)]),
                ),
            ],
        );
        // `reply` is `λ_ x. x`, so the second side is unwrapped.
        let rule = |from: &[u32], to: &[u32]| Rule {
            from: from.to_vec(),
            to: to.to_vec(),
        };
        assert_eq!(
            read(after(FIRST, sides), vec![good()]),
            Some(vec![rule(&[L], &[R]), rule(&[R], &[])])
        );
    }

    #[test]
    fn the_order_of_looking_changes_whether_a_mapping_is_read_never_how() {
        // Worked out near the limit it is too deep; first from the top, it
        // is known by then.
        let constant = || deep(40, good());
        let here = after(FIRST, Expr::Local(0));
        assert_eq!(read(here.clone(), vec![constant()]), Some(identity()));
        assert_eq!(read(deep(40, here.clone()), vec![constant()]), None);
        assert_eq!(
            read(after(FIRST, deep(40, here)), vec![constant()]),
            Some(identity())
        );
    }

    /// Each constant names the next at the top and looks into it from as
    /// deep as may be: the most stack a reading can take.
    #[test]
    fn the_longest_chain_of_constants_fits_the_stack() {
        let run = |n: u32| {
            let link = |i: u32| {
                let next = Expr::Global(GlobalId(3 + i));
                let used = look(Expr::Local(50), MAP, vec![(0, vec![], good())]);
                Expr::Let(50, Box::new(next), Box::new(deep(55 - 2 * i.min(27), used)))
            };
            let mut constants: Vec<Expr> = (0..n).map(link).collect();
            constants.push(good());
            read(after(FIRST, Expr::Local(0)), constants)
        };
        let small = std::thread::Builder::new().stack_size(8 << 20);
        let read = small.spawn(move || (run(5), run(25), run(70))).unwrap();
        let (five, more, most) = read.join().expect("fits");
        assert_eq!(
            (five, more, most),
            (Some(identity()), Some(identity()), None)
        );
    }
}
