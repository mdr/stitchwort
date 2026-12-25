//! Row mappings read as renamings, for handler removal
//! ([`super::handlers`]; SW-7580).
//!
//! `%EffectTranslate(m, c)` is computation `c`, of a smaller row or one with
//! its abilities in another order, as a computation of the row around it:
//! `m`'s `inject` renames each operation and its `reply` turns the answer
//! back. The elaborator's mappings only move operations about in the row (a
//! `Plus` tree of `L`s and `R`s) and give answers back as they are. This
//! reads such a mapping off its code, whatever the optimiser made of it, by
//! running `inject` and `reply` on an operation of which only the wraps are
//! known: where the code looks at one more wrap, both cases are run. What
//! comes out is a list of [`Rule`]s; code that does anything else isn't a
//! renaming, and gives `None`.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use stitchwort_core::collections::HashMap;

use crate::effect::Rule;
use crate::ir::{Expr, GlobalId, GlobalKind, LambdaId, MatchKind, PrimOp, Program, Slot, TypeId};

/// How much code one mapping's reading may run, and the most ways it may
/// split the row.
const FUEL: usize = 20_000;
const MAX_RULES: usize = 64;
/// How deeply a mapping's code may nest.
const MAX_DEPTH: usize = 64;

/// A value of a mapping's code.
#[derive(Clone, PartialEq, Debug)]
enum Sym {
    /// The operation inside the wraps known so far.
    Operation,
    /// The answer to it.
    Answer,
    Ctor(TypeId, u32, Vec<Sym>),
    Fun(Fun, Vec<Sym>),
    /// The value of a constant, worked out only when the code looks into
    /// it ([`Reader::force`]): a mapping for one ability more names the
    /// rest's twice, so working out each one named would take twice as long
    /// for each ability. With it, how deeply it was named: its code runs
    /// at that depth wherever it is looked into. It is closed, so it is
    /// never the operation, the answer or wraps around either.
    Constant(GlobalId, usize),
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Fun {
    Global(GlobalId),
    Lambda(LambdaId),
}

/// Why a run stopped short of a value.
enum Stop {
    /// It looks at the wrap inside those known.
    Split,
    /// It looks at an operation of the empty row: there is none.
    NoOperation,
    Unknown,
}

struct Reader<'a> {
    program: &'a Program,
    plus: TypeId,
    fuel: usize,
    /// The constants looked into so far, as far as they were worked out.
    /// None is a [`Sym::Constant`] itself.
    constants: HashMap<GlobalId, Sym>,
    /// How many constants are being worked out, each for the one before:
    /// at most [`MAX_DEPTH`], to bound the stack.
    forcing: usize,
}

thread_local! {
    static READ: Cell<usize> = const { Cell::new(0) };
}

/// How many mappings this thread has read off their code, for tests.
pub(super) fn read_count() -> usize {
    READ.get()
}

/// The mappings of one program, each read once: a program writes the same
/// few at many calls.
///
/// An answer is kept by the mapping's whole term (its debug form, which
/// tells any two terms apart). It depends on nothing else that varies:
/// `program`, whose definitions the term names, and `plus` are fixed here,
/// `program` borrowed so that it can't be changed while answers about it
/// are kept; and each reading starts with all of [`FUEL`], so one that ran
/// out would run out again.
pub(super) struct Mappings<'a> {
    program: &'a Program,
    plus: TypeId,
    kept: RefCell<HashMap<String, Option<Rc<[Rule]>>>>,
}

impl<'a> Mappings<'a> {
    pub(super) fn new(program: &'a Program, plus: TypeId) -> Self {
        Mappings {
            program,
            plus,
            kept: RefCell::default(),
        }
    }

    /// The renaming that signature map `m` (closed code) does ([`rules`]).
    pub(super) fn rules(&self, m: &Expr) -> Option<Rc<[Rule]>> {
        let key = format!("{m:?}");
        if let Some(read) = self.kept.borrow().get(&key) {
            return read.clone();
        }
        let read = rules(self.program, self.plus, m).map(Rc::from);
        self.kept.borrow_mut().insert(key, read.clone());
        read
    }
}

/// The renaming that signature map `m` (closed code) does: disjoint rules
/// that cover its operations, in order. `None` if it isn't one.
fn rules(program: &Program, plus: TypeId, m: &Expr) -> Option<Vec<Rule>> {
    READ.set(READ.get() + 1);
    let mut reader = Reader {
        program,
        plus,
        fuel: FUEL,
        constants: HashMap::default(),
        forcing: 0,
    };
    let map = (reader.eval(m, &mut Vec::new(), &[], 0)).and_then(|m| reader.force(m));
    let Ok(Sym::Ctor(_, tag, fields)) = map else {
        return None;
    };
    let [inject, reply] = &fields[..] else {
        return None;
    };
    if tag != program.shapes.sig_map {
        return None;
    }
    let mut out = Vec::new();
    // Each way of wrapping an operation still to run, the last `L`s first.
    let mut todo: Vec<Vec<u32>> = vec![Vec::new()];
    while let Some(from) = todo.pop() {
        if out.len() + todo.len() > MAX_RULES {
            return None;
        }
        let operation = reader.wrapped(&from);
        let renamed = reader
            .apply(inject.clone(), vec![operation.clone()], 0)
            .and_then(|to| {
                let answer = reader.apply(reply.clone(), vec![operation, Sym::Answer], 0)?;
                Ok((to, answer))
            });
        match renamed {
            Ok((to, Sym::Answer)) => out.push(Rule {
                from,
                to: reader.wraps(to)?,
            }),
            Err(Stop::Split) => {
                for side in [program.shapes.right, program.shapes.left] {
                    let mut from = from.clone();
                    from.push(side);
                    todo.push(from);
                }
            }
            Err(Stop::NoOperation) => {}
            Ok(_) | Err(Stop::Unknown) => return None,
        }
    }
    Some(merged(out))
}

/// `first`, then `second`: what `Translate(second, Translate(first, c))`
/// does to `c`'s operations.
pub(super) fn compose(first: &[Rule], second: &[Rule]) -> Vec<Rule> {
    let mut out = Vec::new();
    for a in first {
        for b in second {
            if let Some(inner) = a.to.strip_prefix(&b.from[..]) {
                let to = [&b.to[..], inner].concat();
                out.push(Rule {
                    from: a.from.clone(),
                    to,
                });
            } else if let Some(inner) = b.from.strip_prefix(&a.to[..]) {
                let from = [&a.from[..], inner].concat();
                out.push(Rule {
                    from,
                    to: b.to.clone(),
                });
            }
        }
    }
    merged(out)
}

/// `rules`, for a row with one more ability put before it on both sides:
/// that ability's operations (`L`) keep their name, and the others (`R`)
/// are renamed inside the `R` as `rules` say.
pub(super) fn under_catch(rules: &[Rule], left: u32, right: u32) -> Vec<Rule> {
    let mut out = vec![Rule {
        from: vec![left],
        to: vec![left],
    }];
    out.extend(rules.iter().map(|r| Rule {
        from: [&[right][..], &r.from[..]].concat(),
        to: [&[right][..], &r.to[..]].concat(),
    }));
    merged(out)
}

/// The renaming that changes nothing.
pub(super) fn identity() -> Vec<Rule> {
    vec![Rule {
        from: Vec::new(),
        to: Vec::new(),
    }]
}

/// `rules` in order, with each pair that together renames a whole `Plus`
/// made one, and the identity if none renames anything: one way to write
/// each renaming, as far as it can be told without the row's type, so that
/// a computation meets few of them.
fn merged(mut rules: Vec<Rule>) -> Vec<Rule> {
    rules.sort_by(|a, b| a.from.cmp(&b.from));
    let mut at = 0;
    while at + 1 < rules.len() {
        let (a, b) = (&rules[at], &rules[at + 1]);
        let halves = |x: &[u32], y: &[u32]| match (x.split_last(), y.split_last()) {
            (Some((l, x)), Some((r, y))) => x == y && l != r,
            _ => false,
        };
        if halves(&a.from, &b.from)
            && halves(&a.to, &b.to)
            && a.from.last() == a.to.last()
            && b.from.last() == b.to.last()
        {
            let mut whole = rules.remove(at + 1);
            whole.from.pop();
            whole.to.pop();
            rules[at] = whole;
            at = at.saturating_sub(1);
        } else {
            at += 1;
        }
    }
    if rules.iter().all(|r| r.from == r.to) {
        return identity();
    }
    rules
}

impl Reader<'_> {
    fn wrapped(&self, wraps: &[u32]) -> Sym {
        wraps.iter().rev().fold(Sym::Operation, |o, side| {
            Sym::Ctor(self.plus, *side, vec![o])
        })
    }

    /// The wraps around the operation in `o`, from the outside in.
    fn wraps(&self, mut o: Sym) -> Option<Vec<u32>> {
        let mut out = Vec::new();
        loop {
            match o {
                Sym::Operation => return Some(out),
                Sym::Ctor(t, side, mut fields) if t == self.plus && fields.len() == 1 => {
                    out.push(side);
                    o = fields.pop()?;
                }
                _ => return None,
            }
        }
    }

    fn all(
        &mut self,
        es: &[Expr],
        env: &mut Vec<(Slot, Sym)>,
        captures: &[Sym],
        depth: usize,
    ) -> Result<Vec<Sym>, Stop> {
        es.iter()
            .map(|e| self.eval(e, env, captures, depth))
            .collect()
    }

    fn eval(
        &mut self,
        e: &Expr,
        env: &mut Vec<(Slot, Sym)>,
        captures: &[Sym],
        depth: usize,
    ) -> Result<Sym, Stop> {
        if self.fuel == 0 || depth > MAX_DEPTH {
            return Err(Stop::Unknown);
        }
        self.fuel -= 1;
        let depth = depth + 1;
        match e {
            Expr::Local(x) => (env.iter().rev())
                .find(|(y, _)| y == x)
                .map(|(_, v)| v.clone())
                .ok_or(Stop::Unknown),
            Expr::Captured(i) => captures.get(*i as usize).cloned().ok_or(Stop::Unknown),
            Expr::Global(g) => match &self.program.globals[g.0 as usize].kind {
                GlobalKind::Constant { .. } => Ok(Sym::Constant(*g, depth)),
                GlobalKind::Function { .. } => Ok(Sym::Fun(Fun::Global(*g), Vec::new())),
                GlobalKind::Native(_) => Err(Stop::Unknown),
            },
            Expr::Closure(l, caps) => {
                let caps = self.all(caps, env, captures, depth)?;
                Ok(Sym::Fun(Fun::Lambda(*l), caps))
            }
            Expr::PartialApp(g, args) => {
                let args = self.all(args, env, captures, depth)?;
                Ok(Sym::Fun(Fun::Global(*g), args))
            }
            Expr::Ctor(t, tag, fields) => {
                Ok(Sym::Ctor(*t, *tag, self.all(fields, env, captures, depth)?))
            }
            Expr::Call(g, args) => {
                let args = self.all(args, env, captures, depth)?;
                self.apply(Sym::Fun(Fun::Global(*g), Vec::new()), args, depth)
            }
            Expr::Apply(f, args) => {
                let f = self.eval(f, env, captures, depth)?;
                let args = self.all(args, env, captures, depth)?;
                self.apply(f, args, depth)
            }
            Expr::Let(x, v, b) => {
                let v = self.eval(v, env, captures, depth)?;
                env.push((*x, v));
                let out = self.eval(b, env, captures, depth);
                env.pop();
                out
            }
            Expr::Match(x, MatchKind::Data(t), arms) => {
                let x = self.eval(x, env, captures, depth)?;
                match self.force(x)? {
                    Sym::Ctor(u, tag, fields) if u == *t => {
                        let arm = (arms.iter().find(|a| a.ctor == tag)).ok_or(Stop::Unknown)?;
                        let bound = env.len();
                        for (i, slot) in &arm.fields {
                            let field = fields.get(*i as usize).ok_or(Stop::Unknown)?;
                            env.push((*slot, field.clone()));
                        }
                        let out = self.eval(&arm.body, env, captures, depth);
                        env.truncate(bound);
                        out
                    }
                    Sym::Operation if *t == self.plus => Err(Stop::Split),
                    Sym::Operation if arms.is_empty() => Err(Stop::NoOperation),
                    _ => Err(Stop::Unknown),
                }
            }
            _ => Err(Stop::Unknown),
        }
    }

    /// `v`, worked out if it is a constant: what it is, not the constants
    /// inside it.
    fn force(&mut self, v: Sym) -> Result<Sym, Stop> {
        let Sym::Constant(g, depth) = v else {
            return Ok(v);
        };
        if let Some(known) = self.constants.get(&g) {
            return Ok(known.clone());
        }
        let program = self.program;
        let GlobalKind::Constant { body } = &program.globals[g.0 as usize].kind else {
            return Err(Stop::Unknown);
        };
        if self.forcing == MAX_DEPTH {
            return Err(Stop::Unknown);
        }
        self.forcing += 1;
        let v = (self.eval(&body.expr, &mut Vec::new(), &[], depth)).and_then(|v| self.force(v))?;
        self.forcing -= 1;
        self.constants.insert(g, v.clone());
        Ok(v)
    }

    fn apply(&mut self, f: Sym, args: Vec<Sym>, depth: usize) -> Result<Sym, Stop> {
        let Sym::Fun(f, mut held) = self.force(f)? else {
            return Err(Stop::Unknown);
        };
        if args.is_empty() {
            return Ok(Sym::Fun(f, held));
        }
        let program = self.program;
        // A lambda's captures come before its parameters among `held`.
        let (params, captures, body) = match f {
            Fun::Global(g) => match &program.globals[g.0 as usize].kind {
                GlobalKind::Function { params, body } => (*params, 0, body),
                _ => return Err(Stop::Unknown),
            },
            Fun::Lambda(l) => {
                let l = &program.lambdas[l.0 as usize];
                if l.dispatch {
                    return Err(Stop::Unknown);
                }
                (l.params, l.captures, &l.body)
            }
        };
        held.extend(args);
        let takes = (params + captures) as usize;
        if held.len() < takes {
            return Ok(Sym::Fun(f, held));
        }
        let more = held.split_off(takes);
        let params = held.split_off(captures as usize);
        let mut env = (0..).zip(params).collect();
        let out = self.eval(&body.expr, &mut env, &held, depth + 1)?;
        self.apply_more(out, more, depth)
    }

    fn apply_more(&mut self, f: Sym, args: Vec<Sym>, depth: usize) -> Result<Sym, Stop> {
        if args.is_empty() {
            Ok(f)
        } else {
            self.apply(f, args, depth + 1)
        }
    }
}

/// Operation `op`, renamed by `rules`, if enough of its wraps are known.
pub(super) fn rename_operation(plus: TypeId, rules: &[Rule], op: &Expr) -> Option<Expr> {
    'rules: for rule in rules {
        let mut inner = op;
        for side in &rule.from {
            match inner {
                Expr::Ctor(t, tag, fields) if *t == plus && fields.len() == 1 => {
                    if tag != side {
                        continue 'rules;
                    }
                    inner = &fields[0];
                }
                _ => return None,
            }
        }
        return Some(
            (rule.to.iter().rev()).fold(inner.clone(), |o, side| Expr::Ctor(plus, *side, vec![o])),
        );
    }
    None
}

/// Whether `m` can be read anywhere: it is closed code.
pub(super) fn closed(m: &Expr) -> bool {
    let mut closed = true;
    super::walk_expr(m, |e| {
        closed &= !matches!(
            e,
            Expr::Local(_) | Expr::Captured(_) | Expr::Let(..) | Expr::Match(..)
        );
    });
    closed
}

/// Computation `c` under `maps`, the innermost first.
pub(super) fn translated(maps: &[Rc<Expr>], c: Expr) -> Expr {
    maps.iter().fold(c, |c, m| {
        Expr::Prim(
            PrimOp::Effect(crate::effect::EffectOp::Translate),
            vec![(**m).clone(), c],
        )
    })
}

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

    /// A `match` arm: the constructor, the fields it binds and its body.
    type ArmOf = (u32, Vec<(u32, Slot)>, Expr);

    fn look(x: Expr, t: TypeId, arms: Vec<ArmOf>) -> Expr {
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
