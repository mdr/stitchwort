//! A tiny reference interpreter for the IR, to test lowering by running what
//! it makes: a tree walker on the Rust stack, with eval/apply for calls of
//! function values. A call in tail position takes its caller's place
//! ([`Next`]), so a loop doesn't nest. Partial code is run by [`delay`]. Not
//! the stage 2 machine, and not part of the crate's interface.

mod bytes;
mod delay;

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use num_bigint::{BigInt, BigUint, Sign};
use stitchwort_core::collections::HashMap;
use stitchwort_core::native::Native;
use stitchwort_rt::Program;
use stitchwort_rt::direct::handlers::{ENTRY, NO_ENTRY};
use stitchwort_rt::effect::EffectOp;
use stitchwort_rt::ir::{Body, Expr, GlobalId, GlobalKind, HoleOp, Lit, MatchKind, PrimOp};
use stitchwort_rt::natives::{ArrayNative, FloatPrim, IntNative, TextNative};

#[derive(Clone, Debug)]
pub enum V {
    Nat(BigUint),
    Int(BigInt),
    Text(Rc<str>),
    /// A `Float`, by its bits, the NaN canonical.
    Float(u64),
    Ctor(u32, Rc<[V]>),
    /// An `Array`: copied on every change, which the reference doesn't mind.
    Array(Rc<Vec<V>>),
    /// A `Bytes`: its list of bytes, with no shared buffer behind a piece.
    Bytes(Rc<[u8]>),
    Fun(Rc<Fun>),
    /// A partial computation, not run yet.
    Delay(Rc<delay::Delay>),
    Erased,
}

#[derive(Debug)]
pub enum Fun {
    /// A lambda with what it captured, applied to `args` so far.
    Closure(u32, Rc<[V]>, Vec<V>),
    /// A global function or native, applied to `args` so far.
    Pap(GlobalId, Vec<V>),
    DoneK,
    /// A continuation the effect natives make.
    Eff(EffK),
}

/// The effect natives' continuations, as the library's definitions make
/// them: the tree's meaning, with no `Bind` nodes and every fold eager
/// (lazy resumption only changes how the machine runs it).
#[derive(Debug)]
pub enum EffK {
    /// `y => bind (rest y) k`.
    Bind {
        rest: V,
        k: V,
    },
    /// `y => foldComp done call (rest y)`.
    Fold {
        done: V,
        call: V,
        rest: V,
    },
    /// `x => translate m (rest (reply o x))`.
    Translate {
        m: V,
        o: V,
        rest: V,
    },
    /// A state-passing handler's function of the state, from computation
    /// `c` (stage 4d: `EffectOp::FoldState`).
    StateRun {
        done: V,
        call: V,
        comp: bool,
        c: V,
    },
    /// Its `k`: `y => ` the state's function from `rest y`, `Done` of it if
    /// `comp`.
    StateK {
        done: V,
        call: V,
        comp: bool,
        rest: V,
    },
    /// `jump`, and `jump v`, which record their arguments as a `Jumped`.
    Jump,
    JumpWith(V),
    Jumped(V, V),
    /// `y => around (resume (rest y))`, a `Delay` ([`delay`]).
    Delayed {
        around: delay::Around,
        rest: V,
    },
    /// `y => run (k y)`, the computation that `Delay` runs as.
    Run {
        k: V,
    },
}

type R<T> = Result<T, String>;

const FALSE: u32 = 0;
const TRUE: u32 = 1;

fn ctor(c: u32, fields: Vec<V>) -> V {
    V::Ctor(c, fields.into())
}

fn boolean(b: bool) -> V {
    ctor(if b { TRUE } else { FALSE }, vec![])
}

/// A decision, stored as its test.
fn decision(b: bool) -> V {
    boolean(b)
}

fn some(v: V) -> V {
    ctor(1, vec![v])
}

fn none() -> V {
    ctor(0, vec![])
}

fn char_value(c: char) -> V {
    ctor(0, vec![V::Nat(BigUint::from(u32::from(c)))])
}

fn list(items: Vec<V>) -> V {
    items
        .into_iter()
        .rev()
        .fold(ctor(0, vec![]), |tail, head| ctor(1, vec![head, tail]))
}

fn chars(text: &str) -> V {
    list(text.chars().map(char_value).collect())
}

pub struct Interp<'p> {
    p: &'p Program,
    constants: RefCell<HashMap<u32, V>>,
    /// How many `eval`s and `run_delay`s are nested right now.
    depth: Cell<usize>,
    /// How many recursive calls of partial code this test has made.
    ticks: Cell<usize>,
    /// How many calls in tail position this test has made.
    tail_calls: Cell<usize>,
    /// How many times `directEntry` found a twin.
    entries: Cell<usize>,
}

/// The deepest nesting of `eval`s and `run_delay`s the walker attempts. A
/// recursion with work left after each call nests as deep as it goes; past
/// this it is given up with `unsupported`, as for any program the walker
/// doesn't run, rather than overflow the thread's stack. The machine runs
/// those programs (`aoc_answers`).
const MAX_DEPTH: usize = 100_000;

/// The most calls in tail position that one test may make. A loop that never
/// ends keeps nothing pending, so [`MAX_DEPTH`] doesn't stop it. Far more
/// than any test needs, and reached in seconds.
const MAX_TAIL_CALLS: usize = 20_000_000;

struct Frame {
    slots: Vec<Option<V>>,
    captured: Rc<[V]>,
}

impl Frame {
    /// The frame of `body`, whose first slots hold `args`.
    fn new(body: &Body, args: Vec<V>, captured: Rc<[V]>) -> Frame {
        let mut slots = vec![None; body.frame as usize];
        for (slot, arg) in slots.iter_mut().zip(args) {
            *slot = Some(arg);
        }
        Frame { slots, captured }
    }
}

/// What is left of an expression or a call once all but its last call is
/// done.
enum Next<'p> {
    Value(V),
    /// The call of a body, in its frame: run by whoever is given this, so
    /// that nothing of the caller is left on the stack.
    Enter(Frame, &'p Expr),
}

impl<'p> Interp<'p> {
    pub fn new(p: &'p Program) -> Self {
        Interp {
            p,
            constants: RefCell::new(HashMap::default()),
            depth: Cell::new(0),
            ticks: Cell::new(0),
            tail_calls: Cell::new(0),
            entries: Cell::new(0),
        }
    }

    /// How many function values ran as their direct twins.
    pub fn entries(&self) -> usize {
        self.entries.get()
    }

    /// The value of global `g`, a test, and if that is a partial
    /// computation, its result.
    pub fn test(&self, g: GlobalId) -> R<V> {
        self.ticks.set(0);
        self.tail_calls.set(0);
        match self.global(g)? {
            V::Delay(d) => match self.run_delay(&d)? {
                V::Ctor(t, f) if t == self.p.shapes.done => Ok(f[0].clone()),
                other => Err(format!("a test that performs an operation: {other:?}")),
            },
            value => Ok(value),
        }
    }

    /// The value of global `g`.
    pub fn global(&self, g: GlobalId) -> R<V> {
        let global = &self.p.globals[g.0 as usize];
        match &global.kind {
            GlobalKind::Constant { body } => {
                if let Some(v) = self.constants.borrow().get(&g.0) {
                    return Ok(v.clone());
                }
                let mut frame = Frame::new(body, Vec::new(), Rc::new([]));
                let v = self.eval(&mut frame, &body.expr)?;
                self.constants.borrow_mut().insert(g.0, v.clone());
                Ok(v)
            }
            _ => Ok(V::Fun(Rc::new(Fun::Pap(g, Vec::new())))),
        }
    }

    fn call(&self, g: GlobalId, args: Vec<V>) -> R<Next<'p>> {
        let global = &self.p.globals[g.0 as usize];
        match &global.kind {
            GlobalKind::Function { body, .. } => {
                Ok(Next::Enter(Frame::new(body, args, Rc::new([])), &body.expr))
            }
            GlobalKind::Native(op) => self.prim(*op, args),
            GlobalKind::Constant { .. } => Err("called a constant".into()),
        }
    }

    /// Applies a function value to arguments (eval/apply).
    pub fn apply(&self, f: V, args: Vec<V>) -> R<V> {
        self.finish(self.apply_next(f, args)?)
    }

    /// [`Self::apply`] up to its last call.
    fn apply_next(&self, mut f: V, mut args: Vec<V>) -> R<Next<'p>> {
        while !args.is_empty() {
            let V::Fun(fun) = f else {
                return Err(format!("applied a non-function {f:?}"));
            };
            let (arity, have) = match &*fun {
                Fun::Closure(l, _, have) => (self.p.lambdas[*l as usize].params, have.len()),
                Fun::Pap(g, have) => (self.p.globals[g.0 as usize].kind.params(), have.len()),
                Fun::DoneK | Fun::Eff(_) => (1, 0),
            };
            let need = arity as usize - have;
            if args.len() < need {
                let mut all = match &*fun {
                    Fun::Closure(_, _, have) | Fun::Pap(_, have) => have.clone(),
                    Fun::DoneK | Fun::Eff(_) => Vec::new(),
                };
                all.extend(args);
                return Ok(Next::Value(V::Fun(Rc::new(match &*fun {
                    Fun::Closure(l, c, _) => Fun::Closure(*l, c.clone(), all),
                    Fun::Pap(g, _) => Fun::Pap(*g, all),
                    Fun::DoneK | Fun::Eff(_) => unreachable!(),
                }))));
            }
            let rest = args.split_off(need);
            let mut all = match &*fun {
                Fun::Closure(_, _, have) | Fun::Pap(_, have) => have.clone(),
                Fun::DoneK | Fun::Eff(_) => Vec::new(),
            };
            all.extend(args);
            let next = match &*fun {
                Fun::Closure(l, captured, _) => {
                    let body = &self.p.lambdas[*l as usize].body;
                    Next::Enter(Frame::new(body, all, captured.clone()), &body.expr)
                }
                Fun::Pap(g, _) => self.call(*g, all)?,
                Fun::DoneK => Next::Value(ctor(0, all)),
                Fun::Eff(k) => self.resume(k, all.pop().expect("one argument"))?,
            };
            if rest.is_empty() {
                return Ok(next);
            }
            f = self.finish(next)?;
            args = rest;
        }
        Ok(Next::Value(f))
    }

    fn evals(&self, frame: &mut Frame, exprs: &'p [Expr]) -> R<Vec<V>> {
        exprs.iter().map(|e| self.eval(frame, e)).collect()
    }

    fn eval(&self, frame: &mut Frame, expr: &'p Expr) -> R<V> {
        self.deeper(|| self.run(self.step(frame, expr)?))
    }

    /// The value of `next`, whose caller is waiting for it.
    fn finish(&self, next: Next<'p>) -> R<V> {
        match next {
            Next::Value(v) => Ok(v),
            next => self.deeper(|| self.run(next)),
        }
    }

    /// `next`, and each call that takes the last one's place, given up past
    /// [`MAX_TAIL_CALLS`].
    fn run(&self, mut next: Next<'p>) -> R<V> {
        loop {
            let (mut frame, body) = match next {
                Next::Value(v) => return Ok(v),
                Next::Enter(frame, body) => (frame, body),
            };
            let calls = self.tail_calls.get() + 1;
            if calls > MAX_TAIL_CALLS {
                return Err(format!(
                    "unsupported: still running after {MAX_TAIL_CALLS} calls"
                ));
            }
            self.tail_calls.set(calls);
            next = self.step(&mut frame, body)?;
        }
    }

    /// `run`, one level deeper, given up past [`MAX_DEPTH`].
    fn deeper(&self, run: impl FnOnce() -> R<V>) -> R<V> {
        let depth = self.depth.get();
        if depth >= MAX_DEPTH {
            let ticks = self.ticks.get();
            let calls = if ticks == 0 {
                String::new()
            } else {
                format!(", after {ticks} recursive calls of partial code")
            };
            return Err(format!("unsupported: nested over {MAX_DEPTH} deep{calls}"));
        }
        self.depth.set(depth + 1);
        let result = run();
        self.depth.set(depth);
        result
    }

    /// `expr` in `frame`, up to the call in tail position.
    fn step(&self, frame: &mut Frame, mut expr: &'p Expr) -> R<Next<'p>> {
        let value = loop {
            // Each arm gives the value, or what is left in tail position.
            expr = match expr {
                Expr::Let(slot, value, body) => {
                    let v = self.eval(frame, value)?;
                    frame.slots[*slot as usize] = Some(v);
                    body
                }
                Expr::If(cond, then, otherwise) => match self.eval(frame, cond)? {
                    V::Ctor(TRUE, _) => then,
                    V::Ctor(FALSE, _) => otherwise,
                    other => return Err(format!("if on {other:?}")),
                },
                Expr::NumSwitch(scrutinee, arms, default) => {
                    let V::Nat(n) = self.eval(frame, scrutinee)? else {
                        return Err("switch on a non-number".into());
                    };
                    match arms.iter().find(|(k, _)| *k == n) {
                        Some((_, body)) => body,
                        None => default,
                    }
                }
                Expr::Match(scrutinee, kind, arms) => {
                    let v = self.eval(frame, scrutinee)?;
                    let (c, fields): (usize, Vec<V>) = match (kind, v) {
                        (MatchKind::Data(_), V::Ctor(c, fields)) => (c as usize, fields.to_vec()),
                        (MatchKind::Nat, V::Nat(n)) => {
                            if n == BigUint::ZERO {
                                (0, vec![])
                            } else {
                                (1, vec![V::Nat(n - 1u32)])
                            }
                        }
                        (MatchKind::Int, V::Int(n)) => {
                            if n.sign() == Sign::Minus {
                                let m: BigInt = -n - 1;
                                (1, vec![V::Nat(m.to_biguint().expect("not negative"))])
                            } else {
                                (0, vec![V::Nat(n.to_biguint().expect("not negative"))])
                            }
                        }
                        (MatchKind::Text, V::Text(t)) => (0, vec![chars(&t)]),
                        (kind, v) => return Err(format!("{kind:?} match on {v:?}")),
                    };
                    let arm = &arms[c];
                    for (i, slot) in &arm.fields {
                        frame.slots[*slot as usize] = Some(fields[*i as usize].clone());
                    }
                    &arm.body
                }
                Expr::Call(g, args) => {
                    let args = self.evals(frame, args)?;
                    return self.call(*g, args);
                }
                Expr::Apply(f, args) => {
                    let f = self.eval(frame, f)?;
                    let args = self.evals(frame, args)?;
                    return self.apply_next(f, args);
                }
                Expr::Local(s) => {
                    break frame.slots[*s as usize]
                        .clone()
                        .ok_or_else(|| format!("v{s} is empty"))?;
                }
                Expr::Captured(i) => break frame.captured[*i as usize].clone(),
                Expr::Global(g) => break self.global(*g)?,
                Expr::Erased => break V::Erased,
                Expr::Lit(lit) => {
                    break match lit {
                        Lit::Nat(n) => V::Nat(n.clone()),
                        Lit::Int(n) => V::Int(n.clone()),
                        Lit::Text(t) => V::Text(t.clone()),
                        Lit::Chars(t) => chars(t),
                        Lit::Float(bits) => V::Float(*bits),
                    };
                }
                Expr::DoneK => break V::Fun(Rc::new(Fun::DoneK)),
                Expr::Prim(op, args) => {
                    let args = self.evals(frame, args)?;
                    return self.prim(*op, args);
                }
                Expr::PartialApp(g, args) => {
                    let args = self.evals(frame, args)?;
                    break V::Fun(Rc::new(Fun::Pap(*g, args)));
                }
                Expr::Closure(l, captures) => {
                    let captured = self.evals(frame, captures)?;
                    break V::Fun(Rc::new(Fun::Closure(l.0, captured.into(), Vec::new())));
                }
                Expr::Ctor(_, c, fields) => {
                    let fields = self.evals(frame, fields)?;
                    break ctor(*c, fields);
                }
                Expr::Unreachable => return Err("reached unreachable".into()),
            };
        };
        Ok(Next::Value(value))
    }

    /// The effect runtime's natives, by the library's equations
    /// (`core/Effect.sw`), up to the last call.
    fn effect(&self, op: EffectOp, args: Vec<V>) -> R<Next<'p>> {
        let s = &self.p.shapes;
        let mut args = args.into_iter();
        if matches!(op, EffectOp::FoldIn | EffectOp::FoldForwarding) {
            args.next();
        }
        // The forwards are the runtime's shortcut, not the tree's meaning.
        let forwards = (op == EffectOp::FoldForwarding).then_some(2);
        let mut args = args
            .enumerate()
            .filter(|(i, _)| Some(*i) != forwards)
            .map(|(_, a)| a);
        let mut arg = || args.next().ok_or("too few arguments");
        let fun = |k: EffK| V::Fun(Rc::new(Fun::Eff(k)));
        let value = |v: V| Ok(Next::Value(v));
        match op {
            EffectOp::Bind => {
                let (c, k) = (arg()?, arg()?);
                match c {
                    V::Ctor(t, f) if t == s.done => self.apply_next(k, vec![f[0].clone()]),
                    V::Ctor(t, f) if t == s.call => {
                        let rest = f[1].clone();
                        let rest = fun(EffK::Bind { rest, k });
                        value(ctor(s.call, vec![f[0].clone(), rest]))
                    }
                    other => Err(format!("bind of {other:?}")),
                }
            }
            EffectOp::Fold | EffectOp::FoldLazy | EffectOp::FoldIn | EffectOp::FoldForwarding => {
                let (done, call, c) = (arg()?, arg()?, arg()?);
                match c {
                    V::Ctor(t, f) if t == s.done => self.apply_next(done, vec![f[0].clone()]),
                    V::Ctor(t, f) if t == s.call => {
                        let rest = f[1].clone();
                        let k = fun(EffK::Fold {
                            done,
                            call: call.clone(),
                            rest,
                        });
                        self.apply_next(call, vec![f[0].clone(), k])
                    }
                    other => Err(format!("foldComp of {other:?}")),
                }
            }
            EffectOp::Translate => {
                let (m, c) = (arg()?, arg()?);
                match c {
                    V::Ctor(t, _) if t == s.done => value(c),
                    V::Ctor(t, f) if t == s.call => {
                        let V::Ctor(_, sig) = &m else {
                            return Err("a SigMap that isn't a constructor".into());
                        };
                        let o = f[0].clone();
                        let injected = self.apply(sig[0].clone(), vec![o.clone()])?;
                        let rest = f[1].clone();
                        let rest = fun(EffK::Translate { m, o, rest });
                        value(ctor(s.call, vec![injected, rest]))
                    }
                    other => Err(format!("translate of {other:?}")),
                }
            }
            EffectOp::FoldState | EffectOp::FoldStateComp => {
                let (done, call, c) = (arg()?, arg()?, arg()?);
                let comp = op == EffectOp::FoldStateComp;
                let f = fun(EffK::StateRun {
                    done,
                    call,
                    comp,
                    c,
                });
                value(if comp { ctor(s.done, vec![f]) } else { f })
            }
            EffectOp::RunPure => match arg()? {
                V::Ctor(t, f) if t == s.done => value(f[0].clone()),
                other => Err(format!("runPure of {other:?}")),
            },
        }
    }

    /// A state-passing handler run from `c` with state `s`: a clause's jump
    /// goes on with the rest from its value and state; anything else it
    /// gives is the result.
    fn state_loop(&self, done: &V, call: &V, comp: bool, mut c: V, mut s: V) -> R<Next<'p>> {
        let shapes = &self.p.shapes;
        loop {
            match c {
                V::Ctor(t, f) if t == shapes.done => {
                    let f = self.apply(done.clone(), vec![f[0].clone()])?;
                    return self.apply_next(f, vec![s]);
                }
                V::Ctor(t, f) if t == shapes.call => {
                    let rest = f[1].clone();
                    let k = V::Fun(Rc::new(Fun::Eff(EffK::StateK {
                        done: done.clone(),
                        call: call.clone(),
                        comp,
                        rest: rest.clone(),
                    })));
                    let jump = V::Fun(Rc::new(Fun::Eff(EffK::Jump)));
                    let r = self.apply(call.clone(), vec![f[0].clone(), k, jump, s])?;
                    let V::Fun(g) = &r else {
                        return Ok(Next::Value(r));
                    };
                    let Fun::Eff(EffK::Jumped(y, s2)) = &**g else {
                        return Ok(Next::Value(r));
                    };
                    c = self.apply(rest, vec![y.clone()])?;
                    s = s2.clone();
                }
                other => return Err(format!("a state-passing handler of {other:?}")),
            }
        }
    }

    /// Continuation `k` applied to `y`, up to the last call.
    fn resume(&self, k: &EffK, y: V) -> R<Next<'p>> {
        let value = |v: V| Ok(Next::Value(v));
        let fun = |k: EffK| V::Fun(Rc::new(Fun::Eff(k)));
        match k {
            EffK::Bind { rest, k } => {
                let c = self.apply(rest.clone(), vec![y])?;
                self.effect(EffectOp::Bind, vec![c, k.clone()])
            }
            EffK::Fold { done, call, rest } => {
                let c = self.apply(rest.clone(), vec![y])?;
                self.effect(EffectOp::Fold, vec![done.clone(), call.clone(), c])
            }
            EffK::StateRun {
                done,
                call,
                comp,
                c,
            } => self.state_loop(done, call, *comp, c.clone(), y),
            EffK::StateK {
                done,
                call,
                comp,
                rest,
            } => {
                let c = self.apply(rest.clone(), vec![y])?;
                let f = fun(EffK::StateRun {
                    done: done.clone(),
                    call: call.clone(),
                    comp: *comp,
                    c,
                });
                value(if *comp {
                    ctor(self.p.shapes.done, vec![f])
                } else {
                    f
                })
            }
            EffK::Jump => value(fun(EffK::JumpWith(y))),
            EffK::JumpWith(v) => value(fun(EffK::Jumped(v.clone(), y))),
            EffK::Jumped(..) => Err("applied a jump".into()),
            EffK::Delayed { around, rest } => value(around.resume(rest, y)),
            EffK::Run { k } => match self.apply(k.clone(), vec![y])? {
                V::Delay(d) => value(self.run_delay(&d)?),
                other => Err(format!("ran {other:?} as a Delay")),
            },
            EffK::Translate { m, o, rest } => {
                let V::Ctor(_, sig) = m else {
                    return Err("a SigMap that isn't a constructor".into());
                };
                let reply = self.apply(sig[1].clone(), vec![o.clone(), y])?;
                let c = self.apply(rest.clone(), vec![reply])?;
                self.effect(EffectOp::Translate, vec![m.clone(), c])
            }
        }
    }

    /// Primitive `op`, up to its last call.
    fn prim(&self, op: PrimOp, args: Vec<V>) -> R<Next<'p>> {
        match op {
            PrimOp::Effect(op) => self.effect(op, args),
            op => self.native(op, args).map(Next::Value),
        }
    }

    fn native(&self, op: PrimOp, args: Vec<V>) -> R<V> {
        let nat = |v: &V| match v {
            V::Nat(n) => Ok(n.clone()),
            other => Err(format!("{op:?}: expected a Nat, got {other:?}")),
        };
        let int = |v: &V| match v {
            V::Int(n) => Ok(n.clone()),
            other => Err(format!("{op:?}: expected an Int, got {other:?}")),
        };
        let text = |v: &V| match v {
            V::Text(t) => Ok(t.clone()),
            other => Err(format!("{op:?}: expected a Text, got {other:?}")),
        };
        let chr = |v: &V| match v {
            V::Ctor(0, f) => match &f[0] {
                V::Nat(n) => u32::try_from(n)
                    .ok()
                    .and_then(char::from_u32)
                    .ok_or_else(|| "bad char".to_string()),
                _ => Err("bad char".into()),
            },
            _ => Err("expected a Char".into()),
        };
        let int_nat = |n: BigInt| n.to_biguint().expect("not negative");
        Ok(match op {
            PrimOp::Nat(n) => {
                let a = nat(&args[0])?;
                match n {
                    Native::Add => V::Nat(a + nat(&args[1])?),
                    Native::Sub => {
                        let b = nat(&args[1])?;
                        V::Nat(if a >= b { a - b } else { BigUint::ZERO })
                    }
                    Native::Mul => V::Nat(a * nat(&args[1])?),
                    Native::Leq => boolean(a <= nat(&args[1])?),
                    Native::EqNat => boolean(a == nat(&args[1])?),
                    Native::DivFuel => {
                        let (n, d) = (nat(&args[1])?, nat(&args[2])?);
                        if d == BigUint::ZERO {
                            V::Nat(BigUint::ZERO)
                        } else {
                            V::Nat((n / d).min(a))
                        }
                    }
                }
            }
            PrimOp::NegSucc => V::Int(-BigInt::from(nat(&args[0])?) - 1),
            PrimOp::IntEqual => boolean(int(&args[0])? == int(&args[1])?),
            PrimOp::TextEqual => boolean(text(&args[0])? == text(&args[1])?),
            PrimOp::Int(i) => {
                use IntNative::*;
                // Every division is total: by 0, the quotient is 0 and the
                // remainder the dividend.
                let trunc = |a: &BigInt, d: &BigInt| {
                    if d.sign() == Sign::NoSign {
                        (BigInt::ZERO, a.clone())
                    } else {
                        (a / d, a % d)
                    }
                };
                let euclid = |a: &BigInt, d: &BigInt| {
                    let (q, r) = trunc(a, d);
                    if r.sign() == Sign::Minus && d.sign() != Sign::NoSign {
                        if d.sign() == Sign::Plus {
                            (q - 1, r + d)
                        } else {
                            (q + 1, r - d)
                        }
                    } else {
                        (q, r)
                    }
                };
                let floor = |a: &BigInt, d: &BigInt| {
                    let (q, r) = trunc(a, d);
                    if d.sign() != Sign::NoSign
                        && r.sign() != Sign::NoSign
                        && (r.sign() == Sign::Minus) != (d.sign() == Sign::Minus)
                    {
                        (q - 1, r + d)
                    } else {
                        (q, r)
                    }
                };
                match i {
                    NatToInt => V::Int(BigInt::from(nat(&args[0])?)),
                    TextToInt => {
                        let t = text(&args[0])?;
                        let digits = t.strip_prefix('-').unwrap_or(&t);
                        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                            none()
                        } else {
                            let n: BigInt = digits.parse().expect("digits");
                            some(V::Int(if digits.len() == t.len() { n } else { -n }))
                        }
                    }
                    _ => {
                        let a = int(&args[0])?;
                        match i {
                            IntNeg => V::Int(-a),
                            IntAdd => V::Int(a + int(&args[1])?),
                            IntSub => V::Int(a - int(&args[1])?),
                            IntMul => V::Int(a * int(&args[1])?),
                            IntDiv => V::Int(euclid(&a, &int(&args[1])?).0),
                            IntMod => V::Int(euclid(&a, &int(&args[1])?).1),
                            IntTDiv => V::Int(trunc(&a, &int(&args[1])?).0),
                            IntTMod => V::Int(trunc(&a, &int(&args[1])?).1),
                            IntFDiv => V::Int(floor(&a, &int(&args[1])?).0),
                            IntFMod => V::Int(floor(&a, &int(&args[1])?).1),
                            IntModNat => {
                                let d = BigInt::from(nat(&args[1])?);
                                let r = euclid(&a, &d).1;
                                V::Nat(r.to_biguint().unwrap_or_default())
                            }
                            DecEqInt => decision(a == int(&args[1])?),
                            IntLeq => boolean(a <= int(&args[1])?),
                            IntLess => boolean(a < int(&args[1])?),
                            IntCompare => ctor((a.cmp(&int(&args[1])?) as i8 + 1) as u32, vec![]),
                            IntNatAbs => V::Nat(a.magnitude().clone()),
                            IntAbs => V::Int(BigInt::from(a.magnitude().clone())),
                            IntToNat => V::Nat(if a.sign() == Sign::Minus {
                                BigUint::ZERO
                            } else {
                                int_nat(a)
                            }),
                            IntToNatChecked => {
                                if a.sign() == Sign::Minus {
                                    none()
                                } else {
                                    some(V::Nat(int_nat(a)))
                                }
                            }
                            IntSign => V::Int(BigInt::from(match a.sign() {
                                Sign::Minus => -1,
                                Sign::NoSign => 0,
                                Sign::Plus => 1,
                            })),
                            IntToText => V::Text(a.to_string().into()),
                            NatToInt | TextToInt => unreachable!(),
                        }
                    }
                }
            }
            PrimOp::Text(t) => {
                use TextNative::*;
                match t {
                    TextToList => chars(&text(&args[0])?),
                    TextFromList => {
                        let mut out = String::new();
                        let mut l = args[0].clone();
                        while let V::Ctor(1, cell) = l {
                            out.push(chr(&cell[0])?);
                            l = cell[1].clone();
                        }
                        V::Text(out.into())
                    }
                    TextAppend => V::Text(format!("{}{}", text(&args[0])?, text(&args[1])?).into()),
                    TextLength => V::Nat(BigUint::from(text(&args[0])?.chars().count())),
                    TextIsEmpty => boolean(text(&args[0])?.is_empty()),
                    DecEqText => decision(text(&args[0])? == text(&args[1])?),
                    TextCompare => {
                        let (a, b) = (text(&args[0])?, text(&args[1])?);
                        ctor((a.chars().cmp(b.chars()) as i8 + 1) as u32, vec![])
                    }
                    TextUncons => {
                        let t = text(&args[0])?;
                        let mut it = t.chars();
                        match it.next() {
                            None => none(),
                            Some(c) => {
                                some(ctor(0, vec![char_value(c), V::Text(it.as_str().into())]))
                            }
                        }
                    }
                    // `Text.fold text initial f`.
                    TextFold => {
                        let t = text(&args[0])?;
                        let mut acc = args[1].clone();
                        for c in t.chars().rev() {
                            acc = self.apply(args[2].clone(), vec![char_value(c), acc])?;
                        }
                        acc
                    }
                    TextTrim => {
                        let space = char::is_whitespace;
                        V::Text(text(&args[0])?.trim_matches(space).into())
                    }
                    TextTake | TextDrop => {
                        let n = usize::try_from(&nat(&args[1])?).unwrap_or(usize::MAX);
                        let whole = text(&args[0])?;
                        let (taken, dropped): (String, String) = {
                            let mut it = whole.chars();
                            let taken = it.by_ref().take(n).collect();
                            (taken, it.collect())
                        };
                        V::Text(if t == TextTake { taken } else { dropped }.into())
                    }
                    TextRepeat => {
                        let n = usize::try_from(&nat(&args[1])?).unwrap_or(usize::MAX);
                        V::Text(text(&args[0])?.repeat(n).into())
                    }
                    TextContains => boolean(text(&args[0])?.contains(&*text(&args[1])?)),
                    TextSplit => {
                        let s = chr(&args[1])?;
                        let t = text(&args[0])?;
                        list(t.split(s).map(|p| V::Text(p.into())).collect())
                    }
                    TextJoin | TextJoinWith => {
                        let s = if t == TextJoin {
                            chr(&args[1])?.to_string()
                        } else {
                            text(&args[1])?.to_string()
                        };
                        let mut parts = Vec::new();
                        let mut l = args[0].clone();
                        while let V::Ctor(1, cell) = l {
                            parts.push(text(&cell[0])?.to_string());
                            l = cell[1].clone();
                        }
                        V::Text(parts.join(&s).into())
                    }
                    NatToText => V::Text(nat(&args[0])?.to_string().into()),
                    TextToNat => {
                        let t = text(&args[0])?;
                        if t.is_empty() || !t.bytes().all(|b| b.is_ascii_digit()) {
                            none()
                        } else {
                            some(V::Nat(t.parse().expect("digits")))
                        }
                    }
                    TextGet | TextGetOr | TextGetLt => {
                        let i = usize::try_from(&nat(&args[1])?).unwrap_or(usize::MAX);
                        match (text(&args[0])?.chars().nth(i), t) {
                            (Some(c), TextGet) => some(char_value(c)),
                            (Some(c), _) => char_value(c),
                            (None, TextGet) => none(),
                            (None, TextGetOr) => args[2].clone(),
                            (None, _) => return Err("`Text.getLt` out of range".into()),
                        }
                    }
                    TextSlice => {
                        let n = |v: &V| {
                            Ok::<_, String>(usize::try_from(&nat(v)?).unwrap_or(usize::MAX))
                        };
                        let (from, to) = (n(&args[1])?, n(&args[2])?);
                        let piece: String = text(&args[0])?
                            .chars()
                            .skip(from)
                            .take(to.saturating_sub(from))
                            .collect();
                        V::Text(piece.into())
                    }
                }
            }
            PrimOp::Delay(p) => delay::build(p, &args)?,
            PrimOp::Tick => {
                self.tick()?;
                ctor(self.p.shapes.unit, vec![])
            }
            PrimOp::DirectEntry => {
                let entry = direct_entry(&args)?;
                if matches!(entry, V::Ctor(ENTRY, _)) {
                    self.entries.set(self.entries.get() + 1);
                }
                entry
            }
            PrimOp::Effect(_) => unreachable!("run by `prim`"),
            PrimOp::Hole(op) => hole(op, &args)?,
            PrimOp::Array(a) => array(op, a, &args)?,
            // On the bits, written apart from the runtime's (which works on
            // `f64`s): the model's definitions (std/Float/Float.sw), with
            // `f64` only for the rounding operations.
            PrimOp::Float(f) => {
                const SIGN: u64 = 1 << 63;
                const NAN: u64 = 0x7FF8_0000_0000_0000;
                let bits = |v: &V| match v {
                    V::Float(b) => Ok(*b),
                    _ => Err("expected a Float".to_string()),
                };
                let canonical = |x: f64| if x.is_nan() { NAN } else { x.to_bits() };
                let a = bits(&args[0]);
                match f {
                    FloatPrim::Add => V::Float(canonical(
                        f64::from_bits(a?) + f64::from_bits(bits(&args[1])?),
                    )),
                    FloatPrim::Sub => V::Float(canonical(
                        f64::from_bits(a?) - f64::from_bits(bits(&args[1])?),
                    )),
                    FloatPrim::Neg => V::Float(match a? {
                        NAN => NAN,
                        b => b ^ SIGN,
                    }),
                    FloatPrim::Abs => V::Float(a? & !SIGN),
                    FloatPrim::IsNaN => boolean(a? == NAN),
                    FloatPrim::DecEq => decision(a? == bits(&args[1])?),
                    FloatPrim::IeeeEq => {
                        let (x, y) = (a?, bits(&args[1])?);
                        boolean(x != NAN && (x == y || (x | y) & !SIGN == 0))
                    }
                    FloatPrim::Mul | FloatPrim::Div | FloatPrim::Rem => {
                        use stitchwort_core::float::FloatNative;
                        let native = match f {
                            FloatPrim::Mul => FloatNative::Mul,
                            FloatPrim::Div => FloatNative::Div,
                            _ => FloatNative::Rem,
                        };
                        V::Float(native.on_pair(a?, bits(&args[1])?))
                    }
                    FloatPrim::Floor
                    | FloatPrim::Ceil
                    | FloatPrim::Trunc
                    | FloatPrim::Round
                    | FloatPrim::Sqrt => {
                        use stitchwort_core::float::FloatNative;
                        let native = match f {
                            FloatPrim::Floor => FloatNative::Floor,
                            FloatPrim::Ceil => FloatNative::Ceil,
                            FloatPrim::Trunc => FloatNative::Trunc,
                            FloatPrim::Round => FloatNative::Round,
                            _ => FloatNative::Sqrt,
                        };
                        V::Float(native.on_bits(a?))
                    }
                    FloatPrim::OfInt => V::Float(canonical(stitchwort_core::float::int_to_f64(
                        &int(&args[0])?,
                    ))),
                    FloatPrim::OfNat => V::Float(canonical(stitchwort_core::float::nat_to_f64(
                        &nat(&args[0])?,
                    ))),
                    FloatPrim::ToText => {
                        V::Text(stitchwort_core::float::js_to_string(f64::from_bits(a?)).into())
                    }
                    FloatPrim::IsFinite => boolean(stitchwort_core::float::is_finite(a?)),
                    FloatPrim::IeeeLt => boolean(stitchwort_core::float::ieee_less(
                        a?,
                        bits(&args[1])?,
                        false,
                    )),
                    FloatPrim::IeeeLe => {
                        boolean(stitchwort_core::float::ieee_less(a?, bits(&args[1])?, true))
                    }
                    FloatPrim::ToInt => match stitchwort_core::float::to_int(a?) {
                        Some(n) => some(V::Int(n)),
                        None => none(),
                    },
                    FloatPrim::Compare => ctor(
                        (stitchwort_core::float::total_order(a?, bits(&args[1])?) as i8 + 1) as u32,
                        vec![],
                    ),
                    FloatPrim::Leq => {
                        boolean(stitchwort_core::float::total_order(a?, bits(&args[1])?).is_le())
                    }
                    FloatPrim::Less => {
                        boolean(stitchwort_core::float::total_order(a?, bits(&args[1])?).is_lt())
                    }
                    FloatPrim::FromBits => V::Float(
                        u64::try_from(nat(&args[0])?).map_err(|_| "bits beyond 64".to_string())?,
                    ),
                    FloatPrim::Bits => V::Nat(BigUint::from(a?)),
                }
            }
            PrimOp::Bytes(b) => bytes::native(b, &args)?,
        })
    }
}

/// `directEntry g index table`: `Entry` of the direct twin of `g`'s code,
/// with what `g` captured applied, or `NoEntry` if `index` lists none.
/// `index` is hexadecimal: eight digits for where its part for functions
/// starts, then four for each lambda, then four for each function: the
/// twin's place in `table`, or `----`.
fn direct_entry(args: &[V]) -> R<V> {
    let (V::Fun(g), V::Text(index), V::Ctor(_, table)) = (&args[0], &args[1], &args[2]) else {
        return Err(format!("directEntry of {args:?}"));
    };
    let number = |from: usize, digits: usize| {
        let text = index.get(from..from + digits)?;
        usize::from_str_radix(text, 16).ok()
    };
    // An empty index lists nothing.
    let functions = number(0, 8).unwrap_or(8);
    let (place, captured) = match &**g {
        Fun::Closure(l, captured, args) if args.is_empty() => {
            let at = 8 + *l as usize * 4;
            (
                if at < functions { number(at, 4) } else { None },
                &captured[..],
            )
        }
        Fun::Pap(g, args) if args.is_empty() => (number(functions + g.0 as usize * 4, 4), &[][..]),
        _ => (None, &[][..]),
    };
    let Some(place) = place else {
        return Ok(ctor(NO_ENTRY, vec![]));
    };
    let twin = match (&table[place], captured) {
        (twin, []) => twin.clone(),
        (V::Fun(f), captured) => match &**f {
            Fun::Pap(g, args) if args.is_empty() => {
                V::Fun(Rc::new(Fun::Pap(*g, captured.to_vec())))
            }
            other => return Err(format!("a twin that is {other:?}")),
        },
        (other, _) => return Err(format!("a twin that is {other:?}")),
    };
    Ok(ctor(ENTRY, vec![twin]))
}

/// The hole operations of a loop that links the cells of its result
/// (`stitchwort_rt::trmc`).
fn hole(op: HoleOp, args: &[V]) -> R<V> {
    match op {
        HoleOp::New => Ok(V::Ctor(0, Rc::from([V::Erased]))),
        HoleOp::Take => match &args[0] {
            V::Ctor(_, cell) => Ok(cell[0].clone()),
            other => Err(format!("HoleTake of {other:?}")),
        },
        HoleOp::Fill => {
            let (V::Ctor(_, cell), V::Nat(i)) = (&args[0], &args[1]) else {
                return Err(format!("HoleFill of {:?}", args[0]));
            };
            let i = usize::try_from(i).map_err(|_| "a hole index".to_string())?;
            fill(cell, i, args[2].clone());
            Ok(V::Erased)
        }
    }
}

/// Puts `value` in field `i` of a cell whose field is a hole.
#[allow(unsafe_code)]
fn fill(cell: &Rc<[V]>, i: usize, value: V) {
    assert!(i < cell.len());
    let hole = Rc::as_ptr(cell).cast::<V>().cast_mut().wrapping_add(i);
    // SAFETY: as `stitchwort_rt`'s `prims::fill`: the cell is reachable only
    // from the loop that made it, which is the only code running, and the
    // field holds `Erased`, which owns nothing.
    unsafe { std::ptr::write(hole, value) }
}

/// The array natives, by their meaning (docs/proposals/arrays.md §4.1): an
/// index past the end reads as `None` / the default and leaves a `set` alone.
fn array(op: PrimOp, a: ArrayNative, args: &[V]) -> R<V> {
    let items = |v: &V| match v {
        V::Array(items) => Ok(items.clone()),
        other => Err(format!("{op:?}: expected an Array, got {other:?}")),
    };
    // An index too big for a `usize` is past the end of any array.
    let index = |v: &V| match v {
        V::Nat(n) => Ok(usize::try_from(n).unwrap_or(usize::MAX)),
        other => Err(format!("{op:?}: expected a Nat, got {other:?}")),
    };
    Ok(match a {
        ArrayNative::FromList => {
            let mut out = Vec::new();
            let mut l = args[0].clone();
            while let V::Ctor(1, cell) = l {
                out.push(cell[0].clone());
                l = cell[1].clone();
            }
            V::Array(Rc::new(out))
        }
        ArrayNative::ToList => list(items(&args[0])?.to_vec()),
        ArrayNative::Size => V::Nat(items(&args[0])?.len().into()),
        ArrayNative::Get => match items(&args[0])?.get(index(&args[1])?) {
            Some(x) => some(x.clone()),
            None => none(),
        },
        ArrayNative::GetOr => match items(&args[0])?.get(index(&args[1])?) {
            Some(x) => x.clone(),
            None => args[2].clone(),
        },
        ArrayNative::GetLt => items(&args[0])?
            .get(index(&args[1])?)
            .cloned()
            .ok_or("`Array.getLt` out of range")?,
        ArrayNative::Replicate => {
            let count = index(&args[0])?;
            if count > 1 << 24 {
                return Err("unsupported: a huge `Array.replicate`".into());
            }
            V::Array(Rc::new(vec![args[1].clone(); count]))
        }
        ArrayNative::Inside => boolean(index(&args[1])? < items(&args[0])?.len()),
        ArrayNative::Copy => V::Array(Rc::new((*items(&args[0])?).clone())),
        ArrayNative::Set => {
            let mut out = (*items(&args[0])?).clone();
            if let Some(slot) = out.get_mut(index(&args[1])?) {
                *slot = args[2].clone();
            }
            V::Array(Rc::new(out))
        }
        ArrayNative::Push => {
            let mut out = (*items(&args[0])?).clone();
            out.push(args[1].clone());
            V::Array(Rc::new(out))
        }
        ArrayNative::Pop => {
            let mut out = (*items(&args[0])?).clone();
            match out.pop() {
                Some(last) => some(ctor(0, vec![V::Array(Rc::new(out)), last])),
                None => none(),
            }
        }
    })
}
