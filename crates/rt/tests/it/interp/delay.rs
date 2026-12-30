//! Partial code on the tree walker: what a `Delay` computes, by the
//! stepping equations of docs/proposals/partial.md §7.4 (transcribed in
//! `crates/partial-model/src/reference.rs`), with their `Later`s left out.
//!
//! A tick is where the runner may stop and go on afterwards. It changes
//! neither the result nor the operations performed, so here a `Delay` runs
//! straight to a computation: `Done v` when it finishes, or `Call o rest` at
//! an operation, as total code gives. Ticks are only counted, so that a
//! computation that never ends is given up ([`MAX_TICKS`]).
//!
//! With `run d` for that computation, and `resume c` for a `Delay` that runs
//! as computation `c`:
//!
//! ```text
//! run (now v)            = Done v
//! run (lift c)           = c
//! run (mapSig m d)       = translate m (run d)
//! run (bindD d k)        = case run d
//!   Done v              => run (k v)
//!   Call o r            => Call o (y => run (bindD (resume (r y)) k))
//! run (pfix f x)         = run (tie f (f x))
//! run (tie f d)          = case run d
//!   Done v              => Done v
//!   Call (R o) r        => Call o (y => run (tie f (resume (r y))))
//!   Call (L (Recur y)) r => run (bindD (pfix f y) (v => tie f (resume (r v))))    -- one tick
//! run (foldD done call d) = case run d
//!   Done v              => run (done v)
//!   Call o r            => run (call o (y => foldD done call (resume (r y))))
//! ```

use std::rc::Rc;

use stitchwort_core::partial::Primitive;

use super::{EffK, Fun, Interp, R, V, ctor};
use stitchwort_rt::effect::EffectOp;

/// The most ticks (recursive calls of partial code) one test may take. Far
/// more than any test needs, and reached in seconds.
pub const MAX_TICKS: usize = 1_000_000;

/// A partial computation. Building one runs nothing.
#[derive(Clone, Debug)]
pub enum Delay {
    Now(V),
    Lift(V),
    Bind(Rc<Delay>, V),
    /// `mapSig m d`.
    Map(V, Rc<Delay>),
    Pfix(V, V),
    Fold {
        done: V,
        call: V,
        of: Rc<Delay>,
    },
    /// The body of a `pfix f x`, whose requests `f` answers.
    Tie(V, Rc<Delay>),
    /// `resume (rest y)`, where `rest y` hasn't been called yet.
    Resume {
        rest: V,
        y: V,
    },
}

/// What was round a computation that stopped at an operation, to go round
/// its rest.
#[derive(Clone, Debug)]
pub enum Around {
    Bind(V),
    Tie(V),
    Fold { done: V, call: V },
}

impl Around {
    fn put(self, d: Delay) -> Delay {
        let d = Rc::new(d);
        match self {
            Around::Bind(k) => Delay::Bind(d, k),
            Around::Tie(f) => Delay::Tie(f, d),
            Around::Fold { done, call } => Delay::Fold { done, call, of: d },
        }
    }

    /// `y => ` this, round `resume (rest y)`: a `Delay`.
    fn then(self, rest: V) -> V {
        V::Fun(Rc::new(Fun::Eff(EffK::Delayed { around: self, rest })))
    }

    pub fn resume(&self, rest: &V, y: V) -> V {
        let rest = rest.clone();
        V::Delay(Rc::new(self.clone().put(Delay::Resume { rest, y })))
    }
}

fn delay(v: &V) -> R<Rc<Delay>> {
    match v {
        V::Delay(d) => Ok(d.clone()),
        other => Err(format!("expected a Delay, got {other:?}")),
    }
}

/// One of `Delay`'s constants, applied to its runtime arguments.
pub fn build(p: Primitive, args: &[V]) -> R<V> {
    let a = |i: usize| args[i].clone();
    Ok(V::Delay(Rc::new(match p {
        // The type.
        Primitive::Delay => return Ok(V::Erased),
        Primitive::Now => Delay::Now(a(0)),
        Primitive::Lift => Delay::Lift(a(0)),
        Primitive::BindD => Delay::Bind(delay(&args[0])?, a(1)),
        Primitive::MapSig => Delay::Map(a(0), delay(&args[1])?),
        Primitive::Pfix => Delay::Pfix(a(0), a(1)),
        Primitive::FoldD => Delay::Fold {
            done: a(0),
            call: a(1),
            of: delay(&args[2])?,
        },
    })))
}

impl Interp<'_> {
    /// One recursive call of partial code: given up past [`MAX_TICKS`].
    pub fn tick(&self) -> R<()> {
        let ticks = self.ticks.get() + 1;
        if ticks > MAX_TICKS {
            return Err(format!(
                "unsupported: a partial computation still running after {MAX_TICKS} recursive calls"
            ));
        }
        self.ticks.set(ticks);
        Ok(())
    }

    /// The computation that `d` runs as: `Done v`, or `Call o rest`.
    // Depth: `deeper` bounds the nesting, with that of `eval`.
    pub fn run_delay(&self, d: &Rc<Delay>) -> R<V> {
        self.deeper(|| self.run_delay_inner(d))
    }

    /// The equations above. A `run` in tail position goes round the loop.
    // Depth: it calls itself only through `run_delay`, which is bounded.
    fn run_delay_inner(&self, d: &Rc<Delay>) -> R<V> {
        let s = &self.p.shapes;
        // `y => run (around (resume (rest y)))`.
        let run_then = |around: Around, rest: V| {
            V::Fun(Rc::new(Fun::Eff(EffK::Run {
                k: around.then(rest),
            })))
        };
        let mut d = d.clone();
        loop {
            d = match &*d {
                Delay::Now(v) => return Ok(ctor(s.done, vec![v.clone()])),
                Delay::Lift(c) => return Ok(c.clone()),
                Delay::Resume { rest, y } => return self.apply(rest.clone(), vec![y.clone()]),
                Delay::Map(m, of) => {
                    let c = self.run_delay(of)?;
                    return self.finish(self.effect(EffectOp::Translate, vec![m.clone(), c])?);
                }
                Delay::Pfix(f, x) => {
                    let body = self.apply(f.clone(), vec![x.clone()])?;
                    Rc::new(Delay::Tie(f.clone(), delay(&body)?))
                }
                Delay::Bind(of, k) => match self.reached(of)? {
                    Reached::Done(v) => delay(&self.apply(k.clone(), vec![v])?)?,
                    Reached::Call(o, rest) => {
                        let rest = run_then(Around::Bind(k.clone()), rest);
                        return Ok(ctor(s.call, vec![o, rest]));
                    }
                },
                Delay::Fold { done, call, of } => match self.reached(of)? {
                    Reached::Done(v) => delay(&self.apply(done.clone(), vec![v])?)?,
                    Reached::Call(o, rest) => {
                        let (done, call) = (done.clone(), call.clone());
                        let k = Around::Fold {
                            done,
                            call: call.clone(),
                        }
                        .then(rest);
                        delay(&self.apply(call, vec![o, k])?)?
                    }
                },
                Delay::Tie(f, of) => match self.reached(of)? {
                    Reached::Done(v) => return Ok(ctor(s.done, vec![v])),
                    Reached::Call(V::Ctor(t, o), rest) if t == s.right => {
                        let rest = run_then(Around::Tie(f.clone()), rest);
                        return Ok(ctor(s.call, vec![o[0].clone(), rest]));
                    }
                    Reached::Call(V::Ctor(t, o), rest) if t == s.left => {
                        self.tick()?;
                        let V::Ctor(_, request) = &o[0] else {
                            return Err(format!("a recursion request that is {:?}", o[0]));
                        };
                        let callee = Delay::Pfix(f.clone(), request[0].clone());
                        // With nothing left to do after the call, `bindD d
                        // now` is `d`: a loop then doesn't nest.
                        let tail = matches!(&rest, V::Fun(r) if matches!(**r, Fun::DoneK));
                        Rc::new(if tail {
                            callee
                        } else {
                            Delay::Bind(Rc::new(callee), Around::Tie(f.clone()).then(rest))
                        })
                    }
                    Reached::Call(o, _) => {
                        return Err(format!("an operation outside `Plus`: {o:?}"));
                    }
                },
            };
        }
    }

    /// `run d`, taken apart.
    // Depth: through `run_delay`, which is bounded.
    fn reached(&self, d: &Rc<Delay>) -> R<Reached> {
        let s = &self.p.shapes;
        match self.run_delay(d)? {
            V::Ctor(t, f) if t == s.done => Ok(Reached::Done(f[0].clone())),
            V::Ctor(t, f) if t == s.call => Ok(Reached::Call(f[0].clone(), f[1].clone())),
            other => Err(format!("a `Delay` that ran as {other:?}")),
        }
    }
}

enum Reached {
    Done(V),
    Call(V, V),
}
