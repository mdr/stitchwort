//! Rows whose operations never resume, and state handlers at them
//! (docs/proposals/open-row-handlers.md §2.1; SW-7580).
//!
//! An operation is *final* if its answer has a type without values
//! (`Fail.stop: Text → {Fail} Empty`): there is nothing to resume it with.
//! At a *failure row*, one all of whose operations are final, a computation
//! is as good as a value: its result, or the first operation it performs,
//! after which nothing runs. What counts is each operation's answer type,
//! computed by the kernel, never the ability's name.
//!
//! So a state-passing handler at a failure row, given its first state where
//! it is made,
//!
//! ```text
//! bind (foldComp done call c) (go => go s)      : Comp op res R
//! ```
//!
//! is a function of the state that gives a computation, and runs as the
//! loop of a handler at the empty row whose result is that computation. An
//! operation of the other abilities is one more clause that never resumes,
//! with itself as the result ([`crate::fusion`], `fuse_final`). The state
//! at that point is dropped, as it is by the tree: the operation leaves the
//! handler.
//!
//! **Only given its state at once.** The fold alone performs an operation of
//! the outer row as soon as `c` does, before the function of the state
//! exists; the loop performs it once the state is given. With anything in
//! between, an operation there would come first. So the fold must be bound
//! and its result applied straight away, to a state that computes nothing
//! that could stop the run in its own way ([`FinalRows::plain`]): the tree
//! would never have computed that state had `c` failed first.
//!
//! A row is known here from its type, so a row variable isn't one: a
//! function for any row is copied for failure rows, as it is for the empty
//! one, where that brings such a handler into view
//! ([`crate::specialise`]).

use std::rc::Rc;

use stitchwort_core::budget::Result;
use stitchwort_core::globals::State;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::Icit;
use stitchwort_core::value::{apply, eval, force};
use stitchwort_core::{DataId, DefId, Ev, ProofMark, Term, Value};

use crate::erasure::def_shape;
use crate::fusion::{applied_first, spine_icit, strip};

/// How many definitions a state may go through before it counts as one that
/// computes something ([`FinalRows::plain`]).
const PLAIN_DEPTH: usize = 4;

/// What recognising failure rows needs to know about the core.
pub struct FinalRows {
    /// `Effects` and the index of its `Ops`.
    row: DataId,
    ops: usize,
    plus: DataId,
    void: DataId,
    comp: DataId,
    fold: DefId,
    pub(crate) bind: DefId,
}

/// A state handler's fold at a failure row, given its state at once.
pub struct FinalSite<'t> {
    /// `foldComp`'s arguments.
    pub fold: Vec<&'t Term>,
    /// The state, under the binder of `bind`'s continuation.
    pub state: &'t Term,
    /// What is done with the handler's result: the continuation's body
    /// with the applied fold as its variable 0. `None` if nothing is.
    pub rest: Option<Term>,
}

impl FinalRows {
    pub fn new(g: &Ev) -> Option<FinalRows> {
        let r = &g.env.registry();
        let row = r.loaded_data(Builtin::Row)?;
        let ops = g.data(row).ctors().iter().position(|c| &*c.name == "Ops")?;
        let bind = r.loaded_def(Builtin::Bind)?;
        if def_shape(g, bind, false).ok()?.mask().len() != 6 {
            return None;
        }
        Some(FinalRows {
            row,
            ops,
            plus: r.loaded_data(Builtin::Plus)?,
            void: r.loaded_data(Builtin::Void)?,
            comp: r.loaded_data(Builtin::Comp)?,
            fold: r.loaded_def(Builtin::FoldComp)?,
            bind,
        })
    }

    /// The type of rows, `Effects`.
    pub fn data(&self) -> DataId {
        self.row
    }

    /// The index of `Effects`' `Ops`.
    pub(crate) fn ops(&self) -> usize {
        self.ops
    }

    /// The row that stands for every failure row in a copy made for them:
    /// `Ops Void (o => Void)`. A row is a type, which nothing at run time
    /// reads, so only that it is a failure row matters.
    pub fn canonical(&self) -> Term {
        let void = Rc::new(Term::Data(self.void, Vec::new()));
        let res = Term::Lam("o".into(), Icit::Explicit, void.clone(), ProofMark::Unknown);
        Term::Ctor(self.row, self.ops, vec![void, Rc::new(res)])
    }

    /// The operations and answers of `row`, if it is written `Ops op res`.
    pub fn fields<'t>(&self, row: &'t Term) -> Option<[&'t Rc<Term>; 2]> {
        match strip(row) {
            Term::Ctor(d, c, fields) if *d == self.row && *c == self.ops => match &fields[..] {
                [op, res] => Some([op, res]),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether `row` is a failure row.
    pub fn is_final(&self, g: &Ev, row: &Term) -> Result<bool> {
        match self.fields(row) {
            Some([op, res]) => self.all_final(g, op, res),
            None => Ok(false),
        }
    }

    /// Whether every operation of type `op` has, by `res`, an answer type
    /// without values. Both are terms in any scope: a variable of it stands
    /// for itself, so what depends on one isn't known to be empty.
    ///
    /// "Without values" is read as "a fully declared data type with no
    /// constructors" (`Empty`, `Void`, `NoOp`). That holds while every
    /// type the runtime gives values of its own (`Array`, `Float`) is
    /// declared with a constructor. A type declared with none whose values
    /// were made natively would be taken as empty here, and an operation
    /// answering it would have its continuation dropped without a word: so
    /// such a type must not be added without a test for it here.
    fn all_final(&self, g: &Ev, op: &Term, res: &Term) -> Result<bool> {
        let scope = free(op).max(free(res));
        let env: Vec<Value> = (0..scope).map(Value::var).collect();
        let (op, res) = (eval(g, &env, op)?, eval(g, &env, res)?);
        // Each part of the row with how its operations are wrapped, `L`s
        // and `R`s from the inside out.
        let mut parts: Vec<(Value, Vec<usize>)> = vec![(op, Vec::new())];
        while let Some((op, wraps)) = parts.pop() {
            let Value::Data(d, params) = force(g, op)? else {
                return Ok(false);
            };
            if d == self.plus && params.len() == 2 {
                for side in [0, 1] {
                    let mut wraps = wraps.clone();
                    wraps.insert(0, side);
                    parts.push((params[side].clone(), wraps));
                }
                continue;
            }
            let data = g.data(d);
            if data.state() != State::Final {
                return Ok(false);
            }
            for (c, ctor) in data.ctors().iter().enumerate() {
                let fields: Vec<Value> = (0..ctor.fields.len())
                    .map(|i| Value::var(scope + i))
                    .collect();
                let mut o = Value::Ctor(d, c, fields.into());
                for side in &wraps {
                    o = Value::Ctor(self.plus, *side, vec![o].into());
                }
                let answer = force(g, apply(g, res.clone(), o)?)?;
                let Value::Data(answer, _) = answer else {
                    return Ok(false);
                };
                let answer = g.data(answer);
                if answer.state() != State::Final || !answer.ctors().is_empty() {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `bind`'s arguments `args`, if they are a state handler's fold at a
    /// failure row and a continuation that gives it its state first (see
    /// the module).
    pub fn site<'t>(&self, g: &Ev, args: &[&'t Term]) -> Result<Option<FinalSite<'t>>> {
        let [_, _, _, _, c, next] = args else {
            return Ok(None);
        };
        let Some((Term::Def(id), fold)) = spine_icit(c) else {
            return Ok(None);
        };
        if *id != self.fold || fold.len() != 7 {
            return Ok(None);
        }
        let Term::Data(d, params) = strip(fold[3].0) else {
            return Ok(None);
        };
        if *d != self.comp || params.len() != 3 || !matches!(strip(&params[2]), Term::Pi(..)) {
            return Ok(None);
        }
        let (state, rest) = match applied_first(next) {
            Some(state) => (state, None),
            None => match strip(next) {
                Term::Lam(_, _, body, _) => match self.first(body) {
                    Some((state, rest)) => (state, Some(rest)),
                    None => return Ok(None),
                },
                _ => return Ok(None),
            },
        };
        if !self.plain(g, state, 0) || !self.all_final(g, &params[0], &params[1])? {
            return Ok(None);
        }
        Ok(Some(FinalSite {
            fold: fold.into_iter().map(|(a, _)| a).collect(),
            state,
            rest,
        }))
    }

    /// `bind (go s) next`, or that as the first computation of another
    /// `bind`, where `go` is variable 0 and is used nowhere else: `s`, and
    /// the whole with `go s` replaced by variable 0.
    fn first<'t>(&self, body: &'t Term) -> Option<(&'t Term, Term)> {
        let (Term::Def(id), args) = spine_icit(body)? else {
            return None;
        };
        let [types @ .., (c, _), (next, _)] = &args[..] else {
            return None;
        };
        if *id != self.bind || types.len() != 4 || next.mentions(0) {
            return None;
        }
        let (state, c) = match strip(c) {
            Term::App(go, s, _) if matches!(strip(go), Term::Var(0)) && !s.mentions(0) => {
                (&**s, Term::Var(0))
            }
            _ => self.first(c)?,
        };
        let mut out = Term::Def(self.bind);
        for (t, icit) in types {
            out = Term::app_icit(out, (*t).clone(), *icit);
        }
        Some((state, Term::app(Term::app(out, c), (*next).clone())))
    }

    /// Whether computing `state` can't stop the run or go on for long: a
    /// variable, a literal, a constructor or function, or a definition that
    /// only gives one of those.
    fn plain(&self, g: &Ev, state: &Term, depth: usize) -> bool {
        match strip(state) {
            Term::Var(_)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Lam(..)
            | Term::Data(..)
            | Term::Sort(_)
            | Term::Pi(..)
            | Term::Refl => true,
            Term::Ctor(_, _, fields) => fields.iter().all(|f| self.plain(g, f, depth)),
            Term::Def(id) => self.gives_plain(g, *id, 0, depth),
            Term::App(..) => match spine_icit(state) {
                Some((Term::Def(id), args)) => {
                    args.iter().all(|(a, _)| self.plain(g, a, depth))
                        && (self.arithmetic(g, *id) || self.gives_plain(g, *id, args.len(), depth))
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether `id` is an operation on numbers that runs natively.
    fn arithmetic(&self, g: &Ev, id: DefId) -> bool {
        let r = &g.env.registry();
        [
            Builtin::Add,
            Builtin::Sub,
            Builtin::Mul,
            Builtin::Div,
            Builtin::Mod,
        ]
        .into_iter()
        .any(|b| r.loaded_def(b) == Some(id))
    }

    /// Whether `id` given `args` arguments (each plain) is plain.
    fn gives_plain(&self, g: &Ev, id: DefId, args: usize, depth: usize) -> bool {
        let def = g.def(id);
        if def.is_open_goal() || depth >= PLAIN_DEPTH {
            return false;
        }
        match def.run_body() {
            Some(body) => {
                args < def.arity() || self.plain(g, body.peel_lams(def.arity()), depth + 1)
            }
            None => false,
        }
    }
}

/// How many variables `term` may read from outside it.
fn free(term: &Term) -> usize {
    let mut pending = vec![(term, 0usize)];
    let mut most = 0;
    while let Some((term, depth)) = pending.pop() {
        if let Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) = term {
            most = most.max((ix + 1).saturating_sub(depth));
        }
        term.for_each_child(|child, more| pending.push((child, depth + more)));
    }
    most
}
