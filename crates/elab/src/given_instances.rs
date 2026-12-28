//! Instances given by name that aren't the one the compiler finds
//! (`@[audit.given]`, SW-8847).
//!
//! `Sql.Stored Nat` says how a column holds a number, and a table's own
//! column is written by the instance that search finds for its type. A call
//! given another (`.whereIs [stored := otherWay] .count 1`) sends the
//! database what the column doesn't hold, and nothing in the types says so.
//! `stitchwort audit` asks here which of a program's definitions do that.
//!
//! Read from the checked terms: an argument that a call passes for a
//! parameter of such an interface type passes when search finds the same
//! dictionary at its type, by computation, or when it is a parameter of the
//! definition's own, whose callers are asked the same. A `let` or a lambda's
//! variable of such a type is in scope for search, as `[stored := …]` isn't,
//! so it is hidden here and its value is asked about.
//!
//! `Sql.Expr.least` takes an `Ord`, and the database's order is the one that
//! search finds for the answer's type. `Ord` itself can't be marked, since
//! most calls given another mean just that, so the function is: it is asked
//! about every dictionary that it takes, and so is a definition of the program
//! that passes it a parameter of its own (SW-8862).
//!
//! A call that answers with such a dictionary (`Sql.Stored.through [stored :=
//! …]`) is not asked: what it makes is, where it is passed on.

use std::rc::Rc;

use stitchwort_core::collections::HashMap;
use stitchwort_core::term::{Icit, Name, Sort};
use stitchwort_core::value::{Head, conv, eval, force};
use stitchwort_core::{DataId, DefId, Ev, Term, Value};

use crate::check::{Ctx, implicit_arg};
use crate::{Elaborator, Result};

/// A variable around a term. Its terms are under the variables before it,
/// and are evaluated only for a call that needs them ([`Around::env`]): a
/// `let`'s value, or a theorem's hypothesis, may be a long computation.
#[derive(Clone, Copy)]
enum Variable<'t> {
    /// A parameter, of this type.
    Parameter(&'t Term),
    /// A `let`'s, with this value.
    Let(&'t Term),
    Other,
}

/// What a call passes for a parameter that takes a dictionary.
enum Passed {
    /// What search finds there.
    Found,
    /// The variable at this level, a parameter around the call.
    Parameter(usize),
    Another,
}

/// The variables around a term, by level.
#[derive(Clone, Default)]
struct Around<'t> {
    variables: Vec<Variable<'t>>,
    names: Vec<Name>,
}

impl<'t> Around<'t> {
    fn with(&self, name: &Name, variable: Variable<'t>) -> Rc<Around<'t>> {
        let mut inside = self.clone();
        inside.variables.push(variable);
        inside.names.push(name.clone());
        Rc::new(inside)
    }

    /// The environment for `terms`, which are under all the variables. A
    /// `let` that they don't use, themselves or through another, is a
    /// variable like the rest.
    fn env(&self, g: &Ev, terms: &[&Term]) -> Result<Vec<Value>> {
        let count = self.variables.len();
        let mut used = vec![false; count];
        for term in terms {
            mark_used(term, count, &mut used);
        }
        for level in (0..count).rev() {
            if let Variable::Let(value) = self.variables[level]
                && used[level]
            {
                mark_used(value, level, &mut used);
            }
        }
        let mut env: Vec<Value> = Vec::with_capacity(count);
        for (level, variable) in self.variables.iter().enumerate() {
            env.push(match variable {
                Variable::Let(value) if used[level] => eval(g, &env, value)?,
                _ => Value::var_unmarked(level),
            });
        }
        Ok(env)
    }
}

/// Marks in `used`, by level, the variables that `term`, under `under` of
/// them, uses.
fn mark_used(term: &Term, under: usize, used: &mut [bool]) {
    for (sub, binders) in term.subterms() {
        if let Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) = sub
            && *i >= binders
        {
            used[under + binders - 1 - i] = true;
        }
    }
}

impl Elaborator {
    /// The interfaces that each of `ids` passes an instance of by hand, other
    /// than the one search finds: those among `of`, and whatever a call of one
    /// of `to` takes. A definition that passes none is left out, and a proof
    /// is read by its statement alone.
    pub fn given_instances(
        &self,
        ids: impl Iterator<Item = DefId>,
        of: &[DataId],
        to: &[DefId],
    ) -> HashMap<DefId, Vec<DataId>> {
        let mut asked: HashMap<DefId, Vec<(usize, DataId)>> = HashMap::default();
        let mut given: HashMap<DefId, Vec<DataId>> = HashMap::default();
        if of.is_empty() && to.is_empty() {
            return given;
        }
        let ids: Vec<DefId> = ids.collect();
        // Again when a definition turns out to pass on a parameter of its own:
        // its callers are asked about that one too.
        loop {
            let mut passes_on = false;
            for &id in &ids {
                for (call, around) in self.calls(id) {
                    let (Term::Def(callee), args) = call.spine() else {
                        continue;
                    };
                    let params = (asked.entry(*callee))
                        .or_insert_with(|| self.asks_for(*callee, of, to))
                        .clone();
                    for (at, interface) in params {
                        if at >= args.len()
                            || given.get(&id).is_some_and(|by| by.contains(&interface))
                        {
                            continue;
                        }
                        let mut known = of.to_vec();
                        known.push(interface);
                        // Not what can't be told within the limits: the audit
                        // lists it.
                        match (self.passed(*callee, at, &args, &around, &known))
                            .unwrap_or(Passed::Another)
                        {
                            Passed::Found => {}
                            Passed::Parameter(level) => {
                                let own =
                                    (asked.entry(id)).or_insert_with(|| self.asks_for(id, of, to));
                                if !own.contains(&(level, interface))
                                    && !of.contains(&interface)
                                    && self.dictionary_at(id, level) == Some(interface)
                                {
                                    own.push((level, interface));
                                    passes_on = true;
                                }
                            }
                            Passed::Another => given.entry(id).or_default().push(interface),
                        }
                    }
                }
            }
            if !passes_on {
                break;
            }
        }
        self.clear_metas();
        given
    }

    /// The interface of which `id`'s parameter at `at` is a dictionary.
    fn dictionary_at(&self, id: DefId, at: usize) -> Option<DataId> {
        let mut ty = self.kernel.def(id).ty().strip_loc();
        for _ in 0..at {
            let Term::Pi(_, _, _, codomain, _) = ty else {
                return None;
            };
            ty = codomain.strip_loc();
        }
        match ty {
            Term::Pi(_, _, domain, _, _) => self.interface_of(domain),
            _ => None,
        }
    }

    /// The parameters of `callee` that take an instance of one of `of`, by
    /// position, or of any interface if it is one of `to`. None for a function
    /// that only takes a dictionary apart (a method) or makes another of it.
    fn asks_for(&self, callee: DefId, of: &[DataId], to: &[DefId]) -> Vec<(usize, DataId)> {
        let any = to.contains(&callee);
        let takes_apart = (of.iter())
            .filter_map(|i| self.tables.interfaces.get(i))
            .any(|info| info.projections.contains(&callee) || info.methods.contains(&callee));
        if takes_apart {
            return Vec::new();
        }
        let marked = |ty: &Term| (self.interface_of(ty)).filter(|i| any || of.contains(i));
        let mut params = Vec::new();
        let mut rest = self.kernel.def(callee).ty().strip_loc();
        let mut level = 0;
        while let Term::Pi(_, _, domain, codomain, _) = rest {
            params.extend(marked(domain).map(|i| (level, i)));
            rest = codomain.strip_loc();
            level += 1;
        }
        match marked(rest) {
            Some(_) => Vec::new(),
            None => params,
        }
    }

    /// The interface that the type `ty` is, if it is one: read as written,
    /// through synonyms, since a proposition among a function's parameters
    /// may be a long computation.
    fn interface_of(&self, ty: &Term) -> Option<DataId> {
        let mut ty = ty;
        let mut seen = Vec::new();
        loop {
            match ty.spine().0 {
                Term::Data(i, _) => return self.is_interface(*i).then_some(*i),
                Term::Def(synonym) if !seen.contains(synonym) => {
                    seen.push(*synonym);
                    ty = self.kernel.def(*synonym).computing_body()?;
                    while let Term::Lam(_, _, inner, _) = ty.strip_loc() {
                        ty = inner;
                    }
                }
                _ => return None,
            }
        }
    }

    /// Whether a dictionary of `interface` is one of `of`, or has one among
    /// its superclasses.
    fn has_one(&self, interface: DataId, of: &[DataId]) -> bool {
        let mut pending = vec![interface];
        while let Some(i) = pending.pop() {
            if of.contains(&i) {
                return true;
            }
            let info = self.tables.interfaces.get(&i);
            pending.extend(
                (info.into_iter())
                    .flat_map(|info| &info.supers)
                    .map(|(_, p)| *p),
            );
        }
        false
    }

    /// The calls in `id`'s type and body, each with the variables around it.
    /// A call with more arguments stands for those with fewer.
    fn calls(&self, id: DefId) -> Vec<(&Term, Rc<Around<'_>>)> {
        let def = self.kernel.def(id);
        let none = Rc::new(Around::default());
        let mut pending = vec![(def.ty(), none.clone(), false)];
        // The body's first lambdas bind the definition's own parameters.
        if let Some(body) = def.computing_body().filter(|_| !def.proof()) {
            let (mut body, mut ty, mut around) = (body.strip_loc(), def.ty().strip_loc(), none);
            while let (Term::Lam(x, _, inner, _), Term::Pi(_, _, domain, codomain, _)) = (body, ty)
            {
                around = around.with(x, Variable::Parameter(domain));
                (body, ty) = (inner.strip_loc(), codomain.strip_loc());
            }
            pending.push((body, around, false));
        }
        let mut calls = Vec::new();
        while let Some((term, around, applied)) = pending.pop() {
            match term {
                Term::App(function, argument, _) => {
                    if !applied {
                        calls.push((term, around.clone()));
                    }
                    pending.push((argument, around.clone(), false));
                    pending.push((function, around, true));
                }
                Term::Loc(_, inner) => pending.push((inner, around, applied)),
                Term::Pi(x, _, domain, codomain, _) => {
                    let inside = around.with(x, Variable::Parameter(domain));
                    pending.push((domain, around, false));
                    pending.push((codomain, inside, false));
                }
                Term::Let(x, ty, value, inner, _, _) => {
                    let inside = around.with(x, Variable::Let(value));
                    pending.push((ty, around.clone(), false));
                    pending.push((value, around, false));
                    pending.push((inner, inside, false));
                }
                _ => term.for_each_child(|child, binders| {
                    let mut inside = around.clone();
                    for _ in 0..binders {
                        inside = inside.with(&"_".into(), Variable::Other);
                    }
                    pending.push((child, inside, false));
                }),
            }
        }
        calls
    }

    /// What argument `at` of `callee`'s, a dictionary, is. Search may find it
    /// in a parameter around the call that is a dictionary of one of `of`.
    fn passed(
        &self,
        callee: DefId,
        at: usize,
        args: &[&Term],
        around: &Around,
        of: &[DataId],
    ) -> Result<Passed> {
        let level = around.variables.len();
        if let Term::Var(i) = args[at].strip_loc()
            && let Variable::Parameter(_) = around.variables[level - 1 - i]
        {
            return Ok(Passed::Parameter(level - 1 - i));
        }
        let _op = self.kernel.machine.budget.operation(self.options.limits);
        let g = &self.ev();
        // The parameter's type, at the arguments it mentions: another may be
        // a computation.
        let mut domain = self.kernel.def(callee).ty().strip_loc();
        for _ in 0..at {
            let Term::Pi(_, _, _, codomain, _) = domain else {
                return Ok(Passed::Another);
            };
            domain = codomain.strip_loc();
        }
        let Term::Pi(_, _, domain, _, _) = domain else {
            return Ok(Passed::Another);
        };
        let mentioned = |i: usize| domain.mentions(at - 1 - i);
        let mut needed: Vec<&Term> = (0..at).filter(|i| mentioned(*i)).map(|i| args[i]).collect();
        needed.push(args[at]);
        let env = around.env(g, &needed)?;
        let given = eval(g, &env, args[at])?;
        if let Value::Neutral(Head::Var(level, ..), spine) = force(g, given.clone())?
            && spine.is_empty()
            && matches!(around.variables.get(level), Some(Variable::Parameter(_)))
        {
            return Ok(Passed::Parameter(level));
        }
        let mut before = Vec::new();
        for (i, arg) in args[..at].iter().enumerate() {
            before.push(match mentioned(i) {
                true => eval(g, &env, arg)?,
                false => Value::dummy_var(),
            });
        }
        let goal = eval(g, &before, domain)?;

        // The parameters that search may find it in. The rest are left out,
        // since `Decidable`'s proposition may be a computation too.
        let holds = |ty: &Term| self.interface_of(ty).is_some_and(|i| self.has_one(i, of));
        let mut types = Vec::with_capacity(level);
        for (level, variable) in around.variables.iter().enumerate() {
            types.push(match variable {
                Variable::Parameter(ty) if holds(ty) => eval(g, &env[..level], ty)?,
                _ => Value::Sort(Sort::Type(0)),
            });
        }
        self.clear_metas();
        let span = self.kernel.def(callee).span();
        let mut cx = Ctx::from_parts(self, env, types, around.names.clone(), span);
        let meta = implicit_arg(&mut cx, Icit::Auto, &goal);
        self.solve_obligations()?;
        let found = cx.eval(&meta)?;
        Ok(match conv(&self.ev(), level, &given, &found)? {
            true => Passed::Found,
            false => Passed::Another,
        })
    }
}
