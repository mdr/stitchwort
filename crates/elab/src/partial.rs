//! Partial recursive definitions (docs/proposals/partial.md §7.3, §9.3).
//!
//! A group of definitions that call each other (or one that calls itself)
//! and whose types all say `{Partial}` doesn't recurse in the core. Each
//! reference to a member inside the group becomes a *request*, and the
//! runtime ties the knot with the kernel's `pfix`. For a group `f`, `g`, …
//! with fixed parameters `ps` (its leading type parameters) and a row `ρ`,
//! these ordinary, non-recursive declarations are submitted, in order:
//!
//! - `f.Request ps`: a data type with one constructor per member, holding
//!   the member's other arguments (its changing ones), packed.
//! - `f.Response ps : f.Request ps -> Type`: by cases, each member's result
//!   type at those arguments.
//! - `g.recur ps xs`, for each member `g`: the request `Recur (g.request xs)`,
//!   as a computation in the row `{Rec (f.Request ps), ρ}`. It has `g`'s
//!   parameters, and a `Delay` over that row.
//! - `g.description ps xs`, for each member: `g`'s equations, elaborated
//!   with every member's name standing for its `.recur`. So every reference
//!   to a member (a call, a partial application, the name on its own, under
//!   a lambda) is a request, and nothing in it refers to a member.
//! - `f.body ps r`: by cases on the request `r`, the member's description.
//! - `g ps xs = pfix (f.body ps) (g.request xs)`, for each member, together
//!   (one `define_group`, so they're admitted all or none).
//!
//! The kernel checks every one of them as usual: none refers to itself, so
//! termination checking has nothing to do, and a reference to a member left
//! in a description by mistake would be one to a pending declaration, which
//! admission refuses.
//!
//! Untrusted: a mistake here makes a program rejected or wrong, not the
//! logic inconsistent.

use std::cell::Cell;
use std::rc::Rc;
use stitchwort_core::ProofMark;

use crate::check::quote_internal;
use crate::guessed_links::Whole;
use crate::kernel;
use stitchwort_core::partial::Primitive;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Elim, Head, Spine, Value, eval, force};
use stitchwort_core::{DataId, DefId, Icit, Name, Sort, Term};
use stitchwort_syntax::ast::Decl;
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::module::Phase;
use crate::term_util::apps;
use crate::{Elaborator, Global, Result, effects};

/// A parameter of a member, as its signature has it.
#[derive(Clone)]
struct Param {
    name: Name,
    icit: Icit,
    /// Its type, in the context of the parameters before it.
    ty: Term,
}

/// A member's signature, split up.
struct Member {
    id: DefId,
    /// As written.
    name: String,
    /// The kernel's, which has the namespace: what is made for the member is
    /// named after it. A request type's name is hashed, so without the
    /// namespace those of two `down`s would be taken for one.
    full: Name,
    span: Span,
    params: Vec<Param>,
    /// The operations and results of its row, and its result type: the
    /// arguments of the `Delay` it returns, in the context of `params`.
    ops: Term,
    res: Term,
    result: Term,
}

/// The prelude declarations the translation builds with.
struct Names {
    delay: DefId,
    lift: DefId,
    pfix: DefId,
    comp: DataId,
    plus: DataId,
    rec: DataId,
    plus_res: DefId,
    rec_res: DefId,
}

/// The variable for binder `i` of `depth` binders.
fn var(depth: usize, i: usize) -> Term {
    Term::Var(depth - 1 - i)
}

fn pis(params: &[Param], body: Term) -> Term {
    params.iter().rev().fold(body, |b, p| {
        Term::Pi(
            p.name.clone(),
            p.icit,
            Rc::new(p.ty.clone()),
            Rc::new(b),
            ProofMark::Unknown,
        )
    })
}

fn lams(params: &[Param], body: Term) -> Term {
    params.iter().rev().fold(body, |b, p| {
        Term::Lam(p.name.clone(), p.icit, Rc::new(b), ProofMark::Unknown)
    })
}

impl Elaborator {
    /// Whether definition `id`'s type ends in `Delay`: `… -> {Partial} a`.
    pub fn is_partial(&self, id: DefId) -> stitchwort_core::budget::Result<bool> {
        self.partial_after(id, usize::MAX)
    }

    /// Whether the test `id` may fail or give up (D4044): it was checked as
    /// `Std.Fail.testOutcome (…)`, so its value is a `Result Bool Text`, or
    /// a `Delay` of one, rather than a `Bool`.
    pub fn test_may_fail(&self, id: DefId) -> stitchwort_core::budget::Result<bool> {
        let g = &self.ev();
        let Some(result) = g.env.registry().data(Builtin::ResultData) else {
            return Ok(false);
        };
        Ok(match force(g, g.def(id).ty_value().clone())? {
            Value::Data(d, _) => d == result,
            Value::Neutral(Head::Def(_), spine) => {
                let mut found = false;
                for elim in spine.iter() {
                    if let Elim::App(arg, _) = elim {
                        found |= matches!(force(g, arg.clone())?, Value::Data(d, _) if d == result);
                    }
                }
                found
            }
            _ => false,
        })
    }

    /// Whether definition `id`'s result is a `Delay` once it has its first
    /// `n` parameters (or all of them): whether a definition with entry
    /// arity `n` is partial, as opposed to returning partial functions.
    fn partial_after(&self, id: DefId, n: usize) -> stitchwort_core::budget::Result<bool> {
        let g = &self.ev();
        let Some(delay) = g.env.builtins().primitive_id(Primitive::Delay) else {
            return Ok(false);
        };
        let mut ty = g.def(id).ty_value().clone();
        let mut level = 0;
        loop {
            match force(g, ty)? {
                Value::Pi(_, _, _, cod, binder) if level < n => {
                    ty = cod.open(g, level, binder)?;
                    level += 1;
                }
                Value::Neutral(Head::Def(d), spine) => return Ok(d == delay && spine.len() == 3),
                _ => return Ok(false),
            }
        }
    }

    /// Whether the definition `id`, defined by `equations`, is partial: its
    /// result is a `Delay` once it has the parameters its equations bind
    /// (every implicit one up to the last explicit one the equations match,
    /// and any implicit ones right after; as `Elaborator::body` binds them).
    pub(crate) fn partial_member(&self, id: DefId, equations: &[Decl]) -> Result<bool> {
        let n = self.entry_params(id, equations)?;
        Ok(self.partial_after(id, n)?)
    }

    /// How many parameters the equations of definition `id` bind.
    fn entry_params(&self, id: DefId, equations: &[Decl]) -> Result<usize> {
        let g = &self.ev();
        let explicit = match equations.first() {
            Some(Decl::Equation { patterns, .. }) => patterns.len(),
            _ => 0,
        };
        let (mut ty, mut level, mut seen) = (g.def(id).ty_value().clone(), 0, 0);
        loop {
            match force(g, ty)? {
                Value::Pi(_, icit, _, cod, binder) if icit.is_implicit() || seen < explicit => {
                    if !icit.is_implicit() {
                        seen += 1;
                    }
                    ty = cod.open(g, level, binder)?;
                    level += 1;
                }
                _ => return Ok(level),
            }
        }
    }

    /// A recursive group whose members are partial and total, which stage 1
    /// refuses (docs/proposals/partial.md §9.3).
    pub(crate) fn mixed_partial(
        &self,
        members: &[(usize, &Decl, &[Decl])],
        ids: &[DefId],
        partial: &[bool],
    ) -> Diagnostic {
        let named = |want: bool| -> Vec<String> {
            members
                .iter()
                .zip(partial)
                .filter(|(_, p)| **p == want)
                .filter_map(|((_, decl, _), _)| match decl {
                    Decl::Signature { name, .. } => Some(format!("`{}`", name.text)),
                    _ => None,
                })
                .collect()
        };
        let (partial_names, total_names) = (named(true), named(false));
        let mut d = Diagnostic::error(
            "E-PARTIAL-MIXED",
            format!(
                "{} and {} call each other, but only {} {} `Partial`",
                total_names.join(", "),
                partial_names.join(", "),
                partial_names.join(", "),
                if partial_names.len() == 1 {
                    "is"
                } else {
                    "are"
                },
            ),
        );
        for (((_, decl, _), p), id) in members.iter().zip(partial).zip(ids) {
            if let Decl::Signature { name, .. } = decl {
                let returns_partial = !*p && self.is_partial(*id).unwrap_or(false);
                d = d.with_label(
                    name.span,
                    if *p {
                        format!("`{}` is `Partial`", name.text)
                    } else if returns_partial {
                        format!(
                            "`{}` isn't `Partial`: it returns a partial function, but finishes itself",
                            name.text
                        )
                    } else {
                        format!("`{}` isn't `Partial`", name.text)
                    },
                );
            }
        }
        d.with_note(
            "a recursive group must be all `Partial` or all total: split the cycle, so that the \
             total definitions don't refer back to the partial ones, or make them all `Partial`",
        )
    }

    /// Elaborates a recursive group of partial definitions, already
    /// declared as `ids` (pending), into the declarations listed at the top
    /// of this file. The diagnostics, each with the item it's about.
    pub(crate) fn partial_group(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
        ids: &[DefId],
    ) -> Vec<(usize, Diagnostic)> {
        let first_item = members[0].0;
        self.unit.module.parts.whole.set(Whole::Partial);
        match self.describe_group(members, ids) {
            Ok(errors) => errors,
            Err(d) => {
                self.unit.module.parts.whole.set(Whole::Refused);
                vec![(first_item, d)]
            }
        }
    }

    /// The body of the description `desc`, `equations`, with the helpers
    /// that wait for it, while the members `ids` are named by their request
    /// functions `requests`.
    ///
    /// A request function has its member's parameters, but no defaults at
    /// first: a recursive call may give a defaulted argument by position, or
    /// leave it out for a function that takes it, which a call of a function
    /// with defaults can't. A body that fails so is checked once more with
    /// them, for the recursive calls that leave an argument to its default.
    fn described_body(
        &mut self,
        ids: &[DefId],
        requests: &[DefId],
        desc: DefId,
        def_name: &stitchwort_syntax::ast::Name,
        equations: &[Decl],
    ) -> Result<(Term, Vec<(DefId, Term)>)> {
        let warnings = self.unit.warnings.len();
        let defaults: Vec<_> = (requests.iter().zip(ids))
            .filter_map(|(r, id)| Some((*r, self.tables.param_defaults.get(id)?.clone())))
            .collect();
        if let Some(recursion) = &self.decl.recursion {
            recursion.may_leave_out.set(false);
        }
        self.attempt.branch_errors.take();
        let first = match self.described_body_once(desc, def_name, equations) {
            Err(d)
                if !defaults.is_empty() && !crate::undo::fatal(&d) && d.kind != Kind::OpenGoal =>
            {
                d
            }
            result => return result,
        };
        self.forget_failed_run();
        self.unit.warnings.truncate(warnings);
        self.attempt.lambda_warnings.take();
        let first_branches = self.attempt.branch_errors.take();
        // They hold answers for calls without the defaults.
        self.decl.performs_memo.take();
        self.caches.forget_dot_calls();
        for (request, table) in &defaults {
            (self.tables.param_defaults).insert(&self.session.owners, *request, table.clone());
        }
        let again = self.described_body_once(desc, def_name, equations);
        for (request, _) in &defaults {
            (self.tables.param_defaults).remove(&self.session.owners, request);
        }
        let left_out = (self.decl.recursion.as_ref()).is_some_and(|r| r.may_leave_out.get());
        match again {
            Err(d) if !left_out && !crate::undo::fatal(&d) => {
                self.attempt.branch_errors.replace(first_branches);
                Err(first)
            }
            again => again,
        }
    }

    fn described_body_once(
        &mut self,
        desc: DefId,
        def_name: &stitchwort_syntax::ast::Name,
        equations: &[Decl],
    ) -> Result<(Term, Vec<(DefId, Term)>)> {
        let key = self.declaration_key(def_name)?;
        // A `match` in the body is lifted to a helper, as in an ordinary
        // definition (`lift.rs`); the helper calls the member through its
        // request function, so it needn't wait for this body.
        self.with_local_retries(&key, def_name, |e| {
            let term = e.body_term(desc, def_name, equations)?;
            let joined = e.lift_seeing(&key, true, crate::lift::Reach::Named(Some(&term)))?;
            Ok((e.finish(&term, 0)?, joined))
        })
    }

    fn describe_group(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
        ids: &[DefId],
    ) -> Result<Vec<(usize, Diagnostic)>> {
        let g = &self.ev();
        // Tying a group needs the three primitives. Without them, either
        // the prelude refused one (E-BUILTIN, already reported) or the
        // definition comes before the line of the library that declares
        // them: that one must say so, or the definition is dropped and the
        // next use of it fails as "isn't finished".
        let missing: Vec<&str> = [Primitive::Delay, Primitive::Lift, Primitive::Pfix]
            .into_iter()
            .filter(|p| g.env.builtins().primitive_id(*p).is_none())
            .map(Primitive::name)
            .collect();
        if !missing.is_empty() {
            let first = &members[0];
            let span = match first.1 {
                Decl::Signature { name, .. } => name.span,
                _ => unreachable!(),
            };
            return Err(Diagnostic::error(
                "E-BUILTIN",
                format!(
                    "this recursive definition returns a `Delay`, so it is tied as a partial \
                     definition, which needs {}",
                    missing.join(", ")
                ),
            )
            .with_label(span, "tied as a partial definition")
            .with_note(
                "a recursive definition with a `Delay` result is always tied with \
                 `Effect.pfix`, even when its recursion is structural: in the library's \
                 core, define it after `Effect.pfix`",
            ));
        }
        let names = {
            let prim = |p: Primitive| {
                g.env
                    .builtins()
                    .primitive_id(p)
                    .expect("partial types exist")
            };
            let data = |b: Builtin| g.env.registry().data(b).expect("the prelude declares it");
            let def = |b: Builtin| g.env.registry().def(b).expect("the prelude declares it");
            Names {
                delay: prim(Primitive::Delay),
                lift: prim(Primitive::Lift),
                pfix: prim(Primitive::Pfix),
                comp: data(Builtin::Comp),
                plus: data(Builtin::Plus),
                rec: data(Builtin::Rec),
                plus_res: def(Builtin::PlusRes),
                rec_res: def(Builtin::RecRes),
            }
        };
        let infos: Vec<Member> = members
            .iter()
            .zip(ids)
            .map(|(&(_, decl, equations), id)| self.split_signature(decl, equations, *id))
            .collect::<Result<_>>()?;
        let fixed = self.fixed_params(&infos)?;
        let ops_fixed = self.shared_row(&infos, fixed)?;
        let f = fixed;
        let first = &infos[0];
        let fixed_params: Vec<Param> = first.params[..f].to_vec();
        let span = first.span;

        // The request type, and what each request is answered with.
        self.unit.module.phase = Phase::Body;
        let req_name: Name = format!("{}.Request", first.full).into();
        let req = kernel::declare_data_group(
            &mut self.kernel,
            fixed_params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect(),
            Sort::Type(0),
            vec![(req_name.clone(), self.unit.path(&req_name), span)],
        )?[0];
        let ctors = infos
            .iter()
            .map(|m| kernel::CtorDecl {
                name: format!("{}.request", m.full).into(),
                fields: m.params[f..]
                    .iter()
                    .map(|p| (p.name.clone(), p.ty.clone(), m.span))
                    .collect(),
                result: Vec::new(),
                implicit: Vec::new(),
                braced: false,
            })
            .collect();
        kernel::define_data_group(&mut self.kernel, vec![(req, ctors)])
            .map_err(|e| self.unpackable(&infos, f, e))?;
        let req_at = |depth: usize| Term::data(req, (0..f).map(|i| var(depth, i)).collect());

        let response = {
            let ty = pis(
                &fixed_params,
                Term::Pi(
                    "r".into(),
                    Icit::Explicit,
                    Rc::new(req_at(f)),
                    Rc::new(Term::Sort(Sort::Type(0))),
                    ProofMark::Unknown,
                ),
            );
            let branches: Vec<stitchwort_core::term::Branch> = infos
                .iter()
                .map(|m| {
                    let c = m.params.len() - f;
                    Ok(stitchwort_core::term::Branch {
                        names: m.params[f..].iter().map(|p| p.name.clone()).collect(),
                        // From (fixed, changing) to (fixed, r, changing).
                        body: Some(Rc::new(m.result.shift(&self.ev(), 1, c)?)),
                    })
                })
                .collect::<Result<_>>()?;
            let body = lams(
                &fixed_params,
                Term::Lam(
                    "r".into(),
                    Icit::Explicit,
                    Rc::new(Term::Case(0, req, branches.into())),
                    ProofMark::Unknown,
                ),
            );
            let id = kernel::declare_def(
                &mut self.kernel,
                &self.tables,
                &self.unit,
                &format!("{}.Response", first.full).into(),
                &ty,
                false,
                false,
                span,
            )?;
            kernel::define_def(&mut self.kernel, &self.tables, id, &body)?;
            id
        };
        let response_at = |depth: usize| {
            apps(
                Term::Def(response),
                fixed_params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| (var(depth, i), p.icit)),
            )
        };
        // `Delay (Plus (Rec A) ops) (PlusRes (RecRes B) res) result`, at
        // `depth`, for the row `ops`/`res` at that depth.
        let described = |depth: usize, ops: Term, res: Term, result: Term| {
            let rec_a = Term::data(names.rec, vec![req_at(depth)]);
            let ops2 = Term::data(names.plus, vec![rec_a.clone(), ops.clone()]);
            let rec_res = apps(
                Term::Def(names.rec_res),
                [
                    (req_at(depth), Icit::Implicit),
                    (response_at(depth), Icit::Explicit),
                ],
            );
            let res2 = apps(
                Term::Def(names.plus_res),
                [
                    (rec_a, Icit::Implicit),
                    (ops, Icit::Implicit),
                    (rec_res, Icit::Explicit),
                    (res, Icit::Explicit),
                ],
            );
            (
                apps(
                    Term::Def(names.delay),
                    [
                        (ops2.clone(), Icit::Explicit),
                        (res2.clone(), Icit::Explicit),
                        (result, Icit::Explicit),
                    ],
                ),
                ops2,
                res2,
            )
        };

        // Each member's request function, and its description's signature.
        let mut recurs = Vec::new();
        let mut descriptions = Vec::new();
        for (k, m) in infos.iter().enumerate() {
            let d = m.params.len();
            let (ty, ops2, res2) = described(d, m.ops.clone(), m.res.clone(), m.result.clone());
            let ty = pis(&m.params, ty);
            let request = Term::ctor(req, k, (f..d).map(|j| var(d, j)).collect());
            let op = Term::ctor(names.plus, 0, vec![Term::ctor(names.rec, 0, vec![request])]);
            let done = Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::ctor(names.comp, 0, vec![Term::Var(0)])),
                ProofMark::Unknown,
            );
            let body = lams(
                &m.params,
                Term::app(
                    apps(
                        Term::Def(names.lift),
                        [
                            (ops2, Icit::Implicit),
                            (res2, Icit::Implicit),
                            (m.result.clone(), Icit::Implicit),
                        ],
                    ),
                    Term::ctor(names.comp, 1, vec![op, done]),
                ),
            );
            let recur = kernel::declare_def(
                &mut self.kernel,
                &self.tables,
                &self.unit,
                &format!("{}.recur", m.full).into(),
                &ty,
                false,
                false,
                m.span,
            )?;
            kernel::define_def(&mut self.kernel, &self.tables, recur, &body)?;
            recurs.push(recur);
            descriptions.push(kernel::declare_def(
                &mut self.kernel,
                &self.tables,
                &self.unit,
                &format!("{}.description", m.full).into(),
                &ty,
                false,
                false,
                m.span,
            )?);
        }

        // The descriptions: each member's equations, with every member's
        // name standing for its request function.
        let keys = infos
            .iter()
            .map(|m| {
                self.declaration_key(&stitchwort_syntax::ast::Name {
                    text: m.name.clone(),
                    span: m.span,
                })
            })
            .collect::<Result<Vec<String>>>()?;
        let saved: Vec<_> = keys
            .iter()
            .map(|key| (key.clone(), self.scope.get(key)))
            .collect();
        for ((m, recur), key) in infos.iter().zip(&recurs).zip(&keys) {
            self.scope.insert(key, Global::Def(*recur), m.span, false);
        }
        self.decl.recursion = Some(effects::Recursion {
            ans: {
                let mut ans = Value::Neutral(Head::Def(response), Spine::new());
                for (i, p) in fixed_params.iter().enumerate() {
                    ans = stitchwort_core::value::apply_icit(
                        &self.ev(),
                        ans,
                        Value::var_unmarked(i),
                        p.icit,
                    )?;
                }
                ans
            },
            req_data: req,
            fixed: fixed_params.len(),
            names: infos.iter().map(|m| m.name.clone()).collect(),
            requests: recurs.clone(),
            may_leave_out: Cell::new(false),
        });
        let mut out = Vec::new();
        let mut bodies = Vec::new();
        let mut pending_helpers: Vec<(DefId, Term)> = Vec::new();
        for (&(item, decl, equations), desc) in members.iter().zip(&descriptions) {
            let Decl::Signature { name: def_name, .. } = decl else {
                unreachable!()
            };
            self.unit.module.item = Some(item);
            self.unit.module.phase = Phase::Body;
            match self.described_body(ids, &recurs, *desc, def_name, equations) {
                Ok((body, joined)) => {
                    pending_helpers.extend(joined);
                    bodies.push(body);
                }
                Err(d) => self.report_failed_body(item, d, &mut out),
            }
        }
        self.decl.recursion = None;
        for (((name, global), id), m) in saved.into_iter().zip(ids).zip(&infos) {
            let span = global.map_or(m.span, |(_, s)| s);
            self.scope.insert(&name, Global::Def(*id), span, false);
        }
        if !out.is_empty() {
            return Ok(out);
        }
        // Every reference to a member passes the fixed parameters on
        // unchanged.
        for ((&(item, _, _), body), m) in members.iter().zip(&bodies).zip(&infos) {
            if let Some(d) = self.nonuniform(body, &recurs, &infos, f, m) {
                self.unit.module.parts.whole.set(Whole::Refused);
                out.push((item, d));
            }
        }
        if !out.is_empty() {
            return Ok(out);
        }
        if pending_helpers.is_empty() {
            // (Each on its own, which keeps the descriptions' hashes.)
            for ((&(item, _, _), body), desc) in members.iter().zip(bodies).zip(&descriptions) {
                self.unit.module.item = Some(item);
                if let Err(d) = kernel::define_def(&mut self.kernel, &self.tables, *desc, &body) {
                    out.push((item, d));
                }
            }
        } else {
            // Helpers that wait for a description are admitted with them.
            let mut group = pending_helpers;
            group.extend(descriptions.iter().copied().zip(bodies));
            self.unit.module.item = Some(members[0].0);
            if let Err(d) = kernel::define_group(&mut self.kernel, &self.tables, &group) {
                out.push((members[0].0, d));
            }
        }
        if !out.is_empty() {
            return Ok(out);
        }

        // The group's description: by cases on the request.
        self.unit.module.item = Some(members[0].0);
        let body_id = {
            let depth = f + 1;
            let ops = ops_fixed.0.shift(&self.ev(), 1, 0)?;
            let res = ops_fixed.1.shift(&self.ev(), 1, 0)?;
            let result = Term::app(response_at(depth), Term::Var(0));
            let (ty, _, _) = described(depth, ops, res, result);
            let ty = pis(
                &fixed_params,
                Term::Pi(
                    "r".into(),
                    Icit::Explicit,
                    Rc::new(req_at(f)),
                    Rc::new(ty),
                    ProofMark::Unknown,
                ),
            );
            let branches: Vec<stitchwort_core::term::Branch> = infos
                .iter()
                .zip(&descriptions)
                .map(|(m, desc)| {
                    let depth = f + 1 + m.params.len() - f;
                    let args = (0..f).map(|i| (var(depth, i), m.params[i].icit)).chain(
                        (f..m.params.len())
                            .map(|j| (Term::Var(m.params.len() - 1 - j), m.params[j].icit)),
                    );
                    stitchwort_core::term::Branch {
                        names: m.params[f..].iter().map(|p| p.name.clone()).collect(),
                        body: Some(Rc::new(apps(Term::Def(*desc), args))),
                    }
                })
                .collect();
            let body = lams(
                &fixed_params,
                Term::Lam(
                    "r".into(),
                    Icit::Explicit,
                    Rc::new(Term::Case(0, req, branches.into())),
                    ProofMark::Unknown,
                ),
            );
            let id = kernel::declare_def(
                &mut self.kernel,
                &self.tables,
                &self.unit,
                &format!("{}.body", first.full).into(),
                &ty,
                false,
                false,
                span,
            )?;
            kernel::define_def(&mut self.kernel, &self.tables, id, &body)?;
            id
        };

        // The members themselves: `pfix (f.body ps) (g.request xs)`.
        let mut wrappers = Vec::new();
        for (k, m) in infos.iter().enumerate() {
            let d = m.params.len();
            let fixed_args = || (0..f).map(|i| (var(d, i), m.params[i].icit));
            let description = apps(Term::Def(body_id), fixed_args());
            let request = Term::ctor(req, k, (f..d).map(|j| var(d, j)).collect());
            let body = lams(
                &m.params,
                Term::app(
                    Term::app(
                        apps(
                            Term::Def(names.pfix),
                            [
                                (m.ops.clone(), Icit::Implicit),
                                (m.res.clone(), Icit::Implicit),
                                (req_at(d), Icit::Implicit),
                                (response_at(d), Icit::Implicit),
                            ],
                        ),
                        description,
                    ),
                    request,
                ),
            );
            wrappers.push((m.id, body));
        }
        kernel::define_group(&mut self.kernel, &self.tables, &wrappers)?;
        for (&(item, signature, _), id) in members.iter().zip(ids) {
            self.unit.module.item = Some(item);
            if let Err(d) = self.after_definition(signature, *id) {
                out.push((item, d));
            }
            out.extend(self.unit.warnings.drain(..).map(|w| (item, w)));
        }
        Ok(out)
    }

    /// A member's parameters (those its equations bind), and the arguments
    /// of the `Delay` it then returns.
    fn split_signature(&self, decl: &Decl, equations: &[Decl], id: DefId) -> Result<Member> {
        let Decl::Signature { name, .. } = decl else {
            unreachable!()
        };
        let g = &self.ev();
        let n = self.entry_params(id, equations)?;
        let mut params = Vec::new();
        let mut ty = g.def(id).ty_value().clone();
        for level in 0..n {
            let Value::Pi(x, icit, dom, cod, binder) = force(g, ty)? else {
                unreachable!("`entry_params` counted these")
            };
            params.push(Param {
                name: x,
                icit,
                ty: quote_internal(g, level, &dom)?,
            });
            ty = cod.open(g, level, binder)?;
        }
        let Value::Neutral(_, spine) = force(g, ty)? else {
            unreachable!("a partial member's result is a `Delay`")
        };
        let arg = |i: usize| -> Result<Term> {
            match &spine[i] {
                Elim::App(v, _) => Ok(quote_internal(g, n, v)?),
                Elim::J { .. } | Elim::Proj(..) => {
                    unreachable!("a `Delay` is applied to its arguments")
                }
            }
        };
        Ok(Member {
            id,
            name: name.text.clone(),
            full: g.def(id).name().clone(),
            span: name.span,
            params,
            ops: arg(0)?,
            res: arg(1)?,
            result: arg(2)?,
        })
    }

    /// Whether a parameter of type `ty` (with `level` variables in scope) is
    /// large: a type, a type family, or in a universe above `Type`. Those
    /// can't be packed into a request, so they must be fixed.
    fn is_large(&self, level: usize, ty: &Value) -> Result<bool> {
        let g = &self.ev();
        let (mut level, mut ty) = (level, ty.clone());
        loop {
            match force(g, ty)? {
                Value::Sort(_) => return Ok(true),
                Value::Pi(_, _, _, cod, binder) => {
                    ty = cod.open(g, level, binder)?;
                    level += 1;
                }
                Value::Data(d, _) => return Ok(matches!(g.data(d).sort(), Sort::Type(i) if i > 0)),
                _ => return Ok(false),
            }
        }
    }

    /// How many leading parameters are fixed: the members' leading large
    /// parameters, which must be the same for every member. Large
    /// parameters after the first ordinary one are refused.
    fn fixed_params(&self, infos: &[Member]) -> Result<usize> {
        let g = &self.ev();
        let mut counts = Vec::new();
        for m in infos {
            let mut env = Vec::new();
            let mut count = None;
            for (i, p) in m.params.iter().enumerate() {
                let ty = eval(g, &env, &p.ty)?;
                let large = self.is_large(i, &ty)?;
                match (large, count) {
                    (true, None) => {}
                    (false, None) => count = Some(i),
                    (true, Some(_)) => {
                        return Err(nonuniform_error(
                            m,
                            format!(
                                "`{}`'s parameter `{}` is a type (or a family of types), but it \
                                 comes after an ordinary parameter",
                                m.name, p.name
                            ),
                        )
                        .with_note(
                            "a partial recursive function's type parameters must come first: \
                             each recursive call passes them on unchanged",
                        ));
                    }
                    (false, Some(_)) => {}
                }
                env.push(Value::var_unmarked(i));
            }
            counts.push(count.unwrap_or(m.params.len()));
        }
        let f = counts[0];
        for (m, &c) in infos.iter().zip(&counts).skip(1) {
            let mut same = c == f;
            let mut env = Vec::new();
            for i in 0..f.min(c) {
                if !same {
                    break;
                }
                let a = eval(g, &env, &infos[0].params[i].ty)?;
                let b = eval(g, &env, &m.params[i].ty)?;
                same = infos[0].params[i].icit == m.params[i].icit
                    && stitchwort_core::value::conv(g, i, &a, &b)?;
                env.push(Value::var_unmarked(i));
            }
            if !same {
                return Err(nonuniform_error(
                    m,
                    format!(
                        "`{}` and `{}` call each other, so they must have the same type parameters",
                        infos[0].name, m.name
                    ),
                )
                .with_label(
                    infos[0].span,
                    format!("`{}` is declared here", infos[0].name),
                )
                .with_note(
                    "the members of a partial recursive group share their leading type \
                     parameters: write the same ones, in the same order, for each",
                ));
            }
        }
        Ok(f)
    }

    /// The members' row, which mustn't depend on their ordinary parameters
    /// and must be the same for each: its operations and results, in the
    /// context of the fixed parameters.
    fn shared_row(&self, infos: &[Member], f: usize) -> Result<(Term, Term)> {
        let g = &self.ev();
        let mut shared: Option<(Term, Term, Value, Value)> = None;
        for m in infos {
            let c = m.params.len() - f;
            if (0..c).any(|ix| m.ops.mentions(ix) || m.res.mentions(ix)) {
                return Err(nonuniform_error(
                    m,
                    format!("`{}`'s abilities depend on its arguments", m.name),
                )
                .with_note(
                    "a partial recursive function's abilities can depend only on its type \
                     parameters, since each recursive call runs with the same ones",
                ));
            }
            let env: Vec<Value> = (0..m.params.len()).map(Value::var_unmarked).collect();
            let ops = eval(g, &env, &m.ops)?;
            let res = eval(g, &env, &m.res)?;
            match &shared {
                None => {
                    shared = Some((
                        quote_internal(g, f, &ops)?,
                        quote_internal(g, f, &res)?,
                        ops,
                        res,
                    ));
                }
                Some((_, _, ops0, res0)) => {
                    let same = stitchwort_core::value::conv(g, f, ops0, &ops)?
                        && stitchwort_core::value::conv(g, f, res0, &res)?;
                    if !same {
                        return Err(Diagnostic::error(
                            "E-PARTIAL-NONUNIFORM",
                            format!(
                                "`{}` and `{}` call each other, so they must have the same \
                                 abilities",
                                infos[0].name, m.name
                            ),
                        )
                        .with_label(m.span, format!("`{}` is declared here", m.name))
                        .with_label(
                            infos[0].span,
                            format!("`{}` is declared here", infos[0].name),
                        )
                        .with_note(
                            "the members of a partial recursive group run as one loop, so their \
                             rows must list the same abilities",
                        ));
                    }
                }
            }
        }
        let (ops, res, _, _) = shared.expect("a group has members");
        Ok((ops, res))
    }

    /// The request type couldn't be defined: an argument can't be packed.
    fn unpackable(&self, infos: &[Member], f: usize, e: Diagnostic) -> Diagnostic {
        if crate::undo::fatal(&e) {
            return e;
        }
        let m = &infos[0];
        let names: Vec<String> = infos
            .iter()
            .flat_map(|m| m.params[f..].iter().map(|p| format!("`{}`", p.name)))
            .collect();
        nonuniform_error(
            m,
            format!(
                "the arguments of `{}`'s recursive calls can't be packed into a request",
                m.name
            ),
        )
        .with_note(format!(
            "each recursive call's arguments ({}) are packed into one value, which must be data \
             of type `Type`; the kernel said: {}",
            names.join(", "),
            e.message
        ))
    }

    /// A reference to a member in `body` (a description) that doesn't pass
    /// the fixed parameters on unchanged: non-uniform recursion.
    fn nonuniform(
        &self,
        body: &Term,
        recurs: &[DefId],
        infos: &[Member],
        f: usize,
        m: &Member,
    ) -> Option<Diagnostic> {
        if f == 0 {
            return None;
        }
        // A work list: the term, its binder depth, and whether it's the
        // function of an application (so its spine was checked already).
        let mut pending = vec![(body, 0usize, false)];
        while let Some((term, depth, in_head)) = pending.pop() {
            match term {
                Term::App(fun, arg, _) => {
                    if !in_head && let Some(d) = self.check_spine(term, depth, recurs, infos, f, m)
                    {
                        return Some(d);
                    }
                    pending.push((fun, depth, true));
                    pending.push((arg, depth, false));
                }
                Term::Loc(_, t) => pending.push((t, depth, in_head)),
                Term::Def(id) if !in_head && recurs.contains(id) => {
                    return self.check_spine(term, depth, recurs, infos, f, m);
                }
                _ => term.for_each_child(|t, under| pending.push((t, depth + under, false))),
            }
        }
        None
    }

    fn check_spine(
        &self,
        term: &Term,
        depth: usize,
        recurs: &[DefId],
        infos: &[Member],
        f: usize,
        m: &Member,
    ) -> Option<Diagnostic> {
        let (head, args) = term.spine();
        let Term::Def(id) = head else {
            return None;
        };
        let k = recurs.iter().position(|r| r == id)?;
        let uniform = args.len() >= f
            && args[..f]
                .iter()
                .enumerate()
                .all(|(i, a)| matches!(a.strip_loc(), Term::Var(ix) if *ix + i + 1 == depth));
        if uniform {
            return None;
        }
        Some(
            nonuniform_error(
                m,
                format!(
                    "`{}` calls `{}` with different type parameters",
                    m.name, infos[k].name
                ),
            )
            .with_note(
                "a partial recursive function's recursive calls must pass its type parameters on \
                 unchanged (non-uniform recursion, which changes them, isn't supported)",
            ),
        )
    }
}

fn nonuniform_error(m: &Member, message: String) -> Diagnostic {
    Diagnostic::error("E-PARTIAL-NONUNIFORM", message)
        .with_label(m.span, format!("`{}` is declared here", m.name))
}
