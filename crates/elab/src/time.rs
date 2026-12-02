//! Derived time functions (docs/proposals/cost-bounds.md §5 option A, stage
//! 2): `f.time` takes `f`'s parameters and returns the number of calls
//! `f` makes on them, in the unit of §6.1 that `reference::count_calls`
//! counts: one for the call of `f` itself, plus the time of each call its
//! body makes on the path taken.
//!
//! **How it's made.** From the kernel's checked body, not the source:
//! `f.time` has `f`'s case tree, and each leaf `e` becomes `1 + T(e)`,
//! where `T` sums the calls `e` makes, arguments included, in a strict
//! evaluation: a `let` adds its value's time once and keeps the `let` so
//! later costs can use it; a constructor, a projection or a cast adds its
//! parts'; a variable, a literal, a type, a proof, an argument for a proof
//! parameter, a constant (computed once by the runtimes, so no use of it
//! pays) or a lambda adds nothing (a closure is charged where it is
//! called). The glue of an `if` or a comparison (`Env::is_if_glue`:
//! `Bool.ifThenElse`, `Decidable.elim`, a decision built without a case)
//! is compiled away by the runtimes, so like a helper it adds only what it
//! calls. A call of `g` with
//! all its arguments adds `g.time` on them (made first, on demand), a
//! native adds 1 (stage 4 gives natives the runtime's charges), and a
//! member of `f`'s own group adds that member's `.time`, so the time
//! functions form the same group, recurse where the originals do, and the
//! kernel's termination check accepts them for the same reason. Each is
//! an ordinary definition the kernel checks: a wrong derivation gives a
//! wrong count, never an unsound logic, and the audit
//! (`crates/driver/tests/proofs/cost_audit.rs`) compares the two.
//!
//! **Function parameters** (stage 3). A function parameter `p` gets a
//! cost parameter `pTime`, after all the original ones, with `p`'s
//! parameters and `Nat` for its result: what one call of `p` costs. A call
//! `p a` adds `pTime a`. A caller passes, for a lambda, a lambda returning
//! its body's cost, and for its own function parameter, that one's cost
//! parameter. A call of a function that is neither (one from data, a
//! dictionary's method) is refused. So `List.map.time xs f fTime` is
//! `xs.sumBy fTime + xs.length + 1` (std `List.mapTimeIs`).
//!
//! **Effect rows.** An effect-polymorphic definition (`List.map`, whose
//! `f: a → {e} b`) is timed in a pure use, as the runtimes specialise it
//! (`crates/rt/src/specialise.rs`): its row parameters are the empty row
//! and its divergence indices `Total`, in the body and in the cost
//! parameters' types, and the row eliminators (`Env::row_glue`: `bindIn
//! row c k` is `k c`, `doneIn row v` is `v`) are no calls, as the counter
//! has them. `f.time` keeps the row parameters, unused, so it is applied
//! as `f` is.
//!
//! **Helpers.** A lifted helper (`f.%match1`, any `.%` name) is part of
//! its caller's call, as the counter has it: its time function has no
//! `1 +`. A `decreasing` definition `f` runs, at run time, as its step
//! `f.%step x (y => f y)` (`reference::counted_body` counts it the same
//! way), so each recursive call is a call of `f`. The kernel's `f` is a
//! wrapper over the fuelled `f.%go`, whose time function is structural on
//! the fuel as `f.%go` is; the `1 +` is on `f.%step.time`, once per step,
//! and `f.time` is `f.%go.time` on the wrapper's arguments without the
//! measure's cost, which nothing pays at run time. `f.%step` takes the
//! recursion as a function parameter, `%rec`, and `f.%go.time` passes its
//! cost.
//!
//! **When.** On demand: before a declaration is checked, the time
//! functions it names (`f.time`, as a name or a field of `f`) are made
//! ([`Elaborator::ensure_named_times`]), then kept in scope under that key.
//! A session that never names one pays nothing. The callees' are made
//! first, so naming `f.time` may make several.
//!
//! **A function value** (`def f: A → B := g ∘ h`; L6 of
//! `docs/proposals/aoc-2026-bounds.md`). When a definition's type, past its
//! arity (the lambdas of its body), still has arrows, `f.time` takes those
//! eta parameters after `f`'s own and before the cost parameters, and each
//! leaf is costed as the application `leaf x…`. A constant (arity 0) isn't a
//! call, so it adds no `1 +`: `f.time x` is `Function.compose`'s time (1 plus
//! both calls), which the runtimes count as `g ∘ h` applied. A definition with
//! parameters is a call and keeps its `1 +`. A named function passed as a
//! function argument (`g`, `h`) is charged by its own time function
//! ([`Walk::named_function_cost`]); one applied to explicit arguments isn't.
//!
//! **Not made** (`E-NO-TIME` when named, with the reason): theorems; a
//! definition, or one it calls, whose result is a function taking a
//! function, or a
//! computation with abilities in its row, or that calls a function it
//! wasn't given as a parameter; one not yet checked. Handled effects are
//! out of scope (§6.3).

use std::rc::Rc;

use num_bigint::BigUint;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::{Branch, NumArm};
use stitchwort_core::{DefId, Icit, Name, ProofMark, Term};
use stitchwort_syntax::ast::{self, Decl};
use stitchwort_syntax::{Diagnostic, Span};

use crate::{Elaborator, Global, kernel};

/// The suffix of a derived time function's name.
pub(crate) const SUFFIX: &str = "time";

/// Why a time function can't be made, for `E-NO-TIME`.
type Why = String;

/// One definition of the group being derived.
struct Member {
    id: DefId,
    /// Its time function, once declared.
    time: Option<DefId>,
    /// Its parameters: the original's, from its type.
    params: Vec<(Name, Icit, Rc<Term>, ProofMark)>,
    /// The parameters of the function value the body evaluates to, after
    /// the original ones: `def f: A → B := g ∘ h` has none of its own, and
    /// `f.time` takes the `A` ([`Self::eta`]).
    eta: Vec<(Name, Icit, Rc<Term>, ProofMark)>,
    /// The parameters that are functions (a helper's `%rec`), each of
    /// which gets a cost parameter after all the original ones, in order.
    functions: Vec<usize>,
    /// It is a call in the counter's unit: its time adds 1.
    counted: bool,
    /// A `decreasing` definition's wrapper over its `f.%go`.
    wrapper: bool,
}

/// How a call to `id` is charged: by its time function (with the
/// positions of its function parameters), or as one native call.
enum Callee {
    Time(DefId, Vec<usize>),
    Native,
    Free,
}

impl Elaborator {
    /// The time functions a group of declarations names (`f.time`, written
    /// as a name), made before the group is checked, since checking can't
    /// add definitions. One that can't be made is recorded with why, for
    /// the error where it is named ([`no_time`]).
    pub(crate) fn ensure_named_times(&mut self, members: &[(usize, &Decl, &[Decl])]) {
        let mut owners = Vec::new();
        for (_, decl, equations) in members {
            for (r, _) in crate::module::decl_refs(decl, equations) {
                // `f.time` as one name, or as a field of `f`.
                let written = match r {
                    crate::module::Ref::Name(name) => name.text.clone(),
                    crate::module::Ref::Dot(owner, field, None) if field == SUFFIX => {
                        format!("{}.{SUFFIX}", owner.text)
                    }
                    _ => continue,
                };
                if let Some(id) = self.named_time_owner(&written)
                    && !owners.contains(&id)
                {
                    owners.push(id);
                }
            }
        }
        for id in owners {
            if self.caches.time_skips.borrow().contains_key(&id) {
                continue;
            }
            if let Err(why) = self.time_of(id, &mut Vec::new()) {
                self.caches.time_skips.borrow_mut().insert(id, why);
            }
        }
    }

    /// Makes `f.time` for the definition `owner` names (as source would,
    /// in the current scope), for a caller outside a module: the cost
    /// audit. `E-NO-TIME` if it can't be made.
    pub fn make_time(&mut self, owner: &str) -> std::result::Result<(), Diagnostic> {
        let written = format!("{owner}.{SUFFIX}");
        let Some(id) = self.named_time_owner(&written) else {
            return Ok(());
        };
        self.time_of(id, &mut Vec::new())
            .map(|_| ())
            .map_err(|why| no_time_error(self, id, Span::NOWHERE, &why))
    }

    /// The definition `written` names the time function of, if it names
    /// one not made yet: `f.time` for a function `f` (a constant's `.time`
    /// is a dot call on its value).
    fn named_time_owner(&self, written: &str) -> Option<DefId> {
        let owner = written.strip_suffix(SUFFIX)?.strip_suffix('.')?;
        let crate::scope::Resolved::Found {
            global: Global::Def(id),
            rest,
            ..
        } = self.resolve(owner)
        else {
            return None;
        };
        let missing = self.scope.get(&self.time_key(id)).is_none();
        let def = self.kernel.def(id);
        let takes = def.arity() > 0 || is_function(def.ty());
        (rest.is_empty() && missing && takes).then_some(id)
    }

    /// The key a definition's time function is in scope under.
    fn time_key(&self, id: DefId) -> String {
        format!("{}.{SUFFIX}", self.def_key(id))
    }

    fn time_of(
        &mut self,
        owner: DefId,
        making: &mut Vec<DefId>,
    ) -> std::result::Result<DefId, Why> {
        if let Some(Global::Def(t)) = self.scope.get(&self.time_key(owner)).map(|(g, _)| g) {
            return Ok(t);
        }
        // One level per callee not yet made, down a chain of calls.
        nesting(self)?;
        if making.contains(&owner) {
            return Err(format!(
                "`{}` is reached again while its time is being made",
                self.kernel.def(owner).name()
            ));
        }
        let def = self.kernel.def(owner);
        if def.state() != stitchwort_core::globals::State::Final {
            return Err(format!("`{}` isn't checked yet", def.name()));
        }
        let ids: Vec<DefId> = match def.group() {
            Some(group) => group.to_vec(),
            None => vec![owner],
        };
        making.extend(&ids);
        let mut members = Vec::new();
        for &id in &ids {
            members.push(self.member(id)?);
        }
        // The callees outside the group first: their time functions are
        // final before this group's are checked.
        let mut callees = Vec::new();
        for m in &members {
            let body = self
                .kernel
                .def(m.id)
                .computing_body()
                .cloned()
                .expect("final");
            collect_callees(self, &body, &mut callees)?;
            if !m.eta.is_empty() {
                collect_leaf_heads(self, body.peel_lams(m.params.len()), &mut callees)?;
            }
        }
        for callee in callees {
            if ids.contains(&callee) || !self.charged_by_time(callee) {
                continue;
            }
            self.time_of(callee, making).map_err(|why| {
                format!(
                    "it calls `{}`, whose time isn't made: {why}",
                    self.kernel.def(callee).name()
                )
            })?;
        }
        // The bodies first with a stand-in for each member's time function,
        // so that a refusal leaves no declared definition without a body.
        for m in &mut members {
            m.time = Some(DefId(usize::MAX));
        }
        for m in &members {
            self.time_body(m, &members)?;
        }
        for m in &mut members {
            m.time = Some(self.declare_time(m)?);
        }
        let mut bodies = Vec::new();
        for m in &members {
            bodies.push((m.time.unwrap(), self.time_body(m, &members)?));
        }
        kernel::define_group(&mut self.kernel, &self.tables, &bodies)
            .map_err(|d| format!("the kernel refused it: {}", d.message))?;
        for m in &members {
            let time = m.time.unwrap();
            if let Some(item) = self.unit.module.item {
                self.unit.module.note_def(time, item);
            }
            let key = self.time_key(m.id);
            let span = self.kernel.def(m.id).span();
            self.scope.insert(&key, Global::Def(time), span, false);
            self.tables.helper_keys.add(key);
        }
        making.retain(|id| !ids.contains(id));
        Ok(members
            .iter()
            .find(|m| m.id == owner)
            .unwrap()
            .time
            .unwrap())
    }

    /// Whether a call of `id` is charged by a time function of its own.
    fn charged_by_time(&self, id: DefId) -> bool {
        let def = self.kernel.def(id);
        !def.proof()
            && !def.ty().is_type_former_type()
            && def.arity() > 0
            && !self.kernel.env.builtins().has_native(id)
            && self.kernel.env.row_glue(id).is_none()
    }

    /// Reads `id`'s parameters off its type, refusing what time functions
    /// don't cover. A function parameter `p` gets a cost parameter, `pTime`.
    fn member(&self, id: DefId) -> std::result::Result<Member, Why> {
        let def = self.kernel.def(id);
        let name = def.name().to_string();
        if def.proof() {
            return Err(format!(
                "`{name}` is a proof: a proof is never computed, so it costs nothing"
            ));
        }
        if def.computing_body().is_none() {
            return Err(format!("`{name}` has no body to count"));
        }
        let helper = name.contains(".%");
        let mut params = Vec::new();
        let mut functions = Vec::new();
        let mut ty = def.ty().strip_loc();
        for k in 0..def.arity() {
            let Term::Pi(x, icit, dom, cod, mark) = ty else {
                return Err(format!("`{name}`'s type doesn't show its parameters"));
            };
            if is_function(dom) {
                functions.push(k);
            }
            params.push((x.clone(), *icit, dom.clone(), *mark));
            ty = cod.strip_loc();
        }
        // A function value the body evaluates to (`g ∘ h`): `f.time` is
        // taken on its arguments too, as if its body were `x => (body) x`.
        // A lambda body's own parameters are already in the arity.
        let mut eta = Vec::new();
        while let Term::Pi(x, icit, dom, cod, mark) = ty {
            if helper || is_function(dom) {
                return Err(format!(
                    "`{name}` returns a function, whose cost depends on where it's called"
                ));
            }
            eta.push((x.clone(), *icit, dom.clone(), *mark));
            ty = cod.strip_loc();
        }
        if !eta.is_empty() && matches!(ty, Term::Sort(_)) {
            return Err(format!(
                "`{name}` returns a type former, which is never computed"
            ));
        }
        let comp = self.kernel.env.registry().data(Builtin::Comp);
        if let Term::Data(d, _) = ty
            && Some(*d) == comp
        {
            return Err(format!(
                "`{name}` performs abilities: its cost depends on the handler, and time \
                 functions cover pure definitions only"
            ));
        }
        let wrapper = !helper
            && def
                .own_run_body()
                .is_some_and(|run| runs_step(&name, def.arity(), run, &self.kernel));
        if wrapper && !eta.is_empty() {
            return Err(format!(
                "`{name}` is `decreasing` and returns a function, whose cost depends on \
                 where it's called"
            ));
        }
        Ok(Member {
            id,
            time: None,
            params,
            eta,
            functions,
            // A constant (arity 0) isn't a call: its time is its value's,
            // on the eta parameters.
            counted: !wrapper
                && def.arity() > 0
                && (!helper || name.ends_with(".%step"))
                && !self.kernel.env.is_if_glue(id),
            wrapper,
        })
    }

    /// Declares `m`'s time function: `m`'s parameters, then a cost function
    /// for each function parameter, to `Nat`.
    fn declare_time(&mut self, m: &Member) -> std::result::Result<DefId, Why> {
        let g = &self.ev();
        let n = m.params.len();
        let nat = self.nat()?;
        let mut binders: Vec<(Name, Icit, Term, ProofMark)> = (m.params.iter().chain(&m.eta))
            .map(|(x, i, t, mark)| (x.clone(), *i, (**t).clone(), *mark))
            .collect();
        for (j, &k) in m.functions.iter().enumerate() {
            let (x, _, dom, _) = &m.params[k];
            // `dom` is in the context of the parameters before `k`; here it
            // is after all `n`, the eta parameters and the `j` cost
            // parameters before it.
            let shifted = dom
                .shift(g, n + m.eta.len() - k + j, 0)
                .map_err(|d| d.to_string())?;
            binders.push((
                format!("{x}Time").into(),
                Icit::Explicit,
                with_codomain(&shifted, &nat),
                ProofMark::NotProof,
            ));
        }
        // A pure use: the row parameters' constants in the later types, so
        // a function parameter's `{e} b` is `b` ([`Self::pure_rows`]).
        for (pos, binder) in binders.iter_mut().enumerate() {
            let (at, k_end) = if pos < n { (0, pos) } else { (pos - n, n) };
            binder.2 = self.pure_rows(m, binder.2.clone(), at, k_end)?;
        }
        let ty = binders.iter().rev().fold(nat, |cod, (x, i, dom, mark)| {
            Term::Pi(x.clone(), *i, Rc::new(dom.clone()), Rc::new(cod), *mark)
        });
        let def = self.kernel.def(m.id);
        let name: Name = format!("{}.{SUFFIX}", def.name()).into();
        let path: Name = format!("{}.{SUFFIX}", def.path()).into();
        let span = def.span();
        kernel::declare_def_at(&mut self.kernel, &self.tables, &name, &path, &ty, span)
            .map_err(|d| format!("its type was refused: {}", d.message))
    }

    fn nat(&self) -> std::result::Result<Term, Why> {
        let nat = (self.kernel.env.registry().data(Builtin::Nat)).ok_or("no `Nat`")?;
        Ok(Term::data(nat, Vec::new()))
    }

    /// `m`'s time function's body: its parameters and cost parameters
    /// bound, then `m`'s case tree with each leaf's cost.
    fn time_body(&self, m: &Member, group: &[Member]) -> std::result::Result<Term, Why> {
        let def = self.kernel.def(m.id);
        let body = def.computing_body().cloned().expect("final");
        let n = m.params.len();
        let c = m.functions.len();
        let e = m.eta.len();
        let tree = body.peel_lams(n);
        let tree = if c + e > 0 {
            tree.shift(&self.ev(), c + e, 0)
                .map_err(|d| d.to_string())?
        } else {
            tree.clone()
        };
        let tree = self.pure_rows(m, tree, c + e, n)?;
        let walk = Walk {
            e: self,
            m,
            group,
            n,
            c,
        };
        let tree = walk.tree(&tree, 0)?;
        let mut names: Vec<(Name, Icit, ProofMark)> = (m.params.iter().chain(&m.eta))
            .map(|(x, i, _, mark)| (x.clone(), *i, *mark))
            .collect();
        for &k in &m.functions {
            names.push((
                format!("{}Time", m.params[k].0).into(),
                Icit::Explicit,
                ProofMark::NotProof,
            ));
        }
        Ok(names.into_iter().rev().fold(tree, |body, (x, i, mark)| {
            Term::Lam(x, i, Rc::new(body), mark)
        }))
    }
}

impl Elaborator {
    /// The effect-row parameters of `m` (`[e: Effects]`) and its divergence
    /// indices, by position, each with the constant a pure use gives it:
    /// the empty row, and `Total`.
    fn row_constants(&self, m: &Member) -> Vec<(usize, Term)> {
        let registry = self.kernel.env.registry();
        let constants = [
            (
                registry.data(Builtin::Row),
                registry.ctor(Builtin::RowEmpty),
            ),
            (
                registry.data(Builtin::Divergence),
                registry.ctor(Builtin::DivTotal),
            ),
        ];
        let mut out = Vec::new();
        for (k, (_, _, ty, _)) in m.params.iter().enumerate() {
            if let Term::Data(d, args) = ty.strip_loc()
                && args.is_empty()
                && let Some(&(_, Some((cd, ci)))) =
                    (constants.iter()).find(|(data, _)| *data == Some(*d))
            {
                out.push((k, Term::Ctor(cd, ci, Vec::new())));
            }
        }
        out
    }

    /// `term`, in a context whose `at` innermost variables follow `m`'s
    /// parameters, with each row parameter its pure constant
    /// ([`Self::row_constants`]): a pure use, as the runtimes specialise it
    /// (`crates/rt/src/specialise.rs`). So the time of an effect-polymorphic
    /// definition is its time with pure callbacks, and its row eliminators
    /// are their pure reducts ([`Walk::row_glue_cost`]): `let x := comp`
    /// is typed because `comp`'s `{e} b` is then `b`. `k_end` is how many of
    /// the parameters are in scope (all of them in the body).
    fn pure_rows(
        &self,
        m: &Member,
        term: Term,
        at: usize,
        k_end: usize,
    ) -> std::result::Result<Term, Why> {
        let mut term = term;
        for (k, value) in self.row_constants(m) {
            if k >= k_end {
                continue;
            }
            let ix = at + (k_end - 1 - k);
            term = (term.replace_free(&self.ev(), ix, &value))
                .map_err(|d| d.to_string())?
                .ok_or_else(|| {
                    format!(
                        "it matches on its effect row or divergence index `{}`",
                        m.params[k].0
                    )
                })?;
        }
        Ok(term)
    }
}

impl Elaborator {
    /// [`pure_glue_rows`], for the audit's tests: which of `args` are rows,
    /// or why a call of the eliminator `id` on them isn't free.
    pub fn pure_glue_rows(
        &self,
        id: DefId,
        args: &[&Term],
    ) -> std::result::Result<Vec<bool>, String> {
        pure_glue_rows(self, id, args)
    }
}

/// For a call of the effect-row eliminator `id` on `args`, which of them are
/// its rows and divergence indices; an error unless it is applied to
/// exactly its parameters with each of those the pure one (the empty row,
/// `Total`), the only use in which it is free ([`Walk::row_glue_cost`]).
fn pure_glue_rows(
    e: &Elaborator,
    id: DefId,
    args: &[&Term],
) -> std::result::Result<Vec<bool>, Why> {
    let def = e.kernel.def(id);
    let name = def.name();
    if args.len() != def.arity() {
        return Err(format!(
            "it applies `{name}` to {} arguments where it takes {}",
            args.len(),
            def.arity()
        ));
    }
    let registry = e.kernel.env.registry();
    let pure = [
        (
            registry.data(Builtin::Row),
            registry.ctor(Builtin::RowEmpty),
        ),
        (
            registry.data(Builtin::Divergence),
            registry.ctor(Builtin::DivTotal),
        ),
    ];
    let mut ty = def.ty().strip_loc();
    let mut rows = Vec::new();
    for (k, arg) in args.iter().enumerate() {
        let Term::Pi(_, _, dom, cod, _) = ty else {
            return Err(format!(
                "it applies `{name}` to more arguments than its type has"
            ));
        };
        let expected = match dom.strip_loc() {
            Term::Data(d, _) => pure.iter().find(|(data, _)| *data == Some(*d)),
            _ => None,
        };
        if let Some((_, ctor)) = expected {
            let is_pure = matches!(
                (arg.strip_loc(), ctor),
                (Term::Ctor(d, c, xs), Some((cd, ci))) if d == cd && c == ci && xs.is_empty()
            );
            if !is_pure {
                return Err(format!(
                    "it applies `{name}` at an effect row or divergence index that isn't the \
                     pure one (argument {}), where it does work of its own",
                    k + 1
                ));
            }
        }
        rows.push(expected.is_some());
        ty = cod.strip_loc();
    }
    Ok(rows)
}

/// Whether `run`, the run body of `name` (of `arity` parameters), calls its
/// own `name.%step`: `name` is a `decreasing` definition (as
/// `reference::runs_step` tells it).
fn runs_step(name: &str, arity: usize, run: &Term, g: &stitchwort_core::Kernel) -> bool {
    let mut head = run.peel_lams(arity);
    while let Term::App(f, _, _) | Term::Loc(_, f) = head {
        head = f;
    }
    let step = format!("{name}.%step");
    matches!(head, Term::Def(id) if &**g.def(*id).name() == step.as_str())
}

/// Whether a parameter's type is a function's: a `Pi` that ends in data,
/// not a type former (`Type → Type`).
fn is_function(ty: &Term) -> bool {
    let mut t = ty.strip_loc();
    let mut arrows = 0;
    while let Term::Pi(_, _, _, cod, _) = t {
        arrows += 1;
        t = cod.strip_loc();
    }
    arrows > 0 && !matches!(t, Term::Sort(_))
}

/// Which parameters in the type `ty`'s `Pi`s are functions.
fn function_positions(ty: &Term) -> Vec<bool> {
    let mut out = Vec::new();
    let mut t = ty.strip_loc();
    while let Term::Pi(_, _, dom, cod, _) = t {
        out.push(is_function(dom));
        t = cod.strip_loc();
    }
    out
}

/// Which of the first `n` parameters of a definition of type `ty` are
/// proofs.
fn proof_params(ty: &Term, n: usize) -> Vec<bool> {
    let mut out = Vec::with_capacity(n);
    let mut t = ty.strip_loc();
    while out.len() < n {
        match t {
            Term::Pi(_, _, _, cod, mark) => {
                out.push(mark.is_proof());
                t = cod.strip_loc();
            }
            _ => out.push(false),
        }
    }
    out
}

/// `ty`, a `Pi`, with its final codomain replaced by `nat` (closed).
fn with_codomain(ty: &Term, nat: &Term) -> Term {
    let mut binders = Vec::new();
    let mut t = ty.strip_loc();
    while let Term::Pi(x, i, dom, cod, mark) = t {
        binders.push((x, i, dom, mark));
        t = cod.strip_loc();
    }
    binders
        .into_iter()
        .rev()
        .fold(nat.clone(), |cod, (x, i, dom, mark)| {
            Term::Pi(x.clone(), *i, dom.clone(), Rc::new(cod), *mark)
        })
}

/// The head and arguments of an application, locations and annotations
/// peeled off the head.
fn spine(term: &Term) -> (&Term, Vec<(&Rc<Term>, Icit)>) {
    let mut args = Vec::new();
    let mut head = term;
    loop {
        match head {
            Term::Loc(_, t) | Term::Ann(t, _) => head = t,
            Term::App(f, a, icit) => {
                args.push((a, *icit));
                head = f;
            }
            _ => break,
        }
    }
    args.reverse();
    (head, args)
}

/// The head of the application `term` with `n` arguments if it is an
/// annotated lambda of exactly `n` parameters whose type has exactly `n`
/// arrows: its parameters, body and type.
#[allow(clippy::type_complexity)]
fn annotated_lambda(term: &Term, n: usize) -> Option<(Vec<(Name, Icit, ProofMark)>, &Term, &Term)> {
    let mut head = term;
    loop {
        match head {
            Term::Loc(_, t) => head = t,
            Term::App(f, _, _) => head = f,
            _ => break,
        }
    }
    let Term::Ann(lam, ty) = head else {
        return None;
    };
    let mut names = Vec::new();
    let mut body = lam.strip_loc();
    while let Term::Lam(x, i, b, mark) = body {
        names.push((x.clone(), *i, *mark));
        body = b.strip_loc();
    }
    let mut arrows = 0;
    let mut t = ty.strip_loc();
    while let Term::Pi(_, _, _, cod, _) = t {
        arrows += 1;
        t = cod.strip_loc();
    }
    (n > 0 && names.len() == n && arrows == n).then_some((names, body, ty))
}

/// One level of a walk over a term or down a chain of callees: refused
/// once the walk has used the stack it may.
fn nesting(e: &Elaborator) -> std::result::Result<(), Why> {
    (e.kernel.machine.budget)
        .nesting(PASS)
        .map_err(|r| r.to_string())
}

const PASS: &str = "time function derivation";

/// The definitions that are the leaves of `tree` (the function values an
/// eta-expanded definition applies, `bump` in `def f: Nat → Nat := bump`),
/// which [`collect_callees`] misses as they aren't applied in the body.
fn collect_leaf_heads(
    e: &Elaborator,
    tree: &Term,
    out: &mut Vec<DefId>,
) -> std::result::Result<(), Why> {
    nesting(e)?;
    match tree {
        Term::Loc(_, t) => collect_leaf_heads(e, t, out),
        Term::Case(_, _, branches) => {
            for b in branches.iter().filter_map(|b| b.body.as_ref()) {
                collect_leaf_heads(e, b, out)?;
            }
            Ok(())
        }
        Term::NumCase(_, arms, default) => {
            for a in arms.iter() {
                collect_leaf_heads(e, &a.body, out)?;
            }
            collect_leaf_heads(e, default, out)
        }
        leaf => {
            if let (Term::Def(id), _) = spine(leaf)
                && e.charged_by_time(*id)
                && !out.contains(id)
            {
                out.push(*id);
            }
            Ok(())
        }
    }
}

/// Every definition at the head of an application in `term`.
fn collect_callees(
    e: &Elaborator,
    term: &Term,
    out: &mut Vec<DefId>,
) -> std::result::Result<(), Why> {
    nesting(e)?;
    if let Term::App(..) = term.strip_loc() {
        let (head, args) = spine(term.strip_loc());
        if let Term::Def(id) = head
            && !out.contains(id)
        {
            out.push(*id);
        }
        // A named function passed as a function argument is charged by its
        // own time function ([`Walk::named_function_cost`]), made first.
        let positions = match head {
            Term::Def(id) if e.charged_by_time(*id) => function_positions(e.kernel.def(*id).ty()),
            _ => Vec::new(),
        };
        for (k, (a, _)) in args.into_iter().enumerate() {
            if positions.get(k) == Some(&true)
                && let (Term::Def(g), given) = spine(&**a)
                && given.iter().all(|(_, icit)| *icit != Icit::Explicit)
                && e.charged_by_time(*g)
                && !out.contains(g)
            {
                out.push(*g);
            }
            collect_callees(e, a, out)?;
        }
        if !matches!(head, Term::Def(_)) {
            collect_callees(e, head, out)?;
        }
        return Ok(());
    }
    match term {
        Term::Loc(_, t) | Term::Ann(t, _) | Term::Lam(_, _, t, _) | Term::Proj(_, _, t) => {
            collect_callees(e, t, out)?
        }
        Term::Ctor(_, _, args) | Term::Quot(_, args, _, _) => {
            for a in args.iter() {
                collect_callees(e, a, out)?;
            }
        }
        Term::Let(_, _, v, b, _, _) => {
            collect_callees(e, v, out)?;
            collect_callees(e, b, out)?;
        }
        Term::J(_, base, _, _) => collect_callees(e, base, out)?,
        Term::Case(_, _, branches) => {
            for b in branches.iter().filter_map(|b| b.body.as_ref()) {
                collect_callees(e, b, out)?;
            }
        }
        Term::NumCase(_, arms, default) => {
            for a in arms.iter() {
                collect_callees(e, &a.body, out)?;
            }
            collect_callees(e, default, out)?;
        }
        _ => {}
    }
    Ok(())
}

/// Builds one member's time function's tree. Depth `d` is the binders
/// below the tree's root (fields, `let`s, lambdas); at the root are the
/// `n` original parameters and then the `c` cost parameters.
struct Walk<'a> {
    e: &'a Elaborator,
    m: &'a Member,
    group: &'a [Member],
    n: usize,
    c: usize,
}

impl Walk<'_> {
    fn tree(&self, term: &Term, d: usize) -> std::result::Result<Term, Why> {
        nesting(self.e)?;
        match term {
            Term::Loc(s, t) => Ok(Term::Loc(*s, Rc::new(self.tree(t, d)?))),
            Term::Case(ix, data, branches) => {
                let branches = (branches.iter())
                    .map(|b| {
                        Ok(Branch {
                            names: b.names.clone(),
                            body: match &b.body {
                                Some(body) => Some(Rc::new(self.tree(body, d + b.names.len())?)),
                                None => None,
                            },
                        })
                    })
                    .collect::<std::result::Result<Vec<_>, Why>>()?;
                Ok(Term::Case(*ix, *data, branches.into()))
            }
            Term::NumCase(ix, arms, default) => {
                let arms = (arms.iter())
                    .map(|a| {
                        Ok(NumArm {
                            value: a.value.clone(),
                            body: Rc::new(self.tree(&a.body, d)?),
                        })
                    })
                    .collect::<std::result::Result<Vec<_>, Why>>()?;
                Ok(Term::NumCase(
                    *ix,
                    arms.into(),
                    Rc::new(self.tree(default, d)?),
                ))
            }
            leaf if self.m.wrapper => self.wrapper_leaf(leaf),
            leaf => {
                // The eta parameters, applied: the cost of the function
                // value's call on them (`g ∘ h` applied is a call of `∘`).
                let e = self.m.eta.len();
                let applied = (self.m.eta.iter().enumerate()).fold(
                    leaf.clone(),
                    |f, (i, (_, icit, _, _))| {
                        let x = Term::Var(d + self.c + (e - 1 - i));
                        Term::App(Rc::new(f), Rc::new(x), *icit)
                    },
                );
                let cost = self.cost(&applied, d)?;
                Ok(if self.m.counted {
                    self.plus(Some(number(1)), cost).unwrap()
                } else {
                    cost.unwrap_or_else(|| number(0))
                })
            }
        }
    }

    /// A `decreasing` wrapper's leaf, `f.%go fuel x… proof`: its fuelled
    /// helper's time on the same arguments. The fuel's measure isn't
    /// charged: at run time `f` runs its step directly.
    fn wrapper_leaf(&self, leaf: &Term) -> std::result::Result<Term, Why> {
        let (head, args) = spine(leaf.strip_loc());
        let Term::Def(go) = head else {
            return Err("its `decreasing` body isn't a call of its fuelled helper".into());
        };
        let Callee::Time(time, functions) = self.callee(*go)? else {
            return Err("its `decreasing` body isn't a call of its fuelled helper".into());
        };
        if !functions.is_empty() {
            return Err("its fuelled helper takes a function".into());
        }
        Ok(args.into_iter().fold(Term::Def(time), |f, (a, icit)| {
            Term::App(Rc::new(f), a.clone(), icit)
        }))
    }

    /// How a call of `id` is charged.
    fn callee(&self, id: DefId) -> std::result::Result<Callee, Why> {
        let g = &self.e.kernel;
        let def = g.def(id);
        if def.proof() || def.arity() == 0 {
            return Ok(Callee::Free);
        }
        if g.env.builtins().has_native(id) {
            // A native `if` glue's work is the test the runtime makes,
            // charged where the test is computed.
            if g.env.is_if_glue(id) {
                return Ok(Callee::Free);
            }
            return Ok(Callee::Native);
        }
        if let Some(m) = self.group.iter().find(|m| m.id == id) {
            return Ok(Callee::Time(m.time.unwrap(), m.functions.clone()));
        }
        match self.e.scope.get(&self.e.time_key(id)) {
            Some((Global::Def(t), _)) => {
                let functions = (self.e.member(id)?).functions;
                Ok(Callee::Time(t, functions))
            }
            _ => Err(format!("`{}`'s time isn't made", def.name())),
        }
    }

    fn plus(&self, a: Option<Term>, b: Option<Term>) -> Option<Term> {
        match (a, b) {
            (None, b) => b,
            (a, None) => a,
            (Some(a), Some(b)) => {
                let add = self.e.kernel.env.registry().def(Builtin::Add)?;
                Some(Term::App(
                    Rc::new(Term::App(
                        Rc::new(Term::Def(add)),
                        Rc::new(a),
                        Icit::Explicit,
                    )),
                    Rc::new(b),
                    Icit::Explicit,
                ))
            }
        }
    }

    /// Which original parameter variable `ix` at depth `d` is, if it is
    /// one.
    fn param(&self, ix: usize, d: usize) -> Option<usize> {
        let r = (ix.checked_sub(d)?)
            .checked_sub(self.c)?
            .checked_sub(self.m.eta.len())?;
        (r < self.n).then(|| self.n - 1 - r)
    }

    /// The cost parameter of original parameter `k`, at depth `d`.
    fn cost_var(&self, k: usize, d: usize) -> Option<Term> {
        let j = self.m.functions.iter().position(|&f| f == k)?;
        Some(Term::Var(d + self.c - 1 - j))
    }

    /// The calls a strict evaluation of `term` makes, at depth `d`: `None`
    /// for none.
    fn cost(&self, term: &Term, d: usize) -> std::result::Result<Option<Term>, Why> {
        nesting(self.e)?;
        match term {
            Term::Loc(_, t) | Term::Ann(t, _) | Term::Proj(_, _, t) => self.cost(t, d),
            Term::Var(_)
            | Term::Def(_)
            | Term::Data(..)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Pi(..)
            | Term::Eq(..)
            | Term::Refl
            | Term::Meta(_) => Ok(None),
            Term::Ctor(_, _, args) => self.costs(args.iter().map(|a| &**a), d),
            Term::J(_, base, _, mark) => {
                if mark.is_proof() {
                    Ok(None)
                } else {
                    self.cost(base, d)
                }
            }
            Term::Let(x, ty, v, b, _, mark) => {
                let value = if mark.is_proof() {
                    None
                } else {
                    self.cost(v, d)?
                };
                let rest = self
                    .cost(b, d + 1)?
                    .map(|b| Term::let_(x.clone(), (**ty).clone(), (**v).clone(), b));
                Ok(self.plus(value, rest))
            }
            // Building a closure is free; calling it is charged where it is
            // called, which must be through a function parameter with a cost
            // parameter (else that call is refused): so a lambda stored in
            // data or in a proof costs nothing here and is never lost.
            Term::Lam(..) => Ok(None),
            Term::Quot(..) => Err("it computes with a quotient, which isn't covered yet".into()),
            Term::Case(..) | Term::NumCase(..) => {
                Err("a `case` below a leaf of its case tree".into())
            }
            Term::App(..) => self.app_cost(term, d),
        }
    }

    fn costs<'t>(
        &self,
        terms: impl Iterator<Item = &'t Term>,
        d: usize,
    ) -> std::result::Result<Option<Term>, Why> {
        let mut total = None;
        for t in terms {
            let c = self.cost(t, d)?;
            total = self.plus(total, c);
        }
        Ok(total)
    }

    fn app_cost(&self, term: &Term, d: usize) -> std::result::Result<Option<Term>, Why> {
        let (head, args) = spine(term);
        let arg_terms = || args.iter().map(|(a, _)| &***a);
        if let Some((names, body, ty)) = annotated_lambda(term, args.len()) {
            let marks: Vec<ProofMark> = names.iter().map(|(_, _, mark)| *mark).collect();
            // `(x => b: (x: A) → B) a`, which `if h: p` elaborates to: the
            // arguments' calls, then the body's with `x` bound to `a`, as
            // `(x => cost of b: (x: A) → Nat) a`.
            let cost = (self.cost(body, d + names.len())?).unwrap_or_else(|| number(0));
            let nat = self.e.nat()?;
            let lam = names
                .into_iter()
                .rev()
                .fold(cost, |b, (x, i, mark)| Term::Lam(x, i, Rc::new(b), mark));
            let call = args.iter().fold(
                Term::Ann(Rc::new(lam), Rc::new(with_codomain(ty, &nat))),
                |f, (a, icit)| Term::App(Rc::new(f), (*a).clone(), *icit),
            );
            // An argument for a proof parameter is erased: never computed.
            let args_cost = self.costs(
                (args.iter().zip(&marks))
                    .filter(|(_, mark)| !mark.is_proof())
                    .map(|((a, _), _)| &***a),
                d,
            )?;
            return Ok(self.plus(args_cost, Some(call)));
        }
        match head {
            Term::Def(id) => {
                let def = self.e.kernel.def(*id);
                if def.proof() || def.ty().is_type_former_type() {
                    return Ok(None);
                }
                if let Some(glue) = self.e.kernel.env.row_glue(*id) {
                    return self.row_glue_cost(glue, *id, &args, d);
                }
                if args.len() != def.arity() {
                    return Err(format!(
                        "it applies `{}` to {} arguments where it takes {}: a partly \
                         applied function, or one returned, has no known cost",
                        def.name(),
                        args.len(),
                        def.arity()
                    ));
                }
                // An argument for a proof parameter is erased: never computed.
                let erased = proof_params(def.ty(), args.len());
                let computed = |skip: &[usize]| -> Vec<&Term> {
                    (args.iter().enumerate())
                        .filter(|(k, _)| !erased[*k] && !skip.contains(k))
                        .map(|(_, (a, _))| &***a)
                        .collect()
                };
                let callee = self.callee(*id)?;
                match callee {
                    Callee::Free => self.costs(computed(&[]).into_iter(), d),
                    Callee::Native => {
                        let args = self.costs(computed(&[]).into_iter(), d)?;
                        Ok(self.plus(args, Some(number(1))))
                    }
                    Callee::Time(time, functions) => {
                        let args_cost = self.costs(computed(&functions).into_iter(), d)?;
                        let mut call = args.iter().fold(Term::Def(time), |f, (a, icit)| {
                            Term::App(Rc::new(f), (*a).clone(), *icit)
                        });
                        for &k in &functions {
                            let given = self.cost_function(args[k].0, d)?;
                            call = Term::App(Rc::new(call), Rc::new(given), Icit::Explicit);
                        }
                        Ok(self.plus(args_cost, Some(call)))
                    }
                }
            }
            Term::Var(ix) => {
                let given = self
                    .param(*ix, d)
                    .and_then(|k| self.cost_var(k, d))
                    .ok_or_else(|| {
                        "it calls a function that isn't its parameter (one from data, or a \
                         `let`), so the cost of a call isn't known"
                            .to_string()
                    })?;
                let args_cost = self.costs(arg_terms(), d)?;
                let call = args.iter().fold(given, |f, (a, icit)| {
                    Term::App(Rc::new(f), (*a).clone(), *icit)
                });
                Ok(self.plus(args_cost, Some(call)))
            }
            // A lambda applied in place (`if` on a proof elaborates to one):
            // its body, with arguments that make no calls put in, so no
            // call is counted twice where the body uses one twice.
            Term::Lam(..) => {
                let mut body = head.clone();
                let mut rest = Vec::new();
                for (a, icit) in &args {
                    match body.strip_loc() {
                        Term::Lam(_, _, b, mark) if rest.is_empty() => {
                            if !mark.is_proof() && self.cost(a, d)?.is_some() {
                                return Err("it applies a lambda in place to an argument that \
                                            makes calls"
                                    .into());
                            }
                            body = b.instantiate(&self.e.ev(), a).map_err(|e| e.to_string())?;
                        }
                        _ => rest.push(((*a).clone(), *icit)),
                    }
                }
                let applied = rest
                    .into_iter()
                    .fold(body, |f, (a, icit)| Term::App(Rc::new(f), a, icit));
                self.cost(&applied, d)
            }
            _ => Err("it calls something that isn't a named definition".into()),
        }
    }

    /// An effect-row eliminator in a pure use, as the runtimes run it
    /// (`Env::row_glue`): `bindIn row comp (x => body)` is `let x := comp;
    /// body`, and `doneIn row v` and the like are `v`. So the time of an
    /// effect-polymorphic definition is its time in a pure use. Only in one:
    /// the eliminator must be applied to exactly its parameters, with every
    /// row argument the empty row and every divergence index `Total`
    /// ([`Elaborator::pure_rows`] puts them there for the definition's own
    /// row parameters); at another row it does real work (`bindIn (Ops …)`
    /// is the handler's `bind`), so it is refused.
    fn row_glue_cost(
        &self,
        glue: stitchwort_core::env::RowGlue,
        id: DefId,
        args: &[(&Rc<Term>, Icit)],
        d: usize,
    ) -> std::result::Result<Option<Term>, Why> {
        use stitchwort_core::env::RowGlue;
        let plain: Vec<&Term> = args.iter().map(|(a, _)| &***a).collect();
        let rows = pure_glue_rows(self.e, id, &plain)?;
        match glue {
            // Every explicit argument but the rows is computed: the result is
            // the last, and the rest (a `widenIn`'s map) are values.
            RowGlue::Last => self.costs(
                (args.iter().zip(&rows))
                    .filter(|((_, icit), row)| *icit == Icit::Explicit && !**row)
                    .map(|((a, _), _)| &***a),
                d,
            ),
            RowGlue::Bind => {
                let n = args.len();
                let (ty, comp, next) = (args[0].0, args[n - 2].0, args[n - 1].0);
                let mut lam = &**next;
                while let Term::Loc(_, t) | Term::Ann(t, _) = lam {
                    lam = t;
                }
                let applied = match lam {
                    Term::Lam(x, _, body, _) => Term::let_(
                        x.clone(),
                        (**ty).clone(),
                        (**comp).clone(),
                        (**body).clone(),
                    ),
                    _ => Term::App(next.clone(), comp.clone(), Icit::Explicit),
                };
                self.cost(&applied, d)
            }
        }
    }

    /// The cost function for a function argument: a parameter's own cost
    /// parameter, or for a lambda, a lambda over the same parameters
    /// returning its body's cost.
    fn cost_function(&self, arg: &Term, d: usize) -> std::result::Result<Term, Why> {
        let arg = arg.strip_loc();
        if let Term::Var(ix) = arg
            && let Some(cost) = self.param(*ix, d).and_then(|k| self.cost_var(k, d))
        {
            return Ok(cost);
        }
        if let Some(time) = self.named_function_cost(arg)? {
            return Ok(time);
        }
        let mut binders = Vec::new();
        let mut body = arg;
        while let Term::Lam(x, i, b, mark) = body {
            binders.push((x.clone(), *i, *mark));
            body = b.strip_loc();
        }
        if binders.is_empty() {
            return Err("it passes a function on that isn't a lambda or its own parameter".into());
        }
        let cost = (self.cost(body, d + binders.len())?).unwrap_or_else(|| number(0));
        Ok(binders
            .into_iter()
            .rev()
            .fold(cost, |b, (x, i, mark)| Term::Lam(x, i, Rc::new(b), mark)))
    }
}

impl Walk<'_> {
    /// The cost function for a function argument that is a named
    /// definition (`solvePart1`, `List.length` at its implicit arguments):
    /// its time function, which takes the same parameters.
    fn named_function_cost(&self, arg: &Term) -> std::result::Result<Option<Term>, Why> {
        let (head, args) = spine(arg);
        let Term::Def(id) = head else {
            return Ok(None);
        };
        if args.iter().any(|(_, icit)| *icit == Icit::Explicit) {
            return Ok(None);
        }
        match self.callee(*id)? {
            Callee::Time(time, functions) if functions.is_empty() => Ok(Some(
                args.into_iter().fold(Term::Def(time), |f, (a, icit)| {
                    Term::App(Rc::new(f), a.clone(), icit)
                }),
            )),
            _ => Ok(None),
        }
    }
}

fn number(n: u32) -> Term {
    Term::Nat(Rc::new(BigUint::from(n)))
}

/// `E-NO-TIME` if `name` is `f.time` for a definition it couldn't be made
/// for ([`Elaborator::ensure_named_times`]).
pub(crate) fn no_time(e: &Elaborator, name: &ast::Name) -> Option<Diagnostic> {
    let owner = e.named_time_owner(&name.text)?;
    let why = e.caches.time_skips.borrow().get(&owner)?.clone();
    Some(no_time_error(e, owner, name.span, &why))
}

fn no_time_error(e: &Elaborator, owner: DefId, span: Span, why: &str) -> Diagnostic {
    Diagnostic::error(
        "E-NO-TIME",
        format!("`{}.{SUFFIX}` isn't generated", e.kernel.def(owner).name()),
    )
    .with_label(span, format!("why: {why}"))
    .with_note(
        "`f.time` counts the calls a pure definition makes, with a cost argument for each \
         function it takes (docs/syntax.md, \"Time functions\"); write a time function by \
         hand for this one",
    )
}
