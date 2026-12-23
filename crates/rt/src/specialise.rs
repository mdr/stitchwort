//! Specialisation at the empty row (docs/proposals/effect-polymorphism.md,
//! design E), shared by the runtime's lowering and the JS backend.
//!
//! A definition with effect-row parameters (`[e: Effects]`, which `{e}` in a
//! signature introduces) is generic code: at run time the row is a value,
//! and the library's row eliminators (`Effect.bindIn`, `doneIn`, `liftIn`,
//! `lowerIn`, `widenIn`) test it on every call. Where a call passes the empty
//! row as a constant, which is how the elaborator writes a pure use
//! (`List.map [Empty] f xs`), the backend calls a copy of the definition
//! made for that row instead: its *empty-row variant*. The variant is the
//! definition's body with
//!
//! 1. each row parameter replaced by the constant `Empty` (and a `case` on
//!    one replaced by its `Empty` branch), then
//! 2. every call of a small non-recursive definition that is a single case
//!    on a row parameter, given `Empty` there, replaced by that branch
//!    (`bindIn Empty c k` is `k c`, `doneIn Empty v` is `v`), and
//! 3. the lambdas applied where they're made beta-reduced: an argument used
//!    once, and not inside a lambda, or a value, is put in place of the
//!    parameter; any other is bound by a `let`.
//!
//! Its calls that pass `Empty` are in turn calls of variants, so variants are
//! made transitively from each use, at most one per definition. The variant
//! keeps every parameter of the original, so variables keep their indices:
//! the backends treat a row parameter of a variant as erased. Nothing here is
//! about computations: the pass knows only the parameter types that drive
//! specialisation and the constructor each is specialised on: `Effects` at
//! `Empty`, and `Divergence` at `Total` (D1216,
//! docs/proposals/partial-stage-3.md §5.2), which a bare row's divergence
//! index is in a pure use (`List.map [Empty] [Total] xs f`). "Row
//! parameter" below means a parameter of either type, and "the empty row"
//! its constructor.
//!
//! The runtime's lowering also makes copies for *failure rows*, those whose
//! operations never resume ([`crate::final_rows`], SW-7580): a
//! [`Variant`] says which row parameters are one, the others being empty.
//! In such a copy the row is one fixed failure row, and the row eliminators
//! at `Ops` are inlined as those at `Empty` are. A definition gets one only
//! where that brings a state handler at a failure row into view, in it or
//! in one it calls ([`Specialiser::leads_to_site`]); elsewhere the generic
//! code runs, as before.
//!
//! Generated code is pure and total (a partial computation is a value until
//! the runner runs it), so moving a computation to where its value is used,
//! or dropping one nothing uses, doesn't change what a program does.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::erase::def_telescope;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::{Branch, NumArm};
use stitchwort_core::value::force;
use stitchwort_core::{DataId, DefId, Ev, Term, Value};
use stitchwort_syntax::Diagnostic;

use crate::erasure::def_shape;
use crate::final_rows::FinalRows;

const PASS: &str = "empty-row specialisation";
/// The largest branch (in subterms) inlined at a call with the empty row.
const INLINE_SIZE: usize = 64;
/// Inlining and beta steps per variant, so that nothing runs away.
const FUEL: usize = 1000;
/// The deepest body taken on: one nested more deeply (a long list literal,
/// say) is left as it is, since the passes here recurse over it.
const MAX_NESTING: usize = 1000;

/// A row parameter of a variant, by level, and the closed row it's fixed
/// at.
pub type RowConstant = (usize, Term);

/// Which copy of a definition: a bit for each of its row parameters, in
/// order, set if that one is a failure row ([`crate::final_rows`]) and clear
/// if it is empty (or `Total`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Variant(u32);

impl Variant {
    /// The empty-row variant.
    pub const EMPTY: Variant = Variant(0);

    /// The mark in the copy's name.
    pub fn mark(self) -> String {
        match self {
            Variant::EMPTY => "[empty]".into(),
            // Nearly always the first of two parameters, a row and its
            // divergence.
            Variant(1) => "[final]".into(),
            Variant(rows) => format!("[final {rows}]"),
        }
    }
}

/// Why a variant can't be made: the backends then call the generic code.
enum Fail {
    Resource(stitchwort_core::ResourceError),
    /// A shape this pass doesn't handle (a `case` on a value that isn't a
    /// variable, say).
    Unsupported,
}

impl From<stitchwort_core::ResourceError> for Fail {
    fn from(e: stitchwort_core::ResourceError) -> Self {
        Fail::Resource(e)
    }
}

type Step<T> = std::result::Result<T, Fail>;

/// A row eliminator that inlines at `Empty`: its arity, the level of its row
/// parameter, and its `Empty` branch (under its parameters). For `Effects`,
/// its `Ops` branch too, under its parameters and the row's two fields.
struct Inline {
    arity: usize,
    row: usize,
    branch: Option<Rc<Term>>,
    ops: Option<Rc<Term>>,
}

/// A variant's body, under its parameters; `None` if it can't be made.
type MadeBody = Option<Rc<Term>>;

/// One simplification: what it may still do.
struct Simp {
    /// Inlining and beta steps left ([`FUEL`]).
    fuel: usize,
    /// Whether row eliminators at `Ops` are inlined, as in a copy for a
    /// failure row.
    ops: bool,
}

impl Simp {
    fn new(ops: bool) -> Simp {
        Simp { fuel: FUEL, ops }
    }
}

/// Decides which calls are at the empty row and makes the variants, with
/// what it has worked out about each definition kept.
pub struct Specialiser<'g> {
    g: &'g Ev<'g>,
    /// The types that drive specialisation, each with the constructor it's
    /// specialised on: `Effect.Effects` and `Empty`, then `Effect.Divergence`
    /// and `Total`, those the core has.
    drivers: Vec<(DataId, usize)>,
    /// Per definition: the levels of its row parameters, among those its
    /// body takes (empty if none, or if it can't be specialised).
    rows: RefCell<HashMap<DefId, Rc<[usize]>>>,
    /// Per definition: its empty-row variant's body (under its parameters),
    /// or `None` if it can't be made; and its other variants'.
    bodies: RefCell<HashMap<(DefId, Variant), MadeBody>>,
    inlines: RefCell<HashMap<DefId, Option<Rc<Inline>>>>,
    /// Per definition: its body simplified, if it calls a row eliminator
    /// with `Empty` or sequences with a fact.
    generics: RefCell<HashMap<DefId, Option<Rc<Term>>>>,
    /// Recognises failure rows, if variants are made for them.
    finals: Option<FinalRows>,
    /// By definition and variant for a failure row, whether it leads to a
    /// state handler at one ([`Specialiser::leads_to_site`]).
    leads: RefCell<HashMap<(DefId, Variant), bool>>,
}

impl<'g> Specialiser<'g> {
    pub fn new(g: &'g Ev<'g>) -> Self {
        let driver = |b: Builtin, ctor: &str| {
            g.env.registry().loaded_data(b).and_then(|d| {
                let c = g.data(d).ctors().iter().position(|c| &*c.name == ctor)?;
                Some((d, c))
            })
        };
        let drivers = [
            driver(Builtin::Row, "Empty"),
            driver(Builtin::Divergence, "Total"),
        ]
        .into_iter()
        .flatten()
        .collect();
        Specialiser {
            g,
            drivers,
            rows: RefCell::default(),
            bodies: RefCell::default(),
            inlines: RefCell::default(),
            generics: RefCell::default(),
            finals: None,
            leads: RefCell::default(),
        }
    }

    /// The same, with variants for failure rows too: for a backend that
    /// runs state handlers at them as loops.
    pub fn with_final_rows(g: &'g Ev<'g>) -> Self {
        Specialiser {
            finals: FinalRows::new(g),
            ..Specialiser::new(g)
        }
    }

    /// What recognises failure rows, if variants are made for them.
    pub fn finals(&self) -> Option<&FinalRows> {
        self.finals.as_ref()
    }

    /// Whether `term` is the constant a row parameter is specialised on
    /// (`Empty`, or `Total`).
    pub fn is_empty_row(&self, term: &Term) -> bool {
        self.empty_ctor(term).is_some()
    }

    /// The constructor `term` is, if it's the constant a row parameter is
    /// specialised on.
    fn empty_ctor(&self, term: &Term) -> Option<usize> {
        match term.strip_loc() {
            Term::Ctor(d, c, fields) if fields.is_empty() && self.drivers.contains(&(*d, *c)) => {
                Some(*c)
            }
            _ => None,
        }
    }

    /// The constant a row parameter of type `d` is specialised on.
    fn driver_of(&self, d: DataId) -> Option<(DataId, usize)> {
        self.drivers.iter().copied().find(|(x, _)| *x == d)
    }

    /// The levels of `id`'s row parameters among the parameters its body
    /// takes. Empty if it has none, or if it has no body or its result is a
    /// partial computation (which isn't specialised).
    pub fn rows(&self, id: DefId) -> std::result::Result<Rc<[usize]>, Diagnostic> {
        if let Some(rows) = self.rows.borrow().get(&id) {
            return Ok(rows.clone());
        }
        let rows = self.find_rows(id)?;
        self.rows.borrow_mut().insert(id, rows.clone());
        Ok(rows)
    }

    fn find_rows(&self, id: DefId) -> std::result::Result<Rc<[usize]>, Diagnostic> {
        let g = self.g;
        let def = g.def(id);
        let none: Rc<[usize]> = Rc::from(Vec::new());
        if self.drivers.is_empty() {
            return Ok(none);
        }
        if def.run_body().is_none() || def.arity() == 0 {
            return Ok(none);
        }
        let shape = def_shape(g, id, false)?;
        if shape.partial || shape.result_erased {
            return Ok(none);
        }
        let tel = def_telescope(g, id)?;
        let mut rows = Vec::new();
        for (level, (_, ty, _)) in tel.params.iter().enumerate().take(def.arity()) {
            if matches!(force(g, ty.clone())?, Value::Data(d, _) if self.driver_of(d).is_some()) {
                rows.push(level);
            }
        }
        Ok(Rc::from(rows))
    }

    /// Whether `id` applied to `args` passes the empty row as a constant for
    /// every one of its row parameters, and its variant can be made.
    pub fn empty_call(&self, id: DefId, args: &[&Term]) -> std::result::Result<bool, Diagnostic> {
        Ok(self.variant(id, args)? == Some(Variant::EMPTY))
    }

    /// The variant that `id` applied to `args` calls, if any: each of its
    /// row parameters is given the empty row or a failure row, the variant
    /// can be made, and one for a failure row is of use
    /// ([`Specialiser::leads_to_site`]).
    pub fn variant(
        &self,
        id: DefId,
        args: &[&Term],
    ) -> std::result::Result<Option<Variant>, Diagnostic> {
        let Some(variant) = self.constant_rows(id, args)? else {
            return Ok(None);
        };
        let wanted = variant == Variant::EMPTY
            || crate::fusion::is_lifted_match(self.g, id)
            || self.leads_to_site(id, variant)?;
        Ok((wanted && self.body(id, variant)?.is_some()).then_some(variant))
    }

    /// Which row each of `id`'s row parameters is given by `args`: `None`
    /// if it has none, or if one is given a row that is neither empty nor a
    /// failure row, or isn't known.
    fn constant_rows(
        &self,
        id: DefId,
        args: &[&Term],
    ) -> std::result::Result<Option<Variant>, Diagnostic> {
        let rows = self.rows(id)?;
        if rows.is_empty() {
            return Ok(None);
        }
        // The cheap test of every parameter first.
        let mut variant = 0u32;
        for (i, level) in rows.iter().enumerate() {
            let Some(arg) = args.get(*level) else {
                return Ok(None);
            };
            if self.is_empty_row(arg) {
                continue;
            }
            match &self.finals {
                Some(finals) if i < 32 && finals.fields(arg).is_some() => variant |= 1 << i,
                _ => return Ok(None),
            }
        }
        if let Some(finals) = &self.finals {
            for (i, level) in rows.iter().enumerate() {
                if i < 32 && variant & (1 << i) != 0 && !finals.is_final(self.g, args[*level])? {
                    return Ok(None);
                }
            }
        }
        Ok(Some(Variant(variant)))
    }

    /// Whether `id`'s copy for a failure row has a state handler at one in
    /// it ([`FinalRows::site`]), or calls, directly or not, a copy that has.
    /// Any other copy would do what the generic code does, a little faster.
    fn leads_to_site(&self, id: DefId, variant: Variant) -> std::result::Result<bool, Diagnostic> {
        if let Some(leads) = self.leads.borrow().get(&(id, variant)) {
            return Ok(*leads);
        }
        let Some(finals) = &self.finals else {
            return Ok(false);
        };
        let mut seen: HashSet<(DefId, Variant)> = HashSet::default();
        let mut todo = vec![(id, variant)];
        let mut found = false;
        'search: while let Some(at) = todo.pop() {
            if !seen.insert(at) {
                continue;
            }
            match self.leads.borrow().get(&at) {
                Some(true) => {
                    found = true;
                    break;
                }
                Some(false) => continue,
                None => {}
            }
            let Some(body) = self.body(at.0, at.1)? else {
                continue;
            };
            for (term, _) in body.subterms() {
                let Term::App(..) = term else {
                    continue;
                };
                let (head, args) = term.spine();
                let Term::Def(callee) = head.strip_loc() else {
                    continue;
                };
                if *callee == finals.bind && finals.site(self.g, &args)?.is_some() {
                    found = true;
                    break 'search;
                }
                if let Some(v) = self.constant_rows(*callee, &args)?
                    && v != Variant::EMPTY
                {
                    todo.push((*callee, v));
                }
            }
        }
        let mut leads = self.leads.borrow_mut();
        if !found {
            // Nor does anything it calls.
            leads.extend(seen.into_iter().map(|at| (at, false)));
        }
        leads.insert((id, variant), found);
        Ok(found)
    }

    /// The body of `id`'s empty-row variant ([`Specialiser::body`]).
    pub fn empty_body(&self, id: DefId) -> std::result::Result<Option<Rc<Term>>, Diagnostic> {
        self.body(id, Variant::EMPTY)
    }

    /// The body of `id`'s `variant`, under all of its parameters (as
    /// `Term::peel_lams` gives the original's), or `None` if it can't be
    /// made. The variant's row parameters are unused.
    pub fn body(
        &self,
        id: DefId,
        variant: Variant,
    ) -> std::result::Result<Option<Rc<Term>>, Diagnostic> {
        if let Some(body) = self.bodies.borrow().get(&(id, variant)) {
            return Ok(body.clone());
        }
        let rows = self.rows(id)?;
        let body = if rows.is_empty() {
            None
        } else {
            match self.make_body(id, variant, &rows) {
                Ok(body) => Some(Rc::new(body)),
                Err(Fail::Unsupported) => None,
                Err(Fail::Resource(e)) => return Err(Diagnostic::from(e)),
            }
        };
        self.bodies.borrow_mut().insert((id, variant), body.clone());
        Ok(body)
    }

    /// The erasure mask of `id`'s variant: the original's `mask`, with its
    /// row parameters erased too.
    pub fn empty_mask(
        &self,
        id: DefId,
        mask: &[bool],
    ) -> std::result::Result<Vec<bool>, Diagnostic> {
        let rows = self.rows(id)?;
        Ok(mask
            .iter()
            .enumerate()
            .map(|(level, erased)| *erased || rows.contains(&level))
            .collect())
    }

    /// The row each of `rows` (row parameters of `id`, by level) is fixed at
    /// in its `variant`.
    fn constants(&self, id: DefId, variant: Variant, rows: &[usize]) -> Step<Vec<RowConstant>> {
        let tel = def_telescope(self.g, id).map_err(|_| Fail::Unsupported)?;
        let mut constants = Vec::new();
        for (i, &level) in rows.iter().enumerate() {
            let (_, ty, _) = tel.params.get(level).ok_or(Fail::Unsupported)?;
            let Value::Data(d, _) = force(self.g, ty.clone())? else {
                return Err(Fail::Unsupported);
            };
            let (d, c) = self.driver_of(d).ok_or(Fail::Unsupported)?;
            let constant = if i < 32 && variant.0 & (1 << i) != 0 {
                let finals = self.finals.as_ref().ok_or(Fail::Unsupported)?;
                if d != finals.data() {
                    return Err(Fail::Unsupported);
                }
                finals.canonical()
            } else {
                Term::Ctor(d, c, Vec::new())
            };
            constants.push((level, constant));
        }
        Ok(constants)
    }

    /// The row each row parameter of `id`'s `variant` is fixed at, by the
    /// parameter's level: what the variant's body knows that the
    /// definition's doesn't.
    pub fn row_constants(
        &self,
        id: DefId,
        variant: Variant,
    ) -> std::result::Result<Vec<RowConstant>, Diagnostic> {
        let rows = self.rows(id)?;
        match self.constants(id, variant, &rows) {
            Ok(constants) => Ok(constants),
            Err(Fail::Resource(e)) => Err(Diagnostic::from(e)),
            Err(Fail::Unsupported) => Err(Diagnostic::error(
                "E-RUNTIME",
                "internal error: an empty-row variant whose rows aren't known",
            )),
        }
    }

    fn make_body(&self, id: DefId, variant: Variant, rows: &[usize]) -> Step<Term> {
        let def = self.g.def(id);
        let arity = def.arity();
        let body = def.run_body().ok_or(Fail::Unsupported)?;
        let tree = body.peel_lams(arity);
        if nesting(tree) > MAX_NESTING {
            return Err(Fail::Unsupported);
        }
        let constants: HashMap<usize, Term> =
            self.constants(id, variant, rows)?.into_iter().collect();
        // Variable `ix` under `depth` binders is the parameter at level
        // `arity - 1 - (ix - depth)`.
        let row_at = |ix: usize, depth: usize| {
            (ix >= depth && ix - depth < arity)
                .then(|| constants.get(&(arity - 1 - (ix - depth))))
                .flatten()
        };
        let fixed = self.subst(
            tree,
            0,
            &|ix, depth| {
                Ok(match row_at(ix, depth) {
                    // Closed, so the same at any depth.
                    Some(row) => row.clone(),
                    None => Term::Var(ix),
                })
            },
            &|ix, depth| {
                Ok(match row_at(ix, depth) {
                    // (A `case` on a failure row, whose branch has fields,
                    // isn't handled: [`Self::subst`].)
                    Some(Term::Ctor(_, c, _)) => Scrutinee::Known(*c),
                    Some(_) => return Err(Fail::Unsupported),
                    None => Scrutinee::Var(ix),
                })
            },
        )?;
        self.simp(&fixed, &mut Simp::new(variant != Variant::EMPTY))
    }

    /// The body to generate for `id` (under its parameters), if it isn't
    /// its own: where it calls a row eliminator with `Empty` (a pure
    /// callback is `x => doneIn Empty v`, say), that call inlined, as in a
    /// variant; and each `bindAlways` written as the `bind` it runs as
    /// ([`crate::erasure::bind_always_as_bind`]). `None` if it has neither.
    pub fn generic_body(&self, id: DefId) -> std::result::Result<Option<Rc<Term>>, Diagnostic> {
        if let Some(body) = self.generics.borrow().get(&id) {
            return Ok(body.clone());
        }
        let def = self.g.def(id);
        let tree = def.run_body().map(|b| b.peel_lams(def.arity()));
        let body = match tree {
            Some(tree) if nesting(tree) <= MAX_NESTING && self.calls_empty_eliminator(tree) => {
                match self.simp(tree, &mut Simp::new(false)) {
                    Ok(body) => Some(Rc::new(body)),
                    Err(Fail::Unsupported) => None,
                    Err(Fail::Resource(e)) => return Err(Diagnostic::from(e)),
                }
            }
            _ => None,
        };
        self.generics.borrow_mut().insert(id, body.clone());
        Ok(body)
    }

    /// Whether `term` calls a row eliminator with `Empty` for its row, or
    /// sequences with a fact, which [`Self::simp`] rewrites
    /// ([`crate::erasure::bind_always_as_bind`]).
    fn calls_empty_eliminator(&self, term: &Term) -> bool {
        term.subterms().any(|(t, _)| {
            let Term::App(..) = t else {
                return false;
            };
            let (head, args) = t.spine();
            let Term::Def(id) = head.strip_loc() else {
                return false;
            };
            crate::erasure::is_bind_always(self.g, *id)
                || self.inline(*id).is_some_and(|inline| {
                    inline.branch.is_some()
                        && args.len() >= inline.arity
                        && self.is_empty_row(args[inline.row])
                })
        })
    }

    // ------------------------------------------------------------ inlining

    /// `id`'s `Empty` branch, if it's a row eliminator to inline: not
    /// recursive, its body a single `case` on a row parameter, and the
    /// branch small, with no `case` of its own.
    fn inline(&self, id: DefId) -> Option<Rc<Inline>> {
        if let Some(found) = self.inlines.borrow().get(&id) {
            return found.clone();
        }
        let found = self.find_inline(id).map(Rc::new);
        self.inlines.borrow_mut().insert(id, found.clone());
        found
    }

    fn find_inline(&self, id: DefId) -> Option<Inline> {
        let def = self.g.def(id);
        if def.group().as_ref().is_some_and(|m| m.len() > 1) {
            return None;
        }
        let body = def.run_body()?;
        let arity = def.arity();
        let Term::Case(ix, d, branches) = body.peel_lams(arity).strip_loc() else {
            return None;
        };
        let (_, empty) = self.driver_of(*d)?;
        if *ix >= arity {
            return None;
        }
        let small = |c: usize| {
            let branch = branches.get(c)?.body.clone()?;
            let mut size = 0;
            for (t, _) in branch.subterms() {
                size += 1;
                if size > INLINE_SIZE || matches!(t, Term::Case(..) | Term::NumCase(..)) {
                    return None;
                }
                if matches!(t, Term::Def(d) if *d == id) {
                    return None;
                }
            }
            Some(branch)
        };
        let (branch, ops) = (
            small(empty),
            (self.finals.as_ref())
                .filter(|finals| finals.data() == *d)
                .and_then(|finals| small(finals.ops())),
        );
        (branch.is_some() || ops.is_some()).then_some(Inline {
            arity,
            row: arity - 1 - ix,
            branch,
            ops,
        })
    }

    // -------------------------------------------------------- simplifying

    /// `term` with the row eliminators applied to `Empty` inlined and the
    /// redexes that makes reduced.
    fn simp(&self, term: &Term, fuel: &mut Simp) -> Step<Term> {
        self.g.machine.budget.nesting(PASS)?;
        let go =
            |t: &Rc<Term>, fuel: &mut Simp| -> Step<Rc<Term>> { Ok(Rc::new(self.simp(t, fuel)?)) };
        Ok(match term {
            Term::App(..) => {
                let (head, args) = term.spine();
                let head = self.simp(head, fuel)?;
                let args = args
                    .into_iter()
                    .map(|a| self.simp(a, fuel))
                    .collect::<Step<Vec<_>>>()?;
                self.reduce(head, args, fuel)?
            }
            Term::Loc(span, t) => Term::Loc(*span, go(t, fuel)?),
            Term::Ann(t, ty) => Term::Ann(go(t, fuel)?, ty.clone()),
            Term::Lam(x, i, b, _) => Term::Lam(x.clone(), *i, go(b, fuel)?, ProofMark::Unknown),
            Term::Let(x, ty, v, b, erased, _) => Term::Let(
                x.clone(),
                ty.clone(),
                go(v, fuel)?,
                go(b, fuel)?,
                *erased,
                ProofMark::Unknown,
            ),
            Term::Ctor(d, c, args) => Term::Ctor(
                *d,
                *c,
                args.iter().map(|a| go(a, fuel)).collect::<Step<_>>()?,
            ),
            Term::Quot(form, args, erased, _) => Term::Quot(
                *form,
                args.iter().map(|a| go(a, fuel)).collect::<Step<_>>()?,
                *erased,
                ProofMark::Unknown,
            ),
            Term::J(m, b, p, _) => Term::J(m.clone(), go(b, fuel)?, p.clone(), ProofMark::Unknown),
            Term::Proj(d, i, t) => Term::Proj(*d, *i, go(t, fuel)?),
            Term::Case(ix, d, branches) => Term::Case(
                *ix,
                *d,
                branches
                    .iter()
                    .map(|b| {
                        Ok(Branch {
                            names: b.names.clone(),
                            body: b.body.as_ref().map(|t| go(t, fuel)).transpose()?,
                        })
                    })
                    .collect::<Step<_>>()?,
            ),
            Term::NumCase(ix, arms, default) => Term::NumCase(
                *ix,
                arms.iter()
                    .map(|a| {
                        Ok(NumArm {
                            value: a.value.clone(),
                            body: go(&a.body, fuel)?,
                        })
                    })
                    .collect::<Step<_>>()?,
                go(default, fuel)?,
            ),
            Term::Var(_)
            | Term::Def(_)
            | Term::Data(..)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Pi(..)
            | Term::Eq(..)
            | Term::Refl
            | Term::Meta(_) => term.clone(),
        })
    }

    /// `head` applied to `args`, both simplified: a lambda applied is
    /// beta-reduced, a row eliminator applied to `Empty` inlined, and a
    /// twin of `bind` that hands on a fact made the form it runs as.
    fn reduce(&self, head: Term, mut args: Vec<Term>, fuel: &mut Simp) -> Step<Term> {
        if args.is_empty() || fuel.fuel == 0 {
            return Ok(rebuild(head, args));
        }
        let mut core = &head;
        while let Term::Loc(_, t) | Term::Ann(t, _) = core {
            core = t;
        }
        match core {
            Term::Lam(..) => {
                // The lambdas the arguments meet, and the body inside them.
                let mut body = core;
                let mut k = 0;
                while k < args.len()
                    && let Term::Lam(_, _, inner, _) = body
                {
                    body = inner.strip_loc();
                    k += 1;
                }
                if has_case(body) {
                    return Ok(rebuild(head, args));
                }
                fuel.fuel -= 1;
                let rest = args.split_off(k);
                let reduced = self.beta(body, args, fuel.ops)?;
                let reduced = self.simp(&reduced, fuel)?;
                if rest.is_empty() {
                    return Ok(reduced);
                }
                let (h, more) = reduced.spine();
                let h = h.clone();
                let mut all: Vec<Term> = more.into_iter().cloned().collect();
                all.extend(rest);
                self.reduce(h, all, fuel)
            }
            Term::Def(id) => {
                if crate::erasure::is_bind_always(self.g, *id) {
                    let refs: Vec<&Term> = args.iter().collect();
                    if let Some(plain) = crate::erasure::bind_always_as_bind(self.g, *id, &refs)? {
                        fuel.fuel -= 1;
                        let (h, more) = plain.spine();
                        let more = more.into_iter().cloned().collect();
                        return self.reduce(h.clone(), more, fuel);
                    }
                }
                let Some(inline) = self.inline(*id) else {
                    return Ok(rebuild(head, args));
                };
                if args.len() < inline.arity {
                    return Ok(rebuild(head, args));
                }
                // `(x1 … xn => branch) a1 … an`, reduced as any redex; at
                // `Ops op res`, whose branch has them as fields, `op` and
                // `res` too.
                let mut binders = inline.arity;
                let branch = if self.is_empty_row(&args[inline.row]) {
                    &inline.branch
                } else if fuel.ops
                    && let Some([op, res]) =
                        (self.finals.as_ref()).and_then(|finals| finals.fields(&args[inline.row]))
                {
                    let fields = [(**op).clone(), (**res).clone()];
                    binders += fields.len();
                    args.splice(inline.arity..inline.arity, fields);
                    &inline.ops
                } else {
                    &None
                };
                let Some(branch) = branch else {
                    return Ok(rebuild(head, args));
                };
                fuel.fuel -= 1;
                let mut lam = (**branch).clone();
                for _ in 0..binders {
                    lam = Term::Lam(
                        "x".into(),
                        stitchwort_core::Icit::Explicit,
                        Rc::new(lam),
                        ProofMark::Unknown,
                    );
                }
                self.reduce(lam, args, fuel)
            }
            _ => Ok(rebuild(head, args)),
        }
    }

    /// `body`, under one binder per argument, with `args` for those
    /// variables (`args[0]` for the outermost): each argument is put in place
    /// if it's a value, or used once and not inside a lambda in `body`, and
    /// dropped if unused; the others are bound by `let`s around the result,
    /// in order. With `types`, a type is a value however it is written.
    fn beta(&self, body: &Term, args: Vec<Term>, types: bool) -> Step<Term> {
        let g = self.g;
        let k = args.len();
        // For each argument: `None` to put it in place, or its `let`'s
        // position among the `let`s.
        let mut lets = Vec::new();
        let mut placing = Vec::with_capacity(k);
        for (i, arg) in args.iter().enumerate() {
            let (uses, under_lambda) = occurrences(body, k - 1 - i);
            let in_place = uses == 0
                || types && self.is_type(arg)
                || is_value(arg) && (uses == 1 || !matches!(arg.strip_loc(), Term::Lam(..)))
                || uses == 1 && !under_lambda;
            if in_place {
                placing.push(None);
            } else {
                placing.push(Some(lets.len()));
                lets.push(i);
            }
        }
        let m = lets.len();
        // Variable `ix` under `depth` binders inside `body`: one of the
        // parameters, or a variable outside the redex, which is now under
        // the `let`s instead of the lambdas.
        let param = |ix: usize, depth: usize| -> Option<usize> {
            (ix >= depth && ix - depth < k).then(|| k - 1 - (ix - depth))
        };
        let core = self.subst(
            body,
            0,
            &|ix, depth| {
                Ok(match param(ix, depth) {
                    _ if ix < depth => Term::Var(ix),
                    None => Term::Var(ix - k + m),
                    Some(i) => match placing[i] {
                        None => args[i].shift(g, depth + m, 0)?,
                        Some(t) => Term::Var(depth + (m - 1 - t)),
                    },
                })
            },
            &|ix, depth| {
                Ok(match param(ix, depth) {
                    _ if ix < depth => Scrutinee::Var(ix),
                    None => Scrutinee::Var(ix - k + m),
                    Some(i) => match placing[i] {
                        Some(t) => Scrutinee::Var(depth + (m - 1 - t)),
                        None => match args[i].strip_loc() {
                            Term::Var(j) => Scrutinee::Var(j + depth + m),
                            a if let Some(c) = self.empty_ctor(a) => Scrutinee::Known(c),
                            _ => return Err(Fail::Unsupported),
                        },
                    },
                })
            },
        )?;
        let mut out = core;
        for (t, i) in lets.iter().enumerate().rev() {
            out = Term::Let(
                "x".into(),
                Rc::new(Term::Refl),
                Rc::new(args[*i].shift(g, t, 0)?),
                Rc::new(out),
                false,
                ProofMark::Unknown,
            );
        }
        Ok(out)
    }

    /// Whether `term` is a row, or a call that gives a type: neither is
    /// there at run time.
    fn is_type(&self, term: &Term) -> bool {
        match term.spine().0.strip_loc() {
            Term::Ctor(d, ..) => self.driver_of(*d).is_some(),
            Term::Def(id) => def_shape(self.g, *id, false).is_ok_and(|s| s.result_erased),
            _ => false,
        }
    }

    // ----------------------------------------------------- substituting

    /// `term`, `depth` binders inside the starting point, with each variable
    /// replaced by `var(ix, depth)` and each `case`'s variable decided by
    /// `scrutinee`: a `case` on a known constructor (with no fields) is that
    /// branch.
    fn subst(
        &self,
        term: &Term,
        depth: usize,
        var: &dyn Fn(usize, usize) -> Step<Term>,
        scrutinee: &dyn Fn(usize, usize) -> Step<Scrutinee>,
    ) -> Step<Term> {
        self.g.machine.budget.nesting(PASS)?;
        let go = |t: &Rc<Term>, depth: usize| -> Step<Rc<Term>> {
            Ok(Rc::new(self.subst(t, depth, var, scrutinee)?))
        };
        let all = |args: &[Rc<Term>]| -> Step<Vec<Rc<Term>>> {
            args.iter().map(|a| go(a, depth)).collect()
        };
        Ok(match term {
            Term::Var(ix) => var(*ix, depth)?,
            Term::Def(_)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Refl
            | Term::Meta(_) => term.clone(),
            Term::Data(d, args) => Term::Data(*d, all(args)?),
            Term::Ctor(d, c, args) => Term::Ctor(*d, *c, all(args)?),
            Term::Quot(form, args, erased, _) => {
                Term::Quot(*form, all(args)?, *erased, ProofMark::Unknown)
            }
            Term::Pi(x, i, a, b, _) => Term::Pi(
                x.clone(),
                *i,
                go(a, depth)?,
                go(b, depth + 1)?,
                ProofMark::Unknown,
            ),
            Term::Lam(x, i, b, _) => {
                Term::Lam(x.clone(), *i, go(b, depth + 1)?, ProofMark::Unknown)
            }
            Term::App(f, a, i) => Term::App(go(f, depth)?, go(a, depth)?, *i),
            Term::Ann(e, t) => Term::Ann(go(e, depth)?, go(t, depth)?),
            Term::Let(x, a, v, b, erased, _) => Term::Let(
                x.clone(),
                go(a, depth)?,
                go(v, depth)?,
                go(b, depth + 1)?,
                *erased,
                ProofMark::Unknown,
            ),
            Term::Eq(ty, a, b) => Term::Eq(
                ty.as_ref().map(|t| go(t, depth)).transpose()?,
                go(a, depth)?,
                go(b, depth)?,
            ),
            Term::J(m, b, p, _) => Term::J(
                go(m, depth)?,
                go(b, depth)?,
                go(p, depth)?,
                ProofMark::Unknown,
            ),
            Term::Proj(d, i, t) => Term::Proj(*d, *i, go(t, depth)?),
            Term::Loc(span, t) => Term::Loc(*span, go(t, depth)?),
            Term::Case(ix, d, branches) => match scrutinee(*ix, depth)? {
                Scrutinee::Var(ix) => Term::Case(
                    ix,
                    *d,
                    branches
                        .iter()
                        .map(|b| {
                            Ok(Branch {
                                names: b.names.clone(),
                                body: b
                                    .body
                                    .as_ref()
                                    .map(|body| go(body, depth + b.names.len()))
                                    .transpose()?,
                            })
                        })
                        .collect::<Step<_>>()?,
                ),
                Scrutinee::Known(c) => {
                    let branch = branches.get(c).ok_or(Fail::Unsupported)?;
                    if !branch.names.is_empty() {
                        return Err(Fail::Unsupported);
                    }
                    let body = branch.body.as_ref().ok_or(Fail::Unsupported)?;
                    self.subst(body, depth, var, scrutinee)?
                }
            },
            Term::NumCase(ix, arms, default) => match scrutinee(*ix, depth)? {
                Scrutinee::Var(ix) => Term::NumCase(
                    ix,
                    arms.iter()
                        .map(|a| {
                            Ok(NumArm {
                                value: a.value.clone(),
                                body: go(&a.body, depth)?,
                            })
                        })
                        .collect::<Step<_>>()?,
                    go(default, depth)?,
                ),
                Scrutinee::Known(_) => return Err(Fail::Unsupported),
            },
        })
    }
}

/// What a `case`'s variable becomes in a substitution.
enum Scrutinee {
    Var(usize),
    /// A constructor with no fields, by index: the `case` is that branch.
    Known(usize),
}

/// `head` applied to `args`.
fn rebuild(head: Term, args: Vec<Term>) -> Term {
    args.into_iter().fold(head, Term::app)
}

/// How deeply `term` nests, found without recursing.
fn nesting(term: &Term) -> usize {
    let mut pending = vec![(term, 1)];
    let mut deepest = 0;
    while let Some((term, depth)) = pending.pop() {
        deepest = deepest.max(depth);
        term.for_each_child(|child, _| pending.push((child, depth + 1)));
    }
    deepest
}

/// Whether `term` contains a `case`.
fn has_case(term: &Term) -> bool {
    term.subterms()
        .any(|(t, _)| matches!(t, Term::Case(..) | Term::NumCase(..)))
}

/// A term computing nothing: putting it in place of a variable used several
/// times, or inside a lambda, does no work twice.
fn is_value(term: &Term) -> bool {
    match term.strip_loc() {
        Term::Var(_)
        | Term::Def(_)
        | Term::Nat(_)
        | Term::Chars(_)
        | Term::Lam(..)
        | Term::Sort(_)
        | Term::Pi(..)
        | Term::Data(..)
        | Term::Eq(..)
        | Term::Refl => true,
        Term::Ctor(_, _, fields) => fields.iter().all(|f| is_value(f)),
        _ => false,
    }
}

/// How often variable `target` occurs in `body`, and whether any
/// occurrence is inside a lambda.
fn occurrences(body: &Term, target: usize) -> (usize, bool) {
    // (term, binders entered, inside a lambda)
    let mut pending = vec![(body, 0usize, false)];
    let (mut uses, mut under) = (0, false);
    while let Some((term, binders, in_lambda)) = pending.pop() {
        match term {
            Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..)
                if *ix == target + binders =>
            {
                uses += 1;
                under |= in_lambda;
            }
            _ => {}
        }
        let lambda = matches!(term, Term::Lam(..));
        term.for_each_child(|child, more| {
            pending.push((child, binders + more, in_lambda || lambda));
        });
    }
    (uses, under)
}

/// What a program uses, with empty-row variants: which definitions are used
/// as they are, and which through their variant.
pub struct Reach {
    pub used: Vec<bool>,
    pub empty: Vec<bool>,
    /// The variants for failure rows, where they're made.
    pub finals: BTreeSet<(DefId, Variant)>,
}

/// How a call is compiled: as a call of its definition, or replaced by
/// something built from the call's arguments, so that the definition itself
/// isn't used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Inlined {
    /// The call stays a call.
    No,
    /// The call becomes an expression built from its arguments, and the
    /// definition's body isn't part of it (`if`, which takes its branches as
    /// arguments).
    Args,
    /// The call becomes the definition's body: what its body uses is used,
    /// but the definition isn't.
    Body,
}

/// The definitions the `roots` and the terms `entries` use, directly or
/// indirectly, as [`crate::erasure::reachable`] finds them, except that a
/// call at the empty row ([`Specialiser::empty_call`]) uses the callee's
/// variant, whose body is followed instead. What an `opaque` definition's
/// body uses doesn't count, and an opaque definition has no variant.
pub fn reachable(
    sp: &Specialiser,
    roots: impl IntoIterator<Item = DefId>,
    entries: &[&Term],
    opaque: impl Fn(DefId) -> bool,
) -> std::result::Result<Reach, Diagnostic> {
    reachable_inlining(
        sp,
        roots.into_iter().map(|id| (id, false)),
        entries,
        opaque,
        |_, _| Inlined::No,
    )
}

/// [`reachable`], with `inline` saying which calls a backend replaces rather
/// than calls (see [`Inlined`]). An inlined definition isn't used itself,
/// though an [`Inlined::Body`] call still uses what its body uses. Each root
/// says whether it is used through its empty-row variant.
pub fn reachable_inlining(
    sp: &Specialiser,
    roots: impl IntoIterator<Item = (DefId, bool)>,
    entries: &[&Term],
    opaque: impl Fn(DefId) -> bool,
    inline: impl Fn(DefId, &[&Term]) -> Inlined,
) -> std::result::Result<Reach, Diagnostic> {
    let g = sp.g;
    let mut reach = Reach {
        used: vec![false; g.env.defs().len()],
        empty: vec![false; g.env.defs().len()],
        finals: BTreeSet::new(),
    };
    // (definition, which variant)
    let mut todo: Vec<(DefId, Option<Variant>)> = (roots.into_iter())
        .map(|(id, empty)| (id, empty.then_some(Variant::EMPTY)))
        .collect();
    let mut found = Vec::new();
    // Definitions whose bodies are being followed for an inlined call, so
    // that a self-call doesn't recurse.
    let mut inlined = Vec::new();
    for entry in entries {
        scan(sp, entry, &opaque, &inline, &mut found, &mut inlined)?;
    }
    todo.append(&mut found);
    while let Some((id, variant)) = todo.pop() {
        let seen = match variant {
            Some(Variant::EMPTY) => std::mem::replace(&mut reach.empty[id.0], true),
            Some(variant) => !reach.finals.insert((id, variant)),
            None => std::mem::replace(&mut reach.used[id.0], true),
        };
        if seen {
            continue;
        }
        let def = g.def(id);
        if !opaque(id) {
            let body = if let Some(variant) = variant {
                sp.body(id, variant)?
            } else {
                match sp.generic_body(id)? {
                    Some(body) => Some(body),
                    None => def.run_body().cloned(),
                }
            };
            if let Some(body) = body {
                scan(sp, &body, &opaque, &inline, &mut found, &mut inlined)?;
            }
        }
        for validator in def.validators() {
            scan(
                sp,
                &validator.decision,
                &opaque,
                &inline,
                &mut found,
                &mut inlined,
            )?;
        }
        todo.append(&mut found);
    }
    Ok(reach)
}

/// The definitions a call of `id` runs as, if it is a twin of `bind` that
/// hands on a fact ([`crate::erasure::bind_always_as_bind`]): used
/// wherever one is, since a backend may make the calls there.
fn runs_as(g: &Ev, id: DefId) -> impl Iterator<Item = (DefId, Option<Variant>)> {
    crate::erasure::bind_always_runs_as(g, id)
        .into_iter()
        .map(|plain| (plain, None))
}

/// The definitions `term` refers to, each with the variant it's called
/// through, if any.
fn scan(
    sp: &Specialiser,
    term: &Term,
    opaque: &impl Fn(DefId) -> bool,
    inline: &impl Fn(DefId, &[&Term]) -> Inlined,
    found: &mut Vec<(DefId, Option<Variant>)>,
    inlined: &mut Vec<DefId>,
) -> std::result::Result<(), Diagnostic> {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if let Term::App(..) = term {
            let (head, args) = term.spine();
            if let Term::Def(id) = head.strip_loc() {
                let id = *id;
                found.extend(runs_as(sp.g, id));
                match inline(id, &args) {
                    Inlined::No => {
                        let variant = if opaque(id) {
                            None
                        } else {
                            sp.variant(id, &args)?
                        };
                        found.push((id, variant));
                    }
                    Inlined::Args => {}
                    Inlined::Body if !opaque(id) && !inlined.contains(&id) => {
                        // What the body uses is used, but not the
                        // definition itself. A self-call is recorded
                        // instead, so that a recursive body ends.
                        if let Some(body) = sp.g.def(id).run_body() {
                            inlined.push(id);
                            scan(sp, body, opaque, inline, found, inlined)?;
                            inlined.pop();
                        }
                    }
                    Inlined::Body => {
                        let variant = if opaque(id) {
                            None
                        } else {
                            sp.variant(id, &args)?
                        };
                        found.push((id, variant));
                    }
                }
                // Erased arguments (proofs, types) don't run, so what they
                // mention isn't used.
                let mask = match def_shape(sp.g, id, false) {
                    Ok(shape) if !shape.partial => shape.mask().to_vec(),
                    _ => Vec::new(),
                };
                pending.extend(
                    args.into_iter()
                        .enumerate()
                        .filter(|(i, _)| !mask.get(*i).copied().unwrap_or(false))
                        .map(|(_, a)| a),
                );
                continue;
            }
        }
        if let Term::Def(id) = term {
            found.push((*id, None));
            found.extend(runs_as(sp.g, *id));
        }
        if let Term::Ctor(d, c, fields) = term {
            let erased = &sp.g.data(*d).ctors()[*c].field_erased;
            pending.extend(
                fields
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !erased.get(*i).copied().unwrap_or(false))
                    .map(|(_, f)| &**f),
            );
            continue;
        }
        term.for_each_child(|child, _| pending.push(child));
    }
    Ok(())
}
