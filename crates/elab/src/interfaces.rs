//! Interfaces and instances (docs/proposals/interfaces.md, stage 1).
//!
//! An interface `interface Pretty (a: Type) = { pretty: a -> Text }` is a
//! record (`records.rs`) the elaborator also remembers as an interface:
//!
//! - each field `f` gets a **method** `Pretty.f: [a: Type] -> [auto pretty:
//!   Pretty a] -> …`, which projects the field from the dictionary it's given
//!   (§5.1). The record's own projections are kept under hidden names
//!   (`Pretty.%f`), for dot notation on a dictionary (`d.pretty`), updates
//!   and patterns;
//! - a field whose type is another interface applied to the parameter is a
//!   **superclass** (§5.8). The superclass graph is acyclic
//!   (`E-INTERFACE-CYCLE`).
//!
//! An `instance` is a definition with a marker. Its signature may only have
//! head variables and prerequisites, and its head must be a nominal type
//! applied to distinct variables (§5.2); it must be declared in the module
//! that owns the interface or the head (§5.6), and there's at most one per
//! interface and head. So finding one is a lookup ([`attempt`], §5.5): the
//! dictionaries in scope first (and their superclass paths), then the one
//! global instance for the head. Every test has three results: a match, a
//! rigid mismatch, or *blocked* on an unknown the test didn't make itself,
//! and a blocked test makes the obligation wait (`auto.rs` retries it in
//! rounds) rather than guess.
//!
//! Nothing here is trusted: the kernel sees records, definitions and their
//! applications, and checks them as usual.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use crate::kernel;
use stitchwort_core::value::{
    ELIDED, Head, conv, force, quote_at_most, surely_too_large, unfold_folded,
};
use stitchwort_core::{DataId, DefId, Icit, Name, Term, Value, pretty};
use stitchwort_syntax::ast::{self, Decl};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::auto::Obligation;
use crate::check::{Ctx, Result, implicit_arg};
use crate::unify::rigid_head;
use crate::{Elaborator, Global, error, scope};

/// How many instance steps one obligation, with the prerequisites it
/// creates, may take in all, across every round (§5.5 step 7, D182).
const BUDGET: usize = 10_000;

/// The most nodes [`scanned`] reads back of a normal form.
const SCAN_LIMIT: u64 = 100_000;

/// What the elaborator knows about an interface, beyond its record.
pub(crate) struct InterfaceInfo {
    /// The name of its methods' dictionary parameter: the interface's name
    /// with a lower-case first letter (`pretty` for `Pretty`, D181).
    pub dict: String,
    /// Its superclass fields: each field's index and the parent interface.
    pub supers: Vec<(usize, DataId)>,
    /// Its record's own projections, by field (`Pretty.%pretty`).
    pub projections: Vec<DefId>,
    /// Its methods, by field (`Pretty.pretty`).
    pub methods: Vec<DefId>,
    /// Its relation fields and their deciders (§5.16): `(r, d)` for a field
    /// `r` whose type ends in `Prop` and a field `decR` whose type ends in
    /// `Decidable`, as `lessThan` and `decLessThan` in `Ord`.
    pub relations: Vec<(usize, usize)>,
}

/// What an instance's parameter is.
#[derive(Clone, Copy, Debug)]
pub(crate) enum InstanceParam {
    /// A head variable: argument `k` of the head's type.
    Head(usize),
    /// A prerequisite: an `auto` parameter of an interface applied to a head
    /// variable.
    Prerequisite,
    /// Fixed by a prerequisite: a later argument of one's type, so a new
    /// unknown when the instance is used, solved by finding the
    /// prerequisite (multi-parameter-interfaces.md R3).
    Determined,
}

/// A global instance (§5.6).
#[derive(Clone)]
pub(crate) struct InstanceInfo {
    pub def: DefId,
    /// Its name, for messages.
    pub name: String,
    pub span: Span,
    pub params: Vec<InstanceParam>,
    /// Checked completely: its body, and its superclasses against the
    /// canonical ones (§5.8 (b)). Only a valid instance is used.
    pub valid: bool,
    /// For a parent instance an instance supplies (D4017,
    /// iso-transport.md §3b): that instance. Its definition is the
    /// supplier's projection, so it agrees with the supplier by
    /// construction; a second instance that would supply it is refused.
    pub supplier: Option<DefId>,
}

/// A parent instance that instance `N` supplies, its type having none of
/// its own: `N.%instP := N.p`, with `N`'s parameters.
struct Supplied {
    parent: DataId,
    /// `neg.sub`, for its name in messages.
    path: String,
    /// The parent's interface applied to its arguments, under `N`'s
    /// parameters.
    ty: Term,
    /// `N.p` under `N`'s parameters.
    body: Term,
}

/// The result of one try at an interface obligation.
pub(crate) enum Attempt {
    /// Its metavariable is solved (any prerequisites are new obligations).
    Solved,
    /// It can't be settled yet: the error to report if nothing changes.
    Wait(Diagnostic),
}

/// The three results of matching a candidate's type with a goal, or of
/// comparing two candidates (§5.5).
enum Tri {
    Equal,
    Distinct,
    /// Depends on the unknown with this number.
    Blocked(usize),
}

/// A dictionary in scope: a variable, or a superclass path from one.
struct Candidate {
    term: Term,
    /// `d`, `d.eq`, `d.b.a`: for messages.
    path: String,
    interface: DataId,
    arg: Value,
    /// The arguments after the first, which `arg` determines.
    rest: Vec<Value>,
}

/// An interface's relation fields and their deciders (§5.16): each field
/// `r` whose type, after its parameters, is `Prop`, with the field `decR`
/// (`r` with a capital first letter) whose type ends in `Decidable …`.
fn relation_pairs(fields: &[(Name, Term)], decidable: Option<DataId>) -> Vec<(usize, usize)> {
    fn result(mut t: &Term) -> &Term {
        loop {
            match t.strip_loc() {
                Term::Pi(_, _, _, cod, _) => t = cod,
                other => return other,
            }
        }
    }
    let mut out = Vec::new();
    for (r, (name, ty)) in fields.iter().enumerate() {
        if !matches!(result(ty), Term::Sort(stitchwort_core::Sort::Prop)) {
            continue;
        }
        let mut chars = name.chars();
        let Some(first) = chars.next() else { continue };
        let wanted: String = format!("dec{}{}", first.to_uppercase(), chars.as_str());
        let found = fields.iter().position(|(n, t)| {
            **n == *wanted && matches!(result(t), Term::Data(d, _) if Some(*d) == decidable)
        });
        if let Some(d) = found {
            out.push((r, d));
        }
    }
    out
}

/// Whether `ty`, a parameter's type, is `Type → Type`: the parameter is a
/// type constructor, as `Functor`'s is (lawful-monad.md §4.5).
pub(crate) fn is_type_former(ty: &Term) -> bool {
    let is_type = |t: &Term| matches!(t.strip_loc(), Term::Sort(stitchwort_core::Sort::Type(0)));
    matches!(ty.strip_loc(), Term::Pi(_, Icit::Explicit, dom, cod, _) if is_type(dom) && is_type(cod))
}

/// For an interface over a type constructor (`Functor`), the argument of
/// `head` its instance leaves open: `0` for `Functor (a => Result a e)`.
/// `None` if there's no instance for `head`, or its type isn't of that
/// shape. A read of the instance table's row (`Instances::get`), so the
/// check cache knows the answer depends on it.
pub(crate) fn open_argument(
    g: &stitchwort_core::Ev,
    instances: &crate::state::Instances,
    interface: DataId,
    head: DataId,
) -> stitchwort_core::budget::Result<Option<usize>> {
    let Some(info) = instances.get(&(interface, head)) else {
        return Ok(None);
    };
    let mut ty = stitchwort_core::value::eval(g, &[], g.def(info.def).ty())?;
    let mut level = 0;
    while let Value::Pi(_, _, _, cod, binder) = force(g, ty.clone())? {
        ty = cod.open(g, level, binder)?;
        level += 1;
    }
    let Value::Data(_, args) = force(g, ty)? else {
        return Ok(None);
    };
    let Some(lambda) = args.first() else {
        return Ok(None);
    };
    let opened = stitchwort_core::value::apply(g, lambda.clone(), Value::var_unmarked(level))?;
    let Value::Data(d, args) = force(g, opened)? else {
        return Ok(None);
    };
    if d != head {
        return Ok(None);
    }
    for (k, a) in args.iter().enumerate() {
        if let Value::Neutral(Head::Var(l, _, _), s) = force(g, a.clone())?
            && s.is_empty()
            && l == level
        {
            return Ok(Some(k));
        }
    }
    Ok(None)
}

/// The interfaces over a type constructor that waiting obligations ask of
/// the unsolved unknown `m` itself (`Functor ?f`, `Monad ?f`), each with
/// how many arguments `?f` is applied to in the goal: the variables in
/// scope where it was made. The obligation's own unknown must be unsolved
/// too, so one already found doesn't count.
pub(crate) fn former_obligations(
    g: &stitchwort_core::Ev,
    obligations: &[Obligation],
    m: usize,
) -> stitchwort_core::budget::Result<Vec<(DataId, usize)>> {
    let mut found = Vec::new();
    for ob in obligations {
        if let Term::Meta(own) = ob.meta.spine().0
            && stitchwort_core::Metas::solution(g.metas, *own).is_some()
        {
            continue;
        }
        let Value::Data(interface, args) = force(g, ob.goal.clone())? else {
            continue;
        };
        if args.len() != 1 || !is_type_former(&g.data(interface).params()[0].1) {
            continue;
        }
        if let Value::Neutral(Head::Meta(n), spine) = force(g, args[0].clone())?
            && n == m
            && !found.contains(&(interface, spine.len()))
        {
            found.push((interface, spine.len()));
        }
    }
    Ok(found)
}

impl Elaborator {
    /// If `projection` is an interface's own projection of a field
    /// (`Ord.%compare`), the field's method (`Ord.compare`) and the name its
    /// dictionary is passed by (`ord`), for the printer (SW-1000).
    pub(crate) fn method_of(&self, projection: DefId) -> Option<(DefId, String)> {
        if !self.kernel.def(projection).name().contains('%') {
            return None;
        }
        self.tables
            .interfaces_declaring(projection)
            .find_map(|(_, info)| {
                let k = info.projections.iter().position(|p| *p == projection)?;
                Some((*info.methods.get(k)?, info.dict.clone()))
            })
    }

    /// The module a declaration made now belongs to (§5.6 rule 1): `Std`
    /// for the core and the library, the namespace in a project or a file
    /// with a namespace line, and `Main` for a file without one.
    pub(crate) fn module_owner(&self) -> String {
        if self.unit.loading_prelude {
            "Std".to_string()
        } else {
            self.unit
                .module
                .namespace
                .clone()
                .unwrap_or_else(|| "Main".to_string())
        }
    }

    /// Whether `d` is an interface.
    pub(crate) fn is_interface(&self, d: DataId) -> bool {
        self.tables.interfaces.contains_key(&d)
    }

    /// An interface's header: one or more parameters, each a type, in
    /// `Type` (D174, SW-6037), then any `auto` parameters, each an
    /// interface of one of them (docs/proposals/multi-parameter-interfaces.md
    /// R2). Instances are found by the first; the later ones, the `auto`
    /// ones included, are determined by the instance found
    /// (docs/proposals/type-former-interfaces.md, option (d1)). They are
    /// types, like the first, as no use of a value there is known.
    pub(crate) fn check_interface_header(
        &self,
        decl: &Decl,
        params: &[(Name, Term)],
        sort: stitchwort_core::Sort,
    ) -> Result<()> {
        let Decl::Data {
            name,
            span,
            params: binders,
            auto_params,
            ..
        } = decl
        else {
            unreachable!()
        };
        let n_types = auto_params.iter().take_while(|a| !**a).count();
        if let Some(k) = (n_types..params.len()).find(|k| !auto_params[*k]) {
            return Err(error(
                "E-INTERFACE-SHAPE",
                binders[k].name.span,
                format!(
                    "`{}`'s `auto` parameters come after its type parameters, but `{}` is after one",
                    name.text, binders[k].name.text
                ),
            ));
        }
        let is_type =
            |ty: &Term| matches!(ty.strip_loc(), Term::Sort(stitchwort_core::Sort::Type(0)));
        // Over a type constructor (`f: Type → Type`), the interface is in
        // `Type 1`, and takes no other type parameters
        // (lawful-monad.md §4.5 item 1).
        let former = n_types == 1 && is_type_former(&params[0].1);
        let types = n_types > 0 && params[..n_types].iter().all(|(_, ty)| is_type(ty));
        let wanted_sort = if former {
            stitchwort_core::Sort::Type(1)
        } else {
            stitchwort_core::Sort::Type(0)
        };
        let first_former = n_types > 0 && is_type_former(&params[0].1);
        if first_former && (!former || sort != wanted_sort) {
            return Err(error(
                "E-INTERFACE-SHAPE",
                *span,
                format!(
                    "an interface over a type constructor has that one parameter, and is in \
                     `Type 1`: `interface {} (f: Type → Type) = {{ … }}`",
                    name.text
                ),
            )
            .with_note(
                "its instances are found by the type name the constructor is about, and \
                 nothing would fix a later parameter",
            ));
        }
        if !(types || former) || sort != wanted_sort {
            return Err(error(
                "E-INTERFACE-SHAPE",
                *span,
                format!(
                    "an interface's parameters are types: `interface {} (a: Type) = {{ … }}`",
                    name.text
                ),
            )
            .with_note(
                "instances are found by the first parameter's type, and any later ones are \
                 types the instance determines, as in `interface ToList (c: Type) (item: Type)`; \
                 one over a type constructor has that one parameter, as in `interface Functor \
                 (f: Type → Type)`",
            ));
        }
        // Each `auto` parameter is an interface (`check_data_auto` made
        // sure) of a type parameter.
        let g = &self.ev();
        let mut env: Vec<Value> = Vec::new();
        for (k, (_, ty)) in params.iter().enumerate() {
            if k >= n_types {
                let on_type = match force(g, stitchwort_core::value::eval(g, &env, ty)?)? {
                    Value::Data(_, args) => matches!(
                        args.first().map(|a| force(g, a.clone())).transpose()?,
                        Some(Value::Neutral(Head::Var(l, _, _), s)) if s.is_empty() && l < n_types
                    ),
                    _ => false,
                };
                if !on_type {
                    let x = &binders[k].name.text;
                    return Err(error(
                        "E-INTERFACE-SHAPE",
                        binders[k].ty.span(),
                        format!(
                            "the `auto` parameter `{x}` must ask for an interface of one of \
                             `{}`'s type parameters",
                            name.text
                        ),
                    )
                    .with_note(format!(
                        "it's found for the types `{}` is used at, as in `interface VectorSpace \
                         (d k: Type) [auto field: Field k]`",
                        name.text
                    )));
                }
            }
            env.push(Value::var_unmarked(k));
        }
        Ok(())
    }

    /// Checks field `field` of interface `d` (declared with the interfaces
    /// `group`), whose type is `ty` in the context of the parameter (level
    /// 0) and the earlier fields: a field whose type is an interface is a
    /// superclass, which must be that interface applied to the parameter,
    /// and must not be one being declared with `d` (`E-INTERFACE-CYCLE`).
    pub(crate) fn check_interface_field(
        &self,
        d: DataId,
        group: &[DataId],
        field: &ast::Name,
        ty: &Value,
    ) -> Result<()> {
        let g = &self.ev();
        let Value::Data(j, args) = force(g, ty.clone())? else {
            return Ok(());
        };
        if group.contains(&j) {
            let cycle = if j == d {
                format!("`{}` contains itself", g.data(d).name())
            } else {
                format!(
                    "`{}` contains `{}`, which contains `{}`",
                    g.data(d).name(),
                    g.data(j).name(),
                    g.data(d).name()
                )
            };
            return Err(error(
                "E-INTERFACE-CYCLE",
                field.span,
                format!("an interface can't be its own superclass: {cycle}"),
            )
            .with_note("a field whose type is an interface is a superclass, and the superclasses can't form a cycle"));
        }
        if !self.is_interface(j) {
            return Ok(());
        }
        // A parent is about the first parameter, which instances are found
        // by; its later arguments, if it has any, may be anything
        // (multi-parameter-interfaces.md R1).
        let data = self.kernel.data(d);
        // `auto_params` may be empty for a type with none.
        let n_types = (0..data.params().len())
            .take_while(|k| !data.auto_params().get(*k).copied().unwrap_or(false))
            .count();
        let first = match args.first() {
            Some(a) => match force(g, a.clone())? {
                Value::Neutral(Head::Var(l, _, _), s) if s.is_empty() => Some(l),
                _ => None,
            },
            None => None,
        };
        match first {
            Some(0) => Ok(()),
            Some(l) if l < n_types => {
                let params = data.params();
                let (about, key) = (&params[l].0, &params[0].0);
                let iface = data.name();
                let names: Vec<Name> = params.iter().map(|(x, _)| x.clone()).collect();
                let mut header = format!(
                    "({}: Type)",
                    names[..n_types]
                        .iter()
                        .map(|x| x.to_string())
                        .collect::<Vec<_>>()
                        .join(" ")
                );
                for (k, (x, ty)) in params.iter().enumerate().skip(n_types) {
                    header.push_str(&format!(
                        " [auto {x}: {}]",
                        pretty::term(g, &names[..k], ty)
                    ));
                }
                header.push_str(&format!(
                    " [auto {}: {}]",
                    field.text,
                    pretty::value_for_message_in(g, self, &names, ty)
                ));
                Err(error(
                    "E-INTERFACE-SHAPE",
                    field.span,
                    format!(
                        "the superclass field `{}` is about `{about}`, but instances of `{iface}` \
                         are found by `{key}`",
                        field.text
                    ),
                )
                .with_note(format!(
                    "ask for it as a parameter of the interface instead: `interface {iface} \
                     {header} = {{ … }}`"
                )))
            }
            _ => Err(error(
                "E-INTERFACE-SHAPE",
                field.span,
                format!(
                    "the superclass field `{}` must be `{}` applied to the interface's {}parameter",
                    field.text,
                    g.data(j).name(),
                    if n_types > 1 { "first " } else { "" }
                ),
            )),
        }
    }

    /// After interface `d`'s record is admitted, with its projections
    /// `projections` (registered under hidden names): its methods, and what
    /// resolution needs to know.
    pub(crate) fn after_interface(&mut self, d: DataId, projections: Vec<DefId>) -> Result<()> {
        let g = &self.ev();
        let data = g.data(d);
        let dict = stitchwort_syntax::dictionary_name(data.name());
        let fields: Vec<(Name, Term)> = data.ctors()[0].fields.clone();
        // Superclasses: fields whose type is an interface (on the parameter,
        // as `check_interface_field` made sure).
        let mut supers = Vec::new();
        let n_params = data.params().len();
        let auto_params: Vec<bool> = data.auto_params().to_vec();
        let mut env: Vec<Value> = (0..n_params).map(Value::var_unmarked).collect();
        for (i, (_, ty)) in fields.iter().enumerate() {
            // Earlier fields aren't needed: a superclass's type doesn't
            // mention them.
            if !(0..i).any(|j| ty.mentions(i - 1 - j))
                && let Value::Data(j, _) = force(g, stitchwort_core::value::eval(g, &env, ty)?)?
                && self.is_interface(j)
            {
                supers.push((i, j));
            }
            env.push(stitchwort_core::value::unused());
        }
        let data_key = self.data_key(d);
        let span = data.span();
        let name = data.name().clone();
        let relations = relation_pairs(
            &fields,
            g.env
                .registry()
                .data(stitchwort_core::registry::Builtin::Decidable),
        );
        let mut methods = Vec::new();
        for (i, (field, _)) in fields.iter().enumerate() {
            let proj = projections[i];
            // `Proj: [a: Type] -> … -> (r: I a …) -> T` becomes
            // `I.f: [a: Type] -> … -> [auto i: I a …] -> T`, defined as
            // `Proj [a] … i`.
            let proj_ty = self.kernel.def(proj).ty().clone();
            let mut binders: Vec<(Name, Rc<Term>)> = Vec::new();
            let mut proj_icits = Vec::new();
            let mut rest = &proj_ty;
            for _ in 0..n_params {
                let Term::Pi(a, proj_icit, a_ty, cod, _) = rest else {
                    unreachable!("a projection's type")
                };
                binders.push((a.clone(), a_ty.clone()));
                proj_icits.push(*proj_icit);
                rest = cod;
            }
            let Term::Pi(_, _, r_ty, result, _) = rest else {
                unreachable!("a projection's type")
            };
            let dict_name: Name = dict.as_str().into();
            let mut ty = Term::Pi(
                dict_name.clone(),
                Icit::Auto,
                r_ty.clone(),
                result.clone(),
                ProofMark::Unknown,
            );
            // An interface's `auto` parameters stay `auto` in its methods
            // (`VectorSpace.scale: [d k: Type] → [auto field: Field k] →
            // [auto vectorSpace: VectorSpace d k] → …`).
            let icit = |k: usize| {
                if auto_params.get(k).copied().unwrap_or(false) {
                    Icit::Auto
                } else {
                    Icit::Implicit
                }
            };
            let applied = (0..n_params).fold(Term::Def(proj), |t, k| {
                Term::app_icit(t, Term::Var(n_params - k), proj_icits[k])
            });
            let mut body = Term::Lam(
                dict_name,
                Icit::Auto,
                Rc::new(Term::app(applied, Term::Var(0))),
                ProofMark::Unknown,
            );
            for (k, (a, a_ty)) in binders.into_iter().enumerate().rev() {
                ty = Term::Pi(a.clone(), icit(k), a_ty, Rc::new(ty), ProofMark::Unknown);
                body = Term::Lam(a, icit(k), Rc::new(body), ProofMark::Unknown);
            }
            let method: Name = format!("{name}.{field}").into();
            let id = kernel::declare_def(
                &mut self.kernel,
                &self.tables,
                &self.unit,
                &method,
                &ty,
                false,
                false,
                span,
            )?;
            kernel::define_def(&mut self.kernel, &self.tables, id, &body)?;
            // `Ord.compare` is the compiler's (crates/js).
            if self.unit.loading_prelude {
                self.bind_builtin_def(id)?;
            }
            methods.push(id);
            let key = Self::member_key(&data_key, field);
            self.scope.insert(&key, Global::Def(id), span, false);
            self.scope.mark_member(&key);
        }
        self.tables.interfaces.insert(
            &self.session.owners,
            d,
            InterfaceInfo {
                dict,
                supers,
                projections,
                methods,
                relations,
            },
        );
        Ok(())
    }

    /// Every superclass path of interface `i`, through the whole closure:
    /// each step a field index and the interface it leads to.
    fn super_paths(&self, i: DataId) -> Vec<Vec<(usize, DataId)>> {
        let mut out = Vec::new();
        let mut pending: Vec<Vec<(usize, DataId)>> = Vec::new();
        for &(f, j) in &self.tables.interfaces[&i].supers {
            pending.push(vec![(f, j)]);
        }
        while let Some(path) = pending.pop() {
            let last = path.last().expect("not empty").1;
            for &(f, j) in &self.tables.interfaces[&last].supers {
                let mut longer = path.clone();
                longer.push((f, j));
                pending.push(longer);
            }
            out.push(path);
        }
        out.sort_by_key(|p| p.iter().map(|(f, d)| (*f, d.0)).collect::<Vec<_>>());
        out
    }

    /// Checks the signature of instance `id` (§5.2), its owner (§5.6 rules
    /// 1, 2) and that it's the only one for its interface and head (rule
    /// 3), and registers it. It's used once it's valid
    /// ([`Elaborator::validate_instance`]).
    pub(crate) fn register_instance(&mut self, id: DefId, def_name: &ast::Name) -> Result<()> {
        let g = &self.ev();
        let def = g.def(id);
        let span = def_name.span;
        let shown_name = def_name.text.clone();
        // The parameters, as variables.
        let mut params: Vec<(Name, Icit, Value)> = Vec::new();
        let mut ty = def.ty_value().clone();
        while let Value::Pi(x, icit, dom, cod, binder) = force(g, ty.clone())? {
            let level = params.len();
            params.push((x, icit, (*dom).clone()));
            ty = cod.open(g, level, binder)?;
        }
        let names: Vec<Name> = params.iter().map(|(x, _, _)| x.clone()).collect();
        let show = |v: &Value| pretty::value_for_message_in(g, self, &names, v);
        // The result as written, for the synonym note.
        let mut written = def.ty();
        while let Term::Pi(_, _, _, cod, _) = written.strip_loc() {
            written = cod;
        }
        let ty = force(g, ty)?;
        // A decision procedure (D163): marked, so the search for one uses
        // it, and none of the rules below apply (§5.12).
        if let Value::Data(d, _) = &ty
            && Some(*d)
                == g.env
                    .registry()
                    .data(stitchwort_core::registry::Builtin::Decidable)
        {
            kernel::mark_instance(&mut self.kernel, id);
            return Ok(());
        }
        let (interface, arg) = match &ty {
            Value::Data(i, args) if self.is_interface(*i) => (*i, args[0].clone()),
            _ => {
                return Err(error(
                    "E-INSTANCE-HEAD",
                    span,
                    format!(
                        "`{shown_name}` is declared as an instance, but `{}` isn't an interface",
                        show(&ty)
                    ),
                )
                .with_note(
                    "an instance's type is an interface applied to a type, like `Pretty (List a)`, \
                     or a `Decidable …` (a decision procedure)",
                ));
            }
        };
        let iface_name = g.data(interface).name().clone();
        let goal = show(&ty);
        // A synonym written as the head, for the notes: its name.
        let synonym = match written.strip_loc() {
            Term::Data(_, written_args) => {
                written_args
                    .first()
                    .and_then(|a| match a.strip_loc().spine().0.strip_loc() {
                        Term::Def(syn) => Some(g.def(*syn).name().to_string()),
                        _ => None,
                    })
            }
            _ => None,
        };
        let head_error = || {
            let d = error(
                "E-INSTANCE-HEAD",
                span,
                format!(
                    "an instance must be for a type name applied to distinct variables, like \
                     `{iface_name} (List a)`; `{goal}` isn't"
                ),
            )
            .with_note(
                "so two instances of one interface overlap exactly when they're for the same type \
                 name; use a named alternative (a `def` of the interface's type, passed by name) \
                 for anything more specific",
            );
            match &synonym {
                Some(name) => d.with_note(format!(
                    "`{name}` is another name for a type, and the instance is for that type"
                )),
                None => d,
            }
        };
        // Over a type constructor, the head is a lambda `a => D v₁ … a … vₙ`,
        // `a` one argument of `D` and the rest distinct variables
        // (lawful-monad.md §4.5 item 2); it's looked up by `D` alone, so
        // there's one instance per interface and type name, as for types.
        let former = is_type_former(&g.data(interface).params()[0].1);
        let open = params.len();
        let former_error = || {
            error(
                "E-INSTANCE-HEAD",
                span,
                format!(
                    "an instance of `{iface_name}` is for a type name with one argument left \
                     open, like `{iface_name} Option` or `{iface_name} (a => Result a e)`; \
                     `{goal}` isn't"
                ),
            )
            .with_note(
                "the open argument is the lambda's variable, used once, as one argument of the \
                 type; the others are distinct variables, so two instances overlap exactly when \
                 they're for the same type name",
            )
        };
        let (head, args) = match force(g, arg.clone())? {
            Value::Data(d, args) if !former => (d, args),
            Value::Lam(..) if former => {
                match force(
                    g,
                    stitchwort_core::value::apply(g, arg, Value::var_unmarked(open))?,
                )? {
                    Value::Data(d, args) => (d, args),
                    _ => return Err(former_error()),
                }
            }
            _ if former => return Err(former_error()),
            _ => return Err(head_error()),
        };
        let mut position: Vec<Option<usize>> = vec![None; params.len()];
        let mut opened = false;
        for (k, a) in args.iter().enumerate() {
            match force(g, a.clone())? {
                Value::Neutral(Head::Var(l, _, _), s) if s.is_empty() && l == open && !opened => {
                    opened = true;
                }
                Value::Neutral(Head::Var(l, _, _), s)
                    if s.is_empty() && l < open && position[l].is_none() =>
                {
                    position[l] = Some(k);
                }
                _ if former => return Err(former_error()),
                _ => return Err(head_error()),
            }
        }
        if former && !opened {
            return Err(former_error());
        }
        // The variable a value is, if it's one.
        let bare = |v: &Value| -> Result<Option<usize>> {
            Ok(match force(g, v.clone())? {
                Value::Neutral(Head::Var(m, _, _), s) if s.is_empty() => Some(m),
                _ => None,
            })
        };
        // Prerequisites: `auto` parameters of an interface of a head
        // variable. Each is searched for, about a smaller type than the
        // head, so finding instances ends (§5.5).
        let mut prerequisite = vec![false; params.len()];
        for (l, (_, icit, dom)) in params.iter().enumerate() {
            if position[l].is_none()
                && *icit == Icit::Auto
                && let Value::Data(j, a) = force(g, dom.clone())?
                && self.is_interface(j)
                && bare(&a[0])?.is_some_and(|m| position[m].is_some())
            {
                prerequisite[l] = true;
            }
        }
        // Determined parameters (multi-parameter-interfaces.md R3): each is a
        // later argument of a prerequisite's type, as a bare variable, so the
        // instance found for that prerequisite fixes it. They're unknowns
        // when the instance is used, never searched for: a search on one
        // could go on for ever.
        let mut fixed_by: Vec<Option<usize>> = vec![None; params.len()];
        for (l, (_, _, dom)) in params.iter().enumerate() {
            if !prerequisite[l] {
                continue;
            }
            if let Value::Data(_, a) = force(g, dom.clone())? {
                for v in a.iter().skip(1) {
                    if let Some(m) = bare(v)?
                        && position[m].is_none()
                        && !prerequisite[m]
                        && fixed_by[m].is_none()
                    {
                        fixed_by[m] = Some(l);
                    }
                }
            }
        }
        let mut kinds = Vec::new();
        for (l, (x, icit, dom)) in params.iter().enumerate() {
            match (position[l], icit) {
                (Some(k), _) => kinds.push(InstanceParam::Head(k)),
                (None, _) if fixed_by[l].is_some() => kinds.push(InstanceParam::Determined),
                (None, Icit::Auto) => {
                    if !prerequisite[l] {
                        // About a determined variable: say what fixes it.
                        let on_determined = match force(g, dom.clone())? {
                            Value::Data(j, a) if self.is_interface(j) => {
                                bare(&a[0])?.and_then(|m| fixed_by[m].map(|p| (m, p)))
                            }
                            _ => None,
                        };
                        let shown_param = if **x == *ast::NAMELESS {
                            format!("[auto {}]", show(dom))
                        } else {
                            format!("[auto {x}: {}]", show(dom))
                        };
                        let d = error(
                            "E-INSTANCE-CONTEXT",
                            span,
                            format!(
                                "`{shown_param}`: an instance may only ask for interfaces of the \
                                 variables in `{goal}`"
                            ),
                        )
                        .with_note(
                            "each thing an instance asks for must be about a smaller type than \
                             the one it's for, so finding instances always ends",
                        );
                        return Err(match on_determined {
                            Some((m, p)) => d.with_note(format!(
                                "`{}` is fixed by the instance found for `{}`, not by `{goal}`, so \
                                 nothing says it's smaller",
                                names[m], names[p]
                            )),
                            None => d,
                        });
                    }
                    kinds.push(InstanceParam::Prerequisite);
                }
                (None, _) => {
                    let d = error(
                        "E-INSTANCE-PARAMETER",
                        span,
                        format!(
                            "`{x}` isn't fixed by `{goal}`; an instance can't have other parameters"
                        ),
                    )
                    .with_note(
                        "the compiler finds an instance by its type alone, so it couldn't choose \
                         `x`; a function that builds a dictionary from arguments can be a plain \
                         `def`, passed by name"
                            .replace("`x`", &format!("`{x}`")),
                    );
                    // A later argument of the instance's type: it could
                    // come from what the instance asks for.
                    let mut later = false;
                    if let Value::Data(_, a) = &ty {
                        for v in a.iter().skip(1) {
                            later |= bare(v)? == Some(l);
                        }
                    }
                    return Err(if later {
                        d.with_note(format!(
                            "a later argument may also be fixed by an `auto` parameter of the \
                             instance whose type has it as a later argument, as `item` is by \
                             `inner` in `[auto inner: ToList c item]: ToList (Wrap c) item`; \
                             none here has `{x}`"
                        ))
                    } else {
                        d
                    });
                }
            }
        }
        // Ownership (§5.6 rules 1, 2).
        let here = self.module_owner();
        let owner_of = |d: DataId| {
            self.tables
                .data_owners
                .get(&d)
                .cloned()
                .unwrap_or_else(|| "Std".to_string())
        };
        let (iface_owner, head_owner) = (owner_of(interface), owner_of(head));
        if here != iface_owner && here != head_owner {
            let head_name = g.data(head).name().clone();
            let owners = if iface_owner == head_owner {
                format!("`{iface_owner}` (which owns `{iface_name}` and `{head_name}`)")
            } else {
                format!(
                    "`{iface_owner}` (which owns `{iface_name}`) or `{head_owner}` (which owns \
                     `{head_name}`)"
                )
            };
            let mut d = error(
                "E-INSTANCE-ORPHAN",
                span,
                format!("`{goal}` must be declared in {owners}"),
            )
            .with_note(format!(
                "this is `{here}`; a named alternative (a `def` of type `{goal}`) can be declared \
                 here and passed by name"
            ));
            // A synonym owns nothing: say what it stands for.
            if let Some(name) = &synonym {
                d = d.with_note(format!(
                    "`{name}` is another name for `{head_name}`, which `{head_owner}` owns"
                ));
            }
            return Err(d);
        }
        // Overlap (§5.6 rule 3).
        if let Some(first) = self.tables.instances.get(&(interface, head)) {
            let head_name = g.data(head).name().clone();
            if let Some(mark) = crate::marks::Mark::of_instance(&first.name) {
                return Err(error(
                    "E-INSTANCE-OVERLAP",
                    span,
                    format!(
                        "`{head_name}` is marked `@[{}]`, which gives it its `{iface_name}`",
                        mark.name
                    ),
                )
                .with_label(first.span, "marked here")
                .with_note(format!(
                    "a type has one instance of an interface: remove the mark to write \
                     `{head_name}`'s by hand, or remove this one"
                )));
            }
            return Err(error(
                "E-INSTANCE-OVERLAP",
                span,
                format!(
                    "`{iface_name} {head_name}` already has an instance, `{}`",
                    first.name
                ),
            )
            .with_label(first.span, "the first instance is here")
            .with_note(
                "there's at most one instance of an interface for each type; declare another \
                 ordering, say, as a named alternative (a `def`), passed by name",
            ));
        }
        kernel::mark_instance(&mut self.kernel, id);
        self.tables.instances.insert(
            &self.session.owners,
            (interface, head),
            InstanceInfo {
                def: id,
                name: shown_name,
                span,
                params: kinds,
                valid: false,
                supplier: None,
            },
        );
        Ok(())
    }

    /// Once instance `id` is admitted: each superclass path of it must be
    /// the instance resolution finds for that parent, in the instance's own
    /// context (its prerequisites in scope, and nothing else), by
    /// computation (§5.8 (b)). It's never changed. Then it's valid.
    pub(crate) fn validate_instance(&mut self, id: DefId) -> Result<()> {
        // Fixed once instance `id` is declared: a read of `id`.
        crate::reads::note_row(stitchwort_core::globals::HashKey::Def(id));
        let instances = self.tables.instances.rows();
        let Some((&(interface, head), _)) = instances.iter().find(|(_, i)| i.def == id) else {
            return Ok(());
        };
        let paths = self.super_paths(interface);
        let supplied = if paths.is_empty() {
            Vec::new()
        } else {
            self.check_supers(id, interface, head, &paths)?
        };
        self.check_dictionary_args(id, interface)?;
        for s in supplied {
            self.supply(id, head, s)?;
        }
        (self.tables.instances).update(&self.session.owners, (interface, head), |info| {
            info.valid = true;
        });
        Ok(())
    }

    /// Declares and registers parent instance `s` of instance `id`, for
    /// head `head`: `N.%instP`, valid as `id` now is. Registered only now,
    /// so `id`'s own body and checks never find it (iso-transport.md §3.3).
    fn supply(&mut self, id: DefId, head: DataId, s: Supplied) -> Result<()> {
        let (span, binders, kinds, inst_name) = {
            let g = &self.ev();
            let def = g.def(id);
            let mut binders = Vec::new();
            let mut ty = def.ty();
            while let Term::Pi(x, icit, dom, cod, mark) = ty.strip_loc() {
                binders.push((x.clone(), *icit, dom.clone(), *mark));
                ty = cod;
            }
            let (kinds, shown) = self
                .tables
                .instances
                .rows()
                .iter()
                .find(|(_, i)| i.def == id)
                .map(|(_, i)| (i.params.clone(), i.name.clone()))
                .unwrap_or_default();
            (def.span(), binders, kinds, (def.name().to_string(), shown))
        };
        let (inst_name, shown) = inst_name;
        // Named after its supplier, which a module may name whoever owns
        // the type: `Place.instVectorSpace.%instNeg`.
        let parent_name = {
            let g = &self.ev();
            let parent = g.data(s.parent).name().to_string();
            parent.rsplit('.').next().unwrap_or(&parent).to_string()
        };
        let def_name = ast::Name {
            text: format!("{}.%inst{parent_name}", self.relative_to_root(&inst_name)),
            span,
        };
        let key = self.check_new_name(&def_name)?;
        let mut ty = s.ty;
        let mut body = s.body;
        for (x, icit, dom, mark) in binders.into_iter().rev() {
            ty = Term::Pi(x.clone(), icit, dom, Rc::new(ty), mark);
            body = Term::Lam(x, icit, Rc::new(body), mark);
        }
        let new = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &scope::display(&key).into(),
            &ty,
            false,
            false,
            span,
        )?;
        if let Some(item) = self.unit.module.item {
            self.unit.module.note_def(new, item);
        }
        kernel::mark_instance(&mut self.kernel, new);
        kernel::mark_folded(&mut self.kernel, new);
        self.scope.insert(&key, Global::Def(new), span, false);
        kernel::define_group(&mut self.kernel, &self.tables, &[(new, body)])?;
        self.tables.instances.insert(
            &self.session.owners,
            (s.parent, head),
            InstanceInfo {
                def: new,
                name: format!("{shown}.{}", s.path),
                span,
                params: kinds,
                valid: true,
                supplier: Some(id),
            },
        );
        Ok(())
    }

    /// Instance `id`'s own context, for checking it: its parameters as
    /// variables (their values, types, names and kinds of binder), and the
    /// arguments of its type in that context.
    #[allow(clippy::type_complexity)]
    fn instance_context(
        &self,
        id: DefId,
    ) -> Result<(Vec<Value>, Vec<Value>, Vec<Name>, Vec<Icit>, Vec<Value>)> {
        let g = &self.ev();
        let mut env = Vec::new();
        let mut types = Vec::new();
        let mut names = Vec::new();
        let mut icits = Vec::new();
        let mut ty = g.def(id).ty_value().clone();
        while let Value::Pi(x, icit, dom, cod, binder) = force(g, ty.clone())? {
            let level = env.len();
            env.push(Value::var_marked(level, binder));
            types.push((*dom).clone());
            names.push(x);
            icits.push(icit);
            ty = cod.open(g, level, binder)?;
        }
        let inst_args: Vec<Value> = match force(g, ty)? {
            Value::Data(_, args) => args.to_vec(),
            _ => unreachable!("an instance's type is an interface"),
        };
        Ok((env, types, names, icits, inst_args))
    }

    /// Each dictionary among instance `id`'s arguments (an `auto` parameter
    /// of the interface, `[field := …]`) must be the one resolution finds
    /// for it in the instance's own context, by computation, as a
    /// superclass must (§5.8 (b); multi-parameter-interfaces.md R4). So at
    /// concrete types every way to a `Field Rat` is the same one.
    fn check_dictionary_args(&self, id: DefId, interface: DataId) -> Result<()> {
        let g = &self.ev();
        let data = g.data(interface);
        if !data.auto_params().iter().any(|a| *a) {
            return Ok(());
        }
        let def = g.def(id);
        let span = def.span();
        let inst_name = def.name().to_string();
        let (env, types, names, _, inst_args) = self.instance_context(id)?;
        let level = env.len();
        for (p, (x, param_ty)) in data.params().iter().enumerate() {
            if !data.auto_params().get(p).copied().unwrap_or(false) {
                continue;
            }
            self.clear_metas();
            let mut cx = Ctx::from_parts(self, env.clone(), types.clone(), names.clone(), span);
            let goal = stitchwort_core::value::eval(g, &inst_args[..p], param_ty)?;
            let shown_goal = cx.show(&goal);
            let meta = implicit_arg(&mut cx, Icit::Auto, &goal);
            let found = match self.solve_obligations() {
                Ok(()) => self.zonk(&meta, level)?,
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(e) => {
                    return Err(Diagnostic::error(
                        "E-INSTANCE-SUPER",
                        format!(
                            "the `{shown_goal}` in `{inst_name}`'s type (its `{x}`) must be the \
                             instance the compiler finds for `{shown_goal}`, but it can't find one"
                        ),
                    )
                    .with_label(span, "this instance")
                    .with_note(e.into_data().message));
                }
            };
            let want = cx.eval(&found)?;
            if !conv(g, level, &inst_args[p], &want)? {
                let global = match force(g, goal.clone())? {
                    Value::Data(j, a) => match force(g, a[0].clone())? {
                        Value::Data(h, _) => {
                            self.tables.instances.get(&(j, h)).map(|i| i.name.clone())
                        }
                        _ => None,
                    },
                    _ => None,
                };
                let shown_found = global.unwrap_or_else(|| pretty::term(g, &names, &found));
                self.clear_metas();
                return Err(Diagnostic::error(
                    "E-INSTANCE-SUPER",
                    format!(
                        "the `{shown_goal}` in `{inst_name}`'s type (its `{x}`) isn't \
                         `{shown_found}`"
                    ),
                )
                .with_label(span, "this instance")
                .with_note(format!(
                    "a global instance's dictionary arguments must be the instances the compiler \
                     finds for them, so that every way of reaching {} `{shown_goal}` agrees: leave \
                     `[{x} := …]` out to have it filled in",
                    crate::article(&shown_goal)
                )));
            }
        }
        self.clear_metas();
        Ok(())
    }

    /// Each superclass path of instance `id` against the instance found
    /// for it. A parent with no instance for `head` that search can't find
    /// either is supplied by `id` when this module may declare it (D4017,
    /// iso-transport.md §3b): returned, to register once `id` is valid. A
    /// second path to a supplied parent must agree with the first.
    fn check_supers(
        &self,
        id: DefId,
        interface: DataId,
        head: DataId,
        paths: &[Vec<(usize, DataId)>],
    ) -> Result<Vec<Supplied>> {
        let mut supplied: Vec<Supplied> = Vec::new();
        let g = &self.ev();
        let def = g.def(id);
        let span = def.span();
        let inst_name = def.name().to_string();
        let (env, types, names, icits, inst_args) = self.instance_context(id)?;
        let level = env.len();
        let inst = icits
            .iter()
            .enumerate()
            .fold(Term::Def(id), |t, (l, icit)| {
                Term::app_icit(t, Term::Var(level - 1 - l), *icit)
            });
        let arg = inst_args[0].clone();
        for path in paths {
            self.clear_metas();
            let mut cx = Ctx::from_parts(self, env.clone(), types.clone(), names.clone(), span);
            // `N.p`, by the record's own projections.
            let mut term = inst.clone();
            let mut at = interface;
            let mut args = inst_args.clone();
            let mut shown = Vec::new();
            for &(field, parent) in path {
                let proj = self.tables.interfaces[&at].projections[field];
                let (next, rest) = parent_step(&cx, proj, parent, &args, &term)?;
                term = next;
                args = std::iter::once(arg.clone()).chain(rest).collect();
                shown.push(g.data(at).ctors()[0].fields[field].0.to_string());
                at = parent;
            }
            let goal = Value::Data(at, args.into());
            let shown_goal = cx.show(&goal);
            let shown_path = shown.join(".");
            // A second path to a parent this instance supplies: the same
            // dictionary as the first, by computation.
            if let Some(first) = supplied.iter().find(|s| s.parent == at) {
                let (have, want) = (cx.eval(&term)?, cx.eval(&first.body)?);
                if !conv(g, level, &have, &want)? {
                    return Err(Diagnostic::error(
                        "E-INSTANCE-SUPER",
                        format!(
                            "the `{shown_goal}` inside `{inst_name}` (its `{shown_path}`) isn't \
                             its `{}`, which supplies `{shown_goal}`",
                            first.path
                        ),
                    )
                    .with_label(span, "this instance")
                    .with_note(format!(
                        "`{shown_goal}` has no instance of its own, so `{inst_name}` supplies \
                         its `{}` as one; every way of reaching {} `{shown_goal}` inside it must \
                         agree",
                        first.path,
                        crate::article(&shown_goal)
                    )));
                }
                continue;
            }
            let entry = self.tables.instances.get(&(at, head));
            // Supplied by another instance: two instances would each give
            // it, and neither is chosen by order (iso-transport.md §3.3).
            if let Some(other) = entry
                && let Some(by) = other.supplier
                && by != id
            {
                let by_def = g.def(by);
                return Err(Diagnostic::error(
                    "E-INSTANCE-OVERLAP",
                    format!(
                        "`{inst_name}` and `{}` would both supply `{shown_goal}`",
                        by_def.name()
                    ),
                )
                .with_label(span, "this instance")
                .with_label(by_def.span(), format!("`{}` supplies it", other.name))
                .with_note(format!(
                    "an instance supplies the parents its type has no instance of, but two \
                     instances can't supply the same one; declare `{shown_goal}` once, and both \
                     must agree with it"
                )));
            }
            let has_entry = entry.is_some();
            let meta = implicit_arg(&mut cx, Icit::Auto, &goal);
            let found = match self.solve_obligations() {
                Ok(()) => self.zonk(&meta, level)?,
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(e) => {
                    let owns = |d: DataId| {
                        self.tables
                            .data_owners
                            .get(&d)
                            .map(String::as_str)
                            .unwrap_or("Std")
                            == self.module_owner()
                    };
                    // No instance at all: this one supplies it (D4017).
                    if !has_entry && (owns(at) || owns(head)) {
                        self.clear_metas();
                        supplied.push(Supplied {
                            parent: at,
                            path: shown_path,
                            ty: cx.quote_folded(&goal)?,
                            body: term,
                        });
                        continue;
                    }
                    let mut d = Diagnostic::error(
                        "E-INSTANCE-SUPER",
                        format!(
                            "the `{shown_goal}` inside `{inst_name}` (its `{shown_path}`) must be \
                             the instance the compiler finds for `{shown_goal}`, but it can't \
                             find one"
                        ),
                    )
                    .with_label(span, "this instance");
                    d = d.with_note(e.into_data().message);
                    if !has_entry {
                        d = d.with_note(format!(
                            "an instance supplies the parents its type has no instance of only \
                             in a module that owns the parent's interface or the type; declare \
                             `{shown_goal}` there"
                        ));
                    }
                    return Err(d);
                }
            };
            let (have, want) = (cx.eval(&term)?, cx.eval(&found)?);
            if !conv(g, level, &have, &want)? {
                // The instance found, by name if it's a global one (its
                // value would show as its body).
                let global = match force(g, arg.clone())? {
                    Value::Data(h, _) => {
                        self.tables.instances.get(&(at, h)).map(|i| i.name.clone())
                    }
                    _ => None,
                };
                let shown_found = global.unwrap_or_else(|| pretty::term(g, &names, &found));
                return Err(Diagnostic::error(
                    "E-INSTANCE-SUPER",
                    format!(
                        "the `{shown_goal}` inside `{inst_name}` (its `{shown_path}`) isn't \
                         `{shown_found}`"
                    ),
                )
                .with_label(span, "this instance")
                .with_note(format!(
                    "a global instance's superclasses must be the instances the compiler finds \
                     for them, so that every way of reaching {} `{shown_goal}` agrees: leave \
                     `{}` out to have it filled in, or give `{shown_found}`",
                    crate::article(&shown_goal),
                    shown[0]
                )));
            }
        }
        self.clear_metas();
        Ok(supplied)
    }

    /// `E-INSTANCE-REDUNDANT`: a signature `ty` (a closed term) that asks for
    /// an interface and, on the same type, one of its superclasses (§5.8
    /// (c)).
    pub(crate) fn check_redundant(&self, ty: &Term, span: Span) -> Result<()> {
        // Only a signature asking for two interfaces or more can be
        // redundant: counted on the term, so an ordinary signature isn't
        // evaluated (its types may mention a definition that's expensive to
        // compute, which evaluating would).
        let mut asking = 0;
        let mut rest = ty;
        while let Term::Pi(_, icit, dom, cod, _) = rest.strip_loc() {
            if *icit == Icit::Auto
                && let Term::Data(i, _) = dom.strip_loc().spine().0.strip_loc()
                && self.is_interface(*i)
            {
                asking += 1;
            }
            rest = cod;
        }
        if asking < 2 {
            return Ok(());
        }
        let g = &self.ev();
        let mut asked: Vec<(Name, DataId, Value)> = Vec::new();
        let mut value = stitchwort_core::value::eval(g, &[], ty)?;
        let mut level = 0;
        let mut names = Vec::new();
        while let Value::Pi(x, icit, dom, cod, binder) = force(g, value.clone())? {
            if icit == Icit::Auto
                && let Value::Data(i, args) = force(g, (*dom).clone())?
                && self.is_interface(i)
            {
                asked.push((x.clone(), i, args[0].clone()));
            }
            names.push(x);
            value = cod.open(g, level, binder)?;
            level += 1;
        }
        for (x, i, a) in &asked {
            for path in self.super_paths(*i) {
                let parent = path.last().expect("not empty").1;
                for (y, j, b) in &asked {
                    if *j == parent && conv(g, level, a, b)? {
                        let shown = |d: DataId, v: &Value| {
                            format!(
                                "{} {}",
                                g.data(d).name(),
                                pretty::value_for_message_in(g, self, &names, v)
                            )
                        };
                        let param = |n: &Name, d: DataId, v: &Value| {
                            if **n == *ast::NAMELESS {
                                format!("[auto {}]", shown(d, v))
                            } else {
                                format!("[auto {n}: {}]", shown(d, v))
                            }
                        };
                        return Err(error(
                            "E-INSTANCE-REDUNDANT",
                            span,
                            format!(
                                "`{}` already contains {}; remove `{}`",
                                shown(*i, a),
                                crate::a_type(&shown(*j, b)),
                                param(y, *j, b)
                            ),
                        )
                        .with_note(format!(
                            "asking for both would give two `{}` dictionaries, which needn't \
                             agree; use the one inside `{}`",
                            shown(*j, b),
                            param(x, *i, a)
                        )));
                    }
                }
            }
        }
        Ok(())
    }
}

impl Elaborator {
    /// Whether a definition of type `ty` is a dictionary, which stays folded
    /// by name until it's taken apart (`Def::fold`): its result, after its
    /// parameters, is an interface.
    /// Read from the type as written, so nothing in it is computed unless
    /// the result is a definition's application (a synonym, perhaps): `cost
    /// = cost` isn't evaluated.
    pub(crate) fn is_dictionary_type(&self, ty: &Term) -> Result<bool> {
        if self.tables.interfaces.is_empty() {
            return Ok(false);
        }
        let g = &self.ev();
        let mut result = ty.strip_loc();
        let mut level = 0;
        while let Term::Pi(_, _, _, cod, _) = result {
            result = cod.strip_loc();
            level += 1;
        }
        Ok(match result.spine().0.strip_loc() {
            Term::Data(i, _) => self.is_interface(*i),
            Term::Def(_) => {
                let env: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
                matches!(
                    force(g, stitchwort_core::value::eval(g, &env, result)?)?,
                    Value::Data(i, _) if self.is_interface(i)
                )
            }
            _ => false,
        })
    }
}

/// Whether `goal` is an interface applied to its types: the interface and
/// the first type, which its instance is found by (any later ones are
/// determined by the instance, [`attempt`]).
pub(crate) fn interface_goal(e: &Elaborator, goal: &Value) -> Result<Option<(DataId, Value)>> {
    if e.tables.interfaces.is_empty() {
        return Ok(None);
    }
    Ok(match force(&e.ev(), goal.clone())? {
        Value::Data(i, args) if e.is_interface(i) && !args.is_empty() => Some((i, args[0].clone())),
        _ => None,
    })
}

/// The determined arguments of interface goal `goal`: those after the first.
fn determined(cx: &Ctx, goal: &Value) -> Result<Vec<Value>> {
    match force(&cx.g(), goal.clone())? {
        Value::Data(_, args) => args.iter().skip(1).map(|a| refresh(cx, a)).collect(),
        _ => Ok(Vec::new()),
    }
}

/// Unifies a found dictionary's determined arguments, `found`, with the
/// goal's, `wanted`: an error naming `source` if they differ.
fn unify_determined(
    cx: &mut Ctx,
    goal: &Value,
    interface: DataId,
    first: &Value,
    found: &[Value],
    wanted: &[Value],
    source: &str,
) -> Result<()> {
    for (i, (f, w)) in found.iter().zip(wanted).enumerate() {
        if !cx.unify(f, w)? {
            let mut args = vec![first.clone()];
            args.extend(found.iter().cloned());
            let gives = Value::Data(interface, args.into());
            // A printed type leaves out the canonical dictionary, so when
            // the argument that differs is a dictionary (or both sides print
            // the same) each side shows its own.
            let dictionary = cx.g().data(interface).auto_params().get(i + 1) == Some(&true);
            let (shown_gives, shown_goal) = if dictionary || cx.show(&gives) == cx.show(goal) {
                (cx.show_hidden(&gives), cx.show_hidden(goal))
            } else {
                (cx.show(&gives), cx.show(goal))
            };
            let error = cx
                .error(
                    "E-TYPE-MISMATCH",
                    format!("`{source}` gives `{shown_gives}`, but `{shown_goal}` is needed"),
                    format!("this needs `{shown_goal}`"),
                )
                .with_note(format!(
                    "`{}`'s parameters after the first are determined by the instance found \
                     for the first",
                    cx.g().data(interface).name()
                ));
            return Err(cx.auto_help(error));
        }
    }
    Ok(())
}

/// Spends one step of obligation tree `tree`'s budget.
fn step(cx: &Ctx, tree: usize, goal: &Value) -> Result<()> {
    let budget = cx.e.options.instance_budget.unwrap_or(BUDGET);
    let mut steps = cx.e.attempt.instance_steps.borrow_mut();
    let used = steps.entry(tree).or_insert(0);
    *used += 1;
    if *used > budget {
        return Err(Diagnostic::instance_budget(format!(
            "stopped looking for `{}` after {budget} steps; this is a limit, not a \
             missing instance",
            cx.show(goal)
        ))
        .with_label(cx.span, "while finding the instance for this")
        .with_note("pass the dictionary by name to skip the search"));
    }
    Ok(())
}

/// One try at the interface obligation `ob`, whose goal is `interface`
/// applied to `arg` (§5.5), in its context `cx`.
pub(crate) fn attempt(
    cx: &mut Ctx,
    ob: &Obligation,
    interface: DataId,
    arg: &Value,
) -> Result<Attempt> {
    match (attempt_here(cx, ob, interface, arg), &ob.note) {
        (Err(d), Some(note)) if d.kind == Kind::NoInstance => Err(d.with_note(note.clone())),
        (result, _) => result,
    }
}

fn attempt_here(cx: &mut Ctx, ob: &Obligation, interface: DataId, arg: &Value) -> Result<Attempt> {
    let g = cx.g();
    let placeholder = cx.eval(&ob.meta)?;
    // 1. Already solved, by unification.
    if !matches!(
        force(&g, placeholder.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return Ok(Attempt::Solved);
    }
    let arg = &refresh(cx, arg)?;
    let wanted = determined(cx, &ob.goal)?;
    let mut goal_args = vec![arg.clone()];
    goal_args.extend(wanted.iter().cloned());
    let goal = Value::Data(interface, goal_args.into());
    let iface_name = g.data(interface).name().to_string();
    let dict = cx.e.tables.interfaces[&interface].dict.clone();
    step(cx, ob.tree, &goal)?;
    // 3. Wait while the type's head is unknown.
    let target = force(&g, arg.clone())?;
    if let Value::Neutral(Head::Meta(m), _) = target {
        let note = match value_subject(cx, m).and_then(|s| annotation_note(cx, ob.span, m, &s)) {
            Some(note) => note,
            None => "annotate, so the type is known: e.g. `(xs: List Nat)`".to_string(),
        };
        return Ok(Attempt::Wait(
            cx.error(
                "E-INSTANCE-UNKNOWN-TYPE",
                format!("can't tell which type's `{iface_name}` to use here"),
                format!("this needs `{}`", cx.show(&goal)),
            )
            .with_note(note),
        ));
    }
    // 4. Dictionaries in scope.
    let candidates = locals(cx)?;
    let mut matched: Vec<Candidate> = Vec::new();
    for c in candidates {
        if c.interface != interface {
            continue;
        }
        step(cx, ob.tree, &goal)?;
        match tri(cx, &c.arg, arg)? {
            Tri::Equal => matched.push(c),
            Tri::Distinct => {}
            Tri::Blocked(m) => {
                return Ok(Attempt::Wait(stuck(
                    cx,
                    &goal,
                    m,
                    &format!("whether `{}` gives `{}`", c.path, cx.show(&goal)),
                )));
            }
        }
    }
    // Merge the candidates that are the same dictionary.
    let mut distinct: Vec<(Candidate, Value)> = Vec::new();
    'next: for c in matched {
        let value = cx.eval(&c.term)?;
        for (d, other) in &distinct {
            match tri(cx, &value, other)? {
                Tri::Equal => continue 'next,
                Tri::Distinct => {}
                Tri::Blocked(m) => {
                    return Ok(Attempt::Wait(stuck(
                        cx,
                        &goal,
                        m,
                        &format!(
                            "whether `{}` and `{}` are the same dictionary",
                            d.path, c.path
                        ),
                    )));
                }
            }
        }
        distinct.push((c, value));
    }
    match distinct.len() {
        0 => {}
        1 => {
            let (c, value) = distinct.pop().expect("one");
            unify_determined(cx, &goal, interface, arg, &c.rest, &wanted, &c.path)?;
            let trail = cx.metas().meta_trail.borrow().len();
            let solved = solve(cx, &placeholder, &value)?;
            if let Term::Meta(m) = ob.meta.spine().0 {
                cx.e.attempt
                    .local_dictionaries
                    .borrow_mut()
                    .insert(*m, trail);
            }
            return Ok(solved);
        }
        _ => {
            let mut paths: Vec<String> = distinct.iter().map(|(c, _)| c.path.clone()).collect();
            paths.sort();
            let listed = listed(&paths);
            return Err(cx
                .error(
                    "E-INSTANCE-AMBIGUOUS",
                    format!(
                        "{} different `{}` dictionaries are in scope: {listed}",
                        if paths.len() == 2 { "two" } else { "several" },
                        cx.show(&goal)
                    ),
                    format!("this needs `{}`", cx.show(&goal)),
                )
                .with_note(format!(
                    "nothing says they're the same, so the compiler won't choose: pass one by \
                     name, as in `[{dict} := {}]`",
                    paths[0]
                )));
        }
    }
    // 5. The global instance for the head. Over a type constructor it's
    // the type name under the lambda; the instance's head variables are then
    // found by unifying its lambda with the goal's, below.
    let former = is_type_former(&g.data(interface).params()[0].1);
    let (head, args) = match &target {
        Value::Lam(..) if former => {
            let open = Value::var_unmarked(cx.level());
            match force(&g, stitchwort_core::value::apply(&g, target.clone(), open)?)? {
                Value::Data(d, args) => (d, args),
                Value::Neutral(Head::Meta(m), _) => {
                    return Ok(Attempt::Wait(stuck(
                        cx,
                        &goal,
                        m,
                        &format!("which type `{}` is about", cx.show(&target)),
                    )));
                }
                _ => {
                    let e = none(cx, ob, interface, &goal, None);
                    return Err(crate::field_value::instance_note(cx, &goal, e));
                }
            }
        }
        Value::Data(d, args) if !former => (*d, args.clone()),
        Value::Neutral(Head::Def(_), _) => {
            if let Some(m) = unsolved_in(cx, &target)? {
                return Ok(Attempt::Wait(stuck(
                    cx,
                    &goal,
                    m,
                    &format!("which type `{}` is", cx.show(&target)),
                )));
            }
            return Err(none(cx, ob, interface, &goal, None));
        }
        _ => {
            let e = none(cx, ob, interface, &goal, None);
            return Err(crate::field_value::instance_note(cx, &goal, e));
        }
    };
    let Some(info) = cx.e.tables.instances.get(&(interface, head)) else {
        return Err(none(cx, ob, interface, &goal, Some(head)));
    };
    if !info.valid {
        let name = info.name.clone();
        let failed = g.def(info.def).state() == stitchwort_core::globals::State::Failed;
        // It has an error: what needs it waits for it, as for any
        // declaration with one, reported there (tests-with-errors.md §4.2).
        if failed && let Some(key) = cx.e.instance_key(info.def) {
            crate::module::note_failed_used(&key);
            // A derive that met this records it (`derive*.rs`), so a use of
            // the type's instance waits for it (SW-3078).
            cx.e.decl.failed_instance.replace(Some(info.def));
            return Err(crate::module::failed_name(&ast::Name {
                text: name,
                span: cx.span,
            }));
        }
        let reason = if failed || cx.e.kernel.def(info.def).defined() {
            format!("`{name}` has errors")
        } else {
            format!(
                "`{name}` isn't finished here: it can't be used inside its own definition, or one it depends on"
            )
        };
        return Err(cx
            .error(
                "E-INSTANCE-NONE",
                format!(
                    "can't use the instance `{name}` for `{}` here",
                    cx.show(&goal)
                ),
                format!("this needs `{}`", cx.show(&goal)),
            )
            .with_kind(Kind::NoInstance)
            .with_note(reason));
    }
    let (def, params) = (info.def, info.params.clone());
    // An argument of the head that's a dictionary, equated with an unknown,
    // isn't a solution: wait for the unknown's own obligation (§5.5 step 5).
    let data = g.data(head);
    let binders = data.params().iter().chain(data.indices());
    for ((_, ty), value) in binders.zip(&args) {
        if let Term::Data(j, _) = ty.strip_loc()
            && cx.e.is_interface(*j)
            && let Value::Neutral(Head::Meta(m), _) = force(&g, value.clone())?
        {
            return Ok(Attempt::Wait(stuck(
                cx,
                &goal,
                m,
                &format!(
                    "the dictionary that `{}` gives `{}`",
                    cx.show(&target),
                    g.def(def).name()
                ),
            )));
        }
    }
    // Commit: the instance, applied to the head's arguments and a new
    // obligation for each prerequisite.
    let mut term = Term::Def(def);
    let mut ty = g.def(def).ty_value().clone();
    for p in &params {
        let Value::Pi(_, icit, dom, cod, _) = force(&g, ty.clone())? else {
            unreachable!("an instance's parameters")
        };
        let (arg_term, value) = match p {
            // As written, so that a `let`'s value among them (`Mod
            // chosen.modulus`) is still the call it is the value of, which
            // zonking and an operator's projection fold back to the
            // variable (SW-5953); read back folded, a call that steps at
            // once is its result, which nothing folds.
            InstanceParam::Head(k) if !former => (
                stitchwort_core::value::quote_as_written(&g, cx.level(), &args[*k])?,
                args[*k].clone(),
            ),
            // Under the lambda, `args` are in its scope: unification
            // finds these.
            InstanceParam::Head(_) | InstanceParam::Determined => {
                let meta = cx.fresh_meta_of(&dom);
                let value = cx.eval(&meta)?;
                (meta, value)
            }
            InstanceParam::Prerequisite => {
                let meta = crate::check::prerequisite_arg(cx, &dom, ob.tree);
                let value = cx.eval(&meta)?;
                (meta, value)
            }
        };
        term = Term::app_icit(term, arg_term, icit);
        ty = cod.apply(&g, value)?;
    }
    if former {
        let Value::Data(_, found) = force(&g, ty.clone())? else {
            unreachable!("an instance's type is an interface")
        };
        if !cx.unify(&found[0], &target)? {
            let name = g.def(def).name().to_string();
            // The instance's type as declared, in its parameters' names.
            let mut names = Vec::new();
            let mut declared = g.def(def).ty();
            while let Term::Pi(x, _, _, cod, _) = declared.strip_loc() {
                names.push(x.clone());
                declared = cod;
            }
            return Err(none(cx, ob, interface, &goal, None).with_note(format!(
                "`{name}` is the instance for `{}`, and it's `{}`, which this isn't",
                g.data(head).name(),
                pretty::term(&g, &names, declared)
            )));
        }
    }
    if !wanted.is_empty() {
        let Value::Data(_, found) = force(&g, ty)? else {
            unreachable!("an instance's type is an interface")
        };
        let found: Vec<Value> = found.iter().skip(1).cloned().collect();
        let name = g.def(def).name().to_string();
        unify_determined(cx, &goal, interface, arg, &found, &wanted, &name)?;
    }
    let value = cx.eval(&term)?;
    solve(cx, &placeholder, &value)
}

fn solve(cx: &mut Ctx, placeholder: &Value, value: &Value) -> Result<Attempt> {
    if !cx.unify(placeholder, value)? {
        return Err(cx.error(
            "E-INTERNAL",
            "internal error: a found instance doesn't fit",
            "here",
        ));
    }
    Ok(Attempt::Solved)
}

/// The value whose type unknown `m` is part of, if one was noted when it
/// was checked ([`crate::state::MetaSubject`]): its term and type.
fn value_subject(cx: &Ctx, m: usize) -> Option<crate::state::MetaSubject> {
    cx.metas().meta_subject(m)
}

/// A note saying to annotate the value (or parameter) whose type has unknown
/// `m` (`(Set.empty: Set _)`); `None` where nothing names a type or value.
/// `at` is where the instance is needed: an unknown noted outside it is a
/// parameter's type, annotated at the binder.
fn annotation_note(
    cx: &Ctx,
    at: Span,
    m: usize,
    subject: &crate::state::MetaSubject,
) -> Option<String> {
    let g = cx.g();
    let ty = force(&g, subject.ty.clone()).ok()?;
    // `(_: _)` says nothing.
    if matches!(ty, Value::Neutral(Head::Meta(_), _)) {
        return None;
    }
    let what = pretty::term_for_message_in(&g, cx.e, &subject.names, &subject.term);
    if what.is_empty() || what.contains('…') {
        return None;
    }
    let known = cx.metas().metas.borrow()[m].span;
    let overlaps = known.file == at.file && known.start <= at.end && at.start <= known.end;
    let thing = if overlaps { "value" } else { "parameter" };
    let shown = pretty::value_for_message_in(&g, cx.e, &subject.names, &subject.ty);
    let shown = underscore_unknowns(cx, &shown);
    let mut note = format!("annotate the {thing}, so its type is known: `({what}: {shown})`");
    if has_unsolved(cx, &subject.ty).unwrap_or(false) {
        note.push_str(", filling in what `_` stands for");
    }
    Some(note)
}

/// `text` with every unknown's label (`_k`, `_k₁`) written `_`: the label is
/// the elaborator's, not something to write in source.
fn underscore_unknowns(cx: &Ctx, text: &str) -> String {
    let count = cx.metas().metas.borrow().len();
    let mut relabels = Vec::new();
    for m in 0..count {
        if cx.metas().metas.borrow()[m].solution.is_some() {
            continue;
        }
        if let Some(label) = cx.metas().meta_param_label(m)
            && label != "_"
        {
            relabels.push((label, "_".to_string()));
        }
    }
    crate::check::relabel_unknowns(text, &relabels)
}

/// "`a`, `b` and `c`".
fn listed(items: &[String]) -> String {
    let quoted: Vec<String> = items.iter().map(|i| format!("`{i}`")).collect();
    match quoted.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => quoted.join(""),
    }
}

/// The error for an obligation still blocked on unknown `m` when nothing
/// more can be solved: `E-INSTANCE-STUCK`.
fn stuck(cx: &Ctx, goal: &Value, m: usize, what: &str) -> Diagnostic {
    let shown_meta = cx.show(&Value::Neutral(
        Head::Meta(m),
        stitchwort_core::value::Spine::new(),
    ));
    // Naming the part of the type that's unknown (the `a` of `List _`) says
    // more than the bare `_`, which may stand anywhere in the goal.
    let part = unknown_part(cx, goal, m);
    let mut d = match &part {
        Some((param, ty)) => cx.error(
            "E-INSTANCE-STUCK",
            format!("can't tell {what} yet: the `{param}` of `{ty}` isn't known"),
            format!("this needs `{}`", cx.show(goal)),
        ),
        None => cx.error(
            "E-INSTANCE-STUCK",
            format!("can't tell {what} until `{shown_meta}` is known"),
            format!("this needs `{}`", cx.show(goal)),
        ),
    };
    let span = cx.metas().metas.borrow()[m].span;
    if span != cx.span {
        d = d.with_label(
            span,
            match &part {
                Some((param, ty)) => format!("the `{param}` of `{ty}` isn't known here"),
                None => format!("`{shown_meta}` is what goes here"),
            },
        );
    }
    d.with_note("pass the dictionary by name, or annotate")
}

/// The innermost type former in `ty` that has unknown `m` as an argument:
/// that argument's parameter name, and the type shown as written (`a`,
/// `List _`).
fn unknown_part(cx: &Ctx, ty: &Value, m: usize) -> Option<(String, String)> {
    let g = cx.g();
    let Value::Data(id, args) = force(&g, ty.clone()).ok()? else {
        return None;
    };
    for arg in args.iter() {
        // Depth: one frame per type former nested in a stuck instance's type,
        // which can be computed (`nest _ 5000`): the search that got stuck on
        // it walked it under the stack guard, in larger frames.
        if let Some(found) = unknown_part(cx, arg, m) {
            return Some(found);
        }
    }
    let at = args.iter().position(
        |arg| matches!(force(&g, arg.clone()), Ok(Value::Neutral(Head::Meta(k), _)) if k == m),
    )?;
    let (param, _) = g.data(id).params().get(at)?;
    Some((param.to_string(), cx.show(&Value::Data(id, args))))
}

/// Why there's no `Ord` for `ty`, for a note: that it wasn't derived, and
/// why, or that functions can't be ordered. Shared by `E-INSTANCE-NONE` and
/// the `<` that a type without `Ord` can't use (`numbers.rs`).
pub(crate) fn no_ord_note(e: &Elaborator, ty: &Value) -> Option<String> {
    let g = e.ev();
    match force(&g, ty.clone()).unwrap_or(ty.clone()) {
        Value::Data(t, _) => e
            .tables
            .no_ord
            .get(&t)
            .map(|why| format!("`Ord` isn't derived for `{}`: {why}", g.data(t).name())),
        Value::Pi(..) => Some("functions can't be ordered".into()),
        _ => None,
    }
}

/// For each instance of `interface` whose signature failed, so it was never
/// registered: a note that the search may have failed because of it
/// (tests-with-errors.md §4.2). Its signature is gone, so only the
/// interface it names is known, not the type; but an instance that a mark
/// asks for is of the marked type, so it is left out where `head`, the type an
/// instance is wanted for, is another.
pub(crate) fn failed_signature_notes(
    e: &Elaborator,
    interface: DataId,
    head: Option<DataId>,
) -> Vec<String> {
    let name = e.ev().data(interface).name().to_string();
    let short = name.rsplit('.').next().unwrap_or(&name);
    (e.session.failed_decls.iter())
        .filter(|f| f.own && f.instance_of.as_deref() == Some(short))
        .filter_map(|f| {
            let Some((mark, ty)) = crate::marks::Mark::generated_for(&f.name) else {
                return Some(format!(
                    "`{}`, used here, has errors; this may be a result of them",
                    f.name
                ));
            };
            let is_its = |h| {
                **e.ev().data(h).name() == *ty && e.data_key(h).starts_with("Std.") == f.library
            };
            head.is_none_or(is_its).then(|| {
                format!(
                    "`{ty}`'s mark, `@[{}]`, has an error; this may be a result of it",
                    mark.name
                )
            })
        })
        .collect()
}

impl Elaborator {
    /// Whether the type's words are written, as its `spelling`.
    pub(crate) fn has_spelling(&self, ty: DataId) -> bool {
        (self.scope.get(&format!("{}.spelling", self.data_key(ty)))).is_some()
    }
}

/// For a type of the program's whose constructors have no fields, and an
/// interface that a mark says such a type can have from its words: what to
/// write for it ([`crate::marks::words`]). `marked` is as it is there.
pub(crate) fn words_note(
    e: &Elaborator,
    interface: DataId,
    held: DataId,
    marked: bool,
) -> Option<String> {
    let data = e.kernel.data(held);
    let key = e.data_key(held);
    if key.starts_with("Std.")
        || !data.params().is_empty()
        || data.ctors().is_empty()
        || data.ctors().iter().any(|ctor| !ctor.fields.is_empty())
    {
        return None;
    }
    e.declare_marks();
    let words = words_for(e, interface)?;
    let ctors: Vec<&str> = (data.ctors().iter())
        .map(|ctor| ctor.name.rsplit('.').next().unwrap_or(&ctor.name))
        .collect();
    let spelled = e.has_spelling(held);
    crate::marks::words(
        data.name(),
        &ctors,
        words.interface,
        words.closed,
        spelled,
        marked,
    )
}

/// What a mark says of `interface` for a type of words.
fn words_for(e: &Elaborator, interface: DataId) -> Option<&'static crate::marks::Words> {
    crate::marks::all().flat_map(|mark| mark.words).find(
        |words| matches!(e.scope.get(words.interface), Some((Global::Data(d), _)) if d == interface),
    )
}

/// [`words_note`] for a type with one more constructor, which holds a text:
/// any word that is none of the others'. For an interface that a type of
/// words has, or for one that a call of the function that spells a closed
/// type asks for (`Finite`), where only the open spelling is shown.
pub(crate) fn open_words_note(cx: &Ctx, interface: DataId, held: DataId) -> Option<String> {
    let e = cx.e;
    let data = e.kernel.data(held);
    let key = e.data_key(held);
    if key.starts_with("Std.") || !data.params().is_empty() {
        return None;
    }
    let is_text = |ty: &Term| match ty.strip_loc() {
        Term::Data(d, _) => e.data_key(*d) == "Std.Text",
        _ => false,
    };
    let mut known = Vec::new();
    let mut other = None;
    for ctor in data.ctors() {
        let name = ctor.name.rsplit('.').next().unwrap_or(&ctor.name);
        match &ctor.fields[..] {
            [] => known.push(name),
            [(_, ty)] if other.is_none() && is_text(ty) => other = Some(name),
            _ => return None,
        }
    }
    let other = other.filter(|_| !known.is_empty())?;
    e.declare_marks();
    let (shown, words) = match words_for(e, interface) {
        Some(words) => (Some(words.interface), words),
        None => {
            let Some(crate::auto::Wanted::Call(call)) = &cx.auto_call else {
                return None;
            };
            let called = |words: &crate::marks::Words| {
                crate::marks::Words::maker(words.closed).is_some_and(
                    |make| matches!(e.scope.get(&make), Some((Global::Def(d), _)) if d == call.to),
                )
            };
            let words = (crate::marks::all().flat_map(|mark| mark.words))
                .find(|words| !words.open.is_empty() && called(words))?;
            (None, words)
        }
    };
    if words.open.is_empty() {
        return None;
    }
    // A mark that writes the type as words makes it a map's key too, which
    // one that writes it as an object doesn't.
    let by_mark = crate::marks::all().find(|mark| {
        !mark.open_spelling.is_empty()
            && matches!(e.scope.get(mark.key.interface), Some((Global::Data(key), _))
                if e.has_written_instance(held, key) && !e.has_instance_by_hand(held, key))
    });
    let open = crate::marks::OpenWords {
        ty: data.name(),
        known: &known,
        other,
        by_mark: by_mark.map(|mark| mark.open_spelling),
        spelled: shown.is_some() && e.has_spelling(held),
    };
    crate::marks::open_words(&open, shown, words.open)
}

/// A proposition given where a value of any type was wanted
/// ([`note_given_prop`]).
pub(crate) struct GivenProp {
    span: Span,
    /// The variables in scope, which `term` is in.
    level: usize,
    term: Term,
}

/// What to write instead of a proposition that is to be shown.
pub(crate) const DECIDABLE_NOTE: &str = "a comparison is a proposition unless a `Bool` is asked \
    for, and only the `Bool` can be shown: write it in brackets with its type, as in \
    `(a < b: Bool)`";

/// Notes the proposition `term` if the type `expected` of it isn't known yet.
pub(crate) fn note_given_prop(cx: &Ctx, term: &Term, expected: &Value) -> Result<()> {
    if !matches!(
        force(&cx.g(), expected.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return Ok(());
    }
    let given = GivenProp {
        span: cx.span,
        level: cx.level(),
        term: term.clone(),
    };
    cx.e.decl.given_props.borrow_mut().push(given);
    Ok(())
}

/// Whether the proposition `term` can be written as a `Bool`. For a message:
/// nothing it does is kept.
pub(crate) fn decided(cx: &Ctx, term: &Term) -> bool {
    let mut cx = Ctx::from_parts(
        cx.e,
        cx.env.to_vec(),
        cx.types.to_vec(),
        cx.names.to_vec(),
        cx.span,
    );
    let found = crate::undo::for_a_hint(&mut cx, |cx| {
        Ok(crate::undo::only_to_say(cx, |cx| {
            crate::bind::decide(cx, term).is_ok()
        }))
    });
    matches!(found, Ok(Some(true)))
}

/// Whether propositions were given in the code where `cx` stands, all of them
/// such that [`decided`] holds.
fn given_props_decided(cx: &Ctx) -> bool {
    let inside =
        |at: Span| at.file == cx.span.file && cx.span.start <= at.start && at.end <= cx.span.end;
    let given: Vec<Term> = (cx.e.decl.given_props.borrow().iter())
        .filter(|given| inside(given.span) && given.level == cx.level())
        .map(|given| given.term.clone())
        .collect();
    !given.is_empty() && given.iter().all(|term| decided(cx, term))
}

/// `E-INSTANCE-NONE` for `goal`, that of `ob`, with what might help.
fn none(
    cx: &Ctx,
    ob: &Obligation,
    interface: DataId,
    goal: &Value,
    head: Option<DataId>,
) -> Diagnostic {
    let g = cx.g();
    let e = cx.e;
    // A derived instance that wasn't built because a field's instance has
    // an error: what needs it waits for that instance, as it would for any
    // declaration with an error (SW-3078).
    if let Some(head) = head
        && let Some(&def) = e.session.derive_waiting.borrow().get(&(head, interface))
        && e.kernel.def(def).state() == stitchwort_core::globals::State::Failed
    {
        // A derive over this type (an `Outer` whose field is it) waits for
        // the same instance (SW-3078).
        cx.e.decl.failed_instance.replace(Some(def));
        if let Some(key) = e.instance_key(def) {
            crate::module::note_failed_used(&key);
        }
        let path = e.kernel.def(def).name().to_string();
        let text = path.rsplit('.').next().unwrap_or(&path).to_string();
        return crate::module::failed_name(&ast::Name {
            text,
            span: cx.span,
        });
    }
    let iface_name = g.data(interface).name().to_string();
    let dict = e.tables.interfaces[&interface].dict.clone();
    let arg = match goal {
        Value::Data(_, args) => args[0].clone(),
        _ => unreachable!(),
    };
    let mut d = cx
        .error(
            "E-INSTANCE-NONE",
            format!("no `{iface_name}` instance for `{}`", cx.show(&arg)),
            format!("this needs `{}`", cx.show(goal)),
        )
        .with_kind(Kind::NoInstance);
    d = crate::effects::marked_unrun(cx, &arg, d);
    // For equality: why `==` wasn't derived, or why it can't be.
    if Some(interface) == dec_eq(e) {
        match force(&g, arg.clone()).unwrap_or(arg.clone()) {
            Value::Data(t, _) => {
                if let Some(why) = e.tables.no_eq.get(&t) {
                    d = d.with_note(format!(
                        "`==` isn't derived for `{}`: {why}",
                        g.data(t).name()
                    ));
                }
            }
            Value::Pi(..) => {
                d = d.with_generic_note("functions can't be compared: there's no `==` on them");
            }
            other if crate::quot::is_quotient_type(&other) => {
                d = d.with_note(crate::quot::NO_DERIVED_EQ);
            }
            _ => {}
        }
    }
    // For `Show`: why it wasn't derived.
    if Some(interface) == show(e) {
        match force(&g, arg.clone()).unwrap_or(arg.clone()) {
            Value::Data(t, _) => {
                if let Some(why) = e.tables.no_show.get(&t) {
                    d = d.with_note(format!(
                        "`Show` isn't derived for `{}`: {why}",
                        g.data(t).name()
                    ));
                }
            }
            Value::Pi(..) => {
                d = d.with_note("functions can't be shown");
            }
            Value::Sort(stitchwort_core::Sort::Prop) if given_props_decided(cx) => {
                d = d.with_note(DECIDABLE_NOTE);
            }
            _ => {}
        }
    }
    // For `Finite`: why it wasn't derived.
    if Some(interface) == finite(e) {
        match force(&g, arg.clone()).unwrap_or(arg.clone()) {
            Value::Data(t, _) => {
                if let Some(why) = e.tables.no_finite.get(&t) {
                    d = d.with_note(format!(
                        "`Finite` isn't derived for `{}`: {why}",
                        g.data(t).name()
                    ));
                }
            }
            Value::Pi(..) => {
                d = d.with_note("there's no list of every function");
            }
            _ => {}
        }
    }
    // For `Ord`: why it wasn't derived.
    if Some(interface) == ord(e)
        && let Some(note) = no_ord_note(e, &arg)
    {
        d = d.with_note(note);
    }
    match head {
        Some(h) => {
            let owner = |d: DataId| {
                e.tables
                    .data_owners
                    .get(&d)
                    .cloned()
                    .unwrap_or_else(|| "Std".to_string())
            };
            let (io, ho) = (owner(interface), owner(h));
            // A program can't add to `Std`, so only the other owner is any
            // use to it.
            let user = !e.unit.loading_prelude;
            let where_ = if io == ho || (user && io == "Std") {
                format!("in `{ho}`")
            } else if user && ho == "Std" {
                format!("in `{io}`")
            } else {
                format!(
                    "in `{io}` (which owns `{iface_name}`) or `{ho}` (which owns `{}`)",
                    g.data(h).name()
                )
            };
            // A format's interface: the type is marked, not given an
            // instance (`marks.rs`).
            e.declare_marks();
            let mark = crate::marks::all().find(|mark| {
                e.scope
                    .get(mark.interface)
                    .is_some_and(|(global, _)| global == Global::Data(interface))
            });
            // A type of words, which a mark on it would give, and none are
            // written yet: as a value, or as a map's key.
            let gives = crate::marks::all().find(|m| {
                let is = |name: &str| {
                    (e.scope.get(name)).is_some_and(|(g, _)| g == Global::Data(interface))
                };
                let has = |name: &str| {
                    (e.scope.get(name)).is_some_and(
                        |(g, _)| matches!(g, Global::Data(d) if e.has_written_instance(h, d)),
                    )
                };
                is(m.interface) || is(m.key.interface) && !has(m.interface)
            });
            let gives = gives.filter(|m| {
                user && m.made == crate::marks::Made::Described
                    && !e.has_spelling(h)
                    && words_note(e, interface, h, false).is_some()
            });
            if let Some(mark) = gives {
                let ctor = g.data(h).ctors()[0].name.to_string();
                let first = ctor.rsplit('.').next().unwrap_or(&ctor);
                d = d.with_note(format!(
                    "only marked types convert: {}",
                    crate::attributes::mark_gives_words(mark, g.data(h).name(), first)
                ));
            } else if let Some(mark) = mark.filter(|_| user && ho != "Std") {
                let why = match mark.made {
                    crate::marks::Made::Described => "only marked types convert: ",
                    crate::marks::Made::Folded => "",
                };
                let name = g.data(h).name();
                let refused = (e.refused_types().iter()).any(|(d, _)| *d == h);
                d = d.with_note(if refused {
                    format!(
                        "the mark on `{name}` can't be used, as the error there says, so it \
                         gives no instance: declare an instance of `{iface_name}` for `{name}` by \
                         hand {where_}"
                    )
                } else {
                    format!(
                        "{why}mark `{name}` with `@[{}]` where it is declared, \
                         or declare an instance of `{iface_name}` for it by hand {where_}",
                        mark.name
                    )
                });
            } else if !(user && io == "Std" && ho == "Std") {
                let note = format!(
                    "an instance of `{iface_name}` for `{}` can be declared {where_}",
                    g.data(h).name()
                );
                d.detail_mut().declare_note = Some(note.clone());
                d = d.with_note(note);
            }
            if user
                && let Some(note) = words_note(e, interface, h, gives.is_some())
                    .or_else(|| open_words_note(cx, interface, h))
            {
                d = d.with_note(note);
            }
        }
        // The obligation's own note names the right `[auto …]` to add, and
        // [`attempt`] adds it.
        None => {
            if ob.note.is_none()
                && let Value::Neutral(Head::Var(_, _, _), _) =
                    force(&g, arg.clone()).unwrap_or(arg.clone())
            {
                d = d.with_note(format!(
                    "`{}` is a type variable: ask for its instance with `[auto {dict}: {}]`",
                    cx.show(&arg),
                    cx.show(goal)
                ));
            }
        }
    }
    for note in failed_signature_notes(e, interface, head) {
        d = d.with_note(note);
    }
    // Instances of this module that aren't checked where this is.
    for name in e.unchecked_instances(interface) {
        if let Some((mark, ty)) = crate::marks::Mark::generated_for(&name) {
            // Every such instance is listed, and a mark's is for one type, of
            // this module's.
            if head.is_none_or(|h| *g.data(h).path() != e.unit.path(&ty.into())) {
                continue;
            }
            d = d.with_note(format!(
                "`{ty}` is marked `@[{}]`, but its instance is checked after this, since it \
                 depends on it: move what it needs out of this declaration",
                mark.name
            ));
            continue;
        }
        d = d.with_note(format!(
            "`{name}` is an instance in this module, but it's checked after this, since it \
             depends on it: move what it needs out of this declaration, or pass it by name"
        ));
    }
    // Named alternatives of the right type. To the read recorder one scan,
    // which reads nothing else: the definitions are the session's, more
    // than the module sees, and the scan's answer covers those it does.
    // Only those it sees are offered (`auto::visible`), so the notes don't
    // depend on what else the run checked. A search whose error is only
    // tested (`findable`, as deriving does) doesn't look.
    if e.only_tested() {
        return d;
    }
    crate::reads::note_scan();
    let paused = g.env.pause_reads();
    let saved = crate::reads::take();
    let mut hints = 0;
    for (k, def) in g.env.defs().iter().enumerate() {
        if hints == 3 {
            break;
        }
        if !def.defined() || def.instance() {
            continue;
        }
        // Forced, as a kept type is glued: a dictionary's type may be
        // written through a nickname.
        if let Ok(Value::Data(i, args)) = force(&g, def.ty_value().clone())
            && i == interface
            && conv(&g, cx.level(), &args[0], &arg).unwrap_or(false)
            && !e.tables.helper_keys.contains_key(&e.def_key(DefId(k)))
            && crate::auto::visible(e, DefId(k))
        {
            d = d.with_note(format!(
                "`{}` has type `{}`: pass it with `[{dict} := {}]`",
                def.name(),
                cx.show(goal),
                def.name()
            ));
            hints += 1;
        }
    }
    if let Some(saved) = saved {
        crate::reads::resume(saved);
    }
    g.env.resume_reads(paused);
    // Definitions of namespaces the module doesn't import, which a check
    // of it alone hasn't loaded: their types are known only as written, so
    // the note says what to look for. Writing the full path imports it.
    if e.unit.module.closure.is_some() {
        let name = g.data(interface).name().to_string();
        let short = name.rsplit('.').next().unwrap_or(&name);
        for (ns, key) in e.unimported(e.session.project.headed(short)) {
            d = d.with_note(format!(
                "`{key}`, in `{ns}`, which this namespace doesn't import, is declared as \
                 an `{short}`: if it has type `{}`, pass it with `[{dict} := {key}]`",
                cx.show(goal)
            ));
        }
    }
    d
}

/// Every dictionary in scope (§5.5 step 4): each variable whose type is an
/// interface, and every superclass path from one.
fn locals(cx: &Ctx) -> Result<Vec<Candidate>> {
    let g = cx.g();
    let mut out = Vec::new();
    for level in cx.dictionary_levels().into_iter().rev() {
        // The head is looked at glued first: forcing a glued call with
        // gluing off (as `decide` searches) evaluates it all the way down,
        // which for a hypothesis like `h: P20 n` with `P20 x := P19 x ∧ P19
        // x` takes 2^20 steps (SW-1779). Gluing changes when a value is
        // computed, not its head, so a local skipped here is one the
        // unglued force would skip too; an interface is forced as before.
        let was = g.machine.glue.replace(true);
        let head = force(&g, cx.types[level].clone());
        g.machine.glue.set(was);
        if !matches!(head?, Value::Data(i, _) if cx.e.is_interface(i)) {
            continue;
        }
        let Value::Data(i, args) = force(&g, cx.types[level].clone())? else {
            continue;
        };
        if !cx.e.is_interface(i) {
            continue;
        }
        let mut pending = vec![Candidate {
            term: Term::Var(cx.level() - 1 - level),
            path: cx.names[level].to_string(),
            interface: i,
            arg: args[0].clone(),
            rest: args.iter().skip(1).cloned().collect(),
        }];
        while let Some(c) = pending.pop() {
            let info = &cx.e.tables.interfaces[&c.interface];
            for &(field, parent) in &info.supers {
                let proj = info.projections[field];
                let field_name = &g.data(c.interface).ctors()[0].fields[field].0;
                let mut all = vec![c.arg.clone()];
                all.extend(c.rest.iter().cloned());
                let (term, rest) = parent_step(cx, proj, parent, &all, &c.term)?;
                pending.push(Candidate {
                    term,
                    path: format!("{}.{field_name}", c.path),
                    interface: parent,
                    // A parent is about the first parameter (R1).
                    arg: c.arg.clone(),
                    rest,
                });
            }
            out.push(c);
        }
    }
    Ok(out)
}

/// The parent field `proj` (a projection, to interface `parent`) of the
/// dictionary `dict`, whose interface is applied to `args`: the projection
/// as a term, and the parent's arguments after the first (which is
/// `args[0]`, R1). Only a parent with several parameters has those, so only
/// then is the field's type evaluated.
fn parent_step(
    cx: &Ctx,
    proj: DefId,
    parent: DataId,
    args: &[Value],
    dict: &Term,
) -> Result<(Term, Vec<Value>)> {
    let g = cx.g();
    if let ([arg], 1) = (args, g.data(parent).params().len()) {
        let term = Term::app_icit(Term::Def(proj), cx.quote_folded(arg)?, Icit::Implicit);
        return Ok((Term::app(term, dict.clone()), Vec::new()));
    }
    let mut term = Term::Def(proj);
    let mut ty = g.def(proj).ty_value().clone();
    for a in args {
        let Value::Pi(_, icit, _, cod, _) = force(&g, ty)? else {
            unreachable!("a projection's type")
        };
        term = Term::app_icit(term, cx.quote_folded(a)?, icit);
        ty = cod.apply(&g, a.clone())?;
    }
    let rest = if g.data(parent).params().len() > 1 {
        let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
            unreachable!("a projection's type")
        };
        match force(&g, cod.apply(&g, cx.eval(dict)?)?)? {
            Value::Data(_, parent_args) => parent_args.iter().skip(1).cloned().collect(),
            _ => unreachable!("a parent field's type is an interface"),
        }
    } else {
        Vec::new()
    };
    Ok((Term::app(term, dict.clone()), rest))
}

/// Compares `a` and `b` without assigning any unknown that exists now
/// (§5.5): equal, rigidly distinct, or blocked on an unknown.
fn tri(cx: &mut Ctx, a: &Value, b: &Value) -> Result<Tri> {
    // A computation that was stuck on an unknown solved since is run again.
    let (a, b) = (&refresh(cx, a)?, &refresh(cx, b)?);
    let snapshot = crate::undo::Snapshot::take(cx);
    let before = cx.metas().metas.borrow().len();
    let unified = cx.unify(a, b);
    let solved = snapshot.solved_since(cx);
    snapshot.restore(cx);
    let unified = unified?;
    if unified {
        return Ok(match solved.into_iter().find(|m| *m < before) {
            Some(m) => Tri::Blocked(m),
            None => Tri::Equal,
        });
    }
    if rigidly_distinct(cx, a, b)? {
        return Ok(Tri::Distinct);
    }
    if let Some(m) = unsolved_in(cx, a)? {
        return Ok(Tri::Blocked(m));
    }
    if let Some(m) = unsolved_in(cx, b)? {
        return Ok(Tri::Blocked(m));
    }
    Ok(Tri::Distinct)
}

/// Whether `a` and `b` differ in a way no solution of the unknowns could
/// change: different type or constructor names, numbers, sorts or rigid
/// variables, or different rigid heads (`unify::rigid_head`, which the row
/// rule uses too), here or in arguments of the same name.
fn rigidly_distinct(cx: &Ctx, a: &Value, b: &Value) -> Result<bool> {
    let g = cx.g();
    let mut pending = vec![(a.clone(), b.clone())];
    while let Some((a, b)) = pending.pop() {
        let (a, b) = (force(&g, a)?, force(&g, b)?);
        let a = unfold_folded(&g, &a)?.unwrap_or(a);
        let b = unfold_folded(&g, &b)?.unwrap_or(b);
        match (&a, &b) {
            (Value::Data(d1, a1), Value::Data(d2, a2)) => {
                if d1 != d2 || a1.len() != a2.len() {
                    return Ok(true);
                }
                pending.extend(a1.iter().cloned().zip(a2.iter().cloned()));
            }
            (Value::Ctor(d1, c1, f1), Value::Ctor(d2, c2, f2)) => {
                if d1 != d2 || c1 != c2 || f1.len() != f2.len() {
                    return Ok(true);
                }
                pending.extend(f1.iter().cloned().zip(f2.iter().cloned()));
            }
            (Value::Nat(m), Value::Nat(n)) if m != n => return Ok(true),
            (Value::Sort(s), Value::Sort(t)) if s != t => return Ok(true),
            (Value::Neutral(Head::Var(x, _, _), s), Value::Neutral(Head::Var(y, _, _), t))
                if s.is_empty() && t.is_empty() && x != y =>
            {
                return Ok(true);
            }
            // Different rigid heads, as the row rule classifies them
            // (`unify::rigid_head`); two data types were compared above.
            _ => {
                if let (Some(k), Some(l)) = (rigid_head(&g, &a), rigid_head(&g, &b))
                    && k != l
                {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// `v` read back for the scans and recomputation below: its normal form,
/// unless that has more than [`SCAN_LIMIT`] nodes (a call whose unfolding
/// computes a large structure) or takes more than
/// [`crate::check::READ_STEPS`] steps to
/// compute. Then calls are read back as calls, which is the same value and
/// still shows the unknowns among their arguments.
pub(crate) fn scanned(cx: &Ctx, v: &Value) -> Result<Term> {
    let g = cx.g();
    let read =
        crate::check::within_read_steps(&g, || quote_at_most(&g, cx.level(), v, SCAN_LIMIT))?;
    match read.flatten() {
        Some(term) => Ok(term),
        None => cx.quote_folded(v),
    }
}

/// [`scanned`] for a caller that looks only for unknowns: `None` where the
/// read-back does more than `READ_WORDS` words of big-number work and `v` as
/// written shows that there is none (`Nat.bitLengthWhen False n`, which heads
/// for 2^(2^64), SW-7616).
fn scanned_for_unknowns(cx: &Ctx, v: &Value) -> Result<Option<Term>> {
    if let Some(term) = cx.within_words(|| scanned(cx, v))? {
        return Ok(Some(term));
    }
    if cx.written_without_unknowns(v)? {
        return Ok(None);
    }
    scanned(cx, v).map(Some)
}

/// `v` with the solutions of its unknowns substituted, computed again: a
/// definition left folded because it was stuck on an unknown that's solved
/// now takes its step. Read back as written, not as its normal form: a
/// call stays the call, which steps when it's forced, and a `let`'s value
/// in it (`Mod chosen.modulus`) stays what zonking folds back to the
/// variable; its normal form would be computed again at run time wherever
/// the instance found for it is used (SW-5953).
pub(crate) fn refresh(cx: &Ctx, v: &Value) -> Result<Value> {
    let term = stitchwort_core::value::quote_as_written(&cx.g(), cx.level(), v)?;
    let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
    cx.eval(&term)
}

/// Whether `v` mentions an unknown that nothing has solved: whether
/// [`unsolved_in`] finds one, with the normal form's read-back stopped at
/// the first it meets (`value::normal_form_meets`), where the callers only
/// ask whether there is one. Past [`SCAN_LIMIT`] nodes or
/// [`crate::check::READ_STEPS`] steps it scans the value with calls as
/// written, as [`scanned`] does.
pub(crate) fn has_unsolved(cx: &Ctx, v: &Value) -> Result<bool> {
    if let Some(met) = cx.within_words(|| meets_unsolved(cx, v))? {
        return Ok(met);
    }
    if cx.written_without_unknowns(v)? {
        return Ok(false);
    }
    meets_unsolved(cx, v)
}

/// [`has_unsolved`], with no bound on big-number work.
fn meets_unsolved(cx: &Ctx, v: &Value) -> Result<bool> {
    Ok(unsolved_besides(cx, v, &|_| false)?.is_some())
}

/// An unknown that `v` mentions, that nothing has solved and that `besides`
/// doesn't take, if any.
pub(crate) fn unsolved_besides(
    cx: &Ctx,
    v: &Value,
    besides: &dyn Fn(usize) -> bool,
) -> Result<Option<usize>> {
    let g = cx.g();
    // The erased placeholder (`ELIDED`) is no unknown, and no index into
    // the store.
    let unsolved = |m: usize| m != ELIDED && g.meta_solution(m).is_none() && !besides(m);
    let met = crate::check::within_read_steps(&g, || {
        stitchwort_core::value::normal_form_meets(&g, cx.level(), v, SCAN_LIMIT, &unsolved)
    })?;
    match met.flatten() {
        Some(met) => Ok(met),
        None => {
            let term = cx.quote_folded(v)?;
            let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
            Ok(term.subterms().find_map(|(t, _)| match t {
                Term::Meta(m) if unsolved(*m) => Some(*m),
                _ => None,
            }))
        }
    }
}

/// An unknown that `v` mentions and that nothing has solved, if any.
pub(crate) fn unsolved_in(cx: &Ctx, v: &Value) -> Result<Option<usize>> {
    let Some(term) = scanned_for_unknowns(cx, v)? else {
        return Ok(None);
    };
    let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
    Ok(term.subterms().find_map(|(t, _)| match t {
        Term::Meta(m) if *m != ELIDED && cx.g().meta_solution(*m).is_none() => Some(*m),
        _ => None,
    }))
}

impl Elaborator {
    /// The instances declared in the module being elaborated, of interface
    /// `interface`, that aren't checked yet: their names.
    pub(crate) fn unchecked_instances(&self, interface: DataId) -> Vec<String> {
        let mut out = Vec::new();
        for (i, item) in self.unit.module.items.iter().enumerate() {
            if !item.instance || item.status != crate::module::Status::Waiting {
                continue;
            }
            if self.unit.module.in_current(i) {
                continue;
            }
            if item.interface == Some(Global::Data(interface)) {
                out.push(item.name.clone());
            }
        }
        out
    }

    /// The module's own decision procedures that aren't checked yet, by name.
    pub(crate) fn unchecked_decisions(&self) -> Vec<String> {
        let decidable = self
            .kernel
            .env
            .registry()
            .data(stitchwort_core::registry::Builtin::Decidable);
        let mut names = decidable.map_or(Vec::new(), |d| self.unchecked_instances(d));
        names.retain(|name| crate::marks::Mark::generated_for(name).is_none());
        names
    }

    /// Tries to solve the obligation for metavariable `meta` (just made, for
    /// an omitted superclass field) now, with any prerequisites it makes:
    /// whatever can't be solved yet is left for the end of the declaration
    /// (§5.8 (a)).
    pub(crate) fn solve_now(&self, meta: &Term) -> Result<()> {
        self.solve_tree(meta, false)
    }

    /// [`Elaborator::solve_now`], but an obligation of the tree that fails
    /// (no instance, an ambiguity) is an error now; only waiting leaves it
    /// for later.
    pub(crate) fn solve_tree(&self, meta: &Term, strict: bool) -> Result<()> {
        let Term::Meta(root) = meta.spine().0 else {
            return Ok(());
        };
        let root = *root;
        let tree = {
            let obligations = self.attempt.obligations.borrow();
            match obligations
                .iter()
                .find(|ob| matches!(ob.meta.spine().0, Term::Meta(m) if *m == root))
            {
                Some(ob) => ob.tree,
                None => return Ok(()),
            }
        };
        // Obligations stay in the list, solved or not (a solved one is
        // skipped later): `undo.rs` restores the list by its length, so
        // removing one made before a transaction that's then undone would
        // lose it.
        let mut tried = stitchwort_core::collections::HashSet::default();
        loop {
            // The next obligation of this tree not tried yet.
            let ob = self
                .attempt
                .obligations
                .borrow()
                .iter()
                .find(|ob| {
                    ob.tree == tree
                        && !matches!(ob.meta.spine().0, Term::Meta(m) if tried.contains(m))
                })
                .cloned();
            let Some(ob) = ob else { break };
            if let Term::Meta(m) = ob.meta.spine().0 {
                tried.insert(*m);
            }
            let mut ob_cx = Ctx::from_parts(
                self,
                ob.env.clone(),
                ob.types.clone(),
                ob.names.clone(),
                ob.span,
            );
            let goal = interface_goal(self, &ob.goal)?;
            let mut failed = None;
            if let Some((i, arg)) = goal {
                // A failure that isn't strict is thrown away, so its hints
                // (a scan of the environment) aren't built.
                let run = |cx: &mut Ctx| match attempt(cx, &ob, i, &arg) {
                    Ok(Attempt::Solved) => Ok(Some(())),
                    Ok(Attempt::Wait(_)) => Ok(None),
                    Err(e) if crate::undo::fatal(&e) => Err(e),
                    Err(e) => {
                        failed = Some(e);
                        Ok(None)
                    }
                };
                if strict {
                    crate::undo::transaction(&mut ob_cx, run)?;
                } else {
                    crate::check::only_tested(&mut ob_cx, |cx| crate::undo::transaction(cx, run))?;
                }
            }
            if strict && let Some(e) = failed {
                return Err(e);
            }
        }
        Ok(())
    }
}

/// The library's `DecEq`, once it's declared (docs/proposals/interfaces.md
/// §6.1).
pub(crate) fn dec_eq(e: &Elaborator) -> Option<DataId> {
    match e.scope.get("Std.DecEq") {
        Some((Global::Data(d), _)) if e.is_interface(d) => Some(d),
        _ => None,
    }
}

/// The library's `Show`, once it's declared (§5.14).
pub(crate) fn show(e: &Elaborator) -> Option<DataId> {
    match e.scope.get("Std.Show") {
        Some((Global::Data(d), _)) if e.is_interface(d) => Some(d),
        _ => None,
    }
}

/// The library's `Finite`, once it's declared (docs/proposals/decide.md
/// §6.2).
pub(crate) fn finite(e: &Elaborator) -> Option<DataId> {
    match e.scope.get("Std.Finite") {
        Some((Global::Data(d), _)) if e.is_interface(d) => Some(d),
        _ => None,
    }
}

/// The library's `Ord`, once it's declared (§6.2).
pub(crate) fn ord(e: &Elaborator) -> Option<DataId> {
    match e.scope.get("Std.Ord") {
        Some((Global::Data(d), _)) if e.is_interface(d) => Some(d),
        _ => None,
    }
}

/// A decision of `x = y`, for `x y: ty`, from the `DecEq` instance for `ty`
/// (§5.12). It's found now if it can be; an error if there's none. If the
/// instance found is a global instance whose body is a record literal
/// (unfolded from its name, `Def::fold`), the
/// decision is its `decide` field applied to `x` and `y`, which is the term a
/// search for a decision procedure used to give (`Nat.decEq x y`); otherwise
/// it's `DecEq.decide x y` with that dictionary, found later if it can't be
/// yet.
///
/// `written` is the equation as it was before it was computed: a side that is
/// certain to be too large to write out is taken from there. A map's value has
/// the proof that its keys are in order, and that the proof of each map it was
/// made from, twice (SW-9407).
pub(crate) fn decide_eq(
    cx: &mut Ctx,
    ty: &Value,
    (x, y): (&Value, &Value),
    written: Option<&Term>,
) -> Result<Term> {
    let (x_written, y_written) = match written.map(Term::strip_loc) {
        Some(Term::Eq(_, x, y)) => (Some(x), Some(y)),
        _ => (None, None),
    };
    let limit = cx.g().machine.budget.size_limit();
    let side = |cx: &Ctx, value: &Value, written: Option<&Rc<Term>>| match written {
        Some(written) if surely_too_large(&cx.g(), value, limit) => Ok((**written).clone()),
        _ => cx.quote_folded(value),
    };
    // The sides are read back only once there is an instance: that can compute
    // a huge number (`auto::decide_computed`).
    decide_eq_by(cx, ty, |cx| {
        Ok((side(cx, x, x_written)?, side(cx, y, y_written)?))
    })
}

/// [`decide_eq`] for operands given as terms, as written: reading them back
/// from their values would write out what a `let`-bound variable stands for
/// (SW-345).
pub(crate) fn decide_eq_of(cx: &mut Ctx, ty: &Value, xt: Term, yt: Term) -> Result<Term> {
    decide_eq_by(cx, ty, |_| Ok((xt, yt)))
}

/// [`decide_eq`] for the operands that `sides` gives.
fn decide_eq_by(
    cx: &mut Ctx,
    ty: &Value,
    sides: impl FnOnce(&mut Ctx) -> Result<(Term, Term)>,
) -> Result<Term> {
    let Some(dec) = dec_eq(cx.e) else {
        return Err(cx
            .error(
                "E-AUTO-NONE",
                "no way to decide an equation here",
                "the library's `DecEq` isn't available yet",
            )
            .with_kind(Kind::NoInstance));
    };
    let goal = Value::Data(dec, vec![ty.clone()].into());
    let meta = implicit_arg(cx, Icit::Auto, &goal);
    cx.e.solve_tree(&meta, true)?;
    // A definition, applied or not (not a lambda, whose type the kernel
    // can't infer where it's applied).
    let dict = force(&cx.g(), cx.eval(&meta)?)?;
    if let Value::Ctor(_, 0, fields) = unfold_folded(&cx.g(), &dict)?.unwrap_or(dict)
        && let Some(decide) = fields.first()
        && matches!(decide, Value::Neutral(Head::Def(_), _))
    {
        let decide = cx.quote_folded(decide)?;
        let (xt, yt) = sides(cx)?;
        return Ok(Term::app(Term::app(decide, xt), yt));
    }
    let Some((Global::Def(method), _)) = cx.e.scope.get("Std.DecEq.decide") else {
        unreachable!("`DecEq` has its method")
    };
    note_operator_dictionary(cx, &meta, method, 0, 1);
    let ty = cx.quote_folded(ty)?;
    let call = Term::app_icit(
        Term::app_icit(Term::Def(method), ty, Icit::Implicit),
        meta,
        Icit::Auto,
    );
    let (xt, yt) = sides(cx)?;
    Ok(Term::app(Term::app(call, xt), yt))
}

/// Whether an instance of `goal` (an interface applied to a type) can be
/// found in `cx` now: `Ok(None)` if so (or if it has to wait), the error if
/// not. What it found is undone. The error is for its code and message
/// only (`check::only_tested`): an `E-INSTANCE-NONE` leaves out the named
/// alternatives.
pub(crate) fn findable(cx: &mut Ctx, goal: &Value) -> Result<Option<Diagnostic>> {
    cx.e.decl.failed_instance.take();
    let mut why = None;
    crate::check::only_tested(cx, |cx| {
        crate::undo::transaction(cx, |cx| {
            let meta = implicit_arg(cx, Icit::Auto, goal);
            match cx.e.solve_tree(&meta, true) {
                Ok(()) => {}
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                // Running out of the search's budget says nothing about
                // whether an instance exists: it's reported, not read as
                // "no instance" (D2543; SW-1933).
                Err(e) if e.kind == Kind::InstanceBudget => return Err(e),
                Err(e) => why = Some(e),
            }
            Ok(None::<()>)
        })
    })?;
    Ok(why)
}

/// Whether the instance of `goal` that [`findable`] says there is mentions
/// one of the last `last` variables of `cx`: whether it uses them.
pub(crate) fn uses_last(cx: &mut Ctx, goal: &Value, last: usize) -> Result<bool> {
    let mut uses = false;
    crate::check::only_tested(cx, |cx| {
        crate::undo::transaction(cx, |cx| {
            let meta = implicit_arg(cx, Icit::Auto, goal);
            cx.e.solve_tree(&meta, true)?;
            let found = cx.quote_folded(&cx.eval(&meta)?)?;
            uses = (0..last).any(|ix| found.mentions(ix));
            Ok(None::<()>)
        })
    })?;
    Ok(uses)
}

/// What the instance of `interface` for `ty`'s head asks for, each an
/// interface and the type it must have an instance for: `Json.Codec (Map k
/// v)` asks for `Json.Key k` and `Json.Codec v`. `None` where no instance is
/// for that head, where it can't be used yet, or where what it asks for
/// isn't settled by `ty` alone.
pub(crate) fn prerequisites(
    cx: &Ctx,
    interface: DataId,
    ty: &Value,
) -> Result<Option<Vec<(DataId, Value)>>> {
    let g = cx.g();
    if is_type_former(&g.data(interface).params()[0].1) {
        return Ok(None);
    }
    let Value::Data(head, args) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    let Some(info) = cx.e.tables.instances.get(&(interface, head)) else {
        return Ok(None);
    };
    if !info.valid {
        return Ok(None);
    }
    let (def, params) = (info.def, info.params.clone());
    let mut asked = Vec::new();
    let mut ty = g.def(def).ty_value().clone();
    for p in &params {
        let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
            unreachable!("an instance's parameters")
        };
        let arg = match p {
            InstanceParam::Head(k) => args[*k].clone(),
            InstanceParam::Determined => return Ok(None),
            InstanceParam::Prerequisite => {
                let Value::Data(wanted, of) = force(&g, (*dom).clone())? else {
                    unreachable!("a prerequisite's type is an interface")
                };
                asked.push((wanted, of[0].clone()));
                // No type here depends on which dictionary is found.
                stitchwort_core::value::unused()
            }
        };
        ty = cod.apply(&g, arg)?;
    }
    Ok(Some(asked))
}

impl Elaborator {
    /// Finds now the instances still to be found whose type has no unknowns
    /// left, so the answer can't depend on when they're found: for a
    /// comparison that failed, perhaps on one of their metavariables
    /// (`check::compare`). Whether any was found.
    pub(crate) fn solve_ready_instances(&self) -> Result<bool> {
        self.solve_ready_instances_keeping(&[], None)
    }

    /// [`Elaborator::solve_ready_instances`], except for the obligations of
    /// the metavariables `keep`: those unification may still solve (§5.5
    /// step 1), so finding them now could choose differently. With `only`,
    /// just those of these metavariables.
    pub(crate) fn solve_ready_instances_keeping(
        &self,
        keep: &[usize],
        only: Option<&[usize]>,
    ) -> Result<bool> {
        if self.tables.interfaces.is_empty() {
            return Ok(false);
        }
        let mut ready = Vec::new();
        {
            let obligations = self.attempt.obligations.borrow();
            for ob in obligations.iter() {
                let Term::Meta(m) = ob.meta.spine().0 else {
                    continue;
                };
                if keep.contains(m) || only.is_some_and(|only| !only.contains(m)) {
                    continue;
                }
                let Some((_, arg)) = interface_goal(self, &ob.goal)? else {
                    continue;
                };
                let cx = Ctx::from_parts(
                    self,
                    ob.env.clone(),
                    ob.types.clone(),
                    ob.names.clone(),
                    ob.span,
                );
                // Solved by unification, unless only pruned: then its
                // solution is a new unknown, still to be found here.
                if !unsolved_placeholder(&cx, &ob.meta)? {
                    continue;
                }
                if !has_unsolved(&cx, &arg)? {
                    ready.push(ob.clone());
                }
            }
        }
        let mut found = false;
        for ob in ready {
            self.solve_now(&ob.meta)?;
            let cx = Ctx::from_parts(self, ob.env, ob.types, ob.names, ob.span);
            found |= !unsolved_placeholder(&cx, &ob.meta)?;
        }
        Ok(found)
    }
}

/// Whether the dictionary `meta` stands for is still unknown: an unsolved
/// metavariable, or one solved only by pruning to another unsolved one.
fn unsolved_placeholder(cx: &Ctx, meta: &Term) -> Result<bool> {
    Ok(matches!(
        force(&cx.g(), cx.eval(meta)?)?,
        Value::Neutral(Head::Meta(_), _)
    ))
}

/// Whether `v` has a projection that was stuck on a dictionary found since:
/// read back, an interface's projection applied to a record literal or a
/// dictionary's name (`Add.%add {…} x y`, `Add.%add Nat.instAdd x y`), which
/// [`refresh`] computes. Where the read-back does more than `READ_WORDS`
/// words of big-number work, it may have one: yes, unless no unknown was made,
/// so that no dictionary has been found. A yes that is wrong costs one more
/// comparison of the same two values, which failed; a wrong no would refuse
/// what they prove (SW-9197).
pub(crate) fn stuck_on_found(cx: &Ctx, v: &Value) -> Result<bool> {
    Ok(match cx.within_words(|| scanned(cx, v))? {
        Some(term) => stuck_term(cx, &term),
        None => !cx.metas().metas.borrow().is_empty(),
    })
}

fn stuck_term(cx: &Ctx, term: &Term) -> bool {
    term.subterms().any(|(t, _)| {
        if !matches!(t, Term::App(..)) {
            return false;
        }
        let (head, args) = t.spine();
        matches!(head.strip_loc(), Term::Def(p) if cx.e.tables.interfaces_declaring(*p).any(|(_, i)| i.projections.contains(p)))
            && args.len() >= 2
            && match args[1].strip_loc().spine().0 {
                Term::Ctor(..) => true,
                Term::Def(d) => cx.g().def(*d).fold(),
                _ => false,
            }
    })
}

/// Finds the dictionaries still to be found whose type is known (of the
/// metavariables `only`, if given), except
/// those that unification may still solve through `ty`: unknowns that are
/// arguments of a type in it, as `Tree k [ord := ?d]`'s (stage 4). (One
/// inside a stuck computation, `Add.%add ?d x y`, can't be solved that way.)
/// `ty` computed again if it is an equation (a proof `rewrite` or `calc` uses)
/// stuck on one found now or before, so its sides compute; other types are
/// left as they are, so the terms built from them are what they were
/// (docs/proposals/interfaces.md, "As built (stage 5)").
pub(crate) fn find_ready_dictionaries(
    cx: &Ctx,
    ty: &Value,
    only: Option<&[usize]>,
) -> Result<Option<Value>> {
    let g = cx.g();
    // With no dictionary to find, only an equation is ever computed again,
    // so a goal that isn't one is left as it is without the scan, which
    // reads it back in normal form: in a goal about a large program (a
    // two-run walk's `rewrite`, SW-4469) that is most of the cost.
    if cx.e.attempt.obligations.borrow().is_empty()
        && !matches!(force(&g, ty.clone())?, Value::Eq(..))
    {
        return Ok(None);
    }
    let term = match cx.within_words(|| scanned(cx, ty))? {
        Some(term) => term,
        // With no unknown made, there is no dictionary to find and none
        // found that a projection could be stuck on.
        None if cx.metas().metas.borrow().is_empty() => return Ok(None),
        None => scanned(cx, ty)?,
    };
    let mut stale = stuck_term(cx, &term);
    let zonked = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
    let mut keep = Vec::new();
    for (t, _) in zonked.subterms() {
        if let Term::Data(_, args) = t {
            for arg in args {
                if let Term::Meta(m) = arg.strip_loc().spine().0
                    && g.meta_solution(*m).is_none()
                {
                    keep.push(*m);
                }
            }
        }
    }
    if cx.e.solve_ready_instances_keeping(&keep, only)? {
        stale |= stuck_term(cx, &cx.e.zonk_keeping(&term, cx.level(), &|_| true)?);
    }
    if stale && matches!(force(&g, ty.clone())?, Value::Eq(..)) {
        Ok(Some(refresh(cx, ty)?))
    } else {
        Ok(None)
    }
}

/// [`crate::undo::unify`] of `ty` with `expected`, after choosing the global
/// instance that makes them equal for the one dictionary this application
/// made and hasn't found yet. `own` are its metavariables (`own_dictionaries`):
/// a dictionary made inside another argument's lambda lives in a deeper
/// context, which this one can't evaluate it in.
///
/// `DecEq.trueOfNe (same => …)` against `(a + a != n) = True`: `expected`
/// has the instance's method already applied (`Nat.decEq (a + a) n`), while
/// `ty` is `DecEq.decide ?d ?x ?y`, stuck on a dictionary whose type only
/// `?x` and `?y` could say, and only the comparison can solve those. Each
/// instance without prerequisites that the module can see is tried, and the comparison is made with
/// the one that fits only if exactly one does, so nothing is chosen that the
/// expected type doesn't force. Only instances without prerequisites or head
/// variables are tried: `List Nat` and `Fin n` operands are not found. A dictionary whose type is known is just
/// found. Several unsolved dictionaries, or none, is `false`.
pub(crate) fn unify_guessing_instance(
    cx: &mut Ctx,
    ty: &Value,
    expected: &Value,
    own: &[usize],
) -> Result<bool> {
    if cx.e.tables.interfaces.is_empty() {
        return Ok(false);
    }
    let g = cx.g();
    let mut unknown = Vec::new();
    let obligations: Vec<Obligation> = cx.e.attempt.obligations.borrow().clone();
    for ob in obligations {
        let Term::Meta(m) = ob.meta.spine().0 else {
            continue;
        };
        if !own.contains(m) || g.meta_solution(*m).is_some() {
            continue;
        }
        if let Some((interface, arg)) = interface_goal(cx.e, &ob.goal)? {
            unknown.push((ob, interface, arg));
        }
    }
    let [(ob, interface, arg)] = unknown.as_slice() else {
        return Ok(false);
    };
    // A type that is known needs no guess for its head, only its instance.
    // Only instances the module can see are tried (`auto::visible`): one
    // that a library file outside its reach, or a namespace outside its
    // closure, declares would be tried only in a run that happened to load
    // it, so whether a guess is made (and the steps trials spend) would
    // depend on what else is in the run.
    //
    // Each guess is the type the instance is declared for, read from its
    // type rather than rebuilt from its head: for an interface over type
    // functions (`Monad f`), `Monad Option`'s type is `Option` as a
    // function, which the head's data type alone isn't (SW-6932).
    let heads: Vec<Option<Value>> = if matches!(
        force(&g, refresh(cx, arg)?)?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        let mut heads = Vec::new();
        for ((i, _), info) in cx.e.tables.instances.iter() {
            if i != interface
                || !info.valid
                || !info.params.is_empty()
                || !crate::auto::visible(cx.e, info.def)
            {
                continue;
            }
            if let Value::Data(_, args) = force(&g, g.def(info.def).ty_value().clone())?
                && let Some(first) = args.first()
            {
                heads.push(Some(first.clone()));
            }
        }
        heads
    } else {
        vec![None]
    };
    let mut fitting = Vec::new();
    for head in heads {
        let snapshot = crate::undo::Snapshot::take(cx);
        let fits = guess_with(cx, ob, *interface, arg, head.as_ref(), ty, expected);
        snapshot.restore(cx);
        // A trial that errors (an ambiguous instance, a spent budget) is a
        // guess that doesn't fit: the caller reports the original mismatch.
        if fits.or_else(not_fatal)? {
            fitting.push(head);
        }
    }
    let [head] = fitting.as_slice() else {
        return Ok(false);
    };
    let done = crate::undo::transaction(cx, |cx| {
        let fits =
            guess_with(cx, ob, *interface, arg, head.as_ref(), ty, expected).or_else(not_fatal)?;
        Ok(fits.then_some(()))
    })?;
    Ok(done.is_some())
}

/// A trial's error other than running out of resources: the trial doesn't fit.
fn not_fatal(e: Diagnostic) -> Result<bool> {
    if crate::undo::fatal(&e) {
        Err(e)
    } else {
        Ok(false)
    }
}

/// Whether `ty` and `expected` unify once the obligation `ob`'s type is the
/// type `head` and its dictionary the global instance for it.
fn guess_with(
    cx: &mut Ctx,
    ob: &Obligation,
    interface: DataId,
    arg: &Value,
    head: Option<&Value>,
    ty: &Value,
    expected: &Value,
) -> Result<bool> {
    let typed = match head {
        Some(t) => cx.unify(arg, t)?,
        None => true,
    };
    Ok(typed
        && matches!(attempt(cx, ob, interface, arg)?, Attempt::Solved)
        && cx.unify(ty, expected)?)
}

/// The library's interface called `path` (`Std.Add`), once it's declared.
pub(crate) fn library_interface(e: &Elaborator, path: &str) -> Option<DataId> {
    match e.scope.get(path) {
        Some((Global::Data(d), _)) if e.is_interface(d) => Some(d),
        _ => None,
    }
}

/// Whether the global instance of `interface` for the type `head` is
/// declared and valid (§5.8 (b)): before that, in the prelude's bootstrap
/// phase, operators on `Nat` and `Int` are built directly (D187).
pub(crate) fn instance_ready(e: &Elaborator, interface: DataId, head: DataId) -> bool {
    e.tables
        .instances
        .get(&(interface, head))
        .is_some_and(|info| info.valid)
}

/// Whether a dictionary of `interface` is in scope, directly or by a
/// superclass path (§5.5 step 4), whatever its type.
pub(crate) fn local_dictionary(cx: &Ctx, interface: DataId) -> Result<bool> {
    Ok(locals(cx)?.iter().any(|c| c.interface == interface))
}

/// The method `field` of `interface` at type `ty`, applied to `args`, with
/// its dictionary found by §5.5 (now, if it can be; an error if there's
/// none). If the dictionary found is a record literal (a global instance's,
/// unfolded from its name) whose field is a definition, applied or not, the
/// result is that
/// field applied to `args` (§5.13's known-instance projection: `x + y` on
/// `Nat` is `Nat.add x y`); otherwise it's the method, `Add.add [add := d] x
/// y`.
pub(crate) fn method_call(
    cx: &mut Ctx,
    interface: DataId,
    field: &str,
    ty: &Value,
    args: Vec<Term>,
    at: Option<Span>,
) -> Result<Term> {
    method_call_at(cx, interface, field, std::slice::from_ref(ty), args, at)
}

/// [`method_call`] for an interface of any number of parameters, at the
/// types `params`: the first finds the instance, which determines the rest
/// (a placeholder among them is solved by it). `at`, for an operation, is
/// where its function is shown for hover.
pub(crate) fn method_call_at(
    cx: &mut Ctx,
    interface: DataId,
    field: &str,
    params: &[Value],
    args: Vec<Term>,
    at: Option<Span>,
) -> Result<Term> {
    let goal = Value::Data(interface, params.to_vec().into());
    let meta = implicit_arg(cx, Icit::Auto, &goal);
    cx.e.solve_tree(&meta, true)?;
    let index = cx.g().data(interface).ctors()[0]
        .fields
        .iter()
        .position(|(n, _)| &**n == field)
        .expect("the interface has the field");
    // A global instance is found by name; its record is what's projected.
    let found = {
        let g = cx.g();
        let found = force(&g, cx.eval(&meta)?)?;
        unfold_folded(&g, &found)?.unwrap_or(found)
    };
    let auto_params: Vec<bool> = cx.g().data(interface).auto_params().to_vec();
    let head = match found {
        Value::Ctor(_, 0, fields) if matches!(fields[index], Value::Neutral(Head::Def(_), _)) => {
            let head = cx.quote_folded(&fields[index])?;
            match shared_projection(cx, &meta, &head, index)? {
                Some(shared) => shared,
                None => head,
            }
        }
        _ => {
            let method = cx.e.tables.interfaces[&interface].methods[index];
            note_operator_dictionary(cx, &meta, method, index, params.len());
            // A dictionary that is a supplied instance's name is the path a
            // module writes to reach this field, so the operation shows it
            // instead of the interface's method (SW-6409).
            if let Some(at) = at
                && let Some(shown) = instance_supplier(cx, interface, params, field, &meta)
            {
                cx.e.note_operator_key(at, method, Some(shown));
            }
            let mut head = Term::Def(method);
            for (k, param) in params.iter().enumerate() {
                let icit = match auto_params.get(k) {
                    Some(true) => Icit::Auto,
                    _ => Icit::Implicit,
                };
                head = Term::app_icit(head, cx.quote_folded(param)?, icit);
            }
            Term::app_icit(head, meta, Icit::Auto)
        }
    };
    Ok(args.into_iter().fold(head, Term::app))
}

/// The name to show for an operation whose dictionary `meta` is the global
/// instance `(interface, params[0])`: the instance's own name, which for a
/// supplied parent is the record path to the field
/// (`Place.instVectorSpace.neg.sub.add`), and otherwise the instance and
/// the field (`Point.instAdd.add`). `None` for a dictionary that isn't
/// that instance, such as a parameter's.
fn instance_supplier(
    cx: &Ctx,
    interface: DataId,
    params: &[Value],
    field: &str,
    meta: &Term,
) -> Option<String> {
    let head = match force(&cx.g(), params.first()?.clone()).ok()? {
        Value::Data(head, _) => head,
        _ => return None,
    };
    let info = cx.e.tables.instances.get(&(interface, head))?;
    let dictionary = force(&cx.g(), cx.eval(meta).ok()?).ok()?;
    let Value::Neutral(Head::Def(id), _) = dictionary else {
        return None;
    };
    if id != info.def {
        return None;
    }
    Some(if info.supplier.is_some() {
        info.name.clone()
    } else {
        format!("{}.{field}", info.name)
    })
}

/// `head`, the field `field` of the dictionary `meta` found for an operator,
/// with the `let`s in scope that its arguments compute shared: `Mod.mul
/// [chosen.modulus]`, not `Mod.mul [(findModulus size).modulus]` computed
/// again at every product (SW-5953). The dictionary as written, with each
/// `let`'s value folded back to its variable ([`Ctx::share_lets`]), is
/// projected with the `let`s left as variables. `None` where no `let` is
/// shared, so `head` stands.
fn shared_projection(cx: &Ctx, meta: &Term, head: &Term, field: usize) -> Result<Option<Term>> {
    if !cx.has_costly_lets() || head.spine().1.iter().all(|a| crate::bind::cheap(a)) {
        return Ok(None);
    }
    let written = stitchwort_core::value::quote_as_written(&cx.g(), cx.level(), &cx.eval(meta)?)?;
    let Some(dict) = cx.share_lets(&written)? else {
        return Ok(None);
    };
    cx.e.projected(&dict, field, cx.level())
}

/// Notes that an operator's call is `method [a] [meta] …` (with `params`
/// type arguments before `meta`), its dictionary `meta` not found yet: one
/// found later is projected then ([`Elaborator::specialise_operators`]).
fn note_operator_dictionary(cx: &Ctx, meta: &Term, method: DefId, field: usize, params: usize) {
    if let Term::Meta(m) = meta.spine().0 {
        (cx.e.attempt.operator_dictionaries.borrow_mut())
            .insert(*m, (method, field, params, cx.span));
    }
}

impl Elaborator {
    /// `term`, in a context of `depth` variables, with each operator call
    /// whose dictionary wasn't found at the operator ([`method_call`],
    /// [`decide_eq_of`]) but is now a global instance, written as that
    /// instance's field applied to the operator's arguments, as it is when
    /// the dictionary is found at once (`x == y` on `Nat` is `Nat.decEq x
    /// y`). So the term doesn't depend on when the dictionary was found
    /// (docs/proposals/postponement.md §5.10). `None` if there's none.
    pub(crate) fn specialise_operators(&self, term: &Term, depth: usize) -> Result<Option<Term>> {
        if self.attempt.operator_dictionaries.borrow().is_empty() {
            return Ok(None);
        }
        let failed = std::cell::Cell::new(None);
        let out = self.specialise_in(term, depth, &failed);
        match (failed.take(), out) {
            (Some(e), _) | (None, Err(e)) => Err(e),
            (None, Ok(out)) => Ok(out),
        }
    }

    fn specialise_in(
        &self,
        term: &Term,
        depth: usize,
        failed: &std::cell::Cell<Option<Diagnostic>>,
    ) -> Result<Option<Term>> {
        let g = &self.ev();
        let hook = |t: &Term, under: usize| -> Option<Term> {
            if !matches!(t, Term::App(..)) {
                return None;
            }
            let (head, args) = t.spine();
            let Term::Def(method) = head else {
                return None;
            };
            // The dictionary follows the interface's type arguments: one
            // for most interfaces, more for those like `ToList`.
            let (m, dict, field, at, rest) = (1..args.len()).find_map(|params| {
                let dict = args[params];
                let Term::Meta(m) = dict.spine().0 else {
                    return None;
                };
                match self.attempt.operator_dictionaries.borrow().get(m) {
                    Some(&(noted, field, n, at)) if n == params && noted == *method => {
                        Some((*m, dict, field, at, &args[params + 1..]))
                    }
                    _ => None,
                }
            })?;
            // One found in scope stays generic, whatever its `let`'s value.
            if self.attempt.local_dictionaries.borrow().contains_key(&m) {
                return None;
            }
            match self.projected(dict, field, depth + under) {
                Ok(Some(projected)) => {
                    // Hover on the operator now shows the instance's function.
                    if let (Term::Def(id), _) = projected.spine() {
                        self.note_operator(at, *id);
                    }
                    let mut out = projected;
                    for arg in rest {
                        match self.specialise_in(arg, depth + under, failed) {
                            Ok(arg2) => {
                                out = Term::app(out, arg2.unwrap_or_else(|| (*arg).clone()))
                            }
                            Err(e) => {
                                failed.set(Some(e));
                                return None;
                            }
                        }
                    }
                    Some(out)
                }
                Ok(None) => None,
                Err(e) => {
                    failed.set(Some(e));
                    None
                }
            }
        };
        Ok(crate::unify::fold_back(g, term, 0, &hook)?)
    }

    /// The field `field` of the dictionary `dict` (a term in `depth`
    /// variables), if it is now a global instance's record literal whose
    /// field is a definition, applied or not: what [`method_call`] projects.
    fn projected(&self, dict: &Term, field: usize, depth: usize) -> Result<Option<Term>> {
        let g = &self.ev();
        let env: Vec<Value> = (0..depth).map(Value::var_unmarked).collect();
        let found = force(g, stitchwort_core::value::eval(g, &env, dict)?)?;
        let found = unfold_folded(g, &found)?.unwrap_or(found);
        Ok(match found {
            Value::Ctor(_, 0, fields)
                if matches!(fields[field], Value::Neutral(Head::Def(_), _)) =>
            {
                Some(crate::check::quote_folded(g, depth, &fields[field])?)
            }
            _ => None,
        })
    }
}

/// §5.16 step 2: if `prop` is a relation field of a dictionary applied to
/// its arguments, `Ord.%lessThan [a] d x y` (as `x < y` through a dictionary
/// `d` evaluates), the paired decider applied to the same dictionary and
/// arguments, `Ord.decLessThan [a] [d] x y`. No new search is made, so it
/// can't find a different dictionary.
pub(crate) fn relation_decider(cx: &Ctx, prop: &Value) -> Result<Option<Term>> {
    if cx.e.tables.interfaces.is_empty() {
        return Ok(None);
    }
    let Value::Neutral(Head::Def(p), spine) = force(&cx.g(), prop.clone())? else {
        return Ok(None);
    };
    // Only the interface that declared `p` can have it as a relation.
    for (_, info) in cx.e.tables.interfaces_declaring(p) {
        let Some(&(_, d)) = info
            .relations
            .iter()
            .find(|(r, _)| info.projections[*r] == p)
        else {
            continue;
        };
        // `[a]`, the dictionary, then the relation's arguments.
        let mut term = Term::Def(info.methods[d]);
        for (k, elim) in spine.iter().enumerate() {
            let stitchwort_core::value::Elim::App(v, icit) = elim else {
                return Ok(None);
            };
            let icit = if k == 1 { Icit::Auto } else { *icit };
            term = Term::app_icit(term, cx.quote_folded(v)?, icit);
        }
        if spine.len() < 2 {
            return Ok(None);
        }
        return Ok(Some(term));
    }
    Ok(None)
}

/// §5.16 step 2 on a proposition as written: a relation method applied to
/// its type, its dictionary and its arguments, `Ord.lessThan [a] [d] x y`,
/// gives the paired decider's method applied to the same ones,
/// `Ord.decLessThan [a] [d] x y`. (A dictionary that's a record literal
/// would compute the relation away before [`relation_decider`] sees it.)
pub(crate) fn written_relation_decider(e: &Elaborator, prop: &Term) -> Option<Term> {
    if e.tables.interfaces.is_empty() {
        return None;
    }
    let mut args = Vec::new();
    let mut head = prop.strip_loc();
    while let Term::App(f, a, icit) = head {
        args.push((a.clone(), *icit));
        head = f.strip_loc();
    }
    let Term::Def(m) = head else { return None };
    args.reverse();
    if args.len() < 2 {
        return None;
    }
    for (_, info) in e.tables.interfaces_declaring(*m) {
        if let Some(&(_, d)) = info.relations.iter().find(|(r, _)| info.methods[*r] == *m) {
            let decider = Term::Def(info.methods[d]);
            return Some(
                args.into_iter()
                    .fold(decider, |f, (a, icit)| Term::App(Rc::new(f), a, icit)),
            );
        }
    }
    None
}

impl Elaborator {
    /// Whether the module item being checked (a data type) has an instance
    /// of `interface` declared by its module, by the names in the module's
    /// instance declarations (§5.11).
    pub(crate) fn declares_instance_of(&self, interface: DataId) -> bool {
        let Some(item) = self.unit.module.item else {
            return false;
        };
        self.item_declares_instance(item, interface)
    }

    /// [`Self::declares_instance_of`] for data type `d`: for a type of a
    /// group, the module item that declared it, found by its key.
    pub(crate) fn declares_instance_for(&self, d: DataId, interface: DataId) -> bool {
        if self.kernel.data(d).group().len() == 1 {
            return self.declares_instance_of(interface);
        }
        let key = self.data_key(d);
        let item = self
            .unit
            .module
            .item_keys
            .iter()
            .find(|(_, k)| **k == key)
            .map(|(i, _)| *i);
        item.is_some_and(|item| self.item_declares_instance(item, interface))
    }

    /// Whether the module, or an earlier one, declares an instance of
    /// `interface` for data type `d`, whichever type is being derived now.
    pub(crate) fn has_written_instance(&self, d: DataId, interface: DataId) -> bool {
        if self.tables.instances.get(&(interface, d)).is_some() {
            return true;
        }
        let key = self.data_key(d);
        self.unit
            .module
            .item_keys
            .iter()
            .find(|(_, k)| **k == key)
            .is_some_and(|(i, _)| self.item_declares_instance(*i, interface))
    }

    /// [`Self::has_written_instance`], and it isn't one a mark on the type
    /// gives.
    pub(crate) fn has_instance_by_hand(&self, d: DataId, interface: DataId) -> bool {
        let by_mark = |name: &str| crate::marks::Mark::of_instance(name).is_some();
        if let Some(info) = self.tables.instances.get(&(interface, d)) {
            return !by_mark(&info.name);
        }
        let key = self.data_key(d);
        let module = &self.unit.module;
        self.has_written_instance(d, interface)
            && module.items.iter().any(|i| {
                i.instance
                    && i.interface == Some(Global::Data(interface))
                    && matches!(i.head, Some(Global::Unchecked(item))
                        if module.item_keys.get(&item).is_some_and(|k| **k == *key))
                    && !by_mark(&i.name)
            })
    }

    /// Whether the module declares an instance of `interface` for the data
    /// type that `item` declares.
    pub(crate) fn item_declares_instance(&self, item: usize, interface: DataId) -> bool {
        let items = &self.unit.module.items;
        let found = items.iter().any(|i| {
            i.instance
                && i.interface == Some(Global::Data(interface))
                && i.head == Some(Global::Unchecked(item))
        });
        // The instance is usually a later component, so nothing else the
        // data type's component reads covers it (SW-6413).
        crate::reads::note(
            || {
                crate::reads::Ask::OwnInstance(
                    self.kernel.data(interface).path().to_string(),
                    items[item].name.clone(),
                )
            },
            || crate::reads::answer_of([&[u8::from(found)][..]]),
        );
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use stitchwort_syntax::SourceMap;

    /// The erased placeholder isn't an unknown: asking whether a value that
    /// is one holds an unsolved unknown must not look it up in the store
    /// (where its read-back, `ELIDED`, is far out of range).
    #[test]
    fn the_erased_placeholder_is_not_looked_up_as_an_unknown() {
        let e = Elaborator::new();
        let mut sources = SourceMap::new();
        let span = Span::point(sources.add("test", ""), 0);
        let cx = Ctx::from_parts(&e, Vec::new(), Vec::new(), Vec::new(), span);
        let erased = stitchwort_core::erase::erased();
        let g = cx.g();
        let _op = g.machine.budget.operation(e.options.limits);
        assert_eq!(has_unsolved(&cx, &erased).map_err(|d| d.code), Ok(false));
        assert_eq!(unsolved_in(&cx, &erased).map_err(|d| d.code), Ok(None));
    }
}
