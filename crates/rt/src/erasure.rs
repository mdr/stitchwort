//! Erasure decisions shared by the JS backend (`crates/js`) and the
//! runtime's lowering (D389): which parameters of a definition are erased,
//! whether its result is, which definitions a program uses, and the shapes
//! both recognise in checked terms. What's erased is described in
//! docs/core.md, "Erasure and JS extraction".

use stitchwort_core::erase::def_telescope;
use stitchwort_core::globals::NatShape;
use stitchwort_core::partial::Primitive;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, force};
use stitchwort_core::{DataId, DefId, Ev, Term, Value};
use stitchwort_syntax::Diagnostic;

/// What erasure decides about a definition from its type.
pub struct DefShape {
    /// For each parameter of its type, whether it's erased (a proof or a
    /// type former).
    pub params: Vec<bool>,
    /// How many leading parameters a call passes before the definition runs:
    /// its arity (the lambdas of its body), or for one of `Delay`'s
    /// constants, which have no body, all of its parameters.
    pub mask_len: usize,
    /// Whether its result is erased: a proof or a type.
    pub result_erased: bool,
    /// Whether its result is a partial computation (`Delay op res a`).
    pub partial: bool,
    /// Whether its result is a partial computation whose only ability is
    /// `Partial`: `op` is `NoOp` (a whole partial function, row
    /// `{Partial}`) or `Plus (Rec R) NoOp` (a part of a group, whose only
    /// operations are the group's recursion requests). Such code can run
    /// as ordinary recursion ([`crate::direct`]).
    pub pure_partial: bool,
}

impl DefShape {
    /// Which of the leading parameters a call passes are erased.
    pub fn mask(&self) -> &[bool] {
        &self.params[..self.mask_len.min(self.params.len())]
    }

    /// How many of [`DefShape::mask`] are passed at run time.
    pub fn runtime_arity(&self) -> usize {
        self.mask().iter().filter(|erased| !**erased).count()
    }
}

/// [`DefShape`] for definition `id`. With `primitives_whole`, one of
/// `Delay`'s constants takes all of its parameters (it has no body, so no
/// arity): for backends that build `Delay` values rather than erasing them.
pub fn def_shape(g: &Ev, id: DefId, primitives_whole: bool) -> Result<DefShape, Diagnostic> {
    let def = g.def(id);
    let tel = def_telescope(g, id)?;
    let (partial, pure_partial) = match (
        force(g, tel.result)?,
        g.env.builtins().primitive_id(Primitive::Delay),
    ) {
        (Value::Neutral(Head::Def(d), spine), Some(delay)) if d == delay && spine.len() == 3 => {
            let pure = match &spine[0] {
                stitchwort_core::value::Elim::App(ops, _) => only_recursion(g, ops)?,
                _ => false,
            };
            (true, pure)
        }
        _ => (false, false),
    };
    let params: Vec<bool> = tel.params.iter().map(|(_, _, erased)| *erased).collect();
    // A float primitive has no body either, and no parameter to erase.
    let mask_len = if (primitives_whole && g.env.builtins().primitive(id).is_some())
        || g.env.builtins().float_primitive(id).is_some()
    {
        params.len()
    } else {
        def.arity()
    };
    Ok(DefShape {
        params,
        mask_len,
        result_erased: tel.result_erased,
        partial,
        pure_partial,
    })
}

/// Whether the signature `ops` of a `Delay` is `NoOp` or `Plus (Rec R)
/// NoOp`: nothing but a group's recursion requests.
fn only_recursion(g: &Ev, ops: &Value) -> Result<bool, Diagnostic> {
    let r = g.env.registry();
    let (Some(no_op), Some(plus), Some(rec)) = (
        r.loaded_data(Builtin::NoOp),
        r.loaded_data(Builtin::Plus),
        r.loaded_data(Builtin::Rec),
    ) else {
        return Ok(false);
    };
    let is = |v: &Value, d: DataId| matches!(v, Value::Data(e, _) if *e == d);
    Ok(match force(g, ops.clone())? {
        v if is(&v, no_op) => true,
        Value::Data(d, args) if d == plus && args.len() == 2 => {
            is(&force(g, args[0].clone())?, rec) && is(&force(g, args[1].clone())?, no_op)
        }
        _ => false,
    })
}

/// Which definitions the given ones use, directly or indirectly, indexed by
/// [`DefId`]. What an `opaque` definition's body uses doesn't count: an
/// erased one (a proof or a type) or a natively implemented one.
pub fn reachable(
    g: &Ev,
    roots: impl IntoIterator<Item = DefId>,
    opaque: impl Fn(DefId) -> bool,
) -> Vec<bool> {
    fn visit(term: &Term, found: &mut Vec<DefId>) {
        found.extend(term.subterms().filter_map(|(t, _)| match t {
            Term::Def(id) => Some(*id),
            _ => None,
        }));
    }
    let mut used = vec![false; g.env.defs().len()];
    let mut stack: Vec<DefId> = roots.into_iter().collect();
    while let Some(id) = stack.pop() {
        if std::mem::replace(&mut used[id.0], true) {
            continue;
        }
        let def = g.def(id);
        if let Some(body) = def.run_body()
            && !opaque(id)
        {
            visit(body, &mut stack);
        }
        for validator in def.validators() {
            visit(&validator.decision, &mut stack);
        }
    }
    used
}

/// The definitions a term refers to, in order: the roots of a program
/// whose entry is that term.
pub fn defs_in(term: &Term) -> Vec<DefId> {
    term.subterms()
        .filter_map(|(t, _)| match t {
            Term::Def(id) => Some(*id),
            _ => None,
        })
        .collect()
}

/// Whether `y => body` is `y => Done y`, the continuation the elaborator
/// writes for an operation or a recursion request, which a runner
/// recognises to run a tail request in constant space (as
/// `stitchwort_core::step` does).
pub fn is_done_continuation(g: &Ev, body: &Term) -> bool {
    let mut body = body;
    while let Term::Loc(_, t) | Term::Ann(t, _) = body {
        body = t;
    }
    matches!(body, Term::Ctor(d, 0, fields)
        if Some(*d) == g.env.registry().data(Builtin::Comp)
            && matches!(&fields[..], [field] if matches!(field.strip_loc(), Term::Var(0))))
}

/// The characters of a list of `Char`s written out in full (like a text
/// literal's), if it is one: cons cells of literal characters, ending in
/// `Nil` or a compact list. A loop, since a long literal nests deeply.
pub fn text_literal(chars: &Term) -> Option<String> {
    let mut text = String::new();
    let mut list = chars.strip_loc();
    loop {
        match list {
            Term::Chars(rest) => {
                text.extend(rest.as_slice());
                return Some(text);
            }
            Term::Ctor(_, 0, args) if args.is_empty() => return Some(text),
            Term::Ctor(_, 1, args) if args.len() == 2 => {
                let Term::Ctor(_, 0, fields) = args[0].strip_loc() else {
                    return None;
                };
                let Term::Nat(code) = fields.first()?.strip_loc() else {
                    return None;
                };
                text.push(u32::try_from(&**code).ok().and_then(char::from_u32)?);
                list = args[1].strip_loc();
            }
            _ => return None,
        }
    }
}

/// `(x => body) v` for a variable `v`, reduced by substitution: `body` with
/// `x` replaced by `v`, applied to the rest of `args`. Nothing is computed
/// or duplicated, so strict evaluation can't tell; a backend is spared the
/// binding for the argument (SW-415: the elaborator writes a comparison on a
/// costly `let` variable this way, SW-412). `None` unless `head` is a lambda
/// (under locations and annotations) and the first argument a variable.
/// Both backends call it on an application's spine.
pub fn beta_variable(
    g: &Ev,
    head: &Term,
    args: &[&Term],
) -> stitchwort_core::budget::Result<Option<Term>> {
    let mut head = head;
    while let Term::Loc(_, t) | Term::Ann(t, _) = head {
        head = t;
    }
    let (Term::Lam(_, _, body, _), Some(first)) = (head, args.first()) else {
        return Ok(None);
    };
    let Term::Var(to) = first.strip_loc() else {
        return Ok(None);
    };
    let mut out = body.instantiate_var(g, *to)?;
    for arg in &args[1..] {
        out = Term::app(out, (*arg).clone());
    }
    Ok(Some(out))
}

/// Where the parts of a sequencing form with a fact are among its
/// arguments, and the form without a fact it runs as.
struct WithFact {
    /// `bind`, `bindIn`, `bindD` or `bindDv`.
    plain: DefId,
    arity: usize,
    /// The arguments `plain` takes before the computation, in order.
    leading: &'static [usize],
    property: usize,
    comp: usize,
    next: usize,
    /// What moves the computation to where `plain` takes it, and the
    /// arguments it takes before the computation: the twins into a row that
    /// may not finish take a computation that does (`bindAlwaysD` a `Comp`,
    /// which `bindD` takes `lift`ed).
    lift: Option<(DefId, &'static [usize])>,
}

/// The parts of `id`'s calls, if it is one of `Effect.bind`'s twins that
/// hand on a fact and the core has the form it runs as.
fn with_fact(g: &Ev, id: DefId) -> Option<WithFact> {
    let r = g.env.registry();
    if r.loaded_def(Builtin::BindAlways) == Some(id) {
        // `[op] [res] [a] [b] [property] comp holds next`
        return Some(WithFact {
            plain: r.loaded_def(Builtin::Bind)?,
            arity: 8,
            leading: &[0, 1, 2, 3],
            property: 4,
            comp: 5,
            next: 7,
            lift: None,
        });
    }
    if r.loaded_def(Builtin::BindAlwaysIn) == Some(id) {
        // `[a] [b] [property] row comp holds next`
        return Some(WithFact {
            plain: r.loaded_def(Builtin::BindIn)?,
            arity: 7,
            leading: &[0, 1, 3],
            property: 2,
            comp: 4,
            next: 6,
            lift: None,
        });
    }
    if r.loaded_def(Builtin::BindAlwaysD) == Some(id) {
        // `[op] [res] [a] [b] [property] comp holds next`, as `bindD [op]
        // [res] [a] [b] (lift [op] [res] [a] comp) next`
        return Some(WithFact {
            plain: r.loaded_def(Builtin::BindD)?,
            arity: 8,
            leading: &[0, 1, 2, 3],
            property: 4,
            comp: 5,
            next: 7,
            lift: Some((r.loaded_def(Builtin::Lift)?, &[0, 1, 2])),
        });
    }
    if r.loaded_def(Builtin::BindAlwaysDv) == Some(id) {
        // `[a] [b] [property] d row comp holds next`, as `bindDv [a] [b] d
        // row (liftD [a] d row comp) next`
        return Some(WithFact {
            plain: r.loaded_def(Builtin::BindDv)?,
            arity: 8,
            leading: &[0, 1, 3, 4],
            property: 2,
            comp: 5,
            next: 7,
            lift: Some((r.loaded_def(Builtin::LiftD)?, &[0, 3, 4])),
        });
    }
    None
}

/// Whether `id` is one of `Effect.bind`'s twins that hand on a fact
/// (`bindAlways`, `bindAlwaysIn`, `bindAlwaysD`, `bindAlwaysDv`), which the
/// backends never run as their library bodies ([`bind_always_as_bind`]).
pub fn is_bind_always(g: &Ev, id: DefId) -> bool {
    with_fact(g, id).is_some()
}

/// The definitions a call of `id` runs as, if it is one of the twins of
/// [`is_bind_always`]: the sequencing form without a fact, and what moves
/// its computation there, if anything does.
pub fn bind_always_runs_as(g: &Ev, id: DefId) -> Vec<DefId> {
    with_fact(g, id)
        .map(|form| {
            std::iter::once(form.plain)
                .chain(form.lift.map(|(l, _)| l))
                .collect()
        })
        .unwrap_or_default()
}

/// `Effect.bindAlways c holds next` (`id` applied to `args`) as the
/// backends run it: `Effect.bind c (x => next x _)`, the fact erased, as
/// it is a proof; `bindAlwaysIn row c holds next` likewise as `bindIn row
/// c (x => next x _)`, `bindAlwaysD c holds next` as `bindD (lift c) (x =>
/// next x _)`, and `bindAlwaysDv d row c holds next` as `bindDv d row
/// (liftD d row c) (x => next x _)`. Where `next` is written `x h => body`, the
/// continuation is `x => body` with `h` an erased `let`, the code `bind`
/// would be given. A call with arguments missing is eta-expanded first.
/// `None` for any other `id`.
///
/// `bindAlways`'s library body takes the computation apart as a tree, which
/// the runtimes' computations aren't (their `bind` is native), and `next`
/// takes the fact as a second argument, which `bind` doesn't pass. So both
/// backends rewrite every call with this, as does the empty-row specialiser
/// in the bodies it simplifies, which both backends and the clause
/// classifier read.
pub fn bind_always_as_bind(
    g: &Ev,
    id: DefId,
    args: &[&Term],
) -> stitchwort_core::budget::Result<Option<Term>> {
    let Some(form) = with_fact(g, id) else {
        return Ok(None);
    };
    let missing = form.arity.saturating_sub(args.len());
    let mut all = args
        .iter()
        .map(|a| a.shift(g, missing, 0))
        .collect::<stitchwort_core::budget::Result<Vec<Term>>>()?;
    all.extend((0..missing).rev().map(Term::Var));
    let next = continuation(g, &all[form.property], &all[form.next])?;
    let mut out = Term::Def(form.plain);
    for &i in form.leading {
        out = Term::app(out, all[i].clone());
    }
    let comp = match form.lift {
        None => all[form.comp].clone(),
        Some((lift, takes)) => {
            let lifted = takes
                .iter()
                .fold(Term::Def(lift), |f, &i| Term::app(f, all[i].clone()));
            Term::app(lifted, all[form.comp].clone())
        }
    };
    out = Term::app(Term::app(out, comp), next);
    for extra in &all[form.arity..] {
        out = Term::app(out, extra.clone());
    }
    for _ in 0..missing {
        out = Term::Lam(
            "x".into(),
            stitchwort_core::Icit::Explicit,
            std::rc::Rc::new(out),
            stitchwort_core::ProofMark::Unknown,
        );
    }
    Ok(Some(out))
}

/// `x => next x _` for a `next` taking a result and the fact `property x`
/// about it: `x => let h := _; body` for `next` written `x h => body`.
fn continuation(g: &Ev, property: &Term, next: &Term) -> stitchwort_core::budget::Result<Term> {
    use std::rc::Rc;
    use stitchwort_core::{Icit, ProofMark};
    let mut lam = next;
    while let Term::Loc(_, t) | Term::Ann(t, _) = lam {
        lam = t;
    }
    if let Term::Lam(x, icit, inner, mark) = lam
        && let Term::Lam(h, _, body, fact_mark) = inner.strip_loc()
    {
        let fact = Term::app(property.shift(g, 1, 0)?, Term::Var(0));
        let body = Term::Let(
            h.clone(),
            Rc::new(fact),
            Rc::new(Term::Refl),
            body.clone(),
            true,
            *fact_mark,
        );
        return Ok(Term::Lam(x.clone(), *icit, Rc::new(body), *mark));
    }
    let applied = Term::app(Term::app(next.shift(g, 1, 0)?, Term::Var(0)), Term::Refl);
    Ok(Term::Lam(
        "x".into(),
        Icit::Explicit,
        Rc::new(applied),
        ProofMark::Unknown,
    ))
}

thread_local! {
    /// Whether lowering on this thread checks every rebuilt field
    /// ([`checking_rebuilds`]).
    static CHECK_REBUILDS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether lowering checks rebuilt fields: on this thread, inside
/// [`checking_rebuilds`], or anywhere with `STITCHWORT_CHECK_REBUILDS` set.
pub fn check_rebuilds() -> bool {
    static ENV: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    CHECK_REBUILDS.with(std::cell::Cell::get)
        || *ENV.get_or_init(|| stitchwort_core::env_flag::env_flag("STITCHWORT_CHECK_REBUILDS"))
}

/// Until the guard is dropped, lowering on this thread stores the fields
/// a constructor's indices determine as well
/// ([`stitchwort_core::determined`]), and at every match computes each
/// one's rebuild too and stops the run (as unreachable code does) unless
/// it equals the stored field. A check of the rebuilds for tests: values
/// keep the layout they had before such fields stopped being stored, so
/// allocation traces and cell sizes are not the real ones.
pub fn checking_rebuilds() -> CheckingRebuilds {
    CheckingRebuilds(CHECK_REBUILDS.with(|c| c.replace(true)))
}

/// Puts back what [`checking_rebuilds`] found.
pub struct CheckingRebuilds(bool);

impl Drop for CheckingRebuilds {
    fn drop(&mut self) {
        CHECK_REBUILDS.with(|c| c.set(self.0));
    }
}

/// For each field of constructor `c` of `d`, whether the runtime stores it
/// in the constructor's cell: neither erased (a proof or a type) nor
/// determined by the constructor's indices, which a match rebuilds instead
/// (docs/proposals/erase-determined-fields.md). Every part of the runtime
/// that builds or takes apart cells decides by this one function. While
/// [`check_rebuilds`], determined fields are stored too.
pub fn stored_fields(g: &Ev, d: DataId, c: usize) -> Vec<bool> {
    if check_rebuilds() {
        (g.data(d).ctors()[c].field_erased.iter())
            .map(|erased| !erased)
            .collect()
    } else {
        stitchwort_core::determined::ctor_stored(g, d, c)
    }
}

/// How many fields [`stored_fields`] stores.
pub fn stored_count(g: &Ev, d: DataId, c: usize) -> usize {
    stored_fields(g, d, c).into_iter().filter(|s| *s).count()
}

/// Whether the runtime stores values of `d` as numbers, and how
/// ([`stitchwort_core::globals::Data::nat_shape`] over [`stored_fields`]).
/// While [`check_rebuilds`], cells hold the fields the indices determine,
/// so `Fin`'s successor has two and `Fin` is stored as cells. Every part of
/// the runtime that builds or takes apart values decides by this one
/// function.
pub fn nat_shape(g: &Ev, d: DataId) -> Option<NatShape> {
    g.data(d).nat_shape(|c| stored_fields(g, d, c))
}

thread_local! {
    /// The rebuilds lowering on this thread has made that aren't trivial
    /// ([`census_rebuilds`]), if it's collecting them.
    static CENSUS: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

/// Collects, until [`take_census`], a line for each rebuild of a
/// determined field that lowering makes and that isn't a variable or a
/// number less a number ([`stitchwort_core::determined::Rebuild::is_trivial`]):
/// a call computed where a branch reads the field, which costs steps where
/// reading a stored field didn't. With `STITCHWORT_REBUILD_CENSUS` set, each
/// is also written to standard error.
pub fn census_rebuilds() {
    CENSUS.with(|c| *c.borrow_mut() = Some(Vec::new()));
}

/// What [`census_rebuilds`] collected, and stops collecting.
pub fn take_census() -> Vec<String> {
    CENSUS.with(|c| c.borrow_mut().take()).unwrap_or_default()
}

/// Notes a rebuild that isn't trivial ([`census_rebuilds`]).
pub(crate) fn note_rebuild(line: impl FnOnce() -> String) {
    static ENV: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let print =
        *ENV.get_or_init(|| stitchwort_core::env_flag::env_flag("STITCHWORT_REBUILD_CENSUS"));
    CENSUS.with(|c| {
        let mut census = c.borrow_mut();
        if census.is_none() && !print {
            return;
        }
        let line = line();
        if print {
            eprintln!("rebuild: {line}");
        }
        if let Some(census) = census.as_mut() {
            census.push(line);
        }
    });
}
