//! What an effectful `let` tells the lines below it
//! (docs/proposals/effectful-let-facts.md, option (b)).
//!
//! A function `f` may state what every result of a call satisfies, as a
//! theorem `fSpec` beside it: `Option.orFailSpec ∀ (option: Option a)
//! (msg: Text): Effect.Always (x => option = Some x) (option.orFail msg)`.
//! When a `let` or a statement line runs a call of `f`, the lines below get
//! the fact about its result, bound unnamed (`_`) where `auto`, `arithmetic`
//! and `cases` read it, and the line is sequenced with `Effect.bindAlways`
//! (or its twin for the row: `bindAlwaysD`, `bindAlwaysDv`) instead of
//! `Effect.bind`. Where nothing below uses the fact, the plain
//! `bind` is built, so such programs keep their terms and hashes.

use stitchwort_core::registry::Builtin;
use stitchwort_core::{DefId, Icit, Term, Value};

use crate::Global;
use crate::check::{Ctx, Result};
use crate::effects::Row;

/// How a line with a fact is sequenced, as `bind_term` would sequence it
/// without one.
pub(crate) enum Twin {
    /// `bindAlways`: a row with abilities, closed or with a tail.
    Always,
    /// `bindAlwaysD`: a partial row, where the line runs `lift comp`.
    Delayed,
    /// `bindAlwaysDv d row`: a row whose divergence index isn't known,
    /// where the line runs `liftD d row comp`.
    Divergent { d: Term, row: Term },
}

/// A call's spec, instantiated at the call: `holds` proves
/// `Effect.Always property comp`, where `comp` is the computation the
/// line's twin of `bind` takes.
pub(crate) struct SpecFact {
    pub comp: Term,
    pub holds: Term,
    pub property: Value,
    pub twin: Twin,
}

/// `f`'s spec, the theorem `fSpec` declared beside `f`. Nothing names it
/// where it is used, so the same program must find it whatever its order
/// and load set: in a module, everything that names `f` is checked after
/// `fSpec` (`module.rs`' `spec_edges`); in the library, `fSpec` is in
/// `f`'s file, so it is loaded whenever `f` is (a library test says so).
/// A check cache's read list holds the lookup, found or not
/// (`Scope::get`), and the spec's statement when it was read.
fn spec_of(cx: &Ctx, f: DefId) -> Option<DefId> {
    let name = cx.g().def(f).name().to_string();
    let scope = &cx.e.scope;
    [format!("Std.{name}"), name]
        .into_iter()
        .find(|k| matches!(scope.get(k), Some((Global::Def(id), _)) if id == f))
        .and_then(|k| match scope.get(&format!("{k}Spec")) {
            Some((Global::Def(id), _)) => Some(id),
            _ => None,
        })
}

/// A definition of std's, by its full name. The lemmas used here are in the
/// core, so they are always loaded.
fn std_def(cx: &Ctx, name: &str) -> Option<DefId> {
    match cx.e.scope.get(name) {
        Some((Global::Def(id), _)) => Some(id),
        _ => None,
    }
}

/// `term`'s arguments, when it is `b` applied to exactly `n` of them.
fn builtin_args<'t>(cx: &Ctx, term: &'t Term, b: Builtin, n: usize) -> Option<Vec<&'t Term>> {
    let (head, args) = term.spine();
    let id = cx.g().env.registry().def(b)?;
    (matches!(head, Term::Def(f) if *f == id) && args.len() == n).then_some(args)
}

/// The spec of `c`, a computation in `row`, when the computation the line
/// runs is a call of a function with a spec, perhaps moved into `row` (`translate`, `widenIn`): `Effect.Always P (f args)`,
/// with its parameters found by unifying its call with the computation,
/// carried through each move by `alwaysTranslate` or `alwaysWidenIn`. A
/// partial row's line runs `lift comp`, and one whose divergence isn't known
/// `liftD d row comp`; the fact is about `comp`. `None`, with nothing
/// changed, otherwise: in a row with no abilities, through a move with no
/// lemma (`liftIn`, `lowerIn`, `mapSig`), or where a spec doesn't fit.
pub(crate) fn spec_fact(cx: &mut Ctx, row: &Row, c: &Term) -> Result<Option<SpecFact>> {
    if row.labels.is_empty() {
        return Ok(None);
    }
    let (comp, twin) = if row.div.is_some() {
        if row.partial {
            return Ok(None);
        }
        let Some(args) = builtin_args(cx, c, Builtin::LiftD, 4) else {
            return Ok(None);
        };
        let twin = Twin::Divergent {
            d: args[1].clone(),
            row: args[2].clone(),
        };
        (args[3].clone(), twin)
    } else if row.partial {
        let Some(args) = builtin_args(cx, c, Builtin::Lift, 4) else {
            return Ok(None);
        };
        (args[3].clone(), Twin::Delayed)
    } else {
        (c.clone(), Twin::Always)
    };
    let Some((holds, property)) = crate::undo::transaction(cx, |cx| fact_of(cx, &comp))? else {
        return Ok(None);
    };
    let property = cx.eval(&property)?;
    Ok(Some(SpecFact {
        comp,
        holds,
        property,
        twin,
    }))
}

/// A performing argument of the line's call, run first: the line is
/// `bind arg (name => …call…)`.
pub(crate) struct Link {
    pub name: String,
    /// The argument's result type.
    pub ty: Value,
    pub arg: Term,
    /// The context before `name` is bound.
    pub mark: crate::check::Mark,
}

/// The performing argument and continuation of `term`, when it is one of
/// `bind`'s twins: the argument's result type, the argument, the
/// continuation.
fn split_bind<'t>(cx: &Ctx, term: &'t Term) -> Option<(&'t Term, &'t Term, &'t Term)> {
    [
        (Builtin::Bind, 6, 2, 4, 5),
        (Builtin::BindD, 6, 2, 4, 5),
        (Builtin::BindIn, 5, 0, 3, 4),
        (Builtin::BindDv, 6, 0, 4, 5),
    ]
    .into_iter()
    .find_map(|(b, n, ty, arg, next)| {
        let args = builtin_args(cx, term, b, n)?;
        Some((args[ty], args[arg], args[next]))
    })
}

/// [`spec_fact`] for a line whose call's arguments perform
/// (`let x := (ask()).orFail "m"`): the line's computation is then
/// `bind arg (a => call …)`, with the arguments run first, and the fact is
/// about the call in the continuation. Each such argument's variable is
/// bound in `cx` (the links, outermost first), which the caller resets;
/// `None`, with `cx` as it was, if there is no spec.
pub(crate) fn spec_fact_through(
    cx: &mut Ctx,
    row: &Row,
    term: &Term,
) -> Result<Option<(Vec<Link>, SpecFact)>> {
    let first = cx.mark();
    let mut links = Vec::new();
    let mut inner = term.clone();
    while let Some((ty, arg, next)) = split_bind(cx, &inner) {
        let Term::Lam(name, _, body, _) = next.strip_loc() else {
            break;
        };
        let (ty, arg, name, body) = (
            cx.eval(ty)?,
            arg.clone(),
            name.to_string(),
            (**body).clone(),
        );
        let mark = cx.mark();
        cx.bind(&name, ty.clone());
        links.push(Link {
            name,
            ty,
            arg,
            mark,
        });
        if let Some(spec) = spec_fact(cx, row, &body)? {
            return Ok(Some((links, spec)));
        }
        inner = body;
    }
    cx.reset(first);
    Ok(None)
}

/// A proof of `Effect.Always P comp` and its `P`, for `comp` a call of a
/// function with a spec, perhaps moved by `translate` or `widenIn`.
// Depth: one level per move around the call; the elaborator nests at most
// a few.
fn fact_of(cx: &mut Ctx, comp: &Term) -> Result<Option<(Term, Term)>> {
    if let Some(args) = builtin_args(cx, comp, Builtin::Translate, 7) {
        // `translate [op1] [res1] [op2] [res2] [a] m inner`.
        let (Some((holds, property)), Some(lemma)) = (
            fact_of(cx, args[6])?,
            std_def(cx, "Std.Effect.alwaysTranslate"),
        ) else {
            return Ok(None);
        };
        let mut proof = Term::Def(lemma);
        for implicit in &args[..5] {
            proof = Term::app_icit(proof, (*implicit).clone(), Icit::Implicit);
        }
        for explicit in [property.clone(), args[5].clone(), args[6].clone(), holds] {
            proof = Term::app(proof, explicit);
        }
        return Ok(Some((proof, property)));
    }
    if let Some(args) = builtin_args(cx, comp, Builtin::WidenIn, 6) {
        // `widenIn [a] pre preRes row m inner`.
        let (Some((holds, property)), Some(lemma)) = (
            fact_of(cx, args[5])?,
            std_def(cx, "Std.Effect.alwaysWidenIn"),
        ) else {
            return Ok(None);
        };
        let mut proof = Term::app_icit(Term::Def(lemma), args[0].clone(), Icit::Implicit);
        for explicit in [
            args[1].clone(),
            args[2].clone(),
            property.clone(),
            args[3].clone(),
            args[4].clone(),
            args[5].clone(),
            holds,
        ] {
            proof = Term::app(proof, explicit);
        }
        return Ok(Some((proof, property)));
    }
    call_fact(cx, comp)
}

/// [`fact_of`] for a call itself: its function's spec, with each parameter
/// found by unifying the spec's statement with `Effect.Always ?P comp`.
fn call_fact(cx: &mut Ctx, comp: &Term) -> Result<Option<(Term, Term)>> {
    let Term::Def(f) = comp.spine().0 else {
        return Ok(None);
    };
    let Some(spec) = spec_of(cx, *f) else {
        return Ok(None);
    };
    let Some(always) = std_def(cx, "Std.Effect.Always") else {
        return Ok(None);
    };
    // The spec with each of its parameters an unknown.
    let g = cx.g();
    let mut holds = Term::Def(spec);
    let mut stated = crate::kernel::def_ty(&g, spec)?;
    while let Value::Pi(_, icit, dom, body, _) = stitchwort_core::value::force(&g, stated.clone())?
    {
        let unknown = cx.fresh_meta_of(&dom);
        let value = cx.eval(&unknown)?;
        holds = Term::app_icit(holds, unknown, icit);
        stated = body.apply(&g, value)?;
    }
    // `Effect.Always [?op] [?res] [?a] ?property comp`: the call's own row,
    // which a move around it may differ from.
    let property = cx.fresh_meta();
    let mut wanted = Term::Def(always);
    for _ in 0..3 {
        wanted = Term::app_icit(wanted, cx.fresh_meta(), Icit::Implicit);
    }
    let wanted = Term::app(Term::app(wanted, property.clone()), comp.clone());
    let wanted = cx.eval(&wanted)?;
    if !crate::unify::unify(&cx.u_typed(), cx.level(), &wanted, &stated)? {
        return Ok(None);
    }
    // Every parameter of the spec must be fixed by the call.
    let (Some(holds), Some(property)) = (solved(cx, &holds)?, solved(cx, &property)?) else {
        return Ok(None);
    };
    Ok(Some((holds, property)))
}

/// `term` with its unknowns' solutions put in; `None` if one is unsolved.
fn solved(cx: &Ctx, term: &Term) -> Result<Option<Term>> {
    match crate::unify::zonk_in(&cx.u(), cx.level(), term, &|_| false, &[]) {
        Ok(term) => Ok(Some(term)),
        Err(crate::unify::ZonkError::Unsolved(_)) => Ok(None),
        Err(crate::unify::ZonkError::Resource(e)) => Err(e.into()),
    }
}

/// Whether `body`, checked with `level` variables in scope, the last being
/// a `let`'s fact, uses the fact once what is solved is put in, or one of the
/// `hidden` variables of performing arguments just outside the result.
pub(crate) fn uses_fact(cx: &Ctx, level: usize, body: &Term, hidden: usize) -> Result<bool> {
    let zonked =
        crate::unify::zonk_in(&cx.u(), level, body, &|_| true, &[]).map_err(|e| match e {
            crate::unify::ZonkError::Resource(e) => stitchwort_syntax::Diagnostic::from(e),
            crate::unify::ZonkError::Unsolved(_) => {
                unreachable!("every unsolved metavariable is kept")
            }
        })?;
    Ok(zonked.mentions(0) || (2..2 + hidden).any(|ix| zonked.mentions(ix)))
}
