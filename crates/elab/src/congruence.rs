//! Congruence lemmas: `FCong`, beside a definition `F`, says that `F` gives
//! equal results for functions that agree on every argument
//! (`List.sumByCong: ((x: a) -> f1 x = f2 x) -> List.sumBy f1 xs = List.sumBy f2 xs`).
//! No function extensionality is needed. Two passes use them, through this
//! one lookup and validator, so a lemma one accepts the other accepts:
//! `decreasing`'s generated "respects" lemma (`decreasing.rs`) and `rewrite`
//! under a binder (`rewrite.rs`; docs/proposals/proof-automation.md §6.1).
//!
//! `rewrite` also uses congruence lemmas whose premises give facts about
//! the variables (stage 1b): `FCongRange`, `FCongRangeFrom` and `FCongMem`,
//! beside `F` like `FCong`, whose premise is `(x…) -> facts… -> f1 x… = f2
//! x…` and whose other parameters may be anything the call's arguments
//! determine. `List.foldLeftCongRange` is about `List.foldLeft f z
//! (List.range from until)`, with the facts `from <= x` and `x < until`.
//! A range evaluates to `List.rangeFrom (until - from) from`, with the
//! subtraction computed when it can be (`List.range 1 (n + 1)` is
//! `List.rangeFrom n 1`), and `until` can't be found from that; those calls
//! are `List.foldLeftCongRangeFrom`'s, about `List.rangeFrom c s` with the
//! facts `s <= x` and `x < s + c`. They are tried before `FCong`, most
//! specific first ([`candidates`]), each by unifying its left side with the
//! call.

use std::cell::Cell;
use std::cmp::Ordering;
use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::eval;
use stitchwort_core::{DataId, DefId, Ev, Icit, Name, ProofMark, Term, Value};

use crate::decreasing::{Binder, lams, map_vars, pis, split_pis};
use crate::matching::same;
use crate::term_util::apps;
use crate::{Elaborator, Global, Result};

/// The suffixes of `F`'s congruence lemmas for `rewrite`, in the order they
/// are tried: the most specific facts first, then none.
pub(crate) const SUFFIXES: [&str; 4] = ["CongRange", "CongRangeFrom", "CongMem", "Cong"];

/// A congruence lemma in the form `rewrite` applies it
/// ([`validate_contextual`]).
pub(crate) struct Contextual {
    pub(crate) lemma: DefId,
    /// The lemma's parameters before its premises.
    pub(crate) params: usize,
    /// How many arguments the call has on either side of its result.
    pub(crate) arity: usize,
    /// The functions it compares, in the order of its premises.
    pub(crate) callbacks: Vec<Callback>,
}

impl Contextual {
    /// The callback whose copy is parameter `level`, and whether it is the
    /// second copy.
    pub(crate) fn copy(&self, level: usize) -> Option<(usize, bool)> {
        self.callbacks.iter().enumerate().find_map(|(m, c)| {
            if c.first == level {
                Some((m, false))
            } else if c.second == level {
                Some((m, true))
            } else {
                None
            }
        })
    }
}

/// A function a congruence lemma compares.
pub(crate) struct Callback {
    /// Its position among the call's arguments.
    pub(crate) position: usize,
    /// The levels of its two copies among the lemma's parameters.
    pub(crate) first: usize,
    pub(crate) second: usize,
    /// Its premise's binders: the function's variables, then the facts.
    pub(crate) binders: Vec<Binder>,
    /// How many of them are the function's variables.
    pub(crate) vars: usize,
}

/// `F`'s congruence lemmas that `rewrite` can use, most specific first.
pub(crate) type Candidates = Rc<[Rc<Contextual>]>;

/// `F`'s congruence lemmas for `rewrite` ([`SUFFIXES`]), beside `F` as for
/// [`lookup`], those whose statement fits ([`validate_contextual`]); looked
/// up once per definition until another declaration is added. Not those
/// hidden here with an abstract type's representation, which depends on the
/// declaration being elaborated, so it is asked each time.
pub(crate) fn candidates(e: &Elaborator, f: DefId) -> Result<Candidates> {
    let found = all_candidates(e, f)?;
    if !found.iter().any(|c| e.states_hidden(c.lemma)) {
        return Ok(found);
    }
    let offered = found.iter().filter(|c| !e.states_hidden(c.lemma));
    Ok(offered.cloned().collect())
}

/// [`candidates`], the hidden ones too.
fn all_candidates(e: &Elaborator, f: DefId) -> Result<Candidates> {
    let defs = e.kernel.env.def_count();
    if let Some((at, filled, found)) = e.caches.cong_candidates.borrow().get(&f)
        && *at == defs
    {
        crate::reads::note_memo_hit(*filled, &e.kernel.env);
        return Ok(found.clone());
    }
    let filled = crate::reads::recording(&e.kernel.env);
    let g = &e.ev();
    let r = &g.env.registry();
    let lemmas: Vec<DefId> = if Some(f) == r.def(Builtin::ElimDec) {
        r.def(Builtin::ElimDecCong).into_iter().collect()
    } else if Some(f) == r.def(Builtin::IfThenElse) {
        r.def(Builtin::IfCong).into_iter().collect()
    } else {
        let name = g.def(f).name().to_string();
        let key = [format!("Std.{name}"), name]
            .into_iter()
            .find(|k| matches!(e.scope.get(k), Some((Global::Def(id), _)) if id == f));
        match key {
            None => Vec::new(),
            Some(k) => SUFFIXES
                .iter()
                .filter_map(|suffix| match e.scope.get(&format!("{k}{suffix}")) {
                    Some((Global::Def(id), _)) => Some(id),
                    _ => None,
                })
                .collect(),
        }
    };
    let found: Candidates = lemmas
        .into_iter()
        .filter_map(|lemma| validate_contextual(g, f, lemma).ok().map(Rc::new))
        .collect::<Vec<_>>()
        .into();
    e.caches
        .cong_candidates
        .borrow_mut()
        .insert(f, (defs, filled, found.clone()));
    Ok(found)
}

/// Checks that `lemma`'s statement is a congruence lemma for `f` that
/// `rewrite` can apply, and describes it; or says what's wrong with it. It
/// is
///
/// ```text
/// (p…) -> ((x…) -> facts… -> c1 x… = c2 x…)… -> F t… = F u…
/// ```
///
/// where the two sides differ only where `t` is a parameter `c1` and `u`
/// another, `c2` (a function compared), with a premise for each such
/// position, in order; nothing but its premise mentions `c1` or `c2`; and
/// the left side mentions every other parameter, so unifying it with a
/// call finds them all.
pub(crate) fn validate_contextual(
    g: &Ev,
    f: DefId,
    lemma: DefId,
) -> std::result::Result<Contextual, String> {
    let f_name = g.def(f).name().to_string();
    let (tel, res) = split_pis(g.def(lemma).ty(), None);
    let total = tel.len();
    let sides = format!("its result should be `{f_name} … = {f_name} …`");
    let Term::Eq(_, lhs, rhs) = res.strip_loc() else {
        return Err(sides);
    };
    let (lhead, largs) = lhs.spine_icit();
    let (rhead, rargs) = rhs.spine_icit();
    let is_f = |h: &Term| matches!(h.strip_loc(), Term::Def(d) if *d == f);
    if !is_f(lhead) || !is_f(rhead) || largs.len() != rargs.len() {
        return Err(sides);
    }
    let level_of = |t: &Term| match t.strip_loc() {
        Term::Var(ix) if *ix < total => Some(total - 1 - ix),
        _ => None,
    };
    let mut positions = Vec::new();
    for (j, ((a, ai), (b, bi))) in largs.iter().zip(&rargs).enumerate() {
        match (level_of(a), level_of(b)) {
            (Some(l1), Some(l2)) if l1 != l2 && ai == bi => positions.push((j, l1, l2)),
            _ if ai == bi && same(a, b) => {}
            _ => {
                return Err(format!(
                    "its two sides should differ only in the functions passed to `{f_name}`"
                ));
            }
        }
    }
    let k = positions.len();
    if k == 0 || total < k {
        return Err("it compares no functions".into());
    }
    let params = total - k;
    let mut callbacks = Vec::new();
    for (m, &(position, first, second)) in positions.iter().enumerate() {
        let wrong = || {
            format!(
                "its premise {} isn't `(x…) → facts… → f1 x… = f2 x…` for the two copies of \
                 a function",
                m + 1
            )
        };
        if first >= params || second >= params {
            return Err(wrong());
        }
        let level = params + m;
        let (binders, body) = split_pis(&tel[level].ty, None);
        let depth = level + binders.len();
        let Term::Eq(_, a, b) = body.strip_loc() else {
            return Err(wrong());
        };
        // `c x…`, applied to the premise's first binders: how many.
        let applied = |t: &Term, copy: usize| -> Option<usize> {
            let (head, args) = t.spine_icit();
            let Term::Var(ix) = head.strip_loc() else {
                return None;
            };
            if *ix >= depth || depth - 1 - ix != copy || args.len() > binders.len() {
                return None;
            }
            for (i, (arg, icit)) in args.iter().enumerate() {
                if !matches!(arg.strip_loc(), Term::Var(v) if *v == binders.len() - 1 - i)
                    || *icit != binders[i].icit
                {
                    return None;
                }
            }
            Some(args.len())
        };
        let (Some(vars), Some(vars2)) = (applied(a, first), applied(b, second)) else {
            return Err(wrong());
        };
        if vars != vars2 {
            return Err(wrong());
        }
        // The variables' and facts' types mention neither copy.
        for (i, binder) in binders.iter().enumerate() {
            let d = level + i;
            if binder.ty.mentions(d - 1 - first) || binder.ty.mentions(d - 1 - second) {
                return Err(wrong());
            }
        }
        callbacks.push(Callback {
            position,
            first,
            second,
            binders,
            vars,
        });
    }
    let desc = Contextual {
        lemma,
        params,
        arity: largs.len(),
        callbacks,
    };
    for j in 0..params {
        if desc.copy(j).is_some() {
            if (j + 1..params).any(|l| tel[l].ty.mentions(l - 1 - j)) {
                return Err(format!(
                    "a parameter's type mentions `{}`, a function it compares",
                    tel[j].name
                ));
            }
        } else if !largs.iter().any(|(a, _)| a.mentions(total - 1 - j)) {
            return Err(format!(
                "its parameter `{}` isn't in its left side, so a call can't determine it",
                tel[j].name
            ));
        }
    }
    Ok(desc)
}

/// `F`'s congruence lemma, `FCong` beside `F`'s own declaration (not
/// however a call spelled `F`), checked against `F`. `Decidable.elim` and
/// `Bool.ifThenElse` have theirs in the prelude.
pub(crate) fn lookup(e: &Elaborator, f: DefId) -> Result<Lookup> {
    let g = &e.ev();
    let name = g.def(f).name().to_string();
    let lemma_name = format!("{name}Cong");
    let r = &g.env.registry();
    if [
        Builtin::BindDv,
        Builtin::BindIn,
        Builtin::BindD,
        Builtin::BindAlwaysDv,
        Builtin::BindAlwaysIn,
        Builtin::BindAlwaysD,
    ]
    .iter()
    .any(|&b| r.def(b) == Some(f))
        && let Some((proof, statement)) = funext_cong(e, f)?
    {
        let name = format!("the built-in congruence of `{name}`");
        return match validate_statement(g, f, proof, name.clone(), &statement)? {
            Ok(desc) => Ok(Lookup::Found(Rc::new(desc))),
            Err(why) => Err(stitchwort_syntax::Diagnostic::error(
                "E-DECREASING",
                format!("internal error: {name} isn't a congruence lemma: {why}"),
            )),
        };
    }
    let lemma = if Some(f) == r.def(Builtin::ElimDec) {
        r.def(Builtin::ElimDecCong)
    } else if Some(f) == r.def(Builtin::IfThenElse) {
        r.def(Builtin::IfCong)
    } else {
        [format!("Std.{name}"), name.clone()]
            .into_iter()
            .find(|k| matches!(e.scope.get(k), Some((Global::Def(id), _)) if id == f))
            .and_then(|k| match e.scope.get(&format!("{k}Cong")) {
                Some((Global::Def(id), _)) => Some(id),
                _ => None,
            })
            .filter(|&lemma| !e.states_hidden(lemma))
    };
    Ok(match lemma {
        None => Lookup::Missing(lemma_name),
        Some(lemma) => match validate_cong(g, f, lemma)? {
            Ok(desc) => Lookup::Found(Rc::new(desc)),
            Err(why) => Lookup::Bad(lemma_name, why),
        },
    })
}

/// A congruence lemma for `F` built here rather than looked up, for the
/// functions whose congruence can't be stated in source: `Effect.bindDv`
/// and `Effect.bindIn`, whose two sides are computations in a row variable,
/// which the elaborator runs rather than compares (`check::pure_first`; the
/// same gap as the `{Fail} b` binder in docs/proposals/effect-polymorphism.md,
/// "As built (stage 0)"). `Effect.bindD`, which `bindDv` is at `MayDiverge`,
/// gets the same built-in lemma, so a call reached through either is
/// followed alike. Its statement
/// is `F`'s parameters with its one function parameter `c` twice, then
/// `(x: A) → c1 x = c2 x`, proving `F … c1 … = F … c2 …`; its proof is
/// `Eq.cong (c => F … c …) (Quot.funext A (x => B) c1 c2 same)`, annotated
/// with the statement. The kernel checks it where `decreasing` uses it.
/// `Effect.bindAlwaysDv`, `Effect.bindAlwaysIn` and `Effect.bindAlwaysD`
/// are built the same way, but their `next` also takes the fact, `(x: A) →
/// (h: P x) → B`: the premise is `(x: A) → (h: P x) → c1 x h = c2 x h`, and `funext`'s
/// pointwise proof is `x => Prop.funextFrom (P x) (h => B) (c1 x) (c2 x)
/// (same x)`, since `funext` itself needs a domain in `Type`.
/// `None` when `F` doesn't have that shape (exactly one explicit function
/// parameter, of one explicit argument, that nothing after it depends on)
/// or `Quot.funext` isn't loaded.
fn funext_cong(e: &Elaborator, f: DefId) -> Result<Option<(Term, Term)>> {
    let g = &e.ev();
    let found = |name: &str| {
        [format!("Std.{name}"), name.to_string()]
            .into_iter()
            .find_map(|k| match e.scope.get(&k) {
                Some((Global::Def(id), _)) => Some(id),
                _ => None,
            })
    };
    let (Some(cong), Some(funext)) = (g.env.registry().def(Builtin::Cong), found("Quot.funext"))
    else {
        return Ok(None);
    };
    let (ftel, fres) = split_pis(g.def(f).ty(), None);
    let n = ftel.len();
    let functions: Vec<usize> = (0..n)
        .filter(|&j| {
            ftel[j].icit == Icit::Explicit && matches!(ftel[j].ty.strip_loc(), Term::Pi(..))
        })
        .collect();
    let [i] = functions[..] else {
        return Ok(None);
    };
    let Term::Pi(x, Icit::Explicit, dom, cod, _) = ftel[i].ty.strip_loc() else {
        return Ok(None);
    };
    if (i + 1..n).any(|l| ftel[l].ty.mentions(l - 1 - i)) || fres.mentions(n - 1 - i) {
        return Ok(None);
    }
    // A `bindAlways` twin's continuation also takes the fact, `(h: P x) →
    // B`, whose domain is a proposition, so `Quot.funext` can't take it.
    let r = &g.env.registry();
    let takes_fact = [
        Builtin::BindAlwaysDv,
        Builtin::BindAlwaysIn,
        Builtin::BindAlwaysD,
    ]
    .iter()
    .any(|&b| r.def(b) == Some(f));
    let fact = match cod.strip_loc() {
        Term::Pi(h, Icit::Explicit, pdom, cod2, mark) if takes_fact => {
            let Some(from_proof) = found("Prop.funextFrom") else {
                return Ok(None);
            };
            Some((h.clone(), pdom, cod2, *mark, from_proof))
        }
        _ if takes_fact => return Ok(None),
        _ => None,
    };
    let c = &ftel[i];
    let copy = |suffix: &str, ty: Term| Binder {
        name: format!("{}{suffix}", c.name).as_str().into(),
        icit: c.icit,
        ty,
    };
    // `F`'s parameters, with `c2` after `c1` (`c`).
    let mut tel: Vec<Binder> = ftel[..i].to_vec();
    tel.push(copy("1", c.ty.clone()));
    tel.push(copy("2", c.ty.shift(g, 1, 0)?));
    for (j, b) in ftel.iter().enumerate().skip(i + 1) {
        tel.push(Binder {
            name: b.name.clone(),
            icit: b.icit,
            ty: b.ty.shift(g, 1, j - 1 - i)?,
        });
    }
    // The premise, `(x: A) → c1 x = c2 x` (with a fact, `(x: A) → (h: P x)
    // → c1 x h = c2 x h`), under the n + 1 parameters.
    let app =
        |fun: Term, arg: usize| Term::App(Rc::new(fun), Rc::new(Term::Var(arg)), Icit::Explicit);
    let equation = match &fact {
        None => Term::Eq(
            Some(Rc::new(cod.shift(g, n + 1 - i, 1)?)),
            Rc::new(app(Term::Var(n + 1 - i), 0)),
            Rc::new(app(Term::Var(n - i), 0)),
        ),
        Some((h, pdom, cod2, mark, _)) => Term::Pi(
            h.clone(),
            Icit::Explicit,
            Rc::new(pdom.shift(g, n + 1 - i, 1)?),
            Rc::new(Term::Eq(
                Some(Rc::new(cod2.shift(g, n + 1 - i, 2)?)),
                Rc::new(app(app(Term::Var(n + 2 - i), 1), 0)),
                Rc::new(app(app(Term::Var(n + 1 - i), 1), 0)),
            )),
            *mark,
        ),
    };
    tel.push(Binder {
        name: "same".into(),
        icit: Icit::Explicit,
        ty: Term::Pi(
            x.clone(),
            Icit::Explicit,
            Rc::new(dom.shift(g, n + 1 - i, 0)?),
            Rc::new(equation),
            ProofMark::Unknown,
        ),
    });
    // Under all n + 2: `F`'s result, and `F` called with `c` the parameter
    // at `level`, or (`None`) a variable bound just inside them.
    let depth = n + 2;
    let res = fres.shift(g, 1, n - 1 - i)?.shift(g, 1, 0)?;
    let call = |level: Option<usize>| {
        let inner = depth + usize::from(level.is_none());
        let args = (0..n).map(|p| {
            let a = match (p.cmp(&i), level) {
                (Ordering::Less, _) => Term::Var(inner - 1 - p),
                (Ordering::Equal, Some(l)) => Term::Var(inner - 1 - l),
                (Ordering::Equal, None) => Term::Var(0),
                (Ordering::Greater, _) => Term::Var(inner - 2 - p),
            };
            (a, ftel[p].icit)
        });
        apps(Term::Def(f), args)
    };
    let statement = pis(
        &tel,
        Term::Eq(
            Some(Rc::new(res.clone())),
            Rc::new(call(Some(i))),
            Rc::new(call(Some(i + 1))),
        ),
    );
    let (c1, c2) = (Term::Var(n + 1 - i), Term::Var(n - i));
    let lifted = |t: &Term, cutoff: usize| t.shift(g, depth - i, cutoff);
    // `x => Prop.funextFrom (P x) (h => B) (c1 x) (c2 x) (same x)`: `c1 x =
    // c2 x` at each `x`, from the premise's equation at each fact.
    let same = match &fact {
        None => Term::Var(0),
        Some((h, pdom, cod2, mark, from_proof)) => Term::Lam(
            x.clone(),
            Icit::Explicit,
            Rc::new(apps(
                Term::Def(*from_proof),
                [
                    lifted(pdom, 1)?,
                    Term::Lam(h.clone(), Icit::Explicit, Rc::new(lifted(cod2, 2)?), *mark),
                    app(Term::Var(n + 2 - i), 0),
                    app(Term::Var(n + 1 - i), 0),
                    app(Term::Var(1), 0),
                ]
                .map(|a| (a, Icit::Explicit)),
            )),
            ProofMark::Unknown,
        ),
    };
    let pointwise = apps(
        Term::Def(funext),
        [
            lifted(dom, 0)?,
            Term::Lam(
                x.clone(),
                Icit::Explicit,
                Rc::new(lifted(cod, 1)?),
                ProofMark::Unknown,
            ),
            c1.clone(),
            c2.clone(),
            same,
        ]
        .map(|a| (a, Icit::Explicit)),
    );
    let body = apps(
        Term::Def(cong),
        [
            (lifted(&c.ty, 0)?, Icit::Implicit),
            (res, Icit::Implicit),
            (
                Term::Lam(
                    c.name.clone(),
                    Icit::Explicit,
                    Rc::new(call(None)),
                    ProofMark::Unknown,
                ),
                Icit::Explicit,
            ),
            (c1, Icit::Implicit),
            (c2, Icit::Implicit),
            (pointwise, Icit::Explicit),
        ],
    );
    let names: Vec<(Name, Icit)> = tel.iter().map(|b| (b.name.clone(), b.icit)).collect();
    let proof = Term::Ann(Rc::new(lams(&names, body)), Rc::new(statement.clone()));
    Ok(Some((proof, statement)))
}

/// What a congruence lemma `FCong` says, in terms of `F`'s parameters:
/// `F`'s parameters in order, each callback `c` twice (`c1`, `c2`), then
/// for each callback `(x…) -> c1 x… = c2 x…`, proving `F …c1… = F …c2…`.
pub(crate) struct CongDesc {
    /// The lemma, or the proof [`funext_cong`] builds.
    pub(crate) proof: Term,
    /// What to call it in messages.
    pub(crate) name: String,
    /// How many parameters `F` has, besides its effect-row parameters.
    pub(crate) params: usize,
    /// Where `F`'s effect-row parameters are among all its parameters: a
    /// call the lemma rewrites passes the empty row for each.
    pub(crate) rows: Vec<usize>,
    /// Which of them are callbacks, in order.
    pub(crate) callbacks: Vec<usize>,
    /// For each of `F`'s parameters, whether a later parameter's type or
    /// the result's mentions it (so it can't be rewritten on its own).
    pub(crate) dependent: Vec<bool>,
    /// The lemma's parameters.
    pub(crate) tel: Vec<Binder>,
    /// Each premise's binders: where its equation is.
    pub(crate) premises: Vec<Vec<Binder>>,
}

impl CongDesc {
    /// The level of callback `m`'s first copy among the lemma's parameters.
    pub(crate) fn callback_level(&self, m: usize) -> usize {
        self.callbacks[m] + m
    }
}

#[derive(Clone)]
pub(crate) enum Lookup {
    /// No lemma by that name.
    Missing(String),
    /// A lemma whose statement isn't a congruence lemma for `F`: why.
    Bad(String, String),
    Found(Rc<CongDesc>),
}

/// The implicit parameter types fixed in a congruence lemma's call, each
/// with its constant: `Effects` at the empty row, and a bare row's hidden
/// divergence index (docs/proposals/partial-stage-3.md §2.2) at `Total`.
fn fixed_params(g: &Ev) -> Vec<(DataId, (DataId, usize))> {
    [
        (Builtin::Row, Builtin::RowEmpty),
        (Builtin::Divergence, Builtin::DivTotal),
    ]
    .into_iter()
    .filter_map(|(data, ctor)| Some((g.env.registry().data(data)?, g.env.registry().ctor(ctor)?)))
    .collect()
}

/// `F`'s telescope and result with its effect-row parameters (implicit, of
/// type `Effects`) replaced by the empty row and its divergence indices by
/// `Total` ([`fixed_params`]) and left out, and where they were.
fn at_empty_row(g: &Ev, tel: Vec<Binder>, res: Term) -> Result<(Vec<Binder>, Term, Vec<usize>)> {
    let fixed = fixed_params(g);
    let constant = |b: &Binder| match b.ty.strip_loc() {
        Term::Data(d, args) if b.icit.is_implicit() && args.is_empty() => fixed
            .iter()
            .find(|(x, _)| x == d)
            .map(|&(_, (cd, c))| Term::Ctor(cd, c, Vec::new())),
        _ => None,
    };
    let constants: Vec<Option<Term>> = tel.iter().map(constant).collect();
    let rows: Vec<usize> = (0..tel.len()).filter(|&i| constants[i].is_some()).collect();
    if rows.is_empty() {
        return Ok((tel, res, rows));
    }
    // A term written under the first `j` of the old binders, moved under the
    // binders kept among them.
    let moved = |t: &Term, j: usize| -> Result<Term> {
        let kept_before = |level: usize| (0..level).filter(|l| !rows.contains(l)).count();
        let new_depth = kept_before(j);
        map_vars(g, t, 0, &|ix, d| {
            if ix < d {
                return Ok(Term::Var(ix));
            }
            let level = j - 1 - (ix - d);
            if let Some(c) = &constants[level] {
                return Ok(c.clone());
            }
            Ok(Term::Var(new_depth - 1 - kept_before(level) + d))
        })
    };
    let mut kept = Vec::new();
    for (j, b) in tel.iter().enumerate() {
        if rows.contains(&j) {
            continue;
        }
        kept.push(Binder {
            name: b.name.clone(),
            icit: b.icit,
            ty: moved(&b.ty, j)?,
        });
    }
    let res = moved(&res, tel.len())?;
    Ok((kept, res, rows))
}

/// `args` without those at `rows`, each of which must be the empty row (or,
/// for a divergence index, `Total`); `None` if one isn't.
pub(crate) fn without_rows<T: Clone + std::borrow::Borrow<Term>>(
    g: &Ev,
    args: &[(T, Icit)],
    rows: &[usize],
) -> Option<Vec<(T, Icit)>> {
    let fixed = fixed_params(g);
    let mut kept = Vec::new();
    for (i, (a, icit)) in args.iter().enumerate() {
        if rows.contains(&i) {
            let is_empty = matches!(a.borrow().strip_loc(), Term::Ctor(d, c, fields)
                if fields.is_empty() && fixed.iter().any(|(_, k)| *k == (*d, *c)));
            if !is_empty {
                return None;
            }
            continue;
        }
        kept.push((a.clone(), *icit));
    }
    Some(kept)
}

/// Checks that `lemma`'s statement is a congruence lemma for `f` (3a.4 step
/// 2), and describes it; or says what's wrong with it.
pub(crate) fn validate_cong(
    g: &Ev,
    f: DefId,
    lemma: DefId,
) -> Result<std::result::Result<CongDesc, String>> {
    let name = format!("`{}`", g.def(lemma).name());
    validate_statement(g, f, Term::Def(lemma), name, g.def(lemma).ty())
}

/// [`validate_cong`] for a proof `proof` of the statement `statement`,
/// named `name` in messages.
fn validate_statement(
    g: &Ev,
    f: DefId,
    proof: Term,
    name: String,
    statement: &Term,
) -> Result<std::result::Result<CongDesc, String>> {
    let f_name = g.def(f).name().to_string();
    let (ftel, fres) = split_pis(g.def(f).ty(), None);
    // `F`'s effect-row parameters are the empty row's in a congruence lemma,
    // which is about `F`'s pure use (`List.map`'s `e`).
    let (ftel, fres, rows) = at_empty_row(g, ftel, fres)?;
    let (ltel, lres) = split_pis(statement, None);
    let n = ftel.len();
    let total = ltel.len();
    if total <= n || (total - n) % 2 != 0 {
        return Ok(Err(format!(
            "it should take `{f_name}`'s {n} parameters, each function compared given twice, \
             then one premise for each; it takes {total}"
        )));
    }
    let k = (total - n) / 2;
    let params = n + k;
    // A premise among the parameters: the commonest mistake, named as such.
    if let Some(b) = ltel[..params]
        .iter()
        .find(|b| matches!(split_pis(&b.ty, None).1.strip_loc(), Term::Eq(..)))
    {
        return Ok(Err(format!(
            "its premise `{}` comes before the end of `{f_name}`'s parameters; the premises \
             go after all of them",
            b.name
        )));
    }
    // The premises: which parameters each compares.
    let mut firsts = Vec::new();
    let mut premises = Vec::new();
    for m in 0..k {
        let level = params + m;
        let (xs, body) = split_pis(&ltel[level].ty, None);
        let depth = level + xs.len();
        let wrong = || {
            format!(
                "its premise {} isn't `(x…) → f1 x… = f2 x…` for the two copies of a \
                 parameter",
                m + 1
            )
        };
        let Term::Eq(_, lhs, rhs) = body.strip_loc() else {
            return Ok(Err(wrong()));
        };
        let applied = |t: &Term| -> Option<usize> {
            let (head, args) = t.spine_icit();
            let Term::Var(ix) = head else { return None };
            if *ix >= depth || args.len() != xs.len() {
                return None;
            }
            for (j, (a, icit)) in args.iter().enumerate() {
                if !matches!(a.strip_loc(), Term::Var(v) if *v == xs.len() - 1 - j)
                    || *icit != xs[j].icit
                {
                    return None;
                }
            }
            Some(depth - 1 - ix)
        };
        let (Some(c1), Some(c2)) = (applied(lhs), applied(rhs)) else {
            return Ok(Err(wrong()));
        };
        if c2 != c1 + 1 || c2 >= params || firsts.last().is_some_and(|&l| l + 1 >= c1) {
            return Ok(Err(wrong()));
        }
        firsts.push(c1);
        premises.push(xs);
    }
    // The parameters: `F`'s, with the callbacks twice.
    let mut f_of = Vec::new(); // lemma level -> F's parameter
    let mut second = Vec::new(); // whether it's a callback's second copy
    let mut first_level = Vec::new(); // F's parameter -> lemma level
    let mut callbacks = Vec::new();
    let mut j = 0;
    while j < params {
        let i = first_level.len();
        first_level.push(j);
        f_of.push(i);
        second.push(false);
        if firsts.contains(&j) {
            callbacks.push(i);
            f_of.push(i);
            second.push(true);
            j += 2;
        } else {
            j += 1;
        }
    }
    if first_level.len() != n {
        return Ok(Err(format!(
            "it should take `{f_name}`'s {n} parameters before its premises, each function \
             compared given twice"
        )));
    }
    let is_first_copy = |l: usize| firsts.contains(&l);
    for j in 0..params {
        let i = f_of[j];
        let what = || {
            let name = &ltel[j].name;
            format!(
                "its parameter `{name}` should be `{f_name}`'s parameter `{}`, at the same type{}",
                ftel[i].name,
                if second[j] {
                    " as the copy before it"
                } else {
                    ""
                }
            )
        };
        if ltel[j].icit != ftel[i].icit {
            return Ok(Err(what()));
        }
        // The lemma's type, moved to `F`'s context: it may not mention a
        // callback.
        let bad = Cell::new(false);
        let moved = map_vars(g, &ltel[j].ty, 0, &|ix, d| {
            if ix < d {
                return Ok(Term::Var(ix));
            }
            let level = j - 1 - (ix - d);
            if second[level] || is_first_copy(level) {
                bad.set(true);
                return Ok(Term::Var(ix));
            }
            Ok(Term::Var(i - 1 - f_of[level] + d))
        })?;
        if bad.get() {
            return Ok(Err(format!(
                "its parameter `{}`'s type mentions a function it compares",
                ltel[j].name
            )));
        }
        let env: Vec<Value> = (0..i).map(Value::var_unmarked).collect();
        let a = eval(g, &env, &moved)?;
        let b = eval(g, &env, &ftel[i].ty)?;
        if !stitchwort_core::value::conv(g, i, &a, &b)? {
            return Ok(Err(what()));
        }
    }
    // The result: `F …c1… = F …c2…`, the other arguments the same.
    let result_ok = (|| {
        let Term::Eq(_, lhs, rhs) = lres.strip_loc() else {
            return false;
        };
        let side = |t: &Term, copy: usize| {
            let (head, args) = t.spine_icit();
            if !matches!(head, Term::Def(d) if *d == f) {
                return false;
            }
            let Some(args) = without_rows(g, &args, &rows) else {
                return false;
            };
            if args.len() != n {
                return false;
            }
            args.iter().enumerate().all(|(i, (a, icit))| {
                let level = first_level[i] + if callbacks.contains(&i) { copy } else { 0 };
                *icit == ftel[i].icit
                    && matches!(a.strip_loc(), Term::Var(v) if *v == total - 1 - level)
            })
        };
        side(lhs, 0) && side(rhs, 1)
    })();
    if !result_ok {
        return Ok(Err(format!(
            "its result should be `{f_name} … f1 … = {f_name} … f2 …`, with its parameters \
             in order and the copies of each function on either side"
        )));
    }
    // `F`'s own parameters a later type depends on.
    let dependent = (0..n)
        .map(|i| (i + 1..n).any(|l| ftel[l].ty.mentions(l - 1 - i)) || fres.mentions(n - 1 - i))
        .collect::<Vec<_>>();
    if let Some(&i) = callbacks.iter().find(|&&i| dependent[i]) {
        return Ok(Err(format!(
            "`{f_name}`'s later parameters or result depend on `{}`, which `decreasing` \
             doesn't support",
            ftel[i].name
        )));
    }
    Ok(Ok(CongDesc {
        proof,
        name,
        params: n,
        rows,
        callbacks,
        dependent,
        tel: ltel,
        premises,
    }))
}

/// A statement of the congruence lemma `F` would need, for messages:
/// `theorem FCong (f1: a -> b) (f2: a -> b) (xs: List a) (ef: (x: a) -> f1 x = f2 x): F f1 xs = F f2 xs`.
/// Type parameters and effect rows are left to be bound automatically.
pub(crate) fn sketch(g: &Ev, f: DefId) -> String {
    let name = g.def(f).name().to_string();
    let (tel, _) = split_pis(g.def(f).ty(), None);
    let row = g.env.registry().data(Builtin::Row);
    let print = |names: &[Name], t: &Term| stitchwort_core::pretty::term(g, names, t);
    let mut names: Vec<Name> = Vec::new();
    let mut params = String::new();
    let mut premises = String::new();
    let (mut left, mut right) = (String::new(), String::new());
    for b in &tel {
        let ty = print(&names, &b.ty);
        let x: Name = match b.name.as_ref() {
            "_" | "" => format!("arg{}", names.len() + 1).as_str().into(),
            _ => b.name.clone(),
        };
        match b.icit {
            Icit::Implicit => {
                let bound = matches!(b.ty.strip_loc(), Term::Sort(_))
                    || matches!(b.ty.strip_loc(), Term::Data(d, _) if Some(*d) == row);
                if !bound {
                    params.push_str(&format!(" [{x}: {ty}]"));
                }
            }
            Icit::Auto => params.push_str(&format!(" [auto {x}: {ty}]")),
            Icit::Explicit => match b.ty.strip_loc() {
                Term::Pi(..) => {
                    params.push_str(&format!(" ({x}1: {ty}) ({x}2: {ty})"));
                    left.push_str(&format!(" {x}1"));
                    right.push_str(&format!(" {x}2"));
                    // `(y: a) -> (z: b) -> f1 y z = f2 y z`
                    let mut inner = names.clone();
                    let mut binders = String::new();
                    let mut args = String::new();
                    let mut t = b.ty.strip_loc();
                    let fresh = ["x", "y", "z", "w"];
                    while let Term::Pi(y, _, dom, cod, _) = t {
                        let y: String = match y.as_ref() {
                            "_" | "" => fresh
                                .get(inner.len() - names.len())
                                .unwrap_or(&"v")
                                .to_string(),
                            y => y.to_string(),
                        };
                        binders.push_str(&format!("({y}: {}) → ", print(&inner, dom)));
                        args.push_str(&format!(" {y}"));
                        inner.push(y.as_str().into());
                        t = cod.strip_loc();
                    }
                    premises.push_str(&format!(" (e{x}: {binders}{x}1{args} = {x}2{args})"));
                }
                _ => {
                    params.push_str(&format!(" ({x}: {ty})"));
                    left.push_str(&format!(" {x}"));
                    right.push_str(&format!(" {x}"));
                }
            },
        }
        names.push(x);
    }
    format!("theorem {name}Cong{params}{premises}: {name}{left} = {name}{right}")
}

/// Checks every `…Cong` lemma of the standard library, loaded in `e`, as
/// `decreasing` does ([`validate_cong`]); returns how many it checked and
/// one message for each that fails. `rewrite` also accepts `…CongMem`,
/// `…CongRange` and `…CongRangeFrom` (their statements have facts in their
/// premises, which [`validate_cong`] doesn't accept), so this covers only
/// `…Cong`, the one family [`lookup`] (and so `decreasing`) recognises. A
/// `…Cong` whose function can't be found fails; the only lemmas skipped
/// are those of a function with no function parameter (`Int.addCong`),
/// which `decreasing` never looks up. For
/// the test `every_std_congruence_lemma_passes_validate_cong` in the driver.
#[doc(hidden)]
pub fn std_congruence_failures(e: &Elaborator) -> (usize, Vec<String>) {
    // The suffix `decreasing` finds a function's congruence lemma by
    // (`lookup`); the others in [`SUFFIXES`] are `rewrite`'s.
    const DECREASING_SUFFIX: &str = "Cong";
    let mut total = 0;
    let mut exempt_seen = 0;
    let mut failures = Vec::new();
    let g = e.ev();

    for (i, def) in g.env.defs().iter().enumerate() {
        let name = def.name().to_string();
        let Some(base) = name.strip_suffix(DECREASING_SUFFIX) else {
            continue;
        };
        // The same lookup as `lookup`: `Std.`-qualified, else as
        // written.
        let f = [format!("Std.{base}"), base.to_string()]
            .into_iter()
            .find_map(|key| match e.scope.get(&key) {
                Some((Global::Def(id), _)) => Some(id),
                _ => None,
            });
        // A `…Cong` whose function is gone has been orphaned, most
        // likely by a rename of the function alone: `decreasing` and
        // `rewrite` then stop using it without a word, so it fails here.
        let Some(f) = f else {
            if NOT_ABOUT_A_FUNCTION.iter().any(|(n, _)| *n == name) {
                exempt_seen += 1;
                continue;
            }
            total += 1;
            failures.push(format!(
                "{name}: no function `{base}` (or `Std.{base}`) found for it; was the \
                 function renamed without its `{DECREASING_SUFFIX}` lemmas?"
            ));
            continue;
        };
        // `decreasing` looks a lemma up only for a call that has a
        // function argument containing the recursive call. A
        // function with no function parameter can't have one, so
        // lemmas named after such a function (`Int.addCong`,
        // `Int.mulCong`: congruence of equal arguments, not `FCong`)
        // aren't candidates and aren't in `FCong`'s shape. Every
        // other `…Cong` a function has is checked.
        let (ftel, _) = split_pis(g.def(f).ty(), None);
        if !ftel
            .iter()
            .any(|b| matches!(b.ty.strip_loc(), Term::Pi(..)))
        {
            continue;
        }
        total += 1;
        let why = match validate_cong(&g, f, DefId(i)) {
            Ok(Ok(_)) => None,
            Ok(Err(why)) => Some(why),
            Err(d) => Some(d.message.to_string()),
        };
        if let Some(why) = why {
            failures.push(format!("{name}: {why}"));
        }
    }
    if exempt_seen != NOT_ABOUT_A_FUNCTION.len() {
        failures.push(format!(
            "NOT_ABOUT_A_FUNCTION lists {} lemmas but only {exempt_seen} are in the \
             library and orphaned; remove the stale entries",
            NOT_ABOUT_A_FUNCTION.len()
        ));
    }
    (total, failures)
}

/// `…Cong` lemmas that have no function by the lemma's base name, on
/// purpose, each with its reason. [`std_congruence_failures`] skips exactly
/// these; any other `…Cong` without its function fails.
const NOT_ABOUT_A_FUNCTION: [(&str, &str); 5] = [
    (
        "Nat.leAddCong",
        "monotonicity of `+` under `≤`; there is no `Nat.leAdd`",
    ),
    (
        "Nat.ltAddCong",
        "monotonicity of `+` under `<`; there is no `Nat.ltAdd`",
    ),
    (
        "List.leHeadCong",
        "congruence of the predicate `List.LeHead` (a data type) in its function argument",
    ),
    (
        "List.sortedCong",
        "congruence of the predicate `List.Sorted` (a data type) in its function argument",
    ),
    (
        "List.numberWithCong",
        "congruence of the predicate `List.NumberWith` (a data type) in its function argument",
    ),
];
