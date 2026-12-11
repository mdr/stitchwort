//! Where two versions of a declaration first differ outside proof positions
//! (SW-2728): the walk behind the trial's "it would change what `f` means"
//! when a definition's term changed under the proofs-only promise.
//!
//! It compares the same parts, in the same order, as `hash.rs`'s
//! [`Mode::Proofless`](stitchwort_core::hash), so a difference it finds is
//! exactly a difference the proofless hash covers. It skips the parts that
//! hash leaves out: a call of a definition whose result is a proof,
//! `Quot.ind` and `Quot.sound`, an argument at a parameter or a field whose
//! type is a proposition, `J`'s proof, and `Quot.lift`'s respects-proof.
//! Locals' names and source locations are ignored, as they are hashed
//! without them; bound variables are printed as the old declaration named
//! them. The old terms keep the old environment's ids, which an edit that
//! adds or removes a declaration shifts: they're translated to the
//! re-checked environment's ids by full name first. A name with no
//! declaration now is the difference's place. A helper the elaborator
//! lifted (a `match`'s) isn't read by its name, which an edit can give
//! another helper: it is the helper now with the same terms, or else its
//! old body (SW-5263).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::erase::proof_positions;
use stitchwort_core::pretty;
use stitchwort_core::term::{Branch, Icit, Name, NumArm, QuotForm, Sort, Term};
use stitchwort_core::value::{proof_field, proof_param};
use stitchwort_core::{DataId, DefId, Ev, Limits};
use stitchwort_elab::shown::cut_to;

/// The longest each side of a difference is shown.
const SHOWN: usize = 80;

/// The full names of the definitions and data types an old declaration's
/// terms mention, by their ids then.
#[derive(Clone, Default)]
pub(crate) struct RefNames {
    defs: BTreeMap<usize, String>,
    datas: BTreeMap<usize, String>,
    /// The bodies, by old id, of the lifted helpers (a `match`'s) the
    /// declaration reaches, through other helpers too. A helper's name
    /// doesn't say which helper it is across an edit (a rewrite lifts
    /// others, and renumbers them), so [`translate`] always reads one as
    /// its old body, never by name. `None` if it had no body.
    helpers: BTreeMap<usize, Option<Rc<Term>>>,
    /// The helpers that reach themselves through helpers: reading them as
    /// their bodies wouldn't end.
    cyclic: BTreeSet<usize>,
}

/// A definition's type and body as they were before an edit, whether its
/// result is a proof (which the proofless hash leaves its body out of), and
/// the names its ids had then. Kept because the trial's rewind forgets the
/// old declarations, and the re-check can give the same names new ids.
#[derive(Clone)]
pub(crate) struct DeclTerms {
    pub(crate) ty: Rc<Term>,
    pub(crate) body: Option<Rc<Term>>,
    pub(crate) proof_result: bool,
    pub(crate) names: RefNames,
}

/// A data type as it was before an edit: its shape (everything but its
/// terms), the terms in a fixed order (parameter, index, constructor field
/// and result types), and the names their ids had then.
#[derive(Clone)]
pub(crate) struct DataTerms {
    shape: String,
    terms: Vec<Rc<Term>>,
    names: RefNames,
}

/// A data type's terms in the order [`DataTerms`] keeps them.
fn data_terms<'a>(g: &'a Ev<'a>, id: DataId) -> Vec<&'a Term> {
    let data = g.env.data(id);
    data.params()
        .iter()
        .chain(data.indices())
        .map(|(_, ty)| ty)
        .chain(
            data.ctors()
                .iter()
                .flat_map(|c| c.fields.iter().map(|(_, ty)| ty).chain(c.result.iter())),
        )
        .collect()
}

impl DataTerms {
    pub(crate) fn of(g: &Ev, id: DataId) -> Self {
        let terms = data_terms(g, id);
        DataTerms {
            shape: data_shape(g, id),
            names: ref_names_of(g, terms.iter().copied()),
            terms: terms.into_iter().map(|t| Rc::new(t.clone())).collect(),
        }
    }
}

/// What a data type's hash covers besides its terms: names, counts, flags.
fn data_shape(g: &Ev, id: DataId) -> String {
    let data = g.env.data(id);
    let mut out = format!(
        "{} {:?} {} {:?} {} {} {}",
        data.path(),
        data.sort(),
        data.record(),
        data.auto_params(),
        data.no_eta(),
        data.params().len(),
        data.indices().len(),
    );
    for ctor in data.ctors() {
        out.push_str(&format!(
            "|{} {:?} {:?} {} {}",
            ctor.name,
            ctor.fields.iter().map(|(n, _)| n).collect::<Vec<_>>(),
            ctor.implicit,
            ctor.braced,
            ctor.result.len(),
        ));
    }
    out
}

/// Whether data type `id` is the one `old` was, up to its terms: the same
/// shape and the same terms outside proof positions (with the ids of what
/// they mention read by name). Its hash may then have moved only because
/// something it mentions did, which is compared as a declaration of its own.
pub(crate) fn same_data(g: &Ev, old: &DataTerms, id: DataId, ids: &NewIds) -> bool {
    if old.shape != data_shape(g, id) {
        return false;
    }
    let new = data_terms(g, id);
    new.len() == old.terms.len()
        && old.terms.iter().zip(new).all(|(old_term, new_term)| {
            translate(g, old_term, &old.names, ids, &mut Vec::new())
                .is_ok_and(|t| compare(g, &t, new_term).is_none())
        })
}

/// The full names of every definition and data type an old declaration's
/// terms mention, and the bodies of the lifted helpers (`lifted`, the
/// elaborator's record of them) it reaches. Constructors are (data type,
/// index), so a data type's name is enough.
pub(crate) fn ref_names(
    g: &Ev,
    lifted: &BTreeSet<usize>,
    ty: &Term,
    body: Option<&Term>,
) -> RefNames {
    let mut names = ref_names_of(g, std::iter::once(ty).chain(body));
    // The helpers' own mentions are named too, to a fixpoint.
    loop {
        let new: Vec<(usize, Option<Rc<Term>>)> = (names.defs.keys())
            .filter(|id| lifted.contains(id) && !names.helpers.contains_key(id))
            .map(|id| (*id, g.env.defs().get(*id).and_then(|d| d.body().cloned())))
            .collect();
        if new.is_empty() {
            break;
        }
        for (id, body) in new {
            if let Some(body) = &body {
                let inner = ref_names_of(g, std::iter::once(body.as_ref()));
                for (k, v) in inner.defs {
                    names.defs.entry(k).or_insert(v);
                }
                for (k, v) in inner.datas {
                    names.datas.entry(k).or_insert(v);
                }
            }
            names.helpers.insert(id, body);
        }
    }
    names.cyclic = cyclic_helpers(&names.helpers);
    names
}

/// The helpers among `helpers` that reach themselves through others of
/// them.
fn cyclic_helpers(helpers: &BTreeMap<usize, Option<Rc<Term>>>) -> BTreeSet<usize> {
    let calls = |id: usize| -> BTreeSet<usize> {
        helpers
            .get(&id)
            .cloned()
            .flatten()
            .map_or_else(BTreeSet::new, |body| {
                (body.subterms())
                    .filter_map(|(t, _)| match t {
                        Term::Def(d) if helpers.contains_key(&d.0) => Some(d.0),
                        _ => None,
                    })
                    .collect()
            })
    };
    helpers
        .keys()
        .copied()
        .filter(|&start| {
            let mut seen = BTreeSet::new();
            let mut todo: Vec<usize> = calls(start).into_iter().collect();
            while let Some(id) = todo.pop() {
                if id == start {
                    return true;
                }
                if seen.insert(id) {
                    todo.extend(calls(id));
                }
            }
            false
        })
        .collect()
}

/// [`ref_names`] for any terms.
fn ref_names_of<'t>(g: &Ev, terms: impl IntoIterator<Item = &'t Term>) -> RefNames {
    let mut names = RefNames::default();
    for term in terms {
        for (term, _) in term.subterms() {
            match term {
                Term::Def(id) => {
                    names.defs.entry(id.0).or_insert_with(|| {
                        g.env
                            .defs()
                            .get(id.0)
                            .map(|def| def.path().to_string())
                            .unwrap_or_else(|| format!("#{}", id.0))
                    });
                }
                Term::Data(id, _)
                | Term::Ctor(id, _, _)
                | Term::Case(_, id, _)
                | Term::Proj(id, _, _) => {
                    names.datas.entry(id.0).or_insert_with(|| {
                        g.env
                            .datas()
                            .get(id.0)
                            .map(|data| data.path().to_string())
                            .unwrap_or_else(|| format!("#{}", id.0))
                    });
                }
                _ => {}
            }
        }
    }
    names
}

/// The ids the re-checked environment gives declarations, by full name,
/// and the helpers it lifted.
#[derive(Default)]
pub(crate) struct NewIds {
    defs: BTreeMap<String, usize>,
    datas: BTreeMap<String, usize>,
    /// The lifted helpers by the name of what they're under (`f` for
    /// `f.%match2`): where an old helper's counterpart is looked for.
    lifted_under: BTreeMap<String, Vec<usize>>,
    /// Each old helper's counterpart now, once looked for: a helper with
    /// the same terms, whatever its name (see [`same_helper`]).
    counterparts: RefCell<BTreeMap<usize, Option<usize>>>,
}

impl NewIds {
    pub(crate) fn of(g: &Ev, lifted: BTreeSet<usize>) -> Self {
        let mut lifted_under: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for &id in &lifted {
            if let Some(def) = g.env.defs().get(id) {
                lifted_under
                    .entry(parent(def.path()).to_string())
                    .or_default()
                    .push(id);
            }
        }
        NewIds {
            lifted_under,
            counterparts: RefCell::default(),
            defs: g
                .env
                .defs()
                .iter()
                .enumerate()
                .map(|(i, def)| (def.path().to_string(), i))
                .collect(),
            datas: g
                .env
                .datas()
                .iter()
                .enumerate()
                .map(|(i, data)| (data.path().to_string(), i))
                .collect(),
        }
    }
}

/// The first place two terms differ outside proof positions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Difference {
    /// Where, in short: `body` or `type`, then the path into it
    /// (`body, argument 2 of the call to List.map`).
    pub at: String,
    /// The old part there, as printed, cut to about [`SHOWN`] characters.
    pub old: String,
    /// The new part there.
    pub new: String,
}

/// The first difference in a declaration's type, or failing that its body.
/// `None` if they agree outside proof positions.
///
/// The old terms have the old environment's ids; they're translated to the
/// re-checked environment's ids by full name first, since an edit that adds
/// or removes a declaration shifts the ids after it. If a name has no
/// counterpart now, the difference is at its first mention.
pub(crate) fn declaration(
    g: &Ev,
    old: &DeclTerms,
    old_body: Option<&Term>,
    new_ty: &Term,
    new_body: Option<&Term>,
    ids: &NewIds,
) -> Option<Difference> {
    let old_ty = match translate(g, &old.ty, &old.names, ids, &mut Vec::new()) {
        Ok(term) => term,
        Err(TranslateError::Missing { name, path }) => {
            return Some(missing_difference("type", name, path));
        }
        Err(TranslateError::TooDeep | TranslateError::Cycle) => return None,
    };
    if let Some(found) = compare(g, &old_ty, new_ty) {
        return Some(found.difference(g, "type"));
    }
    match (old_body, new_body) {
        (Some(old_body), Some(new_body)) => {
            let old_body = match translate(g, old_body, &old.names, ids, &mut Vec::new()) {
                Ok(term) => term,
                Err(TranslateError::Missing { name, path }) => {
                    return Some(missing_difference("body", name, path));
                }
                Err(TranslateError::TooDeep | TranslateError::Cycle) => return None,
            };
            compare(g, &old_body, new_body).map(|found| found.difference(g, "body"))
        }
        (None, None) => None,
        _ => {
            let old = match old_body {
                Some(term) => match translate(g, term, &old.names, ids, &mut Vec::new()) {
                    Ok(term) => show(g, &[], &term),
                    Err(TranslateError::Missing { name, path }) => {
                        return Some(missing_difference("body", name, path));
                    }
                    Err(TranslateError::TooDeep | TranslateError::Cycle) => return None,
                },
                None => "(no body)".to_string(),
            };
            Some(Difference {
                at: "body".to_string(),
                old,
                new: new_body.map_or_else(|| "(no body)".to_string(), |t| show(g, &[], t)),
            })
        }
    }
}

/// What [`convertible`] found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Verdict {
    Convertible,
    NotConvertible,
    /// The comparison ran out of steps (or was cancelled) before it could
    /// tell: not the same as a term that isn't convertible (SW-5219).
    RanOut,
}

/// Whether a declaration is the old one up to conversion
/// (`Promise::Convertible`): its type the same term outside proof
/// positions, and, unless its result is a proof, its old and new bodies
/// convertible in the re-checked environment, the check `theorem _: old =
/// new := byComputing` makes. The old terms' ids are read by name, so an
/// old name with no declaration now is "not convertible", and a conversion
/// that runs out of steps is [`Verdict::RanOut`]. A lifted helper is never read by name: it
/// is the helper now with the same terms, or else its old body
/// ([`same_helper`]), and one that reaches itself through helpers gives up.
///
/// A recursive declaration's old body mentions itself, and that mention
/// is read as the new declaration, so this checks `B_old[f_new] ≡
/// B_new[f_new]`: that the new definition is a fixpoint of the old body.
/// That makes the two equal because recursion terminates (the fixpoint is
/// unique), not by conversion alone, which would need the old definition
/// as a constant of its own (SW-5248 review, F5).
pub(crate) fn convertible(
    g: &Ev,
    old: &DeclTerms,
    new_ty: &Term,
    new_body: Option<&Term>,
    new_proof_result: bool,
    ids: &NewIds,
    limits: Limits,
) -> Verdict {
    use Verdict::{Convertible, NotConvertible, RanOut};
    let Ok(old_ty) = translate(g, &old.ty, &old.names, ids, &mut Vec::new()) else {
        return NotConvertible;
    };
    if compare(g, &old_ty, new_ty).is_some() {
        return NotConvertible;
    }
    if old.proof_result && new_proof_result {
        return Convertible;
    }
    match (old.body.as_deref(), new_body) {
        (None, None) => Convertible,
        (Some(old_body), Some(new_body)) => {
            let Ok(old_body) = translate(g, old_body, &old.names, ids, &mut Vec::new()) else {
                return NotConvertible;
            };
            // The same term outside proofs is convertible (rule I), and is
            // what a declaration that only uses an edited one has: its hash
            // moved with the edited one's. Evaluating such a body could run
            // a whole computation (`answer := solve input`, SW-5203).
            if compare(g, &old_body, new_body).is_none() {
                return Convertible;
            }
            // Glued, as the kernel checks a body, so a call is compared by
            // its arguments before its unfolding is computed; and within
            // the check's limits, so a comparison that would run a long
            // computation runs out instead (SW-5203).
            let _op = g.machine.budget.operation(limits);
            let was = g.machine.glue.replace(true);
            // A body's case tree runs only inside its own definition: on
            // a variable it gets stuck, which the machine treats as a bug.
            // The old body isn't a definition any more, so a body that has
            // a case is compared by its tree below.
            let same = !has_case(&old_body) && !has_case(new_body) && {
                let values = stitchwort_core::value::eval(g, &[], &old_body)
                    .and_then(|a| stitchwort_core::value::eval(g, &[], new_body).map(|b| (a, b)));
                values
                    .and_then(|(a, b)| stitchwort_core::value::conv(g, 0, &a, &b))
                    .unwrap_or(false)
            };
            // Two bodies with different case trees can still be the same
            // function (a `match` and `Option.map`, a `match` helper and a
            // lambda's): their trees are walked side by side, a leaf that
            // calls a definition opened to its own tree (SW-5248).
            let same = same || {
                let k = old_body.count_lams();
                k == new_body.count_lams()
                    && stitchwort_core::value::conv_open_bodies(
                        g,
                        k,
                        &Rc::new(old_body),
                        &Rc::new(new_body.clone()),
                    )
                    .unwrap_or(false)
            };
            g.machine.glue.set(was);
            if same {
                Convertible
            } else if g.machine.budget.exhausted().is_some() {
                RanOut
            } else {
                NotConvertible
            }
        }
        _ => NotConvertible,
    }
}

/// Whether `term` has a `case` anywhere in it.
fn has_case(term: &Term) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if matches!(term, Term::Case(..) | Term::NumCase(..)) {
            return true;
        }
        term.for_each_child(|child, _| pending.push(child));
    }
    false
}

/// A difference where an old name has no declaration now.
fn missing_difference(prefix: &str, name: String, path: Vec<String>) -> Difference {
    let at = if path.is_empty() {
        prefix.to_string()
    } else {
        format!("{prefix}, {}", path.join(", "))
    };
    Difference {
        at,
        old: name,
        new: "(not in the edited project)".to_string(),
    }
}

enum TranslateError {
    Missing {
        name: String,
        path: Vec<String>,
    },
    TooDeep,
    /// A lifted helper that reaches itself through helpers, which can't be
    /// read as its body.
    Cycle,
}

/// `id` in the re-checked environment, by the full name it had.
fn translate_def(
    names: &RefNames,
    ids: &NewIds,
    id: DefId,
    path: &[String],
) -> Result<DefId, TranslateError> {
    let name = names
        .defs
        .get(&id.0)
        .cloned()
        .unwrap_or_else(|| format!("#{}", id.0));
    match ids.defs.get(&name) {
        Some(&id) => Ok(DefId(id)),
        None => Err(TranslateError::Missing {
            name,
            path: path.to_vec(),
        }),
    }
}

/// [`translate_def`] for a data type.
fn translate_data(
    names: &RefNames,
    ids: &NewIds,
    id: DataId,
    path: &[String],
) -> Result<DataId, TranslateError> {
    let name = names
        .datas
        .get(&id.0)
        .cloned()
        .unwrap_or_else(|| format!("#{}", id.0));
    match ids.datas.get(&name) {
        Some(&id) => Ok(DataId(id)),
        None => Err(TranslateError::Missing {
            name,
            path: path.to_vec(),
        }),
    }
}

/// What `name` is under: `f` for `f.%match2`.
fn parent(name: &str) -> &str {
    name.rfind('.').map_or("", |i| &name[..i])
}

/// The helper now that has the terms old helper `id` had (`body`, read
/// with the re-checked ids), if there is one. A helper is never matched by
/// its name alone, which an edit can give another helper: only a helper
/// whose body is the same term outside proofs is the same function (delta
/// both ways), so the old one can be read as it. Otherwise [`translate`]
/// reads the old helper as its body. Only the helpers under the same name
/// as the old one are tried, which keeps the search short.
fn same_helper(
    g: &Ev,
    id: DefId,
    body: &Term,
    names: &RefNames,
    ids: &NewIds,
) -> Result<Option<usize>, TranslateError> {
    if let Some(found) = ids.counterparts.borrow().get(&id.0) {
        return Ok(*found);
    }
    let name = names.defs.get(&id.0).map_or("", String::as_str);
    let old = translate(g, body, names, ids, &mut Vec::new())?;
    let found = (ids.lifted_under.get(parent(name)).into_iter().flatten()).find(|&&now| {
        g.env
            .defs()
            .get(now)
            .and_then(|def| def.body())
            .is_some_and(|new| compare(g, &old, new).is_none())
    });
    let found = found.copied();
    ids.counterparts.borrow_mut().insert(id.0, found);
    Ok(found)
}

/// The old term with the re-checked environment's ids. Its source locations
/// are dropped, as the hash ignores them.
fn translate(
    g: &Ev,
    term: &Term,
    names: &RefNames,
    ids: &NewIds,
    path: &mut Vec<String>,
) -> Result<Term, TranslateError> {
    if g.machine.budget.stack_exhausted() {
        return Err(TranslateError::TooDeep);
    }
    let term = term.strip_loc();
    Ok(match term {
        Term::Loc(_, inner) => translate(g, inner, names, ids, path)?,
        Term::Var(i) => Term::Var(*i),
        Term::Def(id) => match names.helpers.get(&id.0) {
            Some(_) if names.cyclic.contains(&id.0) => return Err(TranslateError::Cycle),
            Some(Some(body)) => match same_helper(g, *id, body, names, ids)? {
                Some(now) => Term::Def(DefId(now)),
                None => translate(g, body, names, ids, path)?,
            },
            Some(None) => {
                return Err(TranslateError::Missing {
                    name: names.defs.get(&id.0).cloned().unwrap_or_default(),
                    path: path.to_vec(),
                });
            }
            None => Term::Def(translate_def(names, ids, *id, path)?),
        },
        Term::Data(d, args) => {
            let d = translate_data(names, ids, *d, path)?;
            let name = data_name(g, d);
            let mut out = Vec::with_capacity(args.len());
            for (k, arg) in args.iter().enumerate() {
                path.push(format!("argument {} of {}", k + 1, name));
                out.push(Rc::new(translate(g, arg, names, ids, path)?));
                path.pop();
            }
            Term::Data(d, out)
        }
        Term::Ctor(d, c, fields) => {
            let d = translate_data(names, ids, *d, path)?;
            let name = ctor_name(g, d, *c);
            let mut out = Vec::with_capacity(fields.len());
            for (i, field) in fields.iter().enumerate() {
                path.push(format!("field {} of {}", i + 1, name));
                out.push(Rc::new(translate(g, field, names, ids, path)?));
                path.pop();
            }
            Term::Ctor(d, *c, out)
        }
        Term::Nat(n) => Term::Nat(n.clone()),
        Term::Chars(chars) => Term::Chars(chars.clone()),
        Term::Sort(sort) => Term::Sort(*sort),
        Term::Pi(name, icit, a, b, _) => {
            path.push("the domain of the function type".to_string());
            let a = translate(g, a, names, ids, path)?;
            path.pop();
            path.push("under the binder, the body of the function type".to_string());
            let b = translate(g, b, names, ids, path)?;
            path.pop();
            Term::Pi(
                name.clone(),
                *icit,
                Rc::new(a),
                Rc::new(b),
                ProofMark::Unknown,
            )
        }
        Term::Lam(name, icit, body, _) => {
            path.push("under the binder, the body".to_string());
            let body = translate(g, body, names, ids, path)?;
            path.pop();
            Term::Lam(name.clone(), *icit, Rc::new(body), ProofMark::Unknown)
        }
        Term::App(..) => {
            let (head, args) = full_spine(term);
            let mut out = translate(g, head, names, ids, path)?;
            let name = call_name(g, &out);
            for (k, (arg, icit)) in args.into_iter().enumerate() {
                path.push(format!("argument {} of the call to {name}", k + 1));
                let arg = translate(g, arg, names, ids, path)?;
                path.pop();
                out = Term::App(Rc::new(out), Rc::new(arg), icit);
            }
            out
        }
        Term::Ann(a, b) => {
            path.push("the term".to_string());
            let a = translate(g, a, names, ids, path)?;
            path.pop();
            path.push("its type annotation".to_string());
            let b = translate(g, b, names, ids, path)?;
            path.pop();
            Term::Ann(Rc::new(a), Rc::new(b))
        }
        Term::Let(name, a, v, b, erased, _) => {
            path.push("the type of the let".to_string());
            let a = translate(g, a, names, ids, path)?;
            path.pop();
            path.push("the value of the let".to_string());
            let v = translate(g, v, names, ids, path)?;
            path.pop();
            path.push("under the binder, the body of the let".to_string());
            let b = translate(g, b, names, ids, path)?;
            path.pop();
            Term::Let(
                name.clone(),
                Rc::new(a),
                Rc::new(v),
                Rc::new(b),
                *erased,
                ProofMark::Unknown,
            )
        }
        Term::Case(ix, d, branches) => {
            let d = translate_data(names, ids, *d, path)?;
            let mut out = Vec::with_capacity(branches.len());
            for (i, branch) in branches.iter().enumerate() {
                let body = match &branch.body {
                    Some(body) => {
                        let segment = format!("in the branch for {}", ctor_name(g, d, i));
                        path.push(segment);
                        let body = translate(g, body, names, ids, path)?;
                        path.pop();
                        Some(Rc::new(body))
                    }
                    None => None,
                };
                out.push(Branch {
                    names: branch.names.clone(),
                    body,
                });
            }
            Term::Case(*ix, d, out.into())
        }
        Term::NumCase(ix, arms, default) => {
            let mut out = Vec::with_capacity(arms.len());
            for arm in arms.iter() {
                path.push(format!("the arm for {}", arm.value));
                let body = translate(g, &arm.body, names, ids, path)?;
                path.pop();
                out.push(NumArm {
                    value: arm.value.clone(),
                    body: Rc::new(body),
                });
            }
            path.push("the default".to_string());
            let default = translate(g, default, names, ids, path)?;
            path.pop();
            Term::NumCase(*ix, out.into(), Rc::new(default))
        }
        Term::Eq(ty, a, b) => {
            let ty = match ty {
                Some(ty) => {
                    path.push("the type of the equality".to_string());
                    let ty = translate(g, ty, names, ids, path)?;
                    path.pop();
                    Some(Rc::new(ty))
                }
                None => None,
            };
            path.push("the left side".to_string());
            let a = translate(g, a, names, ids, path)?;
            path.pop();
            path.push("the right side".to_string());
            let b = translate(g, b, names, ids, path)?;
            path.pop();
            Term::Eq(ty, Rc::new(a), Rc::new(b))
        }
        Term::Refl => Term::Refl,
        Term::J(motive, base, proof, _) => {
            path.push("the motive of J".to_string());
            let motive = translate(g, motive, names, ids, path)?;
            path.pop();
            path.push("the base of J".to_string());
            let base = translate(g, base, names, ids, path)?;
            path.pop();
            path.push("the proof of J".to_string());
            let proof = translate(g, proof, names, ids, path)?;
            path.pop();
            Term::J(
                Rc::new(motive),
                Rc::new(base),
                Rc::new(proof),
                ProofMark::Unknown,
            )
        }
        Term::Proj(d, i, t) => {
            let d = translate_data(names, ids, *d, path)?;
            path.push("the projected value".to_string());
            let t = translate(g, t, names, ids, path)?;
            path.pop();
            Term::Proj(d, *i, Rc::new(t))
        }
        Term::Quot(form, args, erased, _) => {
            let name = quot_name(*form);
            let mut out = Vec::with_capacity(args.len());
            for (k, arg) in args.iter().enumerate() {
                path.push(format!("argument {} of {}", k + 1, name));
                out.push(Rc::new(translate(g, arg, names, ids, path)?));
                path.pop();
            }
            Term::Quot(*form, out, *erased, ProofMark::Unknown)
        }
        Term::Meta(i) => Term::Meta(*i),
    })
}

fn compare<'t>(g: &Ev, old: &'t Term, new: &'t Term) -> Option<Found<'t>> {
    walk(g, old, new, &mut Vec::new(), &mut Vec::new())
}

/// A differing pair, with where it is and the binders in scope there.
struct Found<'t> {
    old: &'t Term,
    new: &'t Term,
    names: Vec<Name>,
    path: Vec<String>,
}

impl<'t> Found<'t> {
    fn here(old: &'t Term, new: &'t Term, names: &[Name], path: &[String]) -> Self {
        Found {
            old,
            new,
            names: names.to_vec(),
            path: path.to_vec(),
        }
    }

    fn difference(self, g: &Ev, prefix: &str) -> Difference {
        let at = if self.path.is_empty() {
            prefix.to_string()
        } else {
            format!("{prefix}, {}", self.path.join(", "))
        };
        Difference {
            at,
            old: show(g, &self.names, self.old),
            new: show(g, &self.names, self.new),
        }
    }
}

/// [`walk`] one step in, with `segment` added to the path.
fn step<'t>(
    g: &Ev,
    old: &'t Term,
    new: &'t Term,
    names: &mut Vec<Name>,
    path: &mut Vec<String>,
    segment: String,
) -> Option<Found<'t>> {
    path.push(segment);
    let found = walk(g, old, new, names, path);
    path.pop();
    found
}

/// [`step`] under a binder, whose name is the old declaration's (names
/// aren't hashed).
fn under<'t>(
    g: &Ev,
    old: &'t Term,
    new: &'t Term,
    names: &mut Vec<Name>,
    path: &mut Vec<String>,
    binder: &Name,
    segment: String,
) -> Option<Found<'t>> {
    names.push(binder.clone());
    let found = step(g, old, new, names, path, segment);
    names.pop();
    found
}

/// The first difference between `old` and `new`, in the order the proofless
/// hash walks them.
fn walk<'t>(
    g: &Ev,
    old: &'t Term,
    new: &'t Term,
    names: &mut Vec<Name>,
    path: &mut Vec<String>,
) -> Option<Found<'t>> {
    if g.machine.budget.stack_exhausted() {
        return None;
    }
    let old = old.strip_loc();
    let new = new.strip_loc();
    // The hash writes a proof as one marker before looking at any of it.
    let (old_proof, new_proof) = (is_proof(g, old), is_proof(g, new));
    if old_proof || new_proof {
        return (old_proof != new_proof).then(|| Found::here(old, new, names, path));
    }
    match (old, new) {
        (Term::Var(i), Term::Var(j)) => (i != j).then(|| Found::here(old, new, names, path)),
        (Term::Def(i), Term::Def(j)) => (i != j).then(|| Found::here(old, new, names, path)),
        (Term::Data(d, xs), Term::Data(e, ys)) if d == e && xs.len() == ys.len() => {
            let name = data_name(g, *d);
            for (k, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
                let old_marker = proof_param(g, *d, k) || is_proof(g, x);
                let new_marker = proof_param(g, *d, k) || is_proof(g, y);
                if old_marker && new_marker {
                    continue;
                }
                let segment = format!("argument {} of {}", k + 1, name);
                if let Some(found) = step(g, x, y, names, path, segment) {
                    return Some(found);
                }
            }
            None
        }
        (Term::Ctor(d, c, xs), Term::Ctor(e, k, ys))
            if d == e && c == k && xs.len() == ys.len() =>
        {
            let name = ctor_name(g, *d, *c);
            for (i, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
                let old_marker = proof_field(g, *d, *c, i) || is_proof(g, x);
                let new_marker = proof_field(g, *d, *c, i) || is_proof(g, y);
                if old_marker && new_marker {
                    continue;
                }
                let segment = format!("field {} of {}", i + 1, name);
                if let Some(found) = step(g, x, y, names, path, segment) {
                    return Some(found);
                }
            }
            None
        }
        (Term::Nat(i), Term::Nat(j)) => (i != j).then(|| Found::here(old, new, names, path)),
        (Term::Chars(i), Term::Chars(j)) => {
            (i.as_slice() != j.as_slice()).then(|| Found::here(old, new, names, path))
        }
        (Term::Sort(i), Term::Sort(j)) => (i != j).then(|| Found::here(old, new, names, path)),
        (Term::Pi(x, i, a, b, _), Term::Pi(_, j, c, d, _)) if i == j => {
            let segment = "the domain of the function type".to_string();
            if let Some(found) = step(g, a, c, names, path, segment) {
                return Some(found);
            }
            under(
                g,
                b,
                d,
                names,
                path,
                x,
                "under the binder, the body of the function type".to_string(),
            )
        }
        (Term::Lam(x, i, b, _), Term::Lam(_, j, d, _)) if i == j => under(
            g,
            b,
            d,
            names,
            path,
            x,
            "under the binder, the body".to_string(),
        ),
        (Term::App(..), Term::App(..)) => {
            let name = call_name(g, old);
            let (old_head, old_args) = full_spine(old);
            let (new_head, new_args) = full_spine(new);
            let segment = format!("the head of the call to {name}");
            if let Some(found) = step(g, old_head, new_head, names, path, segment) {
                return Some(found);
            }
            if old_args.len() != new_args.len() {
                return Some(Found::here(old, new, names, path));
            }
            for (k, ((x, xi), (y, yi))) in old_args.iter().zip(&new_args).enumerate() {
                if xi != yi {
                    return Some(Found::here(old, new, names, path));
                }
                let old_marker = proof_parameter(g, old_head, k + 1) || is_proof(g, x);
                let new_marker = proof_parameter(g, new_head, k + 1) || is_proof(g, y);
                if old_marker && new_marker {
                    continue;
                }
                let segment = format!("argument {} of the call to {name}", k + 1);
                if let Some(found) = step(g, x, y, names, path, segment) {
                    return Some(found);
                }
            }
            None
        }
        (Term::Ann(a, b), Term::Ann(c, d)) => {
            if let Some(found) = step(g, a, c, names, path, "the term".to_string()) {
                return Some(found);
            }
            step(g, b, d, names, path, "its type annotation".to_string())
        }
        (Term::Let(x, a, v, b, _, _), Term::Let(_, c, w, d, _, _)) => {
            if let Some(found) = step(g, a, c, names, path, "the type of the let".to_string()) {
                return Some(found);
            }
            if let Some(found) = step(g, v, w, names, path, "the value of the let".to_string()) {
                return Some(found);
            }
            under(
                g,
                b,
                d,
                names,
                path,
                x,
                "under the binder, the body of the let".to_string(),
            )
        }
        (Term::Case(ix, d, xs), Term::Case(iy, e, ys))
            if ix == iy && d == e && xs.len() == ys.len() =>
        {
            for (i, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
                if x.names.len() != y.names.len() {
                    return Some(Found::here(old, new, names, path));
                }
                match (&x.body, &y.body) {
                    (None, None) => {}
                    (Some(s), Some(t)) => {
                        let segment = format!("in the branch for {}", ctor_name(g, *d, i));
                        names.extend(x.names.iter().cloned());
                        path.push(segment);
                        let found = walk(g, s, t, names, path);
                        path.pop();
                        names.truncate(names.len() - x.names.len());
                        if found.is_some() {
                            return found;
                        }
                    }
                    _ => return Some(Found::here(old, new, names, path)),
                }
            }
            None
        }
        (Term::NumCase(ix, xs, s), Term::NumCase(iy, ys, t))
            if ix == iy && xs.len() == ys.len() =>
        {
            for (x, y) in xs.iter().zip(ys.iter()) {
                if x.value != y.value {
                    return Some(Found::here(old, new, names, path));
                }
                let segment = format!("the arm for {}", x.value);
                if let Some(found) = step(g, &x.body, &y.body, names, path, segment) {
                    return Some(found);
                }
            }
            step(g, s, t, names, path, "the default".to_string())
        }
        (Term::Eq(ta, a, b), Term::Eq(tc, c, d)) => {
            match (ta, tc) {
                (Some(x), Some(y)) => {
                    if let Some(found) =
                        step(g, x, y, names, path, "the type of the equality".to_string())
                    {
                        return Some(found);
                    }
                }
                (None, None) => {}
                _ => return Some(Found::here(old, new, names, path)),
            }
            if let Some(found) = step(g, a, c, names, path, "the left side".to_string()) {
                return Some(found);
            }
            step(g, b, d, names, path, "the right side".to_string())
        }
        (Term::Refl, Term::Refl) => None,
        (Term::J(m, b, p, old_mark), Term::J(n, c, q, new_mark)) => {
            if let Some(found) = step(g, m, n, names, path, "the motive of J".to_string()) {
                return Some(found);
            }
            if let Some(found) = step(g, b, c, names, path, "the base of J".to_string()) {
                return Some(found);
            }
            // The proofless hash keeps a cast's ends, the equation
            // annotating its proof, under rule K's guard (SW-4786), so
            // compare them exactly when it does.
            match (cast_equation(p, *old_mark), cast_equation(q, *new_mark)) {
                (Some(old_eq), Some(new_eq)) => step(
                    g,
                    old_eq,
                    new_eq,
                    names,
                    path,
                    "the equation of the cast".to_string(),
                ),
                (None, None) => None,
                _ => Some(Found::here(p, q, names, path)),
            }
        }
        (Term::Proj(d, i, x), Term::Proj(e, j, y)) if d == e && i == j => {
            step(g, x, y, names, path, "the projected value".to_string())
        }
        (Term::Quot(f, xs, _, _), Term::Quot(h, ys, _, _)) if f == h && xs.len() == ys.len() => {
            for (k, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
                if *f == QuotForm::Lift && k == 4 {
                    continue;
                }
                let old_marker = is_proof(g, x);
                let new_marker = is_proof(g, y);
                if old_marker && new_marker {
                    continue;
                }
                let segment = format!("argument {} of {}", k + 1, quot_name(*f));
                if let Some(found) = step(g, x, y, names, path, segment) {
                    return Some(found);
                }
            }
            None
        }
        (Term::Meta(i), Term::Meta(j)) => (i != j).then(|| Found::here(old, new, names, path)),
        _ => Some(Found::here(old, new, names, path)),
    }
}

/// The head of `term`'s spine of applications, and how many arguments it's
/// applied to (as `hash.rs` counts them).
fn spine_head(term: &Term) -> (&Term, usize) {
    let mut term = term.strip_loc();
    let mut args = 0;
    while let Term::App(f, _, _) = term {
        args += 1;
        term = f.strip_loc();
    }
    (term, args)
}

/// A call's head and all its arguments, left to right, each with how it's
/// applied (the order the proofless hash writes them in).
fn full_spine(term: &Term) -> (&Term, Vec<(&Term, Icit)>) {
    let mut args = Vec::new();
    let mut head = term.strip_loc();
    while let Term::App(f, a, icit) = head {
        args.push((a.as_ref(), *icit));
        head = f.strip_loc();
    }
    args.reverse();
    (head, args)
}

/// The equation a cast into data carries, when the proofless hash keeps it:
/// exactly the term `hash.rs` hashes in place of the proof, under the same
/// mark guard. `None` when the hash writes the proof marker instead.
fn cast_equation(proof: &Term, mark: ProofMark) -> Option<&Term> {
    match (mark, Term::j_ends(proof), proof.strip_loc()) {
        (ProofMark::NotProof | ProofMark::Unknown, Some(_), Term::Ann(_, eq)) => Some(eq.as_ref()),
        _ => None,
    }
}

/// Whether `term` as a whole is a proof the proofless hash leaves out.
fn is_proof(g: &Ev, term: &Term) -> bool {
    match spine_head(term).0 {
        Term::Def(id) => proof_positions(g, *id).is_some_and(|p| p.result),
        Term::Quot(QuotForm::Ind | QuotForm::Sound, _, _, _) => true,
        _ => false,
    }
}

/// Whether argument `k` (from 1) of a call of `head` is at a proof
/// position: the type of its parameter is a proposition.
fn proof_parameter(g: &Ev, head: &Term, k: usize) -> bool {
    let Term::Def(id) = head else {
        return false;
    };
    proof_positions(g, *id).is_some_and(|p| k > 0 && p.params.get(k - 1).copied().unwrap_or(false))
}

fn data_name(g: &Ev, d: DataId) -> String {
    g.env
        .datas()
        .get(d.0)
        .map(|data| data.path().to_string())
        .unwrap_or_else(|| format!("#{}", d.0))
}

fn ctor_name(g: &Ev, d: DataId, c: usize) -> String {
    g.env
        .datas()
        .get(d.0)
        .and_then(|data| data.ctors().get(c))
        .map(|ctor| ctor.name.to_string())
        .unwrap_or_else(|| format!("#{}", c))
}

fn call_name(g: &Ev, term: &Term) -> String {
    match spine_head(term).0 {
        Term::Def(id) => g
            .env
            .defs()
            .get(id.0)
            .map(|def| def.path().to_string())
            .unwrap_or_else(|| format!("#{}", id.0)),
        Term::Data(id, _) => data_name(g, *id),
        Term::Ctor(id, c, _) => ctor_name(g, *id, *c),
        Term::Var(_) => "a variable".to_string(),
        head => show(g, &[], head),
    }
}

fn quot_name(form: QuotForm) -> &'static str {
    match form {
        QuotForm::Type => "Quot",
        QuotForm::Mk => "Quot.mk",
        QuotForm::Lift => "Quot.lift",
        QuotForm::Ind => "Quot.ind",
        QuotForm::Sound => "Quot.sound",
    }
}

/// `term` printed with `names` (the old declaration's), cut short.
fn show(g: &Ev, names: &[Name], term: &Term) -> String {
    cut_to(&pretty::term_for_message(g, names, term), SHOWN)
}

// The old terms across processes (SW-5348): a library edit is checked by a
// process that reads the edited library, and a process reads the library
// only once, so the old declarations' terms are written out by one reading
// the library as it was and read back by the other. Ids are only ever read
// through the names in [`RefNames`], so they travel as they are; source
// locations and proof marks are dropped, as [`translate`] drops them.

use serde_json::{Value, json};

fn wire_term(t: &Term) -> Value {
    // Depth: `t` is a term the checker already holds, which `translate` and the other
    // passes over old declarations walk to the same depth.
    let all = |ts: &[Rc<Term>]| ts.iter().map(|t| wire_term(t)).collect::<Vec<_>>();
    match t {
        Term::Loc(_, inner) => wire_term(inner),
        Term::Var(i) => json!(["v", i]),
        Term::Def(id) => json!(["d", id.0]),
        Term::Data(d, args) => json!(["D", d.0, all(args)]),
        Term::Ctor(d, c, args) => json!(["C", d.0, c, all(args)]),
        Term::Nat(n) => json!(["n", n.to_string()]),
        Term::Chars(c) => json!(["s", c.as_slice().iter().collect::<String>()]),
        Term::Sort(Sort::Prop) => json!(["S"]),
        Term::Sort(Sort::Type(i)) => json!(["S", i]),
        Term::Pi(n, icit, a, b, _) => {
            json!(["P", &**n, wire_icit(*icit), wire_term(a), wire_term(b)])
        }
        Term::Lam(n, icit, b, _) => json!(["L", &**n, wire_icit(*icit), wire_term(b)]),
        Term::App(f, a, icit) => json!(["A", wire_term(f), wire_term(a), wire_icit(*icit)]),
        Term::Ann(a, b) => json!(["N", wire_term(a), wire_term(b)]),
        Term::Let(n, a, v, b, erased, _) => {
            json!(["l", &**n, wire_term(a), wire_term(v), wire_term(b), erased])
        }
        Term::Case(ix, d, branches) => {
            let branches: Vec<Value> = branches
                .iter()
                .map(|b| {
                    let names: Vec<&str> = b.names.iter().map(|n| &**n).collect();
                    json!([names, b.body.as_ref().map(|b| wire_term(b))])
                })
                .collect();
            json!(["c", ix, d.0, branches])
        }
        Term::NumCase(ix, arms, default) => {
            let arms: Vec<Value> = arms
                .iter()
                .map(|a| json!([a.value.to_string(), wire_term(&a.body)]))
                .collect();
            json!(["m", ix, arms, wire_term(default)])
        }
        Term::Eq(ty, a, b) => json!([
            "E",
            ty.as_ref().map(|t| wire_term(t)),
            wire_term(a),
            wire_term(b)
        ]),
        Term::Refl => json!(["r"]),
        Term::J(m, b, p, _) => json!(["J", wire_term(m), wire_term(b), wire_term(p)]),
        Term::Proj(d, i, t) => json!(["p", d.0, i, wire_term(t)]),
        Term::Quot(form, args, flag, _) => json!(["q", format!("{form:?}"), all(args), flag]),
        Term::Meta(i) => json!(["M", i]),
    }
}

fn wire_icit(icit: Icit) -> u8 {
    match icit {
        Icit::Explicit => 0,
        Icit::Implicit => 1,
        Icit::Auto => 2,
    }
}

/// The term `wire_term` wrote, if `v` is one.
fn unwire_term(v: &Value) -> Option<Term> {
    // Depth: `v` was parsed by serde_json, which refuses nesting past 128 levels.
    let a = v.as_array()?;
    let uint = |i: usize| a.get(i)?.as_u64().map(|n| n as usize);
    let sub = |i: usize| unwire_term(a.get(i)?).map(Rc::new);
    let subs = |i: usize| -> Option<Vec<Rc<Term>>> {
        a.get(i)?
            .as_array()?
            .iter()
            .map(|t| unwire_term(t).map(Rc::new))
            .collect()
    };
    let name = |i: usize| -> Option<Name> { Some(Rc::from(a.get(i)?.as_str()?)) };
    let icit = |i: usize| match a.get(i)?.as_u64()? {
        0 => Some(Icit::Explicit),
        1 => Some(Icit::Implicit),
        2 => Some(Icit::Auto),
        _ => None,
    };
    let big = |v: &Value| -> Option<Rc<stitchwort_core::BigUint>> {
        v.as_str()?.parse().ok().map(Rc::new)
    };
    Some(match a.first()?.as_str()? {
        "v" => Term::Var(uint(1)?),
        "d" => Term::Def(DefId(uint(1)?)),
        "D" => Term::Data(DataId(uint(1)?), subs(2)?),
        "C" => Term::Ctor(DataId(uint(1)?), uint(2)?, subs(3)?),
        "n" => Term::Nat(big(a.get(1)?)?),
        "s" => {
            let buf: Rc<[char]> = a.get(1)?.as_str()?.chars().collect();
            Term::Chars(stitchwort_core::chars::Chars::whole(buf))
        }
        "S" => match a.get(1) {
            None => Term::Sort(Sort::Prop),
            Some(i) => Term::Sort(Sort::Type(i.as_u64()? as u32)),
        },
        "P" => Term::Pi(name(1)?, icit(2)?, sub(3)?, sub(4)?, ProofMark::Unknown),
        "L" => Term::Lam(name(1)?, icit(2)?, sub(3)?, ProofMark::Unknown),
        "A" => Term::App(sub(1)?, sub(2)?, icit(3)?),
        "N" => Term::Ann(sub(1)?, sub(2)?),
        "l" => Term::Let(
            name(1)?,
            sub(2)?,
            sub(3)?,
            sub(4)?,
            a.get(5)?.as_bool()?,
            ProofMark::Unknown,
        ),
        "c" => {
            let branches = a
                .get(3)?
                .as_array()?
                .iter()
                .map(|b| {
                    let b = b.as_array()?;
                    let names = b
                        .first()?
                        .as_array()?
                        .iter()
                        .map(|n| Some(Rc::from(n.as_str()?)))
                        .collect::<Option<Vec<Name>>>()?;
                    let body = match b.get(1)? {
                        Value::Null => None,
                        t => Some(Rc::new(unwire_term(t)?)),
                    };
                    Some(Branch { names, body })
                })
                .collect::<Option<Vec<_>>>()?;
            Term::Case(uint(1)?, DataId(uint(2)?), branches.into())
        }
        "m" => {
            let arms = a
                .get(2)?
                .as_array()?
                .iter()
                .map(|arm| {
                    let arm = arm.as_array()?;
                    Some(NumArm {
                        value: big(arm.first()?)?,
                        body: Rc::new(unwire_term(arm.get(1)?)?),
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            Term::NumCase(uint(1)?, arms.into(), sub(3)?)
        }
        "E" => Term::Eq(
            match a.get(1)? {
                Value::Null => None,
                t => Some(Rc::new(unwire_term(t)?)),
            },
            sub(2)?,
            sub(3)?,
        ),
        "r" => Term::Refl,
        "J" => Term::J(sub(1)?, sub(2)?, sub(3)?, ProofMark::Unknown),
        "p" => Term::Proj(DataId(uint(1)?), uint(2)?, sub(3)?),
        "q" => {
            let form = match a.get(1)?.as_str()? {
                "Type" => QuotForm::Type,
                "Mk" => QuotForm::Mk,
                "Lift" => QuotForm::Lift,
                "Ind" => QuotForm::Ind,
                "Sound" => QuotForm::Sound,
                _ => return None,
            };
            Term::Quot(form, subs(2)?, a.get(3)?.as_bool()?, ProofMark::Unknown)
        }
        "M" => Term::Meta(uint(1)?),
        _ => return None,
    })
}

fn wire_opt(t: &Option<Rc<Term>>) -> Value {
    t.as_ref().map_or(Value::Null, |t| wire_term(t))
}

fn unwire_opt(v: &Value) -> Option<Option<Rc<Term>>> {
    match v {
        Value::Null => Some(None),
        t => unwire_term(t).map(|t| Some(Rc::new(t))),
    }
}

impl RefNames {
    fn wire(&self) -> Value {
        let named = |m: &BTreeMap<usize, String>| -> Vec<Value> {
            m.iter().map(|(k, v)| json!([k, v])).collect()
        };
        let helpers: Vec<Value> = self
            .helpers
            .iter()
            .map(|(k, body)| json!([k, wire_opt(body)]))
            .collect();
        json!({
            "defs": named(&self.defs),
            "datas": named(&self.datas),
            "helpers": helpers,
            "cyclic": self.cyclic.iter().collect::<Vec<_>>(),
        })
    }

    fn unwire(v: &Value) -> Option<RefNames> {
        let pairs = |key: &str| -> Option<Vec<(usize, &Value)>> {
            v.get(key)?
                .as_array()?
                .iter()
                .map(|p| Some((p.get(0)?.as_u64()? as usize, p.get(1)?)))
                .collect()
        };
        let named = |key: &str| -> Option<BTreeMap<usize, String>> {
            pairs(key)?
                .into_iter()
                .map(|(k, n)| Some((k, n.as_str()?.to_string())))
                .collect()
        };
        Some(RefNames {
            defs: named("defs")?,
            datas: named("datas")?,
            helpers: pairs("helpers")?
                .into_iter()
                .map(|(k, b)| Some((k, unwire_opt(b)?)))
                .collect::<Option<_>>()?,
            cyclic: v
                .get("cyclic")?
                .as_array()?
                .iter()
                .map(|n| Some(n.as_u64()? as usize))
                .collect::<Option<_>>()?,
        })
    }
}

impl DeclTerms {
    /// Definition `i`'s terms, with the names of what they mention.
    pub(crate) fn of(g: &Ev, lifted: &BTreeSet<usize>, i: usize) -> Self {
        let def = &g.env.defs()[i];
        DeclTerms {
            ty: Rc::new(def.ty().clone()),
            body: def.body().cloned(),
            proof_result: stitchwort_core::erase::proof_positions(g, DefId(i))
                .is_some_and(|positions| positions.result),
            names: ref_names(g, lifted, def.ty(), def.body().map(|body| body.as_ref())),
        }
    }

    pub(crate) fn wire(&self) -> Value {
        json!({
            "ty": wire_term(&self.ty),
            "body": wire_opt(&self.body),
            "proof_result": self.proof_result,
            "names": self.names.wire(),
        })
    }

    pub(crate) fn unwire(v: &Value) -> Option<DeclTerms> {
        Some(DeclTerms {
            ty: Rc::new(unwire_term(v.get("ty")?)?),
            body: unwire_opt(v.get("body")?)?,
            proof_result: v.get("proof_result")?.as_bool()?,
            names: RefNames::unwire(v.get("names")?)?,
        })
    }
}

impl DataTerms {
    pub(crate) fn wire(&self) -> Value {
        json!({
            "shape": self.shape,
            "terms": self.terms.iter().map(|t| wire_term(t)).collect::<Vec<_>>(),
            "names": self.names.wire(),
        })
    }

    pub(crate) fn unwire(v: &Value) -> Option<DataTerms> {
        Some(DataTerms {
            shape: v.get("shape")?.as_str()?.to_string(),
            terms: v
                .get("terms")?
                .as_array()?
                .iter()
                .map(|t| unwire_term(t).map(Rc::new))
                .collect::<Option<_>>()?,
            names: RefNames::unwire(v.get("names")?)?,
        })
    }
}

impl NewIds {
    pub(crate) fn def(&self, name: &str) -> Option<usize> {
        self.defs.get(name).copied()
    }

    pub(crate) fn data(&self, name: &str) -> Option<usize> {
        self.datas.get(name).copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use stitchwort_core::term::Icit;

    fn calls(ids: &[usize]) -> Option<Rc<Term>> {
        let mut term = Term::Var(0);
        for &id in ids {
            term = Term::App(Rc::new(term), Rc::new(Term::Def(DefId(id))), Icit::Explicit);
        }
        Some(Rc::new(term))
    }

    /// Helpers that call each other in a ring are cyclic, and so is one
    /// that calls itself; one that only calls into the ring isn't, though
    /// reading it as its body reaches the ring, which gives up (SW-5248
    /// review, F6).
    #[test]
    fn term_diff_finds_helpers_that_reach_themselves() {
        let helpers: BTreeMap<usize, Option<Rc<Term>>> = [
            (1, calls(&[2])),
            (2, calls(&[3])),
            (3, calls(&[1])),
            (4, calls(&[1])),
            (5, calls(&[5])),
            (6, calls(&[])),
            (7, None),
        ]
        .into_iter()
        .collect();
        let cyclic: Vec<usize> = cyclic_helpers(&helpers).into_iter().collect();
        assert_eq!(cyclic, vec![1, 2, 3, 5]);
    }
}
