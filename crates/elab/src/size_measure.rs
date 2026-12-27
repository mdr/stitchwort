//! A member of a list inside a value is smaller than the value, whatever has
//! been computed of the value's size: what `auto` (`auto.rs`, `from_facts`)
//! gives `arithmetic` for a goal such as `T.size y < measure` under
//! `decreasing T.size x`, where `y` is in a list `ys` of `x`'s.
//!
//! A pattern takes the measure apart as far as the pattern goes. For `type
//! Node = { next: Option Node, kids: List Node }` the size of `{ next, kids }`
//! is `Succ (size of next + size of kids)`, of `{ next = None, kids }` it is
//! `Succ (1 + size of kids)`, and where a list is inside something else
//! (`Some parts`, an array's `toList`) there is a `Succ` for that too. What
//! stays the same is that the list's own size, `T.%m{m}%size ys`, is one of the
//! terms added up. So the fact that does for all of them is
//! `T.%m{m}%sizeMem` (`derive_induct.rs`): the member is smaller than the list.
//!
//! Without a pattern nothing is taken apart: for a variable `node`, `Node.size
//! node` doesn't compute, and the list is `node.kids`. A type that holds
//! itself has no record eta, so [`taken_apart`] proves the equation
//! `Node.size node = Node.size { value = node.value, kids = node.kids }`, whose
//! right side computes to a sum with the size of `node.kids` in it.

use std::rc::Rc;

use stitchwort_core::value::{Elim, Head, force, force_solved};
use stitchwort_core::{DataId, DefId, Icit, ProofMark, Term, Value};
use stitchwort_syntax::Diagnostic;

use crate::check::{Ctx, quote_folded};
use crate::term_util::apps;
use crate::undo::transaction;
use crate::{Elaborator, Global};

type Result<T> = std::result::Result<T, Diagnostic>;

/// The facts `T.size y < T.%m{m}%size ys`, each a proof with its type, for a
/// proof `member` that `y` is in the list `ys` of `t`s, whose type is
/// `member_ty`.
pub(crate) fn facts(
    cx: &mut Ctx,
    t: DataId,
    member: &Term,
    member_ty: &Value,
) -> Result<Vec<(Term, Value)>> {
    let mut facts = Vec::new();
    for lemma in member_lemmas(cx.e, t) {
        facts.extend(transaction(cx, |cx| applied(cx, lemma, member, member_ty))?);
    }
    Ok(facts)
}

/// The lemmas `T.%m{m}%sizeMem` of `t`: one for each container in it that is
/// a list of `t` itself. Without one there is no measure for a recursion on
/// the members.
pub(crate) fn member_lemmas(e: &Elaborator, t: DataId) -> Vec<DefId> {
    let key = e.data_key(t);
    let generated = |member: String| match e.scope.get(&Elaborator::member_key(&key, &member)) {
        Some((Global::Def(id), _)) => Some(id),
        _ => None,
    };
    (1..)
        .take_while(|m| {
            // A container that needs no size still has its induction.
            let made = |what: &str| generated(format!("%m{m}%{what}")).is_some();
            made("size") || made("induct")
        })
        .filter_map(|m| generated(format!("%m{m}%sizeMem")))
        .collect()
}

/// `lemma` applied to unknowns and, last, to `member`, with what that proves,
/// if the membership's type says what the unknowns are.
fn applied(
    cx: &mut Ctx,
    lemma: DefId,
    member: &Term,
    member_ty: &Value,
) -> Result<Option<(Term, Value)>> {
    let g = cx.g();
    let mut icits = Vec::new();
    let mut declared = g.def(lemma).ty().strip_loc();
    while let Term::Pi(_, icit, _, cod, _) = declared {
        icits.push(*icit);
        declared = cod.strip_loc();
    }
    let Some(last) = icits.pop() else {
        return Ok(None);
    };
    let mut unknowns = Vec::new();
    let mut term = Term::Def(lemma);
    let mut ty = g.def(lemma).ty_value().clone();
    for icit in icits {
        let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
            return Ok(None);
        };
        let unknown = cx.fresh_meta_of(&dom);
        let value = cx.eval(&unknown)?;
        unknowns.push(value.clone());
        ty = cod.apply(&g, value)?;
        term = Term::app_icit(term, unknown, icit);
    }
    let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
        return Ok(None);
    };
    if !cx.unify(&dom, member_ty)? {
        return Ok(None);
    }
    for unknown in unknowns {
        if matches!(force(&g, unknown)?, Value::Neutral(Head::Meta(_), _)) {
            return Ok(None);
        }
    }
    let term = Term::app_icit(term, member.clone(), last);
    Ok(Some((term, cod.apply(&g, cx.eval(member)?)?)))
}

/// For a proof that something is in a list `member_ty` names, read from
/// values of `t` by their fields (`node.kids`, `node.kids.toList`): for each
/// such value `v` the equation `T.size v = T.size (C v.f₁ … v.fₙ)`, as a proof
/// with its type. None where `t` isn't a type with one constructor and no
/// indices, or a field has no function that reads it.
pub(crate) fn taken_apart(
    cx: &mut Ctx,
    t: DataId,
    member_ty: &Value,
) -> Result<Vec<(Term, Value)>> {
    let Value::Call(_, spine, _) = member_ty else {
        return Ok(Vec::new());
    };
    let Some(Elim::App(list, _)) = spine.last() else {
        return Ok(Vec::new());
    };
    // Without the lemmas `T.size` may be the program's own.
    if member_lemmas(cx.e, t).is_empty() {
        return Ok(Vec::new());
    }
    let Some(record) = Record::of(cx.e, t) else {
        return Ok(Vec::new());
    };
    let mut equations = Vec::new();
    let mut value = list.clone();
    while let Some((params, owner)) = read_from(cx, &record, value)? {
        let g = cx.g();
        let level = cx.level();
        let params = (params.iter())
            .map(|p| Ok(quote_folded(&g, level, p)?))
            .collect::<Result<Vec<Term>>>()?;
        let subject = quote_folded(&g, level, &owner)?;
        let (proof, ty) = record.equation(cx, &params, &subject)?;
        equations.push((proof, cx.eval(&ty)?));
        value = owner;
    }
    Ok(equations)
}

/// If `value` is a field of a value of the record's type, or a field of
/// such a field and so on (`node.kids.toList`): that value, and its type's
/// parameters.
fn read_from(cx: &Ctx, record: &Record, mut value: Value) -> Result<Option<(Vec<Value>, Value)>> {
    loop {
        let solved = force_solved(&cx.g(), value)?;
        let (Value::Call(id, spine, _) | Value::Neutral(Head::Def(id), spine)) = &solved else {
            return Ok(None);
        };
        // What follows the arguments reads a field of the field.
        let mut args: Vec<Value> = (spine.iter())
            .map_while(|elim| match elim {
                Elim::App(arg, _) => Some(arg.clone()),
                _ => None,
            })
            .collect();
        if field_read(cx.e, *id).is_none() || args.len() != cx.g().def(*id).arity() {
            return Ok(None);
        }
        let Some(owner) = args.pop() else {
            return Ok(None);
        };
        if record.fields.contains(id) {
            return Ok(Some((args, owner)));
        }
        value = owner;
    }
}

/// What [`taken_apart`] uses of a type with one constructor.
struct Record {
    data: DataId,
    /// The function that reads each field.
    fields: Vec<DefId>,
    size: DefId,
    /// `T.%step%induct` and `T.%cases%induct`: with them a statement about
    /// every `T` is proved for the constructor, in a term, where a `case`
    /// can't stand.
    by_step: DefId,
    from_cases: DefId,
    /// How many arguments the case for the constructor takes: its fields and
    /// a hypothesis for each that holds a `T`.
    case_arity: usize,
}

impl Record {
    fn of(e: &Elaborator, t: DataId) -> Option<Record> {
        let data = e.kernel.data(t);
        let [ctor] = data.ctors() else { return None };
        if !data.indices().is_empty() {
            return None;
        }
        let key = e.data_key(t);
        let member = |name: &str| match e.scope.get(&Elaborator::member_key(&key, name)) {
            Some((Global::Def(id), _)) => Some(id),
            _ => None,
        };
        let fields = (ctor.fields.iter().enumerate())
            .map(|(i, (f, _))| member(f).filter(|id| field_read(e, *id) == Some((t, i))))
            .collect::<Option<Vec<DefId>>>()?;
        let from_cases = member("%cases%induct")?;
        // `[params] (motive) (case) …`
        let mut ty = e.kernel.def(from_cases).ty().strip_loc();
        for _ in 0..=data.params().len() {
            let Term::Pi(_, _, _, cod, _) = ty else {
                return None;
            };
            ty = cod.strip_loc();
        }
        let Term::Pi(_, _, case, _, _) = ty else {
            return None;
        };
        let mut case_arity = 0;
        let mut case = case.strip_loc();
        while let Term::Pi(_, _, _, cod, _) = case {
            case_arity += 1;
            case = cod.strip_loc();
        }
        Some(Record {
            data: t,
            fields,
            size: member("size")?,
            by_step: member("%step%induct")?,
            from_cases,
            case_arity,
        })
    }

    /// The equation for the value `subject`, whose type has these
    /// `params`, and its proof: by the constructor's case, where both sides
    /// compute to the same.
    fn equation(&self, cx: &Ctx, params: &[Term], subject: &Term) -> Result<(Term, Term)> {
        let g = cx.g();
        let of_params = |f: DefId, params: &[Term]| {
            apps(
                Term::Def(f),
                params.iter().map(|p| (p.clone(), Icit::Implicit)),
            )
        };
        let sides = |params: &[Term], x: &Term| {
            let size = |x: Term| Term::app_icit(of_params(self.size, params), x, Icit::Explicit);
            let read = (self.fields.iter())
                .map(|f| Term::app_icit(of_params(*f, params), x.clone(), Icit::Explicit));
            let made = Term::ctor(self.data, 0, read.collect());
            let nat = g
                .env
                .builtins()
                .nat
                .map(|n| Rc::new(Term::Data(n, Vec::new())));
            Term::Eq(nat, Rc::new(size(x.clone())), Rc::new(size(made)))
        };
        let lam = |x: &str, body: Term| {
            Term::Lam(x.into(), Icit::Explicit, Rc::new(body), ProofMark::Unknown)
        };
        let under = (params.iter())
            .map(|p| Ok(p.shift(&g, 1, 0)?))
            .collect::<Result<Vec<Term>>>()?;
        let motive = lam("x", sides(&under, &Term::Var(0)));
        let case = (0..self.case_arity).fold(Term::Refl, |body, _| lam("_", body));
        let explicit =
            |f: Term, args: Vec<Term>| apps(f, args.into_iter().map(|a| (a, Icit::Explicit)));
        let step = explicit(
            of_params(self.from_cases, params),
            vec![motive.clone(), case],
        );
        let proof = explicit(
            of_params(self.by_step, params),
            vec![motive, step, subject.clone()],
        );
        Ok((proof, sides(params, subject)))
    }
}

/// The type and the field of it that `id` reads, if that is what `id` does
/// and the type has one constructor: `T.f`, and not a function of the
/// program's that has the name.
fn field_read(e: &Elaborator, id: DefId) -> Option<(DataId, usize)> {
    let def = e.kernel.def(id);
    let Term::Case(0, d, branches) = def.computing_body()?.peel_lams(def.arity()).strip_loc()
    else {
        return None;
    };
    let [branch] = &**branches else { return None };
    match branch.body.as_ref()?.strip_loc() {
        Term::Var(x) if *x < branch.names.len() => Some((*d, branch.names.len() - 1 - x)),
        _ => None,
    }
}
