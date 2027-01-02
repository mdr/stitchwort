use super::*;

/// Applies `term` to a fresh metavariable for each leading implicit or auto
/// parameter. An auto argument is also recorded as an obligation, to be proved
/// once the declaration has been elaborated (see `auto.rs`).
///
/// A lambda written with an implicit or auto parameter, `[a: Type] => …`,
/// is left as it is: it was written to take that parameter, so it isn't
/// applied to an unknown in its place (as in Agda; the elaboration-zoo's
/// `insert`). An application still applies it ([`insert_with`]).
pub fn insert(cx: &mut Ctx, term: Term, ty: Value) -> Result<(Term, Value)> {
    if binder_lambda(&term) {
        return Ok((term, ty));
    }
    insert_with(cx, term, ty, &mut Supply::new())
}

/// Whether `term` is what [`infer`] makes of a lambda with an implicit or
/// auto parameter: the lambda straight inside its annotation. Elsewhere a
/// lambda in an annotation comes from [`check`], which wraps it in a
/// location first.
pub(super) fn binder_lambda(term: &Term) -> bool {
    matches!(
        term.strip_loc(),
        Term::Ann(lam, _) if matches!(&**lam, Term::Lam(_, icit, _, _) if icit.is_implicit())
    )
}

/// The kind of function a lambda parameter's mode makes.
pub(crate) fn mode_icit(mode: Mode) -> Icit {
    match mode {
        Mode::Explicit => Icit::Explicit,
        Mode::Implicit => Icit::Implicit,
        Mode::Auto => Icit::Auto,
    }
}

/// [`insert`], taking implicit arguments from `supply` first.
pub(super) fn insert_with(
    cx: &mut Ctx,
    mut term: Term,
    mut ty: Value,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    while let Value::Pi(x, icit, dom, cod, _) = force(&cx.g(), ty.clone())?
        && icit.is_implicit()
    {
        let call = next_argument(&term);
        let meta = supplied_arg(cx, icit, &dom, supply, call);
        note_origin(cx, &meta, &x, &term, Some((icit, &dom)));
        let meta = crate::lift::auto_proof_arg(cx, icit, meta, &dom)?;
        let value = cx.eval(&meta)?;
        term = Term::app_icit(term, meta, icit);
        ty = cod.apply(&cx.g(), value)?;
    }
    Ok((term, ty))
}

/// Whether `ty` is an interface applied to its type.
pub(super) fn is_interface_type(cx: &Ctx, ty: &Value) -> bool {
    matches!(force(&cx.g(), ty.clone()), Ok(Value::Data(i, _)) if cx.e.is_interface(i))
}

/// How a parameter that isn't given is filled in.
#[derive(Clone, Copy)]
enum Filled {
    /// By unification, or an `auto` parameter's search.
    Implicit,
    /// By unification alone, though its type is an interface: a dictionary
    /// that nothing in the call fixes needs `auto` to be searched for.
    Dictionary,
}

/// What an unknown is, for a message: parameter `param` of the call that
/// `owner` names (`` `f`'s ``), written `_` where `implicit` is `None`.
fn origin_text(owner: &str, param: &str, implicit: Option<Filled>) -> String {
    // One the compiler adds has a name no program can write.
    if let Some(row) = param.strip_prefix("%div.") {
        return format!(
            "{owner} implicit argument for whether its abilities `{row}` have `Partial` among them, not worked out"
        );
    }
    if param.starts_with('%') {
        return format!("{owner} argument that the compiler adds, not worked out");
    }
    match implicit {
        None => format!("{owner} `_` for `{param}`, not worked out"),
        Some(Filled::Dictionary) => format!(
            "{owner} implicit `{param}`, not worked out. Its type is an interface, but a plain implicit parameter is never searched for an instance: declare it `[auto {param}: …]` to have the instance found, or give it with `[{param} := …]`"
        ),
        Some(Filled::Implicit) => {
            format!("{owner} implicit `{param}`, not worked out; give it with `[{param} := …]`")
        }
    }
}

/// Records that unknown `meta` is parameter `param` of the call `callee`
/// (a call, or a name applied to arguments so far), for messages that
/// print it as `?N` ([`stitchwort_core::globals::Meta::origin`]). The first
/// recorded origin stays.
pub(crate) fn note_origin(
    cx: &Ctx,
    meta: &Term,
    param: &Name,
    callee: &Term,
    implicit_ty: Option<(Icit, &Value)>,
) {
    let Term::Meta(m) = meta.spine().0 else {
        return;
    };
    if cx.metas().meta_origin(*m).is_some() {
        return;
    }
    let implicit = implicit_ty.map(|(icit, dom)| match icit {
        Icit::Implicit if is_interface_type(cx, dom) => Filled::Dictionary,
        _ => Filled::Implicit,
    });
    let origin = origin_text(&call_owner(cx, callee), param, implicit);
    if let Some((_, dom)) = implicit_ty
        && is_interface_type(cx, dom)
    {
        let scope = (meta.spine().1.iter())
            .filter_map(|a| match a.strip_loc() {
                Term::Var(ix) => Some(cx.level() - 1 - ix),
                _ => None,
            })
            .collect();
        let made = crate::state::InstanceType {
            ty: dom.clone(),
            level: cx.level(),
            scope,
        };
        cx.metas().set_meta_instance(*m, made);
    }
    if let (Some((Icit::Implicit, _)), Some(id)) = (implicit_ty, called(callee)) {
        cx.metas().set_meta_callee(*m, id);
    }
    cx.metas().set_meta_origin(
        *m,
        param.to_string().into(),
        origin.into(),
        meta.spine().1.len(),
    );
}

/// For a proof written `_` as the argument for `param` of the call
/// `callee`, whose type is `dom`: which parameter it is, and what it
/// proves, for the report if nothing fills it in (`Parse.readsThen`'s
/// `readsFirst`, a `Parse.ReadsIn …`). Unlike [`note_origin`], it looks
/// through the place (`Loc`) a written `_` arrives in: other `_`s so
/// wrapped keep the report's own note on how to give one.
pub(super) fn note_proof_hole_origin(
    cx: &Ctx,
    hole: &Term,
    param: &Name,
    callee: &Term,
    dom: &Value,
) {
    let hole = hole.strip_loc();
    let Term::Meta(m) = hole.spine().0 else {
        return;
    };
    if !cx.e.attempt.proof_holes.borrow().contains(m) || cx.metas().meta_origin(*m).is_some() {
        return;
    }
    let owner = call_owner(cx, callee);
    // A statement too long for a note's line is left to `?`.
    let shown = cx.show(dom);
    let origin = if shown.chars().count() <= 80 {
        format!("{owner} `_` for `{param}`, a proof of `{shown}`, not worked out")
    } else {
        format!("{owner} `_` for `{param}`, a proof, not worked out")
    };
    cx.metas().set_meta_origin(
        *m,
        param.to_string().into(),
        origin.into(),
        hole.spine().1.len(),
    );
}

pub(crate) fn implicit_arg(cx: &mut Ctx, icit: Icit, ty: &Value) -> Term {
    implicit_arg_for_call(cx, icit, ty, None)
}

/// [`implicit_arg`] for the proof field `field`, left out of a record
/// literal, named in a message if its automatic proof fails.
pub(crate) fn proof_field_arg(cx: &mut Ctx, field: &str, ty: &Value) -> Term {
    implicit_arg_in_tree(
        cx,
        Icit::Auto,
        ty,
        Some(crate::auto::Wanted::Field(field.to_string())),
        None,
    )
}

/// [`implicit_arg`] for an automatic argument that belongs to the step
/// budget of the obligation `tree` (a prerequisite of an instance being
/// applied), not to a budget of its own.
pub(crate) fn prerequisite_arg(cx: &mut Ctx, ty: &Value, tree: usize) -> Term {
    implicit_arg_in_tree(cx, Icit::Auto, ty, None, Some(tree))
}

/// [`implicit_arg`] for an argument of the call `call`, named in a message
/// if its automatic proof fails.
pub(crate) fn implicit_arg_for_call(
    cx: &mut Ctx,
    icit: Icit,
    ty: &Value,
    call: Option<crate::auto::Called>,
) -> Term {
    implicit_arg_in_tree(cx, icit, ty, call.map(crate::auto::Wanted::Call), None)
}

pub(super) fn implicit_arg_in_tree(
    cx: &mut Ctx,
    icit: Icit,
    ty: &Value,
    call: Option<crate::auto::Wanted>,
    budget_tree: Option<usize>,
) -> Term {
    let meta = cx.fresh_meta_of(ty);
    if crate::rows::note_row_meta(cx, ty, &meta) {
        // What fails here fails again, and is reported, where the row is
        // first used.
        let _ = crate::effects::parameter_row_born(cx, &meta);
    }
    if icit == Icit::Auto {
        let tree = match meta.spine().0 {
            Term::Meta(m) => *m,
            _ => unreachable!("a fresh metavariable"),
        };
        if let Some(ignorable) = ignorable_arguments(cx, ty) {
            cx.metas().set_meta_ignorable(tree, ignorable);
        }
        cx.e.attempt
            .obligations
            .borrow_mut()
            .push(crate::auto::Obligation {
                env: cx.env.0.clone(),
                types: cx.types.0.clone(),
                names: cx.names.0.clone(),
                written: cx.written.0.clone(),
                scope: cx.scope.0.clone(),
                goal: ty.clone(),
                meta: meta.clone(),
                span: cx.span,
                tree: budget_tree.unwrap_or(tree),
                call,
                note: None,
                beside: None,
                unnamed: cx.unnamed_scrutinees(),
            });
    }
    meta
}

/// The unknowns made while checking a lambda's parameter type (`Box`'s
/// type argument in `(a: Box) (b: Box) => …`), from `metas_from` on: each
/// may be solved ignoring a variable it's applied to that neither its type
/// nor another variable's type mentions, where that argument isn't a
/// variable (`Meta::ignorable`). The unknown in `b`'s type is applied to
/// `a`; once the lambda is applied to `[1]` and `[True]`, `?t [1] = Bool`
/// has no solution of the usual pattern form, but `_ => Bool` is one, and
/// nothing written in `b`'s type asks for more (SW-3890). An unknown whose
/// type isn't recorded, or that was made under binders of the annotation's
/// own, is left alone.
pub(super) fn annotation_metas_may_ignore(cx: &Ctx, metas_from: usize) {
    let made: Vec<(usize, Value, usize)> = cx.metas().metas.borrow()[metas_from..]
        .iter()
        .enumerate()
        .filter(|(_, meta)| meta.solution.is_none() && meta.ignorable.is_none())
        .filter_map(|(i, meta)| {
            let (ty, arity) = meta.ty.clone()?;
            Some((metas_from + i, ty, arity))
        })
        .collect();
    // A meta made under binders of the annotation's own (the ascription
    // `((xs != []): Bool)` binds a variable while it elaborates) is applied
    // to more variables than the context has now, and its type mentions
    // them: reading it back here would be outside the context it was made
    // in.
    let arguments = cx
        .env
        .iter()
        .enumerate()
        .filter(
            |(l, v)| matches!(v, Value::Neutral(Head::Var(x, _, _), s) if x == l && s.is_empty()),
        )
        .count();
    for (m, ty, arity) in made {
        if arity == arguments
            && let Some(ignorable) = ignorable_arguments(cx, &ty)
            && ignorable.len() == arity
        {
            cx.metas().set_meta_ignorable(m, ignorable);
        }
    }
}

/// For an `auto` argument's unknown proof of `goal`, made by
/// [`Ctx::fresh_meta`]: for each variable it's applied to, whether neither
/// `goal` nor the type of any other variable in scope mentions it (see
/// `Meta::ignorable`). `None` if a type can't be read back.
///
/// Usually a type mentions only earlier variables, but not always: a case
/// split refines the types of earlier variables in terms of the pattern's
/// (in `Int.div`'s `| OfNat m, OfNat (Succ n) => …`, `ok: divisor != OfNat
/// 0` becomes `ok: OfNat (Succ n) != OfNat 0`, which mentions the later
/// `n`). So every type is read back with all `level` variables in scope,
/// and a mention by any of them counts (SW-416).
pub(super) fn ignorable_arguments(cx: &Ctx, goal: &Value) -> Option<std::rc::Rc<[bool]>> {
    let level = cx.level();
    let mut mentioned = vec![false; level];
    // Read back folded: unfolded, a hypothesis like `h: P20 n` with `P20 x
    // := P19 x ∧ P19 x` is 2^20 nodes, written out at every `auto` argument
    // in its scope (SW-1779). A call's arguments mention every variable its
    // unfolding does, and maybe more, so this can only mark an argument
    // not ignorable where the unfolding would have allowed it.
    let mut mark = |value: &Value| -> Option<()> {
        let term = (cx.guess(|| quote_folded(&cx.g(), level, value))).ok()?;
        for (t, binders) in term.subterms() {
            if let Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) = t
                && *i >= binders
                && *i - binders < level
            {
                mentioned[level - 1 - (*i - binders)] = true;
            }
        }
        Some(())
    };
    mark(goal)?;
    // A variable's own type can't mention it, so marking every type marks
    // each variable only by the others.
    for ty in &cx.types {
        for l in context_type_mentions(cx, ty)?.iter() {
            if *l < level {
                mentioned[*l] = true;
            }
        }
    }
    let ignorable: Vec<bool> = mentioned.iter().map(|m| !m).collect();
    // One entry per argument: the variables `fresh_meta` applies it to.
    Some(
        cx.env
            .iter()
            .enumerate()
            .filter(
                |(l, v)| matches!(v, Value::Neutral(Head::Var(x, _, _), s) if x == l && s.is_empty()),
            )
            .map(|(l, _)| ignorable[l])
            .collect(),
    )
}

/// The levels of the variables the type `ty`, of a variable in `cx`, mentions
/// read back folded, as [`ignorable_arguments`] reads it; `None` if it can't
/// be read back.
///
/// Every `auto` argument reads back every type in scope, and a large one
/// stays in scope for many: in day 7's `equationHolds`, the 37K-node
/// equations `summed` and `same` were read back 142 times, 11M steps of
/// 47M (SW-6337). So the answer for a large type is kept for the
/// declaration (`Decl::context_mentions`) and given again for a type exactly
/// like it ([`stitchwort_core::value::same_value`], which doesn't look
/// through solutions) whose unknowns, and those of their solutions, are
/// solved alike or not at all, as they were ([`unknowns_in`]): the
/// read-back is then the same. (Kept only until any solution is taken
/// back, the store's `meta_epoch`, an answer was never used again: every
/// failed comparison takes some back.)
pub(super) fn context_type_mentions(cx: &Ctx, ty: &Value) -> Option<std::rc::Rc<[usize]>> {
    use stitchwort_core::value::same_value;
    // Smaller read-backs cost less than looking them up.
    const KEPT_FROM_NODES: usize = 1_000;
    // A read cut short gives a small term, of the calls as written, after most
    // of its steps: of a map with a long proof, 1.8 M for each argument
    // (SW-9421).
    const KEPT_FROM_STEPS: u64 = 10_000;
    // The types kept at once.
    const KEPT: usize = 64;
    let g = cx.g();
    let still = |(m, was): &(usize, Option<Value>)| match (solution_of(cx, *m), was) {
        (None, None) => true,
        (Some(now), Some(was)) => same_value(&now, was),
        _ => false,
    };
    {
        let mut kept = cx.e.decl.context_mentions.borrow_mut();
        if let Some(at) = kept
            .iter()
            .position(|entry| same_value(&entry.ty, ty) && entry.unknowns.iter().all(still))
        {
            // Last used last, so the one dropped when full is the least
            // recently used.
            let entry = kept.remove(at);
            let levels = entry.levels.clone();
            kept.push(entry);
            return Some(levels);
        }
    }
    let level = cx.level();
    let budget = &g.machine.budget;
    let began = budget.total_work();
    let term = budget.guess(|| quote_folded(&g, level, ty)).ok()?;
    let took = budget.total_work().saturating_sub(began);
    let mut levels = Vec::new();
    let mut nodes = 0usize;
    for (t, binders) in term.subterms() {
        nodes += 1;
        if let Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) = t
            && *i >= binders
            && *i - binders < level
        {
            levels.push(level - 1 - (*i - binders));
        }
    }
    levels.sort_unstable();
    levels.dedup();
    let levels: std::rc::Rc<[usize]> = levels.into();
    if (nodes >= KEPT_FROM_NODES || took >= KEPT_FROM_STEPS)
        && let Some(unknowns) = unknowns_in(cx, ty)
    {
        let mut kept = cx.e.decl.context_mentions.borrow_mut();
        if kept.len() == KEPT {
            kept.remove(0);
        }
        kept.push(crate::state::ContextMentions {
            ty: ty.clone(),
            unknowns,
            levels: levels.clone(),
        });
    }
    Some(levels)
}

/// The unknowns `v` holds, as the head of a stuck computation or in a
/// closure's body, and those their solutions hold, and so on, each with its
/// solution: what reading `v` back can depend on besides `v` itself. A
/// call's unfolding isn't looked at: it is made from the call's arguments,
/// which are. `None` for a captured continuation, which never reaches the
/// checker.
pub(crate) fn unknowns_in(cx: &Ctx, v: &Value) -> Option<Vec<(usize, Option<Value>)>> {
    let mut found: Vec<(usize, Option<Value>)> = Vec::new();
    let mut met: stitchwort_core::collections::HashSet<usize> = Default::default();
    let mut roots = vec![v.clone()];
    while let Some(root) = roots.pop() {
        for m in unknowns_met(&root)? {
            if met.insert(m) {
                let solution = solution_of(cx, m);
                roots.extend(solution.clone());
                found.push((m, solution));
            }
        }
    }
    Some(found)
}

/// The solution of unknown `m`, if it has one; none for the erased
/// placeholder (`ELIDED`) or an unknown since taken back with the
/// attempt that made it, which aren't in the store.
pub(super) fn solution_of(cx: &Ctx, m: usize) -> Option<Value> {
    if m < cx.metas().metas.borrow().len() {
        cx.g().meta_solution(m)
    } else {
        None
    }
}

/// The unknowns [`unknowns_in`] finds in `v` itself, not looking through
/// solutions. Each shared part is looked at once.
pub(super) fn unknowns_met(v: &Value) -> Option<Vec<usize>> {
    use stitchwort_core::value::Elim;
    let mut seen: stitchwort_core::collections::HashSet<usize> = Default::default();
    let mut values: Vec<&Value> = vec![v];
    let mut bodies: Vec<&Term> = Vec::new();
    let mut metas = Vec::new();
    let at = |v: &Value| std::ptr::from_ref(v) as usize;
    while let Some(v) = values.pop() {
        if !seen.insert(at(v)) {
            continue;
        }
        if let Value::Neutral(Head::Meta(m), _) = v {
            metas.push(*m);
        }
        match v {
            Value::Sort(_) | Value::Nat(_) | Value::Chars(_) | Value::Refl => {}
            Value::Pi(_, _, dom, cod, _) => {
                values.push(dom);
                values.extend(cod.env.iter());
                bodies.push(&cod.body);
            }
            Value::Lam(_, _, body, _) => {
                values.extend(body.env.iter());
                bodies.push(&body.body);
            }
            Value::Data(_, args) => values.extend(args.iter()),
            Value::Ctor(_, _, fields) => values.extend(fields.iter()),
            Value::NatAdd(_, x) => values.push(x),
            Value::Eq(t, x, y) => values.extend([&**t, &**x, &**y]),
            Value::Resumption(_) => return None,
            Value::Neutral(_, spine) | Value::Call(_, spine, _) => {
                for elim in spine.iter() {
                    match elim {
                        Elim::App(x, _) => values.push(x),
                        Elim::J {
                            motive, base, ends, ..
                        } => {
                            values.extend([&**motive, &**base]);
                            if let Some(ends) = ends {
                                values.extend([&ends.ty, &ends.x, &ends.y]);
                            }
                        }
                        Elim::Proj(..) => {}
                    }
                }
            }
        }
    }
    let mut seen_bodies: stitchwort_core::collections::HashSet<usize> = Default::default();
    for body in bodies {
        if seen_bodies.insert(std::ptr::from_ref(body) as usize) {
            metas.extend(body.subterms().filter_map(|(t, _)| match t {
                Term::Meta(m) => Some(*m),
                _ => None,
            }));
        }
    }
    Some(metas)
}

/// The definition the application `term` calls. A call whose argument a
/// default needs too has that argument bound by a `let` around it
/// (`defaults::bind_needed`).
pub(super) fn called(term: &Term) -> Option<stitchwort_core::DefId> {
    let mut head = term.spine().0;
    while let Term::Let(_, _, _, body, ..) = head {
        head = body.spine().0;
    }
    match head {
        Term::Def(id) => Some(*id),
        _ => None,
    }
}

/// The argument that comes next in the application `term`, for a message
/// about it.
pub(crate) fn next_argument(term: &Term) -> Option<crate::auto::Called> {
    called_so_far(term).map(|(to, place)| crate::auto::Called { to, place })
}

/// The definition the application `term` calls, as [`called`], and how many
/// arguments it has been given.
fn called_so_far(term: &Term) -> Option<(stitchwort_core::DefId, usize)> {
    let mut given = 0;
    let mut head = term;
    loop {
        match head {
            Term::Loc(_, inner) => head = inner,
            Term::Let(_, _, _, body, ..) => head = body,
            Term::App(f, ..) => {
                given += 1;
                head = f;
            }
            Term::Def(id) => return Some((*id, given)),
            _ => return None,
        }
    }
}

/// Keeps where `arg`, the last argument of the application `term`, is
/// written, for [`argument_asked_of`]. A value piped in isn't written in the
/// call, so it isn't kept.
#[inline(never)]
pub(super) fn note_argument(cx: &Ctx, term: &Term, arg: &Arg) {
    let Arg::Explicit(value) = arg else {
        return;
    };
    if let Some((to, given)) = called_so_far(term)
        && given > 0
    {
        (cx.e.decl.arguments_at.borrow_mut()).insert((cx.span, to, given - 1), value.span());
    }
}

/// Where the argument is written that the condition `call` asks for is about:
/// the one explicit parameter that its type mentions. `None` where it
/// mentions several, or that argument isn't written in the call.
pub(crate) fn argument_asked_of(cx: &Ctx, call: &crate::auto::Called) -> Option<Span> {
    let g = cx.g();
    let mut explicit = Vec::new();
    let mut ty = g.def(call.to).ty().clone();
    for _ in 0..call.place {
        let Term::Pi(_, icit, _, cod, _) = ty.strip_loc() else {
            return None;
        };
        explicit.push(*icit == Icit::Explicit);
        let next = (**cod).clone();
        ty = next;
    }
    let Term::Pi(_, _, condition, ..) = ty.strip_loc() else {
        return None;
    };
    let mut about = None;
    for (t, binders) in condition.subterms() {
        if let Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) = t
            && *i >= binders
            && let Some(place) = call.place.checked_sub(1 + *i - binders)
            && explicit[place]
        {
            if about.is_some_and(|other| other != place) {
                return None;
            }
            about = Some(place);
        }
    }
    let at = (cx.span, call.to, about?);
    cx.e.decl.arguments_at.borrow().get(&at).copied()
}

/// Whose parameter a message about the call `callee` speaks of.
fn call_owner(cx: &Ctx, callee: &Term) -> String {
    match called(callee) {
        Some(id) => format!("`{}`'s", cx.g().def(id).name()),
        None => "this call's".to_string(),
    }
}

/// An implicit argument from `supply`, or a new one. ([`written_result`] records
/// its auto arguments as obligations itself, as `pipe.rs` does with
/// [`implicit_arg`].)
pub(super) fn supplied_arg(
    cx: &mut Ctx,
    icit: Icit,
    ty: &Value,
    supply: &mut Supply,
    call: Option<crate::auto::Called>,
) -> Term {
    let Some(arg) = supply.pop_front() else {
        return implicit_arg_for_call(cx, icit, ty, call);
    };
    // Made before its call was at hand ([`implicits`]).
    if icit == Icit::Auto
        && let Term::Meta(made) = *arg.spine().0
        && is_interface_type(cx, ty)
    {
        let mut obligations = cx.e.attempt.obligations.borrow_mut();
        if let Some(ob) =
            (obligations.iter_mut().rev()).find(|ob| crate::auto::own_unknown(ob) == Some(made))
        {
            ob.call = ob.call.take().or(call.map(crate::auto::Wanted::Call));
        }
    }
    arg
}

/// Inserts implicit arguments up to the implicit parameter called `name`.
pub(super) fn insert_until(
    cx: &mut Ctx,
    mut term: Term,
    mut ty: Value,
    name: &AstName,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    loop {
        match force(&cx.g(), ty.clone())? {
            Value::Pi(x, icit, _, _, _) if icit.is_implicit() && *x == *name.text => {
                return Ok((term, ty));
            }
            Value::Pi(x, icit, dom, cod, _) if icit.is_implicit() => {
                let call = next_argument(&term);
                let meta = supplied_arg(cx, icit, &dom, supply, call);
                note_origin(cx, &meta, &x, &term, Some((icit, &dom)));
                let meta = crate::lift::auto_proof_arg(cx, icit, meta, &dom)?;
                let value = cx.eval(&meta)?;
                term = Term::app_icit(term, meta, icit);
                ty = cod.apply(&cx.g(), value)?;
            }
            _ => {
                return Err(Diagnostic::unknown_name(format!(
                    "no implicit parameter named `{}` here",
                    name.text
                ))
                .with_label(name.span, "not an implicit parameter of this function"));
            }
        }
    }
}

/// A typed lambda's parameter `name: ann`, checked against a function type
/// of the same kind, `dom` to `cod`: the written type must be `dom`.
pub(super) fn typed_lambda(
    cx: &mut Ctx,
    name: &AstName,
    icit: Icit,
    ann: &Expr,
    body: &Expr,
    dom: &Value,
    cod: &Closure,
) -> Result<Term> {
    let g = cx.g();
    let (written, _) = check_type(cx, ann)?;
    let written = cx.eval(&written)?;
    crate::membership::note_foldable(cx, name, &written, body);
    // Equal now, or once the queue settles what both still wait on (a
    // number literal in each, `Cons 1 ys` against `Cons 1 ys`, SW-1055).
    if !cx.unify(&written, dom)?
        && !with_span(cx, ann.span(), |cx| {
            crate::queue::compare_waiting(cx, &written, dom, crate::queue::Failure::Mismatch)
        })?
    {
        let (expected, found) = (cx.show(dom), cx.show(&written));
        return with_span(cx, ann.span(), |cx| {
            Err(cx.error(
                "E-TYPE-MISMATCH",
                "type mismatch",
                format!(
                    "this parameter is annotated `{found}`, but the function is \
                     expected to take `{expected}`"
                ),
            ))
        });
    }
    let signed = crate::signature_types::Signed::written(cx, ann)?;
    let mark = cx.mark();
    cx.bind(&name.text, dom.clone());
    cx.sign(signed);
    let var = cx.last_var();
    let body_ty = cod.apply(&g, var)?;
    if cx.e.records_steps(name.span) {
        let before = Value::Pi(
            name.text.as_str().into(),
            icit,
            Rc::new(dom.clone()).into(),
            cod.clone(),
            ProofMark::Unknown,
        );
        note_binder_step(cx, StepForm::Lambda, name.span, None, &before, &body_ty);
    }
    let result = check(cx, body, &body_ty);
    cx.reset(mark);
    Ok(Term::Lam(
        name.text.as_str().into(),
        icit,
        Rc::new(result?),
        ProofMark::Unknown,
    ))
}

/// `[a: Type] => body` or `[auto h: P] => body` (`lambda`, with its mode),
/// checked against `expected`: it consumes a function type of its own kind,
/// binding the parameter by name. It never has an implicit parameter
/// introduced in front of it: the first parameter of the expected type must
/// be the one it writes (§4.3 of docs/proposals/lambda-syntax.md, D91).
pub(super) fn check_binder_lambda(
    cx: &mut Ctx,
    expr: &Expr,
    lambda: (&AstName, Mode, &Expr, &Expr),
    expected: &Value,
) -> Result<Term> {
    let (name, mode, ann, body) = lambda;
    let icit = mode_icit(mode);
    match expected {
        Value::Pi(_, found, dom, cod, _) if *found == icit => {
            typed_lambda(cx, name, icit, ann, body, dom, cod)
        }
        // Not known yet: the lambda's own type settles it.
        Value::Neutral(Head::Meta(_), _) => fallback(cx, expr, expected),
        _ => {
            let takes = match mode {
                Mode::Auto => "an `auto` parameter",
                _ => "an implicit parameter",
            };
            let instead = match expected {
                Value::Pi(_, Icit::Explicit, ..) => "takes an explicit one",
                Value::Pi(_, Icit::Implicit, ..) => "takes an implicit one",
                Value::Pi(_, Icit::Auto, ..) => "takes an `auto` one",
                _ => "isn't a function type",
            };
            let shown = cx.show(expected);
            let error = cx.error(
                "E-TYPE-MISMATCH",
                "type mismatch",
                format!(
                    "this lambda takes {takes} first, but the expected type `{shown}` {instead}"
                ),
            );
            Err(match expected {
                Value::Pi(..) => error.with_note(
                    "a lambda takes its expected type's parameters in order: `[a: …]` takes \
                     `[a: …] -> …`, `[auto h: …]` takes `[auto h: …] -> …`, and `x` or \
                     `(x: …)` takes `(x: …) -> …` (with implicit ones in front of it \
                     introduced for you)",
                ),
                _ => error,
            })
        }
    }
}

/// A probe's step at `head`, a name just bound (the last variable of
/// `cx`): `before` is the goal it was bound under, `after` the goal of what
/// it is in scope for.
pub(crate) fn note_binder_step(
    cx: &Ctx,
    form: StepForm,
    head: Span,
    index: Option<(usize, usize)>,
    before: &Value,
    after: &Value,
) {
    if !cx.e.records_steps(head) {
        return;
    }
    cx.e.note_step(
        cx,
        crate::goals::StepNote {
            form,
            head,
            index,
            before: Some(before.clone()),
            after: after.clone(),
            after_term: None,
            adds: vec![cx.level() - 1],
            rule: None,
            parts: Vec::new(),
            target: None,
            extra: Vec::new(),
        },
    );
}

pub fn check(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    cx.g().machine.budget.nesting(PASS)?;
    let _memo = crate::performs_memo::scope(cx.e, expr);
    let span = expr.span();
    // Every level of a nested expression stands on this frame, so what
    // isn't the check itself is out of line (SW-6776).
    note_before_check(cx, expr, span, expected);
    with_span(cx, span, |cx| {
        if let Some(d) = absurd_for_proposition(cx, expr, expected)? {
            return Err(d);
        }
        let checked = match whole_test(cx, expr, expected) {
            Ok(None) => check_inner(cx, expr, expected),
            Ok(Some(term)) => Ok(term),
            Err(e) => Err(e),
        };
        after_check(cx, (expr, span), expected, checked)
    })
}

/// What [`check`] gives of `expr`, at `span`, once checking it gave `checked`.
#[inline(never)]
fn after_check(
    cx: &mut Ctx,
    (expr, span): (&Expr, Span),
    expected: &Value,
    checked: Result<Term>,
) -> Result<Term> {
    let term = checked.map_err(|e| explain_check_error(cx, expr, expected, e))?;
    note_after_check(cx, span, &term, expected);
    note_map_call(cx, expr, expected);
    crate::proof_chain::note_calc(cx, expr, expected);
    Ok(Term::Loc(span, Rc::new(term)))
}

/// What [`check`] notes before checking `expr`: the goal, for a probe (the
/// check may fail), and the membership lint's candidates.
#[inline(never)]
pub(super) fn note_before_check(cx: &mut Ctx, expr: &Expr, span: Span, expected: &Value) {
    cx.e.note_probe(cx, span, expected, true);
    if matches!(expr, Expr::App(..) | Expr::Binary(BinOp::Eq, ..)) && cx.e.lints_on() {
        crate::membership::note_for_lint(cx, expr, expected);
    }
}

/// The type of a `xs.map f` call, for the lints (`L-SUM-BY` reads whether
/// it is a list of `Nat`s). Noted wherever the call is inferred or checked,
/// so whichever route elaborated it, the note of the elaboration that
/// stands survives: an undone attempt's notes are taken back with it.
pub(super) fn note_map_call(cx: &Ctx, expr: &Expr, ty: &Value) {
    if let Expr::App(f, _) = expr
        && let Expr::Field(_, field, _) = &**f
        && field.text == "map"
    {
        cx.e.note_lint_map_element(field.span, ty);
    }
}

/// What [`check`] notes once `expr` checked as `term`.
#[inline(never)]
pub(super) fn note_after_check(cx: &mut Ctx, span: Span, term: &Term, expected: &Value) {
    cx.e.note_expr(cx, span, expected, true);
    note_value_subject(cx, term, expected);
}

/// The notes [`check`] adds to an error checking `expr` against `expected`.
#[cold]
#[inline(never)]
pub(super) fn explain_check_error(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    e: Diagnostic,
) -> Diagnostic {
    let e = match expr {
        Expr::Var(name) if e.kind == Kind::UnknownName && wants_plain_value(cx, expected) => {
            let call = crate::scope::CallSite {
                argc: Some(0),
                proof: cx.body_wants_proof(),
                value: true,
            };
            let e = cx.e.not_found_with(name, &cx.scope_names(), call);
            crate::dot::no_such_method(cx, name, e)
        }
        _ => e,
    };
    let e = crate::numbers::explain_default(cx, e, &[expected]);
    let e = hidden_function_note(cx, expr, expected, e);
    match crate::new_types::mismatch_note(cx, expr, expected, &e) {
        Some(note) => e.with_note(note),
        None => e,
    }
}

/// Whether `expected` is a type of data, and no computation: not a function,
/// a proposition or an unknown.
fn wants_plain_value(cx: &Ctx, expected: &Value) -> bool {
    let g = cx.g();
    let Ok(Value::Data(d, _)) = force(&g, expected.clone()) else {
        return false;
    };
    g.env.registry().data(Builtin::Comp) != Some(d) && g.data(d).sort() != Sort::Prop
}

/// Notes, for each unknown at the head of `expected`, that it is part of the
/// type of the value `term`: [`E-INSTANCE-UNKNOWN-TYPE`] then suggests
/// annotating that value (`(Set.empty: Set _)`). The term is kept, not
/// rendered, so a checked expression pays only a share, a copy and, the
/// first time for its unknown, the names in scope; the text
/// is made when the error is, at the end of the declaration.
pub(super) fn note_value_subject(cx: &Ctx, term: &Term, expected: &Value) {
    let heads = head_unknowns(cx, expected);
    if heads.is_empty() {
        return;
    }
    for m in heads {
        cx.metas()
            .note_subject(m, term, expected, || cx.shown_names(false).into());
    }
}

/// The unsolved unknowns `v` has at its head: `v` itself where it is one, or
/// the arguments of the type it is. An argument that is a call is left as
/// the call ([`force_solved`](stitchwort_core::value::force_solved)), not
/// computed: this runs on every checked expression, and the type's argument
/// may be a call that takes long to compute (`Big (tower 6 5 % 7)`,
/// SW-7439) for a note that only names the value a type is unknown in.
pub(crate) fn head_unknowns(cx: &Ctx, v: &Value) -> Vec<usize> {
    let g = cx.g();
    let mut out = Vec::new();
    match force(&g, v.clone()) {
        Ok(Value::Neutral(Head::Meta(m), _)) => out.push(m),
        Ok(Value::Data(_, args)) => {
            for arg in args.iter() {
                if let Ok(Value::Neutral(Head::Meta(m), _)) =
                    stitchwort_core::value::force_solved(&g, arg.clone())
                {
                    out.push(m);
                }
            }
        }
        _ => {}
    }
    out
}

/// SW-1498: a type mismatch at a local variable whose name is also that of a
/// function in scope, where the function would have fit: say that the local
/// variable hides the function, since the message would otherwise only show
/// the two types.
pub(super) fn hidden_function_note(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    e: Diagnostic,
) -> Diagnostic {
    if e.code != "E-TYPE-MISMATCH" {
        return e;
    }
    let Expr::Var(name) = expr else {
        return e;
    };
    if cx.lookup(&name.text).is_none() {
        return e;
    }
    let Some((id, key, ty)) = (match cx.e.resolve(&name.text) {
        scope::Resolved::Found {
            key,
            rest,
            global: Global::Def(id),
            ..
        } if rest.is_empty() => Some((id, key.to_string(), cx.g().def(id).ty_value().clone())),
        _ => None,
    }) else {
        return e;
    };
    // The function's implicit arguments are inserted as they would be at a
    // use of it, and solving is undone: this only decides whether to say it.
    let fits = crate::undo::attempt(cx, |cx| {
        let (_, ty) = insert(cx, Term::Def(id), ty)?;
        cx.unify(&ty, expected)
    });
    match fits {
        Ok(Some(true)) => e.with_note(format!(
            "`{}` here is a local variable, and it hides the function `{key}`, which would fit \
             here: rename the local variable to use the function",
            name.text
        )),
        _ => e,
    }
}

/// Whether `d` is the library's `NonEmptyList`, which list literals and list
/// patterns also build and match where it is the expected type
/// (docs/proposals/non-empty-lists.md §7). Not bound until its file loads,
/// and a program that hasn't loaded it can't be expecting one.
pub(crate) fn is_non_empty_list(cx: &Ctx, d: DataId) -> bool {
    cx.g().env.registry().loaded_data(Builtin::NonEmptyList) == Some(d)
}

/// Whether `d` is the library's `Vec`, whose `VNil` and `VCons` list
/// literals and list patterns also build and match where it is the expected
/// type (docs/proposals/vec-literals.md). Not bound until its file loads.
pub(crate) fn is_vec(cx: &Ctx, d: DataId) -> bool {
    cx.g().env.registry().loaded_data(Builtin::Vec) == Some(d)
}

/// Whether a list literal's item is a guarded one, `if c => x`, which the
/// parser makes a spread of a list that is empty when `c` is false.
pub(super) fn guarded_item(item: &Expr) -> bool {
    matches!(item, Expr::Spread(list, _) if matches!(**list, Expr::If { .. }))
}

/// Whether a list literal's item is a comprehension, `for x in xs => e`,
/// which the parser makes a spread of a generator call.
pub(super) fn generated_item(item: &Expr) -> bool {
    matches!(item, Expr::Spread(list, _) if generator_call(list))
}

/// Whether `e` is what a comprehension `[for x in xs => e]` is made into: a
/// call of one of its generator's methods, which users can't write.
pub(super) fn generator_call(e: &Expr) -> bool {
    matches!(e, Expr::App(f, _) if matches!(&**f, Expr::Field(_, name, _) if stitchwort_syntax::ast::generator_method(&name.text).is_some()))
}

/// `E-VEC-LITERAL` for a `for` item, or a whole comprehension, at `span`
/// where a `Vec` is expected.
pub(super) fn vec_for_item(span: Span) -> Diagnostic {
    Diagnostic::error("E-VEC-LITERAL", "a `Vec` literal can't have a `for` item")
        .with_label(
            span,
            "a `Vec`'s length is in its type, and this item's number of items depends on what \
             it runs over",
        )
        .with_note("to keep a vector's length, map over it: `v.map f`")
}

/// The list literal `items` checked against `expected`, a `Vec elem n`, as
/// the constructors it stands for: `[]` is `VNil`, `[x, ..rest]` is `VCons x
/// rest` with `rest` checked as a literal in turn, a final `..v` is `v`, and
/// `[..u, rest]` is `Vec.append u [rest]` ([`vec_append_literal`]).
/// So the term is the one written by hand, checked the same
/// way. Guarded and comprehension items are refused (they make the length
/// depend on a value), as are spreads that aren't a `Vec`.
pub(super) fn vec_literal(
    cx: &mut Ctx,
    items: &[Expr],
    span: Span,
    vec: DataId,
    expected: &Value,
) -> Result<Term> {
    for item in items {
        let Expr::Spread(source, _) = item else {
            continue;
        };
        if guarded_item(item) {
            return Err(Diagnostic::error(
                "E-VEC-LITERAL",
                "a `Vec` literal can't have a guarded item",
            )
            .with_label(
                item.span(),
                "a `Vec`'s length is in its type, and this item is there only when its \
                 condition holds",
            )
            .with_note(
                "build a `List` and convert it with `Vec.fromList`, whose length is the \
                 list's, or give both cases an item, `if c then x else y`",
            ));
        }
        if generated_item(item) {
            return Err(vec_for_item(item.span()));
        }
        // A nested literal has no type of its own to look at (inferred, it is
        // a `List`): it is checked below as a `Vec` literal, which refuses its
        // own wrong items.
        if matches!(**source, Expr::List(..)) {
            continue;
        }
        // Inferred only to look at the type, and undone: the spread is
        // checked below, in order with the items.
        let before = crate::undo::Snapshot::take(cx);
        let found = match infer(cx, source) {
            Ok((_, ty)) => Some(force(&cx.g(), ty)?),
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => None,
        };
        let shown = found.as_ref().map(|ty| cx.show(ty));
        before.restore(cx);
        if let (Some(Value::Data(d, _)), Some(shown)) = (&found, shown)
            && *d != vec
        {
            return Err(Diagnostic::error(
                "E-VEC-LITERAL",
                format!(
                    "a `Vec` literal can only spread a `Vec`, not {}",
                    crate::a_type(&shown)
                ),
            )
            .with_label(source.span(), format!("this is {}", crate::a_type(&shown)))
            .with_note(
                "spread a `Vec`; for a list, `Vec.fromList xs` has length `xs.length`, and \
                 `Vec.ofList n xs` checks it is `n`",
            ));
        }
    }
    vec_length_check(cx, items, expected)?;
    match items {
        [] => Ok(ctor_app(cx, vec, 0, &[], Some(expected))?.0),
        [Expr::Spread(source, _)] => check(cx, source, expected),
        [Expr::Spread(source, _), rest @ ..] => {
            vec_append_literal(cx, source, rest, span, vec, expected)
        }
        [first, rest @ ..] => {
            let tail_span = match rest {
                [] => span,
                [r, ..] => Span {
                    start: r.span().start,
                    ..span
                },
            };
            let tail = Expr::List(rest.to_vec(), tail_span);
            let args = [CtorArg::Pos(first), CtorArg::Pos(&tail)];
            Ok(ctor_app(cx, vec, 1, &args, Some(expected))?.0)
        }
    }
}

/// `[..u, rest]` checked against `expected`, a `Vec elem n`, as
/// `Vec.append u [rest]`: `u` and the literal `[rest]` each against a `Vec
/// elem` of a length still to be found, in that order, then their sum, `k +
/// r`, against `n`. So the term is the hand-written `Vec.append` call's, and
/// lengths are compared as for it: by computation, so `n + Succ m` is `Succ
/// (n + m)` but `n + m` is not `m + n`, which is refused with a note on
/// `Vec.cast`.
pub(super) fn vec_append_literal(
    cx: &mut Ctx,
    source: &Expr,
    rest: &[Expr],
    span: Span,
    vec: DataId,
    expected: &Value,
) -> Result<Term> {
    let Value::Data(_, params) = expected else {
        return Err(cx.error("E-VEC-LITERAL", "expected a `Vec`", "here"));
    };
    let elem = params[0].clone();
    let nat = Value::Data(builtin_data(cx, Builtin::Nat)?, Vec::new().into());
    let side = |cx: &mut Ctx, expr: &Expr| -> Result<(Term, Term)> {
        let length = cx.fresh_meta_of(&nat);
        let ty = Value::Data(vec, vec![elem.clone(), cx.eval(&length)?].into());
        Ok((check(cx, expr, &ty)?, length))
    };
    let (left, left_length) = side(cx, source)?;
    let tail_span = Span {
        start: rest[0].span().start,
        ..span
    };
    let (right, right_length) = side(cx, &Expr::List(rest.to_vec(), tail_span))?;
    let add = builtin_def(cx, Builtin::Add)?;
    let length = Term::app(
        Term::app(Term::Def(add), left_length.clone()),
        right_length.clone(),
    );
    let found = Value::Data(vec, vec![elem.clone(), cx.eval(&length)?].into());
    if !cx.unify(&found, expected)? {
        let found_shown = cx.show(&found);
        let shown = cx.show(expected);
        return Err(Diagnostic::error(
            "E-VEC-LENGTH",
            format!("this list is a `{found_shown}`, but a `{shown}` is expected"),
        )
        .with_label(span, format!("a `{shown}` is expected here"))
        .with_note(
            "lengths are compared by computing, so `n + m` and `m + n` are equal only by \
             `Nat.addComm`: write the spreads in the order of the expected length, or cast \
             the vector, `v.cast (Nat.addComm n m)` for a `v: Vec a (n + m)`",
        ));
    }
    let append = builtin_def(cx, Builtin::VecAppend)?;
    let mut term = Term::Def(append);
    for implicit in [cx.quote_folded(&elem)?, left_length, right_length] {
        term = Term::app_icit(term, implicit, Icit::Implicit);
    }
    Ok(Term::app(Term::app(term, left), right))
}

/// Refuses a `Vec` literal whose count of items can't be the expected
/// length when that is a known number: exactly that many items, or, with
/// spreads, at most that many besides them.
pub(super) fn vec_length_check(cx: &mut Ctx, items: &[Expr], expected: &Value) -> Result<()> {
    let Value::Data(_, params) = expected else {
        return Ok(());
    };
    let Some(wanted) = stitchwort_core::native::as_nat(&cx.g(), &params[1])? else {
        return Ok(());
    };
    let spreads = items
        .iter()
        .filter(|item| matches!(item, Expr::Spread(..)))
        .count();
    let spread = spreads > 0;
    let count = items.len() - spreads;
    let count_big = num_bigint::BigUint::from(count);
    let fits = if spread {
        count_big <= wanted
    } else {
        count_big == wanted
    };
    if fits {
        return Ok(());
    }
    let shown = cx.show(expected);
    let items_text = match count {
        1 => "1 item".to_string(),
        n => format!("{n} items"),
    };
    let message = if spreads == 1 && matches!(items.last(), Some(Expr::Spread(..))) {
        format!("this list has {items_text} before its spread, but a `{shown}` has {wanted}")
    } else if spread {
        format!("this list has {items_text} besides its spreads, but a `{shown}` has {wanted}")
    } else {
        format!("this list has {items_text}, but a `{shown}` has {wanted}")
    };
    Err(cx.error(
        "E-VEC-LENGTH",
        message,
        format!("a `{shown}` is expected here"),
    ))
}

/// The list literal `items` checked against `NonEmptyList elem`: the first
/// item that isn't a spread is the `head`, the items after it are the
/// `tail` (a `List` literal, spreads and all), and spreads before it are a
/// list put in front with `NonEmptyList.prependList`. So `[1, 2]` is
/// `{ head = 1, tail = [2] }` and `[x, ..xs]` is `{ head = x, tail = xs }`.
/// With no such item the literal may be empty, and is refused.
pub(super) fn non_empty_literal(
    cx: &mut Ctx,
    items: &[Expr],
    span: Span,
    non_empty: DataId,
    elem: &Value,
) -> Result<Term> {
    let list_ty = Value::Data(builtin_data(cx, Builtin::List)?, vec![elem.clone()].into());
    let expected = Value::Data(non_empty, vec![elem.clone()].into());
    let Some(first) = items.iter().position(|i| !matches!(i, Expr::Spread(..))) else {
        if items.is_empty() {
            return Err(cx
                .error(
                    "E-NONEMPTY-EMPTY",
                    "a `NonEmptyList` can't be empty",
                    format!(
                        "this is empty, but a `{}` has at least one element",
                        cx.show(&expected)
                    ),
                )
                .with_note("write at least one item, or use a `List`"));
        }
        if let Some(term) = spreads_around_non_empty(cx, items, span, non_empty, elem)? {
            return Ok(term);
        }
        // The spreads are checked as a list's would be, so a mistake in
        // one is reported as it would be there.
        check_inner(cx, &Expr::List(items.to_vec(), span), &list_ty)?;
        let mut error = cx.mismatch(&expected, &list_ty).with_note(
            "every item here is a spread, and the lists spread may all be empty: a \
             `NonEmptyList` literal needs an item of its own, as in `[x, ..xs]`; for a list \
             known not to be empty, write `xs.toNonEmpty`",
        );
        if items.iter().any(guarded_item) {
            error = error.with_note(
                "a guarded item, `if c => x`, counts as a spread here: when `c` is false it \
                 is empty",
            );
        }
        if items.iter().any(generated_item) {
            error = error.with_note(
                "an item `for x in xs => e` counts as a spread here: when `xs` is empty, or \
                 its conditions drop every element, it is empty",
            );
        }
        return Err(error);
    };
    // Checked in the order written, so a number literal in an early item
    // can wait for a later one to say the element type (K4). The
    // synthesized lists are checked without `check`'s location and note,
    // which are the whole literal's.
    let prefix = if first > 0 {
        Some(check_inner(
            cx,
            &Expr::List(items[..first].to_vec(), span),
            &list_ty,
        )?)
    } else {
        None
    };
    let head = check(cx, &items[first], elem)?;
    let tail = check_inner(cx, &Expr::List(items[first + 1..].to_vec(), span), &list_ty)?;
    let built = Term::ctor(non_empty, 0, vec![head, tail]);
    let Some(prefix) = prefix else {
        return Ok(built);
    };
    let prepend = cx
        .g()
        .env
        .registry()
        .loaded_def(Builtin::NonEmptyListPrependList)
        .ok_or_else(|| missing_builtin(cx, Builtin::NonEmptyListPrependList))?;
    let prepend = Term::app_icit(Term::Def(prepend), cx.quote_folded(elem)?, Icit::Implicit);
    Ok(Term::app(Term::app(prepend, prefix), built))
}

/// The spread `..e` in a list literal of type `expected`, a `List elem`:
/// `e` itself if it is such a list, as checked against it, and otherwise
/// the list of its items through its type's `ToList` instance
/// ([`to_list_by_instance`]): `..opt`, `..set`, `..nel`.
pub(super) fn spread(cx: &mut Ctx, e: &Expr, expected: &Value, elem: &Value) -> Result<Term> {
    let before = crate::undo::Snapshot::take(cx);
    let error = match check(cx, e, expected) {
        Ok(term) => return Ok(term),
        Err(error) if error.code == "E-TYPE-MISMATCH" => error,
        Err(error) => return Err(error),
    };
    let said = before.restore_saying(cx);
    let through = crate::undo::transaction(cx, |cx| match infer(cx, e) {
        Ok((term, ty)) => to_list_by_instance(cx, term, &ty, elem),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(None),
    })?;
    if let Some(term) = through {
        return Ok(term);
    }
    let before = crate::undo::Snapshot::take(cx);
    let ty = match infer(cx, e) {
        Ok((_, ty)) => Some(force(&cx.g(), ty)?),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => None,
    };
    let note = match &ty {
        Some(ty) => not_spread_note(cx, ty, &list_of(cx, elem)?)?,
        None => None,
    };
    before.restore(cx);
    said.again(cx);
    if let Some(note) = note {
        return Err(error.with_note(note));
    }
    let error = error.with_note(format!(
        "after `..` comes a list, a `{}`, or a container whose type has a `ToList` instance \
         (`Option`, `NonEmptyList`, `Array`, `Vec`, `Set`, `Bag`, `Map`), whose items are \
         spread; to add an item to the list, write it without the `..`",
        cx.show(expected)
    ));
    if let Some(ty @ Value::Neutral(Head::Var(..), _)) = &ty {
        // A type variable: the dictionary a caller supplies is a parameter.
        let shown = cx.show(ty);
        return Err(error.with_note(format!(
            "`{shown}` is a type variable, so `..` can't read its items without a `ToList` \
             dictionary in scope; take one as a parameter, `[auto d: ToList {shown} {}]`",
            cx.show(elem)
        )));
    }
    Err(match ty.as_ref().and_then(|ty| own_data(cx, ty)) {
        Some(name) => error.with_note(format!(
            "`{name}` spreads once it has an instance, such as `instance \
             {name}.instToList: ToList {name} Item := {{ toList = … }}`"
        )),
        None => error,
    })
}

/// The name of `ty`'s data type, if it is one declared outside the library:
/// one a program may give an instance of a library interface.
pub(crate) fn own_data(cx: &Ctx, ty: &Value) -> Option<String> {
    let Value::Data(d, _) = ty else {
        return None;
    };
    let key = cx.e.data_key(*d);
    let library = key
        .strip_prefix(crate::scope::STD)
        .is_some_and(|rest| rest.starts_with('.'));
    (!library).then(|| cx.g().data(*d).name().to_string())
}

/// `List elem`.
pub(super) fn list_of(cx: &Ctx, elem: &Value) -> Result<Value> {
    Ok(Value::Data(
        builtin_data(cx, Builtin::List)?,
        vec![elem.clone()].into(),
    ))
}

/// Why a container of type `ty` (forced) doesn't spread into, or isn't read
/// by a comprehension as, a `wanted` (a `List`), where the general rule
/// would mislead: a `Text`, which has no `ToList` instance on purpose, or a
/// type that has one but lists items of another type. `None` otherwise.
pub(crate) fn not_spread_note(cx: &mut Ctx, ty: &Value, wanted: &Value) -> Result<Option<String>> {
    let Value::Data(d, _) = ty else {
        return Ok(None);
    };
    if cx.g().env.registry().loaded_data(Builtin::Text) == Some(*d) {
        return Ok(Some(
            "a `Text` isn't taken as a list of its characters unasked: write `t.chars` for \
             its `Char`s"
                .to_string(),
        ));
    }
    let Some(to_list) = crate::interfaces::library_interface(cx.e, "Std.ToList") else {
        return Ok(None);
    };
    // A list of other items is the plain mismatch.
    if *d == builtin_data(cx, Builtin::List)?
        || !crate::interfaces::instance_ready(cx.e, to_list, *d)
    {
        return Ok(None);
    }
    Ok(Some(format!(
        "a `{}` gives its items through its `ToList` instance, but they aren't the items of \
         a `{}`",
        cx.show(ty),
        cx.show(wanted)
    )))
}

/// `term`, of type `ty`, as the `List item` of its items, through `ty`'s
/// `ToList` instance (docs/proposals/type-former-interfaces.md, "How this
/// feeds SW-6037"): what a spread `..e` and a comprehension source read
/// where `e` isn't a list. At a global instance this is the type's own
/// function applied (`Set.toList [k] [o] e`, the term `e.toList` gives, so a
/// spread costs no more than writing that); in generic code, `ToList.toList`
/// with the dictionary in scope. `None`, with nothing done, where `ty` is a
/// `List`, isn't known yet, or has no instance.
pub(crate) fn to_list_by_instance(
    cx: &mut Ctx,
    term: Term,
    ty: &Value,
    item: &Value,
) -> Result<Option<Term>> {
    let Some(to_list) = crate::interfaces::library_interface(cx.e, "Std.ToList") else {
        return Ok(None);
    };
    let list = builtin_data(cx, Builtin::List)?;
    let has_instance = match force(&cx.g(), ty.clone())? {
        Value::Data(d, _) if d == list => false,
        Value::Data(d, _) => crate::interfaces::instance_ready(cx.e, to_list, d),
        Value::Neutral(Head::Var(..), _) => crate::interfaces::local_dictionary(cx, to_list)?,
        _ => false,
    };
    if !has_instance {
        return Ok(None);
    }
    let params = [ty.clone(), item.clone()];
    crate::undo::attempt(cx, |cx| {
        crate::interfaces::method_call_at(cx, to_list, "toList", &params, vec![term], None)
    })
}

/// The literal `items`, all spreads, against `NonEmptyList elem`, if one of
/// them is a `NonEmptyList`: it is non-empty whatever the others are, so
/// `[..xs, ..nel, ..ys]` is `NonEmptyList.prependList xs
/// (NonEmptyList.appendList nel ys)`, the spreads around the first
/// `NonEmptyList` checked as a list's. `None`, with nothing done, if none
/// is one; a spread whose type isn't known yet isn't taken to be one.
pub(super) fn spreads_around_non_empty(
    cx: &mut Ctx,
    items: &[Expr],
    span: Span,
    non_empty: DataId,
    elem: &Value,
) -> Result<Option<Term>> {
    let mut found = None;
    for (i, item) in items.iter().enumerate() {
        let Expr::Spread(e, _) = item else {
            continue;
        };
        // Inferred only to look at the type, and undone: the item is
        // checked again below, in order with the others.
        let before = crate::undo::Snapshot::take(cx);
        let is_non_empty = match infer(cx, e) {
            Ok((_, ty)) => {
                matches!(force(&cx.g(), ty), Ok(Value::Data(d, _)) if d == non_empty)
            }
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => false,
        };
        before.restore(cx);
        if is_non_empty {
            found = Some(i);
            break;
        }
    }
    let Some(k) = found else {
        return Ok(None);
    };
    let Expr::Spread(nel, _) = &items[k] else {
        unreachable!("found among the spreads")
    };
    let list_ty = Value::Data(builtin_data(cx, Builtin::List)?, vec![elem.clone()].into());
    let expected = Value::Data(non_empty, vec![elem.clone()].into());
    let elem_term = cx.quote_folded(elem)?;
    let prefix = match k {
        0 => None,
        _ => Some(check_inner(
            cx,
            &Expr::List(items[..k].to_vec(), span),
            &list_ty,
        )?),
    };
    let mut term = check(cx, nel, &expected)?;
    if k + 1 < items.len() {
        let suffix = check_inner(cx, &Expr::List(items[k + 1..].to_vec(), span), &list_ty)?;
        let append = builtin_def(cx, Builtin::NonEmptyListAppendList)?;
        let append = Term::app_icit(Term::Def(append), elem_term.clone(), Icit::Implicit);
        term = Term::app(Term::app(append, term), suffix);
    }
    if let Some(prefix) = prefix {
        let prepend = builtin_def(cx, Builtin::NonEmptyListPrependList)?;
        let prepend = Term::app_icit(Term::Def(prepend), elem_term, Icit::Implicit);
        term = Term::app(Term::app(prepend, prefix), term);
    }
    Ok(Some(term))
}

/// A piece of a list literal: a run of items, or one `..xs`.
pub(super) enum ListPart {
    Items(Vec<Term>),
    Spread(Term),
}

pub(super) fn check_inner(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    if let Expr::Field(_, field, _) = expr
        && field.text == "read"
    {
        cx.e.decl.builds.borrow_mut().wanted = Some((field.span, expected.clone()));
    }
    let forced = match check_special(cx, expr, expected)? {
        Special::Done(term) => return Ok(term),
        Special::Value(forced) => forced,
    };
    // Where a type is expected, a name written as a type is the type, also
    // when its constructor has the same name (a `new` type's argument of
    // another type: `Option (Tagged Nat)`).
    if let Value::Sort(_) = forced {
        let marked = type_names(expr, &mut cx.e.decl.type_names.borrow_mut());
        if marked > 0 {
            let checked = check_value(cx, expr, &forced, expected);
            let kept = cx.e.decl.type_names.borrow().len() - marked;
            cx.e.decl.type_names.borrow_mut().truncate(kept);
            return checked;
        }
    }
    if !effects::comp_headed(cx, &forced) {
        return check_value(cx, expr, &forced, expected);
    }
    check_comp_value(cx, expr, forced, expected)
}

/// What [`check_special`] found.
pub(super) enum Special {
    /// The expression, checked.
    Done(Term),
    /// The expected type, forced (but a membership may be left as written):
    /// a plain value is expected, for [`check_value`].
    Value(Value),
}

/// The forms [`check_inner`] handles before checking a plain value, and
/// the forcing of the expected type. Out of line, so that the frame every
/// nested check stands on doesn't hold their locals.
#[inline(never)]
pub(super) fn check_special(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Special> {
    if let Some(term) = special_as_written(cx, expr, expected)? {
        return Ok(Special::Done(term));
    }
    let named = expected;
    let expected = cx.form(expected)?;
    if let Some(term) = special_former(cx, expr, &expected)? {
        return Ok(Special::Done(term));
    }
    effects::value_beside_unrun(cx, expr, named)?;
    if let Some(term) = comp_special(cx, expr, &expected)? {
        return Ok(Special::Done(term));
    }
    if let Some(term) = performing_special(cx, expr, &expected, named)? {
        return Ok(Special::Done(term));
    }
    name_unknown_type(cx, expr, named)?;
    match written_membership(cx, expr, named)? {
        Some(written) => Ok(Special::Value(written)),
        None => Ok(Special::Value(expected)),
    }
}

/// The forms of [`check_special`] that go by the expected type as written.
#[inline(never)]
fn special_as_written(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    if let Expr::Var(name) = expr
        && name.text == crate::equations::PROBE
    {
        return Ok(Some(crate::equations::probe(cx, expected, name.span)));
    }
    // Before forcing: a walk reads its family off the goal as written.
    if let Expr::Walk(..) = expr {
        return crate::lift::inside_proof(cx, expected, |cx| {
            crate::walk::check_walk(cx, expr, expected)
        })
        .and_then(|t| crate::lift::lift_proof(cx, t, expected))
        .map(Some);
    }
    if let Expr::Interpolated(text, _) = expr {
        let term = check_inner(cx, text, expected)?;
        cx.e.note_expr(cx, text.span(), expected, true);
        return Ok(Some(term));
    }
    if let Expr::App(..) = expr
        && let Some(rewritten) = records::brace_arguments(cx, expr)?
    {
        return check_inner(cx, &rewritten, expected).map(Some);
    }
    if let Expr::App(..) = expr
        && let Some((d, c, fields)) = records::named_ctor_call(cx, expr)?
    {
        let built = crate::defaults::ctor_with_defaults(cx, d, c, &fields, Some(expected))?;
        return Ok(Some(built.0));
    }
    Ok(None)
}

/// [`check_special`] of a name that is a type constructor's, or in the body
/// of a case of a divergence, where `expected` is forced.
#[inline(never)]
fn special_former(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    // A type's name on its own where a type constructor is expected:
    // `Monad Option`.
    if let Value::Pi(_, Icit::Explicit, dom, ..) = expected
        && matches!(force(&cx.g(), (**dom).clone())?, Value::Sort(_))
        && let Some((term, found)) = crate::data_auto::type_former(cx, expr)?
    {
        return compare(cx, term, &found, expected)
            .map(Some)
            .map_err(|e| crate::data_auto::former_mismatch(cx, expr, expected, e));
    }
    if let Some(error) = crate::data_auto::former_as_function(cx, expr, expected)? {
        return Err(error);
    }
    if let Some(error) = crate::data_auto::partly_applied(cx, expr, expected)? {
        return Err(error);
    }
    crate::matching::check_clause_result(cx, expr, expected)?;
    if cx.e.divergence_case_body() {
        let (term, found) = infer_unrun(cx, expr)?;
        let (term, found) = insert(cx, term, found)?;
        return compare(cx, term, &found, expected).map(Some);
    }
    Ok(None)
}

/// The membership `named`, as written, where `expr` proves it from that form.
///
/// `byDecision` for a membership in a written list: its `p` is solved
/// with the membership, which `auto` decides far faster than the chain of
/// equations it computes to (`auto.rs`, `decide_listed_membership`). And
/// `arithmetic` for one in a range with numbers for ends, `x ∈ 1 ..= 31`,
/// which it proves from the two bounds, not from that chain. So does
/// `byFacts`, for a range only.
#[inline(never)]
fn written_membership(cx: &mut Ctx, expr: &Expr, named: &Value) -> Result<Option<Value>> {
    let g = cx.g();
    if (matches!(expr, Expr::Var(name) if !name.text.starts_with(char::is_uppercase))
        || matches!(expr, Expr::Omega { .. } | Expr::Facts(_)))
        && let written @ Value::Call(id, ..) =
            stitchwort_core::value::force_solved(&g, named.clone())?
        && g.env.registry().is_def(Builtin::ListMem, id)
        && (!matches!(expr, Expr::Facts(_)) || crate::omega::is_range_member(cx, &written)?)
    {
        return Ok(Some(written));
    }
    Ok(None)
}

/// [`check_special`] where a computation in a row of abilities is
/// expected: computation mode, or `None` to check `expr` as a value. Out of
/// line: its locals take stack only where a computation is expected.
#[inline(never)]
pub(super) fn comp_special(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    // A computation in a row of abilities: computation mode.
    if !matches!(expr, Expr::Hole(_) | Expr::Goal(_) | Expr::Missing(_))
        && let Some(parts) = boxed_comp_parts(cx, expected)?
    {
        // While its results are unknown (`Comp NoOp ?r Nat`), a computation
        // of its own (`c : Comp NoOp r Nat`) is passed as it is, and decides
        // them; anything else is a computation in the row, whose results
        // are then the row's (SW-851).
        if effects::results_unsettled(cx, expected)?
            && matches!(
                expr,
                Expr::Var(_) | Expr::App(..) | Expr::Field(..) | Expr::Pipe(..)
            )
            && let Some(term) = passed_as_it_is(cx, expr, expected)?
        {
            return Ok(Some(term));
        }
        if effects::settle_results(cx, expected)? {
            return effects::comp_check_written(cx, expr, &parts.0, &parts.1).map(Some);
        }
    }
    Ok(None)
}

/// [`effects::comp_parts`] on the heap: nested computations stand on
/// [`comp_special`]'s frame.
#[inline(never)]
fn boxed_comp_parts(cx: &Ctx, expected: &Value) -> Result<Option<Box<(effects::Row, Value)>>> {
    Ok(effects::comp_parts(cx, expected)?.map(Box::new))
}

/// `expr`, if it is a computation of the type `expected` itself.
#[inline(never)]
fn passed_as_it_is(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    crate::undo::attempt(cx, |cx| {
        let (term, found) = infer_unrun(cx, expr)?;
        let (term, found) = insert(cx, term, found)?;
        if effects::is_comp_type(cx, &found)? && cx.unify(&found, expected)? {
            effects::note_passed(cx, &found, expected);
            Ok(term)
        } else {
            Err(cx.error("E-TYPE-MISMATCH", "not passed as it is", "here"))
        }
    })
}

/// [`check_special`] where `expr` may perform operations: passed as it is,
/// or checked as a value first and run if that fails; `None` if it can't
/// perform any.
#[inline(never)]
pub(super) fn performing_special(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Option<Term>> {
    let performs = effects::may_perform_at(cx, expr, Some(expected))?;
    effects::note_unjudged_type(cx, expr, expected)?;
    if performs {
        // A computation where a computation whose row isn't known yet is
        // expected (`Effect.bind c k`'s `c`): passed as it is, not run
        // (stage 0 of docs/proposals/effect-polymorphism.md).
        if matches!(
            expr,
            Expr::Var(_) | Expr::App(..) | Expr::Field(..) | Expr::Pipe(..)
        ) && effects::is_comp_type(cx, expected)?
        {
            let (term, found) = infer_unrun(cx, expr)?;
            let (term, found) = insert(cx, term, found)?;
            return compare(cx, term, &found, expected).map(Some);
        }
        return crate::known_arms::failing_once(cx, expr, Some(named), |cx| {
            plain_or_run(cx, expr, expected, named)
        })
        .map(Some);
    }
    Ok(None)
}

/// `expr`, which may perform operations, checked as a value first and run if
/// that fails.
fn plain_or_run(cx: &mut Ctx, expr: &Expr, expected: &Value, named: &Value) -> Result<Term> {
    let plain = |cx: &mut Ctx| Ok((check_value(cx, expr, expected, named)?, expected.clone()));
    match pure_first(cx, expr, Some(expected), plain)? {
        PureFirst::Done((term, _)) => Ok(term),
        PureFirst::Run(Some(e)) if effects::runs_as_plain(cx, expr, (expected, named), &e)? => {
            Err(e)
        }
        PureFirst::Run(plain_error) => {
            let _noted = (plain_error.as_ref()).map(|e| crate::progress::retrying(cx.e, e));
            let noted = cx.e.attempt.branch_errors.borrow().len();
            run_after_plain(cx, expr, Some(expected), plain_error.as_ref())
                .map(|(term, _)| term)
                .map_err(|e| PureFirst::error(cx, plain_error, e, noted))
        }
    }
}

/// [`check_value`] against `expected`, a forced `Comp` type, with the
/// computation's error frame.
#[inline(never)]
pub(super) fn check_comp_value(
    cx: &mut Ctx,
    expr: &Expr,
    expected: Value,
    named: &Value,
) -> Result<Term> {
    crate::queue::framed(
        cx,
        |cx| check_value(cx, expr, &expected, named),
        |_| CompFrame {
            expected: expected.clone(),
        },
    )
}

/// A value checked against a `Comp` type, as an error frame (D2091): a
/// `Comp` whose results aren't its row's is a data type, not a computation
/// in the row (SW-851), and a value that didn't fit is told why, also when
/// a check inside it waits and fails later.
pub(super) struct CompFrame {
    expected: Value,
}

impl crate::queue::ErrorFrame for CompFrame {
    fn map(&self, cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        if e.code != "E-TYPE-MISMATCH" {
            return e;
        }
        match effects::foreign_results_notes(cx, &self.expected) {
            Ok(notes) => notes.into_iter().fold(e, |e, n| e.with_note(n)),
            // Out of resources: that is the error, as before.
            Err(fatal) => fatal,
        }
    }
}

/// A variable whose type isn't known yet, checked against a type that names
/// a definition (`free` against `FreeSpace` in `FreeSpace.moveFile free
/// file`, `free` a lambda's parameter): its type is solved with the name
/// before [`check_inner`] forces the expected type to what it unfolds to
/// (`Map Nat (Set Nat)`), so a later `free.moveFile` still looks in
/// `FreeSpace` (SW-846; place 3 of docs/proposals/alias-functions.md). Only
/// for an unknown type: the solution is the same type either way, with its
/// name kept.
pub(super) fn name_unknown_type(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<()> {
    let Expr::Var(name) = expr else {
        return Ok(());
    };
    if cx.local(&name.text)?.is_some() {
        return Ok(());
    }
    let Some(level) = cx.lookup(&name.text) else {
        return Ok(());
    };
    let g = cx.g();
    let found = cx.types[level].clone();
    if !matches!(
        stitchwort_core::value::force_solved(&g, found.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return Ok(());
    }
    let named = stitchwort_core::value::force_solved(&g, expected.clone())?;
    if matches!(named, Value::Call(..)) {
        // Only a better name for the same type: if it doesn't unify, the
        // ordinary check below reports the mismatch.
        crate::undo::attempt(cx, |cx| crate::undo::unify(cx, &found, &named))?;
        return Ok(());
    }
    // An unknown that a name was only noted for (`same counts` against
    // `Counts`): the variable's type gets the note too.
    name_unknown(cx, &found, expected)
}

/// Notes `named`'s name for `found`, a type not known yet, where `named` is
/// an alias (`Counts`) or an unknown with a noted name, before `found` is
/// solved with what that unfolds to (`List Nat`): `same counts` against
/// `Counts` notes it for `same`'s `a`, and then for `counts`'s type, so a
/// lambda parameter of that type still finds `Counts.size` (SW-858). Unlike
/// [`name_unknown_type`], only a note (`Elaborator::meta_names`), read by dot
/// notation: the solution, and so every term, keeps the unfolded type
/// (D2092), so hidden type arguments, hashes and the built-in shape checks
/// are unchanged.
pub(super) fn name_unknown(cx: &mut Ctx, found: &Value, named: &Value) -> Result<()> {
    let g = cx.g();
    let Value::Neutral(Head::Meta(m), _) = stitchwort_core::value::force_solved(&g, found.clone())?
    else {
        return Ok(());
    };
    let name = match stitchwort_core::value::force_solved(&g, named.clone())? {
        call @ Value::Call(..) => call,
        _ => match crate::dot::meta_name(cx, named)? {
            Some(name) => name,
            None => return Ok(()),
        },
    };
    cx.e.attempt.meta_names.borrow_mut().push((m, name));
    Ok(())
}

/// Adds a note when a lambda's first parameter is named `fun`: Lean writes
/// `fun x => e`, which Stitchwort reads as a two-parameter lambda whose
/// parameters are `fun` and `x`.
pub(super) fn fun_parameter_note(cx: &Ctx, names: &[AstName], error: Diagnostic) -> Diagnostic {
    if names.len() > 1 && names[0].text == "fun" && cx.lookup("fun").is_none() {
        error.with_note(
            "`fun x => …` is a lambda with parameters `fun` and `x`: in Stitchwort a lambda is \
             written `x => …`, with no `fun`",
        )
    } else {
        error
    }
}

/// A lambda with parameters `names` where the expected type is still an
/// unknown (a constructor's argument with nothing said about its type
/// yet): there is no type to name, so the message says which parameters'
/// types to write. The code and kind are a mismatch's, as when the expected
/// type is known not to be a function, so the paths that try an argument
/// again treat it as they did.
#[cold]
#[inline(never)]
fn lambda_type_unknown(cx: &Ctx, names: &[AstName]) -> Diagnostic {
    // A pattern parameter is named `%arg…`.
    let nameable = names
        .iter()
        .all(|name| !name.text.starts_with('%') && name.text != "_");
    let (title, annotated) = match names {
        [name] if nameable => (
            format!("the type of `{}` isn't known here", name.text),
            format!("`({}: …) => …`", name.text),
        ),
        _ if nameable => {
            let quoted: Vec<String> = names.iter().map(|n| format!("`{}`", n.text)).collect();
            let (last, others) = quoted.split_last().expect("a lambda has parameters");
            let typed: Vec<String> = names.iter().map(|n| format!("({}: …)", n.text)).collect();
            (
                format!(
                    "the types of {} and {last} aren't known here",
                    others.join(", ")
                ),
                format!("`{} => …`", typed.join(" ")),
            )
        }
        _ => (
            "the types of this function's parameters aren't known here".to_string(),
            "`(x: …) => …`".to_string(),
        ),
    };
    cx.error(
        "E-TYPE-MISMATCH",
        title,
        format!("write the types of this function's parameters: {annotated}"),
    )
    .with_note(
        "a function's parameters take their types from the type expected where it is written, \
         and nothing has said what that is yet: what comes after it isn't looked at first",
    )
    .with_parameters_unknown()
}

/// A lambda checked against `expected`, which isn't a function type: an
/// error, unless `expected` is a test fact whose reading is a function
/// type and the lambda builds it (`build.rs`). Apart from `check_value`,
/// whose frame every nested expression pays for.
#[inline(never)]
pub(super) fn lambda_not_function(
    cx: &mut Ctx,
    expr: &Expr,
    names: &[AstName],
    span: Span,
    expected: &Value,
) -> Result<Term> {
    // A getter section where the library's `FieldOf` is expected is the
    // field itself (`field_value.rs`).
    if expr.section_name().is_some()
        && let Some(term) = crate::field_value::section(cx, expr, expected)?
    {
        return Ok(term);
    }
    let shadowed = shadowing_lambda(cx, names, span)?;
    let unknown =
        expr.section_name().is_none() && matches!(expected, Value::Neutral(Head::Meta(_), _));
    let error = if unknown {
        lambda_type_unknown(cx, names)
    } else if matches!(expected, Value::Neutral(Head::Meta(_), _)) {
        cx.error(
            "E-TYPE-MISMATCH",
            "type mismatch",
            "this is a function, and nothing says yet what type is expected here",
        )
    } else {
        cx.error(
            "E-TYPE-MISMATCH",
            "type mismatch",
            format!(
                "this is a function, but the expected type is `{}`",
                cx.show(expected)
            ),
        )
    };
    let error = if names.len() == 1 && names[0].text == SECTION && cx.lookup(SECTION).is_some() {
        // A section inside the body of another section.
        error.with_note(
            "a section's argument is used once, at the start of the expression: to \
                 use it twice, write the lambda, as in `x => x.f || x.g`",
        )
    } else {
        error
    };
    let error = match crate::field_value::not_function_note(cx, expr, expected)? {
        Some(note) => error.with_note(note),
        None => error,
    };
    let error = match crate::field_value::wrapped_field_note(cx, expr, expected)? {
        Some(note) => error.with_note(note),
        None => error,
    };
    let error = shadow_note(error, shadowed.as_ref());
    if expr.section_name().is_some() {
        return Err(error);
    }
    // A test fact whose reading is a function type, built from the
    // lambda (`build.rs`).
    crate::build::lambda(cx, span, names[0].span, expected, error, |cx, reading| {
        check_inner(cx, expr, reading)
    })
}

/// [`check_inner`] once it's known that `expr` isn't run as a whole, against
/// a forced `expected` that isn't a computation.
pub(crate) fn check_value(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let written = matches!(named, Value::Call(..)).then(|| named.clone());
    let outer = cx.e.decl.written_expected.replace(written);
    // A tactic goes straight to its check, not through
    // [`check_value_against`]'s frame: a `cases` splits by checking `cases`
    // again in every case, so each level of its splits stood on that frame
    // (SW-6809). Only an implicit `Π` takes a tactic elsewhere there (the
    // lints and the `&&`/`||`/`!` forms it tries first are never tactics).
    let tactic = matches!(
        expr,
        Expr::Rewrite { .. }
            | Expr::Omega { .. }
            | Expr::Cases { .. }
            | Expr::Facts(..)
            | Expr::Ring { .. }
    ) && !matches!(expected, Value::Pi(_, icit, ..) if icit.is_implicit());
    let checked = std::ptr::from_ref(expr) as usize;
    let outer_checked = cx.e.decl.call_checked.replace(checked);
    let mark = cx.mark();
    let result = if tactic {
        tactic_against(cx, expr, expected, named)
    } else {
        check_value_against(cx, expr, expected, named)
    };
    cx.e.decl.call_checked.set(outer_checked);
    *cx.e.decl.written_expected.borrow_mut() = outer;
    match result {
        Err(e) if crate::left_out::may_explain(expr) => Err(crate::left_out::explained(
            cx,
            (expr, mark),
            e,
            |cx, call| crate::left_out::check_whole(cx, call, expected, named),
        )),
        result => result,
    }
}

/// The lints [`check_value_against`] notes from the expected type: a list
/// that can't be empty, a `Vec`, a set.
#[inline(never)]
pub(super) fn note_expected_lints(cx: &mut Ctx, expr: &Expr, expected: &Value) {
    let g = cx.g();
    if let (Expr::App(f, _), Value::Data(d, _)) = (expr, expected)
        && matches!(&**f, Expr::Var(n) if n.text.ends_with("singleton"))
        && is_non_empty_list(cx, *d)
    {
        cx.e.note_lint_non_empty_expected(expr.span());
    }
    if let Value::Data(d, params) = expected {
        if matches!(expr, Expr::Var(_) | Expr::App(..)) && params.len() == 2 && is_vec(cx, *d) {
            cx.e.note_lint_vec_expected(expr.span());
        }
        if crate::lint::non_empty_record(expr).is_some() && is_non_empty_list(cx, *d) {
            cx.e.note_lint_non_empty_expected(expr.span());
        }
        if crate::lint::set_operator_parts(expr).is_some() && **g.data(*d).path() == *"Std.Set" {
            cx.e.note_lint_set_expected(expr.span());
        }
    }
}

/// `expr`, a `&&`, `||` or `!` form, checked as one, or `None` if it isn't
/// one.
#[inline(never)]
pub(super) fn logic_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    match crate::logic::classify(cx, expr) {
        Some(logic) => crate::logic::check_against(cx, logic, expected).map(Some),
        None => Ok(None),
    }
}

/// [`check_value`] with the type as written kept for [`Ctx::mismatch`].
///
/// Every level of a nested expression stands on this function's frame, so the
/// forms that nest most, a lambda, a `match` and what is inferred
/// ([`fallback_named`]), are checked from here, and any other from
/// [`form_against`]'s frame (the playground's stack is small: WebKit's 192
/// KiB guard, SW-6776, SW-9233).
#[inline(never)]
pub(super) fn check_value_against(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    match (expr, expected) {
        // Implicit parameters are introduced first.
        (_, Value::Pi(_, icit, ..)) if icit.is_implicit() => {}
        (Expr::Match { .. }, _) => {
            return crate::matching::check_match_named(cx, expr, expected, named);
        }
        (Expr::Lam(..), Value::Pi(..)) => return function_against(cx, expr, expected),
        _ => {}
    }
    match form_against(cx, expr, expected, named)? {
        Some(term) => Ok(term),
        None => fallback_named(cx, expr, expected, named),
    }
}

/// The lambda `expr` against the function type `expected`, whose parameter is
/// explicit.
fn function_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let (Expr::Lam(names, body, span), Value::Pi(_, _, dom, cod, _)) = (expr, expected) else {
        unreachable!("called on a lambda and a function type")
    };
    let checked = |cx: &mut Ctx| {
        cx.in_lambda(|cx| lambda_against(cx, expr, (names, body, *span), dom, cod, expected))
    };
    // A `?` in it shows the statement as it is written there.
    if cx.statement.is_some() || !cx.statement_params.is_empty() {
        checked(cx)
    } else {
        crate::known_arms::failing_once(cx, expr, Some(expected), checked)
    }
}

/// [`check_value_against`] by the form of `expr` and of `expected`; `None` for
/// an expression that is inferred, and its type compared. The arms that need
/// more than a call are out of line: each one's locals take stack only when
/// that arm runs.
#[inline(never)]
fn form_against(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Option<Term>> {
    let g = cx.g();
    let expected = expected.clone();
    if let Some(term) = logic_against(cx, expr, &expected)? {
        return Ok(Some(term));
    }
    note_expected_lints(cx, expr, &expected);
    let checked = match (expr, &expected) {
        (Expr::Unit(_), Value::Sort(_)) => unit_type(cx, &expected),
        // `()` where a proof of the proposition `Unit` is wanted is its one
        // proof, `Trivial`.
        (Expr::Unit(_), Value::Data(d, _)) if g.env.registry().is_data(Builtin::Unit, *d) => {
            trivial(cx)
        }
        (Expr::Hole(_), _) => hole_against(cx, &expected),
        (Expr::Goal(_), _) => Ok(crate::goals::hole_named(cx, &expected, named)),
        (Expr::Missing(_), _) => Ok(crate::goals::error_hole(cx, &expected)),
        // The body is checked against the goal as written, which `check`
        // forces again, so a `match` at its end still sees a call of a
        // `Prop` definition folded ([`crate::matching::check_match_named`]).
        (Expr::LocalDefs { defs, body, .. }, _) => {
            crate::local::around(cx, defs, |cx| check(cx, body, named))
        }
        (
            Expr::Let {
                name,
                ty,
                value,
                body,
                ..
            },
            _,
        ) => pure_let_term(cx, name, ty.as_deref(), value, body, named),
        // `(A, B)` where a type is expected is `Pair A B`, and `(a, b)` where
        // a pair is expected is `MkPair a b`.
        (Expr::Tuple(a, b, _), Value::Sort(_)) => tuple_type(cx, a, b, &expected),
        (Expr::Tuple(a, b, _), Value::Data(d, params))
            if *d == builtin_data(cx, Builtin::Pair)? =>
        {
            pair_literal(cx, a, b, params)
        }
        // A tuple where a test fact is expected builds what the test reads
        // as, as `Both` does: `(pa, pb, pc)` for `(a && b && c) = True`.
        (Expr::Tuple(..), Value::Eq(..))
            if let Some(term) = tuple_reading(cx, expr, &expected)? =>
        {
            Ok(term)
        }
        // `(p, q)` where a proof of `p ∧ q` or `∃ (x: T) => p x` is wanted
        // is `Both p q` or `Witness p q` (docs/proposals/proof-tuples.md).
        (Expr::Tuple(..), Value::Data(d, _)) if proof_chain(cx, *d).is_some() => {
            proof_tuple(cx, expr, &expected)
        }
        // A tuple can't be a known data type that isn't a pair or a proof.
        // The type is right here, so say so rather than asking which `∃` it
        // proves, and say how that type is written
        // (docs/proposals/proof-tuples.md §6).
        (Expr::Tuple(..), Value::Data(..)) => Err(tuple_not_pair(cx, expr, &expected)?),
        // `[a: Type] => body` and `[auto h: P] => body` take the parameter
        // of the function type they're checked against, rather than having
        // it introduced for them (§4.3 of docs/proposals/lambda-syntax.md).
        (Expr::TypedLam(name, mode, ann, body, _), _) if *mode != Mode::Explicit => {
            check_binder_lambda(cx, expr, (name, *mode, ann, body), &expected)
        }
        // Implicit parameters are introduced automatically.
        (_, Value::Pi(x, icit, dom, cod, _)) if icit.is_implicit() => {
            implicit_lambda(cx, expr, x, *icit, dom, cod)
        }
        // A literal takes its type from what's expected (a `Nat` or an
        // `Int`), and so does arithmetic.
        (Expr::Num(..) | Expr::Neg(..), _) if crate::numbers::literal(expr).is_some() => {
            literal_against(cx, expr, &expected)
        }
        (Expr::Float(..) | Expr::Neg(..), _) if crate::numbers::decimal(expr).is_some() => {
            decimal_against(cx, expr, &expected)
        }
        // A range checked against `List Int` has `Int` ends, numerals too.
        (Expr::Binary(op @ (BinOp::Range | BinOp::RangeThrough), a, b, _), _)
            if is_int_list(cx, &expected)? =>
        {
            int_range_against(cx, *op, a, b, &expected)
        }
        (Expr::Binary(BinOp::Append, a, b, _), Value::Data(..))
            if cx.e.decl.last_check.waits(a.span()) =>
        {
            append_against(cx, (a, b), expr.span(), &expected)
        }
        (Expr::Binary(BinOp::In, a, b, op), _) => {
            crate::membership::check_member(cx, *op, a, b, &expected)
        }
        (Expr::Binary(BinOp::Subset, a, b, op), _) => {
            crate::subset::check_subset(cx, *op, a, b, &expected)
        }
        (Expr::Binary(op @ (BinOp::Union | BinOp::Intersect), a, b, _), _) => {
            set_operator_against(cx, *op, a, b, expr.span(), &expected)
        }
        (Expr::Binary(op, ..), _) if crate::numbers::is_arith(*op) => {
            arithmetic_against(cx, expr, &expected)
        }
        (Expr::Neg(..), _) => arithmetic_against(cx, expr, &expected),
        (Expr::Binary(_, a, b, _), Value::Pi(..))
            if matches!(**a, Expr::Hole(_)) || matches!(**b, Expr::Hole(_)) =>
        {
            fallback_named(cx, expr, &expected, named)
                .map_err(|e| crate::numbers::hole_compared_note(expr, e))
        }
        (Expr::Reify { .. }, _) => crate::reify::check_reify(cx, expr, &expected),
        (Expr::Induct { .. }, _) => crate::induct_match::check_induct(cx, expr, &expected),
        (Expr::Calc { .. }, _) => crate::calc::check_calc(cx, expr, &expected),
        (
            Expr::Rewrite { .. }
            | Expr::Omega { .. }
            | Expr::Cases { .. }
            | Expr::Facts(..)
            | Expr::Ring { .. },
            _,
        ) => tactic_against(cx, expr, &expected, named),
        (
            Expr::If {
                binder,
                cond,
                then,
                otherwise,
                ..
            },
            _,
        ) => check_if(cx, binder.as_ref(), cond, then, otherwise, &expected, named),
        // Elaborated as the nested form of its reading (`if_line.rs`).
        (Expr::IfLine { .. }, _) => if_line_against(cx, expr, &expected, named),
        (
            Expr::TypedLam(name, Mode::Explicit, ann, body, _),
            Value::Pi(_, Icit::Explicit, dom, cod, _),
        ) => {
            crate::membership::note_bounded(cx, name, body);
            cx.in_lambda(|cx| typed_lambda(cx, name, Icit::Explicit, ann, body, dom, cod))
        }
        (Expr::Lam(names, _, span), _) => lambda_at_non_function(cx, expr, names, *span, &expected),
        (Expr::Var(name), _) if name.text == crate::field_value::STAMP => {
            crate::field_value::stamp(cx, &expected)
        }
        (Expr::Var(name), Value::Eq(_, a, b)) if by_computing(cx, name) => {
            rfl_against_equation(cx, name, (a, b), &expected)
        }
        (Expr::Var(name), _) if by_computing(cx, name) => rfl_against_other(cx, name, &expected),
        (Expr::List(items, span), Value::Data(d, params)) if is_non_empty_list(cx, *d) => {
            warn_range_in_brackets(cx, items);
            non_empty_literal(cx, items, *span, *d, &params[0])
        }
        (_, Value::Data(d, params))
            if generator_call(expr) && is_vec(cx, *d) && params.len() == 2 =>
        {
            Err(vec_for_item(expr.span()))
        }
        (Expr::List(items, span), Value::Data(d, params))
            if is_vec(cx, *d) && params.len() == 2 =>
        {
            warn_range_in_brackets(cx, items);
            vec_literal(cx, items, *span, *d, &expected)
        }
        (Expr::List(items, _), Value::Data(d, params)) => {
            list_literal(cx, expr, items, (*d, params), &expected, named)
        }
        // A constructor of a proposition where a test fact is expected
        // builds what the test reads as (docs/proposals/bool-as-proposition.md
        // §6.6): `Both x y` for `(a && b) = True`.
        (Expr::Var(_) | Expr::App(..), Value::Eq(..))
            if let Some(term) = ctor_reading(cx, expr, &expected)? =>
        {
            Ok(term)
        }
        (Expr::Var(_) | Expr::App(..), Value::Data(..) | Value::Pi(_, Icit::Explicit, _, _, _)) => {
            match ctor_head_of(cx, expr, &expected)? {
                // A constructor where an effectful function is expected
                // (`List.map Succ xs`) is a pure function, made to fit the
                // row by `compare` (SW-393).
                Some(d)
                    if Some(d) != cx.g().env.registry().data(Builtin::Comp)
                        && returns_computation(cx, &expected)? =>
                {
                    match new_type_function(cx, expr) {
                        Some(ctor) => fallback_named(cx, &ctor, &expected, named),
                        None => return Ok(None),
                    }
                }
                Some(_) => ctor_head_against(cx, expr, &expected),
                None => return Ok(None),
            }
        }
        // A record literal where a test fact is expected builds the record
        // its test reads as (§6.6).
        (Expr::Record { base: None, .. }, Value::Eq(..))
            if let Some(term) = record_reading(cx, expr, &expected)? =>
        {
            Ok(term)
        }
        (Expr::Record { base, fields, .. }, _) => {
            records::check_record(cx, base.as_deref(), fields, &expected)
        }
        (
            Expr::CtorFields {
                ctor,
                base: None,
                fields,
                span,
                ..
            },
            _,
        ) => ctor_fields_against(cx, ctor, fields, *span, &expected),
        (Expr::CtorFields { .. }, _) => check_inner(cx, &records::ctor_update(expr), &expected),
        // A quotient form, with the expected type to find its implicit
        // arguments from.
        (Expr::Var(_) | Expr::App(..), _) if crate::quot::applied(cx, expr).is_some() => {
            quotient_against(cx, expr, &expected)
        }
        // A text literal where a `new` type is expected
        // (docs/proposals/microtypes-2.md, D3829).
        (Expr::Str(s, _), Value::Data(d, _)) if g.data(*d).new_type() => {
            match new_type_text(cx, expr, s, &expected)? {
                Some(term) => Ok(term),
                None => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    checked.map(Some)
}

/// `fun x y => body` where a function is expected.
#[inline(never)]
pub(super) fn lambda_against(
    cx: &mut Ctx,
    expr: &Expr,
    (names, body, span): (&[AstName], &Expr, Span),
    dom: &Value,
    cod: &Closure,
    expected: &Value,
) -> Result<Term> {
    if let [name] = names {
        crate::membership::note_bounded(cx, name, body);
    }
    explicit_lambda(cx, expr, (names, body, span), dom, cod, expected)
        .map_err(|error| tuple_parameter_note(cx, names, span, (dom, cod), error))
        .map_err(|error| fun_parameter_note(cx, names, error))
}

/// A note where `a b => …`, written at `span`, is checked against a function
/// of one tuple argument, `dom → cod`: it has more parameters than the
/// function takes.
#[cold]
#[inline(never)]
fn tuple_parameter_note(
    cx: &Ctx,
    names: &[AstName],
    span: Span,
    (dom, cod): (&Value, &Closure),
    error: Diagnostic,
) -> Diagnostic {
    let count = names.len();
    if count < 2 || error.code != "E-TYPE-MISMATCH" || error.primary_span() != Some(span) {
        return error;
    }
    let g = cx.g();
    let Some(pair) = g.env.registry().data(Builtin::Pair) else {
        return error;
    };
    let result = cod.apply(&g, Value::dummy_var()).and_then(|v| force(&g, v));
    if !matches!(result, Ok(ref v) if !matches!(v, Value::Pi(..))) {
        return error;
    }
    // The tuple's parts, its second components taken apart as far as they go.
    let mut parts = 1;
    let mut rest = force(&g, dom.clone());
    while let Ok(Value::Data(d, params)) = rest
        && d == pair
    {
        parts += 1;
        rest = force(&g, params[1].clone());
    }
    if parts < count {
        return error;
    }
    let written: Vec<&str> = names.iter().map(|n| n.text.as_str()).collect();
    let projections: Vec<String> = (written.iter().enumerate())
        .map(|(i, name)| {
            let last = if i + 1 == count { "" } else { ".fst" };
            format!("`args{}{last}` for `{name}`", ".snd".repeat(i))
        })
        .collect();
    error.with_note(format!(
        "the function expected here takes one argument, a tuple: write `({}) => …`, or \
         `args => …` with {}",
        written.join(", "),
        projections.join(" and ")
    ))
}

/// A lambda where something other than a function is expected. Where that is
/// a bare unknown (a constructor's argument, an arm, a block's last line or
/// another lambda's body, with nothing said about its type yet), the lambda is
/// inferred, as an argument of a function is there, and says what the unknown
/// is ([`lambda_is_inferred`]).
#[inline(never)]
pub(super) fn lambda_at_non_function(
    cx: &mut Ctx,
    expr: &Expr,
    names: &[AstName],
    span: Span,
    expected: &Value,
) -> Result<Term> {
    if lambda_is_inferred(cx, expected)? {
        return lambda_of_unknown_type(cx, expr, expected);
    }
    lambda_not_function(cx, expr, names, span, expected)
        .map_err(|error| fun_parameter_note(cx, names, error))
}

/// A tactic (`rewrite`, `omega`, `cases`, `facts`, `ring`), checked as a
/// proof of `expected` and lifted out as one.
#[inline(never)]
pub(super) fn tactic_against(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    use crate::lift::inside_proof;
    use crate::unread::telling;
    // A closure each, so that one tactic's frame doesn't hold the others'.
    let proof = match expr {
        Expr::Rewrite { .. } => inside_proof(cx, named, |cx| {
            crate::rewrite::check_rewrite(cx, expr, expected)
        }),
        Expr::Omega { .. } => inside_proof(cx, named, |cx| {
            telling(cx, |cx| crate::omega::check_omega(cx, expr, expected))
        }),
        Expr::Cases { .. } => inside_proof(cx, named, |cx| {
            telling(cx, |cx| crate::cases::check_cases(cx, expr, expected))
        }),
        Expr::Facts(..) => inside_proof(cx, named, |cx| {
            telling(cx, |cx| crate::facts::check_facts(cx, expr, expected))
        }),
        Expr::Ring { .. } => {
            inside_proof(cx, named, |cx| crate::ring::check_ring(cx, expr, expected))
        }
        _ => unreachable!("a tactic"),
    }?;
    crate::lift::lift_proof(cx, proof, named)
}

/// `()` where a proof of the proposition `Unit` is wanted: its one proof,
/// `Trivial`.
#[inline(never)]
pub(super) fn trivial(cx: &mut Ctx) -> Result<Term> {
    let (unit, trivial) = builtin_ctor(cx, Builtin::Trivial)?;
    Ok(Term::Ctor(unit, trivial, Vec::new()))
}

#[inline(never)]
pub(super) fn pure_let_term(
    cx: &mut Ctx,
    name: &AstName,
    ty: Option<&Expr>,
    value: &Expr,
    body: &Expr,
    named: &Value,
) -> Result<Term> {
    Ok(effects::pure_let(cx, name, ty, value, body, Some(named))?.0)
}

/// A tuple where a test fact is expected: the tuple its test reads as, or
/// `None` if it reads as none.
#[inline(never)]
pub(super) fn tuple_reading(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    let Some(found) = crate::reading::for_tuple(cx, expected, expr.span())? else {
        return Ok(None);
    };
    let term = check_inner(cx, expr, &found.prop)?;
    found.backward(cx, term).map(Some)
}

/// A constructor of a proposition where a test fact is expected: what the
/// test reads as, or `None` if `expr` isn't one or the fact reads as none.
#[inline(never)]
pub(super) fn ctor_reading(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    let Some((d, _, _)) = ctor_head(cx, expr)? else {
        return Ok(None);
    };
    let Some(found) = crate::reading::for_ctor(cx, d, expected, expr.span())? else {
        return Ok(None);
    };
    let term = check_inner(cx, expr, &found.prop)?;
    found.backward(cx, term).map(Some)
}

/// A record literal where a test fact is expected: the record its test
/// reads as, or `None` if it reads as none.
#[inline(never)]
pub(super) fn record_reading(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    let Some(found) = crate::reading::for_record(cx, expected, expr.span())? else {
        return Ok(None);
    };
    let term = check_inner(cx, expr, &found.prop)?;
    found.backward(cx, term).map(Some)
}

/// The data type of the constructor at the head of `expr`, if it is one where
/// `expected`, which isn't a type of types, is expected. The name of a type
/// with parameters may be meant as the function from them.
#[inline(never)]
pub(super) fn ctor_head_of(cx: &Ctx, expr: &Expr, expected: &Value) -> Result<Option<DataId>> {
    let Some((d, _, _)) = ctor_head_in_value(cx, expr)? else {
        return Ok(None);
    };
    let function = matches!(expected, Value::Pi(..));
    if function && !cx.g().data(d).params().is_empty() && ctor_head(cx, expr)?.is_none() {
        return Ok(None);
    }
    Ok(Some(d))
}

/// The constructor, written with its type (`Elector.Voter`), of the `new` type
/// that `expr` names and whose constructor it doesn't find
/// (`Elaborator::new_type_alone`).
#[inline(never)]
fn new_type_function(cx: &Ctx, expr: &Expr) -> Option<Expr> {
    let Expr::Var(name) = expr else {
        return None;
    };
    let d = cx.e.new_type_alone(&name.text)?;
    let text = format!("{}.{}", name.text, cx.g().data(d).ctors()[0].name);
    Some(Expr::Var(AstName {
        text,
        span: name.span,
    }))
}

/// `expr`, a constructor applied to arguments, checked against `expected`.
#[inline(never)]
pub(super) fn ctor_head_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let (d, c, args) = ctor_head_in_value(cx, expr)?.expect("a constructor at the head");
    ctor_against(cx, d, c, &args, expected)
}

/// A tuple where a data type that is neither a pair nor a proof is expected.
#[cold]
#[inline(never)]
fn tuple_not_pair(cx: &mut Ctx, tuple: &Expr, expected: &Value) -> Result<Diagnostic> {
    let shown = cx.show(expected);
    let mut e = Diagnostic::error(
        "E-TYPE-MISMATCH",
        format!("expected `{shown}`, but a tuple builds a pair or a proof of `∧` or `∃`"),
    )
    .with_label(tuple.span(), "this tuple");
    let parts = parts_of_tuple(tuple);
    let record_only = library_record(cx, expected) && !parts_make_record(cx, &parts, expected)?;
    let note = if list_type(cx, expected) {
        Some("a list is written in square brackets, `[…]`".to_string())
    } else if record_only || written_as_literal(cx, expected) {
        Some(format!(
            "one value is expected here, and this tuple gives {}",
            parts.len()
        ))
    } else {
        tuple_target_note(cx, expected, TupleNote::Value)
    };
    if let Some(note) = note {
        e = e.with_note(note);
    }
    Ok(e)
}

/// Whether `ty` is a `List`.
fn list_type(cx: &Ctx, ty: &Value) -> bool {
    matches!(ty, Value::Data(d, _) if cx.g().env.registry().is_data(Builtin::List, *d))
}

/// Whether the values of `ty` are written as literals, a number, a text or
/// a character: nobody writes one with its constructors.
fn written_as_literal(cx: &Ctx, ty: &Value) -> bool {
    use Builtin::{Char, Float, Int, Nat, Rat, SafeInt, SafeNat, Text};
    let g = cx.g();
    matches!(ty, Value::Data(d, _) if [Nat, Int, SafeNat, SafeInt, Rat, Float, Text, Char]
        .into_iter()
        .any(|literal| g.env.registry().is_data(literal, *d)))
}

/// The parts of a tuple as written: `(a, b, c)` is `(a, (b, c))`.
fn parts_of_tuple(tuple: &Expr) -> Vec<&Expr> {
    let mut parts = Vec::new();
    let mut rest = tuple;
    while let Expr::Tuple(first, others, _) = unbracket(rest) {
        parts.push(&**first);
        rest = others;
    }
    parts.push(rest);
    parts
}

/// Whether `ty` is a record the library declares. Its fields may be no
/// business of the reader's, where those of a record of their own are.
fn library_record(cx: &Ctx, ty: &Value) -> bool {
    let g = cx.g();
    matches!(ty, Value::Data(d, _)
        if g.data(*d).record() && g.data(*d).path().starts_with("Std."))
}

/// Whether `parts`, in order, are the fields of the record type `ty` that
/// have no default: then its literal is what the tuple was meant as, as
/// `{ forward = f, backward = g }` is for `(f, g)`. Only for an error's
/// words: what checking the literal did is undone.
fn parts_make_record(cx: &mut Ctx, parts: &[&Expr], ty: &Value) -> Result<bool> {
    let Value::Data(d, _) = ty else {
        return Ok(false);
    };
    let names: Vec<Name> = {
        let g = cx.g();
        let Some(ctor) = g.data(*d).ctors().first() else {
            return Ok(false);
        };
        (ctor.fields.iter().enumerate())
            .filter(|(i, _)| !ctor.implicit[*i] && cx.e.field_default(*d, 0, *i).is_none())
            .map(|(_, (name, _))| name.clone())
            .collect()
    };
    if names.len() != parts.len() {
        return Ok(false);
    }
    let literal = Expr::Record {
        base: None,
        fields: (names.iter().zip(parts))
            .map(|(name, part)| {
                let name = AstName {
                    text: name.to_string(),
                    span: part.span(),
                };
                (name, (*part).clone())
            })
            .collect(),
        span: cx.span,
    };
    let made = crate::undo::only_to_say(cx, |cx| {
        Elaborator::unnoted_in(cx, |cx| check(cx, &literal, ty))
    });
    match made {
        Ok(_) => Ok(true),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

#[inline(never)]
pub(super) fn literal_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let (k, negative) = crate::numbers::literal(expr).expect("a number literal");
    crate::numbers::check_literal(cx, k, negative, expected)
}

#[inline(never)]
pub(super) fn decimal_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let (text, negative) = crate::numbers::decimal(expr).expect("a decimal literal");
    crate::numbers::check_decimal(cx, text, negative, expected)
}

/// A range checked against `List Int`: its ends are `Int`s, numerals too.
#[inline(never)]
pub(super) fn int_range_against(
    cx: &mut Ctx,
    op: BinOp,
    a: &Expr,
    b: &Expr,
    expected: &Value,
) -> Result<Term> {
    let call = range_call(op, a, b, true);
    check(cx, &call, expected).map_err(|e| range_error_note(e, op, a, b, true))
}

#[inline(never)]
pub(super) fn set_operator_against(
    cx: &mut Ctx,
    op: BinOp,
    a: &Expr,
    b: &Expr,
    span: Span,
    expected: &Value,
) -> Result<Term> {
    Ok(crate::set_operators::elaborate(cx, op, a, b, span, Some(expected))?.0)
}

#[inline(never)]
pub(super) fn arithmetic_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    Ok(crate::numbers::group(cx, expr, Some(expected))?.0)
}

/// An `if` on one line, elaborated as the nested form of its reading
/// (`if_line.rs`).
#[inline(never)]
pub(super) fn if_line_against(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let row = effects::Row::empty();
    crate::if_line::elaborate(cx, expr, &row, expected, |cx, nested| {
        check(cx, nested, named)
    })
}

/// A text literal where a `new` type is expected (docs/proposals/microtypes-2.md,
/// D3829), or `None` if the type doesn't take one.
#[inline(never)]
pub(super) fn new_type_text(
    cx: &mut Ctx,
    expr: &Expr,
    s: &str,
    expected: &Value,
) -> Result<Option<Term>> {
    let shown = format!("{s:?}");
    crate::new_types::literal(cx, expected, &shown, |cx, field| check(cx, expr, field))
}

/// `()` where a type is expected: the type `Unit`.
#[inline(never)]
pub(super) fn unit_type(cx: &mut Ctx, expected: &Value) -> Result<Term> {
    let unit = builtin_data(cx, Builtin::UnitType)?;
    let found = Value::Sort(Sort::Type(0));
    if cx.unify(&found, expected)? {
        Ok(Term::Data(unit, Vec::new()))
    } else {
        Err(cx.mismatch(expected, &found))
    }
}

/// `_` checked against `expected`: an unknown of that type.
#[inline(never)]
pub(super) fn hole_against(cx: &mut Ctx, expected: &Value) -> Result<Term> {
    let hole = cx.fresh_meta_of(expected);
    if let Some(log) = cx.e.decl.hole_log.borrow_mut().as_mut() {
        log.push(crate::state::LoggedHole {
            hole: hole.clone(),
            ty: expected.clone(),
            lets: cx.lets.to_vec(),
        });
    }
    let proof = crate::patlet::proposition(cx, expected)?;
    if let Term::Meta(m) = hole.spine().0 {
        cx.e.attempt.written_holes.borrow_mut().insert(*m);
        if proof {
            cx.e.attempt.proof_holes.borrow_mut().insert(*m);
        }
    }
    Ok(hole)
}

/// `(A, B)` where a type is expected: `Pair A B`.
#[inline(never)]
pub(super) fn tuple_type(cx: &mut Ctx, a: &Expr, b: &Expr, expected: &Value) -> Result<Term> {
    let (term, ty) = type_tuple(cx, a, b)?;
    if cx.unify(&ty, expected)? {
        Ok(term)
    } else {
        Err(cx.mismatch(expected, &ty))
    }
}

/// Which link of a proof chain the data type `d` is, if either: a proof of
/// `∧` or of `∃`, which a tuple builds and opens.
pub(super) fn proof_chain(cx: &Ctx, d: DataId) -> Option<Builtin> {
    let g = cx.g();
    let registry = g.env.registry();
    if registry.is_data(Builtin::And, d) {
        Some(Builtin::And)
    } else if registry.is_data(Builtin::Exists, d) {
        Some(Builtin::Exists)
    } else {
        None
    }
}

/// What each of the first `count` parts of a tuple proving `goal` gives,
/// then the rest as one part, for E-TUPLE-PARTS's list: the chain read with
/// its witnesses as the names they're bound to (`n > 2`, not `7 > 2`).
/// `None` if the chain is shorter than `count` read that way.
pub(super) fn chain_parts(cx: &mut Ctx, goal: &Value, count: usize) -> Result<Option<Vec<String>>> {
    let g = cx.g();
    let mark = cx.mark();
    let mut parts = Vec::new();
    let mut goal = goal.clone();
    let result = (|| {
        for _ in 0..count {
            let Value::Data(d, params) = force(&g, goal.clone())? else {
                return Ok(None);
            };
            goal = match proof_chain(cx, d) {
                Some(Builtin::Exists) => {
                    let x: Name = match force(&g, params[1].clone())? {
                        Value::Lam(x, _, _, _) => x,
                        _ => "x".into(),
                    };
                    parts.push(format!("a value for `{x}`"));
                    cx.bind_hidden(x, params[0].clone());
                    let var = cx.last_var();
                    apply(&g, params[1].clone(), var)?
                }
                Some(_) => {
                    parts.push(format!("a proof of `{}`", cx.show(&params[0])));
                    params[1].clone()
                }
                None => return Ok(None),
            };
        }
        parts.push(format!("a proof of `{}`", cx.show(&goal)));
        Ok(Some(parts))
    })();
    cx.reset(mark);
    result
}

/// The tuple `expr` where a proof of `∧` or `∃` is expected: `Both a b` or
/// `Witness a b`, exactly the term the constructor written out gives, so a
/// proof keeps its hash whichever way it is written. A longer tuple nests to
/// the right, as a chain `∃ x => A ∧ B` does: `(x, a, b)` is
/// `Witness x (Both a b)`. The last part stands for the rest of the chain.
#[inline(never)]
pub(super) fn proof_tuple(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let Some(miscounted) = miscounted_proofs(cx, expr, expected) else {
        return proof_tuple_parts(cx, expr, expected);
    };
    // With a `?` in it the tuple is being written: its parts are checked, so
    // that the goal of the `?` is shown.
    if !crate::lint_unused_pattern::has_goal(&[expr]) {
        return Err(miscounted);
    }
    proof_tuple_parts(cx, expr, expected).map_err(|error| error.with_note(&*miscounted.message))
}

/// The error of a tuple `(p, q, …, ())` against a chain of `∧` that ends in
/// `Unit`, as a fact about each item of a list is (`List.All`), where it has
/// not as many proofs as the chain has statements. The proofs go by place, so
/// one left out would be reported at the next as a mismatch that doesn't say
/// so. Such a tuple can't be accepted: `()` proves no `∧`, and a tuple no
/// `Unit`. So its parts, which can take minutes to fail, aren't checked.
///
/// Computed aside, so a tuple with as many as there are takes no steps of the
/// check's.
#[inline(never)]
fn miscounted_proofs(cx: &Ctx, expr: &Expr, expected: &Value) -> Option<Diagnostic> {
    /// The most statements listed, and characters of each.
    const LISTED: usize = 20;
    const SHOWN: usize = 160;
    let mut given = 0;
    let mut rest = unbracket(expr);
    while let Expr::Tuple(_, b, _) = rest {
        given += 1;
        rest = unbracket(b);
    }
    if !matches!(rest, Expr::Unit(_)) {
        return None;
    }
    let g = cx.g();
    let registry = g.env.registry();
    let statements = g.machine.budget.aside(crate::assume::side_limits(), || {
        let mut statements = Vec::new();
        let mut goal = expected.clone();
        loop {
            let Ok(Value::Data(d, params)) = force(&g, goal) else {
                return None;
            };
            if registry.is_data(Builtin::Unit, d) {
                return Some(statements);
            }
            let (true, [first, others]) = (registry.is_data(Builtin::And, d), &params[..]) else {
                return None;
            };
            statements.push(first.clone());
            goal = others.clone();
        }
    })?;
    let takes = statements.len();
    if given == takes {
        return None;
    }
    let listed = &statements[..takes.min(LISTED)];
    let mut shown: Vec<String> = listed.iter().map(|s| cx.show(s)).collect();
    // Statements too long to show whole are often one predicate of several
    // items, and cut they would read alike: what they share is left out.
    let mut shared = "";
    if shown.iter().any(|s| s.chars().count() > SHOWN)
        && let Some(differing) = g
            .machine
            .budget
            .aside(crate::assume::side_limits(), || differing_parts(cx, listed))
    {
        shown = differing;
        shared = ", with `…` for what they share";
    }
    let mut list: String = (shown.iter().enumerate())
        .map(|(i, shown)| format!("\n  {}. `{}`", i + 1, crate::shown::cut_to(shown, SHOWN)))
        .collect();
    if takes > LISTED {
        list.push_str(&format!("\n  and {} more", takes - LISTED));
    }
    let proofs = |n: usize| match n {
        1 => "1 proof".to_string(),
        n => format!("{n} proofs"),
    };
    let error = cx.error(
        "E-TUPLE-PARTS",
        format!("this gives {}, but the goal takes {takes}", proofs(given)),
        match given < takes {
            true => format!("{} missing", proofs(takes - given)),
            false => format!("{} too many", proofs(given - takes)),
        },
    );
    Some(error.with_note(format!(
        "the goal is a list of statements, and the tuple gives a proof of each, in the same \
         order, then `()`. The statements{shared}:{list}"
    )))
}

/// `statements` as shown, where they are calls of one function, with `…` for
/// each argument that is the same in all of them, and so on into the arguments
/// that differ. `None` where they share no argument.
fn differing_parts(cx: &Ctx, statements: &[Value]) -> Option<Vec<String>> {
    /// How deep in the statements' arguments what they share is looked for.
    const SHARED_LEVELS: usize = 16;
    use stitchwort_core::value::same_term;
    /// `terms`, moved under one more variable, with that variable for what
    /// they share. Sets `found` where there is something.
    /// Depth: at most `levels`, which a message has no use for more of.
    fn without_shared(
        g: &Ev,
        terms: &[&Term],
        levels: usize,
        found: &mut bool,
    ) -> Option<Vec<Term>> {
        // A name or a number is as short as what would stand for it.
        let short = |t: &Term| match t.strip_loc() {
            Term::Var(_) | Term::Def(_) | Term::Nat(_) => true,
            Term::Ctor(_, _, args) | Term::Data(_, args) => args.is_empty(),
            _ => false,
        };
        let mut place = |parts: &[&Term]| match !short(parts[0])
            && parts.iter().all(|t| same_term(t, parts[0]))
        {
            true => {
                *found = true;
                Some(vec![Term::Var(0); parts.len()])
            }
            false => without_shared(g, parts, levels - 1, found),
        };
        let moved = |terms: &[&Term]| -> Option<Vec<Term>> {
            terms.iter().map(|t| t.shift(g, 1, 0).ok()).collect()
        };
        if levels == 0 {
            return moved(terms);
        }
        // An equation, or a type with parameters.
        let equations: Option<Vec<_>> = (terms.iter())
            .map(|t| match t.strip_loc() {
                Term::Eq(ty, left, right) => Some((ty, &**left, &**right)),
                _ => None,
            })
            .collect();
        if let Some(equations) = equations {
            let left = place(&equations.iter().map(|e| e.1).collect::<Vec<_>>())?;
            let right = place(&equations.iter().map(|e| e.2).collect::<Vec<_>>())?;
            let types = equations.iter().map(|(ty, ..)| match ty {
                Some(ty) => ty.shift(g, 1, 0).ok().map(|ty| Some(Rc::new(ty))),
                None => Some(None),
            });
            return (types.zip(left.into_iter().zip(right)))
                .map(|(ty, (left, right))| Some(Term::Eq(ty?, Rc::new(left), Rc::new(right))))
                .collect();
        }
        if let Term::Data(d, first) = terms[0].strip_loc() {
            let given: Option<Vec<_>> = (terms.iter())
                .map(|t| match t.strip_loc() {
                    Term::Data(other, args) if other == d && args.len() == first.len() => {
                        Some(args)
                    }
                    _ => None,
                })
                .collect();
            let Some(given) = given else {
                return moved(terms);
            };
            let mut made = vec![Vec::with_capacity(first.len()); terms.len()];
            for i in 0..first.len() {
                let parts = place(&given.iter().map(|args| &*args[i]).collect::<Vec<_>>())?;
                for (args, part) in made.iter_mut().zip(parts) {
                    args.push(part);
                }
            }
            return Some(made.into_iter().map(|args| Term::data(*d, args)).collect());
        }
        let calls: Vec<_> = terms.iter().map(|t| t.spine_icit()).collect();
        let (head, args) = &calls[0];
        let alike = matches!(head, Term::Def(_))
            && (calls.iter()).all(|(h, a)| same_term(h, head) && a.len() == args.len());
        if !alike {
            return moved(terms);
        }
        let mut made: Vec<Term> = vec![(*head).clone(); terms.len()];
        for (i, (_, icit)) in args.iter().enumerate() {
            let each: Vec<&Term> = calls.iter().map(|(_, args)| args[i].0).collect();
            let parts = match icit {
                Icit::Explicit => place(&each)?,
                _ => moved(&each)?,
            };
            made = (made.into_iter().zip(parts))
                .map(|(call, part)| Term::app_icit(call, part, *icit))
                .collect();
        }
        Some(made)
    }
    if statements.len() < 2 {
        return None;
    }
    let g = cx.g();
    let terms = (statements.iter())
        .map(|s| stitchwort_core::value::quote_as_written_shown(&g, cx.level(), s).ok())
        .collect::<Option<Vec<Term>>>()?;
    let mut found = false;
    let made = without_shared(
        &g,
        &terms.iter().collect::<Vec<_>>(),
        SHARED_LEVELS,
        &mut found,
    )?;
    let mut names = cx.shown_names(false);
    names.push(Name::from("…"));
    found.then(|| {
        (made.iter())
            .map(|term| stitchwort_core::pretty::term_for_message_in(&g, cx.e, &names, term))
            .collect()
    })
}

/// [`proof_tuple`], part by part.
#[inline(never)]
fn proof_tuple_parts(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let g = cx.g();
    let total = tuple_parts(expr);
    let open_parts = crate::failed_part::applies(cx, expr.span())?;
    // The links walked so far, outermost first: each one's data type and
    // the term of its first part.
    let mut links: Vec<(DataId, Term)> = Vec::new();
    let mut rest = expr;
    let mut goal = expected.clone();
    while let Expr::Tuple(a, b, _) = unbracket(rest) {
        let forced = force(&g, goal.clone())?;
        let Value::Data(d, params) = &forced else {
            break;
        };
        let Some(link) = proof_chain(cx, *d) else {
            break;
        };
        // A witness is in the later parts' goals, so it is never left open.
        let open = open_parts && matches!(link, Builtin::And);
        let first = tuple_part(cx, a, &params[0], open)?;
        goal = match link {
            Builtin::Exists => {
                let witness = cx.eval(&first)?;
                apply(&g, params[1].clone(), witness)?
            }
            _ => params[1].clone(),
        };
        links.push((*d, first));
        rest = b;
    }
    let forced = force(&g, goal.clone())?;
    if let Expr::Tuple(..) = unbracket(rest)
        && !matches!(forced, Value::Neutral(Head::Meta(_), _))
        && !matches!(&forced, Value::Pi(_, icit, _, _, _) if icit.is_implicit())
        // A test fact that reads as a chain takes the rest as a tuple too.
        && !matches!(&forced, Value::Eq(..)
            if matches!(crate::reading::for_tuple(cx, &forced, expr.span()), Ok(Some(_))))
    {
        let takes = links.len() + 1;
        let error = cx.error(
            "E-TUPLE-PARTS",
            format!("this gives {total} parts, but the goal takes {takes}"),
            format!("this proves `{}`", cx.show(expected)),
        );
        let Some(parts) = chain_parts(cx, expected, links.len())? else {
            return Err(error);
        };
        let list: String = (parts.iter().enumerate())
            .map(|(i, part)| format!("\n  {}. {part}", i + 1))
            .collect();
        return Err(error.with_note(format!(
            "a tuple proves a chain of `∃` and `∧` one part at a time, from the outside in:{list}"
        )));
    }
    let last_stands_for_rest = matches!(
        &forced,
        Value::Data(d, _) if proof_chain(cx, *d).is_some()
    );
    let mut term = tuple_part(cx, rest, &goal, open_parts).map_err(|error| {
        if last_stands_for_rest && !matches!(unbracket(rest), Expr::Tuple(..)) {
            error.with_note(format!(
                "the last of these {total} parts must prove all of `{}`",
                cx.show(&goal)
            ))
        } else {
            error
        }
    })?;
    for (d, first) in links.into_iter().rev() {
        term = Term::ctor(d, 0, vec![first, term]);
    }
    Ok(term)
}

/// One part of the tuple of a proof, or, with `open`, that part left open
/// where the body failed in another ([`crate::failed_part`]).
fn tuple_part(cx: &mut Ctx, part: &Expr, goal: &Value, open: bool) -> Result<Term> {
    if open && let Some(term) = crate::failed_part::leave_open(cx, part.span(), goal)? {
        return Ok(term);
    }
    let term = check(cx, part, goal)?;
    crate::failed_part::part_checked(cx, part.span());
    Ok(term)
}

/// How many parts the tuple `expr` has, nesting to the right: 3 for
/// `(a, b, c)`.
pub(super) fn tuple_parts(expr: &Expr) -> usize {
    match unbracket(expr) {
        Expr::Tuple(_, b, _) => 1 + tuple_parts(b),
        _ => 1,
    }
}

/// `expr` without the brackets written around it.
pub(super) fn unbracket(mut expr: &Expr) -> &Expr {
    while let Expr::Bracketed(inner, _) = expr {
        expr = inner;
    }
    expr
}

/// `(a, b)` where a `Pair` with parameters `params` is expected:
/// `MkPair a b`.
#[inline(never)]
pub(super) fn pair_literal(cx: &mut Ctx, a: &Expr, b: &Expr, params: &[Value]) -> Result<Term> {
    let (pair, mk) = builtin_ctor(cx, Builtin::MkPair)?;
    let a = check(cx, a, &params[0])?;
    let b = check(cx, b, &params[1])?;
    Ok(Term::ctor(pair, mk, vec![a, b]))
}

/// `expr` checked against a function type whose parameter is implicit
/// (`icit`): the parameter is introduced for it.
#[inline(never)]
pub(super) fn implicit_lambda(
    cx: &mut Ctx,
    expr: &Expr,
    x: &Name,
    icit: Icit,
    dom: &Value,
    cod: &Closure,
) -> Result<Term> {
    let mark = cx.mark();
    cx.bind_hidden(x.clone(), dom.clone());
    let var = cx.last_var();
    let result = check(cx, expr, &cod.apply(&cx.g(), var)?);
    cx.reset(mark);
    Ok(Term::Lam(
        x.clone(),
        icit,
        Rc::new(result?),
        ProofMark::Unknown,
    ))
}

/// The lambda `expr` (`names => body`, at `span`) checked against an
/// explicit function type, `expected`, from `dom` to `cod`. Nested lambdas
/// stand on this frame, so what comes before and after the body is out of
/// line (SW-9233).
#[inline(never)]
pub(super) fn explicit_lambda(
    cx: &mut Ctx,
    expr: &Expr,
    (names, body, span): (&[AstName], &Expr, Span),
    dom: &Value,
    cod: &Closure,
    expected: &Value,
) -> Result<Term> {
    if expr.section_name().is_some()
        && let Some(term) = waiting_section(cx, expr, dom, expected)?
    {
        return Ok(term);
    }
    let bound = Bound::enter(cx, expr, (names, body, span), (dom, cod), expected)?;
    let term = if bound.shadowed.is_some() {
        under_shadowing(cx, expr, (names, body, span), (dom, expected), bound)?
    } else {
        let checked = under_parameter(cx, expr, (names, body, span), dom, &bound);
        bound.leave(cx, checked)?
    };
    Ok(Term::Lam(
        names[0].text.as_str().into(),
        Icit::Explicit,
        Rc::new(term),
        ProofMark::Unknown,
    ))
}

/// [`explicit_lambda`] of a section: what it takes isn't known yet, so it
/// waits (K3), or it is partly known.
#[inline(never)]
fn waiting_section(
    cx: &mut Ctx,
    expr: &Expr,
    dom: &Value,
    expected: &Value,
) -> Result<Option<Term>> {
    if let Some(term) = crate::dot::queue_section(cx, expr, dom, expected)? {
        return Ok(Some(term));
    }
    crate::dot::section_partial(cx, expr, dom, expected)
}

/// An [`explicit_lambda`]'s first parameter, bound: what its body is checked
/// against, and the context as it was.
struct Bound {
    shadowed: Option<(AstName, AstName)>,
    mark: Mark,
    /// `Ctx::statement` as it was, and how many `Ctx::statement_params`.
    statement: Option<Rc<Statement>>,
    params: usize,
    cod: Value,
    /// The row of the body's type, for a lint.
    row: Option<Value>,
}

impl Bound {
    #[inline(never)]
    fn enter(
        cx: &mut Ctx,
        expr: &Expr,
        (names, body, span): (&[AstName], &Expr, Span),
        (dom, cod): (&Value, &Closure),
        expected: &Value,
    ) -> Result<Box<Bound>> {
        let shadowed = shadowing_lambda(cx, names, span)?;
        let Some((first, rest)) = names.split_first() else {
            debug_assert!(false, "a lambda has parameters");
            return Err(Diagnostic::error(
                "E-INTERNAL",
                "internal error: a lambda with no parameters",
            )
            .with_label(span, "here")
            .with_note("this is a bug in the compiler, not in your program"));
        };
        let mark = cx.mark();
        let var = cx.fresh_var(dom);
        // A lambda checked against the statement `∀ x, p x` has its body checked
        // against `p x` (`Ctx::statement`).
        let statement = cx.statement.clone();
        let under = (statement.as_ref())
            .filter(|s| s.at == span && s.level == cx.level())
            .and_then(|s| match s.term.strip_loc() {
                Term::Pi(_, Icit::Explicit, written, cod, _) => Some((
                    written.clone(),
                    Statement {
                        term: cod.clone(),
                        level: s.level + 1,
                        at: if rest.is_empty() { body.span() } else { span },
                        outer: None,
                    },
                )),
                _ => None,
            });
        // The parameter's type as the statement writes it, for a `?` that is
        // an argument of a call of it (`parameter_statement`).
        let (written, under) = match under {
            Some((written, under)) => (Some(written), Some(under)),
            None => (None, None),
        };
        let params = cx.statement_params.len();
        if let Some(written) = written {
            cx.statement_params.push((cx.level(), written));
        }
        cx.bind(&first.text, dom.clone());
        cx.statement = under.map(Rc::new);
        let cod = cod.apply(&cx.g(), var)?;
        let row = crate::lint::row_of_named_calls(cx, expr, &cod)?;
        note_binder_step(cx, StepForm::Lambda, first.span, None, expected, &cod);
        Ok(Box::new(Bound {
            shadowed,
            mark,
            statement,
            params,
            cod,
            row,
        }))
    }

    /// `result`, the context as it was before the parameter.
    #[allow(clippy::boxed_local)]
    #[inline(never)]
    fn leave(self: Box<Self>, cx: &mut Ctx, result: Result<Term>) -> Result<Term> {
        cx.reset(self.mark);
        cx.statement = self.statement;
        cx.statement_params.truncate(self.params);
        result
    }
}

/// The body of the lambda `expr` under its first parameter, `bound`.
fn under_parameter(
    cx: &mut Ctx,
    expr: &Expr,
    (names, body, span): (&[AstName], &Expr, Span),
    dom: &Value,
    bound: &Bound,
) -> Result<Term> {
    let [first] = names else {
        return under_rest(cx, (&names[1..], body, span), &bound.cod);
    };
    settle_section_comparison(cx, first, body, &bound.cod)?;
    let term = check(cx, body, &bound.cod)?;
    note_body_checked(cx, expr, dom, bound)?;
    Ok(term)
}

/// The lints of [`under_parameter`]'s body.
#[inline(never)]
fn note_body_checked(cx: &mut Ctx, expr: &Expr, dom: &Value, bound: &Bound) -> Result<()> {
    crate::lint::note_composition(cx, expr, dom, &bound.cod)?;
    if let Some(row) = &bound.row {
        crate::lint::note_moved_lambda(cx, expr, dom, row)?;
    }
    Ok(())
}

/// `rest => body`, the rest of a lambda's parameters and its body.
#[inline(never)]
fn under_rest(
    cx: &mut Ctx,
    (rest, body, span): (&[AstName], &Expr, Span),
    cod: &Value,
) -> Result<Term> {
    let lambda = Box::new(Expr::Lam(rest.to_vec(), Box::new(body.clone()), span));
    check(cx, &lambda, cod)
}

/// [`under_parameter`] of a lambda whose first parameter hides a function
/// (`W-LAMBDA-SHADOW`), and the context as it was before it.
#[inline(never)]
fn under_shadowing(
    cx: &mut Ctx,
    expr: &Expr,
    (names, body, span): (&[AstName], &Expr, Span),
    (dom, expected): (&Value, &Value),
    bound: Box<Bound>,
) -> Result<Term> {
    let shadowed = bound.shadowed.clone().expect("a parameter that shadows");
    let check_body = |cx: &mut Ctx| {
        let checked = under_parameter(cx, expr, (names, body, span), dom, &bound);
        bound.leave(cx, checked)
    };
    let term = crate::queue::framed(cx, check_body, |_| ShadowFrame {
        shadowed: shadowed.clone(),
    })?;
    // An error in the body has the advice itself.
    if !shadow_is_meant(cx, &names[0], body, dom, expected)? {
        warn_lambda_shadow(cx, &shadowed);
    }
    Ok(term)
}

/// Whether `a` and `b`, closed (no unknown or variable left in either),
/// compute to the same value as the kernel computes them: evaluated
/// unglued, each call running once. Glued, unification compares calls by
/// their lazily kept unfoldings and can compute the same call many times
/// over: a parser's run against the tree it gives cost 91M steps glued and
/// 2.9M unglued (SW-4536). The kernel checks a closed `byComputing` the
/// same way (`check_defs`, SW-3930), so a `true` here is what it will
/// accept. A `false` leaves the answer, and any message, to unification.
///
/// It must never cost unification its answer (SW-4561). So the sides are
/// read back as written, computing nothing; a side with a variable in it
/// is left to unification, as the kernel checks one glued (`x * count
/// 100000000` against `f x` would compute `count 100000000` unglued); and
/// the comparison is an attempt with the operation's limits, so running
/// out of steps, size or frames is a `false` that leaves the operation's
/// budget as it was. Running out of stack is passed on, as for any attempt.
pub(super) fn same_unglued(cx: &mut Ctx, a: &Value, b: &Value) -> Result<bool> {
    // Exactly alike (`countdown 0 100000000` against itself) convert without
    // running anything.
    if stitchwort_core::value::same_value(a, b) {
        return Ok(true);
    }
    // A side too large to write out is left to unification and the message,
    // as a side with a variable is.
    let (Some(ta), Some(tb)) = (closed_as_written(cx, a)?, closed_as_written(cx, b)?) else {
        return Ok(false);
    };
    let g = cx.g();
    let budget = &g.machine.budget;
    let was = g.machine.glue.replace(false);
    let same = budget.aside(budget.limits(), || {
        let a = eval(&g, &cx.env, &ta)?;
        let b = eval(&g, &cx.env, &tb)?;
        stitchwort_core::value::conv(&g, cx.level(), &a, &b)
    });
    g.machine.glue.set(was);
    match same {
        // Running out of stack (passed on), being cancelled or passing the
        // deadline leaves the operation without an answer: it is exhausted,
        // or the deadline's error is passed on as it would be found again.
        Err(e) if e != ResourceError::Deadline && budget.exhausted().is_none() => Ok(false),
        same => Ok(same?),
    }
}

/// `v` as written, computing nothing, if it has no variable or unknown in it
/// and isn't too large to write out.
pub(crate) fn closed_as_written(cx: &Ctx, v: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let budget = &g.machine.budget;
    let noted = budget.take_too_large();
    let noted_in = budget.take_ran_out_in();
    let term = match stitchwort_core::value::quote_as_written(&g, cx.level(), v) {
        Ok(term) => {
            budget.set_too_large(noted);
            budget.set_ran_out_in(noted_in);
            term
        }
        Err(ResourceError::Size(_)) if budget.exhausted().is_none() => {
            budget.set_too_large(noted);
            budget.set_ran_out_in(noted_in);
            return Ok(None);
        }
        Err(e) => return Err(e.into()),
    };
    let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
    let open = term.subterms().any(|(t, binders)| match t {
        Term::Meta(_) => true,
        Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => *i >= binders,
        _ => false,
    });
    Ok((!open).then_some(term))
}

/// The builtin `byComputing` checked against the equation `a = b`.
#[inline(never)]
pub(super) fn rfl_against_equation(
    cx: &mut Ctx,
    name: &AstName,
    (a, b): (&Value, &Value),
    expected: &Value,
) -> Result<Term> {
    cx.e.note_builtin(name);
    let mut differ = false;
    if same_unglued(cx, a, b)?
        || crate::undo::unify(cx, a, b)?
        || crate::lift::await_helpers(cx, a, b, crate::lift::Failure::Refl)?
        || refl_after_instances(cx, a, b)?
        || crate::queue::compare_waiting(cx, a, b, crate::queue::Failure::Refl)?
    {
        Ok(Term::Refl)
    } else if let Some(term) =
        crate::abstract_types::closed_sealed_refl(cx, a, b, expected, &mut differ)?
    {
        Ok(term)
    } else if let Some(term) = refl_refined_again(cx, expected)? {
        Ok(term)
    } else if let Some(term) = refl_by_decision(cx, (a, b), expected, differ)? {
        Ok(term)
    } else if cx.e.only_tested() {
        Err(Diagnostic::error(
            "E-REFL",
            "`byComputing` can't prove this",
        ))
    } else if let Some(term) = crate::moved_pure::by_result(cx, name, (a, b), expected)? {
        Ok(term)
    } else {
        // The message shows the sides as the failed comparison left
        // them.
        cx.unify(a, b)?;
        let error = refl_error(cx, a, b);
        // The kind stays, which callers go by.
        Err(match Elaborator::error_of_waiting(cx) {
            Some(waited) => waited.with_kind(error.kind),
            None => error,
        })
    }
}

/// `byComputing` after it failed on `expected`, the equation `a = b`, where its
/// sides being different data says nothing of whether they are equal: by the
/// type's own decision (SW-5569). They are closed values of an abstract type
/// (`sealed`, [`crate::abstract_types::closed_sealed_decided`]), `[1, 2].toBag =
/// [2, 1].toBag`, or have a quotient in them, whose representatives may differ,
/// `[1, 2].toSet = [2, 1].toSet`. `None` if the decision doesn't say yes, or
/// computes too large a number to say ([`crate::undo::transaction_within_words`]).
#[inline(never)]
fn refl_by_decision(
    cx: &mut Ctx,
    (a, b): (&Value, &Value),
    expected: &Value,
    sealed: bool,
) -> Result<Option<Term>> {
    let decide = |cx: &mut Ctx| match crate::auto::decide(cx, expected, 0) {
        Err(e) if !crate::undo::fatal(&e) => Ok(None),
        // A side too large to write into the decision, such as a map with the
        // proofs in it: the message can still say how the two differ.
        Err(e) if crate::undo::recoverable(cx, &e) => {
            crate::undo::recovered(cx);
            Ok(None)
        }
        decision => decision.map(Some),
    };
    if sealed {
        return crate::abstract_types::closed_sealed_decided(cx, expected, decide);
    }
    crate::undo::transaction_within_words(cx, |cx| {
        if !has_quotient(&cx.g(), a)? || !has_quotient(&cx.g(), b)? {
            return Ok(None);
        }
        let Some(decision) = decide(cx)? else {
            return Ok(None);
        };
        match crate::auto::verdict(cx, &decision)? {
            Some(true) => crate::auto::from_yes(cx, expected, decision).map(Some),
            _ => Ok(None),
        }
    })
}

/// How many parts of a value [`has_quotient`] looks at.
const QUOTIENT_PARTS: usize = 64;

/// Whether `value` is a value of a quotient, or data with one in its fields.
fn has_quotient(g: &Ev, value: &Value) -> Result<bool> {
    let mut parts = vec![value.clone()];
    for _ in 0..QUOTIENT_PARTS {
        let Some(part) = parts.pop() else {
            return Ok(false);
        };
        let part = force(g, part)?;
        if stitchwort_core::value::quot_mk_rep(&part).is_some() {
            return Ok(true);
        }
        if let Value::Ctor(_, _, fields) = part {
            parts.extend(fields.iter().cloned());
        }
    }
    Ok(false)
}

/// `byComputing` after it failed on `a = b`, in an arm of a `match` whose
/// scrutinee is still in it: on the equation rewritten along the `match`'s
/// ([`Ctx::refined_again`]).
pub(super) fn refl_refined_again(cx: &mut Ctx, expected: &Value) -> Result<Option<Term>> {
    if cx.scrutinees.is_empty() && cx.unread_scrutinees.is_empty() {
        return Ok(None);
    }
    cx.refined_again(expected, &|cx, goal| {
        let g = cx.g();
        match force(&g, goal.clone())? {
            Value::Eq(_, a, b) if crate::undo::unify(cx, &a, &b)? => Ok(Term::Refl),
            _ => Err(Diagnostic::error(
                "E-REFL",
                "`byComputing` can't prove this",
            )),
        }
    })
}

/// The builtin `byComputing` checked against `expected`, which isn't an equation.
/// Against the proposition `Unit` (`expected` is forced, so a call of a `Prop`
/// definition whose arm is `Unit` counts) it is `Unit`'s one value, as `()`
/// is: the `Void`/`Unit` counterpart of proving `True = True` (SW-6847).
#[inline(never)]
pub(super) fn rfl_against_other(cx: &mut Ctx, name: &AstName, expected: &Value) -> Result<Term> {
    cx.e.note_builtin(name);
    if let Value::Data(d, _) = expected
        && cx.g().env.registry().is_data(Builtin::Unit, *d)
    {
        return trivial(cx);
    }
    // The expected type is a placeholder its check hasn't filled (a
    // number group waiting for its type, stage 4): `byComputing` is `?x = ?x`,
    // compared with it, which waits for it (stage 6).
    if crate::queue::headed_by_pending(cx, expected)? {
        let ty = cx.fresh_meta();
        let ty = cx.eval(&ty)?;
        let x = cx.fresh_meta_of(&ty);
        let x = cx.eval(&x)?;
        let eq = Value::Eq(
            Rc::new(ty).into(),
            Rc::new(x.clone()).into(),
            Rc::new(x).into(),
        );
        return compare(cx, Term::Refl, &eq, expected);
    }
    // No type to name: say what would give one. The code and kind are a
    // mismatch's, as in `lambda_type_unknown`. A local definition that isn't
    // finished is an unknown with a name, and is named below.
    if matches!(expected, Value::Neutral(Head::Meta(m), _) if !cx.metas().meta_frozen(*m)) {
        // The compiler's own is written where its source is, such as the
        // `same` of `rewrite same`: the message doesn't name it.
        let (what, example) = match name.text == BY_COMPUTING {
            true => ("this", "(…: a = b)"),
            false => ("`byComputing`", "(byComputing: a = b)"),
        };
        return Err(cx
            .error(
                "E-TYPE-MISMATCH",
                format!("what {what} is to prove isn't known here"),
                "nothing says which equation this proves",
            )
            .with_note(format!(
                "a proof by computing takes its equation from the type expected where it is \
                 written: write that around it, as in `{example}`, or on the `let` or function \
                 it is in"
            )));
    }
    let error = cx.e.naming_locals(|| {
        cx.error(
            "E-TYPE-MISMATCH",
            "type mismatch",
            format!(
                "`byComputing` proves an equation or `Unit`, but the expected type is `{}`",
                cx.show(expected)
            ),
        )
    });
    let error = match by_decision_note(cx, expected)? {
        Some(note) => {
            let error = error.with_note(note);
            // A proof field left out is found as `byDecision` finds it.
            match cx.by_computing_field.take() {
                Some(field) => error.with_note(format!(
                    "or leave `{field}` out: a proof field left out of a record is found the \
                     same way"
                )),
                None => error,
            }
        }
        None => error,
    };
    if name.text == BY_COMPUTING || cx.e.only_tested() {
        return Err(error);
    }
    let limits = cx.g().machine.budget.limits();
    let saved = cx.g().machine.budget.start_attempt(limits);
    let parts = crate::undo::only_to_say(cx, |cx| computed_parts(cx, expected, &mut 4));
    cx.g().machine.budget.restore_attempt(saved);
    Err(match parts {
        Ok(Some(proof)) if proof != "byComputing" => {
            error.with_note(format!("each part is proved by computing: `{proof}`"))
        }
        _ => error,
    })
}

/// The proof of `goal`, an `∧` of at most `left` statements, by computing each
/// of them, as it is written: `Both byComputing byComputing`. `None` where one
/// isn't proved so. What the comparisons solve is the caller's to undo.
///
/// Depth: one frame for each `∧` on the way to a part, at most `left`.
fn computed_parts(cx: &mut Ctx, goal: &Value, left: &mut usize) -> Result<Option<String>> {
    let g = cx.g();
    match force(&g, goal.clone())? {
        Value::Data(d, parts) if g.env.registry().is_data(Builtin::And, d) => {
            let mut proof = cx.e.ctor_written(d, 0);
            for part in parts.iter() {
                match computed_parts(cx, part, left)? {
                    Some(part) if part.contains(' ') => proof.push_str(&format!(" ({part})")),
                    Some(part) => proof.push_str(&format!(" {part}")),
                    None => return Ok(None),
                }
            }
            Ok(Some(proof))
        }
        Value::Eq(_, a, b) if *left > 0 => {
            *left -= 1;
            let same = crate::undo::unify(cx, &a, &b)?;
            Ok(same.then(|| "byComputing".to_string()))
        }
        _ => Ok(None),
    }
}

/// The built-in `byComputing` as the compiler writes it in the code it
/// generates (a field value, a derived instance's laws, the step that
/// closes a `rewrite`). Users can't write the name, so nothing of theirs
/// called `byComputing` (a local variable, a type's parameter) captures it.
pub(crate) const BY_COMPUTING: &str = "%byComputing";

/// Whether `name` is the built-in `byComputing`: written where no local
/// variable has that name, or the compiler's own [`BY_COMPUTING`].
pub(super) fn by_computing(cx: &Ctx, name: &AstName) -> bool {
    name.text == BY_COMPUTING || (name.text == "byComputing" && cx.lookup("byComputing").is_none())
}

/// Whether `value` is `byComputing` alone, so that checking it is
/// [`rfl_against_equation`] or [`rfl_against_other`] at once.
pub(crate) fn bare_by_computing(value: &Expr) -> bool {
    matches!(value, Expr::Var(name) if name.text == "byComputing" || name.text == BY_COMPUTING)
}

/// The note pointing from `byComputing` to `byDecision`, where `expected`
/// is a proposition that mentions no variable: the kind of statement
/// `byDecision` is for, whether or not it has a checker.
fn by_decision_note(cx: &Ctx, expected: &Value) -> Result<Option<String>> {
    if !proof_expected(cx, expected)? {
        return Ok(None);
    }
    let term = cx.quote_folded(expected)?;
    if crate::goals::levels_in(&term, cx.level()).is_none_or(|levels| !levels.is_empty()) {
        return Ok(None);
    }
    // As this file can write it: its own `byDecision` hides the library's.
    let name = if cx.lookup("byDecision").is_some() {
        "`Std.byDecision`"
    } else {
        match cx.e.resolve_short("byDecision", false) {
            scope::Resolved::Found {
                key: "Std.byDecision",
                ..
            } => "`byDecision`",
            scope::Resolved::Missing => "`byDecision` (`import Std (byDecision)`)",
            _ => "`Std.byDecision`",
        }
    };
    Ok(Some(format!(
        "this statement has no variables, so if its kind can be checked by running it (a \
         comparison, a membership, `∧`, `∨`, `¬`), it is proved by {name}"
    )))
}

/// The items of a list literal, each checked against `elem`; `whole` is the
/// type of the list.
fn list_parts(cx: &mut Ctx, items: &[Expr], whole: &Value, elem: &Value) -> Result<Vec<ListPart>> {
    // In order: a number literal in an item waits while the element
    // type is unknown (K4), so a later item can still say it. A
    // `..xs` item is a list of the same type (docs/proposals/
    // list-spread.md).
    let mut parts: Vec<ListPart> = Vec::new();
    for item in items {
        if let Expr::Spread(list_expr, _) = item {
            let term = spread(cx, list_expr, whole, elem)?;
            parts.push(ListPart::Spread(term));
        } else {
            let term = check(cx, item, elem)?;
            match parts.last_mut() {
                Some(ListPart::Items(run)) => run.push(term),
                _ => parts.push(ListPart::Items(vec![term])),
            }
        }
    }
    Ok(parts)
}

/// The list literal `expr`, with `items`, checked against `expected`, the
/// data type `d` applied to `params` (named `named`).
#[inline(never)]
pub(super) fn list_literal(
    cx: &mut Ctx,
    expr: &Expr,
    items: &[Expr],
    (d, params): (DataId, &[Value]),
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    warn_range_in_brackets(cx, items);
    let (list, nil) = builtin_ctor(cx, Builtin::Nil)?;
    let (_, cons) = builtin_ctor(cx, Builtin::Cons)?;
    if d != list {
        return fallback_named(cx, expr, expected, named);
    }
    // Where nothing has said the items' type, functions whose abilities
    // differ get one they all fit. Here rather than in `infer_list`: a dot
    // call's receiver is checked as an argument first (`List.length [f, g]`).
    let (parts, elem) = if crate::row_joins::is_open(cx, &params[0])? {
        let whole = crate::row_joins::Whole::List;
        crate::row_joins::check_joining(cx, expr.span(), whole, params[0].clone(), |cx, elem| {
            list_parts(cx, items, &Value::Data(d, vec![elem.clone()].into()), elem)
        })?
    } else {
        (
            list_parts(cx, items, expected, &params[0])?,
            params[0].clone(),
        )
    };
    // A long literal would be a `Cons` chain as deep as it is long,
    // and every pass over terms recurses on that depth (the checker,
    // zonking, lowering, code generation, …): so it's cut into chunks
    // joined by a balanced tree of `append`s, which is as deep as a
    // chunk plus the logarithm of their number (SW-62).
    // Chunking is a fallback: evaluating the `append`s costs about
    // 200 steps an element, so a literal that fits the stack as one
    // chain stays one (SW-332: `byComputing` on a 20,000-element literal got
    // six times dearer).
    let count: usize = parts
        .iter()
        .map(|p| match p {
            ListPart::Items(run) => run.len(),
            ListPart::Spread(_) => 0,
        })
        .sum();
    let chunk = if count <= cx.e.options.limits.stack / LITERAL_BYTES {
        usize::MAX
    } else {
        LITERAL_CHUNK
    };
    let append = |cx: &mut Ctx| -> Result<Term> {
        Ok(Term::app_icit(
            Term::Def(builtin_def(cx, Builtin::Append)?),
            cx.quote_folded(&elem)?,
            Icit::Implicit,
        ))
    };
    // Built from the right: `rest` is what follows the part, none
    // at the end, where a run ends in `Nil` and a spread is the tail
    // itself.
    let mut rest: Option<Term> = None;
    for part in parts.into_iter().rev() {
        rest = Some(match (part, rest) {
            (ListPart::Spread(term), None) => term,
            (ListPart::Spread(term), Some(rest)) => {
                let append = append(cx)?;
                Term::app(Term::app(append, term), rest)
            }
            (ListPart::Items(run), rest) => {
                let mut chunks: Vec<Term> = run
                    .chunks(chunk)
                    .map(|chunk| {
                        let mut term = match (&rest, run.len() <= chunk.len()) {
                            (Some(rest), true) => rest.clone(),
                            _ => Term::Ctor(list, nil, Vec::new()),
                        };
                        for item in chunk.iter().rev() {
                            term = Term::ctor(list, cons, vec![item.clone(), term]);
                        }
                        term
                    })
                    .collect();
                if chunks.len() > 1 {
                    let append = append(cx)?;
                    while chunks.len() > 1 {
                        let mut joined = Vec::with_capacity(chunks.len().div_ceil(2));
                        let mut pairs = chunks.into_iter();
                        while let Some(a) = pairs.next() {
                            joined.push(match pairs.next() {
                                Some(b) => Term::app(Term::app(append.clone(), a), b),
                                None => a,
                            });
                        }
                        chunks = joined;
                    }
                }
                let built = chunks
                    .pop()
                    .unwrap_or_else(|| Term::Ctor(list, nil, Vec::new()));
                match rest {
                    // A run short enough to be one chunk has `rest`
                    // as its tail already.
                    Some(rest) if run.len() > chunk => {
                        let append = append(cx)?;
                        Term::app(Term::app(append, built), rest)
                    }
                    _ => built,
                }
            }
        });
    }
    Ok(rest.unwrap_or_else(|| Term::Ctor(list, nil, Vec::new())))
}

/// Constructor `c` of `d` applied to `args`, checked against `expected`.
#[inline(never)]
pub(super) fn ctor_against(
    cx: &mut Ctx,
    d: DataId,
    c: usize,
    args: &[CtorArg],
    expected: &Value,
) -> Result<Term> {
    let (term, ty) = ctor_app(cx, d, c, args, Some(expected))?;
    if cx.unify(&ty, expected)? {
        Ok(term)
    } else {
        Err(cx.mismatch(expected, &ty))
    }
}

/// A constructor with its fields named (`Ctor { f = x }`), checked against
/// `expected`.
#[inline(never)]
pub(super) fn ctor_fields_against(
    cx: &mut Ctx,
    ctor: &AstName,
    fields: &[(AstName, Expr)],
    span: Span,
    expected: &Value,
) -> Result<Term> {
    match records::ctor_fields(cx, ctor, fields, span, Some(expected))? {
        records::Construction::Positional(positional) => check_inner(cx, &positional, expected),
        records::Construction::Argument(positional, hint) => check_inner(cx, &positional, expected)
            .map_err(|e| match &hint {
                Some(hint) => hint.apply(e),
                None => e,
            }),
        records::Construction::Defaults(d, c) => {
            Ok(crate::defaults::ctor_with_defaults(cx, d, c, fields, Some(expected))?.0)
        }
    }
}

/// A quotient form, with the expected type to find its implicit arguments
/// from.
#[inline(never)]
pub(super) fn quotient_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let (form, args) = crate::quot::applied(cx, expr).expect("just checked");
    let (term, ty) = crate::quot::elaborate(cx, form, &args, Some(expected))?;
    compare(cx, term, &ty, expected)
}

/// `'a'` is `MkChar 97 byComputing`: the kernel checks that 97 is a scalar value by
/// computing `isScalar 97`.
pub(super) fn char_term(cx: &Ctx, c: char) -> Result<Term> {
    let (char_data, mk_char) = builtin_ctor(cx, Builtin::MkChar)?;
    let code = Term::Nat(Rc::new(u32::from(c).into()));
    Ok(Term::ctor(char_data, mk_char, vec![code, Term::Refl]))
}

/// The longest range the `W-RANGE-IN-BRACKETS` note quotes back; longer ones
/// get the generic wording.
pub(super) const RANGE_QUOTE_MAX: usize = 40;

/// The code of `W-RANGE-IN-BRACKETS`.
pub(super) const RANGE_IN_BRACKETS: &str = "W-RANGE-IN-BRACKETS";

/// `W-RANGE-IN-BRACKETS`: a list literal whose only item is a range is a
/// list of one list, which is almost never meant (docs/proposals/ranges.md
/// §5). `[(0 ..< n)]` says it is.
pub(super) fn warn_range_in_brackets(cx: &Ctx, items: &[Expr]) {
    let [range @ Expr::Binary(BinOp::Range | BinOp::RangeThrough, ..)] = items else {
        return;
    };
    let span = items[0].span();
    let mut seen = cx.e.attempt.lambda_warnings.borrow_mut();
    if seen
        .iter()
        .any(|w| w.code == RANGE_IN_BRACKETS && w.labels.first().is_some_and(|l| l.span == span))
    {
        return;
    }
    // The elaborator has no source text (`negative_argument_note`), so the
    // range is shown from its syntax tree, as `queue::syntax` prints it.
    let written = crate::queue::syntax(range);
    let note = if written.contains('\n') || written.chars().count() > RANGE_QUOTE_MAX {
        "write `0 ..< n` for the numbers, or `[(0 ..< n)]` if a list holding a list is meant"
            .to_string()
    } else {
        format!(
            "write `{written}` for the numbers, or `[({written})]` if a list holding a list is meant"
        )
    };
    seen.push(
        Diagnostic::warning(
            RANGE_IN_BRACKETS,
            "this is a list with one element, the range inside the brackets; a range is already a list, so drop the brackets",
        )
        .with_label(span, "this range is the list's only element")
        .with_note(note),
    );
}

/// `Std.List.range a b`, or `Std.Int.range` when `int`; `b + 1` for `a ..= b`.
pub(super) fn range_call(op: BinOp, a: &Expr, b: &Expr, int: bool) -> Expr {
    let span = a.span().to(b.span());
    let end = match op {
        BinOp::RangeThrough => Expr::Binary(
            BinOp::Add,
            Box::new(b.clone()),
            Box::new(Expr::Num(1u32.into(), b.span())),
            b.span(),
        ),
        _ => b.clone(),
    };
    Expr::App(
        Box::new(Expr::App(
            Box::new(Expr::Var(AstName {
                text: if int {
                    "Std.Int.range"
                } else {
                    "Std.List.range"
                }
                .to_string(),
                span,
            })),
            Box::new(a.clone()),
        )),
        Box::new(end),
    )
}

/// Whether `ty` is `List Int`: what makes the numeral ends of a range `Int`
/// (SW-5407).
pub(super) fn is_int_list(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let Some(int) = g.env.registry().loaded_data(Builtin::Int) else {
        return Ok(false);
    };
    let Value::Data(d, params) = force(&g, ty.clone())? else {
        return Ok(false);
    };
    if !g.env.registry().is_data(Builtin::List, d) {
        return Ok(false);
    }
    let Some(elem) = params.first() else {
        return Ok(false);
    };
    Ok(matches!(force(&g, elem.clone())?, Value::Data(e, _) if e == int))
}

/// `a ..< b` is `List.range a b`, and `a ..= b` is `List.range a (b + 1)`
/// (docs/proposals/ranges.md §6.2). They are calls of the definition, not its
/// unfolding, so goals and messages print them back as ranges. On `Int`
/// ends they are `Int.range` (§7), and on a `new` type over `Nat` the `Nat`
/// range mapped through its constructor.
pub(super) fn range(cx: &mut Ctx, op: BinOp, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    if let Some(ranged) = crate::new_types::range(cx, op, a, b)? {
        return Ok(ranged);
    }
    let int = is_int_range(cx, a, b)?;
    let call = range_call(op, a, b, int);
    infer(cx, &call).map_err(|e| range_error_note(e, op, a, b, int))
}

/// `e`, from elaborating a range, with a note when it is a mismatch at an
/// end. Only an end that isn't a number: a mismatch inside an operand
/// (`xs ++ 0 ..< 2` reads as `(xs ++ 0) ..< 2`) is its own error.
pub(super) fn range_error_note(
    e: Diagnostic,
    op: BinOp,
    a: &Expr,
    b: &Expr,
    int: bool,
) -> Diagnostic {
    let at_operand = e
        .labels
        .iter()
        .any(|l| l.span == a.span() || l.span == b.span());
    if e.code == "E-TYPE-MISMATCH" && at_operand {
        let symbol = op.symbol();
        e.with_note(if int {
            format!(
                "`{symbol}` with an `Int` end needs both ends `Int`: turn a `Nat` end into one with `.toInt`"
            )
        } else {
            format!(
                "`{symbol}` makes a list of numbers, and ranges exist for `Nat` and `Int` (and `new` types over `Nat`)"
            )
        })
    } else {
        e
    }
}

/// Whether an end of `a ..< b` is an `Int`: a negative numeral, or an
/// expression inferred as one and then forgotten, as
/// `new_types::range_type` does, so the range is elaborated once. A
/// numeral takes its type from the other end; an end that doesn't infer
/// decides nothing (its own error is reported when the range is built).
pub(super) fn is_int_range(cx: &mut Ctx, a: &Expr, b: &Expr) -> Result<bool> {
    let Some(int) = cx.g().env.registry().loaded_data(Builtin::Int) else {
        return Ok(false);
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let mut found = false;
    for end in [a, b] {
        match crate::numbers::literal(end) {
            Some((_, true)) => {
                found = true;
                break;
            }
            Some((_, false)) => continue,
            None => {}
        }
        let ty = match infer(cx, end) {
            Ok((_, ty)) => ty,
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => continue,
        };
        if matches!(force(&cx.g(), ty)?, Value::Data(d, _) if d == int) {
            found = true;
            break;
        }
    }
    snapshot.restore(cx);
    Ok(found)
}

/// `a ++ b`: `textAppend` for texts, `append` for lists, `Bytes.append` for
/// `Bytes`, chosen by the type of `a`. What in `a` can't say its type yet (a record literal, a `.field`, a
/// number) waits in the queue, so `a` is always inferred first and `b`
/// checked against it. While that type is an unknown, the choice waits for
/// it as a number group's operator does (stage 7, D2126): `1 ++ 2` is
/// reported once the `1` has taken its default, `Nat`.
///
/// A lambda in `a` says itself what its type is then. Where that isn't what is
/// expected, `a` is checked against it in the last check of the body
/// ([`append_against`]).
pub(super) fn append(cx: &mut Ctx, at: Span, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    if holds_lambda(a) {
        cx.e.decl.last_check.note_left(at, a.span());
    }
    let (a, ty) = infer(cx, a)?;
    let (a, ty) = insert(cx, a, ty)?;
    let b = check(cx, b, &ty)?;
    let joined = Append {
        a,
        b,
        ty: ty.clone(),
        at,
    };
    if let Value::Neutral(Head::Meta(_), _) = force(&cx.g(), ty.clone())? {
        let error = joined.error(cx);
        let term = crate::queue::queue(cx, Rc::new(joined), ty.clone(), ty.clone(), error)?;
        return Ok((term, ty));
    }
    Ok((joined.joined(cx)?, ty))
}

/// `a ++ b`, with a lambda in `a`, against `expected`, in the last check of a
/// body ([`crate::last_check`]): both sides are checked against it, each once,
/// so a chain takes no more checks than it has parts.
#[inline(never)]
pub(super) fn append_against(
    cx: &mut Ctx,
    (a, b): (&Expr, &Expr),
    at: Span,
    expected: &Value,
) -> Result<Term> {
    let a = check(cx, a, expected)?;
    let b = check(cx, b, expected)?;
    let ty = expected.clone();
    Append { a, b, ty, at }.joined(cx)
}

/// Whether `expr` is a lambda, or a list, a tuple or a call that is given one.
pub(super) fn holds_lambda(expr: &Expr) -> bool {
    let mut left = vec![expr];
    while let Some(e) = left.pop() {
        match e {
            Expr::Lam(..) | Expr::TypedLam(..) => return true,
            Expr::Bracketed(inner, _) | Expr::NamedArg(_, inner, _, _) => left.push(inner),
            Expr::List(items, _) => left.extend(items),
            Expr::App(a, b) | Expr::Tuple(a, b, _) => left.extend([&**a, &**b]),
            _ => {}
        }
    }
    false
}

/// `a ++ b`, elaborated, of type `ty`: the call, once `ty` is known, or a
/// check queued until it is ([`append`]).
pub(super) struct Append {
    a: Term,
    b: Term,
    ty: Value,
    /// The whole operation, where hover on its `++` finds the function.
    at: Span,
}

impl Append {
    /// The call that joins them, chosen by their type.
    pub(super) fn joined(&self, cx: &Ctx) -> Result<Term> {
        let text = builtin_data(cx, Builtin::Text)?;
        let list = builtin_data(cx, Builtin::List)?;
        // Not bound yet in the core's files before core/Bytes.sw, which
        // join texts and lists.
        let bytes = cx.g().env.registry().loaded_data(Builtin::Bytes);
        let head = match force(&cx.g(), self.ty.clone())? {
            Value::Data(d, _) if d == text => {
                let id = builtin_def(cx, Builtin::TextAppend)?;
                cx.e.note_operator(self.at, id);
                Term::Def(id)
            }
            Value::Data(d, params) if d == list => {
                let elem = cx.quote_folded(&params[0])?;
                let id = builtin_def(cx, Builtin::Append)?;
                cx.e.note_operator(self.at, id);
                Term::app_icit(Term::Def(id), elem, Icit::Implicit)
            }
            Value::Data(d, _) if Some(d) == bytes => {
                let id = builtin_def(cx, Builtin::BytesAppend)?;
                cx.e.note_operator(self.at, id);
                Term::Def(id)
            }
            _ => return Err(self.error(cx)),
        };
        Ok(Term::app(Term::app(head, self.a.clone()), self.b.clone()))
    }

    /// What they are isn't a text, a list or a `Bytes`, or (while their type
    /// is an unknown, the error if it stays one) nothing says which.
    pub(super) fn error(&self, cx: &Ctx) -> Diagnostic {
        if let Ok(Value::Neutral(Head::Meta(_), _)) = force(&cx.g(), self.ty.clone()) {
            return cx
                .error(
                    "E-TYPE-MISMATCH",
                    "`++` joins two texts, two lists or two `Bytes`",
                    "nothing here says whether this joins texts, lists or `Bytes`",
                )
                .with_note("give one side a type: `(xs: List Nat) ++ ys`");
        }
        let other = cx.show(&self.ty);
        // Another type declared with the library's `Bytes`' name (a
        // program's own `Bytes`): the library's is named in full. A
        // declared name is dotted from its module's root (`Probe.Bytes`
        // under `namespace Probe`), so it is the last part that clashes.
        let g = cx.g();
        let last = |name: &stitchwort_core::Name| name.rsplit('.').next().map(str::to_string);
        if let Ok(Value::Data(d, _)) = force(&g, self.ty.clone())
            && let Some(bytes) = g.env.registry().loaded_data(Builtin::Bytes)
            && d != bytes
            && last(g.data(d).name()) == last(g.data(bytes).name())
        {
            let library = g.data(bytes).path().to_string();
            return cx
                .error(
                    "E-TYPE-MISMATCH",
                    format!("`++` joins two texts, two lists or two `{library}`"),
                    format!(
                        "this is {} `{other}`, another type than the library's `{library}`",
                        crate::article(&other)
                    ),
                )
                .with_note("`++` isn't an interface: a type of your own needs its own function");
        }
        cx.error(
            "E-TYPE-MISMATCH",
            "`++` joins two texts, two lists or two `Bytes`",
            format!("this is {} `{}`", crate::article(&other), other),
        )
    }
}

impl crate::queue::Check for Append {
    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        Ok(crate::queue::Resumed::Done(self.joined(cx)?))
    }

    fn display(&self, cx: &Ctx) -> Option<String> {
        let (a, b) = (cx.show_written(&self.a), cx.show_written(&self.b));
        Some(format!("({a} ++ {b})"))
    }
}

/// `if c then a else b` is `ifThenElse c (_ => a) (_ => b)`, and
/// `if h : P then a else b` is `elimDec (decision for P) (h => a) (h => b)`.
/// The branches are functions so only the chosen one is evaluated.
///
/// `if c` with no binder where `c` isn't a `Bool` but a proposition is
/// `if _ : c` (as in Lean): `if x < y`. The `Bool` reading is tried first,
/// exactly as before, so a `Bool` condition elaborates as it always has;
/// only if it fails is everything it did undone and `c` tried as a
/// proposition. If that fails too, the `Bool` reading's error is reported,
/// unless `c` is a proposition with no decision procedure.
///
/// The branches are checked against `named`, the goal as written (`expected`
/// before it was forced), which `check` forces again: a `match` at the end
/// of a branch then sees a call of a `Prop` definition folded
/// ([`crate::matching::check_match_named`]).
pub(crate) fn check_if(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &Expr,
    otherwise: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let Some(h) = binder.filter(|_| cx.e.records_lint_facts()) else {
        return check_if_branches(cx, binder, cond, then, otherwise, expected, named);
    };
    let lists = match cx.e.decl.in_hint_trial.get() {
        true => None,
        false => crate::lint_if_name::if_name_uses(h, then, otherwise),
    };
    // Where the bare `if` would give its branches another fact than `h`, or
    // none, the name is judged on the elaborated branches, so after them.
    let decreasing = crate::logic::in_decreasing(cx);
    let same_fact = match &lists {
        Some(lists) if !decreasing => bare_condition_binds_proof(cx, cond, expected, lists)?,
        _ => false,
    };
    let term = check_if_branches(cx, binder, cond, then, otherwise, expected, named);
    let needless = same_fact
        || match (&term, &lists) {
            (Ok(term), lists) if decreasing => {
                !branches_use_proof(cx, term, decreasing)? && lists.is_some()
            }
            (Ok(term), Some(lists)) => {
                let used = crate::lint_fact_hints::apart(cx, |cx| {
                    branches_use_proof(cx, term, decreasing).unwrap_or(true)
                });
                !used
                    || crate::lint_if_name::bare_if_checks(cx, lists, |cx| {
                        check_if_branches(cx, None, cond, then, otherwise, expected, named)
                    })
            }
            _ => false,
        };
    if needless {
        cx.e.note_lint_if_name(h.span);
    }
    term
}

/// Whether an elaborated `if h:` (`elimDec d (h => a) (h => b)`) may use
/// `h` in a branch where the source doesn't: a recursive call's proof in a
/// `decreasing` definition, or `arithmetic` reading it from scope. The bare
/// `if` would bind that proof as `_`, and a used `_` gives the definition a
/// `%plain` form and states its `unfold` with it (`decreasing/plain.rs`):
/// another hash and other goals. An unsolved metavariable left in a branch
/// counts as a use, and so does another term than that `elimDec` outside a
/// `decreasing` definition, where the bare `if` is then tried.
fn branches_use_proof(cx: &mut Ctx, term: &Term, decreasing: bool) -> Result<bool> {
    let Ok(term) = cx.e.zonk_keeping(term, cx.level(), &|_| true) else {
        return Ok(true);
    };
    let elim = builtin_def(cx, Builtin::ElimDec)?;
    let (head, args) = term.spine();
    if !matches!(head, Term::Def(d) if *d == elim) || args.len() != 5 {
        return Ok(!decreasing);
    }
    Ok(args[3..].iter().any(|branch| match branch.strip_loc() {
        Term::Lam(_, _, body, _) => {
            body.mentions(0) || body.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
        }
        _ => true,
    }))
}

/// [`check_if`] after its lint note.
pub(super) fn check_if_branches(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &Expr,
    otherwise: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let before = crate::both_branches::before(cx, named);
    let checked = if_branches(cx, binder, cond, then, otherwise, expected, named);
    checked.map_err(|e| {
        let branches = (binder, then, otherwise);
        behind_condition(
            cx,
            e,
            before,
            cond.span(),
            branches,
            named,
            |cx, test, then, otherwise| {
                if_branches(cx, None, test, then, otherwise, expected, named)
            },
        )
    })
}

/// `e`, the error of an `if` on the condition at `cond`, with those of its
/// branches beside it where the condition is what failed
/// ([`crate::both_branches::behind_test`]). `check` checks them on the test it
/// is given.
#[cold]
#[inline(never)]
pub(crate) fn behind_condition(
    cx: &mut Ctx,
    e: Diagnostic,
    before: Option<crate::both_branches::Before>,
    cond: Span,
    (binder, then, otherwise): (Option<&AstName>, &Expr, &Expr),
    goal: &Value,
    mut check: impl FnMut(&mut Ctx, &Expr, &Expr, &Expr) -> Result<Term>,
) -> Diagnostic {
    // The `else` of an `if` line's readings is the compiler's.
    let written = otherwise.span();
    if written.start == written.end {
        return e;
    }
    // Its proof is of a proposition that isn't known.
    let proof_used =
        |branch: &Expr| binder.is_some_and(|h| crate::lint::mentions_variable(branch, &h.text));
    let left_out = |branch: &Expr| proof_used(branch).then(|| Expr::Hole(branch.span()));
    let (no_then, no_else) = (left_out(then), left_out(otherwise));
    let branches: Vec<Span> = [(then, &no_then), (otherwise, &no_else)]
        .into_iter()
        .filter(|(_, left_out)| left_out.is_none())
        .map(|(branch, _)| branch.span())
        .collect();
    if branches.is_empty() {
        return e;
    }
    let then = no_then.as_ref().unwrap_or(then);
    let otherwise = no_else.as_ref().unwrap_or(otherwise);
    let check = &mut |cx: &mut Ctx, test: &Expr| check(cx, test, then, otherwise);
    crate::both_branches::behind_test(cx, e, before, cond, branches, goal, check)
}

/// [`check_if_branches`], but for what is behind a condition that fails.
fn if_branches(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &Expr,
    otherwise: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    // A probe's steps: `then` and `else`, each with `h` in scope.
    if binder.is_some()
        && cx.e.records_steps(Span {
            end: otherwise.span().end,
            ..cond.span()
        })
    {
        let heads = [
            Span {
                start: cond.span().end,
                end: then.span().start,
                ..cond.span()
            },
            Span {
                start: then.span().end,
                end: otherwise.span().start,
                ..cond.span()
            },
        ];
        fn branch<'a>(
            index: usize,
            head: Span,
            body: &'a Expr,
        ) -> impl FnMut(&mut Ctx, &Value) -> Result<Term> + 'a {
            move |cx, expected| {
                note_binder_step(cx, StepForm::If, head, Some((index, 2)), expected, expected);
                check(cx, body, expected)
            }
        }
        return check_if_with(
            cx,
            binder,
            cond,
            &mut CheckedBranch {
                run: branch(0, heads[0], then),
                hides_proof: false,
                spans: || vec![then.span()],
            },
            &mut CheckedBranch {
                run: branch(1, heads[1], otherwise),
                hides_proof: false,
                spans: || vec![otherwise.span()],
            },
            expected,
            named,
        );
    }
    check_if_with(
        cx,
        binder,
        cond,
        &mut { then },
        &mut { otherwise },
        expected,
        named,
    )
}

/// Whether the branches of the bare `if cond` have the fact that those of
/// `if h: cond` do, for `L-IF-NAME-UNUSED`: always for proofs; else where
/// `cond` is read as a proposition (a comparison, a conjunction of them). On
/// a plain `Bool` they get it only where a proof in them fails without it in
/// one of the ways [`wants_test_fact`] knows. Reading `cond` is undone.
fn bare_condition_binds_proof(
    cx: &mut Ctx,
    cond: &Expr,
    expected: &Value,
    lists: &[crate::lint_if_name::ArithmeticUse],
) -> Result<bool> {
    fn binds(cx: &mut Ctx, cond: &Expr, expected: &Value) -> Result<bool> {
        if proof_expected(cx, expected)? {
            return Ok(true);
        }
        let snapshot = crate::undo::Snapshot::take(cx);
        let read = crate::undo::attempt(cx, |cx| {
            Ok(matches!(
                crate::logic::condition(cx, cond, "if")?,
                crate::logic::Condition::Decided { .. }
                    | crate::logic::Condition::Conjunction { .. }
            ))
        });
        snapshot.restore(cx);
        Ok(read?.unwrap_or(false))
    }
    if !lists.is_empty() {
        let read = crate::undo::for_a_hint(cx, |cx| binds(cx, cond, expected))?;
        return Ok(read.unwrap_or(false));
    }
    let read = crate::lint_fact_hints::apart(cx, |cx| binds(cx, cond, expected));
    Ok(read.unwrap_or(false))
}

/// One branch of an `if`: an expression, or for a guarded arm of a `match`
/// (`Tree::Guard`) code that checks the arm or the arms below it.
pub(crate) trait IfBranch {
    fn check(&mut self, cx: &mut Ctx, expected: &Value) -> Result<Term>;

    /// Whether the branch binds the proof of the condition as `_`, out of
    /// reach of the name the other branch has: the arms below a guarded arm
    /// didn't write its `if h: P`.
    fn hides_proof(&self) -> bool {
        false
    }

    /// The branch as written, where it is an expression: what
    /// [`bool_if_as_match`] re-reads when the plain `if` on a `Bool` test
    /// wants the test's fact.
    fn as_expr(&self) -> Option<&Expr> {
        None
    }

    /// Where the code of the branch is written.
    fn spans(&self) -> Vec<Span>;
}

impl IfBranch for &Expr {
    fn check(&mut self, cx: &mut Ctx, expected: &Value) -> Result<Term> {
        check(cx, self, expected)
    }

    fn as_expr(&self) -> Option<&Expr> {
        Some(self)
    }

    fn spans(&self) -> Vec<Span> {
        vec![self.span()]
    }
}

/// A branch checked by `run`, written at `spans`.
pub(crate) struct CheckedBranch<F, S> {
    pub run: F,
    pub hides_proof: bool,
    pub spans: S,
}

impl<F, S> IfBranch for CheckedBranch<F, S>
where
    F: FnMut(&mut Ctx, &Value) -> Result<Term>,
    S: Fn() -> Vec<Span>,
{
    fn check(&mut self, cx: &mut Ctx, expected: &Value) -> Result<Term> {
        (self.run)(cx, expected)
    }

    fn hides_proof(&self) -> bool {
        self.hides_proof
    }

    fn spans(&self) -> Vec<Span> {
        (self.spans)()
    }
}

/// [`check_if`] with its branches given as [`IfBranch`]es, each checked
/// against `named`.
pub(crate) fn check_if_with(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    // `ifThenElse` and `elimDec` return a `Type`; an `if` whose branches
    // prove a proposition is `Decidable.elimProof` instead (SW-1015).
    if proof_expected(cx, expected)? {
        return check_proof_if(cx, binder, cond, then, otherwise, expected, named);
    }
    check_if_in(cx, binder, cond, then, otherwise, expected, named)
}

/// Whether `expected` is known to be a proposition: an equation or a
/// proposition's data type at once, or anything else whose type the kernel
/// infers to be `Prop` (`x ∈ xs`, a `Prop`-valued definition stuck on a
/// variable). Not when that can't be inferred yet (a metavariable).
pub(crate) fn proof_expected(cx: &Ctx, expected: &Value) -> Result<bool> {
    if let Some(known) = crate::omega::is_prop(cx, expected)? {
        return Ok(known);
    }
    let g = cx.g();
    let ty = force(&g, expected.clone())?;
    // An unknown (`let v := if …`) can't be inferred: said before the
    // kernel's context is made, which reads back every variable's value in
    // full (a `let` of a large computation: effect_differential, SW-1051).
    if matches!(ty, Value::Sort(_) | Value::Neutral(Head::Meta(_), _)) {
        return Ok(false);
    }
    let term = cx.quote_folded(&ty)?;
    let mut kcx = crate::rewrite::kernel_context(cx)?;
    // Glued: only whether the sort is `Prop` is kept.
    match crate::kernel::infer(&mut kcx, &term) {
        Ok((_, sort)) => Ok(matches!(force(&g, sort)?, Value::Sort(Sort::Prop))),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

/// The proposition an `if` with no expected type proves, read off its
/// branches: the first of `then` and `otherwise` that can be inferred on its
/// own (outside the scope of the condition's proof) and has a proposition for
/// its type. A fresh unknown can't stand for it, since it would be solved with
/// a proposition where a `Type` is expected (`E-UNIVERSE`); the other branch
/// is then checked against this type, so a different proposition is a type
/// mismatch. Everything the probe does is undone, and a type that still
/// mentions an unknown the probe made is not used. `None` where neither
/// branch is a proof, or each needs the condition's proof to be inferred.
pub(super) fn proof_branch_type(
    cx: &mut Ctx,
    then: &Expr,
    otherwise: &Expr,
) -> Result<Option<Value>> {
    for branch in [then, otherwise] {
        let snapshot = crate::undo::Snapshot::take(cx);
        let found = crate::undo::attempt(cx, |cx| {
            let (_, ty) = infer(cx, branch)?;
            if crate::interfaces::has_unsolved(cx, &ty)? || !proof_expected(cx, &ty)? {
                return Ok(None);
            }
            // Quoted before the undo, so the type doesn't depend on anything
            // the probe solved.
            Ok(Some(cx.quote_folded(&ty)?))
        })?;
        snapshot.restore(cx);
        if let Some(Some(term)) = found {
            return Ok(Some(cx.eval(&term)?));
        }
    }
    Ok(None)
}

/// An `if` whose branches are proofs (SW-1015, before which it was
/// `E-UNIVERSE`, SW-373): `if h: P then a else b` is `Decidable.elimProof d
/// (h => a) (h => b)`, the `Prop` form of `Decidable.elim`, with `h: P` in
/// `a` and `h: Not P` in `b`, as for data. `if c then a else b` on a `Bool`
/// `c` decides `c = True` with `Bool.decTrue c`, and on a decided
/// proposition is `if _: c`. Being a proof, the whole `if` is erased: the
/// decision is never run, and any two such proofs are equal (`elimProof` is
/// an ordinary theorem, matching on the decision, which the kernel checks).
pub(super) fn check_proof_if(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let (name, prop, decision) = proof_condition(cx, binder, cond)?;
    proof_if(cx, name, prop, decision, then, otherwise, expected, named)
}

/// The condition of an `if` whose branches are proofs: the name its proof
/// is bound by (`_` without `if h:`), the proposition, and a decision of it
/// (`Bool.decTrue c` for a `Bool` `c`).
pub(super) fn proof_condition<'n>(
    cx: &mut Ctx,
    binder: Option<&'n AstName>,
    cond: &Expr,
) -> Result<(&'n str, Term, Term)> {
    Ok(match binder {
        Some(h) => {
            let (prop, decision) = if_h_condition(cx, h, cond)?;
            (h.text.as_str(), prop, decision)
        }
        None => match crate::logic::condition(cx, cond, "if")?.decided_now(cx, cond.span())? {
            crate::logic::Condition::Decided { prop, decision } => ("_", prop, decision.term(cx)?),
            crate::logic::Condition::Bool(c)
            | crate::logic::Condition::Conjunction { as_bool: c, .. } => {
                let prop = crate::logic::true_prop(cx, c.clone())?;
                let dec_true = builtin_def(cx, Builtin::DecTrue)?;
                ("_", prop, Term::app(Term::Def(dec_true), c))
            }
            crate::logic::Condition::Waiting { .. } => {
                unreachable!("decided_now decides a waiting condition")
            }
        },
    })
}

/// Prints one line about a proof guard the elaborator tried to refine when
/// `STITCHWORT_TRACE_GUARDS` is set: `refined`, `split in place`, or `fell
/// back to the unrefined split`, the last with why.
pub(super) fn trace_guard(outcome: &str, reason: Option<&str>, span: stitchwort_syntax::Span) {
    let line = match reason {
        Some(reason) => format!("guard: {outcome}: {reason}"),
        None => format!("guard: {outcome}"),
    };
    crate::metrics::trace("STITCHWORT_TRACE_GUARDS", &line, span.start);
}

/// A guarded arm of a `match` (`lib.rs`, `check_guard`), checked as `if
/// h: cond then <the arm> else <the arms below>`. Where the arm proves
/// something, the guard refines the goal and the hypotheses as `match h:
/// cond with | True => … | False => …` does (D3701,
/// docs/proposals/guard-refinement.md), keeping the facts D3699 gives the
/// arms: a `Bool` guard `c` gives `c = True` to the arm and `c = False` to
/// the arms below, a decided proposition `p` gives `p` and `¬p`. Where the
/// goal can't be generalised ([`crate::matching::refined_guard`]), the
/// split is the plain one of an `if` that proves something.
pub(crate) fn check_guard_if(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    expected: &Value,
) -> Result<Term> {
    if !proof_expected(cx, expected)? {
        return check_if_in(cx, binder, cond, then, otherwise, expected, expected);
    }
    let (name, prop, decision) = proof_condition(cx, binder, cond)?;
    let g = cx.g();
    // A `Bool` test (`c`, `a && b`, or `if h: c = True`) is split on
    // itself, and its facts are the split's equation, `c = True` and `c =
    // False`; any other proposition on its decision's test, its facts made
    // from the equation by `sound` and `refute`.
    let tested = match prop.strip_loc() {
        Term::Eq(_, lhs, rhs)
            if matches!(rhs.strip_loc(), Term::Ctor(d, 1, args)
                if args.is_empty() && Some(*d) == g.env.registry().data(Builtin::Bool)) =>
        {
            Some((**lhs).clone())
        }
        _ => None,
    };
    let scrutinee = match &tested {
        Some(c) => c.clone(),
        None => match crate::bind::comparison_in(&g, &decision) {
            Some(direct) => direct,
            None => Term::app(
                Term::app_icit(
                    Term::Def(builtin_def(cx, Builtin::Holds)?),
                    prop.clone(),
                    Icit::Implicit,
                ),
                decision.clone(),
            ),
        },
    };
    let decidable = builtin_data(cx, Builtin::Decidable)?;
    let refute = builtin_def(cx, Builtin::Refute)?;
    let base = cx.level();
    let span = cond.span();
    let refine = |cx: &mut Ctx,
                  then: &mut dyn IfBranch,
                  otherwise: &mut dyn IfBranch,
                  in_place: bool,
                  proofs_taken: bool|
     -> Result<Option<Term>> {
        let mut arm = |cx: &mut Ctx, holds: bool, goal: &Value, equation: usize| -> Result<Term> {
            let body: &mut dyn IfBranch = if holds { &mut *then } else { &mut *otherwise };
            let name = if body.hides_proof() { "_" } else { name };
            let g = cx.g();
            let eq = Term::Var(cx.level() - 1 - equation);
            let (fact, ty, written) = match &tested {
                Some(_) => (eq, cx.types[equation].clone(), None),
                None => {
                    let shift = |t: &Term| t.shift(&g, cx.level() - base, 0);
                    let (prop, decision) = (shift(&prop)?, shift(&decision)?);
                    let prop_value = cx.eval(&prop)?;
                    if holds {
                        let sound = Term::Proj(decidable, 1, Rc::new(decision));
                        (Term::app(sound, eq), prop_value, Some(prop))
                    } else {
                        let not = builtin_def(cx, Builtin::Not)?;
                        let not_prop = stitchwort_core::value::apply(
                            &g,
                            cx.eval(&Term::Def(not))?,
                            prop_value,
                        )?;
                        let written = Term::app(Term::Def(not), prop.clone());
                        let refuted = Term::app_icit(Term::Def(refute), prop, Icit::Implicit);
                        (
                            Term::app(Term::app(refuted, decision), eq),
                            not_prop,
                            Some(written),
                        )
                    }
                }
            };
            let ty_term = cx.quote_folded(&ty)?;
            let mark = cx.mark();
            // A condition split where it is (a `Bool` variable) leaves the
            // fact `True = True`, which says nothing worth listing.
            let trivial = matches!(&ty, Value::Eq(_, a, b)
                if matches!((&**a, &**b), (Value::Ctor(d, i, xs), Value::Ctor(e, j, ys))
                    if d == e && i == j && xs.is_empty() && ys.is_empty()));
            if name == "_" && !trivial {
                cx.guard_facts.push(cx.level());
                if let Some(written) = written {
                    cx.guard_written.push((cx.level(), Rc::new(written)));
                }
            }
            cx.bind(name, ty);
            let result = body.check(cx, goal);
            cx.reset(mark);
            Ok(Term::let_(name.into(), ty_term, fact, result?))
        };
        crate::matching::refined_guard(
            cx,
            scrutinee.clone(),
            span,
            expected,
            in_place,
            proofs_taken,
            &mut arm,
        )
    };
    let decl = &cx.e.decl;
    if decl.unrefined_guards.get() > 0 {
        return proof_if(
            cx, name, prop, decision, then, otherwise, expected, expected,
        );
    }
    let retry = decl.guard_no_retry.get() == 0;
    let before = crate::undo::Snapshot::take(cx);
    // Why the refined split wasn't used, for the trace: the generalised
    // attempt's arms failed (with the error's code), or the goal couldn't
    // be generalised at all.
    let mut fallback = "the goal could not be generalised".to_string();
    let generalised = match refine(cx, then, otherwise, false, false) {
        Ok(Some(term)) => {
            trace_guard("refined", None, span);
            return Ok(term);
        }
        Ok(None) => false,
        Err(e)
            if !retry || crate::undo::fatal(&e) || cx.g().machine.budget.exhausted().is_some() =>
        {
            return Err(e);
        }
        Err(e) => {
            fallback = format!("the refined arms failed ({})", e.code);
            true
        }
    };
    before.restore(cx);
    // A condition that is a `Bool` variable the arms below don't split is
    // split where it is instead, as `match` splits a variable, so that the
    // arms see it as `True` or `False` under any name: tried second, so a
    // guard that refines generalised keeps its term. The guards inside
    // don't retry, so that each guard of a chain costs a bounded number of
    // attempts.
    if retry {
        let in_place = counted(
            cx,
            |d| &d.guard_no_retry,
            |cx| crate::undo::attempt(cx, |cx| refine(cx, then, otherwise, true, false)),
        )?;
        if let Some(Some(term)) = in_place {
            trace_guard("split in place", None, span);
            return Ok(term);
        }
    }
    // A goal that generalises only with the proofs written in it taken out
    // as variables, as a `match` on the condition would take them (D4085),
    // is refined that way once the unrefined split has failed: last, so
    // that a proof that checks unrefined keeps its term.
    if !generalised && retry && crate::matching::guard_takes_proofs(cx, &scrutinee, span, expected)?
    {
        let unrefined = crate::undo::attempt(cx, |cx| {
            proof_if(
                cx,
                name,
                prop.clone(),
                decision.clone(),
                then,
                otherwise,
                expected,
                expected,
            )
        })?;
        if let Some(term) = unrefined {
            trace_guard(
                "fell back to the unrefined split",
                Some(fallback.as_str()),
                span,
            );
            return Ok(term);
        }
        let taken = counted(
            cx,
            |d| &d.guard_no_retry,
            |cx| crate::undo::attempt(cx, |cx| refine(cx, then, otherwise, false, true)),
        )?;
        if let Some(Some(term)) = taken {
            trace_guard("refined, the goal's proofs taken out", None, span);
            return Ok(term);
        }
    }
    if !generalised {
        trace_guard(
            "fell back to the unrefined split",
            Some(fallback.as_str()),
            span,
        );
        return proof_if(
            cx, name, prop, decision, then, otherwise, expected, expected,
        );
    }
    // Refined, an arm failed: D3688 says a proof that checked unrefined
    // still does (D3701), so the split is tried again without refining,
    // and the guards inside it don't refine either, so that a failing
    // proof costs a bounded number of attempts rather than doubling with
    // each guard of a chain. If that fails too, the refined errors are the
    // ones reported, checked again with no retry inside.
    let unrefined = counted(
        cx,
        |d| &d.unrefined_guards,
        |cx| {
            crate::undo::attempt(cx, |cx| {
                proof_if(
                    cx,
                    name,
                    prop.clone(),
                    decision.clone(),
                    then,
                    otherwise,
                    expected,
                    expected,
                )
            })
        },
    )?;
    if let Some(term) = unrefined {
        trace_guard(
            "fell back to the unrefined split",
            Some(fallback.as_str()),
            span,
        );
        return Ok(term);
    }
    match counted(
        cx,
        |d| &d.guard_no_retry,
        |cx| refine(cx, then, otherwise, false, false),
    )? {
        Some(term) => {
            trace_guard("refined", None, span);
            Ok(term)
        }
        None => {
            trace_guard(
                "fell back to the unrefined split",
                Some(&format!("{fallback}; the unrefined split failed too")),
                span,
            );
            proof_if(
                cx, name, prop, decision, then, otherwise, expected, expected,
            )
        }
    }
}

/// `f`, with the declaration's counter `which` one higher while it runs.
pub(super) fn counted<T>(
    cx: &mut Ctx,
    which: fn(&crate::state::Decl) -> &std::cell::Cell<usize>,
    f: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    let counter = which(&cx.e.decl);
    counter.set(counter.get() + 1);
    let result = f(cx);
    let counter = which(&cx.e.decl);
    counter.set(counter.get() - 1);
    result
}

/// Binds an `if` branch's assumption. Unnamed, it is still a fact `auto`
/// reads, so goals list it as `_: P` ([`Ctx::guard_facts`]); a `Unit` (a
/// `Bool` condition's branch) is no fact.
pub(super) fn bind_branch_fact(
    cx: &mut Ctx,
    name: &str,
    ty: Value,
    written: Option<Term>,
) -> Result<()> {
    if name == "_" {
        let unit = builtin_data(cx, Builtin::Unit)?;
        if !matches!(&ty, Value::Data(d, _) if *d == unit) {
            cx.guard_facts.push(cx.level());
            if let Some(written) = written {
                cx.guard_written.push((cx.level(), Rc::new(written)));
            }
        }
    }
    cx.bind(name, ty);
    Ok(())
}

/// [`check_proof_if`] with its condition elaborated, the branches checked
/// against `named`.
#[allow(clippy::too_many_arguments)]
pub(super) fn proof_if(
    cx: &mut Ctx,
    name: &str,
    prop: Term,
    decision: Term,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let result_ty = cx.quote_folded(expected)?;
    let prop_value = cx.eval(&prop)?;
    let not = builtin_def(cx, Builtin::Not)?;
    let not_prop =
        stitchwort_core::value::apply(&cx.g(), cx.eval(&Term::Def(not))?, prop_value.clone())?;
    let branch =
        |cx: &mut Ctx, ty: Value, written: Term, body: &mut dyn IfBranch| -> Result<Term> {
            let name = if body.hides_proof() { "_" } else { name };
            let mark = cx.mark();
            bind_branch_fact(cx, name, ty, Some(written))?;
            let result = body.check(cx, named);
            cx.reset(mark);
            Ok(Term::Lam(
                name.into(),
                Icit::Explicit,
                Rc::new(result?),
                ProofMark::Unknown,
            ))
        };
    let written_not = Term::app(Term::Def(not), prop.clone());
    let (then, otherwise) =
        crate::both_branches::check(cx, named, then, otherwise, &mut |cx, first, body| {
            let (fact, written) = match first {
                true => (&prop_value, &prop),
                false => (&not_prop, &written_not),
            };
            branch(cx, fact.clone(), written.clone(), body)
        })?;
    let elim = builtin_def(cx, Builtin::ElimDecProof)?;
    let head = Term::app_icit(
        Term::app_icit(Term::Def(elim), prop, Icit::Implicit),
        result_ty,
        Icit::Implicit,
    );
    Ok(Term::app(
        Term::app(Term::app(head, decision), then),
        otherwise,
    ))
}

/// The proposition of `if h: cond` and a decision for it.
pub(crate) fn if_h_condition(cx: &mut Ctx, h: &AstName, cond: &Expr) -> Result<(Term, Term)> {
    // A chain with a computed middle: decided with the middle bound once.
    if let Some((name, value, body)) = cond.as_chain_let() {
        let ((prop, decision), binding) =
            crate::chain::around(cx, name, value, |cx| if_h_condition(cx, h, body))?;
        return Ok((binding.inline(cx, &prop)?, binding.wrap(decision)));
    }
    // A chain inside a larger proposition (`b != 0 && 1 <= f b <= 9`): the
    // proposition has the middle in place, so deciding it would run the
    // middle once per mention; bind it around the decision instead.
    if let Some((name, value, rest)) = crate::chain::on_spine(cx, cond) {
        let ((prop, decision), binding) =
            crate::chain::around(cx, name, value, |cx| if_h_condition(cx, h, &rest))?;
        return Ok((binding.inline(cx, &prop)?, binding.wrap(decision)));
    }
    // `a ⊆ b` on two sets or two lists: its instance, named (`subset.rs`).
    if let Some(decision) = crate::subset::decision(cx, cond)? {
        let (prop, _) = check_type(cx, cond)?;
        let (decision, _) = infer(cx, &decision)?;
        return Ok((prop, decision));
    }
    let settled = crate::Elaborator::before_proposition(cx);
    let before = cx.e.attempt.obligations.borrow().len();
    let outer = std::mem::replace(&mut cx.named_condition, true);
    let read = check_type(cx, cond);
    cx.named_condition = outer;
    let (prop, sort) = read.map_err(|e| {
        if is_true_test(cond) {
            e.with_note(format!(
                "in `if {}: …` the guard is already a proposition: write `if {}: a < b then` \
                 for `a < b`, without `= True`",
                h.text, h.text
            ))
        } else {
            e
        }
    })?;
    if sort != Sort::Prop {
        return Err(cx.error(
            "E-TYPE-MISMATCH",
            "`if h: …` needs a proposition",
            "this is a type of data; use `if c then … else …` for a `Bool`",
        ));
    }
    // What the right side of its `&&` or `||` asked `auto` for was asked in
    // a named condition, which `E-AUTO-STUCK` says how to write.
    for ob in (cx.e.attempt.obligations.borrow_mut().iter_mut()).skip(before) {
        if let Some(beside) = &ob.beside {
            ob.beside = Some(Rc::new(crate::auto::Beside {
                named: true,
                ..(**beside).clone()
            }));
        }
    }
    let decision = named_decision(cx, cond.span(), &prop)?.term(cx)?;
    crate::Elaborator::settle_proposition(cx, &settled)?;
    Ok((prop, decision))
}

/// A decision of `prop`, the proposition of an `if h:`. Where nothing decides it
/// while the type of a number in it isn't known (`∀ (n ∈ [1, 2]) => n < 3`, whose
/// `<` has no order yet), it waits for that, as an `if` without a name does
/// (SW-9452). Most are decided at once all the same, `1 < 2` through the order
/// that is still to be found, and waiting would give those another term.
#[inline(never)]
fn named_decision(cx: &mut Ctx, span: Span, prop: &Term) -> Result<crate::bind::Decision> {
    let before = crate::undo::Snapshot::take(cx);
    let undecided = match crate::bind::decide(cx, prop) {
        Err(e) if e.kind == stitchwort_syntax::Kind::NoInstance => e,
        decided => return decided,
    };
    let depth = crate::check::Depth::Value;
    if crate::check::decision_blocker(cx, prop, depth)?.is_none() {
        return Err(undecided);
    }
    before.restore(cx);
    crate::check::decision_or_wait(cx, span, prop, depth)
}

pub(super) fn check_if_in(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let result_ty = cx.quote_folded(expected)?;
    let branch = |cx: &mut Ctx,
                  name: &str,
                  ty: Value,
                  written: Option<Term>,
                  body: &mut dyn IfBranch|
     -> Result<Term> {
        let name = if body.hides_proof() { "_" } else { name };
        let mark = cx.mark();
        bind_branch_fact(cx, name, ty, written)?;
        let result = body.check(cx, named);
        cx.reset(mark);
        Ok(Term::Lam(
            name.into(),
            Icit::Explicit,
            Rc::new(result?),
            ProofMark::Unknown,
        ))
    };
    match binder {
        None => {
            let cond_expr = cond;
            let unit_data = builtin_data(cx, Builtin::Unit)?;
            let condition = crate::logic::condition(cx, cond, "if")?;
            let condition_span = cond.span();
            // On a decided proposition the branches may use its proof, as
            // in `if h:`; where they don't, the term is the plain `if` on
            // the decision's test all the same, by computation
            // (docs/proposals/decidable-record.md §3.1).
            let (prop, decision) = match condition.decided_now(cx, cond.span())? {
                // In a `decreasing` body the branches get `cond = True` (or
                // its negation), so a recursive call under the `if` can use
                // it (docs/proposals/decreasing-with-hypothesis.md, stage 1).
                crate::logic::Condition::Bool(cond) if crate::logic::in_decreasing(cx) => {
                    cx.e.note_lint_bool_condition(condition_span);
                    let prop = crate::logic::true_prop(cx, cond.clone())?;
                    let dec_true = builtin_def(cx, Builtin::DecTrue)?;
                    (prop, Term::app(Term::Def(dec_true), cond))
                }
                crate::logic::Condition::Bool(cond) => {
                    cx.e.note_lint_bool_condition(condition_span);
                    let unit = Value::Data(unit_data, Vec::new().into());
                    let plain = |cx: &mut Ctx,
                                 then: &mut dyn IfBranch,
                                 otherwise: &mut dyn IfBranch|
                     -> Result<Term> {
                        let test = crate::silent::Place::Test;
                        let (then, otherwise) =
                            crate::silent::under(cx, test, cond_expr, &cond, |cx| {
                                crate::both_branches::check(
                                    cx,
                                    named,
                                    then,
                                    otherwise,
                                    &mut |cx, _, body| branch(cx, "_", unit.clone(), None, body),
                                )
                            })?;
                        let ite = builtin_def(cx, Builtin::IfThenElse)?;
                        let head =
                            Term::app_icit(Term::Def(ite), result_ty.clone(), Icit::Implicit);
                        Ok(Term::app(
                            Term::app(Term::app(head, cond.clone()), then),
                            otherwise,
                        ))
                    };
                    // The branches have no fact of the test. Where they
                    // want one (an `auto` that finds nothing), the `if` is
                    // checked again as `match %if: test with`, whose
                    // branches have it, and that is kept only if every
                    // `auto` made in it is then found. Otherwise the plain
                    // `if` is checked again, so its term is today's; its
                    // error is the retry's, where that got further
                    // (`note_retry_failed`). Inside an `if` being checked
                    // plainly, this is left to the outer one
                    // (`Decl::plain_bool_ifs`).
                    // A `?` for a proof wants the fact too: its goal lists
                    // what is known there.
                    let outermost = cx.e.decl.plain_bool_ifs.get() == 0;
                    if outermost && then.as_expr().is_none() {
                        let mut arms = |cx: &mut Ctx, with_fact: bool| {
                            if !with_fact {
                                return plain(cx, then, otherwise);
                            }
                            let prop = crate::logic::true_prop(cx, cond.clone())?;
                            let dec_true = Term::Def(builtin_def(cx, Builtin::DecTrue)?);
                            let decision = Term::app(dec_true, cond.clone());
                            let result_ty = result_ty.clone();
                            decided_if(
                                cx, "_", prop, decision, result_ty, &branch, then, otherwise, named,
                            )
                        };
                        return guard_with_fact(cx, condition_span, &mut arms);
                    }
                    if !outermost || otherwise.as_expr().is_none() {
                        return plain(cx, then, otherwise);
                    }
                    let queued = cx.e.obligations_queued();
                    let goals = cx.e.pending_goals();
                    let waiting = crate::queue::queued(cx);
                    let before = crate::undo::Snapshot::take(cx);
                    let noted = cx.e.attempt.branch_errors.borrow().len();
                    let first = counted(cx, |d| &d.plain_bool_ifs, |cx| plain(cx, then, otherwise));
                    let mut unfound = None;
                    let wanted = match &first {
                        // An `auto` in a branch is searched for once the
                        // declaration is elaborated: asked now whether it
                        // would find nothing.
                        Ok(_) => {
                            if cx.e.proof_goal_since(goals) {
                                true
                            } else {
                                unfound = cx.e.unprovable_since(queued, true)?;
                                unfound.is_some() || waiting_wants_fact(cx, waiting, condition_span)
                            }
                        }
                        Err(e) => {
                            let other = crate::both_branches::wants_fact_too(cx, noted, e);
                            !crate::undo::fatal(e) && (wants_test_fact(e) || other)
                        }
                    };
                    if !wanted {
                        return first;
                    }
                    before.restore(cx);
                    let mut with_fact = None;
                    match bool_if_as_match(
                        cx,
                        cond_expr,
                        then,
                        otherwise,
                        named,
                        queued,
                        &mut with_fact,
                    )? {
                        Ok(term) => return Ok(term),
                        Err(retry) => note_retry_failed(cx, unfound, retry),
                    }
                    let again = counted(cx, |d| &d.plain_bool_ifs, |cx| plain(cx, then, otherwise));
                    crate::both_branches::wrong_with_fact_too(cx, noted, with_fact.as_ref());
                    // An `arithmetic` that fails with the test's fact too is
                    // reported as it failed with it: its facts then list the
                    // test's, not "none in scope".
                    return match (again, with_fact) {
                        (Err(plain), Some(with_fact))
                            if arithmetic_fails_too(&plain, &with_fact) =>
                        {
                            Err(with_fact)
                        }
                        (again, _) => again,
                    };
                }
                crate::logic::Condition::Waiting { .. } => {
                    unreachable!("decided_now decides a waiting condition")
                }
                crate::logic::Condition::Decided { prop, decision } => (prop, decision.term(cx)?),
                // `if a && b`: the branches may use its proof, `a ∧ b`.
                crate::logic::Condition::Conjunction { prop, decision, .. } => (prop, decision),
            };
            decided_if(
                cx, "_", prop, decision, result_ty, &branch, then, otherwise, named,
            )
        }
        Some(h) => {
            let (prop, decision) = if_h_condition(cx, h, cond)?;
            decided_if(
                cx, &h.text, prop, decision, result_ty, &branch, then, otherwise, named,
            )
        }
    }
}

/// Whether `e` is an error a proof search gives where a fact of the plain
/// `if`'s test would have helped: a proof field or an `[auto]` argument, or
/// the `auto` term, that found nothing, or an `arithmetic` that couldn't
/// prove its goal from the facts in scope.
pub(crate) fn wants_test_fact(e: &Diagnostic) -> bool {
    matches!(
        e.code,
        "E-RECORD-FIELD"
            | "E-AUTO-STUCK"
            | "E-AUTO-NONE"
            | "E-AUTO-FALSE"
            | "E-AUTO"
            | "E-ARITHMETIC"
    ) || e.kind == Kind::StuckGoal
}

/// Whether a branch of the plain `if` whose test is at `test` left a check
/// waiting, since the queue had `before` items, that may want the test's fact
/// once resumed: a record update whose type isn't known yet (SW-7984). Only
/// where the definition doesn't check without ([`crate::further`]).
#[inline(never)]
fn waiting_wants_fact(cx: &Ctx, before: usize, test: Span) -> bool {
    if !crate::queue::may_want_facts_since(cx, before) {
        return false;
    }
    let further = &cx.e.decl.further;
    let steps = crate::known_arms::steps(cx.e);
    let allowed = further.allowed_alone(test, steps, u64::MAX).is_some();
    if allowed {
        further.tried(test, true, 0);
    }
    allowed
}

/// Whether the `arithmetic` that fails as `plain`, without the fact of a
/// condition, fails as `with_fact` with it.
fn arithmetic_fails_too(plain: &Diagnostic, with_fact: &Diagnostic) -> bool {
    plain.code == "E-ARITHMETIC"
        && with_fact.code == plain.code
        && with_fact.labels.first().map(|l| l.span) == plain.labels.first().map(|l| l.span)
}

/// The name [`bool_if_as_match`] binds the test's equation as: no name of the
/// reader's, but a fact of the branch, which goals list as `_: P`.
pub(crate) const TEST_FACT: &str = "%if";

/// `if cond then a else b` on a `Bool` `cond` as `match %if: cond with | True
/// => a | False => b`, whose branches have `cond = True` and `cond = False`
/// (which `auto` reads as the test's proposition, `a == b` as `a = b`,
/// `a != b` as `a ≠ b`). `Err` where a branch isn't an expression, or this
/// doesn't check (`failed` is then its error), or an `auto` made in it since
/// the `queued`th still finds nothing, with that one; what it did is then
/// undone.
pub(super) fn bool_if_as_match(
    cx: &mut Ctx,
    cond: &Expr,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    named: &Value,
    queued: usize,
    failed: &mut Option<Diagnostic>,
) -> Result<std::result::Result<Term, Option<crate::auto::Unprovable>>> {
    let (Some(then), Some(otherwise)) = (then.as_expr(), otherwise.as_expr()) else {
        return Ok(Err(None));
    };
    let span = cond.span();
    let arm = |ctor: &str, body: &Expr| Alt {
        patterns: vec![Pattern::Ctor(
            AstName {
                text: ctor.to_string(),
                span,
            },
            Vec::new(),
            span,
        )],
        guard: None,
        body: Some(body.clone()),
        span: body.span(),
    };
    let expr = Expr::Match {
        scrutinees: vec![Scrutinee {
            name: Some(AstName {
                text: TEST_FACT.to_string(),
                span,
            }),
            expr: cond.clone(),
        }],
        alts: vec![arm("True", then), arm("False", otherwise)],
        span: then.span().to(otherwise.span()),
        kind: MatchKind::Match,
    };
    let noted = cx.e.attempt.branch_errors.borrow().len();
    let mut unfound = None;
    let kept = crate::undo::transaction(cx, |cx| {
        let term = match check(cx, &expr, named) {
            Ok(term) => term,
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(e) => {
                *failed = Some(crate::both_branches::with_others(cx, noted, e));
                return Ok(None);
            }
        };
        unfound = cx.e.unprovable_since(queued, true)?;
        Ok(unfound.is_none().then_some(term))
    })?;
    Ok(kept.ok_or(unfound))
}

/// A guarded arm with a `Bool` condition at `span` and the arms below it, which
/// `arms` checks as an `if`, with or without the condition's fact in each
/// branch: without, and where that leaves an `auto` or an `arithmetic` in them
/// unproved, with it, if the definition doesn't check otherwise
/// ([`crate::further`]). The guard's `if` can't be read again as a `match`
/// ([`bool_if_as_match`]), as its branches aren't expressions, so with the fact
/// it is an `if` on `condition = True`, which is a guard `if h: condition`'s.
#[inline(never)]
fn guard_with_fact(
    cx: &mut Ctx,
    span: Span,
    arms: &mut dyn FnMut(&mut Ctx, bool) -> Result<Term>,
) -> Result<Term> {
    let without = |cx: &mut Ctx, arms: &mut dyn FnMut(&mut Ctx, bool) -> Result<Term>| {
        counted(cx, |d| &d.plain_bool_guards, |cx| arms(cx, false))
    };
    if cx.e.decl.plain_bool_guards.get() > 0 {
        return arms(cx, false);
    }
    let queued = cx.e.obligations_queued();
    let goals = cx.e.pending_goals();
    let noted = cx.e.attempt.branch_errors.borrow().len();
    let before = crate::undo::Snapshot::take(cx);
    let first = without(cx, arms);
    let may_want = match &first {
        Ok(_) => cx.e.obligations_queued() > queued || cx.e.proof_goal_since(goals),
        Err(e) => {
            !crate::undo::fatal(e)
                && (wants_test_fact(e) || crate::both_branches::wants_fact_too(cx, noted, e))
        }
    };
    if !may_want {
        return first;
    }
    let total = crate::known_arms::steps(cx.e);
    let Some(mut allowed) = (cx.e.decl.further).allowed_alone(span, total, u64::MAX) else {
        return first;
    };
    if first.is_ok()
        && !cx.e.proof_goal_since(goals)
        && cx.e.unprovable_since(queued, true)?.is_none()
    {
        return first;
    }
    before.restore(cx);
    let g = cx.g();
    let budget = &g.machine.budget;
    let start = budget.total_work();
    let mut failed = None;
    let kept = budget.limited(&mut allowed, || {
        crate::undo::transaction(cx, |cx| match arms(cx, true) {
            Ok(term) => Ok(cx
                .e
                .unprovable_since(queued, true)?
                .is_none()
                .then_some(term)),
            Err(e) if crate::undo::fatal(&e) => Err(e),
            Err(e) => {
                failed = Some(e);
                Ok(None)
            }
        })
    });
    let took = budget.total_work() - start;
    if let Ok(None) = kept {
        crate::undo::recovered(cx);
        cx.e.decl.further.ran_out();
    }
    let kept = kept?.flatten();
    (cx.e.decl.further).tried(span, kept.is_some(), took);
    if let Some(term) = kept {
        return Ok(term);
    }
    let again = without(cx, arms);
    // As for a plain `if`: an `arithmetic` that fails with the fact too lists it.
    match (again, failed) {
        (Err(plain), Some(with_fact)) if arithmetic_fails_too(&plain, &with_fact) => {
            if let Some(at) = with_fact.primary_span() {
                cx.e.decl.further.says_more(at);
            }
            Err(with_fact)
        }
        (again, _) => again,
    }
}

/// Records for the report that an `if` checked again as a `match` failed at
/// `retry`, where the plain `if` fails first at `plain`
/// (`Decl::if_retry_failed`). Both ways ask in the program's order, so where
/// they differ the retry proved `plain`'s. An inner `if`'s own retry may have
/// got further still from there. What an earlier check of the `if` recorded
/// goes.
fn note_retry_failed(
    cx: &Ctx,
    plain: Option<crate::auto::Unprovable>,
    retry: Option<crate::auto::Unprovable>,
) {
    let Some(plain) = plain.map(|p| (p.span, p.error.message.clone())) else {
        return;
    };
    let mut failed = cx.e.decl.if_retry_failed.borrow_mut();
    failed.remove(&plain);
    let Some(retry) = retry else {
        return;
    };
    let at = (retry.span, retry.error.message.clone());
    if at != plain {
        let further = failed.get(&at).cloned().unwrap_or(retry.error);
        failed.insert(plain, further);
    }
}

/// Whether `cond` is `… = True`, an `if h:` guard written as a `Bool` test.
pub(super) fn is_true_test(cond: &Expr) -> bool {
    match cond {
        Expr::Binary(BinOp::Eq, _, rhs, _) => matches!(&**rhs, Expr::Var(x) if x.text == "True"),
        Expr::Bracketed(inner, _) => is_true_test(inner),
        _ => false,
    }
}

/// `elimDec decision (name => then) (name => otherwise)`, where `decision`
/// decides `prop`: `name` is a proof of `prop` in `then` and of `Not prop`
/// in `otherwise`.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(super) fn decided_if(
    cx: &mut Ctx,
    name: &str,
    prop: Term,
    decision: Term,
    result_ty: Term,
    branch: &dyn Fn(&mut Ctx, &str, Value, Option<Term>, &mut dyn IfBranch) -> Result<Term>,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    named: &Value,
) -> Result<Term> {
    // The branches' assumptions need the proposition's value (that's what
    // a proof in them is about); `Not prop` reuses it rather than
    // computing it again.
    let prop_value = cx.eval(&prop)?;
    let not = builtin_def(cx, Builtin::Not)?;
    let not_prop =
        stitchwort_core::value::apply(&cx.g(), cx.eval(&Term::Def(not))?, prop_value.clone())?;
    let written_not = Term::app(Term::Def(not), prop.clone());
    let (then, otherwise) =
        crate::both_branches::check(cx, named, then, otherwise, &mut |cx, first, body| {
            let (fact, written) = match first {
                true => (&prop_value, &prop),
                false => (&not_prop, &written_not),
            };
            branch(cx, name, fact.clone(), Some(written.clone()), body)
        })?;
    let elim = builtin_def(cx, Builtin::ElimDec)?;
    let head = Term::app_icit(
        Term::app_icit(Term::Def(elim), prop, Icit::Implicit),
        result_ty,
        Icit::Implicit,
    );
    Ok(Term::app(
        Term::app(Term::app(head, decision), then),
        otherwise,
    ))
}

/// Checks `expr` by inferring its type and comparing. An application whose
/// result type is known before its arguments are checked is compared with
/// `expected` first, so the arguments are checked knowing more
/// (docs/proposals/syntax-conveniences.md §7).
/// Whether `ty` is a function type whose result, after all its explicit
/// arguments, is a computation (`a -> {e} b`, `a -> b -> {Fail} c`). Not
/// when that is a `CompIn ?e b` whose row is still unknown: the row rule
/// settles it once the constructor's type is compared with it, so the
/// constructor is checked against `b` as any other (`xs.map (Cons { … })`).
pub(super) fn returns_computation(cx: &mut Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let mark = cx.mark();
    let mut ty = force(&g, ty.clone())?;
    let mut any = false;
    let result = (|| -> Result<bool> {
        while let Value::Pi(x, Icit::Explicit, dom, cod, _) = ty {
            cx.bind_hidden(x, (*dom).clone());
            let v = cx.last_var();
            ty = force(&g, cod.apply(&g, v)?)?;
            any = true;
        }
        Ok(any
            && effects::comp_parts(cx, &ty)?.is_some()
            && effects::unknown_bare_value(cx, &ty)?.is_none())
    })();
    cx.reset(mark);
    result
}

#[cfg(test)]
mod tests {
    use super::{Filled, origin_text};

    /// A parameter that the compiler adds is described, and never offered as
    /// something to write (SW-8708).
    #[test]
    fn a_generated_parameter_is_not_one_to_give() {
        let written = origin_text("`f`'s", "a", Some(Filled::Implicit));
        assert!(written.ends_with("give it with `[a := …]`"), "{written}");
        for param in ["%div.e", "%hyp"] {
            for implicit in [None, Some(Filled::Implicit), Some(Filled::Dictionary)] {
                let text = origin_text("`f`'s", param, implicit);
                assert!(!text.contains('%') && !text.contains(":="), "{text}");
            }
        }
    }
}
