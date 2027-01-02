//! Local definitions: `def`s and `theorem`s in a block
//! (docs/proposals/syntax-conveniences.md §3).
//!
//! Consecutive local definitions are elaborated where they're written, in
//! the block's context, a strongly connected component of them at a time,
//! each after the components it refers to (source order breaking ties).
//! Each becomes a [`Draft`] that `lift.rs` resolves with the owner's other
//! drafts: lifted to a top-level definition `owner.go` taking the variables
//! it captures as leading parameters. Until then its name means a frozen
//! metavariable applied to the variables in scope.
//!
//! **A lemma about a local function** needs the function final, so its
//! type computes with it unfolded (§3.6). Admission needs the kernel, which
//! the elaborator can't reach mid-body; so when an owner's body fails, the
//! local definitions elaborated before the failure that don't refer to the
//! owner are admitted, and the body is elaborated again with their names
//! meaning those definitions (`preadmit`). Elaboration is deterministic, so
//! the second attempt meets them in the same contexts.

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::globals::PrintLabel;
use stitchwort_core::value::force;
use stitchwort_core::{Icit, Term, Value};
use stitchwort_syntax::ast::{Decl, LocalDef};
use stitchwort_syntax::{Diagnostic, Kind, Limit};

use crate::Elaborator;
use crate::check::{Ctx, LocalMethod, Result, check_type};
use crate::lift::{Draft, LocalDraft, PreadmittedMatch, spine, within};
use stitchwort_syntax::Span;

/// Elaborates `defs`, then `k` with their names in scope.
pub(crate) fn around<T>(
    cx: &mut Ctx,
    defs: &[LocalDef],
    k: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    let mark = cx.mark();
    let span = cx.span;
    let result = define(cx, defs).and_then(|()| {
        cx.span = span;
        k(cx)
    });
    cx.reset(mark);
    cx.span = span;
    result
}

/// The signature's parts: the name, the type, whether it is a theorem and the
/// span.
pub(crate) fn signature(
    def: &LocalDef,
) -> (
    &stitchwort_syntax::ast::Name,
    &stitchwort_syntax::ast::Expr,
    bool,
    stitchwort_syntax::Span,
) {
    match &def.signature {
        Decl::Signature {
            name,
            ty,
            theorem,
            span,
            ..
        } => (name, ty, *theorem, *span),
        _ => unreachable!("the parser makes a signature"),
    }
}

fn define(cx: &mut Ctx, defs: &[LocalDef]) -> Result<()> {
    let e = cx.e;
    let prefix = e.decl.owner.borrow().join(".");
    if prefix.is_empty() {
        let (name, ..) = signature(&defs[0]);
        return Err(Diagnostic::error(
            "E-LOCAL-DEFINITION",
            "local definitions can only be used in a definition's, theorem's or test's body",
        )
        .with_label(name.span, "here")
        .with_note("define it at top level instead"));
    }
    // Keys: unique within the whole top-level definition (§3.1).
    let mut keys = Vec::new();
    let mut methods = Vec::new();
    for def in defs {
        let (name, ..) = signature(def);
        methods.push(match name.text.rsplit_once('.') {
            Some((qualifier, short)) => Some(method(cx, name, qualifier, short)?),
            None => None,
        });
        if crate::equations::reserved_local(&name.text) {
            return Err(Diagnostic::error(
                "E-LOCAL-DEFINITION",
                format!(
                    "a local definition can't be called `{}`: `{}.{}` is a name the compiler \
                     generates for `{}`'s equations",
                    name.text,
                    crate::scope::display(&prefix),
                    name.text,
                    crate::scope::display(&prefix),
                ),
            )
            .with_label(name.span, "here")
            .with_note("give it another name"));
        }
        let mut key = format!("{prefix}.{}", name.text);
        // An arm checked in several cases (a `_` arm, say) elaborates its
        // right-hand side once per case, and each copy of a local
        // definition in it is its own definition: the first keeps the
        // name, the others are `f%2`, `f%3`… (as a copied `match`'s
        // helpers are numbered apart). A copy is told by its span, the
        // one it was first defined at.
        let mut copy = 1;
        while e
            .attempt
            .local_keys
            .borrow()
            .iter()
            .any(|(k, first)| *k == key && *first == name.span)
        {
            copy += 1;
            key = format!("{prefix}.{}%{copy}", name.text);
        }
        if let Some((_, first)) = e
            .attempt
            .local_keys
            .borrow()
            .iter()
            .find(|(k, _)| *k == key)
        {
            let owner = crate::scope::display(&e.decl.owner.borrow()[0]).to_string();
            // Arms are checked out of source order: the earlier one in
            // the file is the first definition.
            let (earlier, later) = if first.file == name.span.file && first.start > name.span.start
            {
                (name.span, *first)
            } else {
                (*first, name.span)
            };
            let note = match methods.last() {
                Some(Some(_)) => "a local method is seen only in its block, but local \
                                  definitions' names must be different within the whole \
                                  definition"
                    .to_string(),
                _ => format!(
                    "a `def`'s local definitions are named `{}` from outside, and a theorem's \
                     are private to its proof; either way, their names must be different within \
                     the whole definition",
                    crate::scope::display(&key)
                ),
            };
            return Err(Diagnostic::error(
                "E-DUPLICATE",
                format!("`{}` is already a local definition in `{owner}`", name.text),
            )
            .with_label(later, "defined again here")
            .with_label(earlier, "first defined here")
            .with_note(note));
        }
        e.attempt
            .local_keys
            .borrow_mut()
            .push((key.clone(), name.span));
        keys.push(key);
    }
    for members in components(defs) {
        let (_, ty, ..) = signature(&defs[members[0]]);
        let left = Cell::new(false);
        let elaborate = |cx: &mut Ctx| {
            let typed = RefCell::new(None);
            let done = component(cx, defs, (&keys, &methods), &members, &typed);
            match typed.take() {
                Some(ty) => crate::effects::note_rows_left(cx, &ty, &left, done),
                None => done,
            }
        };
        // One that performs `Partial` stands alone: of several that call each
        // other, `component` refuses it.
        crate::effects::allowing_own_calls(cx, (ty, &left), elaborate, elaborate)?;
    }
    Ok(())
}

/// The local method `def T.f` written in a block
/// (docs/proposals/local-methods.md): `T` must name a type with a namespace,
/// which has no `f` of its own and none from an extension this file sees
/// (D4041: a clash is an error here, not a shadowing).
fn method(
    cx: &Ctx,
    name: &stitchwort_syntax::ast::Name,
    qualifier: &str,
    short: &str,
) -> Result<LocalMethod> {
    let e = cx.e;
    let ns = match e.resolve(qualifier) {
        crate::scope::Resolved::Found { global, rest, .. } if rest.is_empty() => {
            crate::dot::global_namespace(cx, global)
        }
        crate::scope::Resolved::Ambiguous(keys, level) => {
            let written = stitchwort_syntax::ast::Name {
                text: qualifier.to_string(),
                span: name.span,
            };
            return Err(e.ambiguous(&written, &keys, level));
        }
        _ => None,
    };
    let Some(ns) = ns else {
        return Err(Diagnostic::error(
            "E-LOCAL-DEFINITION",
            format!(
                "a local definition's qualifier must be a type: `{qualifier}` in `{}` isn't one",
                name.text
            ),
        )
        .with_label(name.span, "here")
        .with_note(format!(
            "a local `def T.f` is a method found by dot notation on a value of type `T`; for a \
             plain helper, give it a short name, `{short}`"
        )));
    };
    let target = format!("{ns}.{short}");
    let existing = match e.scope.get(&target) {
        Some((_, span)) => Some((target.clone(), Some(span))),
        None => match e.visible_extension(&target) {
            crate::scope::Extension::Found(key) => Some((key, None)),
            crate::scope::Extension::Ambiguous(mut keys) => Some((keys.remove(0), None)),
            crate::scope::Extension::Missing => None,
        },
    };
    if let Some((key, span)) = existing {
        let mut d = Diagnostic::error(
            "E-EXTENSION-CLASH",
            format!("`{qualifier}` already has `{short}`"),
        )
        .with_label(
            name.span,
            format!("this would add a second `{qualifier}.{short}`"),
        )
        .with_note(match e.made_with_its_type(&key) {
            Some(made) => format!("{made}: give this one another name"),
            None => format!(
                "`{}` is already found by dot notation on a `{qualifier}`, and a local method \
                 can't take its place: give this one another name",
                crate::scope::display(&key)
            ),
        });
        if let Some(span) = span.filter(|s| s.file == name.span.file) {
            d = d.with_label(span, "declared here");
        }
        return Err(d);
    }
    e.note_method_type(name);
    Ok(LocalMethod {
        ns,
        short: short.to_string(),
        at: name.span,
    })
}

/// Whether `refs` ([`crate::module::local_refs`]) may refer to the local
/// definition `name`: by name, or for a local method `T.f`, by a dot call
/// `.f` (whatever its receiver, which isn't elaborated yet; a dot call of
/// another type's `f` only orders the two, or puts them in one group).
fn refers(refs: &[String], name: &str) -> bool {
    let short = name.rsplit_once('.').map(|(_, f)| f);
    refs.iter()
        .any(|r| r == name || short.is_some_and(|f| r.strip_prefix('.') == Some(f)))
}

/// The strongly connected components of `defs` by which refer to which,
/// each after those it refers to, of those ready the one starting earliest
/// first; members in source order.
fn components(defs: &[LocalDef]) -> Vec<Vec<usize>> {
    let names: Vec<&str> = defs.iter().map(|d| signature(d).0.text.as_str()).collect();
    let edges: Vec<Vec<usize>> = defs
        .iter()
        .map(|d| {
            let refs = crate::module::local_refs(d);
            let mut out: Vec<usize> = (0..defs.len())
                .filter(|&j| refers(&refs, names[j]))
                .collect();
            out.dedup();
            out
        })
        .collect();
    let mut found = crate::module::tarjan(&edges);
    for c in &mut found {
        c.sort_unstable();
    }
    let mut component_of = vec![0; defs.len()];
    for (c, members) in found.iter().enumerate() {
        for &i in members {
            component_of[i] = c;
        }
    }
    let mut done = vec![false; found.len()];
    let mut order = Vec::new();
    while order.len() < found.len() {
        let ready = (0..found.len())
            .filter(|&c| !done[c])
            .filter(|&c| {
                found[c].iter().all(|&i| {
                    edges[i]
                        .iter()
                        .all(|&j| component_of[j] == c || done[component_of[j]])
                })
            })
            .min_by_key(|&c| found[c][0])
            .expect("the components form a DAG");
        done[ready] = true;
        order.push(found[ready].clone());
    }
    order
}

/// Elaborates one component: every signature, then (with every member's
/// name in scope) every body, each recorded as a draft. The type of the last
/// one elaborated is left in `typed`, also where a body then fails.
fn component(
    cx: &mut Ctx,
    defs: &[LocalDef],
    (keys, methods): (&[String], &[Option<LocalMethod>]),
    members: &[usize],
    typed: &RefCell<Option<Value>>,
) -> Result<()> {
    let e = cx.e;
    let base = cx.level();
    // How many implicit parameters each type gets in front of its written
    // ones, before the members' names are in scope.
    let mut fronts = Vec::new();
    for &i in members {
        let (_, ty, ..) = signature(&defs[i]);
        fronts.push(crate::autobind::auto_bound_at(cx, ty)?.names.len());
    }
    let mut heads = Vec::new();
    let mut todo = Vec::new();
    crate::pass_rules::note(crate::pass_rules::Rule::Helpers);
    for (m, &i) in members.iter().enumerate() {
        let found = e
            .decl
            .preadmitted
            .borrow()
            .locals
            .get(&keys[i])
            .map(|r| (r.id, r.captures.clone()));
        match found {
            Some((id, captures)) => {
                let name = &signature(&defs[i]).0.text;
                let method = methods[i].is_some();
                let (term, ty) = admitted_call(cx, name, method, id, &captures)?;
                cx.bind_local_method(name, methods[i].clone(), term.clone(), ty.clone());
                heads.push((m, term, ty));
            }
            None => todo.push(i),
        }
    }
    // The partial translation (`partial.rs`) is for top-level groups.
    let recursive = members.len() > 1 || {
        let name = &signature(&defs[members[0]]).0.text;
        refers(&crate::module::local_refs(&defs[members[0]]), name)
    };
    for &i in &todo {
        let (name, ty, ..) = signature(&defs[i]);
        if recursive && crate::mentions_ability(ty, "Partial") {
            return Err(Diagnostic::error(
                "E-LOCAL-DEFINITION",
                format!(
                    "`{}` is recursive and partial, which a local definition can't be yet",
                    name.text
                ),
            )
            .with_label(name.span, "here")
            .with_note("define it at top level instead"));
        }
    }
    let mut elaborated = Vec::new();
    for &i in &todo {
        let (name, ty, _, span) = signature(&defs[i]);
        let ty = local_type(cx, ty, span)?;
        let value = cx.eval(&ty)?;
        let (ty, value) = crate::effects::type_allowing_own_calls(cx, (ty, value))?;
        *typed.borrow_mut() = Some(value.clone());
        let meta = cx.metas().new_meta(name.span);
        cx.metas().freeze_meta(meta);
        e.attempt
            .local_metas
            .borrow_mut()
            .insert(meta, name.text.clone());
        let levels = spine(&cx.env, &cx.lets);
        let mut call = Term::Meta(meta);
        for &level in &levels {
            call = Term::app(call, Term::Var(base - 1 - level));
        }
        cx.metas().print_labels.borrow_mut().push(PrintLabel {
            head: Term::Meta(meta),
            name: name.text.as_str().into(),
            levels,
            defaults: None,
            method: methods[i].is_some(),
        });
        elaborated.push((i, ty, value, meta, call));
    }
    for (i, _, value, _, call) in &elaborated {
        cx.bind_local_method(
            &signature(&defs[*i]).0.text,
            methods[*i].clone(),
            call.clone(),
            value.clone(),
        );
        let m = members.iter().position(|j| j == i).expect("a member");
        heads.push((m, call.clone(), value.clone()));
    }
    // Each member's defaults, before any body.
    heads.sort_by_key(|(m, ..)| *m);
    let names: Vec<&str> = members
        .iter()
        .map(|&i| signature(&defs[i]).0.text.as_str())
        .collect();
    for (m, head, ty) in heads {
        let i = members[m];
        crate::defaults::local_defaults(
            cx,
            &defs[i].signature,
            &keys[i],
            (&head, &ty),
            fronts[m],
            &names,
        )?;
    }
    for (i, ty, value, meta, _) in elaborated {
        let def = &defs[i];
        let (name, _, theorem, span) = signature(def);
        let tailrec = e.local_attributes(&def.signature)?.is_some();
        e.decl.owner.borrow_mut().push(name.text.clone());
        let body = e.body_in(cx, value, Some(Rc::new(ty.clone())), name, &def.equations);
        e.decl.owner.borrow_mut().pop();
        let body = body?;
        let whole = def.equations.last().map_or(span, |eq| span.to(eq.span()));
        e.decl
            .local_asts
            .borrow_mut()
            .push((keys[i].clone(), (*def).clone()));
        e.attempt.drafts.borrow_mut().push(Draft {
            meta,
            span,
            env: cx.env.clone(),
            types: cx.types.clone(),
            names: cx.names.clone(),
            base,
            extra: Vec::new(),
            body,
            goal: ty,
            kinds: cx.kinds.clone(),
            lets: cx.lets.clone(),
            order: cx.order.clone(),
            local: Some(LocalDraft {
                key: keys[i].clone(),
                name: name.text.clone(),
                theorem,
                whole,
                tailrec,
                method: methods[i].is_some(),
            }),
            in_body: false,
            update: None,
            motive_later: false,
            columns: None,
            unfolding: None,
            proof: false,
            in_scope: Vec::new(),
            decision: false,
        });
    }
    Ok(())
}

/// A local definition's type, elaborated where it's written: a name already
/// in scope means that, and an unknown one is bound automatically, as in a
/// top-level signature (§3.1).
fn local_type(
    cx: &mut Ctx,
    ty: &stitchwort_syntax::ast::Expr,
    span: stitchwort_syntax::Span,
) -> Result<Term> {
    let auto = crate::autobind::auto_bound_at(cx, ty)?;
    let mark = cx.mark();
    let saved = cx.span;
    let result = (|| {
        let mut domains = Vec::new();
        for n in &auto.names {
            cx.span = n.span;
            let dom = cx.fresh_meta();
            let value = cx.eval(&dom)?;
            domains.push(dom);
            cx.bind(&n.text, value);
            cx.set_kind(Icit::Implicit);
        }
        cx.span = span;
        let (mut term, _) = crate::queue::framed(cx, |cx| check_type(cx, ty), |_| auto.frame())?;
        for (n, dom) in auto.names.iter().zip(domains).rev() {
            term = Term::Pi(
                n.text.as_str().into(),
                Icit::Implicit,
                Rc::new(dom),
                Rc::new(term),
                ProofMark::Unknown,
            );
        }
        Ok(term)
    })();
    cx.reset(mark);
    cx.span = saved;
    result.map_err(|d| {
        cx.e.explain_shadowing(&auto.shadowing, auto.explain(cx.e, d))
    })
}

/// The admitted local definition `id` applied to its captures, and its
/// type then; `method` if it is a local method (`T.f`).
pub(crate) fn admitted_call(
    cx: &Ctx,
    name: &str,
    method: bool,
    id: stitchwort_core::DefId,
    captures: &[(usize, Icit, stitchwort_core::Name)],
) -> Result<(Term, Value)> {
    let g = cx.g();
    let mut term = Term::Def(id);
    let mut ty = crate::kernel::def_ty(&g, id)?;
    for (level, icit, x) in captures {
        if *level >= cx.level() || cx.names[*level] != *x {
            return Err(Diagnostic::error(
                "E-INTERNAL",
                format!(
                    "internal error: `{name}` is elaborated in a different context than before"
                ),
            )
            .with_label(cx.span, "here")
            .with_note("this is a bug in the compiler, not in your program"));
        }
        term = Term::app_icit(term, Term::Var(cx.level() - 1 - level), *icit);
        let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
            return Err(Diagnostic::error(
                "E-INTERNAL",
                "internal error: a lifted definition takes fewer captures than it was given",
            ));
        };
        ty = cod.apply(&g, cx.env[*level].clone())?;
    }
    cx.metas().print_labels.borrow_mut().push(PrintLabel {
        head: Term::Def(id),
        name: name.into(),
        levels: captures.iter().map(|(l, _, _)| *l).collect(),
        defaults: None,
        method,
    });
    Ok((term, ty))
}

/// Records a helper of a local definition, `key`, whose `body` of type
/// `goal` is a term in `cx`'s context, as a draft lifted with the owner's;
/// the term standing for it, in `cx`'s context.
pub(crate) fn draft(
    cx: &Ctx,
    key: &str,
    name: &str,
    span: stitchwort_syntax::Span,
    body: Term,
    goal: Term,
) -> Result<Term> {
    let e = cx.e;
    let base = cx.level();
    let meta = cx.metas().new_meta(span);
    cx.metas().freeze_meta(meta);
    e.attempt
        .local_metas
        .borrow_mut()
        .insert(meta, name.to_string());
    let levels = spine(&cx.env, &cx.lets);
    let mut call = Term::Meta(meta);
    for &level in &levels {
        call = Term::app(call, Term::Var(base - 1 - level));
    }
    cx.metas().print_labels.borrow_mut().push(PrintLabel {
        head: Term::Meta(meta),
        name: name.into(),
        levels,
        defaults: None,
        method: false,
    });
    e.attempt.drafts.borrow_mut().push(Draft {
        meta,
        span,
        env: cx.env.clone(),
        types: cx.types.clone(),
        names: cx.names.clone(),
        base,
        extra: Vec::new(),
        body,
        goal,
        kinds: cx.kinds.clone(),
        lets: cx.lets.clone(),
        order: cx.order.clone(),
        local: Some(LocalDraft {
            key: key.to_string(),
            name: name.to_string(),
            theorem: false,
            whole: span,
            tailrec: false,
            method: false,
        }),
        in_body: false,
        update: None,
        motive_later: false,
        columns: None,
        unfolding: None,
        proof: false,
        in_scope: Vec::new(),
        decision: false,
    });
    Ok(call)
}

impl Elaborator {
    /// After an attempt at `owner`'s body failed: admits the local
    /// definitions it elaborated that don't refer to the owner (or to
    /// anything else not final), with the `match`es inside them, and the
    /// body's own `match`es that don't either and its computations through
    /// sealed definitions, so the next attempt can use
    /// them as final definitions. What was admitted, and what wasn't.
    pub(crate) fn preadmit(&mut self, owner: &str) -> Result<Preadmission> {
        // Auto arguments found so far fill in what they can; one that can't
        // be proved is the failure being reported, or unrelated. Its error
        // isn't shown, so what it would wait for isn't noted.
        let solve = || -> Result<()> {
            let marks = crate::auto::Marks::of(self);
            if let Err(d) = self.solve_obligations() {
                if crate::undo::fatal(&d) {
                    return Err(d);
                }
                marks.put_back(self);
            }
            Ok(())
        };
        solve()?;
        if self.default_local_rests(true)? {
            solve()?;
        }
        // So do the ability rows left open, as the end of the body would
        // set them: a lambda passed to a function generic in its row
        // (`xs.find (match | …)`) has its type only then. Code after the
        // failure might have set them otherwise, so only the body's own
        // `match`es are admitted that way (`open`), and a later attempt may
        // still draft them afresh (`lift::Preadmitted::declining`).
        let open: Vec<bool> = {
            let frozen = |m: usize| self.attempt.store.meta_frozen(m);
            let drafts = self.attempt.drafts.borrow();
            let mut open = Vec::new();
            for d in drafts.iter() {
                let mut unfinished = false;
                for t in [&d.body, &d.goal] {
                    match self.zonk_keeping(t, d.env.len(), &frozen) {
                        Ok(t) => {
                            unfinished |= t
                                .subterms()
                                .any(|(sub, _)| matches!(sub, Term::Meta(m) if !frozen(*m)))
                        }
                        Err(d) if crate::undo::fatal(&d) => return Err(d),
                        Err(_) => unfinished = true,
                    }
                }
                open.push(unfinished);
            }
            open
        };
        // Not what a row given abilities ends in (`rows::RowRest`): the
        // code after the failure is what says that, or the end of the body.
        self.attempt.row_rests.borrow_mut().clear();
        if let Err(d) = self.settle_rows(None)
            && crate::undo::fatal(&d)
        {
            return Err(d);
        }
        let stand = self.decl.preadmitted.borrow().stand;
        let hold = match stand {
            true => Some(self.motives_with_proofs()?),
            false => None,
        };
        let mut unstood = Vec::new();
        let drafts = std::mem::take(&mut *self.attempt.drafts.borrow_mut());
        let index: stitchwort_core::collections::HashMap<usize, usize> = drafts
            .iter()
            .enumerate()
            .map(|(i, d)| (d.meta, i))
            .collect();
        let frozen = |m: usize| self.attempt.store.meta_frozen(m);
        // A candidate: a local definition, a `match` inside one, one of the
        // body's own `match`es not admitted already, or a lifted proof (so a
        // `match` in one, or one holding the proofs in its arms, can be);
        // finished except for frozen metavariables; referring to nothing
        // pending.
        let early = self.decl.preadmitted.borrow().numbered();
        self.decl.arounds.borrow_mut().clear();
        let mut candidate = Vec::new();
        // What makes each wait: the first declaration still being checked
        // that it calls, itself or through a local definition.
        let mut pending: Vec<Option<String>> = Vec::new();
        let mut refers: Vec<Vec<usize>> = Vec::new();
        let mut in_lets: Vec<Vec<usize>> = Vec::new();
        // What a call of each passes beside its captures: a `match`'s own
        // helper may be finished where what it matches on isn't.
        let mut passed: Vec<Mentions> = Vec::new();
        // The body's own `match`es: not in a local definition, its type
        // included (elaborated before the definition's name is its owner).
        let mut top = Vec::new();
        // The body's own computations through sealed definitions
        // (`lift::draft_unfolding`): closed, so finished whatever the rest
        // of the body is, and admitted with the others so that a `let`
        // holding one keeps nothing after it out.
        let mut sealed = Vec::new();
        for (i, d) in drafts.iter().enumerate() {
            let inside = drafts
                .iter()
                .any(|o| o.local.as_ref().is_some_and(|l| within(l.whole, d.span)));
            top.push(d.in_body && !inside && !d.decision);
            sealed.push(d.unfolding.is_some() && !inside);
            let again = self.decl.preadmitted.borrow().holds(d);
            let n = d.env.len();
            let mut ok = d.local.is_some()
                || inside
                || ((d.in_body || d.proof || d.unfolding.is_some()) && !again);
            // A local definition, and a `match` in one, unfinished but for
            // its rows: used by name, never drafted afresh, it isn't
            // admitted with rows set early.
            if open.get(i).copied().unwrap_or(true) && (d.local.is_some() || inside) {
                ok = false;
            }
            // One lifted with facts is called with them, which the calls
            // of what was admitted early don't pass: it is drafted afresh.
            if self.wants_facts(d) {
                ok = false;
            }
            // As the helper will have them: a `let` it uses is re-created in
            // it, so it needs what that `let`'s value calls (a lifted proof,
            // as in `xs.getLt 0`) as much as what it calls itself.
            let lifted = self.as_lifted(d, &frozen).map(Vec::from);
            let mut mentions = self.mentions(lifted, &index, owner)?;
            let extra = (d.extra.iter())
                .map(|t| self.zonk_keeping(t, d.base, &frozen))
                .collect();
            let extra = self.mentions(extra, &index, owner)?;
            // Its call passes what it matches on, which may hold a lifted
            // proof too.
            if stand {
                mentions.add(&extra);
            }
            ok &= !mentions.unfinished;
            passed.push(extra);
            // The `match`es in the values of the `let`s in its context: its
            // terms are worked out with those `let`s (folded back into them,
            // `Elaborator::around`), so one left unfinished keeps it out
            // ([`Elaborator::preadmit`]'s loop below) rather than failing
            // the whole batch.
            let mut seen = Vec::new();
            for (level, def) in d.lets.iter().enumerate().take(n) {
                let Some(def) = def else { continue };
                match self.zonk_keeping(&def.value, level, &frozen) {
                    Ok(t) => seen.extend(t.subterms().filter_map(|(sub, _)| match sub {
                        Term::Meta(m) => index.get(m).copied(),
                        _ => None,
                    })),
                    Err(d) if crate::undo::fatal(&d) => return Err(d),
                    Err(_) => ok = false,
                }
            }
            // A `match` whose motive is checked when lifted: only if it holds.
            if ok && d.motive_later {
                match &hold {
                    Some(hold) => ok = hold.contains(&d.meta),
                    None => match crate::matching::check_motive_when_lifted(self, d) {
                        Ok(()) => {}
                        Err(e) if crate::undo::fatal(&e) => return Err(e),
                        Err(_) => {
                            unstood.push(d.span);
                            ok = false;
                        }
                    },
                }
            }
            candidate.push(ok);
            pending.push(mentions.waits);
            refers.push(mentions.drafts);
            in_lets.push(seen);
        }
        self.decl.arounds.borrow_mut().clear();
        if !unstood.is_empty() && self.mentioned_proofs(&drafts)?.is_empty() {
            unstood.clear();
        }
        self.decl.preadmitted.borrow_mut().unstood = unstood;
        // Only with everything they call, and the definitions they're in.
        loop {
            let mut changed = false;
            for i in 0..drafts.len() {
                if !candidate[i] {
                    continue;
                }
                let waited = |&j: &usize| pending[j].as_ref().or(passed[j].waits.as_ref()).cloned();
                if pending[i].is_none()
                    && let Some(called) = refers[i].iter().find_map(waited)
                {
                    pending[i] = Some(called);
                    changed = true;
                }
                // A `match` in a `let`'s value that waits for the owner is
                // never worked out with it; one left unfinished is.
                let calls_out = refers[i].iter().any(|&j| !candidate[j])
                    // A call of a finished `match` on what isn't
                    // (`let a := match f x with …` in `f`): the caller's
                    // terms have what it passes.
                    || refers[i].iter().any(|&j| {
                        passed[j].unfinished || passed[j].drafts.iter().any(|&k| !candidate[k])
                    })
                    || in_lets[i]
                        .iter()
                        .any(|&j| !candidate[j] && pending[j].is_none());
                // A `match` is numbered under the definition it is in, so it
                // waits for it. A local definition doesn't: it is lifted with
                // what it captures as parameters, and a call of the one it is
                // in is `calls_out`. So one nested in another can be admitted
                // early for a `match` beside it whose motive mentions it
                // (`match found: xs.find isThree`), which only that admission
                // lets check (SW-6871).
                let outer_out = drafts[i].local.is_none()
                    && drafts.iter().enumerate().any(|(j, o)| {
                        !candidate[j]
                            && j != i
                            && o.local
                                .as_ref()
                                .is_some_and(|l| within(l.whole, drafts[i].span))
                    });
                if calls_out || outer_out {
                    candidate[i] = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // A lifted proof is admitted early only for a helper that holds it
        // (in a `match`'s arms, in a proof in them, or in the value of a
        // `let` that the helper uses): the next attempt drafts the others
        // afresh. Or for itself, where nothing a type mentions is to be left
        // unfinished (`last_check.rs`). The next attempt calls one that it
        // elaborates again (`lift::lift_proof`).
        let alone = self.decl.last_check.finishes();
        let mut needed: Vec<bool> = drafts.iter().map(|d| alone || !d.proof).collect();
        let mut work: Vec<usize> = (0..drafts.len())
            .filter(|&i| candidate[i] && needed[i])
            .collect();
        while let Some(i) = work.pop() {
            for &j in &refers[i] {
                if !needed[j] {
                    needed[j] = true;
                    work.push(j);
                }
            }
        }
        for (c, n) in candidate.iter_mut().zip(&needed) {
            *c &= *n;
        }
        // A computation through sealed definitions is admitted early only
        // beside something else: alone it gives the next attempt nothing
        // the failed one lacked, unless a `match` is on what it is in.
        let mut sealed_left = None;
        if (0..drafts.len()).all(|i| !candidate[i] || sealed[i])
            && !self.decl.preadmitted.borrow().sealed_alone
        {
            sealed_left = (candidate.iter().position(|&c| c)).map(|i| drafts[i].span);
            candidate.fill(false);
        }
        self.decl.preadmitted.borrow_mut().sealed_left = sealed_left;
        let mut waiting = Vec::new();
        for (d, called) in drafts.iter().zip(&pending) {
            if let (Some(local), Some(called)) = (&d.local, called) {
                waiting.push(LocalWaits {
                    name: local.name.clone(),
                    called: called.clone(),
                    through: self.waits_through(d, (&index, &pending), owner)?,
                });
            }
        }
        // The body's own `match`es left, numbered after or among the chosen.
        let mut left = MatchesLeft::default();
        let mut others = early;
        for (i, d) in drafts.iter().enumerate() {
            // A lifted proof left (one admitted early isn't met again) is
            // ranked with those chosen.
            if !candidate[i] && d.proof {
                others.push((owner.to_string(), d.span, None, true));
                continue;
            }
            // One admitted already, met since in another context and so
            // drafted afresh, is ranked once, by the number it was given.
            if candidate[i]
                || !(top[i] || sealed[i])
                || others.iter().any(|(_, span, ..)| *span == d.span)
            {
                continue;
            }
            others.push((owner.to_string(), d.span, None, false));
            // Numbered among the `match`es, but no `match` to explain.
            if sealed[i] {
                continue;
            }
            let through = || refers[i].iter().find_map(|&j| pending[j].as_ref());
            match pending[i].as_ref().or_else(through) {
                Some(called) => left.waiting.push((d.span, called.clone())),
                None => left.unfinished.push(d.span),
            }
        }
        // Each chosen draft, with whether it is a `match` or a sealed
        // computation of the body itself.
        let (chosen, own): (Vec<Draft>, Vec<bool>) = drafts
            .into_iter()
            .zip(
                top.into_iter()
                    .zip(&sealed)
                    .map(|(top, sealed)| top || *sealed),
            )
            .zip(&candidate)
            .filter_map(|(d, ok)| ok.then_some(d))
            .unzip();
        // What each chosen draft is kept by: a local definition by its key,
        // one of the body's `match`es or sealed computations, a decision of
        // one or a lifted proof by its span.
        let kept: Vec<Option<std::result::Result<String, Span>>> = chosen
            .iter()
            .zip(&own)
            .map(|(d, &own)| match &d.local {
                Some(l) => Some(Ok(l.key.clone())),
                None if own || d.proof || (d.decision && d.in_body) => Some(Err(d.span)),
                None => None,
            })
            .collect();
        // Which list each is kept in, if by its span.
        let kinds: Vec<(bool, bool)> = chosen
            .iter()
            .map(|d| (d.decision, d.unfolding.is_some()))
            .collect();
        let wholes: Vec<Span> = chosen
            .iter()
            .filter_map(|d| d.local.as_ref().map(|l| l.whole))
            .collect();
        let admitted = kept.iter().any(Option::is_some);
        if !admitted {
            return Ok(Preadmission {
                admitted,
                waiting,
                left,
            });
        }
        // A comparison the failed attempt left waiting for its helpers
        // (`lift::await_helpers`), written outside what is admitted here, is
        // in code the next attempt elaborates again, where it is made
        // again. Made now it would compare against a goal that a `match`
        // not admitted (one whose expression is under a sibling's `match`
        // still to be lifted, say) hasn't refined, and its failure would
        // keep everything out (SW-8034).
        let admitting: Vec<Span> = chosen
            .iter()
            .map(|d| d.local.as_ref().map_or(d.span, |l| l.whole))
            .collect();
        self.keep_awaiting_within(&admitting);
        let (_, resolved) = self.resolve_batch(
            owner,
            chosen,
            false,
            &others,
            crate::lift::Reach::Named(None),
        )?;
        let mut preadmitted = self.decl.preadmitted.borrow_mut();
        preadmitted.local_spans.extend(wholes);
        for ((kept, r), (decision, sealed)) in kept.into_iter().zip(resolved).zip(kinds) {
            // Only a lifted proof is left unresolved (inlined).
            let Some(r) = r else { continue };
            match kept {
                Some(Ok(key)) => {
                    preadmitted.locals.insert(key, r);
                }
                Some(Err(span)) => {
                    let (list, number) = match r.key.rsplit_once("%proof") {
                        Some((_, n)) => (&mut preadmitted.proofs, n),
                        None => (
                            match (decision, sealed) {
                                (true, _) => &mut preadmitted.decisions,
                                (false, true) => &mut preadmitted.sealed,
                                (false, false) => &mut preadmitted.matches,
                            },
                            r.key.rsplit_once("%match").map_or("", |(_, n)| n),
                        ),
                    };
                    let number = number
                        .parse()
                        .expect("a `match`'s or proof's key ends in its number");
                    list.push(PreadmittedMatch {
                        owner: owner.to_string(),
                        span,
                        number,
                        resolved: r,
                    });
                }
                None => {}
            }
        }
        Ok(Preadmission {
            admitted,
            waiting,
            left,
        })
    }

    /// The `let` of its context through which `d`, a local definition that
    /// waits for a declaration still being checked, does, as the note names it:
    /// `d` uses the `let`, whose value calls that declaration or a draft that is
    /// `pending` for one, or uses another whose value needs it. `None` if `d`
    /// calls such a thing itself.
    /// Only words a note, so its steps are its own.
    fn waits_through(
        &self,
        d: &Draft,
        (index, pending): (
            &stitchwort_core::collections::HashMap<usize, usize>,
            &[Option<String>],
        ),
        owner: &str,
    ) -> Result<Option<String>> {
        let frozen = |m: usize| self.attempt.store.meta_frozen(m);
        // Whether `terms` call it, and the `let`s they use, with `level`
        // variables in scope.
        let read = |terms: &[&Term], level: usize| -> Result<(bool, Vec<usize>)> {
            let terms = (terms.iter())
                .map(|t| self.zonk_keeping(t, level, &frozen))
                .collect::<Result<Vec<Term>>>()?;
            let lets = (terms.iter().flat_map(Term::subterms))
                .filter_map(|(t, binders)| match t {
                    Term::Var(ix) => level.checked_sub(ix.checked_sub(binders)? + 1),
                    _ => None,
                })
                .filter(|&l| d.lets.get(l).is_some_and(Option::is_some))
                .collect();
            let found = self.mentions(Ok(terms), index, owner)?;
            let waits = found.waits.is_some() || found.drafts.iter().any(|&j| pending[j].is_some());
            Ok((waits, lets))
        };
        let look = || -> Result<Option<String>> {
            let (itself, used) = read(&[&d.body, &d.goal], d.env.len())?;
            if itself {
                return Ok(None);
            }
            // Each with the one that `d` uses itself.
            let mut next: Vec<(usize, usize)> = used.into_iter().map(|l| (l, l)).collect();
            let named = |level: usize| {
                let name = &*d.names[level];
                (!name.starts_with(['%', '_'])).then(|| format!("`{name}`"))
            };
            let mut seen = Vec::new();
            while let Some((level, first)) = next.pop() {
                let Some(Some(def)) = d.lets.get(level) else {
                    continue;
                };
                if seen.contains(&level) {
                    continue;
                }
                seen.push(level);
                let (waits, used) = read(&[&def.value], level)?;
                if waits {
                    return Ok(match (named(first), named(level)) {
                        (Some(first), Some(last)) if first != last => {
                            Some(format!("{first}, and so {last}"))
                        }
                        (_, last) => last,
                    });
                }
                next.extend(used.into_iter().map(|l| (l, first)));
            }
            Ok(None)
        };
        let budget = &self.kernel.machine.budget;
        let found = crate::known_arms::uncounted_note(self, || {
            budget.aside(crate::assume::side_limits(), look)
        });
        match found {
            Ok(name) => Ok(name),
            // The host has asked for the check to end.
            Err(e) if matches!(e.kind, Kind::Resource(Limit::Deadline | Limit::Cancelled)) => {
                Err(e)
            }
            Err(_) => {
                budget.take_too_large();
                Ok(None)
            }
        }
    }

    /// What `terms`, which `index` gives the drafts of, mention that isn't
    /// finished; terms that couldn't be worked out aren't.
    fn mentions(
        &self,
        terms: Result<Vec<Term>>,
        index: &stitchwort_core::collections::HashMap<usize, usize>,
        owner: &str,
    ) -> Result<Mentions> {
        let mut found = Mentions::default();
        let terms = match terms {
            Ok(terms) => terms,
            Err(d) if crate::undo::fatal(&d) => return Err(d),
            Err(_) => {
                found.unfinished = true;
                return Ok(found);
            }
        };
        for (sub, _) in terms.iter().flat_map(Term::subterms) {
            match sub {
                Term::Meta(m) => match index.get(m) {
                    Some(&j) => found.drafts.push(j),
                    None => found.unfinished = true,
                },
                Term::Def(id)
                    if self.kernel.def(*id).state() != stitchwort_core::globals::State::Final =>
                {
                    found.unfinished = true;
                    (found.waits).get_or_insert_with(|| self.name_waited_for(*id, owner));
                }
                _ => {}
            }
        }
        Ok(found)
    }

    /// Definition `id`, still being checked with the one whose key is
    /// `owner`, as this module writes it: for a helper or a local
    /// definition, the one it is in.
    pub(crate) fn name_waited_for(&self, id: stitchwort_core::DefId, owner: &str) -> String {
        let name: &str = self.kernel.def(id).name();
        let name = name.split_once(".%").map_or(name, |(around, _)| around);
        let inside = name.starts_with(&format!("{owner}."));
        self.relative_to_root(if inside { owner } else { name })
    }
}

/// What terms of a draft mention ([`Elaborator::mentions`]).
#[derive(Default)]
struct Mentions {
    /// The drafts of the same attempt, by index.
    drafts: Vec<usize>,
    /// The first definition still being checked, by name.
    waits: Option<String>,
    /// Whether there is such a definition, or an unknown that is no draft's.
    unfinished: bool,
}

impl Mentions {
    fn add(&mut self, other: &Mentions) {
        self.drafts.extend(&other.drafts);
        self.waits = self.waits.take().or_else(|| other.waits.clone());
        self.unfinished |= other.unfinished;
    }
}

/// What [`Elaborator::preadmit`] did.
pub(crate) struct Preadmission {
    /// Whether anything was admitted.
    pub admitted: bool,
    /// The local definitions that weren't because they call something still
    /// being checked (the owner, or one defined together with it).
    pub waiting: Vec<LocalWaits>,
    pub left: MatchesLeft,
}

/// A local definition that can't be finished before its owner is.
pub(crate) struct LocalWaits {
    pub name: String,
    /// The declaration still being checked that it calls.
    pub called: String,
    /// The `let` whose value calls that, as a note names it, where the
    /// definition only uses the `let`.
    pub through: Option<String>,
}

/// Why the body's own `match`es that weren't admitted early weren't: the
/// note an error showing one gets ([`crate::lift::draft_note`]).
#[derive(Default)]
pub(crate) struct MatchesLeft {
    /// Those that call something still being checked (the owner, or one
    /// defined together with it), directly or through a local definition,
    /// each with the name of what it calls.
    pub waiting: Vec<(Span, String)>,
    /// Those not finished when the body failed: their type or contents
    /// were still to be worked out.
    pub unfinished: Vec<Span>,
}

/// `d`, the error the body of `owner` is reported with, after admitting
/// parts of the body early ([`Elaborator::preadmit`]) failed too, with
/// `early`. That is a note on `d`, not an error in its place: it may be the
/// mistake that `d` only follows from, a second mistake, or only follow
/// from the body having stopped at `d`. Left out when it says nothing new:
/// it is at a place that `d` or one of `others`, the other errors reported
/// with it, is at; or it is only that something wasn't finished.
pub(crate) fn admission_failed(
    d: Diagnostic,
    early: &Diagnostic,
    others: &[Diagnostic],
    owner: &stitchwort_syntax::ast::Name,
) -> Diagnostic {
    let unfinished = early.kind.is_unfinished() || early.code == crate::goals::UNFINISHED;
    let at = early.labels.first().filter(|at| {
        let there = |e: &Diagnostic| e.labels.iter().any(|l| l.span == at.span);
        !unfinished && !there(&d) && !others.iter().any(there)
    });
    let Some(at) = at else {
        return crate::lift::draft_note(d, MatchesLeft::default(), owner);
    };
    let waits = d.kind.is_unfinished();
    let d = d
        .with_label(at.span, format!("this failed too: {}", at.message))
        .with_note(format!(
            "after this error, the finished parts of `{0}` were checked on their own, so that \
             the rest of `{0}` could compute with them, and one failed: {1}. It may be the \
             cause of this error, or another one",
            owner.text, early.message
        ));
    // What the `match` waited for is said, so not what else to write.
    if waits {
        return d;
    }
    crate::lift::draft_note(d, MatchesLeft::default(), owner)
}

/// `d`, with a note if a side it shows calls a local definition that isn't
/// final while its owner `owner` is checked, because it calls something
/// still being checked: such a definition doesn't compute there.
pub(crate) fn unfinished(
    d: Diagnostic,
    waiting: &[LocalWaits],
    owner: &stitchwort_syntax::ast::Name,
) -> Diagnostic {
    let shown = d.locals_shown();
    let Some(found) = waiting.iter().find(|w| shown.contains(&w.name)) else {
        return match d.kind {
            Kind::LocalUnfinished => d.with_note(
                "a top-level definition is finished before the one that calls it: write this \
                 one there, with what it uses of the code around it as parameters",
            ),
            _ => d,
        };
    };
    let owner = &owner.text;
    let name = &found.name;
    let calls = match (&found.through, calls(&found.called, owner)) {
        (Some(used), calls) => format!("uses {used}, whose value {calls}"),
        (None, calls) => calls,
    };
    d.with_note(format!(
        "`{name}` {calls} and doesn't compute while `{owner}` is checked; a fact about it needs \
         `{owner}` finished: state it as a top-level theorem about `{owner}.{name}`"
    ))
}

/// What follows the name of something in the body of `owner` that calls
/// `called`, which is `owner` or defined together with it, up to why that
/// matters: "calls `f`, so it's defined together with `f`".
pub(crate) fn calls(called: &str, owner: &str) -> String {
    match called == owner {
        true => format!("calls `{owner}`, so it's defined together with `{owner}`"),
        false => {
            format!("calls `{called}`, which is defined together with `{owner}`, so it is too,")
        }
    }
}
