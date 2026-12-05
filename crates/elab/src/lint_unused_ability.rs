//! `L-UNUSED-ABILITY`: an ability a function's written row names and its body
//! never performs. The row says the function may perform it; the body calls no
//! operation of it, and no call the body makes needs it either.
//!
//! The walk reads the body as the checker does: a call performs what its
//! callee's result row names, an operation of ability `A` performs `A`, and an
//! argument and the receiver of a dot call are run before the call. A lambda
//! is a value, so its body isn't run where it's written; a call the walk can't
//! follow (an unresolved name, a handler, a local definition, a call of a
//! parameter whose written type ends in a row variable) leaves every ability
//! of the row possibly used, so nothing is said. `Partial` is a mode, not an
//! ability, and is never named. A row that ends in a variable, `main` and an
//! instance are left alone (docs/syntax.md, "Lints").

use stitchwort_core::Value;
use stitchwort_core::collections::HashSet;
use stitchwort_core::value::force;

use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{Expr, Pattern};

use crate::check::Ctx;
use crate::lint::{Site, UNUSED_ABILITY};
use crate::proof_chain::sub_expressions;
use crate::{Elaborator, Global};

/// What a walk of a body found of its abilities.
#[derive(Default)]
struct Effects {
    /// The abilities an operation call or a call's result row names.
    used: HashSet<usize>,
    /// A call whose effect the walk can't tell: no ability of the row is
    /// known to be unused.
    unknown: bool,
}

impl Elaborator {
    /// The `L-UNUSED-ABILITY` hints of one definition: each ability its
    /// written row names that nothing in its body performs.
    pub(crate) fn unused_abilities(&self, site: &Site, bodies: &[&Expr]) -> Vec<Diagnostic> {
        let Some(ty) = site.signature else {
            return Vec::new();
        };
        if site.instance || site.name.is_some_and(is_main) || bodies.is_empty() {
            return Vec::new();
        }
        let Some(row) = result_row_of(ty) else {
            return Vec::new();
        };
        // An interface's method takes the interface's own signature: its row
        // isn't the author's to change.
        if let Some(name) = site.name
            && let Some((Global::Def(id), _)) = self.named(name)
            && self
                .tables
                .interfaces
                .values()
                .any(|i| i.methods.contains(id))
        {
            return Vec::new();
        }
        // A row that ends in a variable stands for abilities the caller has,
        // so it is not the author's to narrow.
        if row.tail.is_some() {
            return Vec::new();
        }
        let cx = Ctx::new(self, row.span);
        let params = parameter_types(ty);
        let effects = self.body_effects(&cx, bodies, &params);
        if effects.unknown {
            return Vec::new();
        }
        let mut found = Vec::new();
        for ability in &row.abilities {
            let Some(index) = self.ability_index(ability) else {
                continue;
            };
            if effects.used.contains(&index) {
                continue;
            }
            let name = written_name(ability);
            found.push(
                Diagnostic::hint(
                    UNUSED_ABILITY,
                    format!("`{name}` is declared but never performed"),
                )
                .with_label(ability.span(), format!("nothing here performs `{name}`"))
                .with_note(
                    "the body calls no operation of this ability and no call it makes needs it; \
                     the quick fix \"Drop the ability from the row\" removes it",
                ),
            );
        }
        found
    }

    /// What the body `bodies` do with abilities, with `params` the written
    /// types of the declaration's parameters.
    fn body_effects(&self, cx: &Ctx, bodies: &[&Expr], params: &[(&str, &Expr)]) -> Effects {
        let mut effects = Effects::default();
        let bound = bound_names(bodies);
        let mut stack: Vec<&Expr> = bodies.to_vec();
        let mut children = Vec::new();
        while let Some(expr) = stack.pop() {
            match expr {
                // A lambda is a value: its body runs where something calls it,
                // and that call's row says whether that can be here.
                Expr::Lam(..) | Expr::TypedLam(..) => continue,
                Expr::App(..) | Expr::Pipe(..) => {
                    let (head, args) = call_spine(expr);
                    stack.extend(args.iter().copied());
                    // A pipe fills a method section's receiver in (`x |> .f a`
                    // is `x.f a`), so the pipe's value is the dot call's
                    // receiver and runs before it like an argument.
                    if let Some(receiver) = call_receiver(head) {
                        stack.push(receiver);
                    }
                    self.call_effects(cx, head, &args, params, &bound, &mut effects);
                    continue;
                }
                // A name on its own is a call with no written arguments: a
                // definition or operation of computation type is run where it
                // stands (`def failing: {Fail} Nat` named as `failing`), and so
                // is a field whose type is a computation (`task.run`). A dot
                // call with no arguments and `t |> .f` are this form too,
                // since the pipe fills the section's receiver in.
                Expr::Var(..) | Expr::Field(..) => {
                    if let Some(receiver) = call_receiver(expr) {
                        stack.push(receiver);
                    }
                    self.call_effects(cx, expr, &[], params, &bound, &mut effects);
                }
                // A handler's own row comes from its clauses, and a local
                // definition's from its body: neither is read here.
                Expr::Handle { .. } | Expr::LocalDefs { .. } => {
                    effects.unknown = true;
                    continue;
                }
                // Proof tactics: a definition with a row runs none of them.
                Expr::Reify { .. }
                | Expr::Induct { .. }
                | Expr::Calc { .. }
                | Expr::Rewrite { .. }
                | Expr::Omega { .. }
                | Expr::Cases { .. }
                | Expr::Walk(_)
                | Expr::Facts(_)
                | Expr::Ring { .. }
                | Expr::Hole(_)
                | Expr::Goal(_)
                | Expr::Missing(_) => {
                    effects.unknown = true;
                    continue;
                }
                _ => {}
            }
            children.clear();
            sub_expressions(expr, &mut children);
            stack.extend(children.iter().copied());
        }
        effects
    }

    /// What calling `head` with `args` written arguments does: the ability an
    /// operation performs, or the abilities a callee's result row names.
    fn call_effects(
        &self,
        cx: &Ctx,
        head: &Expr,
        args: &[&Expr],
        params: &[(&str, &Expr)],
        bound: &HashSet<&str>,
        effects: &mut Effects,
    ) {
        let mut head = head;
        while let Expr::Bracketed(inner, _) = head {
            head = inner;
        }
        // A call naming its arguments reaches a parameter the count here
        // can't follow.
        if args.iter().any(|a| matches!(a, Expr::NamedArg(..))) {
            effects.unknown = true;
            return;
        }
        match head {
            Expr::Var(name) => match self.named(&name.text) {
                Some((Global::Op(ability, _), _)) => {
                    effects.used.insert(*ability);
                }
                Some((Global::Def(id), _)) => {
                    // A parameter with a default may be left out, so the
                    // written arguments don't say where the call reaches.
                    if crate::defaults::of_name(cx, &name.text).is_some() {
                        effects.unknown = true;
                        return;
                    }
                    self.def_effects(cx, *id, args.len(), effects);
                }
                Some((Global::Ctor(..), _))
                | Some((Global::Data(_), _))
                | Some((Global::Ability(_), _)) => {}
                Some((Global::Unchecked(_), _))
                | Some((Global::Failed, _))
                | Some((Global::Pending(..), _)) => effects.unknown = true,
                // A name bound in the body stands for something the
                // signature doesn't say (`let f := …` can shadow a
                // parameter); a parameter's own type says what calling it
                // does. On its own it's a value, which performs nothing:
                // whatever made it may have been run where it was bound.
                None => {
                    if bound.contains(name.text.as_str()) {
                        effects.unknown |= !args.is_empty();
                    } else if let Some((_, ty)) = params
                        .iter()
                        .find(|(param, _)| *param == name.text.as_str())
                    {
                        match self.mentioned_abilities(ty) {
                            Some(abilities) => effects.used.extend(abilities),
                            None => effects.unknown = true,
                        }
                    } else {
                        // A name that resolves to nothing and isn't a
                        // signature parameter is one the declaration binds
                        // itself (an equation's pattern variable): a value on
                        // its own, a callee when called.
                        effects.unknown |= !args.is_empty();
                    }
                }
            },
            // A receiver written as a name that is a definition or a type is
            // a namespace, not an argument: `Nat.toText`.
            Expr::Field(recv, field, _) => {
                let explicit = if crate::dot::helper(cx, recv, field).is_some() {
                    args.len()
                } else {
                    args.len() + 1
                };
                match self.lint_dot(field.span) {
                    Some(id) => self.def_effects(cx, id, explicit, effects),
                    // The checker doesn't record a record's own projection
                    // as a dot call; its type is read off the record the
                    // receiver's written type names. A field holding a
                    // function is a value, so what calling it does is in it.
                    None => match self.field_projection(recv, &field.text, params) {
                        Some(id) => self.def_effects(cx, id, args.len() + 1, effects),
                        None => effects.unknown = true,
                    },
                }
            }
            _ => effects.unknown = true,
        }
    }

    /// The projection `recv.field` reads, when the checker didn't record what
    /// the field call found: the field of a record whose written type is a
    /// parameter's (`def area (p: Point)`, then `p.x` is `Point.%x`).
    fn field_projection(
        &self,
        recv: &Expr,
        field: &str,
        params: &[(&str, &Expr)],
    ) -> Option<stitchwort_core::DefId> {
        let Expr::Var(name) = recv else {
            return None;
        };
        let (_, ty) = params
            .iter()
            .find(|(param, _)| *param == name.text.as_str())?;
        let mut head = *ty;
        while let Expr::App(f, _) = head {
            head = f;
        }
        let Expr::Var(record) = head else {
            return None;
        };
        let Some((Global::Data(d), _)) = self.named(&record.text) else {
            return None;
        };
        let info = self.tables.records.get(d)?;
        let (index, _) = self
            .kernel
            .data(*d)
            .ctors()
            .first()?
            .fields
            .iter()
            .enumerate()
            .find(|(_, (name, _))| &**name == field)?;
        info.projections.get(index).copied().flatten()
    }

    /// What calling definition `id` with `explicit` arguments does.
    fn def_effects(
        &self,
        cx: &Ctx,
        id: stitchwort_core::DefId,
        explicit: usize,
        effects: &mut Effects,
    ) {
        match result_row_after(cx, id, explicit) {
            // Not a computation: the call performs nothing.
            Some(None) => {}
            // A row with a tail takes whatever the row around it has.
            Some(Some(row)) if row.tail.is_some() => effects.unknown = true,
            Some(Some(row)) => effects.used.extend(row.labels.iter().map(|l| l.ability)),
            None => effects.unknown = true,
        }
    }

    /// The ability `expr` names at its head: `State Nat` is `State`.
    fn ability_index(&self, expr: &Expr) -> Option<usize> {
        let mut head = expr;
        while let Expr::App(f, _) = head {
            head = f;
        }
        match head {
            Expr::Var(name) if name.text != "Partial" => match self.named(&name.text) {
                Some((Global::Ability(a), _)) => Some(*a),
                _ => None,
            },
            _ => None,
        }
    }

    /// The abilities the rows of a written type name, or `None` if one of them
    /// ends in a variable, so it stands for whatever row the caller gives.
    fn mentioned_abilities(&self, ty: &Expr) -> Option<HashSet<usize>> {
        let mut out = HashSet::default();
        let mut stack = vec![ty];
        let mut children = Vec::new();
        while let Some(expr) = stack.pop() {
            if let Expr::Effect(row, _) = expr {
                if row.tail.is_some() {
                    return None;
                }
                out.extend((row.abilities.iter()).filter_map(|a| self.ability_index(a)));
            }
            children.clear();
            sub_expressions(expr, &mut children);
            stack.extend(children.iter().copied());
        }
        Some(out)
    }
}

/// The effect row a written signature's result is in: the first `{…}` after its
/// parameters.
fn result_row_of(ty: &Expr) -> Option<&stitchwort_syntax::ast::Row> {
    let mut expr = ty;
    loop {
        match expr {
            Expr::Effect(row, _) => return Some(row),
            Expr::Pi { cod, .. } | Expr::Arrow(_, cod) | Expr::Bracketed(cod, _) => expr = cod,
            _ => return None,
        }
    }
}

/// A call's head and its written arguments: `a |> f b` is `f b a`.
fn call_spine(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    let mut head = expr;
    loop {
        match head {
            Expr::App(f, a) => {
                args.push(&**a);
                head = f;
            }
            Expr::Pipe(value, f) => {
                args.push(&**value);
                head = f;
            }
            _ => break,
        }
    }
    (head, args)
}

/// The receiver a dot call runs before it, if its head is one: `x.f` runs `x`.
fn call_receiver(head: &Expr) -> Option<&Expr> {
    let mut head = head;
    while let Expr::Bracketed(inner, _) = head {
        head = inner;
    }
    match head {
        Expr::Field(receiver, _, _) => Some(receiver),
        _ => None,
    }
}

/// The written types of a signature's parameters, by the name each is bound
/// to.
fn parameter_types(ty: &Expr) -> Vec<(&str, &Expr)> {
    let mut out = Vec::new();
    let mut expr = ty;
    loop {
        match expr {
            Expr::Pi { name, dom, cod, .. } => {
                if name.text != "_" {
                    out.push((name.text.as_str(), &**dom));
                }
                expr = cod;
            }
            Expr::Arrow(_, cod) | Expr::Bracketed(cod, _) | Expr::Effect(_, cod) => expr = cod,
            _ => return out,
        }
    }
}

/// The names the body binds itself: a `let`'s, a lambda's, a match arm's. A
/// call of one of them is not a call of a parameter, whatever its name says.
fn bound_names<'a>(bodies: &[&'a Expr]) -> HashSet<&'a str> {
    let mut out = HashSet::default();
    let mut stack: Vec<&'a Expr> = bodies.to_vec();
    let mut children = Vec::new();
    while let Some(expr) = stack.pop() {
        match expr {
            Expr::Lam(names, ..) => out.extend(names.iter().map(|n| n.text.as_str())),
            Expr::TypedLam(name, ..) => {
                out.insert(&name.text);
            }
            Expr::Let { name, .. } => {
                out.insert(&name.text);
            }
            Expr::Match { alts, .. } => {
                for alt in alts {
                    for pattern in &alt.patterns {
                        pattern_names(pattern, &mut out);
                    }
                }
            }
            _ => {}
        }
        children.clear();
        sub_expressions(expr, &mut children);
        stack.extend(children.iter().copied());
    }
    out
}

/// The names a pattern binds.
fn pattern_names<'a>(pattern: &'a Pattern, out: &mut HashSet<&'a str>) {
    // Depth: each level of a pattern is one parser level (`pattern_expected`
    // calls `deeper()`), so the parser's nesting limit bounds it.
    match pattern {
        Pattern::Var(name) | Pattern::TextRest(name) => {
            out.insert(&name.text);
        }
        Pattern::Prefix { rest, .. } => pattern_names(rest, out),
        Pattern::Ctor(_, args, _) => {
            for arg in args {
                pattern_names(arg, out);
            }
        }
        Pattern::Tuple(a, b, _) | Pattern::Cons(a, b, _) => {
            pattern_names(a, out);
            pattern_names(b, out);
        }
        Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
            for (_, field) in fields {
                pattern_names(field, out);
            }
        }
        Pattern::Named(_, inner, _) => pattern_names(inner, out),
        Pattern::Or(alternatives, _) => {
            for alternative in alternatives {
                pattern_names(alternative, out);
            }
        }
        Pattern::Wildcard(_)
        | Pattern::Absurd(_)
        | Pattern::Num(..)
        | Pattern::NegNum(..)
        | Pattern::Char(..)
        | Pattern::Text(..)
        | Pattern::Nil(_) => {}
    }
}

/// The name an ability is written with, for messages: `State Nat` is `State`.
fn written_name(ability: &Expr) -> &str {
    let mut head = ability;
    while let Expr::App(f, _) = head {
        head = f;
    }
    match head {
        Expr::Var(name) => &name.text,
        _ => "?",
    }
}

/// Whether the declaration is the program's `main`, which the runner calls.
fn is_main(name: &str) -> bool {
    name == "main" || name.ends_with(".main")
}

/// The row of the result of calling definition `id` with `explicit` written
/// arguments: `Some(None)` if the result isn't a computation, `None` if it
/// can't be told.
fn result_row_after(
    cx: &Ctx,
    id: stitchwort_core::DefId,
    mut explicit: usize,
) -> Option<Option<crate::effects::Row>> {
    let mut ty = crate::kernel::def_ty(&cx.g(), id).ok()?;
    let mut level = cx.level();
    loop {
        match crate::effects::comp_parts_at(cx, level, &ty) {
            Ok(Some((row, _))) => return Some(Some(row)),
            Ok(None) => {}
            Err(_) => return None,
        }
        match force(&cx.g(), ty) {
            Ok(Value::Pi(_, icit, _, cod, _)) => {
                if !icit.is_implicit() {
                    if explicit == 0 {
                        return Some(None);
                    }
                    explicit -= 1;
                }
                ty = cod.apply(&cx.g(), Value::var(level)).ok()?;
                level += 1;
            }
            Ok(_) => return Some(None),
            Err(_) => return None,
        }
    }
}
