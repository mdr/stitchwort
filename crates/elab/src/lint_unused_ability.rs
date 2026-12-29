//! `L-UNUSED-ABILITY`: an ability a function's written row names and its body
//! never performs. The row says the function may perform it; the ability
//! checker moved nothing that has it into the row.
//!
//! What the body performs is the checker's own account: each time it moves a
//! computation into a row with no variable (an operation, a call, a
//! computation given as it is, what a handler passes on), it notes the
//! abilities moved ([`Elaborator::note_lint_performed`]), and an attempt it
//! undoes takes its notes back. Each note says how many lambdas deep in the
//! definition's computation the row is ([`crate::check::Ctx::fn_depth`]), so
//! a lambda the definition returns, whose row has the same abilities, isn't
//! taken for the definition's own. A computation whose row still has a variable
//! there may perform any of the row's abilities. `Partial` is a mode, not an
//! ability, and is never named. A row that ends in a variable, `main`, an
//! instance and an interface's method are left alone (docs/syntax.md,
//! "Lints"), and so is a function whose whole body runs a computation it was
//! given ([`only_runs_a_parameter`]): what it is for is the wider row.

use stitchwort_core::Value;
use stitchwort_core::value::force;

use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::Expr;

use crate::check::Ctx;
use crate::lint::{Site, UNUSED_ABILITY, strip_brackets};
use crate::{Elaborator, Global};

impl Elaborator {
    /// The `L-UNUSED-ABILITY` hints of one definition: each ability its
    /// written row names that nothing in its body performs.
    pub(crate) fn unused_abilities(&self, site: &Site, bodies: &[&Expr]) -> Vec<Diagnostic> {
        let (Some(ty), Some(name)) = (site.signature, site.name) else {
            return Vec::new();
        };
        if site.instance || site.theorem || is_main(name) || bodies.is_empty() {
            return Vec::new();
        }
        let Some(row) = result_row_of(ty) else {
            return Vec::new();
        };
        // A row that ends in a variable stands for abilities the caller has,
        // so it is not the author's to narrow.
        if row.tail.is_some() {
            return Vec::new();
        }
        let Some((Global::Def(id), _)) = self.named(name) else {
            return Vec::new();
        };
        // An interface's method takes the interface's own signature: its row
        // isn't the author's to change.
        if (self.tables.interfaces_declaring(*id)).any(|(_, i)| i.methods.contains(id)) {
            return Vec::new();
        }
        // The row as the checker read it, which the body was checked in.
        let cx = Ctx::new(self, row.span);
        let Some(checked) = declared_row(&cx, *id) else {
            return Vec::new();
        };
        if checked.tail.is_some() {
            return Vec::new();
        }
        let own: Vec<usize> = checked.labels.iter().map(|l| l.ability).collect();
        // What went into a lambda's row inside it, with the same abilities,
        // runs only where the lambda is called (depth 1 and deeper).
        let performed = self.lint_performed(&own, 0);
        if !performed.is_empty() && only_runs_a_parameter(ty, bodies) {
            return Vec::new();
        }
        let mut found = Vec::new();
        for ability in &row.abilities {
            let Some(index) = self.ability_index(ability) else {
                continue;
            };
            if !own.contains(&index) || performed.contains(&index) {
                continue;
            }
            let name = written_name(ability);
            // A caller, or a proof about the function, may read an ability's
            // type (what `Throw` throws) off this row.
            let elsewhere = match ability {
                Expr::App(..) => "; callers and proofs may need the row changed too",
                _ => "",
            };
            found.push(
                Diagnostic::hint(
                    UNUSED_ABILITY,
                    format!("`{name}` is declared but never performed"),
                )
                .with_label(ability.span(), format!("nothing here performs `{name}`"))
                .with_note(format!(
                    "the body calls no operation of this ability and no call it makes needs it; \
                     the quick fix \"Drop the ability from the row\" removes it{elsewhere}"
                )),
            );
        }
        found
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

/// Whether each of `bodies`, of a definition with signature `ty`, is one of
/// its parameters, alone or called on no more than others of them and `()`:
/// `c ()`, `step state n`. So a law's two sides are given one row
/// (`Effect.passesInto`).
fn only_runs_a_parameter(ty: &Expr, bodies: &[&Expr]) -> bool {
    let mut params = Vec::new();
    let mut ty = ty;
    loop {
        match ty {
            Expr::Pi { name, cod, .. } => {
                params.push(name.text.as_str());
                ty = cod;
            }
            Expr::Arrow(_, cod) | Expr::Bracketed(cod, _) => ty = cod,
            _ => break,
        }
    }
    bodies.iter().all(|body| {
        let mut own = params.clone();
        let mut at = strip_brackets(body);
        while let Expr::Lam(names, inner, _) = at {
            own.extend(names.iter().map(|n| n.text.as_str()));
            at = strip_brackets(inner);
        }
        while let Expr::App(f, arg) = at {
            match strip_brackets(arg) {
                Expr::Unit(_) => {}
                Expr::Var(name) if own.contains(&name.text.as_str()) => {}
                _ => return false,
            }
            at = strip_brackets(f);
        }
        matches!(at, Expr::Var(name) if params.contains(&name.text.as_str()))
    })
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

/// The row of the first computation in definition `id`'s type, past its
/// parameters, as the checker reads it: the row its body is checked in.
/// `None` if there is none or it can't be told.
pub(crate) fn declared_row(cx: &Ctx, id: stitchwort_core::DefId) -> Option<crate::effects::Row> {
    let mut ty = crate::kernel::def_ty(&cx.g(), id).ok()?;
    let mut level = cx.level();
    loop {
        if let Some((row, _)) = crate::effects::comp_parts_at(cx, level, &ty).ok()? {
            return Some(row);
        }
        let Value::Pi(_, _, _, cod, binder) = force(&cx.g(), ty).ok()? else {
            return None;
        };
        ty = cod.open(&cx.g(), level, binder).ok()?;
        level += 1;
    }
}
