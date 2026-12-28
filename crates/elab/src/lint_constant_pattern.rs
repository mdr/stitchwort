//! `L-CONSTANT-PATTERN`: a variable inside a pattern with the name of a
//! constant in scope (`| Some limit =>` beside `def limit: Nat := 100`). A
//! lowercase name in a pattern always binds, so the arm takes any value where
//! its author may have meant that one.
//!
//! Only in the arms of a `match`, a clause lambda or an equation, and not in a
//! proof, where such a name restates a statement's variable. Only a constant
//! that could have been meant: a function, a type, a proof or a computation is
//! no value to match, and functions share their names with variables all the
//! time (`| Some instruction`). A name that is the whole pattern is left alone,
//! since the arms after it are `W-REDUNDANT` or it names a parameter, and so is
//! a record's field. A local of the name is `L-SHADOW`'s.

use stitchwort_core::Value;
use stitchwort_core::value::force;
use stitchwort_syntax::ast::{Name, Pattern};
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::Ctx;
use crate::lint::{CONSTANT_PATTERN, UNUSED_PATTERN};
use crate::rewrite::is_proof_type;
use crate::scope::Resolved;
use crate::{Elaborator, Global};

impl Elaborator {
    /// The hints for the variables inside `pattern`, where `local` says
    /// whether a local has a name.
    pub(crate) fn constant_patterns(
        &self,
        pattern: &Pattern,
        local: &dyn Fn(&str) -> bool,
    ) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        if matches!(pattern, Pattern::Var(_)) {
            return found;
        }
        let mut stack = vec![pattern];
        while let Some(p) = stack.pop() {
            match p {
                Pattern::Var(n) => {
                    if !local(&n.text)
                        && let Some(at) = self.constant_named(n)
                    {
                        found.push(constant_diagnostic(pattern, n, at));
                    }
                }
                Pattern::Ctor(_, args, _) => stack.extend(args.iter().rev()),
                Pattern::Tuple(a, b, _) | Pattern::Cons(a, b, _) => stack.extend([&**b, &**a]),
                Pattern::Named(_, p, _) => stack.push(p),
                Pattern::Prefix { rest, .. } => stack.push(rest),
                Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
                    let inner = fields.iter().rev().map(|(_, p)| p);
                    stack.extend(inner.filter(|p| !matches!(p, Pattern::Var(_))));
                }
                Pattern::Or(alts, _) => stack.extend(alts.first()),
                _ => {}
            }
        }
        found
    }

    /// Where the constant called `name` is declared, if there is one that is
    /// a value.
    fn constant_named(&self, name: &Name) -> Option<Span> {
        let Resolved::Found {
            global: Global::Def(id),
            span,
            rest,
            ..
        } = self.resolve(&name.text)
        else {
            return None;
        };
        if !rest.is_empty() {
            return None;
        }
        let cx = Ctx::new(self, name.span);
        let g = cx.g();
        let ty = crate::kernel::def_ty(&g, id).ok()?;
        if matches!(
            force(&g, ty.clone()),
            Ok(Value::Pi(..) | Value::Sort(_)) | Err(_)
        ) || is_proof_type(&cx, &ty).unwrap_or(true)
            || !matches!(
                crate::effects::comp_parts_at(&cx, cx.level(), &ty),
                Ok(None)
            )
        {
            return None;
        }
        Some(span)
    }

    /// Adds the `L-UNUSED-PATTERN` hints `unused` to `patterns`, but for the
    /// names `L-CONSTANT-PATTERN` reports: `_` there would lose the
    /// comparison that was meant.
    pub(crate) fn add_unused_patterns(
        &self,
        patterns: &mut Vec<Diagnostic>,
        unused: Vec<Diagnostic>,
    ) {
        let constants: Vec<Option<Span>> = (patterns.iter())
            .filter(|d| d.code == CONSTANT_PATTERN)
            .map(|d| d.primary_span())
            .collect();
        patterns.extend(unused.into_iter().filter(|d| {
            debug_assert_eq!(d.code, UNUSED_PATTERN);
            !constants.contains(&d.primary_span())
        }));
    }
}

/// The arm to write instead, with `m` for the variable: whole where the
/// pattern is a constructor of plain variables (`Some m`), else its guard.
fn compared(pattern: &Pattern, name: &Name) -> String {
    let constant = &name.text;
    let taken = |new: &str| {
        let mut stack = vec![pattern];
        while let Some(p) = stack.pop() {
            match p {
                Pattern::Var(n) if n.text == new => return true,
                Pattern::Ctor(_, args, _) => stack.extend(args),
                Pattern::Tuple(a, b, _) | Pattern::Cons(a, b, _) => stack.extend([&**b, &**a]),
                _ => {}
            }
        }
        false
    };
    let new = (["m", "value", "other"].into_iter())
        .find(|new| new != constant && !taken(new))
        .unwrap_or("found");
    let whole = match pattern {
        Pattern::Ctor(ctor, args, _) => (args.iter())
            .map(|p| match p {
                Pattern::Var(n) if n.span == name.span => Some(new),
                Pattern::Var(n) => Some(n.text.as_str()),
                Pattern::Wildcard(_) => Some("_"),
                _ => None,
            })
            .collect::<Option<Vec<&str>>>()
            .map(|args| format!("{} {}", ctor.text, args.join(" "))),
        _ => None,
    };
    let whole = whole.unwrap_or_else(|| format!("… {new} …"));
    format!("| {whole} if {new} == {constant} => …")
}

fn constant_diagnostic(pattern: &Pattern, name: &Name, constant: Span) -> Diagnostic {
    let n = &name.text;
    let mut d = Diagnostic::hint(
        CONSTANT_PATTERN,
        format!("`{n}` in this pattern is a new name, not the constant `{n}`"),
    )
    .with_label(name.span, "matches anything");
    if constant.file == name.span.file {
        d = d.with_label(constant, format!("the constant `{n}`, which it hides"));
    }
    d.with_note(format!(
        "to match only that value, compare: `{}`; if any value is meant, give it another name",
        compared(pattern, name)
    ))
}
