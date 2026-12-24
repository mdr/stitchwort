//! `L-UNUSED-PATTERN`: a name a pattern binds and nothing uses. The pattern
//! is a match arm's, a lambda's (`((a, b)) => a`), a `let`'s, a clause
//! lambda's, a comprehension generator's, a handler clause's argument when
//! it is taken apart, or an equation arm's; a name
//! inside a parameter's destructuring pattern counts too, but a plain
//! parameter does not (an instance's method or an interface's
//! implementation may ignore one, and a proof may keep a hypothesis for
//! how it reads). A name starting with `_` is the author saying so already.
//!
//! "Used" is what the module pre-pass's free names say of the arm's guard
//! and body, so a name in a type, a tactic or a dot call counts, and one
//! hidden by an inner binder does not. The fix writes `_` where the name
//! is; for a record's punned field, `{ name }`, it writes `name = _`.

use stitchwort_core::collections::HashSet;

use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{Clause, Decl, Expr, Name, Pattern};

use crate::lint::UNUSED_PATTERN;
use crate::module::{Ref, free_names_of};
use crate::proof_chain::sub_expressions;
use crate::scope::Resolved;
use crate::{Elaborator, Global};

/// A variable a pattern binds, and whether it is a record field written by
/// its name alone.
struct Binder<'a> {
    name: &'a Name,
    pun: bool,
}

impl Elaborator {
    fn names_ctor(&self, name: &str) -> bool {
        matches!(
            self.resolve(name),
            Resolved::Found { global: Global::Ctor(..), rest, .. } if rest.is_empty()
        )
    }

    /// The variables `pattern` binds that could be written `_`: not those
    /// of an or-pattern, whose alternatives would all have to change, nor a
    /// constructor named alone.
    fn unused_candidates<'a>(&self, pattern: &'a Pattern, out: &mut Vec<Binder<'a>>) {
        let mut stack = vec![pattern];
        while let Some(p) = stack.pop() {
            match p {
                Pattern::Var(n) => {
                    if !self.names_ctor(&n.text) {
                        out.push(Binder {
                            name: n,
                            pun: false,
                        });
                    }
                }
                Pattern::Ctor(_, args, _) => stack.extend(args.iter().rev()),
                Pattern::Tuple(a, b, _) | Pattern::Cons(a, b, _) => stack.extend([&**b, &**a]),
                Pattern::Named(_, p, _) => stack.push(p),
                Pattern::Prefix { rest, .. } => stack.push(rest),
                Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
                    for (field, p) in fields.iter().rev() {
                        match p {
                            Pattern::Var(n) if !self.names_ctor(&n.text) => {
                                out.push(Binder {
                                    name: n,
                                    pun: field.span == n.span,
                                });
                            }
                            _ => stack.push(p),
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// The `L-UNUSED-PATTERN` hints of the equations of one definition.
    pub(crate) fn unused_patterns(&self, equations: &[Decl], theorem: bool) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        for eq in equations {
            self.unused_in_equation(eq, theorem, &mut found);
            let mut exprs: Vec<&Expr> = Vec::new();
            if let Decl::Equation { guard, rhs, .. } = eq {
                exprs.extend(guard.iter().map(|g| &g.cond));
                exprs.extend(rhs.iter());
            }
            self.unused_in_exprs(exprs, theorem, &mut found);
        }
        found
    }

    /// The `L-UNUSED-PATTERN` hints of a test's expression.
    pub(crate) fn unused_patterns_expr(&self, expr: &Expr) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        self.unused_in_exprs(vec![expr], false, &mut found);
        found
    }

    fn unused_in_equation(&self, eq: &Decl, theorem: bool, found: &mut Vec<Diagnostic>) {
        let Decl::Equation {
            patterns,
            guard,
            rhs,
            arm,
            ..
        } = eq
        else {
            return;
        };
        let mut binders = Vec::new();
        for (i, p) in patterns.iter().enumerate() {
            let parameter = arm.is_none_or(|k| i < k);
            if parameter && matches!(p, Pattern::Var(_)) {
                continue;
            }
            self.unused_candidates(p, &mut binders);
        }
        if binders.is_empty() {
            return;
        }
        let mut exprs: Vec<&Expr> = guard.iter().map(|g| &g.cond).collect();
        exprs.extend(rhs.iter());
        report_unused(binders, &exprs, theorem, found);
    }

    fn unused_in_exprs(&self, exprs: Vec<&Expr>, theorem: bool, found: &mut Vec<Diagnostic>) {
        let mut stack = exprs;
        let mut subs: Vec<&Expr> = Vec::new();
        while let Some(expr) = stack.pop() {
            match expr {
                Expr::Match { alts, .. } => {
                    for alt in alts {
                        let mut binders = Vec::new();
                        for p in &alt.patterns {
                            self.unused_candidates(p, &mut binders);
                        }
                        if binders.is_empty() {
                            continue;
                        }
                        let mut exprs: Vec<&Expr> = alt.guard.iter().map(|g| &g.cond).collect();
                        exprs.extend(alt.body.iter());
                        report_unused(binders, &exprs, theorem, found);
                    }
                }
                Expr::Handle { clauses, .. } | Expr::Reify { clauses, .. } => {
                    for clause in clauses {
                        // An argument given a plain name is a parameter.
                        if let Clause::Op { arg, body, .. } = clause
                            && !matches!(arg, Pattern::Var(_))
                        {
                            let mut binders = Vec::new();
                            self.unused_candidates(arg, &mut binders);
                            report_unused(binders, &[body], theorem, found);
                        }
                    }
                }
                Expr::LocalDefs { defs, .. } => {
                    for def in defs {
                        for eq in &def.equations {
                            self.unused_in_equation(eq, theorem, found);
                        }
                    }
                }
                _ => {}
            }
            subs.clear();
            sub_expressions(expr, &mut subs);
            stack.extend(subs.drain(..).rev());
        }
    }
}

/// Reports each binder, once per name, that none of `exprs` mentions.
fn report_unused(
    binders: Vec<Binder<'_>>,
    exprs: &[&Expr],
    theorem: bool,
    found: &mut Vec<Diagnostic>,
) {
    // A theorem's proof names the parts it matches as the induction reads
    // them (`[x, ..xs]`), even where the step computes (D3657).
    if theorem {
        return;
    }
    let mut used: HashSet<&str> = HashSet::default();
    for e in exprs {
        for r in free_names_of(e) {
            let (Ref::Name(n) | Ref::Dot(n, ..)) = r;
            used.insert(n.text.split('.').next().unwrap_or(""));
        }
    }
    let unused: Vec<&Binder<'_>> = (binders.iter())
        .filter(|b| {
            let n = &b.name.text;
            !(n.starts_with('_') || n.starts_with('%') || used.contains(n.as_str()))
        })
        .collect();
    // An arm with an open goal (`?`) is still being written: the name is
    // there to be used in what fills it.
    if unused.is_empty() || has_goal(exprs) {
        return;
    }
    found.extend(unused.iter().map(|b| unused_diagnostic(b.name, b.pun)));
}

/// Whether a `?` is written in one of `exprs`.
pub(crate) fn has_goal(exprs: &[&Expr]) -> bool {
    let mut stack: Vec<&Expr> = exprs.to_vec();
    while let Some(e) = stack.pop() {
        if matches!(e, Expr::Goal(_)) {
            return true;
        }
        sub_expressions(e, &mut stack);
    }
    false
}

/// The message of the first label tells the fix to write `name = _`.
pub const PUNNED: &str = " (a record field written by its name alone)";

fn unused_diagnostic(name: &Name, pun: bool) -> Diagnostic {
    let n = &name.text;
    let label = if pun {
        format!("`{n}` is never used{PUNNED}")
    } else {
        format!("`{n}` is never used")
    };
    Diagnostic::hint(UNUSED_PATTERN, "a pattern variable nothing uses")
        .with_label(name.span, label)
        .with_note(
            "write `_` where the name is, or a name starting with `_` to keep it for the reader \
             (docs/syntax.md, \"Lints\"); the quick fix writes `_`",
        )
}
