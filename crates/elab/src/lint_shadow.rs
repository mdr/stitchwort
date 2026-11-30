//! `L-SHADOW`: a name bound where a local of the same definition already
//! has it. The locals are the parameters, pattern variables and `let`s in
//! scope; the names of top-level and imported definitions are not locals
//! (`W-LAMBDA-SHADOW` asks about those). A `rewrite … at h then` binds
//! nothing: it keeps `h`'s name for the rewritten fact by design, and the
//! syntax tree has no new binder there. A `match` alternative whose pattern
//! binds the name of the variable it matches (`match k with | Succ k`) does
//! not count: see `head_variable`.

use stitchwort_syntax::ast::{Clause, Decl, Expr, MatchKind, Name, Pattern};
use stitchwort_syntax::{Diagnostic, Span};

use crate::lint::SHADOW;
use crate::scope::Resolved;
use crate::{Elaborator, Global};

/// One name in scope, and the scope it extends.
struct Binding {
    name: String,
    kind: &'static str,
    span: Span,
    outer: Option<usize>,
}

/// The bindings made so far, as a tree: a scope is the index of its newest
/// binding, and each binding knows the scope it was made in.
#[derive(Default)]
struct Scopes {
    all: Vec<Binding>,
}

type Scope = Option<usize>;

impl Scopes {
    fn find(&self, mut scope: Scope, name: &str) -> Option<&Binding> {
        while let Some(i) = scope {
            let b = &self.all[i];
            if b.name == name {
                return Some(b);
            }
            scope = b.outer;
        }
        None
    }

    fn push(&mut self, scope: Scope, name: &Name, kind: &'static str) -> Scope {
        self.all.push(Binding {
            name: name.text.clone(),
            kind,
            span: name.span,
            outer: scope,
        });
        Some(self.all.len() - 1)
    }
}

/// What is left to look at.
enum Work<'a> {
    Expr(&'a Expr, Scope),
    /// A local definition's equation, with its parameters to bind.
    Equation(&'a Decl, Scope),
}

impl Elaborator {
    /// Whether `name`, in a pattern, is a constructor and not a variable.
    fn pattern_names_ctor(&self, name: &str) -> bool {
        matches!(
            self.resolve(name),
            Resolved::Found { global: Global::Ctor(..), rest, .. } if rest.is_empty()
        )
    }

    /// The variables a pattern binds, once each (the alternatives of an
    /// or-pattern bind the same names).
    fn pattern_binders<'a>(&self, pattern: &'a Pattern, out: &mut Vec<&'a Name>) {
        let mut stack = vec![pattern];
        while let Some(p) = stack.pop() {
            match p {
                Pattern::Var(n) => {
                    if !self.pattern_names_ctor(&n.text) && !out.iter().any(|o| o.text == n.text) {
                        out.push(n);
                    }
                }
                Pattern::Ctor(_, args, _) => stack.extend(args.iter().rev()),
                Pattern::Tuple(a, b, _) | Pattern::Cons(a, b, _) => stack.extend([&**b, &**a]),
                Pattern::Named(_, p, _) => stack.push(p),
                Pattern::Prefix { rest, .. } => stack.push(rest),
                Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
                    stack.extend(fields.iter().rev().map(|(_, p)| p));
                }
                Pattern::Or(alts, _) => stack.extend(alts.first()),
                _ => {}
            }
        }
    }

    /// The `L-SHADOW` hints of the equations of one definition.
    pub(crate) fn shadowing(&self, equations: &[Decl]) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        let mut scopes = Scopes::default();
        let work: Vec<Work> = equations.iter().map(|e| Work::Equation(e, None)).collect();
        self.shadow_walk(work, &mut scopes, &mut found);
        found
    }

    /// The `L-SHADOW` hints of a test's expression.
    pub(crate) fn shadowing_expr(&self, expr: &Expr) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        let mut scopes = Scopes::default();
        self.shadow_walk(vec![Work::Expr(expr, None)], &mut scopes, &mut found);
        found
    }

    /// Binds `names` in `scope`, reporting each that hides a local.
    fn bind(
        &self,
        scopes: &mut Scopes,
        scope: Scope,
        names: &[&Name],
        kind: &'static str,
        found: &mut Vec<Diagnostic>,
    ) -> Scope {
        let names: Vec<(&Name, bool)> = names.iter().map(|n| (*n, false)).collect();
        self.bind_exempt(scopes, scope, &names, kind, found)
    }

    /// `bind`, where a name flagged `true` is not reported: an alternative
    /// of a `match` rebinding the name of the variable it matches.
    fn bind_exempt(
        &self,
        scopes: &mut Scopes,
        mut scope: Scope,
        names: &[(&Name, bool)],
        kind: &'static str,
        found: &mut Vec<Diagnostic>,
    ) -> Scope {
        for (name, exempt) in names {
            if name.text == "_" || name.text.starts_with('%') {
                continue;
            }
            if let Some(outer) = scopes.find(scope, &name.text).filter(|_| !exempt) {
                found.push(shadow_diagnostic(name, kind, outer));
            }
            scope = scopes.push(scope, name, kind);
        }
        scope
    }

    fn bind_pattern<'a>(
        &self,
        scopes: &mut Scopes,
        scope: Scope,
        patterns: impl IntoIterator<Item = &'a Pattern>,
        kind: &'static str,
        found: &mut Vec<Diagnostic>,
    ) -> Scope {
        let mut names = Vec::new();
        for p in patterns {
            self.pattern_binders(p, &mut names);
        }
        self.bind(scopes, scope, &names, kind, found)
    }

    fn shadow_walk<'a>(
        &self,
        mut work: Vec<Work<'a>>,
        scopes: &mut Scopes,
        found: &mut Vec<Diagnostic>,
    ) {
        work.reverse();
        // One buffer for every item: a fresh one each time would allocate
        // for every expression node walked.
        let mut children: Vec<Work<'a>> = Vec::new();
        let mut subs: Vec<&'a Expr> = Vec::new();
        while let Some(item) = work.pop() {
            // Children are pushed last first, so they are taken in order.
            match item {
                Work::Equation(
                    Decl::Equation {
                        patterns,
                        guard,
                        rhs,
                        arm,
                        ..
                    },
                    scope,
                ) => {
                    let mut scope = scope;
                    for (i, p) in patterns.iter().enumerate() {
                        let kind = if arm.is_none_or(|k| i < k) {
                            "parameter"
                        } else {
                            "pattern"
                        };
                        scope = self.bind_pattern(scopes, scope, [p], kind, found);
                    }
                    if let Some(g) = guard {
                        let names: Vec<&Name> = g.binder.iter().collect();
                        let inner = self.bind(scopes, scope, &names, "pattern", found);
                        children.push(Work::Expr(&g.cond, scope));
                        scope = inner;
                    }
                    children.extend(rhs.iter().map(|e| Work::Expr(e, scope)));
                }
                Work::Equation(..) => {}
                Work::Expr(expr, scope) => {
                    self.shadow_expr_children(expr, scope, scopes, found, &mut children, &mut subs);
                }
            }
            work.extend(children.drain(..).rev());
        }
    }

    fn shadow_expr_children<'a>(
        &self,
        expr: &'a Expr,
        scope: Scope,
        scopes: &mut Scopes,
        found: &mut Vec<Diagnostic>,
        out: &mut Vec<Work<'a>>,
        subs: &mut Vec<&'a Expr>,
    ) {
        match expr {
            Expr::Lam(names, body, _) => {
                // A lambda `L-METHOD-SECTION` rewrites loses its binder, so
                // hiding a local with it is moot.
                let section = crate::lint::method_section_of(expr).is_some();
                let names: Vec<(&Name, bool)> = names.iter().map(|n| (n, section)).collect();
                let inner = self.bind_exempt(scopes, scope, &names, "lambda", found);
                out.push(Work::Expr(body, inner));
            }
            Expr::TypedLam(name, _, ty, body, _) => {
                out.push(Work::Expr(ty, scope));
                let inner = self.bind(scopes, scope, &[name], "lambda", found);
                out.push(Work::Expr(body, inner));
            }
            Expr::Let {
                name,
                ty,
                value,
                body,
                ..
            } => {
                out.extend(ty.iter().map(|t| Work::Expr(t, scope)));
                out.push(Work::Expr(value, scope));
                let inner = self.bind(scopes, scope, &[name], "`let`", found);
                out.push(Work::Expr(body, inner));
            }
            Expr::Match {
                scrutinees,
                alts,
                kind,
                ..
            } => {
                out.extend(scrutinees.iter().map(|s| Work::Expr(&s.expr, scope)));
                let named: Vec<&Name> = scrutinees.iter().filter_map(|s| s.name.as_ref()).collect();
                let scope = self.bind(scopes, scope, &named, "match arm", found);
                let what = match kind {
                    MatchKind::Let => "`let`",
                    MatchKind::Lambda => "lambda",
                    MatchKind::Generator => "comprehension",
                    _ => "match arm",
                };
                let matched: Vec<Option<&str>> =
                    scrutinees.iter().map(|s| head_variable(&s.expr)).collect();
                for alt in alts {
                    let mut names: Vec<(&Name, bool)> = Vec::new();
                    for (i, p) in alt.patterns.iter().enumerate() {
                        let mut own = Vec::new();
                        self.pattern_binders(p, &mut own);
                        for n in own {
                            if !names.iter().any(|(o, _)| o.text == n.text) {
                                let same = matched.get(i).copied().flatten() == Some(&n.text);
                                names.push((n, same));
                            }
                        }
                    }
                    let mut inner = self.bind_exempt(scopes, scope, &names, what, found);
                    if let Some(g) = &alt.guard {
                        out.push(Work::Expr(&g.cond, inner));
                        let names: Vec<&Name> = g.binder.iter().collect();
                        inner = self.bind(scopes, inner, &names, what, found);
                    }
                    out.extend(alt.body.iter().map(|b| Work::Expr(b, inner)));
                }
            }
            Expr::Handle { body, clauses, .. } => {
                out.push(Work::Expr(body, scope));
                self.shadow_clauses(clauses, scope, scopes, found, out);
            }
            Expr::Reify { thunk, clauses, .. } => {
                out.push(Work::Expr(thunk, scope));
                self.shadow_clauses(clauses, scope, scopes, found, out);
            }
            Expr::Induct { call, alts, .. } => {
                out.push(Work::Expr(call, scope));
                for alt in alts {
                    let names: Vec<&Name> = alt.binders.iter().collect();
                    let inner = self.bind(scopes, scope, &names, "match arm", found);
                    out.push(Work::Expr(&alt.body, inner));
                }
            }
            Expr::LocalDefs { defs, body, .. } => {
                for def in defs {
                    out.extend(def.equations.iter().map(|e| Work::Equation(e, scope)));
                }
                out.push(Work::Expr(body, scope));
            }
            _ => {
                subs.clear();
                crate::proof_chain::sub_expressions(expr, subs);
                out.extend(subs.drain(..).map(|e| Work::Expr(e, scope)));
            }
        }
    }

    fn shadow_clauses<'a>(
        &self,
        clauses: &'a [Clause],
        scope: Scope,
        scopes: &mut Scopes,
        found: &mut Vec<Diagnostic>,
        out: &mut Vec<Work<'a>>,
    ) {
        for clause in clauses {
            match clause {
                Clause::Return { var, body } => {
                    let inner = self.bind(scopes, scope, &[var], "handler clause", found);
                    out.push(Work::Expr(body, inner));
                }
                Clause::Op { arg, k, body, .. } => {
                    let inner = self.bind_pattern(scopes, scope, [arg], "handler clause", found);
                    let inner = self.bind(scopes, inner, &[k], "handler clause", found);
                    out.push(Work::Expr(body, inner));
                }
            }
        }
    }
}

/// The variable a scrutinee is: itself (`k`), or the receiver or function a
/// call starts from (`seen.insertNew x`, `f a b`, `(seen.insert x)`). An arm
/// binding that name, as in `| Some seen`, replaces the variable by its
/// successor on purpose and is not a shadow.
fn head_variable(mut expr: &Expr) -> Option<&str> {
    loop {
        expr = match expr {
            Expr::Var(n) => return Some(&n.text),
            Expr::App(f, _) => f,
            Expr::Bracketed(e, _) | Expr::Field(e, ..) => e,
            _ => return None,
        };
    }
}

fn shadow_diagnostic(name: &Name, kind: &'static str, outer: &Binding) -> Diagnostic {
    let n = &name.text;
    Diagnostic::hint(
        SHADOW,
        format!(
            "`{n}` hides the `{n}` bound by the enclosing {} (see the second label); give it its own name",
            outer.kind
        ),
    )
    .with_label(name.span, format!("this {kind} binds `{n}` again"))
    .with_label(outer.span, format!("the `{n}` it hides"))
    .with_note(
        "two things with one name in one scope read as one; renaming the inner (or the outer) \
         one is the author's choice, so there is no quick fix (docs/syntax.md, \"Lints\")",
    )
}
