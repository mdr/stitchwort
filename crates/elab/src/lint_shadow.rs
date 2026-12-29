//! `L-SHADOW`: a name bound where a local of the same definition already
//! has it. The locals are the parameters, pattern variables and `let`s in
//! scope; the names of top-level and imported definitions are not locals
//! (`W-LAMBDA-SHADOW` asks about those). A `rewrite … at h then` binds
//! nothing: it keeps `h`'s name for the rewritten fact by design, and the
//! syntax tree has no new binder there. A `match` alternative whose pattern
//! binds a name that what it matches uses (`match k with | Succ k`, `match
//! parse rest with | (x, rest)`) does not count: see `uses`. Nor does a
//! parameter of a function given to a call whose receiver or earlier argument
//! uses the name (`(checked host).flatMap (host => …)`, which `let host <-
//! checked host` is): see `Given`. In a theorem's proof a lambda parameter
//! does not count either: it restates a program's function or a statement's
//! variables, named as those are (D3815). A `let` and a pattern binder in a
//! proof still do, and so does a lambda in a program, `Spec` definition or
//! test; a local `def`'s body is a program body too. A `match induct` case
//! binder named as a variable the call is passed does not count: see
//! `call_variables`.

use stitchwort_core::collections::HashMap;
use stitchwort_syntax::ast::{
    Clause, Decl, Expr, FOR_FILTER_MAP, FOR_FLAT_MAP, FOR_MAP, MatchKind, Name, Pattern,
};
use stitchwort_syntax::{Diagnostic, Span};

use crate::lint::SHADOW;
use crate::module::{Ref, free_names_of};
use crate::scope::Resolved;
use crate::{Elaborator, Global};

/// One name in scope, and the scope it extends.
struct Binding {
    /// Only for `find_walk`, the lookup the name index replaced.
    #[cfg(test)]
    name: String,
    kind: &'static str,
    span: Span,
    outer: Option<usize>,
    /// Number of bindings in the chain up to and including this one.
    depth: usize,
    /// A skip pointer to an ancestor (skew-binary jump pointers), so the
    /// ancestor at a given depth is found in O(log n) steps.
    jump: Option<usize>,
}

/// The bindings made so far, as a tree: a scope is the index of its newest
/// binding, and each binding knows the scope it was made in.
#[derive(Default)]
struct Scopes {
    all: Vec<Binding>,
    /// For each name, the indices of the bindings of it, oldest first. The
    /// bindings of a name that are in scope form a chain, so the newest
    /// such index is the nearest.
    by_name: HashMap<String, Vec<usize>>,
}

type Scope = Option<usize>;

impl Scopes {
    fn depth(&self, scope: Scope) -> usize {
        scope.map_or(0, |i| self.all[i].depth)
    }

    /// The ancestor-or-self of `i` that has depth `depth` (at most `i`'s).
    fn ancestor_at(&self, mut i: usize, depth: usize) -> usize {
        loop {
            let b = &self.all[i];
            if b.depth == depth {
                return i;
            }
            i = match b.jump {
                Some(j) if self.all[j].depth >= depth => j,
                _ => b.outer.expect("depth is at least 1"),
            };
        }
    }

    /// The nearest binding of `name` in `scope` or its enclosing scopes.
    fn find(&self, scope: Scope, name: &str) -> Option<&Binding> {
        let s = scope?;
        let candidates = self.by_name.get(name)?;
        let sd = self.all[s].depth;
        let &c = candidates.iter().rev().find(|&&c| {
            let d = self.all[c].depth;
            d <= sd && self.ancestor_at(s, d) == c
        })?;
        Some(&self.all[c])
    }

    /// `find` by walking the enclosing scopes one at a time.
    #[cfg(test)]
    fn find_walk(&self, mut scope: Scope, name: &str) -> Option<&Binding> {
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
        let index = self.all.len();
        let depth = self.depth(scope) + 1;
        // `None` stands for the empty scope, at depth 0.
        let jump = scope.and_then(|p| {
            let pb = &self.all[p];
            let Some(j) = pb.jump else { return Some(p) };
            let jd = self.all[j].depth;
            let jj = self.depth(self.all[j].jump);
            if pb.depth - jd == jd - jj {
                self.all[j].jump
            } else {
                Some(p)
            }
        });
        self.all.push(Binding {
            #[cfg(test)]
            name: name.text.clone(),
            kind,
            span: name.span,
            outer: scope,
            depth,
            jump,
        });
        self.by_name
            .entry(name.text.clone())
            .or_default()
            .push(index);
        Some(index)
    }
}

/// What is left to look at.
enum Work<'a> {
    /// An expression, its scope, and whether it is in a theorem's proof.
    Expr(&'a Expr, Scope, bool),
    /// An argument of a call, as `Expr`, with what the call has before it.
    Argument(&'a Expr, Given<'a>, Scope, bool),
    /// A local definition's equation, with its parameters to bind and
    /// whether it is in a theorem's proof.
    Equation(&'a Decl, Scope, bool),
}

/// What a call is given before one of its arguments: `call` is the call as
/// far as that argument, `piped` what a `|>` feeds it. A function there that
/// calls its parameter by a name used in these (`note.map (note => …)`,
/// `(checked host).flatMap (host => …)`, `rows.foldLeft total (total row =>
/// …)`) is handed what the call made of that value, on purpose.
#[derive(Clone, Copy)]
struct Given<'a> {
    call: &'a Expr,
    piped: Option<&'a Expr>,
}

impl Given<'_> {
    fn mentions(&self, name: &str) -> bool {
        if self.piped.is_some_and(|x| uses(x, name)) {
            return true;
        }
        let mut call = self.call;
        loop {
            call = match call {
                Expr::App(_, arg) if uses(arg, name) => return true,
                Expr::App(f, _) => f,
                Expr::Bracketed(e, _) => e,
                // A comprehension's variable is bound by the `for`, not by a
                // function the author gave to a call.
                Expr::Field(_, method, _)
                    if [FOR_MAP, FOR_FLAT_MAP, FOR_FILTER_MAP].contains(&method.text.as_str()) =>
                {
                    return false;
                }
                Expr::Field(receiver, ..) => return uses(receiver, name),
                // `note.map`; a name with no dot is the function called.
                Expr::Var(n) => {
                    return n
                        .text
                        .split_once('.')
                        .is_some_and(|(first, _)| first == name);
                }
                _ => return false,
            };
        }
    }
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

    /// The `L-SHADOW` hints of the equations of one definition, whose body
    /// is a theorem's proof when `theorem`.
    pub(crate) fn shadowing(&self, equations: &[Decl], theorem: bool) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        let mut scopes = Scopes::default();
        let work: Vec<Work> = (equations.iter())
            .map(|e| Work::Equation(e, None, theorem))
            .collect();
        self.shadow_walk(work, &mut scopes, &mut found);
        found
    }

    /// The `L-SHADOW` hints of a test's expression.
    pub(crate) fn shadowing_expr(&self, expr: &Expr) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        let mut scopes = Scopes::default();
        self.shadow_walk(vec![Work::Expr(expr, None, false)], &mut scopes, &mut found);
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
                    proof,
                ) => {
                    let mut scope = scope;
                    for (i, p) in patterns.iter().enumerate() {
                        let kind = if arm.is_none_or(|k| i < k) {
                            "parameter"
                        } else {
                            "pattern"
                        };
                        if !proof && arm.is_some_and(|k| i >= k) {
                            let local = |name: &str| scopes.find(scope, name).is_some();
                            found.extend(self.constant_patterns(p, &local));
                        }
                        scope = self.bind_pattern(scopes, scope, [p], kind, found);
                    }
                    if let Some(g) = guard {
                        let names: Vec<&Name> = g.binder.iter().collect();
                        let inner = self.bind(scopes, scope, &names, "pattern", found);
                        children.push(Work::Expr(&g.cond, scope, proof));
                        scope = inner;
                    }
                    children.extend(rhs.iter().map(|e| Work::Expr(e, scope, proof)));
                }
                Work::Equation(..) => {}
                Work::Expr(expr, scope, proof) => {
                    self.shadow_expr_children(
                        expr,
                        None,
                        scope,
                        proof,
                        scopes,
                        found,
                        &mut children,
                        &mut subs,
                    );
                }
                Work::Argument(expr, given, scope, proof) => {
                    self.shadow_expr_children(
                        expr,
                        Some(given),
                        scope,
                        proof,
                        scopes,
                        found,
                        &mut children,
                        &mut subs,
                    );
                }
            }
            work.extend(children.drain(..).rev());
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn shadow_expr_children<'a>(
        &self,
        expr: &'a Expr,
        given: Option<Given<'a>>,
        scope: Scope,
        proof: bool,
        scopes: &mut Scopes,
        found: &mut Vec<Diagnostic>,
        out: &mut Vec<Work<'a>>,
        subs: &mut Vec<&'a Expr>,
    ) {
        // The body of a function that is an argument: its further parameters
        // and its patterns are the argument's too.
        let within = |body: &'a Expr, scope: Scope| match given {
            Some(given) => Work::Argument(body, given, scope, proof),
            None => Work::Expr(body, scope, proof),
        };
        let made_of = |scopes: &Scopes, scope: Scope, name: &str| {
            given.is_some_and(|g| scopes.find(scope, name).is_some() && g.mentions(name))
        };
        match expr {
            Expr::Lam(names, body, _) => {
                // A lambda `L-METHOD-SECTION` rewrites loses its binder, so
                // hiding a local with it is moot. In a theorem's proof a
                // lambda parameter restates a program's function or a
                // statement's variables, named as those are (D3815).
                let section = crate::lint::method_section_of(expr).is_some();
                let exempt = section || proof;
                let names: Vec<(&Name, bool)> = (names.iter())
                    .map(|n| (n, exempt || made_of(scopes, scope, &n.text)))
                    .collect();
                let inner = self.bind_exempt(scopes, scope, &names, "lambda", found);
                out.push(within(body, inner));
            }
            Expr::TypedLam(name, _, ty, body, _) => {
                out.push(Work::Expr(ty, scope, proof));
                let exempt = proof || made_of(scopes, scope, &name.text);
                let inner = self.bind_exempt(scopes, scope, &[(name, exempt)], "lambda", found);
                out.push(within(body, inner));
            }
            Expr::App(call, arg) => {
                out.push(Work::Expr(call, scope, proof));
                out.push(argument(call, arg, None, scope, proof));
            }
            Expr::Pipe(piped, right) => {
                out.push(Work::Expr(piped, scope, proof));
                let mut args = Vec::new();
                let mut call = &**right;
                while let Expr::App(f, arg) = call {
                    args.push(argument(f, arg, Some(piped), scope, proof));
                    call = f;
                }
                out.push(Work::Expr(call, scope, proof));
                out.extend(args.into_iter().rev());
            }
            Expr::Let {
                name,
                ty,
                value,
                body,
                ..
            } => {
                out.extend(ty.iter().map(|t| Work::Expr(t, scope, proof)));
                out.push(Work::Expr(value, scope, proof));
                let inner = self.bind(scopes, scope, &[name], "`let`", found);
                out.push(Work::Expr(body, inner, proof));
            }
            Expr::Match {
                scrutinees,
                alts,
                kind,
                ..
            } => {
                out.extend(scrutinees.iter().map(|s| Work::Expr(&s.expr, scope, proof)));
                let named: Vec<&Name> = scrutinees.iter().filter_map(|s| s.name.as_ref()).collect();
                let scope = self.bind(scopes, scope, &named, "match arm", found);
                let what = match kind {
                    MatchKind::Let | MatchKind::LetElse => "`let`",
                    MatchKind::Lambda => "lambda",
                    MatchKind::Generator => "comprehension",
                    _ => "match arm",
                };
                // A lambda written with a pattern binds its parameters as an
                // arm of this `match`, so it is a lambda parameter too.
                let lambda = matches!(kind, MatchKind::Lambda);
                // The patterns of a function's own parameters.
                let parameters = matches!(
                    kind,
                    MatchKind::Lambda
                        | MatchKind::Clause
                        | MatchKind::ClauseSome
                        | MatchKind::ClauseMatches
                );
                for alt in alts {
                    let mut names: Vec<(&Name, bool)> = Vec::new();
                    for (i, p) in alt.patterns.iter().enumerate() {
                        let mut own = Vec::new();
                        self.pattern_binders(p, &mut own);
                        for n in own {
                            if !names.iter().any(|(o, _)| o.text == n.text) {
                                let same = (scopes.find(scope, &n.text).is_some()
                                    && scrutinees.get(i).is_some_and(|s| uses(&s.expr, &n.text)))
                                    || (parameters && made_of(scopes, scope, &n.text));
                                names.push((n, same || (proof && lambda)));
                            }
                        }
                    }
                    if !proof && compares(*kind) {
                        for p in &alt.patterns {
                            let local = |name: &str| scopes.find(scope, name).is_some();
                            found.extend(self.constant_patterns(p, &local));
                        }
                    }
                    let mut inner = self.bind_exempt(scopes, scope, &names, what, found);
                    if let Some(g) = &alt.guard {
                        out.push(Work::Expr(&g.cond, inner, proof));
                        let names: Vec<&Name> = g.binder.iter().collect();
                        inner = self.bind(scopes, inner, &names, what, found);
                    }
                    out.extend(alt.body.iter().map(|b| Work::Expr(b, inner, proof)));
                }
            }
            Expr::Handle { body, clauses, .. } => {
                out.push(Work::Expr(body, scope, proof));
                self.shadow_clauses(clauses, scope, proof, scopes, found, out);
            }
            Expr::Reify { thunk, clauses, .. } => {
                out.push(Work::Expr(thunk, scope, proof));
                self.shadow_clauses(clauses, scope, proof, scopes, found, out);
            }
            Expr::Induct { call, alts, .. } => {
                out.push(Work::Expr(call, scope, proof));
                // A case names the call's arguments as that case has them, so
                // one called as the variable passed is that variable there.
                let passed = call_variables(call);
                for alt in alts {
                    let names: Vec<(&Name, bool)> = alt
                        .binders
                        .iter()
                        .map(|n| (n, passed.contains(&n.text.as_str())))
                        .collect();
                    let inner = self.bind_exempt(scopes, scope, &names, "match arm", found);
                    out.push(Work::Expr(&alt.body, inner, proof));
                }
            }
            Expr::LocalDefs { defs, body, .. } => {
                for def in defs {
                    // A local theorem's body is a proof; a local `def`'s is a
                    // program body, even when it is written in a proof.
                    let local_proof =
                        matches!(def.signature, Decl::Signature { theorem: true, .. });
                    out.extend(
                        def.equations
                            .iter()
                            .map(|e| Work::Equation(e, scope, local_proof)),
                    );
                }
                out.push(Work::Expr(body, scope, proof));
            }
            _ => {
                subs.clear();
                crate::proof_chain::sub_expressions(expr, subs);
                out.extend(subs.drain(..).map(|e| Work::Expr(e, scope, proof)));
            }
        }
    }

    fn shadow_clauses<'a>(
        &self,
        clauses: &'a [Clause],
        scope: Scope,
        proof: bool,
        scopes: &mut Scopes,
        found: &mut Vec<Diagnostic>,
        out: &mut Vec<Work<'a>>,
    ) {
        for clause in clauses {
            match clause {
                Clause::Return { var, body } => {
                    let inner = self.bind(scopes, scope, &[var], "handler clause", found);
                    out.push(Work::Expr(body, inner, proof));
                }
                Clause::Op { arg, k, body, .. } => {
                    let inner = self.bind_pattern(scopes, scope, [arg], "handler clause", found);
                    let inner = self.bind(scopes, inner, &[k], "handler clause", found);
                    out.push(Work::Expr(body, inner, proof));
                }
            }
        }
    }
}

/// `arg`, an argument of the call `call` that `piped` is fed to.
fn argument<'a>(
    call: &'a Expr,
    arg: &'a Expr,
    piped: Option<&'a Expr>,
    scope: Scope,
    proof: bool,
) -> Work<'a> {
    let arg = match arg {
        Expr::NamedArg(_, e, ..) => e,
        _ => arg,
    };
    Work::Argument(arg, Given { call, piped }, scope, proof)
}

/// Whether a scrutinee uses the variable `name`: is it (`k`), or a call that
/// takes it (`seen.insertNew x`, `parse rest`). An arm binding that name, as in
/// `| Some seen` or `| (x, rest)`, puts what the call leaves in its place on
/// purpose and is not a shadow. One that only another scrutinee uses is.
fn uses(scrutinee: &Expr, name: &str) -> bool {
    free_names_of(scrutinee).iter().any(|r| {
        let (Ref::Name(n) | Ref::Dot(n, ..)) = r;
        n.text.split('.').next() == Some(name)
    })
}

/// Whether the patterns of a `match` of this kind choose between values, so
/// that a constant's name in one may be meant as that value. A `let`'s or a
/// lambda's names the parts.
fn compares(kind: MatchKind) -> bool {
    matches!(
        kind,
        MatchKind::Match | MatchKind::Clause | MatchKind::ClauseSome | MatchKind::ClauseMatches
    )
}

/// The variables a call is passed whole, its receiver included: `xs` and
/// `n` in `f xs (n)` and in `xs.take n`. A `match induct` case that binds
/// one of these names stands for that argument in the case, as an arm's
/// `| Succ k` does for the `k` it matches, and is not a shadow.
fn call_variables(mut call: &Expr) -> Vec<&str> {
    fn variable(mut expr: &Expr) -> Option<&str> {
        loop {
            expr = match expr {
                Expr::Var(n) => return Some(&n.text),
                Expr::Bracketed(e, _) => e,
                _ => return None,
            };
        }
    }
    let mut out = Vec::new();
    loop {
        call = match call {
            Expr::Bracketed(e, _) => e,
            Expr::App(f, a) => {
                out.extend(variable(a));
                f
            }
            Expr::Field(e, ..) => {
                out.extend(variable(e));
                return out;
            }
            _ => return out,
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

#[cfg(test)]
mod tests {
    use super::*;
    use stitchwort_syntax::FileId;

    /// The name index finds the same binding as walking the enclosing
    /// scopes, in a random tree of scopes with few names (so that names
    /// repeat along chains and across branches).
    #[test]
    fn index_agrees_with_walk() {
        let mut state: u64 = 0x2545_F491_4F6C_DD1D;
        let mut next = move |n: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % n as u64) as usize
        };
        let mut scopes = Scopes::default();
        let mut made: Vec<Scope> = vec![None];
        for k in 0..600u32 {
            let parent = made[next(made.len())];
            // Mostly extend recent scopes, to get deep chains.
            let parent = if next(3) == 0 {
                *made.last().unwrap()
            } else {
                parent
            };
            let name = Name {
                text: format!("n{}", next(12)),
                span: Span::new(FileId::SCRATCH, k, k + 1),
            };
            made.push(scopes.push(parent, &name, "let"));
        }
        for _ in 0..5000 {
            let scope = made[next(made.len())];
            let name = format!("n{}", next(14));
            let fast = scopes.find(scope, &name).map(|b| b.span.start);
            let slow = scopes.find_walk(scope, &name).map(|b| b.span.start);
            assert_eq!(fast, slow, "scope {scope:?}, name {name}");
        }
    }
}
