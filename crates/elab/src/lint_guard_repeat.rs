//! `L-GUARD-REPEAT`: an arm's guard that begins by comparing two names the
//! arm's own patterns bind, `| (a, b) if a = b => …`, where writing the
//! name twice in the pattern, `| (a, a) => …`, says the same
//! (docs/proposals/equality-patterns.md). The lowering of a repeated name
//! is that guard, with the equation first, so the fix is the same term.
//!
//! Two shapes fire with a fix that is the same function but another term
//! (class proved equal, applied when the lint is named):
//! - a `b` the rest of the guard or the body still uses: the fix writes
//!   `a` for those uses as well. The arm's range then runs to the end of
//!   its body, which the fix reads.
//! - a guard written `b = a`, `b` bound second: the repeat's own guard is
//!   `a = b`, so the equation turns round (equal by symmetry, not
//!   convertible).
//!
//! It stays quiet where the rewrite would not read the same: a guard that
//! is named, one on an arm with repeats of its own, a `==` (a `Bool`
//! test, another term), a name bound outside the arm or inside an
//! or-pattern, a name the pattern binds twice, a field punned (`{ b }`),
//! a constructor named alone, and a use of `b` that writing `a` would
//! capture (an inner binder of `a` round it: a lambda, a `let`, a `match`
//! arm) or that is a punned field.

use stitchwort_syntax::ast::{Alt, BinOp, Decl, Expr, Guard, Module, Name, Pattern};
use stitchwort_syntax::{Diagnostic, Span};

use crate::lint::GUARD_REPEAT;
use crate::module::{Ref, free_names_of, uses_renamable};
use crate::proof_chain::sub_expressions;
use crate::scope::Resolved;
use crate::{Elaborator, Global};

/// The names an arm's patterns write again, compared with the first, in
/// `module`: where the first is and where the later one, in no order.
pub fn repeated_names(module: &Module) -> Vec<(Span, Span)> {
    fn add(guard: Option<&Guard>, found: &mut Vec<(Span, Span)>) {
        found.extend(
            (guard.iter())
                .flat_map(|g| &g.repeats)
                .map(|r| (r.first.span, r.later.span)),
        );
    }
    let mut found = Vec::new();
    let mut stack: Vec<&Expr> = Vec::new();
    for decl in &module.decls {
        match decl {
            Decl::Equation { guard, rhs, .. } => {
                add(guard.as_ref(), &mut found);
                stack.extend(guard.iter().map(|g| &g.cond));
                stack.extend(rhs.iter());
            }
            Decl::Signature { ty, .. } => stack.push(ty),
            Decl::Test { expr, .. } => stack.push(expr),
            _ => {}
        }
    }
    while let Some(expr) = stack.pop() {
        match expr {
            Expr::Match { alts, .. } => {
                for alt in alts {
                    add(alt.guard.as_ref(), &mut found);
                }
            }
            Expr::LocalDefs { defs, .. } => {
                for decl in defs.iter().flat_map(|def| &def.equations) {
                    if let Decl::Equation { guard, .. } = decl {
                        add(guard.as_ref(), &mut found);
                    }
                }
            }
            _ => {}
        }
        sub_expressions(expr, &mut stack);
    }
    found
}

/// What the lint and its fix need of one arm.
pub struct Shape<'a> {
    /// The name the patterns bind first, which stays.
    pub a: &'a Name,
    /// The name the patterns bind second, whose binder goes.
    pub b: &'a Name,
    /// The guard writes `b = a`, the later name on the left.
    pub reversed: bool,
    /// The conjunct `a = b`.
    pub conjunct: Span,
    /// What follows it (`∧ rest`), if anything.
    pub rest: Option<&'a Expr>,
    /// The guard, from the `if`.
    pub guard: Span,
}

/// One variable an arm's patterns bind, in reading order.
struct Binder<'a> {
    name: &'a Name,
    /// Where the fix can't write another name: a punned record field, or
    /// anything inside an or-pattern.
    fixed: bool,
}

// Depth: the recursion follows the pattern's written nesting, bounded by
// `Lower::node_pattern`'s stack guard; the right spine of a list or tuple,
// whose length has no such bound, is a loop.
fn binders<'a>(mut p: &'a Pattern, in_or: bool, out: &mut Vec<Binder<'a>>) {
    while let Pattern::Tuple(a, b, _) | Pattern::Cons(a, b, _) = p {
        binders(a, in_or, out);
        p = b;
    }
    match p {
        Pattern::Var(name) => out.push(Binder { name, fixed: in_or }),
        Pattern::TextRest(name) => out.push(Binder { name, fixed: true }),
        Pattern::Ctor(_, args, _) => args.iter().for_each(|p| binders(p, in_or, out)),
        Pattern::Named(_, p, _) => binders(p, in_or, out),
        Pattern::Prefix { rest, .. } => binders(rest, in_or, out),
        Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
            for (field, p) in fields {
                match p {
                    Pattern::Var(name) => out.push(Binder {
                        name,
                        fixed: in_or || field.span == name.span,
                    }),
                    p => binders(p, in_or, out),
                }
            }
        }
        Pattern::Or(alternatives, _) => alternatives.iter().for_each(|p| binders(p, true, out)),
        _ => {}
    }
}

/// Every variable `patterns` bind, in reading order.
pub(crate) fn names_bound(patterns: &[Pattern]) -> Vec<&Name> {
    let mut all = Vec::new();
    patterns.iter().for_each(|p| binders(p, false, &mut all));
    all.into_iter().map(|binder| binder.name).collect()
}

/// Every variable `patterns` bind, and the positions of `a` and `b` among
/// them, each bound exactly once.
fn two_binders<'a>(
    patterns: &'a [Pattern],
    a: &Name,
    b: &Name,
) -> Option<(Vec<Binder<'a>>, usize, usize)> {
    let mut all = Vec::new();
    patterns.iter().for_each(|p| binders(p, false, &mut all));
    let position = |n: &Name| {
        let mut at = all
            .iter()
            .enumerate()
            .filter(|(_, x)| x.name.text == n.text);
        let first = at.next()?.0;
        at.next().is_none().then_some(first)
    };
    let (i, j) = (position(a)?, position(b)?);
    Some((all, i, j))
}

/// Whether `e` writes `{ name }` for a record field punned on `name`: its
/// uses can't be renamed, since the field's name would change with them.
fn puns(e: &Expr, name: &str) -> bool {
    let mut stack = vec![e];
    let mut subs = Vec::new();
    while let Some(expr) = stack.pop() {
        if let Expr::Record { fields, .. } | Expr::CtorFields { fields, .. } = expr
            && fields.iter().any(|(field, value)| {
                matches!(value, Expr::Var(v) if v.text == name && v.span == field.span)
            })
        {
            return true;
        }
        subs.clear();
        sub_expressions(expr, &mut subs);
        stack.append(&mut subs);
    }
    false
}

/// The uses of `b` in `exprs` that writing `a` for them (`b`'s binder
/// becoming `a`) renames, or `None` if one can't be renamed: a binder of
/// `a` round it would capture it, or it is a punned field.
pub fn renamed_uses<'a>(exprs: &[&'a Expr], b: &str, a: &str) -> Option<Vec<&'a Name>> {
    let mut uses = Vec::new();
    for e in exprs {
        if puns(e, b) {
            return None;
        }
        uses.extend(uses_renamable(e, b, a)?);
    }
    Some(uses)
}

/// For an arm with no guard whose body is `if x == y then A else B`, `x`
/// and `y` variables its own patterns bind: the two names in the order they
/// are bound, with `A`. The later one must be writable as the earlier (not
/// in an or-pattern, not a punned field).
fn body_names<'a, 'b>(
    patterns: &'a [Pattern],
    guard: Option<&Guard>,
    body: Option<&'b Expr>,
    is_ctor: &dyn Fn(&str) -> bool,
) -> Option<(&'a Name, &'a Name, &'b Expr)> {
    let Expr::If {
        binder: None,
        cond,
        then,
        ..
    } = body?
    else {
        return None;
    };
    let Expr::Binary(BinOp::EqEq, l, r, _) = &**cond else {
        return None;
    };
    let (Expr::Var(x), Expr::Var(y)) = (&**l, &**r) else {
        return None;
    };
    if guard.is_some() || x.text == y.text || is_ctor(&x.text) || is_ctor(&y.text) {
        return None;
    }
    let (all, i, j) = two_binders(patterns, x, y)?;
    let (i, j) = (i.min(j), i.max(j));
    (!all[j].fixed).then_some((all[i].name, all[j].name, &**then))
}

/// The arm's guard when it begins with `a = b` for names the arm's own
/// `patterns` bind, `a` first and each once, and `b` can be written `a`.
/// `is_ctor` says which names are constructors, not variables. The use of
/// `b` after the fix is the caller's to check.
pub fn shape<'a>(
    patterns: &'a [Pattern],
    guard: Option<&'a Guard>,
    is_ctor: &dyn Fn(&str) -> bool,
) -> Option<Shape<'a>> {
    let guard = guard?;
    if guard.binder.is_some() || !guard.repeats.is_empty() {
        return None;
    }
    let (eq, rest) = match &guard.cond {
        Expr::Binary(BinOp::And, l, r, _) => (&**l, Some(&**r)),
        e => (e, None),
    };
    let Expr::Binary(BinOp::Eq, l, r, _) = eq else {
        return None;
    };
    let (Expr::Var(a), Expr::Var(b)) = (&**l, &**r) else {
        return None;
    };
    if a.text == b.text || is_ctor(&a.text) || is_ctor(&b.text) {
        return None;
    }
    let (all, i, j) = two_binders(patterns, a, b)?;
    let (i, j) = (i.min(j), i.max(j));
    (!all[j].fixed).then_some(Shape {
        reversed: a.text == all[j].name.text,
        a: all[i].name,
        b: all[j].name,
        conjunct: Span {
            end: b.span.end,
            ..a.span
        },
        rest,
        guard: guard.span,
    })
}

impl Elaborator {
    fn is_ctor_name(&self, name: &str) -> bool {
        matches!(
            self.resolve(name),
            Resolved::Found { global: Global::Ctor(..), rest, .. } if rest.is_empty()
        )
    }

    /// The `L-GUARD-REPEAT` hints of the equations of one definition.
    ///
    /// Depth: one round for each local definition inside another, as deep as the
    /// parser let them nest; expressions are walked in a loop.
    pub(crate) fn guard_repeats(&self, equations: &[Decl]) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        let mut exprs: Vec<&Expr> = Vec::new();
        for eq in equations {
            let Decl::Equation {
                patterns,
                guard,
                rhs,
                arm,
                span,
                ..
            } = eq
            else {
                continue;
            };
            if let Some(k) = arm {
                let own = patterns.get(*k..).unwrap_or(&[]);
                self.guard_repeat_in(own, guard.as_ref(), rhs.as_ref(), *span, &mut found);
            }
            exprs.extend(guard.iter().map(|g| &g.cond));
            exprs.extend(rhs.iter());
        }
        self.guard_repeats_in_exprs(exprs, &mut found);
        found
    }

    /// The `L-GUARD-REPEAT` hints of a test's expression.
    pub(crate) fn guard_repeats_expr(&self, expr: &Expr) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        self.guard_repeats_in_exprs(vec![expr], &mut found);
        found
    }

    fn guard_repeats_in_exprs(&self, exprs: Vec<&Expr>, found: &mut Vec<Diagnostic>) {
        let mut stack = exprs;
        let mut subs: Vec<&Expr> = Vec::new();
        while let Some(expr) = stack.pop() {
            match expr {
                Expr::Match { alts, .. } => {
                    for Alt {
                        patterns,
                        guard,
                        body,
                        span,
                    } in alts
                    {
                        self.guard_repeat_in(patterns, guard.as_ref(), body.as_ref(), *span, found);
                    }
                }
                Expr::LocalDefs { defs, .. } => {
                    for def in defs {
                        found.extend(self.guard_repeats(&def.equations));
                    }
                }
                _ => {}
            }
            subs.clear();
            sub_expressions(expr, &mut subs);
            stack.extend(subs.drain(..).rev());
        }
    }

    fn guard_repeat_in(
        &self,
        patterns: &[Pattern],
        guard: Option<&Guard>,
        body: Option<&Expr>,
        arm: Span,
        found: &mut Vec<Diagnostic>,
    ) {
        let Some(shape) = shape(patterns, guard, &|n| self.is_ctor_name(n)) else {
            self.body_repeat_in(patterns, guard, body, arm, found);
            return;
        };
        let (a, b) = (&shape.a.text, &shape.b.text);
        let still: Vec<&Expr> = shape.rest.into_iter().chain(body).collect();
        let Some(uses) = renamed_uses(&still, b, a) else {
            return;
        };
        // The fix reads the arm from its `|` to the end of its guard, or to
        // the end of its body when it renames `b` there.
        let span = if uses.is_empty() {
            Span {
                end: shape.guard.end,
                ..arm
            }
        } else {
            arm
        };
        let note = if !uses.is_empty() {
            format!(
                "a name written twice in an arm's patterns means \"these parts are equal\" \
                 (docs/guide/03-data.md, \"A name written twice\"): write `{a}` in place of `{b}` \
                 in the pattern and where the arm uses `{b}`, and leave the comparison out of \
                 the guard. The arm then uses `{a}` where it used `{b}`: the same function, \
                 but not the same term, so the quick fix is for you to check, and \
                 `lint --fix=guard-repeat` applies it"
            )
        } else if shape.reversed {
            format!(
                "a name written twice in an arm's patterns means \"these parts are equal\" \
                 (docs/guide/03-data.md, \"A name written twice\"): write `{a}` in place of `{b}` \
                 in the pattern and leave `{b} = {a}` out of the guard. The comparison is \
                 `{a} = {b}` turned round, so the same function but not the same term: the \
                 quick fix is for you to check, and `lint --fix=guard-repeat` applies it"
            )
        } else {
            format!(
                "a name written twice in an arm's patterns means \"these parts are equal\" \
                 (docs/guide/03-data.md, \"A name written twice\"): write `{a}` in place of `{b}` \
                 in the pattern and leave `{a} = {b}` out of the guard; the quick fix does it, \
                 and the term is the same"
            )
        };
        found.push(
            Diagnostic::hint(
                GUARD_REPEAT,
                "a guard that compares two names the patterns bind",
            )
            .with_label(span, format!("`{b}` is compared with `{a}` in the guard"))
            .with_note(note),
        );
    }

    /// The hint for an arm whose body is `if a == b then A else B`: an arm
    /// `| (a, a) => A` before the general one says the same, though not as
    /// the same term (`==` is a `Bool` test; the repeated name is the type's
    /// `=`), so there is no fix.
    fn body_repeat_in(
        &self,
        patterns: &[Pattern],
        guard: Option<&Guard>,
        body: Option<&Expr>,
        arm: Span,
        found: &mut Vec<Diagnostic>,
    ) {
        let Some((a, b, then)) = body_names(patterns, guard, body, &|n| self.is_ctor_name(n))
        else {
            return;
        };
        let second = b.text.as_str();
        let uses_second = free_names_of(then).iter().any(|r| {
            let (Ref::Name(n) | Ref::Dot(n, ..)) = r;
            n.text.split('.').next() == Some(second)
        });
        if uses_second {
            return;
        }
        let Some(Expr::If { cond, .. }) = body else {
            return;
        };
        let span = Span {
            end: cond.span().end,
            ..arm
        };
        let (a, b) = (&a.text, &b.text);
        found.push(
            Diagnostic::hint(
                GUARD_REPEAT,
                "a body that tests two names the patterns bind for equality",
            )
            .with_label(span, format!("`{a} == {b}` is tested in the body"))
            .with_note(format!(
                "a name written twice in an arm's patterns means \"these parts are equal\" \
                 (docs/guide/03-data.md, \"A name written twice\"): an arm `| (…{a}…{a}…) => …` \
                 before this one, with the `then` branch as its body, handles the equal case \
                 and this arm keeps the `else` branch. It is not offered as a fix: `==` is a \
                 `Bool` test and the repeated name is the type's `=`, so the term changes"
            )),
        );
    }
}
