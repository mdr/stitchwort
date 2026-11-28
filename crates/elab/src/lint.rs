//! Lints (docs/proposals/lint.md): style suggestions the checker makes about
//! a declaration once it checks, each with a kebab-case name
//! (`match-some`), a code (`L-MATCH-SOME`) and a default level, which a
//! project's `stitchwort.yaml` can change (`lint: levels:`) and
//! `@[allow "match-some"]` silences on one declaration.
//!
//! A lint is found in the declaration's written syntax, with the names in
//! it resolved as the checker resolves them, so a user's own `Some` or
//! `False` never looks like `Option.Some` or `Bool.False`. Its diagnostic
//! has its default level's severity and is cached with the namespace's
//! warnings; the project's levels are applied when it is reported
//! (`stitchwort_driver::lint`), so changing them needs no re-check.
//!
//! The clause-lambda lints' fixes are computed from the file's text when
//! they are asked for (`stitchwort_driver::fixes`), as the other style
//! fixes are.

use stitchwort_core::registry::Builtin;
use stitchwort_syntax::ast::{Expr, MatchKind, Pattern};
use stitchwort_syntax::{Diagnostic, Severity, Span};

use crate::module::{Ref, free_names_of};
use crate::proof_chain::sub_expressions;
use crate::scope::Resolved;
use crate::{Elaborator, Global};

/// What a lint's level makes of it when it is reported.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    /// Fails `check`, as an error does.
    Error,
    /// Shown by `check` and listed in the editor's Problems.
    Warning,
    /// Shown only in the editor, the playground and `stitchwort lint`.
    Hint,
    /// Not reported.
    Off,
}

impl Level {
    pub fn parse(text: &str) -> Option<Level> {
        Some(match text {
            "error" => Level::Error,
            "warning" => Level::Warning,
            "hint" => Level::Hint,
            "off" => Level::Off,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Level::Error => "error",
            Level::Warning => "warning",
            Level::Hint => "hint",
            Level::Off => "off",
        }
    }

    /// The severity a diagnostic at this level is reported with.
    pub fn severity(self) -> Option<Severity> {
        match self {
            Level::Error => Some(Severity::Error),
            Level::Warning => Some(Severity::Warning),
            Level::Hint => Some(Severity::Hint),
            Level::Off => None,
        }
    }
}

/// How far a lint's fix can be trusted (docs/proposals/lint.md §3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FixClass {
    /// Another spelling of the same core term: every hash is kept.
    SameTerm,
    /// Changes only proofs: every statement, and every definition's hash
    /// without proofs, is kept.
    SameStatement,
    /// A new term definitionally equal to the old: each edited
    /// definition's type is kept and its old and new bodies are
    /// convertible, so the hashes of the edited declarations, and of those
    /// mentioning them, may move.
    Convertible,
    /// The same function by a theorem, not by conversion: only no new
    /// diagnostics is promised, so `stitchwort lint --fix` applies it only
    /// when the lint is named (`--fix=NAME`).
    ProvedEqual,
    /// The lint has no fix.
    None,
}

impl FixClass {
    /// The class's name in `stitchwort lint`'s report.
    pub fn name(self) -> &'static str {
        match self {
            FixClass::SameTerm => "same term",
            FixClass::SameStatement => "same statement",
            FixClass::Convertible => "convertible",
            FixClass::ProvedEqual => "proved equal",
            FixClass::None => "none",
        }
    }

    /// Whether `stitchwort lint --fix`, with no lint named, applies the
    /// class's fixes (docs/proposals/lint.md §3.2).
    pub fn fixed_unasked(self) -> bool {
        matches!(
            self,
            FixClass::SameTerm | FixClass::SameStatement | FixClass::Convertible
        )
    }

    /// Whether the editor applies the class's fixes as the edit they are,
    /// without a trial: the class is one each lint's tests vouch for.
    pub fn needs_no_trial(self) -> bool {
        matches!(self, FixClass::SameTerm | FixClass::SameStatement)
    }
}

/// One lint.
#[derive(Debug)]
pub struct Lint {
    /// The name in `stitchwort.yaml` and `@[allow …]`: `match-some`.
    pub name: &'static str,
    /// The diagnostic code: `L-MATCH-SOME`.
    pub code: &'static str,
    pub level: Level,
    pub class: FixClass,
    /// Which code it looks at.
    pub looks: &'static str,
    /// The fix's title, for an editor's code action and `check`'s `try:`.
    pub fix: Option<&'static str>,
    /// One line on what it suggests, for the reference.
    pub doc: &'static str,
}

pub const MATCH_SOME: &str = "L-MATCH-SOME";
pub const MATCH_LAMBDA: &str = "L-MATCH-LAMBDA";
pub const MATCHES: &str = "L-MATCHES";
pub const ALLOW_UNUSED: &str = "L-ALLOW-UNUSED";

/// Every lint.
pub const LINTS: &[Lint] = &[
    Lint {
        name: "match-some",
        code: MATCH_SOME,
        level: Level::Warning,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `match some |`"),
        doc: "a lambda that only matches on its parameters, whose results are `Some e` and \
              whose last alternative is `_ => None`, is `match some | p => e`",
    },
    Lint {
        name: "match-lambda",
        code: MATCH_LAMBDA,
        level: Level::Warning,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `match |`"),
        doc: "a lambda that only matches on its parameters, `x => match x with | p => e`, is \
              `match | p => e`",
    },
    Lint {
        name: "matches",
        code: MATCHES,
        level: Level::Warning,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `matches |`"),
        doc: "a lambda that only matches on its parameters and whose last alternative is \
              `_ => False` is `matches | p => c`, with `=> True` left out",
    },
    Lint {
        name: "allow-unused",
        code: ALLOW_UNUSED,
        level: Level::Hint,
        class: FixClass::None,
        looks: "`@[allow …]` attributes",
        fix: None,
        doc: "an `@[allow \"name\"]` on a declaration where that lint doesn't fire",
    },
];

pub fn by_name(name: &str) -> Option<&'static Lint> {
    LINTS.iter().find(|l| l.name == name)
}

pub fn by_code(code: &str) -> Option<&'static Lint> {
    LINTS.iter().find(|l| l.code == code)
}

/// The lint name nearest `name`, for a message about a misspelt one.
pub fn nearest(name: &str) -> Option<&'static str> {
    LINTS
        .iter()
        .map(|l| (crate::scope::edit_distance(l.name, name), l.name))
        .filter(|(d, _)| *d <= 3)
        .min()
        .map(|(_, n)| n)
}

/// The lint names, quoted and joined, for messages.
pub fn names() -> String {
    let names: Vec<String> = LINTS.iter().map(|l| format!("`{}`", l.name)).collect();
    names.join(", ")
}

/// The attribute that silences lints on a declaration.
pub(crate) const ALLOW: &str = "allow";

/// A lambda that only matches on its parameters, as a clause lambda would
/// write it: which of the three it is.
fn clause_lambda_kind(e: &Elaborator, expr: &Expr) -> Option<&'static str> {
    let Expr::Lam(names, body, _) = expr else {
        return None;
    };
    let Expr::Match {
        scrutinees,
        alts,
        kind: MatchKind::Match,
        ..
    } = &**body
    else {
        return None;
    };
    if names.is_empty() || names.len() != scrutinees.len() || alts.is_empty() {
        return None;
    }
    for (name, scrutinee) in names.iter().zip(scrutinees) {
        let Expr::Var(v) = &scrutinee.expr else {
            return None;
        };
        if scrutinee.name.is_some()
            || v.text != name.text
            || name.text == "_"
            || name.text.starts_with('%')
        {
            return None;
        }
    }
    if (1..names.len()).any(|i| names[..i].iter().any(|n| n.text == names[i].text)) {
        return None;
    }
    // Every parameter is used only as its scrutinee: a clause lambda has no
    // name for it.
    let scrutinee_spans: Vec<Span> = scrutinees.iter().map(|s| s.expr.span()).collect();
    let used_elsewhere = free_names_of(body).iter().any(|r| {
        let (Ref::Name(n) | Ref::Dot(n, ..)) = r;
        let head = n.text.split('.').next().unwrap_or("");
        names.iter().any(|x| x.text == head) && !scrutinee_spans.contains(&n.span)
    });
    if used_elsewhere || alts.iter().any(|a| a.body.is_none()) {
        return None;
    }
    let (last, init) = alts.split_last()?;
    let catch_all = last.guard.is_none()
        && last
            .patterns
            .iter()
            .all(|p| matches!(p, Pattern::Wildcard(_)));
    let is_ctor =
        |expr: &Expr, b: Builtin| matches!(expr, Expr::Var(n) if e.names_builtin_ctor(&n.text, b));
    if catch_all && !init.is_empty() {
        let last_body = last.body.as_ref()?;
        if is_ctor(last_body, Builtin::None)
            && init.iter().all(
                |a| matches!(a.body.as_ref(), Some(Expr::App(f, _)) if is_ctor(f, Builtin::Some)),
            )
        {
            return Some(MATCH_SOME);
        }
        if is_ctor(last_body, Builtin::False) {
            return Some(MATCHES);
        }
    }
    Some(MATCH_LAMBDA)
}

impl Elaborator {
    /// Whether `name`, written here, is the built-in constructor `b`.
    fn names_builtin_ctor(&self, name: &str, b: Builtin) -> bool {
        let Some(want) = self.kernel.env.registry().ctor(b) else {
            return false;
        };
        matches!(
            self.resolve(name),
            Resolved::Found { global: Global::Ctor(d, i), rest, .. }
                if rest.is_empty() && (d, i) == want
        )
    }

    /// The lints of a declaration that checked: `attrs` are its attributes
    /// (for `@[allow …]`), `bodies` the expressions it is made of. Names
    /// are resolved as in the item being elaborated.
    pub(crate) fn lints(
        &self,
        attrs: &[stitchwort_syntax::ast::Attribute],
        bodies: &[&Expr],
    ) -> Vec<Diagnostic> {
        // Programs only: the core's warnings reach every program, and the
        // library's are pinned at none new (`warning_pins.tsv`); the library
        // gets its own levels and its sweep in later stages
        // (docs/proposals/lint.md §7, L2 and L5). `STITCHWORT_LINTS=0`
        // turns them off, to measure what they cost.
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let on =
            *ON.get_or_init(|| stitchwort_core::env_flag::env_flag_or("STITCHWORT_LINTS", true));
        if self.unit.loading_prelude || !self.library_stack_is_empty() || !on {
            return Vec::new();
        }
        let mut found = Vec::new();
        let mut stack: Vec<&Expr> = bodies.to_vec();
        let mut children = Vec::new();
        while let Some(expr) = stack.pop() {
            if let Some(code) = clause_lambda_kind(self, expr) {
                found.push(clause_lambda_diagnostic(code, expr.span()));
            }
            children.clear();
            sub_expressions(expr, &mut children);
            stack.extend(children.iter().copied());
        }
        found.sort_by_key(|d: &Diagnostic| d.labels.first().map_or(0, |l| l.span.start));
        let allows: Vec<(&str, Span)> = (attrs.iter())
            .filter(|a| a.name.text == ALLOW)
            .filter_map(|a| a.arg.as_ref().map(|(name, _)| (name.as_str(), a.span)))
            .collect();
        let fired: Vec<&str> = found.iter().map(|d| d.code).collect();
        let allowed = |code: &str| {
            (allows.iter()).any(|(name, _)| by_name(name).is_some_and(|l| l.code == code))
        };
        let mut out: Vec<Diagnostic> = found.into_iter().filter(|d| !allowed(d.code)).collect();
        for (name, span) in &allows {
            let Some(lint) = by_name(name) else {
                continue;
            };
            if lint.code != ALLOW_UNUSED && !fired.contains(&lint.code) {
                out.push(
                    Diagnostic::hint(
                        ALLOW_UNUSED,
                        format!("`{name}` doesn't fire here, so this allows nothing"),
                    )
                    .with_label(*span, format!("`{name}` finds nothing in this declaration"))
                    .with_note("remove the attribute"),
                );
            }
        }
        out
    }
}

fn clause_lambda_diagnostic(code: &'static str, span: Span) -> Diagnostic {
    let (message, label, note) = match code {
        MATCH_SOME => (
            "this lambda only matches on its parameter: write `match some |`",
            "write `match some | p => e`, without the `Some`s and the last `_ => None`",
            "`match some | p => e` is the lambda `x => match x with | p => Some e | _ => None`, \
             the same term (docs/syntax.md, \"Clause lambdas\"); the quick fix \"Write \
             `match some |`\" does it",
        ),
        MATCHES => (
            "this lambda only matches on its parameter: write `matches |`",
            "write `matches | p`, without the last `_ => False`",
            "`matches | p => c` is the lambda `x => match x with | p => c | _ => False`, and \
             an alternative with no `=> c` gives `True`: the same term (docs/syntax.md, \
             \"Clause lambdas\"); the quick fix \"Write `matches |`\" does it",
        ),
        _ => (
            "this lambda only matches on its parameter: write `match |`",
            "write `match | p => e`, without the parameter and `match … with`",
            "`match | p => e` is the lambda `x => match x with | p => e`, the same term \
             (docs/syntax.md, \"Clause lambdas\"); the quick fix \"Write `match |`\" does it",
        ),
    };
    let lint = by_code(code).expect("a lint");
    let d = match lint.level {
        Level::Hint => Diagnostic::hint(code, message),
        _ => Diagnostic::warning(code, message),
    };
    d.with_label(span, label).with_note(note)
}
