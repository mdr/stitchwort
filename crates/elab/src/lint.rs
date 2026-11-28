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
use stitchwort_syntax::ast::{BinOp, Expr, MatchKind, Pattern};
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

// The style warnings the checker already gave, under their lint codes
// (docs/proposals/lint.md §6). Each is raised where it was before, with its
// default level's severity; `Lint::fix` for these is in `stitchwort_driver::fixes`.
pub const FORALL_ARROW: &str = "L-FORALL-ARROW";
pub const THEOREM_BINDERS: &str = "L-THEOREM-BINDERS";
pub const REWRITE_THEN_COMPUTING: &str = "L-REWRITE-THEN-COMPUTING";
pub const REWRITE_JOIN: &str = "L-REWRITE-JOIN";
pub const REWRITE_UNNEEDED: &str = "L-REWRITE-UNNEEDED";
pub const PROOF_CHAIN: &str = "L-PROOF-CHAIN";
pub const RECEIVER_FIRST: &str = "L-RECEIVER-FIRST";
pub const IMPORT_TWICE: &str = "L-IMPORT-TWICE";
pub const DECREASING_UNUSED: &str = "L-DECREASING-UNUSED";
pub const FACTS_UNUSED: &str = "L-FACTS-UNUSED";
pub const WALK_UNUSED: &str = "L-WALK-UNUSED";
pub const REWRITE_UNUSED: &str = "L-REWRITE-UNUSED";
pub const TO_SET: &str = "L-TO-SET";
pub const OPTION_MAP: &str = "L-OPTION-MAP";
pub const BOOL_COMPARE: &str = "L-BOOL-COMPARE";
pub const IS_EMPTY: &str = "L-IS-EMPTY";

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
        name: "forall-arrow",
        code: FORALL_ARROW,
        level: Level::Warning,
        class: FixClass::SameTerm,
        looks: "statements",
        fix: Some("Write ∀ instead of ->"),
        doc: "a statement's `A -> B` between propositions is written `∀ _: A, B`",
    },
    Lint {
        name: "theorem-binders",
        code: THEOREM_BINDERS,
        level: Level::Warning,
        class: FixClass::SameStatement,
        looks: "theorem statements",
        fix: Some("Move ∀ variables before the colon"),
        doc: "a theorem's leading `∀` variables are binders before the colon",
    },
    Lint {
        name: "rewrite-then-computing",
        code: REWRITE_THEN_COMPUTING,
        level: Level::Warning,
        class: FixClass::SameTerm,
        looks: "proofs",
        fix: Some("Drop `then byComputing`"),
        doc: "`rewrite … then byComputing` closes a goal `rewrite` already closes",
    },
    Lint {
        name: "rewrite-join",
        code: REWRITE_JOIN,
        level: Level::Warning,
        class: FixClass::SameTerm,
        looks: "proofs",
        fix: Some("Join into one `rewrite`"),
        doc: "`rewrite a then rewrite b` is `rewrite a, b`",
    },
    Lint {
        name: "rewrite-unneeded",
        code: REWRITE_UNNEEDED,
        level: Level::Warning,
        class: FixClass::SameStatement,
        looks: "proofs",
        fix: Some("Drop the rewrite"),
        doc: "a `rewrite` step whose guard is already refined does nothing",
    },
    Lint {
        name: "proof-chain",
        code: PROOF_CHAIN,
        level: Level::Hint,
        class: FixClass::None,
        looks: "proofs",
        fix: None,
        doc: "an equality chained by nesting `trans` reads better as a `calc`",
    },
    Lint {
        name: "receiver-first",
        code: RECEIVER_FIRST,
        level: Level::Warning,
        class: FixClass::None,
        looks: "definitions' signatures",
        fix: None,
        doc: "a function meant to be called with `.` has its main value first",
    },
    Lint {
        name: "import-twice",
        code: IMPORT_TWICE,
        level: Level::Warning,
        class: FixClass::None,
        looks: "imports",
        fix: None,
        doc: "a name imported twice",
    },
    Lint {
        name: "decreasing-unused",
        code: DECREASING_UNUSED,
        level: Level::Warning,
        class: FixClass::None,
        looks: "`decreasing` annotations",
        fix: None,
        doc: "a `decreasing` annotation the definition doesn't need",
    },
    Lint {
        name: "facts-unused",
        code: FACTS_UNUSED,
        level: Level::Warning,
        class: FixClass::None,
        looks: "proofs",
        fix: None,
        doc: "an item of `facts` no step uses",
    },
    Lint {
        name: "walk-unused",
        code: WALK_UNUSED,
        level: Level::Warning,
        class: FixClass::None,
        looks: "proofs",
        fix: None,
        doc: "an item of a `walk` no step uses",
    },
    Lint {
        name: "rewrite-unused",
        code: REWRITE_UNUSED,
        level: Level::Warning,
        class: FixClass::None,
        looks: "proofs",
        fix: None,
        doc: "a rule of `rewrite repeatedly` that applies nowhere",
    },
    Lint {
        name: "to-set",
        code: TO_SET,
        level: Level::Warning,
        class: FixClass::Convertible,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `.toSet` or `.toMap`"),
        doc: "`Set.fromList xs` and `Map.fromList xs`, on a list that isn't a literal, are \
              `xs.toSet` and `xs.toMap`, which unfold to them",
    },
    Lint {
        name: "option-map",
        code: OPTION_MAP,
        level: Level::Hint,
        class: FixClass::Convertible,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `.map` or `.flatMap`"),
        doc: "a `match` on an `Option` with `None => None` and `Some x => e` is \
              `.map (x => e')` when `e` is `Some e'`, else `.flatMap (x => e)`",
    },
    Lint {
        name: "bool-compare",
        code: BOOL_COMPARE,
        level: Level::Warning,
        class: FixClass::ProvedEqual,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Drop the comparison with a `Bool` literal"),
        doc: "`b == True` is `b`, `b == False` is `!b`, and `if c then True else False` is `c` \
              (`if c then False else True` is `!c`), on a `Bool`",
    },
    Lint {
        name: "is-empty",
        code: IS_EMPTY,
        level: Level::Warning,
        class: FixClass::ProvedEqual,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `.isEmpty`"),
        doc: "`xs.length == 0`, on a list, is `xs.isEmpty`, which doesn't walk the list",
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

/// The levels the standard library and the core give lints that differ
/// from their defaults, in the form of a project's `lint: levels:`
/// (docs/proposals/lint.md §1.3). The library keeps its conventions: a
/// library file that gives a lint at level `error` doesn't load.
pub const STD_LEVELS: &[(&str, Level)] = &[("receiver-first", Level::Error)];

impl Lint {
    /// This lint's level in the standard library's files.
    pub fn std_level(&self) -> Level {
        STD_LEVELS
            .iter()
            .find(|(name, _)| *name == self.name)
            .map_or(self.level, |(_, level)| *level)
    }

    /// Whether the lint marks code that can be deleted, so the editor fades
    /// it (`DiagnosticTag.Unnecessary`).
    pub fn unnecessary(&self) -> bool {
        matches!(
            self.code,
            REWRITE_UNNEEDED
                | IMPORT_TWICE
                | DECREASING_UNUSED
                | FACTS_UNUSED
                | WALK_UNUSED
                | REWRITE_UNUSED
        )
    }
}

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

/// What the checker found out while elaborating a declaration that a lint
/// reads back (recorded in `goals::Goals`, emptied by [`Elaborator::lints`]).
#[derive(Clone, Default)]
pub(crate) struct LintFacts {
    /// The definition a dot call's field name, written at the span, found
    /// by the type of what is before it.
    dots: stitchwort_core::collections::HashMap<Span, stitchwort_core::DefId>,
    /// The `if` conditions that are `Bool`s, not propositions.
    bool_conditions: stitchwort_core::collections::HashSet<Span>,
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

    fn recording_facts(&self) -> bool {
        !self.unit.loading_prelude && self.library_stack_is_empty()
    }

    /// The field written at `field` found the definition `id`.
    pub(crate) fn note_lint_dot(&self, field: Span, id: stitchwort_core::DefId) {
        if self.recording_facts() {
            self.goals.borrow_mut().lint_facts.dots.insert(field, id);
        }
    }

    /// The `if` condition written at `cond` is a `Bool`.
    pub(crate) fn note_lint_bool_condition(&self, cond: Span) {
        if self.recording_facts() {
            (self.goals.borrow_mut().lint_facts.bool_conditions).insert(cond);
        }
    }

    /// Whether `expr` names the built-in constructor `b`.
    fn is_ctor_expr(&self, expr: &Expr, b: Builtin) -> bool {
        matches!(expr, Expr::Var(n) if self.names_builtin_ctor(&n.text, b))
    }

    /// Whether `name`, written here, is the library's definition `key`
    /// (`Set.fromList`), not a program's own of the same name.
    fn names_library_def(&self, name: &str, key: &str) -> bool {
        let Some((_, Global::Def(want), _)) =
            self.scope.entry(&format!("{}.{key}", crate::scope::STD))
        else {
            return false;
        };
        matches!(
            self.resolve(name),
            Resolved::Found { global: Global::Def(d), rest, .. } if rest.is_empty() && d == want
        )
    }

    /// Whether the field written at `field` found the library's definition
    /// `key` by the type of its receiver.
    fn field_is_library_def(&self, field: Span, key: &str) -> bool {
        let Some((_, Global::Def(want), _)) =
            self.scope.entry(&format!("{}.{key}", crate::scope::STD))
        else {
            return false;
        };
        self.goals.borrow().lint_facts.dots.get(&field) == Some(&want)
    }

    /// `xs.length` or `List.length xs`, with `.length` the library's.
    fn is_list_length(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Field(_, f, _) => {
                f.text == "length" && self.field_is_library_def(f.span, "List.length")
            }
            Expr::Var(n) => match n.text.rsplit_once('.') {
                Some((_, "length")) if self.names_library_def(&n.text, "List.length") => true,
                Some((_, "length")) => {
                    let at = Span {
                        start: n.span.end - "length".len() as u32,
                        ..n.span
                    };
                    self.field_is_library_def(at, "List.length")
                }
                _ => false,
            },
            Expr::App(f, _) => {
                matches!(&**f, Expr::Var(n) if n.text.ends_with("length") && self.names_library_def(&n.text, "List.length"))
            }
            _ => false,
        }
    }

    /// The lints that fire on `expr` itself, not on what it holds.
    fn expression_lints(&self, expr: &Expr) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        match expr {
            Expr::App(f, arg) => {
                if let Expr::Var(n) = &**f
                    && !matches!(**arg, Expr::List(..) | Expr::NamedArg(..))
                    && let Some(what) = self.list_conversion(&n.text)
                {
                    found.push(to_set_diagnostic(what, expr.span()));
                }
            }
            Expr::Pipe(lhs, rhs) => {
                if let Expr::Var(n) = &**rhs
                    && !matches!(**lhs, Expr::List(..))
                    && let Some(what) = self.list_conversion(&n.text)
                {
                    found.push(to_set_diagnostic(what, n.span));
                }
            }
            Expr::Match { .. } => {
                if let Some(flat) = self.option_map_kind(expr) {
                    found.push(option_map_diagnostic(flat, expr.span()));
                }
            }
            Expr::Binary(BinOp::EqEq, l, r) => {
                for (operand, literal) in [(l, r), (r, l)] {
                    let truth = if self.is_ctor_expr(literal, Builtin::True) {
                        Some(true)
                    } else if self.is_ctor_expr(literal, Builtin::False) {
                        Some(false)
                    } else {
                        None
                    };
                    if let Some(truth) = truth
                        && !self.is_ctor_expr(operand, Builtin::True)
                        && !self.is_ctor_expr(operand, Builtin::False)
                    {
                        found.push(bool_compare_diagnostic(truth, false, expr.span()));
                        break;
                    }
                }
                for (length, zero) in [(l, r), (r, l)] {
                    if matches!(&**zero, Expr::Num(n, _) if n.bits() == 0)
                        && self.is_list_length(length)
                    {
                        found.push(is_empty_diagnostic(expr.span()));
                        break;
                    }
                }
            }
            Expr::If {
                binder: None,
                cond,
                then,
                otherwise,
                span,
            } => {
                let literal = |e: &Expr| {
                    if self.is_ctor_expr(e, Builtin::True) {
                        Some(true)
                    } else if self.is_ctor_expr(e, Builtin::False) {
                        Some(false)
                    } else {
                        None
                    }
                };
                if let (Some(a), Some(b)) = (literal(then), literal(otherwise))
                    && a != b
                    && self
                        .goals
                        .borrow()
                        .lint_facts
                        .bool_conditions
                        .contains(&cond.span())
                {
                    found.push(bool_compare_diagnostic(a, true, *span));
                }
            }
            _ => {}
        }
        found
    }

    /// `"toSet"` or `"toMap"` if `name`, written here, is the library's
    /// `Set.fromList` or `Map.fromList`.
    fn list_conversion(&self, name: &str) -> Option<&'static str> {
        if !name.ends_with("fromList") {
            return None;
        }
        if self.names_library_def(name, "Set.fromList") {
            Some("toSet")
        } else if self.names_library_def(name, "Map.fromList") {
            Some("toMap")
        } else {
            None
        }
    }

    /// For a `match` on an `Option` that is `.map` or `.flatMap`: whether it
    /// is the latter.
    fn option_map_kind(&self, expr: &Expr) -> Option<bool> {
        let Expr::Match {
            scrutinees,
            alts,
            kind: MatchKind::Match,
            ..
        } = expr
        else {
            return None;
        };
        let [scrutinee] = &scrutinees[..] else {
            return None;
        };
        let [first, second] = &alts[..] else {
            return None;
        };
        if scrutinee.name.is_some() {
            return None;
        }
        fn head(
            a: &stitchwort_syntax::ast::Alt,
        ) -> Option<(String, usize, &stitchwort_syntax::ast::Alt)> {
            match &a.patterns[..] {
                [Pattern::Ctor(n, args, _)] if a.guard.is_none() => {
                    Some((n.text.clone(), args.len(), a))
                }
                [Pattern::Var(n)] if a.guard.is_none() => Some((n.text.clone(), 0, a)),
                _ => None,
            }
        }
        let (none, some) = match (head(first)?, head(second)?) {
            (none, some) if self.names_builtin_ctor(&none.0, Builtin::None) => (none, some),
            (some, none) if self.names_builtin_ctor(&none.0, Builtin::None) => (none, some),
            _ => return None,
        };
        if none.1 != 0
            || some.1 != 1
            || !self.names_builtin_ctor(&some.0, Builtin::Some)
            || !matches!(some.2.patterns.as_slice(), [Pattern::Ctor(_, args, _)]
                if matches!(&args[..], [Pattern::Var(x)] if x.text != "_" && !x.text.starts_with('%')))
            || !none
                .2
                .body
                .as_ref()
                .is_some_and(|b| self.is_ctor_expr(b, Builtin::None))
        {
            return None;
        }
        let body = some.2.body.as_ref()?;
        Some(!matches!(body, Expr::App(f, _) if self.is_ctor_expr(f, Builtin::Some)))
    }

    /// Whether lints are reported: programs only. The core's warnings reach
    /// every program, and the library's are pinned (`warning_pins.tsv`) at
    /// the style warnings it had, so the new lints wait for the library's
    /// sweep (docs/proposals/lint.md §7, L5). `STITCHWORT_LINTS=0` turns
    /// them off, to measure what they cost.
    fn lints_on(&self) -> bool {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let on =
            *ON.get_or_init(|| stitchwort_core::env_flag::env_flag_or("STITCHWORT_LINTS", true));
        !self.unit.loading_prelude && self.library_stack_is_empty() && on
    }

    /// The lints a declaration that checked has of its own, found in the
    /// expressions `bodies` it is made of. Names are resolved as in the
    /// item being elaborated.
    pub(crate) fn lints(&self, bodies: &[&Expr]) -> Vec<Diagnostic> {
        if !self.lints_on() {
            return Vec::new();
        }
        let found = self.lints_found(bodies);
        self.goals.borrow_mut().lint_facts = LintFacts::default();
        found
    }

    fn lints_found(&self, bodies: &[&Expr]) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        let mut stack: Vec<&Expr> = bodies.to_vec();
        let mut children = Vec::new();
        while let Some(expr) = stack.pop() {
            if let Some(code) = clause_lambda_kind(self, expr) {
                found.push(clause_lambda_diagnostic(code, expr.span()));
            }
            found.extend(self.expression_lints(expr));
            children.clear();
            sub_expressions(expr, &mut children);
            stack.extend(children.iter().copied());
        }
        found.sort_by_key(|d: &Diagnostic| d.labels.first().map_or(0, |l| l.span.start));
        found
    }

    /// Applies the `@[allow …]` attributes of the declarations `members`
    /// (item index and attributes) to every lint among `found`, which are
    /// tagged with their item: a lint a declaration allows is dropped, and
    /// an allow of a lint that didn't fire there is itself a hint.
    pub(crate) fn apply_allows(
        &self,
        members: &[(usize, &[stitchwort_syntax::ast::Attribute])],
        found: &mut Vec<(usize, Diagnostic)>,
    ) {
        if !self.lints_on() {
            return;
        }
        for &(item, attrs) in members {
            let allows: Vec<(&str, Span)> = (attrs.iter())
                .filter(|a| a.name.text == ALLOW)
                .filter_map(|a| a.arg.as_ref().map(|(name, _)| (name.as_str(), a.span)))
                .collect();
            if allows.is_empty() {
                continue;
            }
            let fired: Vec<&'static str> = (found.iter())
                .filter(|(i, d)| *i == item && by_code(d.code).is_some())
                .map(|(_, d)| d.code)
                .collect();
            let allowed = |code: &str| {
                (allows.iter()).any(|(name, _)| by_name(name).is_some_and(|l| l.code == code))
            };
            found.retain(|(i, d)| *i != item || !allowed(d.code));
            for (name, span) in &allows {
                let Some(lint) = by_name(name) else {
                    continue;
                };
                // `L-THEOREM-BINDERS` is found by the driver from the file's
                // text, after the checker is done, which allows it itself.
                if lint.code != ALLOW_UNUSED
                    && lint.code != THEOREM_BINDERS
                    && !fired.contains(&lint.code)
                {
                    found.push((
                        item,
                        Diagnostic::hint(
                            ALLOW_UNUSED,
                            format!("`{name}` doesn't fire here, so this allows nothing"),
                        )
                        .with_label(*span, format!("`{name}` finds nothing in this declaration"))
                        .with_note("remove the attribute"),
                    ));
                }
            }
        }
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

fn to_set_diagnostic(what: &str, span: Span) -> Diagnostic {
    let (from, ty) = if what == "toSet" {
        ("Set.fromList xs", "Set")
    } else {
        ("Map.fromList xs", "Map")
    };
    Diagnostic::warning(TO_SET, format!("write `xs.{what}` for `{from}`"))
        .with_label(span, format!("write `xs.{what}`"))
        .with_note(format!(
            "`List.{what}` is defined as `{from}`, so the two are the same {ty}; the quick fix \
             \"Write `.toSet` or `.toMap`\" does it"
        ))
}

fn option_map_diagnostic(flat: bool, span: Span) -> Diagnostic {
    let (name, shape) = if flat {
        ("flatMap", "`Some x => e`, with `e` an `Option`")
    } else {
        ("map", "`Some x => Some e`")
    };
    Diagnostic::hint(
        OPTION_MAP,
        format!("this `match` on an `Option` is `.{name}`"),
    )
    .with_label(
        span,
        format!("write `.{name} (x => e)` for `None => None` and {shape}"),
    )
    .with_note(format!(
        "`Option.{name}` is defined by exactly these two alternatives, so the result is the same \
         term up to unfolding; the quick fix \"Write `.map` or `.flatMap`\" does it"
    ))
}

fn bool_compare_diagnostic(truth: bool, conditional: bool, span: Span) -> Diagnostic {
    let (label, theorem) = match (truth, conditional) {
        (true, false) => ("write the `Bool` itself", "Bool.beqTrue"),
        (false, false) => ("write `!` and the `Bool`", "Bool.beqFalse"),
        (true, true) => ("write the condition itself", "Bool.ifTrueElseFalse"),
        (false, true) => ("write `!` and the condition", "Bool.ifFalseElseTrue"),
    };
    Diagnostic::warning(
        BOOL_COMPARE,
        if conditional {
            "an `if` that gives the two `Bool` literals is its condition or the negation"
        } else {
            "a `Bool` compared with a `Bool` literal is the `Bool` or its negation"
        }
        .to_string(),
    )
    .with_label(span, label)
    .with_note(format!(
        "proved equal by `{theorem}` (std); the quick fix \"Drop the comparison with a `Bool` \
         literal\" does it, and the result is worth checking"
    ))
}

fn is_empty_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::warning(
        IS_EMPTY,
        "`xs.length == 0` walks the whole list: write `xs.isEmpty`".to_string(),
    )
    .with_label(span, "write `xs.isEmpty`")
    .with_note(
        "proved equal by `List.lengthEqZeroIsEmpty`; `List.isEmpty` looks at the first \
         constructor only; the quick fix \"Write `.isEmpty`\" does it, and the result is worth \
         checking",
    )
}
