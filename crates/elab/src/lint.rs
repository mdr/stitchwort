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
pub const INSERT_NEW: &str = "L-INSERT-NEW";
pub const CONJUNCTION_RECORD: &str = "L-CONJUNCTION-RECORD";
pub const NAMED_ARGUMENTS: &str = "L-NAMED-ARGUMENTS";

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
    Lint {
        name: "insert-new",
        code: INSERT_NEW,
        level: Level::Hint,
        class: FixClass::ProvedEqual,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `Set.insertNew` (check the result)"),
        doc: "`if s.contains k then a else … s.insert k …` on a `Set` is `match s.insertNew k \
              with | None => a | Some s => …`, one lookup instead of two (`Set.insertNewNone`, \
              `Set.insertNewSome`)",
    },
    Lint {
        name: "conjunction-record",
        code: CONJUNCTION_RECORD,
        level: Level::Hint,
        class: FixClass::None,
        looks: "theorems' statements, and `.left`/`.right` take-aparts in their proofs",
        fix: None,
        doc: "a theorem concluding four or more facts joined by `∧`, or a proof taking one \
              apart with `.right.right…`, is better as a proposition record with a name for \
              each fact (docs/proving-guide.md, \"Writing statements\")",
    },
    Lint {
        name: "named-arguments",
        code: NAMED_ARGUMENTS,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "definitions' bodies and tests, not proofs",
        fix: Some("Name the literal arguments"),
        doc: "a call passing two or more `Nat`, `Int` or `Bool` literals positionally reads \
              better with the parameters named: `f (atLeast := 1) (atMost := 3)`",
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
        self.lints_at(attrs, &Site::default(), bodies)
    }

    /// [`Self::lints`] for a declaration whose signature is `site`'s.
    pub(crate) fn lints_at(
        &self,
        attrs: &[stitchwort_syntax::ast::Attribute],
        site: &Site,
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
        let set_params = self.set_params(site);
        let mut inner_calls: stitchwort_core::collections::HashSet<*const Expr> =
            Default::default();
        found.extend(self.statement_lints(site));
        while let Some(expr) = stack.pop() {
            if let Some(code) = clause_lambda_kind(self, expr) {
                found.push(clause_lambda_diagnostic(code, expr.span()));
            }
            if let Some(d) = self.insert_new(expr, &set_params) {
                found.push(d);
            }
            if site.theorem {
                found.extend(take_apart(expr, &mut inner_calls));
            } else if let Expr::App(f, _) = expr {
                if !inner_calls.contains(&(expr as *const Expr)) {
                    found.extend(self.named_arguments(expr));
                }
                let mut head: &Expr = f;
                while let Expr::App(inner, _) = head {
                    inner_calls.insert(head as *const Expr);
                    head = inner;
                }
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

/// What a declaration's lints look at besides its bodies.
#[derive(Default)]
pub(crate) struct Site<'a> {
    /// Whether it is a theorem: its body is a proof, which `named-arguments`
    /// leaves alone, and which `conjunction-record` reads for take-aparts.
    pub theorem: bool,
    /// Its signature's type, parameters and result.
    pub signature: Option<&'a Expr>,
}

/// The shape of a `Set` lookup followed by an insert of the same key, which
/// `Set.insertNew` does in one: `if s.contains k then a else … s.insert k …`.
#[derive(Debug)]
pub struct InsertNew {
    /// The set's name.
    pub set: String,
    /// Whether it was written `s.contains k`, rather than `Set.contains s k`.
    pub dotted: bool,
    pub key: Span,
    /// The `insert` calls the `Some` arm replaces by the new set.
    pub inserts: Vec<Span>,
    pub then: Span,
    pub otherwise: Span,
}

/// Whether `a` and `b` are the same expression, of the small forms a key is
/// written in.
fn same_expr(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Var(x), Expr::Var(y)) => x.text == y.text,
        (Expr::Num(x, _), Expr::Num(y, _)) => x == y,
        (Expr::Bracketed(x, _), y) | (y, Expr::Bracketed(x, _)) => same_expr(x, y),
        (Expr::App(f, x), Expr::App(g, y)) | (Expr::Tuple(f, x, _), Expr::Tuple(g, y, _)) => {
            same_expr(f, g) && same_expr(x, y)
        }
        (Expr::Binary(o, x, y), Expr::Binary(p, z, w)) => {
            std::mem::discriminant(o) == std::mem::discriminant(p)
                && same_expr(x, z)
                && same_expr(y, w)
        }
        _ => false,
    }
}

/// The arguments of the call `expr`, and its head.
pub fn call_parts(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        args.push(&**a);
        head = f;
    }
    args.reverse();
    (head, args)
}

/// `Set.contains s k` or `s.contains k`: the set, the key, and whether it
/// was the dotted form. `is_std` says whether a written `Set.contains` is
/// the library's, `is_set` whether a name is a parameter of type `Set _`.
fn set_call<'a>(
    expr: &'a Expr,
    method: &str,
    is_std: &dyn Fn(&str) -> bool,
    is_set: &dyn Fn(&str) -> bool,
) -> Option<(&'a str, &'a Expr, bool)> {
    let (head, args) = call_parts(expr);
    match head {
        Expr::Var(head) => {
            let qualified = format!("Set.{method}");
            if head.text != qualified || !is_std(&qualified) {
                return None;
            }
            let [Expr::Var(set), key] = args[..] else {
                return None;
            };
            Some((set.text.as_str(), key, false))
        }
        Expr::Field(receiver, name, _) if name.text == method => {
            let (Expr::Var(set), [key]) = (&**receiver, &args[..]) else {
                return None;
            };
            is_set(&set.text).then_some((set.text.as_str(), *key, true))
        }
        _ => None,
    }
}

/// [`InsertNew`] for `expr`, if it is one; `is_std` and `is_set` as for
/// [`set_call`].
pub fn insert_new_shape(
    expr: &Expr,
    is_std: &dyn Fn(&str) -> bool,
    is_set: &dyn Fn(&str) -> bool,
) -> Option<InsertNew> {
    let Expr::If {
        binder: None,
        cond,
        then,
        otherwise,
        ..
    } = expr
    else {
        return None;
    };
    let (set, key, dotted) = set_call(cond, "contains", is_std, is_set)?;
    // The `insert` calls in the `else` arm, and no other use of the set
    // there: it is the new set from the `Some` onwards.
    let mut inserts = Vec::new();
    let mut stack = vec![&**otherwise];
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        if let Some((s, k, _)) = set_call(e, "insert", is_std, is_set)
            && s == set
            && same_expr(k, key)
        {
            inserts.push(e.span());
            continue;
        }
        if matches!(e, Expr::Var(n) if n.text == set) {
            return None;
        }
        children.clear();
        sub_expressions(e, &mut children);
        stack.extend(children.iter().copied());
    }
    if inserts.is_empty() || mentions_insert(then, set, key, is_std, is_set) {
        return None;
    }
    inserts.sort_by_key(|s| s.start);
    Some(InsertNew {
        set: set.to_string(),
        dotted,
        key: key.span(),
        inserts,
        then: then.span(),
        otherwise: otherwise.span(),
    })
}

fn mentions_insert(
    expr: &Expr,
    set: &str,
    key: &Expr,
    is_std: &dyn Fn(&str) -> bool,
    is_set: &dyn Fn(&str) -> bool,
) -> bool {
    let mut stack = vec![expr];
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        if let Some((s, k, _)) = set_call(e, "insert", is_std, is_set)
            && s == set
            && same_expr(k, key)
        {
            return true;
        }
        children.clear();
        sub_expressions(e, &mut children);
        stack.extend(children.iter().copied());
    }
    false
}

/// How many `.left` and `.right` steps end the field access `expr`.
fn take_apart_depth(expr: &Expr) -> usize {
    let mut depth = 0;
    let mut at = expr;
    while let Expr::Field(inner, name, _) = at
        && matches!(name.text.as_str(), "left" | "right")
    {
        depth += 1;
        at = inner;
    }
    depth
}

/// A proof's take-apart three or more deep: `found.right.right.left`. Only
/// the outermost field access of a chain is reported, so `inner` holds the
/// ones inside.
fn take_apart(
    expr: &Expr,
    inner: &mut stitchwort_core::collections::HashSet<*const Expr>,
) -> Option<Diagnostic> {
    let Expr::Field(under, ..) = expr else {
        return None;
    };
    if inner.contains(&(expr as *const Expr)) {
        return None;
    }
    let mut at: &Expr = under;
    while let Expr::Field(next, ..) = at {
        inner.insert(at as *const Expr);
        at = next;
    }
    (take_apart_depth(expr) >= 3).then(|| {
        Diagnostic::hint(
            CONJUNCTION_RECORD,
            "this takes a conjunction apart three or more deep",
        )
        .with_label(
            expr.span(),
            "a record with a name for each fact would read as a field",
        )
        .with_note(
            "`.right.right.left` says nothing about which fact it is: a theorem concluding \
             four or more facts is stated as a proposition record, one field each \
             (docs/proving-guide.md, \"Writing statements\")",
        )
    })
}

/// The leaves of the conjunction `expr`: `a ∧ b ∧ c` has three.
fn conjuncts(expr: &Expr) -> usize {
    match expr {
        Expr::Binary(stitchwort_syntax::ast::BinOp::And, a, b) => conjuncts(a) + conjuncts(b),
        Expr::Bracketed(e, _) => conjuncts(e),
        _ => 1,
    }
}

impl Elaborator {
    /// The parameters of the declaration whose type is `Set _`.
    fn set_params(&self, site: &Site) -> Vec<String> {
        let mut out = Vec::new();
        let mut ty = site.signature;
        while let Some(Expr::Pi { name, dom, cod, .. }) = ty {
            let (head, _) = call_parts(dom);
            if let Expr::Var(h) = head
                && matches!(
                    self.resolve(&h.text),
                    Resolved::Found { global: Global::Data(_), key: "Std.Set", ref rest, .. }
                        if rest.is_empty()
                )
            {
                out.push(name.text.clone());
            }
            ty = Some(cod);
        }
        out
    }

    /// Whether the written `name` is the library's definition `name`, not
    /// one of the program's.
    fn is_std_def(&self, name: &str) -> bool {
        matches!(
            self.resolve(name),
            Resolved::Found { global: Global::Def(_), key, ref rest, .. }
                if rest.is_empty() && key.strip_prefix("Std.") == Some(name)
        )
    }

    fn insert_new(&self, expr: &Expr, set_params: &[String]) -> Option<Diagnostic> {
        insert_new_shape(expr, &|n| self.is_std_def(n), &|n| {
            set_params.iter().any(|p| p == n)
        })?;
        Some(
            Diagnostic::hint(
                INSERT_NEW,
                "this looks the key up in the set, then inserts it: `insertNew` does both",
            )
            .with_label(
                expr.span(),
                "`match s.insertNew k with | None => … | Some s => …` looks it up once",
            )
            .with_note(
                "`Set.insertNew s k` is `None` exactly when `s` contains `k` \
                 (`Set.insertNewNone`), else `Some (s.insert k)` (`Set.insertNewSome`); proofs \
                 about this `if` may need the `match`, so the fix is offered to check",
            ),
        )
    }

    /// The statement lints: a conclusion of four or more `∧`s.
    fn statement_lints(&self, site: &Site) -> Vec<Diagnostic> {
        if !site.theorem {
            return Vec::new();
        }
        let mut conclusion = site.signature;
        while let Some(e) = conclusion {
            match e {
                Expr::Pi { cod, .. } | Expr::Arrow(_, cod) => conclusion = Some(cod),
                _ => break,
            }
        }
        match conclusion {
            Some(e) if conjuncts(e) >= 4 => {
                vec![
                Diagnostic::hint(
                    CONJUNCTION_RECORD,
                    format!("this theorem concludes {} facts joined by `∧`", conjuncts(e)),
                )
                .with_label(e.span(), "conclude a proposition record with a name for each fact")
                .with_note(
                    "past three facts, a proposition record names each one, and its users write \
                     `found.bounded` for `found.right.right.left` (docs/proving-guide.md, \
                     \"Writing statements\")",
                ),
            ]
            }
            _ => Vec::new(),
        }
    }

    /// `named-arguments` for the call `expr`, whose head is the outermost
    /// application of its arguments.
    fn named_arguments(&self, expr: &Expr) -> Option<Diagnostic> {
        use stitchwort_core::term::{Icit, Term};
        let (Expr::Var(head), args) = call_parts(expr) else {
            return None;
        };
        if args.iter().any(|a| {
            matches!(
                a,
                Expr::NamedArg(_, _, _, stitchwort_syntax::ast::Bracket::Round)
            )
        }) {
            return None;
        }
        let Resolved::Found {
            global: Global::Def(id),
            rest,
            ..
        } = self.resolve(&head.text)
        else {
            return None;
        };
        let def = self.kernel.def(id);
        if !rest.is_empty() || def.theorem() {
            return None;
        }
        let registry = self.kernel.env.registry();
        let (nat, int, boolean) = (
            registry.data(Builtin::Nat),
            registry.data(Builtin::Int),
            registry.data(Builtin::Bool),
        );
        let mut params = Vec::new();
        let mut ty = def.ty().strip_loc();
        while let Term::Pi(x, icit, dom, cod, _) = ty {
            if *icit == Icit::Explicit {
                let kind = match dom.strip_loc() {
                    Term::Data(d, _) if Some(*d) == nat => 'n',
                    Term::Data(d, _) if Some(*d) == int => 'i',
                    Term::Data(d, _) if Some(*d) == boolean => 'b',
                    _ => '_',
                };
                params.push((x.to_string(), kind));
            }
            ty = cod.strip_loc();
        }
        let positional: Vec<&Expr> = args
            .iter()
            .copied()
            .filter(|a| !matches!(a, Expr::NamedArg(..)))
            .collect();
        if positional.len() > params.len() {
            return None;
        }
        let mut named = Vec::new();
        for (i, (arg, (name, kind))) in positional.iter().zip(&params).enumerate() {
            let literal = match (arg, kind) {
                (Expr::Num(..), 'n' | 'i') => true,
                (Expr::Neg(inner, ..), 'i') => matches!(**inner, Expr::Num(..)),
                (Expr::Var(v), 'b') => {
                    self.names_builtin_ctor(&v.text, Builtin::True)
                        || self.names_builtin_ctor(&v.text, Builtin::False)
                }
                _ => false,
            };
            if literal && usable_name(name) {
                named.push((i, name.clone(), arg.span()));
            }
        }
        if named.len() < 2 {
            return None;
        }
        let mut d = Diagnostic::hint(
            NAMED_ARGUMENTS,
            format!("this call passes {} literals by position", named.len()),
        )
        .with_label(expr.span(), "name the literal arguments");
        for (i, name, span) in &named {
            d = d.with_label(*span, format!("`{name}` (argument {})", i + 1));
        }
        Some(d.with_note(
            "a bare number or boolean says nothing at the call: `f (atLeast := 1) (atMost := 3)` \
             is the same call, the same term",
        ))
    }
}

/// Whether a parameter's name can be written as a named argument.
fn usable_name(name: &str) -> bool {
    !name.is_empty()
        && name != "_"
        && !name.contains('%')
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
        && !name.starts_with(|c: char| c.is_ascii_digit())
}

/// What the fix of the lint diagnostic `d` needs besides its text: for
/// `named-arguments`, each literal argument's position among the call's
/// positional arguments and the parameter's name (`1:atMost 2:braced`). The
/// diagnostic's labels hold it, since the cache keeps labels and not
/// details.
pub fn fix_data(d: &Diagnostic) -> Option<String> {
    fix_data_of(d.code, d.labels.iter().map(|l| l.message.as_str()))
}

/// [`fix_data`] from the diagnostic's code and its labels' messages.
pub fn fix_data_of<'a>(code: &str, labels: impl Iterator<Item = &'a str>) -> Option<String> {
    (code == NAMED_ARGUMENTS).then(|| {
        let items: Vec<String> = labels
            .skip(1)
            .filter_map(|message| {
                let (name, rest) = message.strip_prefix('`')?.split_once("` (argument ")?;
                let n: usize = rest.strip_suffix(')')?.parse().ok()?;
                Some(format!("{}:{name}", n - 1))
            })
            .collect();
        items.join(" ")
    })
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
