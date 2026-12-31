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

use stitchwort_core::Value;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::force;
use stitchwort_syntax::ast::{BinOp, Expr, MatchKind, Mode, Name, Pattern};
use stitchwort_syntax::{Diagnostic, Severity, Span};

use num_bigint::BigUint;

use crate::check::infer;
use crate::module::{Ref, free_names_of};
use crate::proof_chain::sub_expressions;
use crate::rewrite::is_proof_type;
use crate::scope::Resolved;
use crate::undo::Snapshot;
use crate::{Ctx, Elaborator, Global, Result};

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
    /// when the lint is named (`--fix=NAME`). `compose` asks for its fix the
    /// same way: its two terms are convertible, but it writes a different
    /// term, so it is the author's call.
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
pub const IMPORT_SHADOW: &str = "L-IMPORT-SHADOW";
pub const DECREASING_UNUSED: &str = "L-DECREASING-UNUSED";
pub const FACTS_UNUSED: &str = "L-FACTS-UNUSED";
pub const WALK_UNUSED: &str = "L-WALK-UNUSED";
pub const REWRITE_UNUSED: &str = "L-REWRITE-UNUSED";
pub const THEN_UNUSED: &str = "L-THEN-UNUSED";
pub const TO_SET: &str = "L-TO-SET";
pub const TO_SET_TO_LIST: &str = "L-TO-SET-TO-LIST";
pub const OPTION_MAP: &str = "L-OPTION-MAP";
pub const BOOL_COMPARE: &str = "L-BOOL-COMPARE";
pub const IS_EMPTY: &str = "L-IS-EMPTY";
pub const COMPREHENSION: &str = "L-COMPREHENSION";
pub const ARROW_LIST: &str = "L-ARROW-LIST";
pub const METHOD_SECTION: &str = "L-METHOD-SECTION";
pub const COMPOSE: &str = "L-COMPOSE";
pub const FOLD: &str = "L-FOLD";
pub const RANGE: &str = "L-RANGE";
pub const SHADOW: &str = "L-SHADOW";
pub const NONEMPTY_BRACKETS: &str = "L-NONEMPTY-BRACKETS";
pub const VEC_BRACKETS: &str = "L-VEC-BRACKETS";
pub const SET_OPERATOR: &str = "L-SET-OPERATOR";
pub const MEMBERSHIP: &str = "L-MEMBERSHIP";
pub const MEMBERSHIP_LIST: &str = "L-MEMBERSHIP-LIST";
pub const UNUSED_PATTERN: &str = "L-UNUSED-PATTERN";
pub const BOUNDED_FORALL: &str = "L-BOUNDED-FORALL";
pub const SUBSET: &str = "L-SUBSET";
pub const CONSTANT_PATTERN: &str = "L-CONSTANT-PATTERN";
pub const UNUSED_ABILITY: &str = "L-UNUSED-ABILITY";
pub const UNUSED_IMPORT: &str = "L-UNUSED-IMPORT";
pub const ARBITRARY_FUEL: &str = "L-ARBITRARY-FUEL";
pub const MARK_UNUSED: &str = "L-MARK-UNUSED";
pub const GUARD_REPEAT: &str = "L-GUARD-REPEAT";
pub const OR_FAIL: &str = "L-OR-FAIL";
pub const CONDITIONAL_ITEM: &str = "L-CONDITIONAL-ITEM";
pub const LITERAL_DIVISION: &str = "L-LITERAL-DIVISION";
pub const LITERAL_ZERO_DIVISOR: &str = "L-LITERAL-ZERO-DIVISOR";
pub const NUMERAL_WRAPS: &str = "L-NUMERAL-WRAPS";
pub const SPEC_SHAPE: &str = "L-SPEC-SHAPE";
pub const MATCH_OR_FAIL: &str = "L-MATCH-OR-FAIL";
pub const REQUIRE_ENSURE: &str = "L-REQUIRE-ENSURE";
pub const NAT_ORDER: &str = "L-NAT-ORDER";
pub const DECREASING_REDUNDANT: &str = "L-DECREASING-REDUNDANT";
pub const GENERATOR_TO_LIST: &str = "L-GENERATOR-TO-LIST";
pub const LAMBDA_BRACKETS: &str = "L-LAMBDA-BRACKETS";
pub const REDUNDANT_BRACKETS: &str = "L-REDUNDANT-BRACKETS";
pub const IF_NAME_UNUSED: &str = "L-IF-NAME-UNUSED";
pub const ARITHMETIC_REDUNDANT: &str = "L-ARITHMETIC-REDUNDANT";
pub const BOOL_FALSE_PROP: &str = "L-BOOL-FALSE-PROP";
pub const SUM_BY: &str = "L-SUM-BY";
pub const PRODUCT_BY: &str = "L-PRODUCT-BY";
pub const FLAT_MAP: &str = "L-FLAT-MAP";
pub const NON_EMPTY_METHOD: &str = "L-NON-EMPTY-METHOD";
pub const GET_OR: &str = "L-GET-OR";
pub const LET_ELSE: &str = "L-LET-ELSE";
pub const MEMO_APPLIED: &str = "L-MEMO-APPLIED";
pub const LENGTH_IN_LOOP: &str = "L-LENGTH-IN-LOOP";
pub const SPLIT_TRANSACTION: &str = "L-SPLIT-TRANSACTION";

/// Every lint. What else a new one touches is listed in docs/codes/README.md.
pub const LINTS: &[Lint] = &[
    Lint {
        name: "match-some",
        code: MATCH_SOME,
        level: Level::Warning,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `match some |`"),
        doc: "a lambda that only matches on its parameters, whose results are `Some e` and \
              whose other alternatives are `None`, is `match some | p => e`; so are a \
              definition's own arms of that shape and a body that is only such a `match` on a \
              parameter; not a `match` after a statement run for its effects",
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
              `_ => False` is `matches | p => c`, with `=> True` left out; not on a definition's whole body",
    },
    Lint {
        name: "forall-arrow",
        code: FORALL_ARROW,
        level: Level::Warning,
        class: FixClass::SameTerm,
        looks: "statements",
        fix: Some("Write ∀ instead of ->"),
        doc: "a statement's `(x: T) -> P`, for every `x`, is written `∀ (x: T) => P`",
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
        class: FixClass::SameStatement,
        looks: "proofs",
        fix: Some("Write the chain as a `calc`"),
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
        name: "import-shadow",
        code: IMPORT_SHADOW,
        level: Level::Warning,
        class: FixClass::None,
        looks: "imports and the module's declarations",
        fix: None,
        doc: "a declaration of the module that takes the name an `import N (..)` of the \
              same file also brings, so the imported one needs its full name (not for the library's \
              `import Std… (..)`)",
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
        name: "then-unused",
        code: THEN_UNUSED,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "proofs",
        fix: Some("Remove the unused `then`"),
        doc: "the `t` of a `cases then t` (or `cases x then t`) that was never tried: every \
              case closed before it, by computing, by a contradiction or by a hypothesis",
    },
    Lint {
        name: "to-set",
        code: TO_SET,
        level: Level::Warning,
        class: FixClass::Convertible,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `.toSet` or `.toMap`"),
        doc: "`Set.fromList xs` and `Map.fromList xs`, on a list that isn't a literal, are \
              `xs.toSet` and `xs.toMap`, which unfold to them; not in a theorem or `Prop` definition",
    },
    Lint {
        name: "to-set-to-list",
        code: TO_SET_TO_LIST,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions' and theorems' bodies, and tests",
        fix: None,
        doc: "`xs.toSet.toList`, `xs |> .toSet |> .toList` and `(xs.toSet).toList` sort the \
              list and remove its duplicates; if the order doesn't matter, or first-occurrence \
              order is wanted, `xs.unique` keeps each element once in the order it appears. No \
              fix: the two orders differ",
    },
    Lint {
        name: "option-map",
        code: OPTION_MAP,
        level: Level::Hint,
        class: FixClass::Convertible,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `.map` or `.flatMap`"),
        doc: "a `match` on an `Option` with `None => None` and `Some x => e` is \
              `.map (x => e')` when `e` is `Some e'`, else `.flatMap (x => e)`; not where the `Some` arm calls the definition or its mutual group, nor on a definition's whole body",
    },
    Lint {
        name: "or-fail",
        code: OR_FAIL,
        level: Level::Hint,
        class: FixClass::Convertible,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `.orFail`"),
        doc: "a `match` on an `Option` with `Some x => x` and `None => Fail.fail msg` is \
              `.orFail msg`; on a `Result` with `Ok x => x` and `Err e => Fail.fail e`, `.orFail`",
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
        name: "comprehension",
        code: COMPREHENSION,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write a list comprehension"),
        doc: "a `flatMap` whose lambda's body is a `map`, `flatMap` or `filterMap` over a \
              lambda is `[for p in xs, q in ys => e]`, with `if c` for a guard and `some p` \
              for a `match some`",
    },
    Lint {
        name: "arrow-list",
        code: ARROW_LIST,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions' and theorems' bodies, and tests",
        fix: None,
        doc: "a block reading a `List` with `let p <- xs` is usually clearer as a list \
              comprehension: `let x <- xs; let y <- ys; if c then [r] else []` is `[for x in \
              xs, y in ys, if c => r]`, and `let x <- xs; [r]` is `[for x in xs => r]`",
    },
    Lint {
        name: "method-section",
        code: METHOD_SECTION,
        level: Level::Hint,
        class: FixClass::Convertible,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write a method section"),
        doc: "a lambda that only calls a dot chain on its parameter, `x => x.f.g args`, is the \
              method section `.f.g args`",
    },
    Lint {
        name: "compose",
        code: COMPOSE,
        level: Level::Hint,
        class: FixClass::ProvedEqual,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write a composition"),
        doc: "a lambda `x => g (f x)`, whose parameter is used only there and has no written \
              type, is the composition `g ∘ f`, and `x => h (g (f x))` is `h ∘ g ∘ f`; not \
              `x => f x` (eta), nor a lambda that only calls methods of its parameter \
              (`method-section`'s), nor one that takes, passes along or makes a proof \
              (`Function.compose` is between types in `Type`); not where the lambda builds a type, nor \
              where an inner call gives a function (`x => ys.map (f x)`)",
    },
    Lint {
        name: "fold",
        code: FOLD,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions by two arms, `[]` and `[x, ..xs]`, on one list parameter",
        fix: None,
        doc: "a definition `| [] => acc | [x, ..xs] => f (step acc x) xs`, the accumulator \
              threaded through a tail call and its other parameters passed on unchanged, is \
              `xs.foldLeft acc step`, and `| [] => z | [x, ..xs] => step x (f xs)` is \
              `xs.foldRight z step` (or, where one says it, `xs.map`, `xs.flatMap`, `xs.sumBy` or \
              `xs.length`); not a theorem, a `Prop`, a dependent result, a `decreasing` \
              definition, a second recursive call, or (for a right fold) one under an `if`, \
              `match`, lambda or `&&`/`||`, or with abilities",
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
              better with the parameters named: `f (atLeast := 1) (atMost := 3)`; not a \
              call of a helper that only builds a value from its parameters (`at 3 4`); not when the \
              parameters are the parts of a date or a time in order (`year month day`); not on the rows of a table (three or more calls of one function as a `match`'s arms or a list's items)",
    },
    Lint {
        name: "range",
        code: RANGE,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write a range"),
        doc: "a written `List.range a b` is the range `a ..< b`, and `List.range a (b + 1)` \
              is `a ..= b`, and a `List.rangeFrom (b - a) a` in a definition's body is \
              `a ..< b` (convertible); not as the right side of `in`",
    },
    Lint {
        name: "shadow",
        code: SHADOW,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions' and theorems' bodies",
        fix: None,
        doc: "a lambda parameter, a match or pattern binder or a `let` that hides a local of \
              the same definition (a parameter, a pattern variable or a `let`) reads as the \
              same name for two things; give the inner one its own name. A lambda parameter in \
              a theorem's proof is exempt: it restates a program's function or a statement's \
              variables, named as those are (D3815)",
    },
    Lint {
        name: "nonempty-brackets",
        code: NONEMPTY_BRACKETS,
        level: Level::Hint,
        class: FixClass::Convertible,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write brackets"),
        doc: "`NonEmptyList.singleton x` and the record `{ head = x, tail = [..] }`, where a \
              `NonEmptyList` is expected, are the list literals `[x]` and `[x, ..]`",
    },
    Lint {
        name: "set-operator",
        code: SET_OPERATOR,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write ∪ or ∩"),
        doc: "`a.union b` and `Set.union a b` on sets, checked against a `Set`, are `a ∪ b`; \
              `a.intersect b` and `Set.intersect a b` are `a ∩ b`; the same term (D3931). Not \
              a `Map`'s or a `List`'s, which have no `∪`",
    },
    Lint {
        name: "membership",
        code: MEMBERSHIP,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "statements, definitions' and theorems' bodies, and tests",
        fix: Some("Write ∈"),
        doc: "`List.Mem x xs`, a set's, a map's, a bag's or a bimap's `s.contains x = True`, and a \
              `Bool` test `s.contains x` on a set, a map, a bag or a bimap are `x ∈ s` (and `x ∉ s` \
              for their negations)",
    },
    Lint {
        name: "membership-list",
        code: MEMBERSHIP_LIST,
        level: Level::Hint,
        class: FixClass::Convertible,
        looks: "statements, definitions' and theorems' bodies, and tests",
        fix: Some("Write ∈"),
        doc: "a `Bool` test `xs.contains x` on a list is `x ∈ xs` (and `x ∉ xs` for `!xs.contains x`)",
    },
    Lint {
        name: "unused-pattern",
        code: UNUSED_PATTERN,
        level: Level::Hint,
        class: FixClass::Convertible,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `_`"),
        doc: "a name a pattern binds (a match arm's, a lambda's, a `let`'s, a record's, or inside \
              a parameter's tuple) that nothing uses is written `_`",
    },
    Lint {
        name: "guard-repeat",
        code: GUARD_REPEAT,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write the name twice in the pattern"),
        doc: "an arm's guard that begins with `a = b` for two names the arm's own patterns bind, \
              is a name written twice in the pattern, `(a, a)` for the first-bound `a`; a `b` \
              the rest of the guard or the body uses is written `a` there too, and a guard \
              written `b = a` is the same turned round (both proved equal, not the same term); \
              not a `==`, a named guard, a `b` whose rename an inner binder of `a` or a punned \
              field would spoil, or a name bound outside the arm or inside an or-pattern. Also an arm with no guard whose body is `if a == b then A else B` for two \
              such names, `A` not using the later one: a hint with no fix (the repeated name is \
              the type's `=`, not a `Bool` test, so the term would change)",
    },
    Lint {
        name: "bounded-forall",
        code: BOUNDED_FORALL,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "`∀` and `∃` expressions: statements, definitions' and theorems' bodies, and tests",
        fix: Some("Write ∀ (x ∈ c)"),
        doc: "`∀ (x: T) => x ∈ c → P` is `∀ (x ∈ c) => P`, and `∃ (x: T) => x ∈ c ∧ P` is `∃ (x ∈ c) \
              => P`, where the premise follows its variable, `c` doesn't mention it, and the \
              proof of the premise isn't used; `((x: T) ∈ c)` where `T` is not what `c`'s \
              elements have",
    },
    Lint {
        name: "subset",
        code: SUBSET,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "`∀` expressions: statements, definitions' and theorems' bodies, and tests",
        fix: Some("Write ⊆"),
        doc: "`∀ (x ∈ a) => x ∈ b`, a bounded binder whose body is the same variable's \
              membership in another collection, is `a ⊆ b`; the sides are anything `∈` takes, \
              the same term (docs/syntax.md, \"Logic notation\"); not a binder after another of \
              the same `∀`",
    },
    Lint {
        name: "unused-ability",
        code: UNUSED_ABILITY,
        level: Level::Hint,
        class: FixClass::ProvedEqual,
        looks: "definitions' signatures",
        fix: Some("Drop the ability from the row (check the result)"),
        doc: "an ability a function's row declares that its body never performs: nothing it \
              runs calls one of the ability's operations, and no call it makes needs it; not a \
              row with a variable tail, `main`, an instance, or a call of a parameter whose \
              written type has a row variable",
    },
    Lint {
        name: "unused-import",
        code: UNUSED_IMPORT,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "imports",
        fix: Some("Remove the unused import"),
        doc: "a name an `import` lists that no name lookup in the file reaches: not written, \
              not a qualifier, and none of its constructors or operations is; a dot call, a \
              pipe and an instance need no import. Not `import N (..)`, a constructor imported \
              on its own, or the last names of a project namespace's `import`",
    },
    Lint {
        name: "constant-pattern",
        code: CONSTANT_PATTERN,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions' bodies and tests, not proofs",
        fix: None,
        doc: "a variable inside a pattern (`| Some limit =>`) with the name of a constant in \
              scope: it matches anything, and isn't compared with the constant. Not where a \
              local has the name, the constant is a function, a type or a proof, or the \
              variable is the whole pattern or a record's field",
    },
    Lint {
        name: "arbitrary-fuel",
        code: ARBITRARY_FUEL,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions, with the calls written in the same namespace",
        fix: None,
        doc: "a `Nat` parameter used as fuel (matched as `Zero` or `Succ p` and passed on only \
              as `p`) that every call from the namespace's programs gives a number literal, or \
              a constant whose body is one, where running out gives an ordinary answer (not a \
              failure, `None` or an `Err`, nor an action such as closing a socket) and a counting arm can stop early (an `if`, a \
              `match` or a guard); not a `decreasing` definition, and not when a call computes \
              the fuel, passes the function on, is a dot call or has named arguments \
              (docs/proposals/fuel.md §4.3)",
    },
    Lint {
        name: "mark-unused",
        code: MARK_UNUSED,
        level: Level::Hint,
        class: FixClass::None,
        looks: "the fields of types marked `@[json]`",
        fix: None,
        doc: "`json.digits` or `json.text` on a field that holds the marked type itself, or one \
              that holds it in turn (`inside: List Folder` in `Folder`): it changes nothing, as \
              that type's own fields say how their numbers are written. Also `json.as` or \
              `json.either` on a field whose type has a `Json.Codec` by hand that doesn't ask \
              for one of what it holds",
    },
    Lint {
        name: "conditional-item",
        code: CONDITIONAL_ITEM,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `if c => x`"),
        doc: "`..(if c then [x] else [])` in a list literal, and `xs ++ (if c then [x] else [])` \
              with a list that is not a literal, are the \
              guarded item `if c => x`; the same term, except that the list a `++` makes is a \
              convertible term where it is the left side of another `++` (`--fix` offers that as \
              a convertible fix). Not an `else` that is not `[]`, a \
              `then` of other than one item, an `if h: P` binder, or a `++` next to a list \
              literal, which would be a different term",
    },
    Lint {
        name: "vec-brackets",
        code: VEC_BRACKETS,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies and patterns, and tests",
        fix: Some("Write brackets"),
        doc: "`VCons x xs`, `VNil` and `Vec.append u v`, built or matched where a `Vec` is \
              expected, are the list literals `[x, ..xs]`, `[]` and `[..u, ..v]`; the same \
              term. Not where nothing says a `Vec` is expected (the brackets would build a \
              `List`), `VCons` used as a function, or one that names its length, `[n := k]`",
    },
    Lint {
        name: "nat-order",
        code: NAT_ORDER,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions' and theorems' bodies, and tests",
        fix: None,
        doc: "an `if` condition or a match guard written `Nat.leq a b = True` or `Nat.leq a b = \
              False` reads `a ≤ b` or `b < a`. No fix: the two conditions are decided by \
              different instances, so the term would change, and a named condition's proof has \
              another type",
    },
    Lint {
        name: "generator-to-list",
        code: GENERATOR_TO_LIST,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Drop `.toList`"),
        doc: "`for x in xs.toList` where `xs` is a `NonEmptyList`: a generator reads a \
              `NonEmptyList` through its `toList` already, so the same term is `for x in xs`",
    },
    Lint {
        name: "lambda-brackets",
        code: LAMBDA_BRACKETS,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Drop the extra brackets"),
        doc: "a lambda's tuple pattern with a pair of brackets of its own, `((a, b)) => e`, \
              is `(a, b) => e`; the same term",
    },
    Lint {
        name: "redundant-brackets",
        code: REDUNDANT_BRACKETS,
        level: Level::Hint,
        class: FixClass::SameTerm,
        looks: "definitions', theorems' and tests' bodies, and signatures",
        fix: Some("Drop the brackets"),
        doc: "brackets round a name (dotted or not), a literal, a list or record literal, a \
              tuple, an annotation or brackets of their own, where they are an argument or an \
              operand: `f (x) y` is `f x y`; the same term. Not round a call, a lambda, an \
              operator expression, a section, a negative numeral or a prefix operator's operand, \
              a head (`(f) x`), a receiver (`(x).f`), a list item or a pattern",
    },
    Lint {
        name: "if-name-unused",
        code: IF_NAME_UNUSED,
        level: Level::Hint,
        class: FixClass::ProvedEqual,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Drop the name"),
        doc: "an `if h: cond then … else …` whose `h` nothing needs: not mentioned in either \
              branch, or only an item of an `arithmetic [...]` list, since the bare `if cond` \
              puts the condition in scope unnamed and `arithmetic` reads it there. Not where \
              `h` is used any other way (an argument, `rewrite`, `match`, `cases h`), nor where \
              the bare condition would put no proof in scope (a `Bool` test outside a \
              `decreasing` definition, such as `a == b`). The fix drops `h:` and the listed \
              `h`s; the proof terms change, so it applies only when asked for by name",
    },
    Lint {
        name: "arithmetic-redundant",
        code: ARITHMETIC_REDUNDANT,
        level: Level::Hint,
        class: FixClass::SameStatement,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Drop what it doesn't need"),
        doc: "an item of `arithmetic [h, ...]` that is a plain name in scope (a parameter, a \
              `let`, an `if` condition, a match equation) whose fact `arithmetic` reads from \
              scope anyway: it still proves the goal without the item. Or a lemma's call that the \
              proof found doesn't use. The check retries the tactic without the items. Not an \
              item the tactic needs. Or an empty list, `arithmetic []`, which is `arithmetic`. \
              The fix drops the items, and the brackets of a list left empty, leaving \
              `arithmetic`",
    },
    Lint {
        name: "bool-false-prop",
        code: BOOL_FALSE_PROP,
        level: Level::Hint,
        class: FixClass::ProvedEqual,
        looks: "theorems' statements",
        fix: Some("Write `Void` for `False`, `Unit` for `True`"),
        doc: "the `Bool` constructor `False` (or `True`) written where a proposition is \
              expected, as in `theorem t (n: Nat) (h: n < 0): False` or `p → False`: the \
              checker reads it as `False = True` (or `True = True`), which is not the empty \
              proposition `Void` (or the trivial one, `Unit`). Not a side of an `=`, nor a \
              `Bool` position, nor a definition (a `Prop`-valued definition's `True` and \
              `False` arms are an idiom its proofs compute through). The fix writes `Void` or `Unit`; the statement's term changes, so it applies only \
              when asked for by name, and only where the check afterwards is clean",
    },
    Lint {
        name: "sum-by",
        code: SUM_BY,
        level: Level::Hint,
        class: FixClass::ProvedEqual,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `.sumBy`"),
        doc: "`xs.map f |> .sum`, `(xs.map f).sum` and `xs |> .map f |> .sum`, on a list, a \
              `NonEmptyList` or a `Vec` of `Nat`, with `map` and `sum` the library's, is \
              `xs.sumBy f`: one pass, no intermediate list. Not a `Set`'s (`set.map f` \
              collapses duplicates, so the sum differs from `set.sumBy f`), nor a `map` with \
              more arguments, nor one whose result is named and used elsewhere; not in a definition only theorems, `Prop` definitions and tests use",
    },
    Lint {
        name: "product-by",
        code: PRODUCT_BY,
        level: Level::Hint,
        class: FixClass::ProvedEqual,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `.productBy`"),
        doc: "`xs.map f |> .product`, `(xs.map f).product` and `xs |> .map f |> .product`, on \
              a list or a `NonEmptyList`, with `map` and `product` the library's, is \
              `xs.productBy f`: one pass, no intermediate list. Not a `map` with more \
              arguments, nor one whose result is named and used elsewhere; not in a \
              definition only theorems, `Prop` definitions and tests use",
    },
    Lint {
        name: "flat-map",
        code: FLAT_MAP,
        level: Level::Hint,
        class: FixClass::ProvedEqual,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `.flatMap`"),
        doc: "`xs.map f |> .concat`, `(xs.map f).concat` and `xs |> .map f |> .concat`, on a \
              list or a `NonEmptyList`, with `map` and `concat` the library's, is \
              `xs.flatMap f`: one pass, no intermediate list of lists. Not a `map` with more \
              arguments, nor one whose result is named and used elsewhere; not in a \
              definition only theorems, `Prop` definitions and tests use",
    },
    Lint {
        name: "non-empty-method",
        code: NON_EMPTY_METHOD,
        level: Level::Hint,
        class: FixClass::ProvedEqual,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Drop the `.toList`"),
        doc: "`xs.toList.find p` (and `count`, `any`, `all`, `contains`, `filter`, `filterMap`, \
              `findMap`, `findIndex`, `indexOf`, `partition`, `takeWhile`, `dropWhile`, `span`, \
              `take`, `drop`, `splitAt`, `takeRight`, `dropRight`, `get`, `getOr`, `length`, \
              `flatMap`, `foldLeft`, `foldRight`, `sum`, `product`, `sumBy`, `productBy`, `only`), \
              on a `NonEmptyList` with both names the library's, is `xs.find p`: the \
              `NonEmptyList` has the method itself, and its `…ToList` lemma says it is the \
              `List` one on `toList`. Only the methods with such a lemma and the same meaning: \
              not `maximum`, `last` or `map`, whose `NonEmptyList` forms return a value or a \
              `NonEmptyList` where the `List` ones return an `Option` or a `List`",
    },
    Lint {
        name: "get-or",
        code: GET_OR,
        level: Level::Hint,
        class: FixClass::Convertible,
        looks: "definitions' and theorems' bodies, and tests",
        fix: Some("Write `.getOr`"),
        doc: "`m.get key |> .getOrElse fallback`, `(m.get key).getOrElse fallback` and \
              `Option.getOrElse (Map.get m key) fallback`, on a `Map`, with `get` and \
              `getOrElse` the library's, is `m.getOr key fallback`: `Map.getOr` is defined as \
              exactly that, so the fix is convertible. Not another type's `get` (an `Array`'s \
              or a `Vec`'s `getOr` is defined through `List.getOr`, not through `get`)",
    },
    Lint {
        name: "let-else",
        code: LET_ELSE,
        level: Level::Hint,
        class: FixClass::Convertible,
        looks: "definitions' bodies, and tests",
        fix: Some("Write `let … else`"),
        doc: "a two-arm `match` that is a block's last line (a definition's body, a block's \
              last line or an arm's whole result), with a refutable pattern first whose result \
              is itself a block or another `match`, and `_ => x` second, is `let p := e else \
              x` followed by the rest one level out: the same term",
    },
    Lint {
        name: "memo-applied",
        code: MEMO_APPLIED,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions' bodies, and tests",
        fix: None,
        doc: "`Function.memoiseOn keys f x`, `Function.memoiseBelow n f x` or `Function.memoise \
              f x`, the library's, applied to all their arguments at once (also `x |> \
              Function.memoiseOn keys f`): the table is built on every call, so it costs more \
              than `f x`. Bind `Function.memoiseOn keys f` once, in a `let` outside the loop or \
              a top-level `def`, and call that. No fix: where to hoist it depends on the code. \
              Not in a theorem or a `Prop`-valued definition",
    },
    Lint {
        name: "length-in-loop",
        code: LENGTH_IN_LOOP,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions' bodies",
        fix: None,
        doc: "`xs.length` or `List.length xs`, the library's, inside an argument of a recursive \
              call that passes the parameter `xs` on changed, or of a `foldLeft` step's \
              accumulator: the whole list is walked at every step, so the loop is quadratic. \
              Carry the count down as a parameter. No fix: where the count starts depends on the \
              code. Not a length taken once outside the loop, nor in a theorem or a \
              `Prop`-valued definition",
    },
    Lint {
        name: "split-transaction",
        code: SPLIT_TRANSACTION,
        level: Level::Warning,
        class: FixClass::None,
        looks: "definitions, through the functions they call",
        fix: None,
        doc: "a definition that reads something a library marks as shared (`@[shared.read \
              \"the database\"]`) and then writes it (`@[shared.write …]`) because of what it \
              read, the two not inside one call of the library's `@[shared.whole …]` function \
              (`Sql.transaction`): somebody else may change it in between. Not a write that does \
              the same whatever was read, nor a helper whose every use in its namespace is \
              inside a whole. No fix: how much belongs in the transaction is the author's to say",
    },
    Lint {
        name: "decreasing-redundant",
        code: DECREASING_REDUNDANT,
        level: Level::Hint,
        class: FixClass::None,
        looks: "`decreasing` definitions' recursive calls",
        fix: None,
        doc: "a recursive call's `[decreasing := proof]` that `auto` proves itself, from the guard \
              or facts in scope. No fix: the proof `auto` finds is another term, so dropping the \
              annotation changes the definition's hash",
    },
    Lint {
        name: "literal-division",
        code: LITERAL_DIVISION,
        level: Level::Warning,
        class: FixClass::None,
        looks: "definitions' and theorems' bodies, and tests",
        fix: None,
        doc: "`a / b` of two whole numerals where nothing says the type, so it is `Nat`'s \
              division, which rounds down, and `b` doesn't divide `a`: `7 / 2` is `3`. Not \
              where a type is written (`(7 / 2: Nat)`, a `Nat` parameter), since there the \
              author chose rounding or exactness",
    },
    Lint {
        name: "literal-zero-divisor",
        code: LITERAL_ZERO_DIVISOR,
        level: Level::Warning,
        class: FixClass::None,
        looks: "definitions' bodies, not theorems, `Prop` definitions, proof terms or tests",
        fix: None,
        doc: "a `/` or `%` whose right operand is a written zero, `0` or `0.0`, not in a \
              `test` (which can't take an `@[allow]`, and may pin this rule on purpose), nor in \
              a theorem, a `Prop`-valued definition or a proof term (which state the rule, and \
              compute no value): \
              division is total, so `/ 0` gives `0` on `Nat`, `Int` and `Rat`, and an infinity or the NaN \
              on `Float`; `% 0` gives the dividend on `Nat` and `Int`, and the NaN on `Float`",
    },
    Lint {
        name: "numeral-wraps",
        code: NUMERAL_WRAPS,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions' and theorems' bodies, and tests",
        fix: None,
        doc: "a numeral `k` (or `-k`) at `Mod n`, for a known `n`, with `k` at or past `n`: \
              it is the ring's `ofNat k`, so it wraps, and `(150: Mod 100)` is `50`. Not a \
              numeral below `n`, or at a `Mod n` whose `n` isn't a known number",
    },
    Lint {
        name: "match-or-fail",
        code: MATCH_OR_FAIL,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions' and theorems' bodies, and tests",
        fix: None,
        doc: "a `match h: o with` on an `Option` with `None => Fail.fail msg` and `Some x => rest`, \
              in either order, where `rest` doesn't write `h` and `let x := o.orFail msg` checks \
              in its place: that `let` gives the lines below the fact `o = Some x` unnamed, \
              which `auto` finds. Not where `h` is written in `rest` (even as `[p := h]` or a \
              field's value), on a `Result`, or where the rewritten form doesn't check",
    },
    Lint {
        name: "require-ensure",
        code: REQUIRE_ENSURE,
        level: Level::Hint,
        class: FixClass::None,
        looks: "definitions' and theorems' bodies, and tests",
        fix: None,
        doc: "a `let { proof = h } := Fail.require c msg` where the rest doesn't write `h` and \
              `Fail.ensure c msg` as a line checks in its place: it gives the lines below the \
              fact `c = True` unnamed, which `auto` finds. Not where `h` is written in the \
              rest, or where the rewritten form doesn't check",
    },
    Lint {
        name: "spec-shape",
        code: SPEC_SHAPE,
        level: Level::Warning,
        class: FixClass::None,
        looks: "theorems named `fSpec`",
        fix: None,
        doc: "a theorem named like a spec for a function `f` with effects, which a `let` \
              running `f` uses for a fact, whose statement isn't `Effect.Always … (f …)` \
              (or `Effect.AlwaysIn`): no `let` will use it",
    },
];

impl Lint {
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
                | THEN_UNUSED
                | UNUSED_ABILITY
                | UNUSED_IMPORT
        )
    }
}

pub fn by_name(name: &str) -> Option<&'static Lint> {
    LINTS.iter().find(|l| l.name == name)
}

pub fn by_code(code: &str) -> Option<&'static Lint> {
    LINTS.iter().find(|l| l.code == code)
}

/// The hint for an `@[allow "name"]` written where its lint doesn't fire.
pub(crate) fn allow_unused(name: &str, span: Span) -> Diagnostic {
    Diagnostic::hint(
        ALLOW_UNUSED,
        format!("`{name}` doesn't fire here, so this allows nothing"),
    )
    .with_label(span, format!("`{name}` finds nothing in this declaration"))
    .with_note("remove the attribute")
}

/// The lint name nearest `name`, for a message about a misspelt one, or that
/// of the lint whose code it is.
pub fn nearest(name: &str) -> Option<&'static str> {
    if let Some(lint) = by_code(name) {
        return Some(lint.name);
    }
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
    if e.some_none_arms(alts) {
        return Some(MATCH_SOME);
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
        if is_ctor(last_body, Builtin::False) {
            return Some(MATCHES);
        }
    }
    Some(MATCH_LAMBDA)
}

/// Which of `match-some` and `matches` the alternatives `(patterns, guard,
/// body)` of a definition are, if either. `matches`: each but the last is any
/// result, the last is `_ => False`. `match-some`: each is `p => Some e`,
/// the last `_ => None`: the one shape whose clause form keeps the
/// definition's equations (a `None` arm elsewhere changes them). None has a
/// guard, and each matches on one value. A clause
/// lambda written as a definition's body has the same alternatives, but the
/// `Some`s and the last one have no text there (empty spans): those are left
/// alone.
fn definition_alts_kind(
    e: &Elaborator,
    alts: &[(&Pattern, bool, Option<&Expr>, Span)],
) -> Option<&'static str> {
    let ((last_pattern, _, last_body, last_span), init) = alts.split_last()?;
    if init.is_empty() {
        return None;
    }
    if alts
        .iter()
        .any(|(_, guarded, body, _)| *guarded || body.is_none())
    {
        return None;
    }
    // The clause form leaves out the trailing `_ => None` or `_ => False`,
    // which `match some` and `matches` add back as an arm (or warn
    // `W-MATCH-TOTAL` on when nothing is left for it): one already redundant
    // stays as written.
    if e.lint_redundant_arm(*last_span) {
        return None;
    }
    let last_body = (*last_body)?;
    let is_ctor =
        |expr: &Expr, b: Builtin| matches!(expr, Expr::Var(n) if e.names_builtin_ctor(&n.text, b));
    let written = |expr: &Expr| expr.span().start != expr.span().end;
    let some = |body: Option<&Expr>| matches!(body, Some(Expr::App(f, _)) if is_ctor(f, Builtin::Some) && written(f));
    let trailing = matches!(last_pattern, Pattern::Wildcard(_))
        && written(last_body)
        && is_ctor(last_body, Builtin::None)
        && init.iter().all(|(_, _, body, _)| some(*body));
    if trailing {
        return Some(MATCH_SOME);
    }
    if matches!(last_pattern, Pattern::Wildcard(_))
        && written(last_body)
        && is_ctor(last_body, Builtin::False)
    {
        return Some(MATCHES);
    }
    None
}

/// Whether the type `ty` of a definition ends in `Prop`, after its
/// parameters.
pub(crate) fn result_is_prop(ty: &Expr) -> bool {
    let mut layer = ty;
    loop {
        match layer {
            Expr::Pi { cod, .. } | Expr::Arrow(_, cod) => layer = cod,
            Expr::Prop(_) => return true,
            _ => return false,
        }
    }
}

/// Whether the type `ty` of a definition ends, after its parameters, in an
/// ability row (`{Parse Item} Bool`). `matches` gives a pure `Bool`.
fn result_is_effectful(ty: &Expr) -> bool {
    let mut layer = ty;
    loop {
        match layer {
            Expr::Pi { cod, .. } | Expr::Arrow(_, cod) => layer = cod,
            Expr::Bracketed(inner, _) => layer = inner,
            Expr::Effect(..) => return true,
            _ => return false,
        }
    }
}

fn definition_clause_diagnostic(code: &'static str, span: Span, whole: bool) -> Diagnostic {
    let (message, label, note) = match (code, whole) {
        (MATCH_SOME, true) => (
            "this definition's arms only match: write `:= match some |`",
            "write `:= match some | p => e`, without the `Some`s and the `None` arms",
            "`def f: A → Option B := match some | p => e` is `def f: A → Option B | p => Some e \
             | _ => None`, the same term when `_ => None` is the only `None` arm and the last \
             one, and otherwise a convertible term, so the hash may change (docs/syntax.md, \
             \"Clause lambdas\"); the quick fix \"Write `match some |`\" does it",
        ),
        (MATCH_SOME, false) => (
            "this `match` only gives `Some`s and `None`s: write `x |> match some |`",
            "write `x |> match some | p => e`, without the `Some`s and the `None` arms",
            "`x |> match some | p => e` is `match x with | p => Some e | _ => None` with the \
             match lifted into a helper, and the `None` arms left to its last arm: a \
             convertible term, not the same one, so the hash may change (docs/syntax.md, \
             \"Clause lambdas\"); the quick fix \"Write `match some |`\" does it, and \
             `stitchwort lint --fix` applies it when its trial finds the new term convertible \
             with the old",
        ),
        (_, _) => (
            "this definition's arms only match: write `:= matches |`",
            "write `:= matches | p`, without the last `_ => False`",
            "`def f: A → Bool := matches | p => c` is `def f: A → Bool | p => c | _ => False`, \
             and an alternative with no `=> c` gives `True`: the same term (docs/syntax.md, \
             \"Clause lambdas\"); the quick fix \"Write `matches |`\" does it",
        ),
    };
    let lint = by_code(code).expect("a lint");
    let d = match lint.level {
        Level::Hint => Diagnostic::hint(code, message),
        _ => Diagnostic::warning(code, message),
    };
    d.with_label(span, label).with_note(note)
}

/// What the checker found out while elaborating a declaration that a lint
/// reads back (recorded in `goals::Goals`). They are the facts of one group
/// of declarations checked together (a mutual group's members are checked
/// before any is linted), emptied before the next group is checked
/// ([`Elaborator::forget_lint_facts`]). Each is keyed by where it was
/// written, or by the item, so a member's lints read only its own.
#[derive(Clone, Default)]
pub(crate) struct LintFacts {
    /// The definition a dot call's field name, written at the span, found
    /// by the type of what is before it.
    dots: stitchwort_core::collections::HashMap<Span, stitchwort_core::DefId>,
    /// The `if` conditions that are `Bool`s, not propositions.
    bool_conditions: stitchwort_core::collections::HashSet<Span>,
    /// The `union` and `intersect` calls checked against a `Set`: there `a ∪
    /// b` has its operands' type from what is expected, as the call has.
    set_expected: stitchwort_core::collections::HashSet<Span>,
    /// The calls and record literals written where a `NonEmptyList` was
    /// already expected.
    non_empty_expected: stitchwort_core::collections::HashSet<Span>,
    /// The `VCons`, `VNil` and `Vec.append` calls checked where a `Vec` was
    /// expected, and the constructor patterns matched on a known `Vec`: there
    /// brackets build and match the same term.
    vec_expected: stitchwort_core::collections::HashSet<Span>,
    vec_patterns: stitchwort_core::collections::HashMap<Span, bool>,
    /// The membership shapes (`xs.contains x`, `!xs.contains x`, `s.contains x
    /// = True`) checked where a `Bool` is expected.
    bool_membership: stitchwort_core::collections::HashSet<Span>,
    /// The membership shapes checked, at least once, while the container's
    /// type or the type expected was still unknown: `x ∈ c` there could
    /// elaborate another way (`membership::note_for_lint`).
    open_membership: stitchwort_core::collections::HashSet<Span>,
    /// The binders (their names' spans) of a `∀ (x: T) => x ∈ c → P` or an
    /// `∃` written the long way whose `T` is `c`'s element type.
    foldable: stitchwort_core::collections::HashSet<Span>,
    /// The containers of memberships that elaborated as a list, a
    /// non-empty list, a set, a map's keys or a bag: what `⊆` takes on a
    /// side, recorded as each membership's container is read.
    collections: stitchwort_core::collections::HashSet<Span>,
    /// The lambdas shaped as compositions that `∘` can't write, as they take
    /// or make a proof or one of their functions has a dependent type, or
    /// writes worse, as a call inside another gives a function
    /// ([`note_composition`]).
    no_compositions: stitchwort_core::collections::HashSet<Span>,
    /// The `match h: o with` and `let { proof = h } := Fail.require …` (their
    /// spans) whose rewritten forms check ([`crate::lint_fact_hints`]).
    match_or_fail: stitchwort_core::collections::HashSet<Span>,
    require_ensure: stitchwort_core::collections::HashSet<Span>,
    /// The binders (their names' spans) of an `if h:` that nothing needs
    /// ([`crate::lint_if_name`]).
    if_name_unused: stitchwort_core::collections::HashSet<Span>,
    /// The `False` and `True` constructors (the variable's span) the checker
    /// read as a proposition, `False = True`.
    bool_literal_props: stitchwort_core::collections::HashSet<Span>,
    /// The proofs written as `[decreasing := proof]` that `auto` finds too
    /// ([`crate::decreasing::note_given_proof`]).
    decreasing_redundant: stitchwort_core::collections::HashSet<Span>,
    /// The arms `warn_redundant` found `W-REDUNDANT` on.
    redundant_arms: stitchwort_core::collections::HashSet<Span>,
    /// The plain names listed in an `arithmetic [...]` (the item's span),
    /// whether every check of the tactic proved the goal without the item
    /// as well: an `arithmetic` checked more than once, in another context
    /// each time, needs the item if any of them does.
    arithmetic_items: stitchwort_core::collections::HashMap<Span, bool>,
    /// The same of the listed calls of lemmas, which `arithmetic` doesn't
    /// read from scope.
    arithmetic_lemmas: stitchwort_core::collections::HashMap<Span, bool>,
    /// The `t` of each `cases then t` (its span), whether no case tried it
    /// each time the `cases` was checked: one in another's `t` is checked
    /// once for each case, and needs its own if any of them does.
    thens_unused: stitchwort_core::collections::HashMap<Span, bool>,
    /// The spans of number groups whose type the `Nat` default chose, where a
    /// `/` of two whole numerals may have rounded down.
    nat_defaulted_groups: stitchwort_core::collections::HashSet<Span>,
    /// The type of each `xs.map f` call (by its `map` field's span), as it
    /// stood when the call was elaborated: it may still hold unknowns (a
    /// numeral's type not yet chosen), so it is read once they are solved
    /// ([`Elaborator::settle_lint_map_elements`], for `L-SUM-BY`).
    map_elements: stitchwort_core::collections::HashMap<Span, stitchwort_core::Value>,
    /// The `map` fields (their spans) whose element type turned out `Nat`
    /// ([`Elaborator::settle_lint_map_elements`]).
    nat_maps: stitchwort_core::collections::HashSet<Span>,
    /// The lambdas that only call functions by name, where the row they are
    /// checked in was still unknown: that row, and the abilities the
    /// functions perform ([`note_moved_lambda`]). Read once the row is known
    /// ([`Elaborator::settle_lint_moved_lambdas`]).
    named_calls: stitchwort_core::collections::HashMap<Span, NamedCalls>,
    /// Those whose row turned out to have more in it than the functions
    /// perform.
    moved_lambdas: stitchwort_core::collections::HashSet<Span>,
    /// The numerals at a `Mod n` at or past its size, which wrap, with the
    /// value each wraps to.
    numeral_wraps: stitchwort_core::collections::HashMap<Span, BigUint>,
    /// What the ability checker moved into a row with no variable: the
    /// item being checked, the row's abilities (sorted), how many lambdas
    /// deep the row is ([`crate::check::Ctx::fn_depth`]), and an ability a
    /// computation moved into it has ([`Elaborator::note_lint_performed`]).
    /// A definition's body performs what went into its own row, at depth 0
    /// ([`crate::lint_unused_ability`]).
    performed: stitchwort_core::collections::HashSet<Performed>,
    /// The nests of `trans` in the bodies being checked, which
    /// `L-PROOF-CHAIN` reports, and the `calc` each can be written as
    /// ([`crate::proof_chain::note_calc`]): what the last check of it found.
    nests: stitchwort_core::collections::HashMap<Span, Option<String>>,
    /// What was newly noted, in order, so that an attempt undone
    /// ([`crate::undo::Snapshot`]) takes back what it noted: facts are about
    /// the elaboration that is kept. `open_membership` is outside it, since
    /// it means "at least once".
    log: Vec<Noted>,
}

/// One change to [`LintFacts`], with what it replaced.
#[derive(Clone)]
enum Noted {
    Dot(Span, Option<stitchwort_core::DefId>),
    BoolCondition(Span),
    SetExpected(Span),
    NonEmptyExpected(Span),
    VecExpected(Span),
    VecPattern(Span, Option<bool>),
    BoolMembership(Span),
    Foldable(Span),
    Collection(Span),
    NoComposition(Span),
    DecreasingRedundant(Span),
    RedundantArm(Span),
    IfNameUnused(Span),
    MatchOrFail(Span),
    RequireEnsure(Span),
    BoolLiteralProp(Span),
    ArithmeticItem(Span, Option<bool>),
    ArithmeticLemma(Span, Option<bool>),
    ThenUnused(Span, Option<bool>),
    NatDefaultedGroup(Span),
    MapElement(Span, Option<stitchwort_core::Value>),
    NumeralWraps(Span, Option<BigUint>),
    NamedCalls(Span, Option<NamedCalls>),
    Performed(Performed),
}

/// One entry of [`LintFacts::named_calls`]: the row, and the abilities, if
/// they were found within a hint's steps.
type NamedCalls = (stitchwort_core::Value, Option<Box<[usize]>>);

/// One entry of [`LintFacts::performed`].
type Performed = (Option<usize>, Box<[usize]>, usize, usize);

impl LintFacts {
    /// How many changes have been noted, to return to with [`Self::undo_to`].
    pub(crate) fn mark(&self) -> usize {
        self.log.len()
    }

    /// Takes back every change noted after the first `len`.
    pub(crate) fn undo_to(&mut self, len: usize) {
        while self.log.len() > len {
            match self.log.pop().expect("longer than len") {
                Noted::Dot(s, old) => restore_entry(&mut self.dots, s, old),
                Noted::BoolCondition(s) => {
                    self.bool_conditions.remove(&s);
                }
                Noted::SetExpected(s) => {
                    self.set_expected.remove(&s);
                }
                Noted::NonEmptyExpected(s) => {
                    self.non_empty_expected.remove(&s);
                }
                Noted::VecExpected(s) => {
                    self.vec_expected.remove(&s);
                }
                Noted::VecPattern(s, old) => restore_entry(&mut self.vec_patterns, s, old),
                Noted::BoolMembership(s) => {
                    self.bool_membership.remove(&s);
                }
                Noted::Foldable(s) => {
                    self.foldable.remove(&s);
                }
                Noted::Collection(s) => {
                    self.collections.remove(&s);
                }
                Noted::NoComposition(s) => {
                    self.no_compositions.remove(&s);
                }
                Noted::DecreasingRedundant(s) => {
                    self.decreasing_redundant.remove(&s);
                }
                Noted::RedundantArm(s) => {
                    self.redundant_arms.remove(&s);
                }
                Noted::IfNameUnused(s) => {
                    self.if_name_unused.remove(&s);
                }
                Noted::MatchOrFail(s) => {
                    self.match_or_fail.remove(&s);
                }
                Noted::RequireEnsure(s) => {
                    self.require_ensure.remove(&s);
                }
                Noted::BoolLiteralProp(s) => {
                    self.bool_literal_props.remove(&s);
                }
                Noted::ArithmeticItem(s, old) => restore_entry(&mut self.arithmetic_items, s, old),
                Noted::ArithmeticLemma(s, old) => {
                    restore_entry(&mut self.arithmetic_lemmas, s, old)
                }
                Noted::ThenUnused(s, old) => restore_entry(&mut self.thens_unused, s, old),
                Noted::NatDefaultedGroup(s) => {
                    self.nat_defaulted_groups.remove(&s);
                }
                Noted::MapElement(s, old) => restore_entry(&mut self.map_elements, s, old),
                Noted::NumeralWraps(s, old) => restore_entry(&mut self.numeral_wraps, s, old),
                Noted::NamedCalls(s, old) => restore_entry(&mut self.named_calls, s, old),
                Noted::Performed(entry) => {
                    self.performed.remove(&entry);
                }
            }
        }
    }

    /// Adds `span` to a set, logged if it wasn't there.
    fn add(
        set: &mut stitchwort_core::collections::HashSet<Span>,
        log: &mut Vec<Noted>,
        span: Span,
        entry: fn(Span) -> Noted,
    ) {
        if set.insert(span) {
            log.push(entry(span));
        }
    }
}

fn restore_entry<V>(
    map: &mut stitchwort_core::collections::HashMap<Span, V>,
    span: Span,
    old: Option<V>,
) {
    match old {
        Some(v) => map.insert(span, v),
        None => map.remove(&span),
    };
}

/// Whether `STITCHWORT_LINTS` leaves lints on (read once). It is part of
/// the check cache's key (`Elaborator::modes`): entries hold the lints.
pub(crate) fn lints_switch() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| stitchwort_core::env_flag::env_flag_or("STITCHWORT_LINTS", true))
}

impl Elaborator {
    /// The definition a dot call's field name written at `field` found, by the
    /// type of what is before it.
    #[cfg(test)]
    pub(crate) fn lint_dot(&self, field: Span) -> Option<stitchwort_core::DefId> {
        self.goals.borrow().lint_facts.dots.get(&field).copied()
    }

    /// Whether `name`, written here, is the built-in constructor `b`.
    pub(crate) fn names_builtin_ctor(&self, name: &str, b: Builtin) -> bool {
        let Some(want) = self.kernel.env.registry().ctor(b) else {
            return false;
        };
        matches!(
            self.resolve(name),
            Resolved::Found { global: Global::Ctor(d, i), rest, .. }
                if rest.is_empty() && (d, i) == want
        )
    }

    /// The clause-lambda lints of a definition that is not one itself: its
    /// own arms `| p => Some e … | _ => None` (a definition over one
    /// argument, which `:= match some | p => e` writes), or a body that is
    /// only `match x with` of that shape, `x` a parameter or a field of
    /// one (`x |> match some | p => e`). Not a theorem, a recursive
    /// definition, or arms with a guard.
    pub(crate) fn definition_clause_lints(
        &self,
        signature: &stitchwort_syntax::ast::Decl,
        equations: &[stitchwort_syntax::ast::Decl],
    ) -> Vec<Diagnostic> {
        use stitchwort_syntax::ast::Decl;
        let Decl::Signature {
            name,
            theorem: false,
            instance: false,
            decreasing: None,
            span: signature_span,
            ty,
            ..
        } = signature
        else {
            return Vec::new();
        };
        let Some(Decl::Equation {
            span: last_span, ..
        }) = equations.last()
        else {
            return Vec::new();
        };
        let last_segment = name.text.rsplit('.').next().unwrap_or("");
        let rhss: Vec<&Expr> = equations
            .iter()
            .filter_map(|eq| match eq {
                Decl::Equation { rhs, .. } => rhs.as_ref(),
                _ => None,
            })
            .collect();
        let recursive = rhss.iter().any(|rhs| {
            free_names_of(rhs).iter().any(|r| match r {
                Ref::Name(n) => n.text.rsplit('.').next() == Some(last_segment),
                Ref::Dot(_, field, _) => field.rsplit('.').next() == Some(last_segment),
            })
        });
        if recursive {
            return Vec::new();
        }
        let mut arms = Vec::new();
        let mut header_len = None;
        for eq in equations {
            let Decl::Equation {
                patterns,
                guard,
                rhs,
                arm: Some(h),
                span,
                ..
            } = eq
            else {
                arms.clear();
                break;
            };
            if header_len.is_some_and(|prior| prior != *h) || patterns.len() != h + 1 {
                arms.clear();
                break;
            }
            header_len = Some(*h);
            arms.push((&patterns[*h], guard.is_some(), rhs.as_ref(), *span));
        }
        // `matches` checks a pure `Bool`: a `Prop` whose conditions it can't
        // decide, or an effectful result, stays a `match`.
        let prop = result_is_prop(ty) || result_is_effectful(ty);
        if equations.len() == arms.len()
            && let Some(code) = definition_alts_kind(self, &arms)
            && !(prop && code == MATCHES)
        {
            let span = signature_span.to(*last_span);
            return vec![definition_clause_diagnostic(code, span, true)];
        }
        // A body that is one `match` on a parameter stays as it is: lifting it
        // into `x |> matches |` changes the definition's equations, which
        // proofs unfold (`L-MATCH-SOME` leaves it alone for the same reason).
        Vec::new()
    }

    fn recording_facts(&self) -> bool {
        self.lints_reach_here()
    }

    /// Whether the code being elaborated is a program's, or the core's or a
    /// library file's under `stitchwort lint --std`.
    fn lints_reach_here(&self) -> bool {
        if self.library_stack_is_empty() && !self.unit.loading_prelude {
            true
        } else {
            // A library file loads as the prelude does (`Unit::nested`).
            self.options.library_lints
        }
    }

    /// The field written at `field` found the definition `id`.
    pub(crate) fn note_lint_dot(&self, field: Span, id: stitchwort_core::DefId) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            let old = facts.dots.insert(field, id);
            facts.log.push(Noted::Dot(field, old));
        }
    }

    /// The `union` or `intersect` call written at `call` was checked against
    /// a `Set`.
    pub(crate) fn note_lint_set_expected(&self, call: Span) {
        if self.recording_facts() {
            {
                let facts = &mut self.goals.borrow_mut().lint_facts;
                LintFacts::add(
                    &mut facts.set_expected,
                    &mut facts.log,
                    call,
                    Noted::SetExpected,
                );
            }
        }
    }

    /// The call or record written at `call` was checked against a `NonEmptyList`.
    pub(crate) fn note_lint_non_empty_expected(&self, call: Span) {
        if self.recording_facts() {
            {
                let facts = &mut self.goals.borrow_mut().lint_facts;
                LintFacts::add(
                    &mut facts.non_empty_expected,
                    &mut facts.log,
                    call,
                    Noted::NonEmptyExpected,
                );
            }
        }
    }

    /// The call written at `call` was checked against a `Vec`.
    pub(crate) fn note_lint_vec_expected(&self, call: Span) {
        if self.recording_facts() {
            {
                let facts = &mut self.goals.borrow_mut().lint_facts;
                LintFacts::add(
                    &mut facts.vec_expected,
                    &mut facts.log,
                    call,
                    Noted::VecExpected,
                );
            }
        }
    }

    /// The constructor pattern written at `pattern` matches a `Vec`, whose
    /// type was known there. Only a `VNil` or a `VCons` of two explicit
    /// arguments: one with `[n := k]` has no bracket form.
    pub(crate) fn note_lint_vec_pattern(&self, pattern: Span, nil: bool) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            let old = facts.vec_patterns.insert(pattern, nil);
            facts.log.push(Noted::VecPattern(pattern, old));
        }
    }

    /// The membership shape written at `span` was checked against a `Bool`.
    pub(crate) fn note_lint_bool_membership(&self, span: Span) {
        if self.recording_facts() {
            {
                let facts = &mut self.goals.borrow_mut().lint_facts;
                LintFacts::add(
                    &mut facts.bool_membership,
                    &mut facts.log,
                    span,
                    Noted::BoolMembership,
                );
            }
        }
    }

    /// The membership shape written at `span` was checked while its
    /// container's type, or the type expected, was unknown.
    pub(crate) fn note_lint_open_membership(&self, span: Span) {
        if self.recording_facts() {
            (self.goals.borrow_mut().lint_facts.open_membership).insert(span);
        }
    }

    /// How many lint facts have been noted, for [`crate::undo::Snapshot`].
    pub(crate) fn pending_lint_facts(&self) -> usize {
        self.goals.borrow().lint_facts.mark()
    }

    /// Forgets the lint facts noted after the first `len`: their attempt
    /// was undone.
    pub(crate) fn drop_lint_facts_since(&self, len: usize) {
        self.goals.borrow_mut().lint_facts.undo_to(len);
    }

    /// The ability checker moved a computation performing `abilities` into
    /// a row with no variable whose abilities are `row`, `depth` lambdas
    /// deep, in the item being checked.
    pub(crate) fn note_lint_performed(&self, row: &[usize], abilities: &[usize], depth: usize) {
        if !self.recording_facts() || abilities.is_empty() {
            return;
        }
        let mut key: Box<[usize]> = row.into();
        key.sort_unstable();
        let item = self.unit.module.item;
        let facts = &mut self.goals.borrow_mut().lint_facts;
        for &ability in abilities {
            let entry = (item, key.clone(), depth, ability);
            if facts.performed.insert(entry.clone()) {
                facts.log.push(Noted::Performed(entry));
            }
        }
    }

    /// The abilities the item being checked moved into a row with no
    /// variable whose abilities are `row`, `depth` lambdas deep. An entry
    /// noted while no item was known counts for every item.
    pub(crate) fn lint_performed(
        &self,
        row: &[usize],
        depth: usize,
    ) -> stitchwort_core::collections::HashSet<usize> {
        let mut key = row.to_vec();
        key.sort_unstable();
        let item = self.unit.module.item;
        (self.goals.borrow().lint_facts.performed.iter())
            .filter(|(at, into, d, _)| {
                (at.is_none() || *at == item) && **into == *key && *d == depth
            })
            .map(|(_, _, _, ability)| *ability)
            .collect()
    }

    /// The bodies `equations` are checked next: which nests of `trans` in
    /// them to look at as they are.
    pub(crate) fn look_for_nests(&self, equations: &[stitchwort_syntax::ast::Decl]) {
        if self.recording_facts() {
            let nests = crate::proof_chain::nests(equations);
            let facts = &mut self.goals.borrow_mut().lint_facts;
            facts.nests.extend(nests.iter().map(|e| (e.span(), None)));
        }
    }

    /// Whether the expression at `span` is one of those nests.
    pub(crate) fn reports_nest(&self, span: Span) -> bool {
        self.goals.borrow().lint_facts.nests.contains_key(&span)
    }

    /// The `calc` that the nest at `span` can be written as, if one was found.
    pub(crate) fn note_lint_calc(&self, span: Span, calc: Option<String>) {
        (self.goals.borrow_mut().lint_facts.nests).insert(span, calc);
    }

    /// Takes what [`Self::note_lint_calc`] noted for the nest at `span`.
    pub(crate) fn take_lint_calc(&self, span: Span) -> Option<String> {
        (self.goals.borrow_mut().lint_facts.nests).remove(&span)?
    }

    /// Forgets every fact noted for lints: the group they were for is
    /// linted, or another is about to be checked.
    pub(crate) fn forget_lint_facts(&self) {
        self.goals.borrow_mut().lint_facts = LintFacts::default();
    }

    /// Whether facts for lints are being recorded here.
    pub(crate) fn lints_record_facts(&self) -> bool {
        self.recording_facts()
    }

    /// The binder named at `name` has the type `c`'s elements have.
    pub(crate) fn note_lint_foldable(&self, name: Span) {
        if self.recording_facts() {
            {
                let facts = &mut self.goals.borrow_mut().lint_facts;
                LintFacts::add(&mut facts.foldable, &mut facts.log, name, Noted::Foldable);
            }
        }
    }

    /// The membership container written at `span` is a list, a non-empty
    /// list, a set, a map's keys or a bag: a side `⊆` takes.
    pub(crate) fn note_lint_collection(&self, span: Span) {
        if self.recording_facts() {
            {
                let facts = &mut self.goals.borrow_mut().lint_facts;
                LintFacts::add(
                    &mut facts.collections,
                    &mut facts.log,
                    span,
                    Noted::Collection,
                );
            }
        }
    }

    /// The `[decreasing := proof]` argument whose proof is written at `proof`
    /// is one `auto` finds as well.
    pub(crate) fn note_lint_decreasing_redundant(&self, proof: Span) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            LintFacts::add(
                &mut facts.decreasing_redundant,
                &mut facts.log,
                proof,
                Noted::DecreasingRedundant,
            );
        }
    }

    /// Whether lint facts are being recorded for the code being checked.
    pub(crate) fn records_lint_facts(&self) -> bool {
        self.recording_facts()
    }

    /// The arm at `span` is never chosen (`W-REDUNDANT`).
    pub(crate) fn note_lint_redundant_arm(&self, span: Span) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            LintFacts::add(
                &mut facts.redundant_arms,
                &mut facts.log,
                span,
                Noted::RedundantArm,
            );
        }
    }

    /// Whether the arm at `span` is never chosen.
    fn lint_redundant_arm(&self, span: Span) -> bool {
        self.goals
            .borrow()
            .lint_facts
            .redundant_arms
            .contains(&span)
    }

    /// The named `match` at `span` is `let x := o.orFail m` too.
    pub(crate) fn note_lint_match_or_fail(&self, span: Span) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            LintFacts::add(
                &mut facts.match_or_fail,
                &mut facts.log,
                span,
                Noted::MatchOrFail,
            );
        }
    }

    /// The `let { proof = h } := Fail.require …` at `span` is `Fail.ensure …`
    /// too.
    pub(crate) fn note_lint_require_ensure(&self, span: Span) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            LintFacts::add(
                &mut facts.require_ensure,
                &mut facts.log,
                span,
                Noted::RequireEnsure,
            );
        }
    }

    /// The `if h:` whose name `h` is written at `binder` needs no name.
    pub(crate) fn note_lint_if_name(&self, binder: Span) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            LintFacts::add(
                &mut facts.if_name_unused,
                &mut facts.log,
                binder,
                Noted::IfNameUnused,
            );
        }
    }

    /// The `Bool` constructor written at `at` was read as a proposition.
    pub(crate) fn note_lint_bool_literal_prop(&self, at: Span) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            LintFacts::add(
                &mut facts.bool_literal_props,
                &mut facts.log,
                at,
                Noted::BoolLiteralProp,
            );
        }
    }

    /// The plain name listed in an `arithmetic [...]` at `item` was, in this
    /// check of the tactic, `redundant` (the goal is proved without it) or
    /// needed.
    pub(crate) fn note_lint_arithmetic_item(&self, item: Span, redundant: bool) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            let old = facts.arithmetic_items.get(&item).copied();
            facts
                .arithmetic_items
                .insert(item, old.unwrap_or(true) && redundant);
            facts.log.push(Noted::ArithmeticItem(item, old));
        }
    }

    /// [`Self::note_lint_arithmetic_item`] for a lemma's call listed there.
    pub(crate) fn note_lint_arithmetic_lemma(&self, item: Span, unused: bool) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            let old = facts.arithmetic_lemmas.get(&item).copied();
            facts
                .arithmetic_lemmas
                .insert(item, old.unwrap_or(true) && unused);
            facts.log.push(Noted::ArithmeticLemma(item, old));
        }
    }

    /// The `t` written at `body` was, in this check of its `cases then t`,
    /// `unused` (no case tried it) or tried.
    pub(crate) fn note_lint_then_unused(&self, body: Span, unused: bool) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            let old = facts.thens_unused.get(&body).copied();
            facts
                .thens_unused
                .insert(body, old.unwrap_or(true) && unused);
            facts.log.push(Noted::ThenUnused(body, old));
        }
    }

    /// The lambda written at `lambda` is shaped as a composition and has none to
    /// suggest.
    fn note_lint_no_composition(&self, lambda: Span) {
        if self.recording_facts() {
            {
                let facts = &mut self.goals.borrow_mut().lint_facts;
                LintFacts::add(
                    &mut facts.no_compositions,
                    &mut facts.log,
                    lambda,
                    Noted::NoComposition,
                );
            }
        }
    }

    /// The `if` condition written at `cond` is a `Bool`.
    pub(crate) fn note_lint_bool_condition(&self, cond: Span) {
        if self.recording_facts() {
            {
                let facts = &mut self.goals.borrow_mut().lint_facts;
                LintFacts::add(
                    &mut facts.bool_conditions,
                    &mut facts.log,
                    cond,
                    Noted::BoolCondition,
                );
            }
        }
    }

    /// The number group at `span` was made `Nat` by the default, since
    /// nothing said its type (`numbers::NumberGroup::apply_default`).
    pub(crate) fn note_lint_nat_defaulted_group(&self, span: Span) {
        if self.recording_facts() {
            {
                let facts = &mut self.goals.borrow_mut().lint_facts;
                LintFacts::add(
                    &mut facts.nat_defaulted_groups,
                    &mut facts.log,
                    span,
                    Noted::NatDefaultedGroup,
                );
            }
        }
    }

    /// The `map` call whose field is written at `field` has type `ty`.
    pub(crate) fn note_lint_map_element(&self, field: Span, ty: &stitchwort_core::Value) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            let old = facts.map_elements.insert(field, ty.clone());
            facts.log.push(Noted::MapElement(field, old));
        }
    }

    /// Forgets the element types noted by a declaration part that failed
    /// before [`Elaborator::finish`] read them: they hold unknowns of a
    /// metavariable store about to be reset, which the next part's `finish`
    /// would look up in its own.
    pub(crate) fn drop_lint_map_elements(&self) {
        self.goals.borrow_mut().lint_facts.map_elements.clear();
    }

    /// Reads the element types of the lists the `map`s made, while their
    /// metavariables are still solved (the end of a declaration part): those
    /// that are `Nat` are kept, the rest forgotten.
    pub(crate) fn settle_lint_map_elements(&self) {
        let elements = std::mem::take(&mut self.goals.borrow_mut().lint_facts.map_elements);
        if elements.is_empty() {
            return;
        }
        let Some(nat) = self.kernel.env.registry().data(Builtin::Nat) else {
            return;
        };
        let ev = self.ev();
        let nats: Vec<Span> = elements
            .into_iter()
            .filter(|(_, ty)| list_of_nats(&ev, nat, ty.clone()))
            .map(|(field, _)| field)
            .collect();
        self.goals.borrow_mut().lint_facts.nat_maps.extend(nats);
    }

    /// The lambda written at `lambda`, checked in `row`, only calls functions
    /// that perform `abilities`.
    fn note_lint_named_calls(
        &self,
        lambda: Span,
        row: &stitchwort_core::Value,
        abilities: Option<&[usize]>,
    ) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            let old = (facts.named_calls).insert(lambda, (row.clone(), abilities.map(Into::into)));
            facts.log.push(Noted::NamedCalls(lambda, old));
        }
    }

    /// Forgets the rows [`Elaborator::note_lint_named_calls`] noted, as
    /// [`Elaborator::drop_lint_map_elements`] does the element types.
    pub(crate) fn drop_lint_moved_lambdas(&self) {
        self.goals.borrow_mut().lint_facts.named_calls.clear();
    }

    /// Reads those rows while their unknowns are still solved (the end of a
    /// declaration part), and keeps the lambdas whose row has more in it than
    /// the functions they call perform, or may have.
    pub(crate) fn settle_lint_moved_lambdas(&self) {
        let calls = std::mem::take(&mut self.goals.borrow_mut().lint_facts.named_calls);
        for (lambda, (row, abilities)) in calls {
            let moved = abilities.is_none_or(|abilities| {
                crate::effects::has_more_than(self, lambda, &row, &abilities)
            });
            let facts = &mut self.goals.borrow_mut().lint_facts;
            match moved {
                true => facts.moved_lambdas.insert(lambda),
                false => facts.moved_lambdas.remove(&lambda),
            };
        }
    }

    /// The numeral written at `span` is at a `Mod n` and at or past its size,
    /// so it is `value` (`numbers::ring_literal`).
    pub(crate) fn note_lint_numeral_wraps(&self, span: Span, value: BigUint) {
        if self.recording_facts() {
            let facts = &mut self.goals.borrow_mut().lint_facts;
            let old = facts.numeral_wraps.insert(span, value);
            facts.log.push(Noted::NumeralWraps(span, old));
        }
    }

    /// Whether `expr` names the built-in constructor `b`.
    fn is_ctor_expr(&self, expr: &Expr, b: Builtin) -> bool {
        matches!(expr, Expr::Var(n) if self.names_builtin_ctor(&n.text, b))
    }

    /// Whether `name`, written here, is the library's definition `key`
    /// (`Set.fromList`), not a program's own of the same name.
    pub(crate) fn names_library_def(&self, name: &str, key: &str) -> bool {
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
    pub(crate) fn field_is_library_def(&self, field: Span, key: &str) -> bool {
        let Some((_, Global::Def(want), _)) =
            self.scope.entry(&format!("{}.{key}", crate::scope::STD))
        else {
            return false;
        };
        self.goals.borrow().lint_facts.dots.get(&field) == Some(&want)
    }

    /// The arguments of `List.range a b`, if `expr` is a call of the
    /// library's.
    fn range_call<'a>(&self, expr: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
        let Expr::App(f, end) = expr else {
            return None;
        };
        let Expr::App(head, start) = &**f else {
            return None;
        };
        let Expr::Var(n) = &**head else {
            return None;
        };
        (n.text.ends_with("range")
            && self.names_library_def(&n.text, "List.range")
            && self.range_syntax_loadable())
        .then_some((&**start, &**end))
    }

    /// Whether the file being checked may write `a ..< b`. A program may. A
    /// library file may only where it already loads `Int/Range.sw` (its
    /// index entry's edges, which a file writing a range gets): one that
    /// doesn't either sits below that file (a cycle) or writes
    /// `List.range` so that every program importing it doesn't pay for the
    /// range's file (`List/Toolkit.sw`'s `…CongRange` lemmas, SW-6934).
    fn range_syntax_loadable(&self) -> bool {
        let (Some(file), Some(index)) = (self.scope.loading, self.library_index()) else {
            return true;
        };
        index
            .owner(&crate::module::RANGE[1].text)
            .is_some_and(|range| index.files[file].edges.contains(&range))
    }

    /// The arguments of `List.rangeFrom count start`, if `expr` is a call of
    /// the library's: the count first.
    fn range_from_call<'a>(&self, expr: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
        let Expr::App(f, start) = expr else {
            return None;
        };
        let Expr::App(head, count) = &**f else {
            return None;
        };
        let Expr::Var(n) = &**head else {
            return None;
        };
        (n.text.ends_with("rangeFrom") && self.names_library_def(&n.text, "List.rangeFrom"))
            .then_some((&**count, &**start))
    }

    /// The start and end of `List.rangeFrom (b - a) a`, which is `a ..< b`
    /// by unfolding `List.range` (the count is the end less the start, and
    /// the start is the same expression): a convertible rewrite, not the
    /// same term. Any other `List.rangeFrom` has no range.
    fn range_from_range<'a>(&self, expr: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
        let (count, start) = self.range_from_call(expr)?;
        range_from_ends(count, start).filter(|_| self.range_syntax_loadable())
    }

    /// `a / b` of two whole numerals in a number group whose type the `Nat`
    /// default chose, with `b` not dividing `a`: `Nat`'s division rounds
    /// down, so the value is not the fraction `a / b` (D4000).
    fn literal_division(&self, left: &Expr, right: &Expr, op: Span) -> Option<Diagnostic> {
        let (Expr::Num(a, _), Expr::Num(b, _)) = (left, right) else {
            return None;
        };
        // `7 / 0` is the zero-divisor lint's.
        if b == &BigUint::default() {
            return None;
        }
        if !(self.goals.borrow().lint_facts.nat_defaulted_groups.iter())
            .any(|group| group.start <= op.start && op.end <= group.end)
        {
            return None;
        }
        let quotient = a / b;
        if &quotient * b == *a {
            return None;
        }
        Some(
            Diagnostic::warning(
                LITERAL_DIVISION,
                format!("`{a} / {b}` is `Nat` division, which rounds down to `{quotient}`"),
            )
            .with_label(
                left.span().to(right.span()),
                "nothing here says the type, so it is `Nat`'s division",
            )
            .with_note(format!(
                "for an exact fraction write `({a} / {b}: Rat)`; to say floor division is \
                 meant, write `({a} / {b}: Nat)`"
            )),
        )
    }

    /// A numeral at `Mod n` at or past `n`, which the ring's `ofNat` wraps
    /// (D4002): `(150: Mod 100)` is `50`.
    fn numeral_wraps(&self, expr: &Expr) -> Option<Diagnostic> {
        let written = match expr {
            Expr::Num(k, _) => k.to_string(),
            Expr::Neg(inner, _, _) if let Expr::Num(k, _) = &**inner => format!("-{k}"),
            _ => return None,
        };
        let value = (self.goals.borrow().lint_facts.numeral_wraps)
            .get(&expr.span())?
            .clone();
        Some(
            Diagnostic::hint(
                NUMERAL_WRAPS,
                format!("`{written}` wraps around to `{value}` here"),
            )
            .with_label(
                expr.span(),
                "a numeral at `Mod n` is wrapped into 0 to n - 1",
            )
            .with_note(match expr {
                Expr::Num(..) => {
                    format!("write `{value}`, or `Mod.ofNat {written}` to say the wrap is meant")
                }
                _ => format!("write `{value}`"),
            }),
        )
    }

    /// `NonEmptyList.singleton x`, or a record `{ head = x, tail = [..] }`,
    /// written where a `NonEmptyList` was already expected: there `[x]` and
    /// `[x, ..]` build the same value.
    fn singleton_call(&self, expr: &Expr) -> Option<Diagnostic> {
        if !(self.goals.borrow().lint_facts.non_empty_expected).contains(&expr.span()) {
            return None;
        }
        if non_empty_record(expr).is_some() {
            return Some(
                Diagnostic::hint(
                    NONEMPTY_BRACKETS,
                    "write the record `{ head = x, tail = [..] }` as the list literal `[x, ..]`",
                )
                .with_label(
                    expr.span(),
                    "a `NonEmptyList` is expected here, so `[x, ..]` builds one",
                )
                .with_note(
                    "a list literal where a `NonEmptyList` is expected is one (D2396), with the \
                     same head and tail: the same term; the quick fix \"Write brackets\" does it",
                ),
            );
        }
        let Expr::App(f, _) = expr else {
            return None;
        };
        let Expr::Var(n) = &**f else {
            return None;
        };
        if !n.text.ends_with("singleton")
            || !self.names_library_def(&n.text, "NonEmptyList.singleton")
        {
            return None;
        }
        Some(
            Diagnostic::hint(
                NONEMPTY_BRACKETS,
                "write `NonEmptyList.singleton x` as the list literal `[x]`",
            )
            .with_label(
                expr.span(),
                "a `NonEmptyList` is expected here, so `[x]` builds one",
            )
            .with_note(
                "a list literal where a `NonEmptyList` is expected is one (D2396); where nothing \
                 says which list, `[x]` is a `List`, so only a call that is already checked \
                 against a `NonEmptyList` is flagged; the quick fix \"Write brackets\" does it",
            ),
        )
    }

    /// `VCons x xs`, `VNil` or `Vec.append u v`, written where a `Vec` was
    /// already expected: the list literal `[x, ..xs]`, `[]` or `[..u, ..v]`
    /// builds the same term. Not a `VCons` that is a function, or one that
    /// names its length.
    ///
    /// `tails` collects the last arguments of every `VCons x t` seen: a tail is
    /// part of its chain, and where the chain is not flagged (no `Vec`
    /// expected of it) the tail alone is not worth a hint.
    fn vec_brackets_call(
        &self,
        expr: &Expr,
        receiver: bool,
        tails: &mut stitchwort_core::collections::HashSet<*const Expr>,
        site_name: Option<&str>,
    ) -> Option<Diagnostic> {
        let vec = self.kernel.env.registry().loaded_data(Builtin::Vec)?;
        let mut args = Vec::new();
        let mut head = expr;
        while let Expr::App(f, a) = head {
            args.push(&**a);
            head = f;
        }
        if let Expr::List(items, _) = expr {
            for item in items {
                if let Expr::Spread(source, _) = item {
                    tails.insert(strip_brackets(source) as *const Expr);
                }
            }
        }
        let Expr::Var(n) = head else {
            return None;
        };
        let ctor = match self.resolve(&n.text) {
            Resolved::Found {
                global: Global::Ctor(d, i),
                rest,
                ..
            } if rest.is_empty() && d == vec => Some(i),
            _ => None,
        };
        // Parts of a chain, which one hint covers: the tail of a `VCons`, the
        // list a `Vec.append` adds, and the operand of a spread, which is not
        // checked against a `Vec` by brackets (a spread's source is inferred).
        // Not in the file that defines `Vec.append`, where no spread can use it.
        let appended = ctor.is_none()
            && args.len() == 2
            && self
                .kernel
                .env
                .registry()
                .loaded_def(Builtin::VecAppend)
                .is_some()
            && n.text.ends_with("append")
            && self.names_library_def(&n.text, "Vec.append");
        match (ctor, args.as_slice()) {
            (Some(1), [tail, _]) => {
                tails.insert(strip_brackets(tail) as *const Expr);
            }
            (_, [added, _]) if appended => {
                tails.insert(strip_brackets(added) as *const Expr);
            }
            _ => {}
        }
        // `Vec.append (VCons a VNil) v` has no bracket form of the same term.
        if appended
            && let [_, first] = args.as_slice()
            && self.is_vec_chain(strip_brackets(first), vec)
        {
            return None;
        }
        if receiver
            || tails.contains(&(expr as *const Expr))
            || !(self.goals.borrow().lint_facts.vec_expected).contains(&expr.span())
            || args.iter().any(|a| matches!(a, Expr::NamedArg(..)))
        {
            return None;
        }
        let (message, label) = match (ctor, args.len()) {
            (Some(0), 0) => (
                "write `VNil` as the list literal `[]`",
                "a `Vec` is expected here, so `[]` builds one",
            ),
            // The chain's end may be a `Vec.append`, which the literal
            // writes as a spread: not where that isn't usable yet, such as
            // in `Vec.append`'s own definition.
            (Some(1), 2)
                if self.chain_ends_in_append(expr)
                    && !self.replacement_usable("Vec.append", site_name) =>
            {
                return None;
            }
            (Some(1), 2) => (
                "write `VCons x xs` as the list literal `[x, ..xs]`",
                "a `Vec` is expected here, so `[x, ..xs]` builds one",
            ),
            (None, 2) if appended => (
                "write `Vec.append u v` as the list literal `[..u, ..v]`",
                "a `Vec` is expected here, so `[..u, ..v]` builds one",
            ),
            _ => return None,
        };
        Some(vec_brackets_diagnostic(expr.span(), message, label))
    }

    /// Whether the `VCons` chain `expr` ends in a `Vec.append u v` call.
    fn chain_ends_in_append(&self, expr: &Expr) -> bool {
        let mut e = strip_brackets(expr);
        loop {
            let mut args = Vec::new();
            let mut head = e;
            while let Expr::App(f, a) = head {
                args.push(&**a);
                head = f;
            }
            let Expr::Var(n) = head else {
                return false;
            };
            match args.as_slice() {
                [tail, _] if n.text.rsplit('.').next() == Some("VCons") => {
                    e = strip_brackets(tail);
                }
                [_, _] => {
                    return n.text.ends_with("append")
                        && self.names_library_def(&n.text, "Vec.append");
                }
                _ => return false,
            }
        }
    }

    /// Whether `expr` is a `VCons` or `VNil` call, or a list literal.
    fn is_vec_chain(&self, expr: &Expr, vec: stitchwort_core::DataId) -> bool {
        let mut head = expr;
        while let Expr::App(f, _) = head {
            head = f;
        }
        match head {
            Expr::List(..) => true,
            Expr::Var(n) => matches!(
                self.resolve(&n.text),
                Resolved::Found { global: Global::Ctor(d, _), rest, .. }
                    if rest.is_empty() && d == vec
            ),
            _ => false,
        }
    }

    /// Whether the library name `key`, which a hint would have the code
    /// write, can be written at the declaration `site` (SW-6839). Not where
    /// that rewrite would be circular or wouldn't elaborate: in the
    /// definition of `key` itself, or in a declaration `key` is built on
    /// (it is declared after this one, in the same file or a later one,
    /// or in a file that needs the one being loaded, or isn't final yet).
    /// Outside the library everything is declared.
    pub(crate) fn replacement_usable(&self, key: &str, site_name: Option<&str>) -> bool {
        if self.library_stack_is_empty() && !self.unit.loading_prelude {
            return true;
        }
        if site_name == Some(key) {
            return false;
        }
        match self.scope.entry(&format!("{}.{key}", crate::scope::STD)) {
            Some((_, Global::Def(id), _)) => {
                self.kernel.def(id).state() == stitchwort_core::globals::State::Final
            }
            // A file not loaded yet, unless it needs the one being loaded
            // (its own file and the files it builds on come first). The core
            // is checked before any library file is loaded.
            Some((_, Global::Pending(at, _), _)) => {
                let (Some(lib), Some(loading)) = (&self.session.library, self.scope.loading) else {
                    return false;
                };
                !self.unit.loading_prelude
                    && !lib
                        .index
                        .closure(&std::collections::BTreeSet::from([at.file]), &|_| false)
                        .contains(&loading)
            }
            _ => false,
        }
    }

    /// The library name the hint `d` suggests writing, for the hints whose
    /// rewrite goes through one.
    fn hint_replacement(d: &Diagnostic) -> Option<&'static str> {
        let on = |text: &str| d.message.contains(text);
        Some(match d.code {
            COMPOSE => "Function.compose",
            OR_FAIL if on("a `Result`") => "Result.orFail",
            OR_FAIL => "Option.orFail",
            TO_SET if on("xs.toMap") => "List.toMap",
            TO_SET => "List.toSet",
            GET_OR => "Map.getOr",
            PRODUCT_BY if on("`NonEmptyList`") => "NonEmptyList.productBy",
            PRODUCT_BY => "List.productBy",
            FLAT_MAP if on("`NonEmptyList`") => "NonEmptyList.flatMap",
            FLAT_MAP => "List.flatMap",
            NON_EMPTY_METHOD => NON_EMPTY_METHODS
                .iter()
                .find(|(_, _, key)| on(&format!("`{key}`")))
                .map(|(_, _, key)| *key)?,
            INSERT_NEW => "Set.insertNew",
            MEMBERSHIP_LIST => "List.decMem",
            VEC_BRACKETS if on("Vec.append") => "Vec.append",
            SET_OPERATOR if on("union") => "Set.instUnion",
            SET_OPERATOR => "Set.instIntersect",
            FOLD if on("List.length") => "List.length",
            FOLD if on("left fold") => "List.foldLeft",
            FOLD if on("right fold") => "List.foldRight",
            _ => return None,
        })
    }

    /// Drops the hints among `found` whose replacement can't be written
    /// at `site_name`'s declaration (`replacement_usable`).
    pub(crate) fn drop_unusable_replacements(
        &self,
        found: &mut Vec<Diagnostic>,
        site_name: Option<&str>,
    ) {
        found.retain(|d| {
            // `NonEmptyList.fToList` says `NonEmptyList.f` is `List.f` on
            // `xs.toList`: that is its statement.
            if d.code == NON_EMPTY_METHOD
                && let (Some(key), Some(site)) = (Self::hint_replacement(d), site_name)
                && site.strip_prefix(key) == Some("ToList")
            {
                return false;
            }
            Self::hint_replacement(d).is_none_or(|key| self.replacement_usable(key, site_name))
        });
    }

    /// `a.union b`, `Set.union a b` or their `intersect` forms, checked
    /// against a `Set` and naming the library's: `a ∪ b` is the same term.
    fn set_operator_call(&self, expr: &Expr) -> Option<Diagnostic> {
        let call = set_operator_parts(expr)?;
        if !(self.goals.borrow().lint_facts.set_expected).contains(&expr.span()) {
            return None;
        }
        let (key, symbol, written) = if call.union {
            ("Set.union", "∪", "a.union b")
        } else {
            ("Set.intersect", "∩", "a.intersect b")
        };
        let names_set = if call.dotted {
            self.field_is_library_def(call.head.span, key)
        } else {
            self.names_library_def(&call.head.text, key)
        };
        if !names_set {
            return None;
        }
        Some(
            Diagnostic::hint(
                SET_OPERATOR,
                format!("write `{written}` as `a {symbol} b`"),
            )
            .with_label(expr.span(), format!("`a {symbol} b` says this shorter"))
            .with_note(format!(
                "on two sets `a {symbol} b` is `{key} a b`, the same term (D3931); the quick fix \
                 \"Write {symbol}\" does it"
            )),
        )
    }

    /// Which library `contains` the call of a membership names, if any:
    /// `Set.contains`, `Map.contains`, `Bag.contains`, `BiMap.contains` or
    /// `List.contains`.
    fn contains_owner(&self, m: &Membership) -> Option<Container> {
        [
            (Container::Set, "Set.contains"),
            (Container::Map, "Map.contains"),
            (Container::Bag, "Bag.contains"),
            (Container::BiMap, "BiMap.contains"),
            (Container::List, "List.contains"),
        ]
        .into_iter()
        .find(|(_, key)| {
            if m.dotted {
                self.field_is_library_def(m.head.span, key)
            } else {
                m.head.text.ends_with("contains") && self.names_library_def(&m.head.text, key)
            }
        })
        .map(|(c, _)| c)
    }

    /// The membership lint for `expr`, written the long way: `List.Mem x
    /// xs`; a set's, a map's, a bag's or a bimap's `s.contains x = True`; a
    /// `Bool` test `s.contains x` on a set, a map, a bag or a bimap (the same
    /// term as `x ∈ s`), or on a list (convertible: `x ∈ xs` there is decided
    /// by `List.decMem`); each also under `!`. Whether a `contains` is a
    /// `Bool` test is the checker's note, since `x ∈ s` is a proposition where
    /// nothing asks for a `Bool`. A `contains` checked while its container's
    /// type or the type expected was unknown is left alone: `∈` would not wait
    /// for them as the call does, and would be another term.
    fn membership_lint(&self, m: &Membership, expr: &Expr) -> Option<Diagnostic> {
        if matches!(
            strip_brackets(m.container),
            Expr::Binary(BinOp::Range | BinOp::RangeThrough, ..)
        ) {
            // `x in a ..< b` as a `Bool` is `List.inRange`, another term.
            return None;
        }
        if matches!(strip_brackets(m.container), Expr::Record { .. }) {
            // `x ∈ { head = x, tail = rest }` has no type for the record
            // to be read at, which the long spelling's argument gives it.
            return None;
        }
        // `x ∈ xs` on a list uses the instance that decides it, so in the
        // library it can't be written in the declarations that instance
        // depends on (or in its own group): they are checked first, and it
        // isn't final yet.
        let decided_by_final = |key: &str| {
            self.library_stack_is_empty()
                || matches!(
                    self.scope.entry(&format!("{}.{key}", crate::scope::STD)),
                    Some((_, Global::Def(id), _))
                        if self.kernel.def(id).state() == stitchwort_core::globals::State::Final
                )
        };
        let list_like = match m.form {
            MemberForm::Mem => {
                if self.names_library_def(&m.head.text, "NonEmptyList.Mem") {
                    Some("NonEmptyList.decMem")
                } else {
                    Some("List.decMem")
                }
            }
            _ => (self.contains_owner(m) == Some(Container::List)).then_some("List.decMem"),
        };
        if list_like.is_some_and(|key| !decided_by_final(key)) {
            return None;
        }
        if m.form != MemberForm::Mem
            && (self.goals.borrow().lint_facts.open_membership).contains(&expr.span())
        {
            return None;
        }
        let as_bool = (self.goals.borrow().lint_facts.bool_membership).contains(&expr.span());
        let owner = self.contains_owner(m);
        let (code, written) = match m.form {
            MemberForm::Mem => {
                if !m.head.text.ends_with("Mem") {
                    return None;
                }
                if self.names_library_def(&m.head.text, "List.Mem") {
                    (MEMBERSHIP, "List.Mem x xs")
                } else if self.names_library_def(&m.head.text, "NonEmptyList.Mem") {
                    (MEMBERSHIP, "NonEmptyList.Mem x xs")
                } else {
                    return None;
                }
            }
            MemberForm::ContainsTrue => {
                if as_bool || owner? == Container::List {
                    // `xs.contains x = True` is not `List.Mem x xs`; they
                    // are equal by `List.memContains`.
                    return None;
                }
                (MEMBERSHIP, "c.contains x = True")
            }
            MemberForm::Contains => {
                if !as_bool {
                    return None;
                }
                match owner? {
                    Container::List => (MEMBERSHIP_LIST, "c.contains x"),
                    _ => (MEMBERSHIP, "c.contains x"),
                }
            }
        };
        let (op, written) = if m.negated {
            (
                "∉",
                match m.form {
                    MemberForm::Mem if written.starts_with("NonEmpty") => "¬NonEmptyList.Mem x xs",
                    MemberForm::Mem => "¬List.Mem x xs",
                    MemberForm::ContainsTrue => "!(c.contains x = True)",
                    MemberForm::Contains => "!c.contains x",
                },
            )
        } else {
            ("∈", written)
        };
        let message = format!("write `{written}` as `x {op} c`");
        let d = Diagnostic::hint(code, message)
            .with_label(expr.span(), format!("`x {op} c` says this shorter"));
        Some(if code == MEMBERSHIP_LIST {
            d.with_note(
                "`x ∈ xs` on a list is `List.Mem x xs`, which a `Bool` test decides by \
                 `List.decMem`, whose test is `xs.contains x`: the same value, not the same term; \
                 the quick fix \"Write ∈\" does it",
            )
        } else {
            d.with_note(
                "`x ∈ c` is `List.Mem x c` on a list (`NonEmptyList.Mem x c` on a non-empty one), and `c.contains x = True` on a set, a map, a \
                 bag or a bimap, where a `Bool` is expected `c.contains x`: the same term \
                 (docs/syntax.md, \"Logic notation\"); the quick fix \"Write ∈\" does it",
            )
        })
    }

    /// The membership lint at `expr`, unless it is part of one already
    /// reported (or looked at) or the function of a longer call. `seen` holds
    /// those expressions and the functions of calls.
    fn membership_at(
        &self,
        expr: &Expr,
        seen: &mut stitchwort_core::collections::HashSet<*const Expr>,
        found: &mut Vec<Diagnostic>,
    ) {
        if let Expr::App(f, _) = expr {
            seen.insert(&**f as *const Expr);
        }
        if seen.contains(&(expr as *const Expr)) {
            return;
        }
        if let Some(m) = membership_parts(expr) {
            seen.extend(m.inner.iter().copied());
            found.extend(self.membership_lint(&m, expr));
        }
    }

    /// The bounded-quantifier hint at `expr`, a `∀` or an `∃` written with
    /// its membership premise after its variable.
    fn bounded_forall_at(&self, expr: &Expr) -> Option<Diagnostic> {
        let fold = bounded_fold(expr)?;
        let plain = fold.ty.is_none()
            || self
                .goals
                .borrow()
                .lint_facts
                .foldable
                .contains(&fold.name.span);
        let (quantifier, joiner) = match expr {
            Expr::Pi { .. } => ("∀", "→"),
            _ => ("∃", "∧"),
        };
        let (short, label) = if plain {
            ("(x ∈ c)", "`(x ∈ c)` says this shorter")
        } else {
            (
                "((x: T) ∈ c)",
                "`((x: T) ∈ c)` says this shorter, keeping the binder's type",
            )
        };
        let note = if plain {
            format!(
                "the same term: `{quantifier} (x ∈ c) => P` is `{quantifier} (x: T) => x ∈ c {joiner} P`, \
                 and the goal prints it that way too (docs/syntax.md, \"Logic notation\"); the \
                 quick fix \"Write ∀ (x ∈ c)\" does it"
            )
        } else {
            "the written type is not the element type `c` would give, so `((x: T) ∈ c)` keeps it: \
             the same term (docs/syntax.md, \"Logic notation\"); the quick fix \"Write ∀ (x ∈ c)\" \
             does it"
                .to_string()
        };
        Some(
            Diagnostic::hint(
                BOUNDED_FORALL,
                format!(
                    "write `{quantifier} (x: T) => x ∈ c {joiner} P` as `{quantifier} {short} => P`"
                ),
            )
            .with_label(fold.span, label)
            .with_note(note),
        )
    }

    /// The subset hint at `expr`: a written `∀ (x ∈ a) => x ∈ b` whose
    /// sides elaborated as collections, which `a ⊆ b` says shorter, as the
    /// same term. `chained` holds the binders after the first of a `∀` run,
    /// which the fix would have to keep as it folds the last into `⊆`.
    fn subset_lint_at(
        &self,
        expr: &Expr,
        chained: &stitchwort_core::collections::HashSet<*const Expr>,
    ) -> Option<Diagnostic> {
        if chained.contains(&(expr as *const Expr)) {
            return None;
        }
        let fold = subset_fold(expr)?;
        let (left, right) = {
            let facts = self.goals.borrow();
            (
                facts.lint_facts.collections.contains(&fold.left.span()),
                facts.lint_facts.collections.contains(&fold.right.span()),
            )
        };
        if !(left && right) {
            return None;
        }
        Some(
            Diagnostic::hint(SUBSET, "write `∀ (x ∈ a) => x ∈ b` as `a ⊆ b`")
                .with_label(fold.span, "`a ⊆ b` says this shorter")
                .with_note(
                    "`a ⊆ b` is `∀ (x ∈ a) => x ∈ b`, the same term, so every hash is kept \
                     (docs/syntax.md, \"Logic notation\"); the quick fix \"Write ⊆\" does it",
                ),
        )
    }

    /// `L-BOOL-FALSE-PROP` on `expr`, a `False` or `True` the checker read as
    /// a proposition.
    fn bool_literal_prop_at(&self, expr: &Expr) -> Option<Diagnostic> {
        let Expr::Var(n) = expr else {
            return None;
        };
        let noted = self
            .goals
            .borrow()
            .lint_facts
            .bool_literal_props
            .contains(&n.span);
        (noted && matches!(&*n.text, "False" | "True"))
            .then(|| bool_false_prop_diagnostic(&n.text, n.span))
    }

    /// The membership and `False`-as-proposition lints in a declaration's
    /// statement, which the other lints don't read.
    fn signature_membership(
        &self,
        site: &Site,
        seen: &mut stitchwort_core::collections::HashSet<*const Expr>,
    ) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        let mut stack: Vec<&Expr> = site.signature.into_iter().collect();
        let mut children = Vec::new();
        // The binders after the first of the same `∀`, which no `a ⊆ b`
        // replaces alone.
        let mut chained = stitchwort_core::collections::HashSet::default();
        while let Some(expr) = stack.pop() {
            let from = found.len();
            self.membership_at(expr, seen, &mut found);
            if site.theorem {
                drop_membership_list(&mut found, from);
            }
            found.extend(self.bounded_forall_at(expr));
            if let Expr::Pi { cod, span, .. } = expr
                && matches!(&**cod, Expr::Pi { span: inner, .. } if inner == span)
            {
                chained.insert(&**cod as *const Expr);
            }
            found.extend(self.subset_lint_at(expr, &chained));
            // A theorem's statement only: in a `Prop`-valued definition a
            // `Bool` literal is an idiom its proofs compute through.
            if site.theorem {
                found.extend(self.bool_literal_prop_at(expr));
            }
            children.clear();
            sub_expressions(expr, &mut children);
            stack.extend(children.iter().copied());
        }
        found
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

    /// The `nat-order` hint for `cond`, an `if`'s condition or a guard: the
    /// library's `Nat.leq a b` compared with `True` or `False`.
    fn nat_order_condition(&self, cond: &Expr) -> Option<Diagnostic> {
        let cond = strip_brackets(cond);
        let Expr::Binary(BinOp::Eq, l, r, _) = cond else {
            return None;
        };
        let truth = if self.is_ctor_expr(strip_brackets(r), Builtin::True) {
            true
        } else if self.is_ctor_expr(strip_brackets(r), Builtin::False) {
            false
        } else {
            return None;
        };
        let (head, args) = call_parts(strip_brackets(l));
        let Expr::Var(name) = head else {
            return None;
        };
        if args.len() != 2
            || !name.text.ends_with("leq")
            || !self.names_library_def(&name.text, "Nat.leq")
        {
            return None;
        }
        let (written, shorter) = if truth {
            ("Nat.leq a b = True", "a ≤ b")
        } else {
            ("Nat.leq a b = False", "b < a")
        };
        Some(
            Diagnostic::hint(
                NAT_ORDER,
                format!("write the condition `{written}` as `{shorter}`"),
            )
            .with_label(cond.span(), format!("`{shorter}` says this shorter"))
            .with_note(
                "`a ≤ b` is `Nat.leq a b = True` as a proposition, but a condition on it is \
                 decided by another instance, so this is not the same term and has no quick fix",
            ),
        )
    }

    /// `L-ARITHMETIC-REDUNDANT` on the `arithmetic [...]` at `span`, if the
    /// checker found items of `facts` it can do without, or if the list is
    /// written with none.
    fn arithmetic_redundant(&self, facts: &[Expr], span: Span) -> Option<Diagnostic> {
        if facts.is_empty() {
            // `arithmetic` and `arithmetic []` are the same tree but for the span.
            return (span.range().len() > "arithmetic".len()).then(|| {
                Diagnostic::hint(
                    ARITHMETIC_REDUNDANT,
                    "`arithmetic []` is `arithmetic`".to_string(),
                )
                .with_label(span, "this list gives no facts")
                .with_note("`arithmetic` reads every hypothesis in scope, with or without a list")
            });
        }
        let noted = self.goals.borrow();
        let flagged = |noted: &stitchwort_core::collections::HashMap<Span, bool>| {
            (facts.iter().enumerate())
                .filter(|(_, f)| noted.get(&f.span()) == Some(&true))
                .collect::<Vec<(usize, &Expr)>>()
        };
        let items = flagged(&noted.lint_facts.arithmetic_items);
        let unused = flagged(&noted.lint_facts.arithmetic_lemmas);
        if items.is_empty() {
            return arithmetic_unused_diagnostic(&unused, span);
        }
        fn name(f: &Expr) -> String {
            let mut fields = Vec::new();
            let mut receiver = f;
            while let Expr::Field(inner, field, _) = receiver {
                fields.push(&*field.text);
                receiver = inner;
            }
            let mut name = match receiver {
                Expr::Var(n) => n.text.to_string(),
                _ => String::new(),
            };
            for field in fields.into_iter().rev() {
                name.push('.');
                name.push_str(field);
            }
            name
        }
        let first = name(items[0].1);
        let message = if items.len() == 1 {
            format!("`arithmetic` already reads `{first}` from scope")
        } else {
            let names: Vec<String> = items
                .iter()
                .map(|(_, f)| format!("`{}`", name(f)))
                .collect();
            format!("`arithmetic` already reads {} from scope", names.join(", "))
        };
        let mut d = Diagnostic::hint(ARITHMETIC_REDUNDANT, message)
            .with_label(span, "these facts are in scope without being listed");
        for (i, f) in &items {
            d = d.with_label(f.span(), format!("`{}` (item {})", name(f), i + 1));
        }
        for (i, f) in &unused {
            d = d.with_label(f.span(), format!("not used either (item {})", i + 1));
        }
        Some(d.with_note(
            "`arithmetic` reads every hypothesis in scope; the goal is proved without these \
             items too. The quick fix drops them (an emptied list becomes plain `arithmetic`); \
             it changes the proof, not the statement",
        ))
    }

    /// The lints that fire on `expr` itself, not on what it holds.
    /// `whole_body`: `expr` is a definition's whole body (or one equation's),
    /// whose fixes would change the equations `f.eq.*` that proofs rewrite with.
    fn expression_lints(
        &self,
        expr: &Expr,
        site: &Site,
        bind_rest: bool,
        whole_body: bool,
    ) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        if let Some(d) = self.numeral_wraps(expr) {
            found.push(d);
        }
        if let Expr::NamedArg(name, value, _, stitchwort_syntax::ast::Bracket::Square) = expr
            && &*name.text == "decreasing"
            && self
                .goals
                .borrow()
                .lint_facts
                .decreasing_redundant
                .contains(&value.span())
        {
            found.push(
                Diagnostic::hint(
                    DECREASING_REDUNDANT,
                    "the checker proves this recursive call decreases itself: drop `[decreasing := …]`"
                        .to_string(),
                )
                .with_label(expr.span(), "`auto` finds a proof of this")
                .with_note(
                    "the proof `auto` finds from the guard or facts in scope is another term than \
                     the one written, so there is no quick fix: dropping the annotation changes \
                     the definition's hash",
                ),
            );
        }
        if let Expr::Cases {
            body: Some(body), ..
        } = expr
            && (self.goals.borrow().lint_facts.thens_unused).get(&body.span()) == Some(&true)
        {
            found.push(then_unused_diagnostic(body.span()));
        }
        if let Expr::Match { span, .. } = expr {
            let facts = self.goals.borrow();
            if facts.lint_facts.match_or_fail.contains(span) {
                found.push(match_or_fail_diagnostic(*span));
            }
            if facts.lint_facts.require_ensure.contains(span) {
                found.push(require_ensure_diagnostic(*span));
            }
        }
        let named_if = match expr {
            Expr::If {
                binder: Some(h),
                then,
                otherwise,
                ..
            } => Some((h, then, otherwise)),
            // As on the nested form, whichever its reading: below a step
            // the name isn't in scope, so it's unused there too.
            Expr::IfLine {
                binder: Some(h),
                then,
                rest,
                ..
            } => Some((h, then, rest)),
            _ => None,
        };
        if let Some((h, then, otherwise)) = named_if
            && self
                .goals
                .borrow()
                .lint_facts
                .if_name_unused
                .contains(&h.span)
            && let Some(lists) = crate::lint_if_name::if_name_uses(h, then, otherwise)
        {
            found.push(if_name_unused_diagnostic(h, &lists));
            // That lint's fix drops `h` from these lists itself, so the
            // `arithmetic` lint leaves the items alone.
            let mut facts = self.goals.borrow_mut();
            for list in &lists {
                for &i in &list.names {
                    facts.lint_facts.arithmetic_items.remove(&list.facts[i]);
                }
            }
        }
        if let Expr::Omega { facts, span } = expr
            && let Some(d) = self.arithmetic_redundant(facts, *span)
        {
            found.push(d);
        }
        match expr {
            Expr::If { cond, .. } | Expr::IfLine { cond, .. } => {
                found.extend(self.nat_order_condition(cond))
            }
            Expr::Field(receiver, method, _)
                if stitchwort_syntax::ast::generator_method(&method.text).is_some() =>
            {
                if let Expr::Field(source, to_list, _) = strip_brackets(receiver)
                    && to_list.text == "toList"
                    && self.field_is_library_def(to_list.span, "NonEmptyList.toList")
                {
                    found.push(generator_to_list_diagnostic(source.span().to(to_list.span)));
                }
            }
            Expr::Match {
                scrutinees,
                alts,
                kind: MatchKind::Lambda,
                ..
            } if alts.len() == 1 => {
                // A lambda's parameter written as a pattern is a hidden
                // variable matched against it; the variable's span is the
                // brackets' when the tuple pattern has a pair of its own.
                for (scrutinee, pattern) in scrutinees.iter().zip(&alts[0].patterns) {
                    if matches!(pattern, Pattern::Tuple(..))
                        && matches!(&scrutinee.expr, Expr::Var(n) if n.text.starts_with("%arg")
                            && n.span != pattern.span())
                    {
                        found.push(lambda_brackets_diagnostic(scrutinee.expr.span()));
                    }
                }
            }
            Expr::Match { alts, .. } => {
                for alt in alts {
                    if let Some(guard) = &alt.guard
                        && guard.repeats.is_empty()
                    {
                        found.extend(self.nat_order_condition(&guard.cond));
                    }
                }
            }
            _ => {}
        }
        // A theorem and a `Prop`-valued definition say what is true, not how
        // fast it is computed: the form they state is the one proofs unfold.
        let statement = site.theorem || site.signature.is_some_and(result_is_prop);
        match expr {
            Expr::App(f, arg) => {
                if let Expr::Var(n) = &**f
                    && !statement
                    && !matches!(**arg, Expr::List(..) | Expr::NamedArg(..))
                    && let Some(what) = self.list_conversion(&n.text)
                {
                    found.push(to_set_diagnostic(what, expr.span()));
                }
                found.extend(self.sum_by(expr, statement));
                found.extend(self.product_by(expr, statement));
                found.extend(self.flat_map(expr, statement));
                found.extend(self.get_or(expr, statement));
                found.extend(self.non_empty_method(expr));
                found.extend(self.memo_applied(expr, 0, statement));
            }
            Expr::Pipe(lhs, rhs) => {
                if let Expr::Var(n) = &**rhs
                    && !statement
                    && !matches!(**lhs, Expr::List(..))
                    && let Some(what) = self.list_conversion(&n.text)
                {
                    found.push(to_set_diagnostic(what, n.span));
                }
                if let Some(d) = self.to_set_to_list(expr) {
                    found.push(d);
                }
                found.extend(self.sum_by(expr, statement));
                found.extend(self.product_by(expr, statement));
                found.extend(self.flat_map(expr, statement));
                found.extend(self.get_or(expr, statement));
                found.extend(self.non_empty_method(expr));
                found.extend(self.memo_applied(rhs, 1, statement));
            }
            Expr::Field(..) => {
                if let Some(d) = self.to_set_to_list(expr) {
                    found.push(d);
                }
                found.extend(self.non_empty_method(expr));
                found.extend(self.sum_by(expr, statement));
                found.extend(self.product_by(expr, statement));
                found.extend(self.flat_map(expr, statement));
            }
            Expr::List(items, _) => {
                for item in items {
                    if let Expr::Spread(inner, span) = item
                        && let Some(c) = conditional_parts(inner)
                        && c.span != *span
                    {
                        found.push(conditional_item_diagnostic(*span));
                    }
                }
            }
            Expr::Binary(BinOp::Append, l, r, _) => {
                // The conditional on the right only: `(if c then [x] else []) ++ ys`
                // elaborates its left side without the list type expected, and
                // `[if c => x, ..ys]` with it, which gives another term.
                // A `++` chain whose last operand is conditional has a lint of
                // its own, which this fix would overlap.
                let skipped = match strip_brackets(l) {
                    Expr::List(..) => true,
                    Expr::Binary(BinOp::Append, _, last, _) => conditional_parts(last).is_some(),
                    other => conditional_parts(other).is_some(),
                };
                let fits = conditional_parts(r).is_some() && !skipped;
                if fits {
                    found.push(conditional_item_diagnostic(l.span().to(r.span())));
                }
            }
            Expr::Binary(BinOp::Div, l, r, op) => {
                if let Some(d) = self.literal_division(l, r, *op) {
                    found.push(d);
                }
                if !site.test
                    && let Some(d) = literal_zero_divisor_diagnostic(r, BinOp::Div)
                {
                    found.push(d);
                }
            }
            Expr::Binary(BinOp::Mod, _, r, _) => {
                if !site.test
                    && let Some(d) = literal_zero_divisor_diagnostic(r, BinOp::Mod)
                {
                    found.push(d);
                }
            }
            // The rest of a `let p <- e` block starts at its pattern, like a
            // written lambda, but nobody wrote it as one.
            Expr::Lam(..)
                if !bind_rest
                    && !(self.goals.borrow().lint_facts.moved_lambdas).contains(&expr.span()) =>
            {
                if let Some(d) = method_section_diagnostic(expr) {
                    found.push(d);
                }
                if !(self.goals.borrow().lint_facts.no_compositions).contains(&expr.span())
                    && let Some(d) = composition_diagnostic(expr)
                {
                    found.push(d);
                }
            }
            Expr::Match { .. } => {
                if !whole_body && let Some(flat) = self.option_map_kind(expr, site) {
                    found.push(option_map_diagnostic(flat, expr.span()));
                }
                if !whole_body && let Some(result) = self.or_fail_kind(expr) {
                    found.push(or_fail_diagnostic(result, expr.span()));
                }
            }
            Expr::Binary(BinOp::EqEq, l, r, _) => {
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

    /// The comprehension `expr` is, where the list functions it calls are
    /// the library's.
    fn comprehension_nest<'a>(
        &self,
        expr: &'a Expr,
    ) -> Option<crate::lint_comprehension::Comprehension<'a>> {
        use crate::lint_comprehension::{Head, ListFn, comprehension};
        let is_library = |which: ListFn, head: Head| {
            let key = match which {
                ListFn::Map => "List.map",
                ListFn::FlatMap => "List.flatMap",
                ListFn::FilterMap => "List.filterMap",
            };
            match head {
                Head::Field(at) => self.field_is_library_def(at, key),
                Head::Name(name) => self.names_library_def(name, key),
            }
        };
        comprehension(expr, &is_library, &|e, b| self.is_ctor_expr(e, b))
    }

    /// The block `expr` is, if it reads a `List` with `let p <- xs`: its
    /// arrows in a row, the `let p := e` lines between them, and what its
    /// last line is (`arrow-list`).
    fn arrow_list(&self, expr: &Expr) -> Option<ArrowList> {
        let mut found = ArrowList {
            generators: 0,
            guards: 0,
            end: ArrowEnd::Other,
            inner: Vec::new(),
        };
        let mut at = expr;
        loop {
            match at {
                Expr::App(head, function)
                    if let Expr::Field(_, field, _) = &**head
                        && field.text == stitchwort_syntax::ast::BIND
                        && self.field_is_library_def(field.span, "List.flatMap") =>
                {
                    let crate::lint_comprehension::Function::Plain { body, .. } =
                        crate::lint_comprehension::function(function, &|e, b| {
                            self.is_ctor_expr(e, b)
                        })?
                    else {
                        return None;
                    };
                    if found.generators > 0 {
                        found.inner.push(at as *const Expr);
                    }
                    found.generators += 1;
                    at = body;
                }
                Expr::Let { body, .. } if found.generators > 0 => at = body,
                _ => break,
            }
        }
        if found.generators == 0 {
            return None;
        }
        // `if c then rest else []` is a guard, as in a comprehension's
        // lowering; a `[r]` left is the result.
        while let Expr::If {
            binder: None,
            then,
            otherwise,
            ..
        } = at
            && matches!(&**otherwise, Expr::List(items, _) if items.is_empty())
        {
            found.guards += 1;
            at = then;
        }
        if let Expr::List(items, _) = at
            && let [item] = &items[..]
            && !matches!(item, Expr::Spread(..))
        {
            found.end = ArrowEnd::Single;
        }
        Some(found)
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

    /// `xs.toSet.toList`, `xs |> .toSet |> .toList` or `(xs.toSet).toList`,
    /// with both names the library's: a list turned into a set and straight
    /// back, which sorts it and removes its duplicates.
    fn to_set_to_list(&self, expr: &Expr) -> Option<Diagnostic> {
        let (to_list, mid) = dot_step(expr)?;
        if !self.field_is_library_def(to_list.span, "Set.toList") {
            return None;
        }
        let (to_set, _) = dot_step(strip_brackets(mid))?;
        if !self.field_is_library_def(to_set.span, "List.toSet") {
            return None;
        }
        Some(to_set_to_list_diagnostic(expr.span()))
    }

    /// `xs.toList.f …`, `(xs.toList).f …`, `xs.toList |> .f …` or `List.f
    /// xs.toList …` where `xs` is a `NonEmptyList` and `NonEmptyList.f` is the
    /// same function (`NON_EMPTY_METHODS`, each with a `…ToList` lemma), with
    /// the names the library's.
    fn non_empty_method(&self, expr: &Expr) -> Option<Diagnostic> {
        let call = non_empty_call(expr)?;
        if call.to_list.text != "toList"
            || !self.field_is_library_def(call.to_list.span, "NonEmptyList.toList")
        {
            return None;
        }
        let name = call.method.text.rsplit('.').next()?;
        let (list_key, non_empty_key) = match NON_EMPTY_METHODS
            .iter()
            .find(|(table_name, ..)| *table_name == name)
        {
            Some((_, list_key, non_empty_key)) => (list_key.to_string(), non_empty_key.to_string()),
            None => return None,
        };
        let library = match call.form {
            NonEmptyForm::Prefix => self.names_library_def(&call.method.text, &list_key),
            NonEmptyForm::Dot | NonEmptyForm::Pipe => {
                self.field_is_library_def(call.method.span, &list_key)
            }
        };
        library.then(|| non_empty_method_diagnostic(expr.span(), name, &non_empty_key))
    }

    /// `xs.map f |> .sum`, `(xs.map f).sum`, `xs |> .map f |> .sum`,
    /// `List.sum (xs.map f)` or `xs.map f |> List.sum` with `map` and `sum`
    /// the library's, of one type: a `List`, a `NonEmptyList` or a `Vec`. A
    /// `Set`'s `map` collapses duplicates, so it is not here. `statement`
    /// says the declaration is a theorem or a `Prop`-valued definition, where
    /// the form is what proofs unfold and nothing is computed.
    fn sum_by(&self, expr: &Expr, statement: bool) -> Option<Diagnostic> {
        if statement {
            return None;
        }
        let SumByCall {
            sum,
            map,
            dotted,
            map_dotted,
            receiver,
            function,
            ..
        } = sum_by_parts(expr)?;
        let ok = [
            ("List.map", "List.sum"),
            ("NonEmptyList.map", "NonEmptyList.sum"),
            ("Vec.map", "Vec.sum"),
        ]
        .iter()
        .any(|(m, s)| {
            (if map_dotted {
                self.field_is_library_def(map.span, m)
            } else {
                self.names_library_def(&map.text, m)
            }) && if dotted {
                self.field_is_library_def(sum.span, s)
            } else {
                self.names_library_def(&sum.text, s)
            }
        });
        // The list of a `Set` or a `Map`: for a `Nat` sum they have a
        // `sumBy` of their own. The checker notes when the `map` made a list
        // of `Nat`s; without that the fix keeps the list, which works for any
        // number type.
        let container = dot_step(strip_brackets(receiver)).and_then(|(to_list, _)| {
            if to_list.text != "toList" {
                None
            } else if self.field_is_library_def(to_list.span, "Set.toList") {
                Some(SumByContainer::Set)
            } else if self.field_is_library_def(to_list.span, "Map.toList") {
                Some(SumByContainer::Map)
            } else {
                None
            }
        });
        let nat = map_dotted
            && container.is_some()
            && self.goals.borrow().lint_facts.nat_maps.contains(&map.span);
        // A `Map`'s own `sumBy` needs a lambda over the pair's parts; any
        // other function keeps the list in the fix.
        let map_lambda = matches!(
            strip_brackets(function),
            Expr::Lam(names, _, _)
                if matches!(&names[..], [n] if n.text != stitchwort_syntax::ast::SECTION)
        );
        ok.then(|| sum_by_diagnostic(expr.span(), container, nat, map_lambda))
    }

    /// `xs.map f |> .product`, `(xs.map f).product`, `xs |> .map f |>
    /// .product`, `List.product (xs.map f)` or `xs.map f |> List.product`
    /// with `map` and `product` the library's, of one type: a `List` or a
    /// `NonEmptyList`. `statement` is as for `sum_by`.
    fn product_by(&self, expr: &Expr, statement: bool) -> Option<Diagnostic> {
        if statement {
            return None;
        }
        let SumByCall {
            sum: product,
            map,
            dotted,
            map_dotted,
            ..
        } = product_by_parts(expr)?;
        [
            ("List.map", "List.product", false),
            ("NonEmptyList.map", "NonEmptyList.product", true),
        ]
        .iter()
        .find(|(m, p, _)| {
            (if map_dotted {
                self.field_is_library_def(map.span, m)
            } else {
                self.names_library_def(&map.text, m)
            }) && if dotted {
                self.field_is_library_def(product.span, p)
            } else {
                self.names_library_def(&product.text, p)
            }
        })
        .map(|(_, _, non_empty)| product_by_diagnostic(expr.span(), *non_empty))
    }

    /// `xs.map f |> .concat`, `(xs.map f).concat`, `xs |> .map f |>
    /// .concat`, `List.concat (xs.map f)` or `xs.map f |> List.concat` with
    /// `map` and `concat` the library's, of one type: a `List` or a
    /// `NonEmptyList`. With a `map` that performs abilities it says the same:
    /// `flatMap` calls `f` on the same elements in the same order, and joining
    /// performs nothing. `statement` is as for `sum_by`.
    fn flat_map(&self, expr: &Expr, statement: bool) -> Option<Diagnostic> {
        if statement {
            return None;
        }
        let SumByCall {
            sum: concat,
            map,
            dotted,
            map_dotted,
            ..
        } = flat_map_parts(expr)?;
        [
            ("List.map", "List.concat", false),
            ("NonEmptyList.map", "NonEmptyList.concat", true),
        ]
        .iter()
        .find(|(m, c, _)| {
            (if map_dotted {
                self.field_is_library_def(map.span, m)
            } else {
                self.names_library_def(&map.text, m)
            }) && if dotted {
                self.field_is_library_def(concat.span, c)
            } else {
                self.names_library_def(&concat.text, c)
            }
        })
        .map(|(_, _, non_empty)| flat_map_diagnostic(expr.span(), *non_empty))
    }

    /// `m.get key |> .getOrElse fallback`, `(m.get key).getOrElse fallback`
    /// or `Option.getOrElse (Map.get m key) fallback`, with `get` and
    /// `getOrElse` the library's and `get` a `Map`'s: `Map.getOr` is defined
    /// as the first. `statement` is as for `sum_by`.
    fn get_or(&self, expr: &Expr, statement: bool) -> Option<Diagnostic> {
        if statement {
            return None;
        }
        let call = get_or_parts(expr)?;
        let or_ok = if call.dotted_or {
            self.field_is_library_def(call.or.span, "Option.getOrElse")
        } else {
            self.names_library_def(&call.or.text, "Option.getOrElse")
        };
        let get_ok = if call.dotted_get {
            self.field_is_library_def(call.get.span, "Map.get")
        } else {
            self.names_library_def(&call.get.text, "Map.get")
        };
        (or_ok && get_ok).then(|| get_or_diagnostic(expr.span()))
    }

    /// `Function.memoiseOn keys f x`, `Function.memoiseBelow n f x` or
    /// `Function.memoise f x` (the library's) with every argument at once, or
    /// the last one piped in: the table is rebuilt per call. `piped` is 1 when
    /// `expr` is the right side of a `|>`, whose left side is one more
    /// argument. `statement` is as for `sum_by`.
    fn memo_applied(&self, expr: &Expr, piped: usize, statement: bool) -> Option<Diagnostic> {
        if statement {
            return None;
        }
        let (head, args) = call_parts(strip_brackets(expr));
        let Expr::Var(name) = head else {
            return None;
        };
        let given = args
            .iter()
            .filter(|a| !matches!(a, Expr::NamedArg(..)))
            .count()
            + piped;
        let (key, needed) = [
            ("Function.memoiseOn", 3),
            ("Function.memoiseBelow", 3),
            ("Function.memoise", 2),
        ]
        .into_iter()
        .find(|(key, _)| name.text.ends_with(&key["Function.".len()..]))?;
        (given == needed && self.names_library_def(&name.text, key))
            .then(|| memo_applied_diagnostic(expr.span(), key))
    }

    /// For a `match` on an `Option` that is `.map` or `.flatMap`: whether it
    /// is the latter.
    fn option_map_kind(&self, expr: &Expr, site: &Site) -> Option<bool> {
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
        // A `Some` arm that calls the definition or its mutual group is a
        // recursion: under `.map` or `.flatMap` the call is no longer a tail
        // call, nor an argument the checker sees decrease.
        let group_last: Vec<&str> = (site.group.iter())
            .filter_map(|g| g.rsplit('.').next())
            .collect();
        if free_names_of(body).iter().any(|r| match r {
            Ref::Name(n) => n
                .text
                .rsplit('.')
                .next()
                .is_some_and(|l| group_last.contains(&l)),
            Ref::Dot(_, field, _) => field
                .rsplit('.')
                .next()
                .is_some_and(|l| group_last.contains(&l)),
        }) {
            return None;
        }
        // The value a block gives is its last line: `let y := …` then
        // `Some e` is `.map`'s `e`.
        // `Some { … }` is `Some` applied to a record: `CtorFields` before the
        // elaborator decides.
        Some(!match block_last(body) {
            Expr::App(f, _) => self.is_ctor_expr(f, Builtin::Some),
            Expr::CtorFields { ctor, .. } => self.names_builtin_ctor(&ctor.text, Builtin::Some),
            _ => false,
        })
    }

    /// For a `match` that is `.orFail`: whether it is on a `Result`. Its
    /// arms are `Some x => x` with `None => Fail.fail msg`, or `Ok x => x`
    /// with `Err e => Fail.fail e` (`Result.orFail` fails with the error
    /// itself, so `Err _ => Fail.fail msg` is not it), in either order, with
    /// no guard, on one unnamed scrutinee; the library's `Fail.fail`.
    fn or_fail_kind(&self, expr: &Expr) -> Option<bool> {
        let Expr::Match {
            scrutinees,
            alts,
            kind: MatchKind::Match,
            ..
        } = expr
        else {
            return None;
        };
        let ([scrutinee], [first, second]) = (&scrutinees[..], &alts[..]) else {
            return None;
        };
        if scrutinee.name.is_some() {
            return None;
        }
        // The constructor an arm matches, with its binder if it has one.
        let head = |a: &stitchwort_syntax::ast::Alt| -> Option<(String, Option<String>)> {
            if a.guard.is_some() {
                return None;
            }
            match &a.patterns[..] {
                [Pattern::Ctor(n, args, _)] => match &args[..] {
                    [] => Some((n.text.clone(), None)),
                    [Pattern::Var(x)] if !x.text.starts_with('%') => {
                        Some((n.text.clone(), Some(x.text.clone())))
                    }
                    _ => None,
                },
                [Pattern::Var(n)] => Some((n.text.clone(), None)),
                _ => None,
            }
        };
        let (a, b) = (head(first)?, head(second)?);
        let pairs = [
            (Builtin::Some, Builtin::None, false),
            (Builtin::ResultOk, Builtin::ResultErr, true),
        ];
        for (good, bad, result) in pairs {
            let (value, failing) = if self.names_builtin_ctor(&a.0, good) {
                ((&a, first), (&b, second))
            } else if self.names_builtin_ctor(&b.0, good) {
                ((&b, second), (&a, first))
            } else {
                continue;
            };
            let ((value, value_alt), (fail, fail_alt)) = (value, failing);
            if !self.names_builtin_ctor(&fail.0, bad) {
                return None;
            }
            // `good x => x`.
            let x = value.1.as_ref()?;
            if x == "_" || !matches!(value_alt.body.as_ref()?, Expr::Var(n) if &n.text == x) {
                return None;
            }
            // `None => Fail.fail msg`, or `Err e => Fail.fail e`.
            let Expr::App(f, arg) = fail_alt.body.as_ref()? else {
                return None;
            };
            if !matches!(&**f, Expr::Var(n) if self.names_library_def(&n.text, "Fail.fail")) {
                return None;
            }
            let ok = if result {
                let e = fail.1.as_ref()?;
                matches!(&**arg, Expr::Var(n) if &n.text == e)
            } else {
                fail.1.is_none() && !matches!(&**arg, Expr::NamedArg(..))
            };
            return ok.then_some(result);
        }
        None
    }

    /// Whether lints are reported: programs only. The core's warnings reach
    /// every program, and the library's are pinned (`warning_pins.tsv`) at
    /// the style warnings it had, so the new lints wait for the library's
    /// sweep (docs/proposals/lint.md §7, L5); `stitchwort lint --std` asks
    /// for them (`Options::library_lints`). `STITCHWORT_LINTS=0` turns
    /// them off, to measure what they cost.
    pub(crate) fn lints_on(&self) -> bool {
        lints_switch() && self.lints_reach_here()
    }

    /// The lints a declaration that checked has of its own, found in the
    /// expressions `bodies` it is made of, for a declaration of the kind and
    /// signature `site` says. Names are resolved as in the item being
    /// elaborated.
    pub(crate) fn lints_at(&self, site: &Site, bodies: &[&Expr]) -> Vec<Diagnostic> {
        if !self.lints_on() {
            return Vec::new();
        }
        self.lints_found(site, bodies)
    }

    fn lints_found(&self, site: &Site, bodies: &[&Expr]) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        let mut stack: Vec<&Expr> = bodies.to_vec();
        // A definition's whole body (or one equation's): rewriting it into a
        // clause form changes the equations `f.eq.*` that proofs rewrite with.
        let whole_bodies: stitchwort_core::collections::HashSet<*const Expr> =
            bodies.iter().map(|b| *b as *const Expr).collect();
        // The expressions that are the last line of a block, as `let p := e
        // else x` can follow: a body, and the tails of those (`L-LET-ELSE`).
        let mut block_tails: stitchwort_core::collections::HashSet<*const Expr> =
            whole_bodies.clone();
        let mut children = Vec::new();
        let set_params = self.set_params(site);
        let mut inner_calls: stitchwort_core::collections::HashSet<*const Expr> =
            Default::default();
        // The calls inside a `flatMap` nest already reported.
        let mut covered: stitchwort_core::collections::HashSet<*const Expr> = Default::default();
        let mut not_ranges: stitchwort_core::collections::HashSet<*const Expr> = Default::default();
        let mut receivers: stitchwort_core::collections::HashSet<*const Expr> = Default::default();
        let mut seen_members: stitchwort_core::collections::HashSet<*const Expr> =
            Default::default();
        // The binders after the first of the same `∀`, which no `a ⊆ b`
        // replaces alone.
        let mut chained: stitchwort_core::collections::HashSet<*const Expr> = Default::default();
        let mut vec_tails: stitchwort_core::collections::HashSet<*const Expr> = Default::default();
        // The expressions that run after a statement performed for its
        // effects (`skip 2` above them in a block), and the last lines of
        // those: lifting a `match` there into `x |> match some |` is not a
        // convertible term (the fix's trial refuses it), so no hint.
        let mut after_effect: stitchwort_core::collections::HashSet<*const Expr> =
            Default::default();
        // The calls that are rows of a table: three or more calls of one
        // function as a `match`'s arm bodies or a list's items.
        let mut table_rows: stitchwort_core::collections::HashSet<*const Expr> = Default::default();
        // The bodies of lambdas, whose `match … with` is reported with the lambda.
        let mut lambda_bodies: stitchwort_core::collections::HashSet<*const Expr> =
            Default::default();
        // The proof forms inside a program (`calc`, `rewrite`, …) and what
        // they contain: `range` leaves them alone like a theorem's body.
        let mut proof_terms: stitchwort_core::collections::HashSet<*const Expr> =
            Default::default();
        let statement = site.theorem || site.signature.is_some_and(result_is_prop);
        // The functions `let p <- e` makes of the rest of a block, which
        // were never written as lambdas (`arrow_bind.rs`).
        let mut bind_rests: stitchwort_core::collections::HashSet<*const Expr> = Default::default();
        found.extend(self.statement_lints(site));
        // The instance that decides `x ∈ xs` spells out `List.Mem x xs` in its
        // own type, since `∈` there would depend on the instance itself.
        if !(site.instance && site.name.is_some_and(|n| n.ends_with("decMem"))) {
            found.extend(self.signature_membership(site, &mut seen_members));
        }
        found.extend(self.unused_abilities(site, bodies));
        found.extend(self.spec_shape(site));
        found.extend(self.length_in_loop(site, bodies));
        while let Some(expr) = stack.pop() {
            // Whether `L-RANGE` fired on this call: `a ..< b` has no
            // positional literals, so the named-arguments hint is moot.
            let mut ranged = false;
            if let Expr::App(head, rest) = expr
                && let Expr::Field(_, field, _) = &**head
                && crate::arrow_bind::is_bind(field)
            {
                bind_rests.insert(&**rest as *const Expr);
            }
            match expr {
                Expr::Match { alts, .. } => {
                    let bodies: Vec<&Expr> = alts.iter().filter_map(|a| a.body.as_ref()).collect();
                    table_rows.extend(table_calls(&bodies));
                }
                Expr::List(items, _) => {
                    table_rows.extend(table_calls(&items.iter().collect::<Vec<_>>()))
                }
                _ => {}
            }
            // A lambda's own `match` is the lambda's to report, as `match some |`.
            if let Expr::Lam(_, body, _) = expr {
                lambda_bodies.insert(&**body as *const Expr);
            }
            // A definition's whole body written as such a lambda keeps its
            // equations only as it is: any clause form would restate them.
            if !bind_rests.contains(&(expr as *const Expr))
                && let Some(code) = clause_lambda_kind(self, expr)
                && !whole_bodies.contains(&(expr as *const Expr))
            {
                found.push(clause_lambda_diagnostic(code, expr.span()));
            }
            if let Expr::Seq(_, rest) = expr {
                after_effect.insert(&**rest as *const Expr);
            }
            if after_effect.contains(&(expr as *const Expr)) {
                let mut tails = Vec::new();
                crate::lint_let_else::block_tails(expr, &mut tails);
                after_effect.extend(tails.into_iter().map(|t| t as *const Expr));
            }
            if !statement
                && !site.instance
                && !lambda_bodies.contains(&(expr as *const Expr))
                && !whole_bodies.contains(&(expr as *const Expr))
                && !proof_terms.contains(&(expr as *const Expr))
                && !after_effect.contains(&(expr as *const Expr))
                && self.match_some_expr(expr)
                && !self.match_calls(site, expr)
            {
                found.push(definition_clause_diagnostic(MATCH_SOME, expr.span(), false));
            }
            if block_tails.contains(&(expr as *const Expr)) {
                let mut tails = Vec::new();
                crate::lint_let_else::block_tails(expr, &mut tails);
                block_tails.extend(tails.into_iter().map(|t| t as *const Expr));
                if !statement
                    && !site.instance
                    && !proof_terms.contains(&(expr as *const Expr))
                    && self.let_else_match(expr)
                {
                    found.push(let_else_diagnostic(expr.span()));
                }
            }
            if !covered.contains(&(expr as *const Expr))
                && let Some(nest) = self.comprehension_nest(expr)
            {
                covered.extend(nest.inner);
                found.push(comprehension_diagnostic(
                    with_closing_bracket(expr),
                    nest.spread,
                ));
            }
            if !covered.contains(&(expr as *const Expr))
                && let Some(arrow) = self.arrow_list(expr)
            {
                covered.extend(arrow.inner.iter().copied());
                found.push(arrow_list_diagnostic(expr.span(), &arrow));
            }
            let mut here = self.expression_lints(
                expr,
                site,
                bind_rests.contains(&(expr as *const Expr)),
                whole_bodies.contains(&(expr as *const Expr)),
            );
            // A theorem, a `Prop` definition and a proof term in a program
            // may state `n / 0` on purpose, as a test does.
            if statement || proof_terms.contains(&(expr as *const Expr)) {
                here.retain(|d| d.code != LITERAL_ZERO_DIVISOR);
            }
            found.extend(here);
            // `x in List.range a b` is a membership test of the list, which
            // `x in a ..< b` is not (it is `List.inRange`): not the same term.
            if let Expr::Binary(BinOp::In, _, range, _) = expr {
                not_ranges.insert(&**range as *const Expr);
            }
            if !not_ranges.contains(&(expr as *const Expr))
                && let Some((start, end)) = self.range_call(expr)
            {
                found.push(range_diagnostic(expr.span(), start, end, false));
                ranged = true;
            }
            if matches!(
                expr,
                Expr::Calc { .. }
                    | Expr::Rewrite { .. }
                    | Expr::Omega { .. }
                    | Expr::Cases { .. }
                    | Expr::Walk(_)
                    | Expr::Facts(_)
                    | Expr::Ring { .. }
            ) {
                proof_terms.insert(expr as *const Expr);
            }
            if !statement
                && !proof_terms.contains(&(expr as *const Expr))
                && !not_ranges.contains(&(expr as *const Expr))
                && self.range_from_call(expr).is_some()
            {
                // `List.rangeFrom (b - a) a` is `a ..< b`, convertible with it.
                // Any other count has no range to write (`start ..< start + count`
                // is the same term only for literal numbers), but the call still
                // keeps `named-arguments` quiet, as a range does.
                if let Some((start, end)) = self.range_from_range(expr) {
                    found.push(range_diagnostic(expr.span(), start, end, true));
                }
                ranged = true;
            }
            // A receiver is checked after its type is found, but `[x]` written
            // there would have no type to say it is a `NonEmptyList`.
            if let Expr::Field(receiver, ..) | Expr::Pipe(receiver, _) = expr {
                receivers.insert(&**receiver as *const Expr);
            }
            if !receivers.contains(&(expr as *const Expr))
                && let Some(d) = self.singleton_call(expr)
            {
                found.push(d);
            }
            if let Some(d) = self.set_operator_call(expr) {
                found.push(d);
            }
            if let Some(d) = self.vec_brackets_call(
                expr,
                receivers.contains(&(expr as *const Expr)),
                &mut vec_tails,
                site.name,
            ) {
                found.push(d);
            }
            if let Some(d) = self.insert_new(expr, &set_params) {
                found.push(d);
                // `insertNew` rewrites the whole `if`; the membership hint on
                // its condition would suggest a different rewrite of it.
                if let Expr::If { cond, .. } = expr {
                    seen_members.insert(&**cond as *const Expr);
                }
            }
            let from = found.len();
            self.membership_at(expr, &mut seen_members, &mut found);
            if site.theorem || proof_terms.contains(&(expr as *const Expr)) {
                drop_membership_list(&mut found, from);
            }
            found.extend(self.bounded_forall_at(expr));
            if let Expr::Pi { cod, span, .. } = expr
                && matches!(&**cod, Expr::Pi { span: inner, .. } if inner == span)
            {
                chained.insert(&**cod as *const Expr);
            }
            found.extend(self.subset_lint_at(expr, &chained));
            if site.theorem {
                found.extend(take_apart(expr, site.signature, &mut inner_calls));
            } else if let Expr::App(f, _) = expr {
                if !ranged
                    && !inner_calls.contains(&(expr as *const Expr))
                    && !table_rows.contains(&(expr as *const Expr))
                {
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
            if proof_terms.contains(&(expr as *const Expr)) {
                proof_terms.extend(children.iter().map(|c| *c as *const Expr));
            }
            stack.extend(children.iter().copied());
        }
        let patterns = self.goals.borrow().lint_facts.vec_patterns.clone();
        let own = |span: &Span| {
            site.extent.is_none_or(|at| {
                at.file == span.file && at.start <= span.start && span.end <= at.end
            })
        };
        for (span, nil) in patterns.into_iter().filter(|(span, _)| own(span)) {
            let (message, label) = if nil {
                (
                    "write the pattern `VNil` as `[]`",
                    "a `Vec` is matched here, so `[]` matches it",
                )
            } else {
                (
                    "write the pattern `VCons x xs` as `[x, ..xs]`",
                    "a `Vec` is matched here, so `[x, ..xs]` matches it",
                )
            };
            found.push(vec_brackets_diagnostic(span, message, label));
        }
        // A chain `VCons a (VCons b VNil)` is one fix, `[a, b]`.
        let vec_spans: Vec<Span> = (found.iter())
            .filter(|d| d.code == VEC_BRACKETS)
            .filter_map(|d| d.labels.first().map(|l| l.span))
            .collect();
        found.retain(|d| {
            d.code != VEC_BRACKETS
                || d.labels.first().is_none_or(|l| {
                    !vec_spans
                        .iter()
                        .any(|o| o.start <= l.span.start && l.span.end <= o.end && *o != l.span)
                })
        });
        self.drop_unusable_replacements(&mut found, site.name);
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
                    && lint.code != ARBITRARY_FUEL
                    && lint.code != SPLIT_TRANSACTION
                    && lint.code != REDUNDANT_BRACKETS
                    && lint.code != THEOREM_BINDERS
                    && !fired.contains(&lint.code)
                {
                    found.push((item, allow_unused(name, *span)));
                }
            }
        }
    }
}

/// What a declaration's lints look at besides its bodies.
#[derive(Default)]
pub(crate) struct Site<'a> {
    /// Whether it is a theorem: its body is a proof, which `named-arguments`
    /// leaves alone, and which `conjunction-record` reads for take-aparts.
    pub theorem: bool,
    /// Whether it's an `instance`, whose type the interface's field gives.
    pub instance: bool,
    /// Whether it is a `test`, which can't take an `@[allow]`: a lint that
    /// would only ever push a test's author to restate it stays quiet there.
    pub test: bool,
    /// The name it is declared with, as written.
    pub name: Option<&'a str>,
    /// Where `name` is written.
    pub name_span: Option<Span>,
    /// The names of every definition in its mutual group, itself included:
    /// the calls that recurse.
    pub group: Vec<&'a str>,
    /// Its signature's type, parameters and result.
    pub signature: Option<&'a Expr>,
    /// Where it is written, signature and equations, when it is one of a
    /// group: the facts noted for the group's other members lie outside.
    pub extent: Option<Span>,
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
/// written in. A work list of the pairs still to compare, since a call's
/// arguments are read in a loop, so a call can have more than the stack can
/// follow (SW-1874).
fn same_expr(a: &Expr, b: &Expr) -> bool {
    let mut work = vec![(a, b)];
    while let Some((a, b)) = work.pop() {
        match (a, b) {
            (Expr::Var(x), Expr::Var(y)) if x.text == y.text => {}
            (Expr::Num(x, _), Expr::Num(y, _)) if x == y => {}
            (Expr::Bracketed(x, _), y) | (y, Expr::Bracketed(x, _)) => work.push((x, y)),
            (Expr::App(f, x), Expr::App(g, y)) | (Expr::Tuple(f, x, _), Expr::Tuple(g, y, _)) => {
                work.extend([(&**x, &**y), (&**f, &**g)]);
            }
            (Expr::Binary(o, x, y, _), Expr::Binary(p, z, w, _))
                if std::mem::discriminant(o) == std::mem::discriminant(p) =>
            {
                work.extend([(&**y, &**w), (&**x, &**z)]);
            }
            _ => return false,
        }
    }
    true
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
    signature: Option<&Expr>,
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
        let mut d = Diagnostic::hint(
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
        );
        // The place to change is where the conjunction is stated: the
        // definition a parameter's type names, or the theorem the chain is
        // taken from.
        if let Some(source) = conjunction_source(expr, signature) {
            d = d.with_note(source);
        }
        d
    })
}

/// Where the conjunction `expr` takes apart is stated, when it is a name:
/// the type of a parameter (`found: WordJoins …`), or the theorem or
/// definition whose result it is taken from (`(Foo.separate x).right.left`).
fn conjunction_source(expr: &Expr, signature: Option<&Expr>) -> Option<String> {
    let mut root = expr;
    while let Expr::Field(inner, name, _) = root
        && matches!(name.text.as_str(), "left" | "right")
    {
        root = strip_brackets(inner);
    }
    match root {
        Expr::Var(v) => {
            let mut ty = signature;
            while let Some(Expr::Pi { name, dom, cod, .. }) = ty {
                if name.text == v.text {
                    let (Expr::Var(head), _) = call_parts(strip_brackets(dom)) else {
                        return None;
                    };
                    return Some(format!(
                        "`{}` has the type `{}`: that is the definition to make a proposition \
                         record, so its facts have names here and where it is proved",
                        v.text, head.text
                    ));
                }
                ty = Some(cod);
            }
            None
        }
        Expr::App(..) => {
            let (Expr::Var(head), _) = call_parts(root) else {
                return None;
            };
            Some(format!(
                "the conjunction is `{}`'s: its conclusion is the statement to make a \
                 proposition record, so its facts have names here and where it is proved",
                head.text
            ))
        }
        _ => None,
    }
}

/// The leaves of the conjunction `expr`: `a ∧ b ∧ c` has three.
fn conjuncts(expr: &Expr) -> usize {
    // Depth: a `∧` chain groups to the right, one parser level a link, so
    // the parser's nesting limit bounds it.
    match expr {
        Expr::Binary(stitchwort_syntax::ast::BinOp::And, a, b, _) => conjuncts(a) + conjuncts(b),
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

    /// Whether the written type `ty` is the library's `List T`, resolved to
    /// the library's data type and not a program's own type or synonym named
    /// `List`.
    pub(crate) fn is_std_list_type(&self, ty: &Expr) -> bool {
        let (head, args) = call_parts(strip_brackets(ty));
        if args.len() != 1 {
            return false;
        }
        let Some(name) = written_name(head) else {
            return false;
        };
        matches!(
            self.resolve(&name),
            Resolved::Found { global: Global::Data(d), rest, .. }
                if rest.is_empty()
                    && self.kernel.env.registry().is_data(Builtin::List, d)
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

    /// Whether the definition `id` only builds a value from its parameters:
    /// its body is a constructor (a record) over parameters and nested
    /// builders, like `def at (row column: Nat): Position := { row, column }`.
    /// Such a helper is a shorthand for writing coordinates and the like, so
    /// naming its arguments (`at (row := 3) (column := 4)`) defeats it.
    /// `depth` bounds the chain of builders calling builders.
    fn is_builder(&self, id: stitchwort_core::DefId, depth: usize) -> bool {
        use stitchwort_core::term::Term;
        fn shape(e: &Elaborator, t: &Term, depth: usize) -> bool {
            // Depth: a builder's body nests constructors by its record's shape, and
            // a chain of builders is cut by `depth`, so the recursion is short.
            match t.strip_loc() {
                Term::Var(_) => true,
                Term::Ctor(_, _, fields) => fields.iter().all(|f| shape(e, f, depth)),
                t @ Term::App(..) => {
                    let mut head = t;
                    let mut args = Vec::new();
                    while let Term::App(f, a, _) = head.strip_loc() {
                        args.push(a);
                        head = f;
                    }
                    match head.strip_loc() {
                        Term::Def(d) => {
                            depth > 0
                                && e.is_builder(*d, depth - 1)
                                && args.iter().all(|a| shape(e, a, depth))
                        }
                        _ => false,
                    }
                }
                _ => false,
            }
        }
        let Some(body) = self.kernel.def(id).computing_body() else {
            return false;
        };
        let mut t = body.strip_loc();
        while let Term::Lam(_, _, b, _) = t {
            t = b.strip_loc();
        }
        matches!(t, Term::Ctor(..) | Term::App(..)) && shape(self, t, depth)
    }

    /// `named-arguments` for the call `expr`, whose head is the outermost
    /// application of its arguments.
    fn named_arguments(&self, expr: &Expr) -> Option<Diagnostic> {
        use stitchwort_core::term::{Icit, Term};
        // The hint needs two literals passed by position. Most calls have
        // fewer candidates, and are turned away before anything is built.
        let mut candidates = 0;
        let mut head = expr;
        while let Expr::App(f, a) = head {
            candidates += matches!(&**a, Expr::Num(..) | Expr::Neg(..) | Expr::Var(_)) as usize;
            head = f;
        }
        if candidates < 2 {
            return None;
        }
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
        if !rest.is_empty() || def.theorem() || self.is_builder(id, 3) {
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
        // Interchangeable arguments (`Nat.max 29 7`, `Nat.gcd 12 18`) have no
        // roles to name: every flagged parameter has a single-letter name
        // and they all have the same type (SW-5229, D4098).
        let kind_of = |i: usize| params[i].1;
        let (first, last) = (named[0].0, named[named.len() - 1].0);
        if is_date_or_time((params[first..=last].iter()).map(|(name, _)| name.as_str())) {
            return None;
        }
        if named
            .iter()
            .all(|(i, name, _)| name.chars().count() == 1 && kind_of(*i) == kind_of(named[0].0))
        {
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

/// The calls among `items` that are rows of a table: when three or more of
/// them call the same function (by the name written), all of those calls. A
/// table is read by its columns, which names on every row would bury.
fn table_calls(items: &[&Expr]) -> Vec<*const Expr> {
    let mut rows: Vec<(&str, *const Expr)> = Vec::new();
    for item in items {
        let item = strip_brackets(item);
        if let Expr::App(..) = item
            && let (Expr::Var(head), _) = call_parts(item)
        {
            rows.push((head.text.as_str(), item as *const Expr));
        }
    }
    (rows.iter())
        .filter(|(name, _)| rows.iter().filter(|(other, _)| other == name).count() >= 3)
        .map(|(_, at)| *at)
        .collect()
}

/// Whether parameters with these names, in this order, are neighbouring parts
/// of a date and time in the order a date is written, largest first:
/// `2026 12 24` for `year month day`, `14 8 1` for `hour minute second`. Such
/// numbers are read together, by their order. Another order (`day month
/// year`), a gap (`hour second`) or lengths of time (`hours minutes`) say
/// nothing at the call.
fn is_date_or_time<'a>(names: impl Iterator<Item = &'a str>) -> bool {
    const PARTS: [&str; 7] = [
        "year",
        "month",
        "day",
        "hour",
        "minute",
        "second",
        "microsecond",
    ];
    let mut previous = None;
    for name in names {
        let Some(at) = PARTS.iter().position(|part| *part == name) else {
            return false;
        };
        if previous.is_some_and(|before: usize| at != before + 1) {
            return false;
        }
        previous = Some(at);
    }
    true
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
    if d.code == IF_NAME_UNUSED {
        // `start end 0,2;…`: each `arithmetic [...]` listing the name, by its
        // byte range, then the positions (from 0) of the items that are the
        // name, from the labels after the first ("items 1,3").
        let lists: Vec<String> = d
            .labels
            .iter()
            .skip(1)
            .filter_map(|l| {
                let (_, items) = l.message.rsplit_once(" (item")?;
                let items = items.strip_prefix('s').unwrap_or(items).strip_prefix(' ')?;
                let items = items.strip_suffix(')')?;
                let positions: Vec<String> = items
                    .split(',')
                    .map(|n| Some((n.parse::<usize>().ok()? - 1).to_string()))
                    .collect::<Option<_>>()?;
                Some(format!(
                    "{} {} {}",
                    l.span.start,
                    l.span.end,
                    positions.join(",")
                ))
            })
            .collect();
        return Some(lists.join(";"));
    }
    if d.code == PROOF_CHAIN {
        // The `calc`, as `proof_chain::note_calc` gives it.
        return d.replacement_data().map(str::to_string);
    }
    fix_data_of(d.code, d.labels.iter().map(|l| l.message.as_str()))
}

/// [`fix_data`] from the diagnostic's code and its labels' messages.
pub fn fix_data_of<'a>(code: &str, mut labels: impl Iterator<Item = &'a str>) -> Option<String> {
    if code == BOUNDED_FORALL {
        // Whether the binder keeps its written type: the label says so.
        let first = labels.next()?;
        return Some(
            if first.starts_with("`((") {
                "typed"
            } else {
                "plain"
            }
            .to_string(),
        );
    }
    if code == ARITHMETIC_REDUNDANT {
        // The positions of the items to drop, `0 2`: the labels after the
        // first read "`h` (item 1)".
        let items: Vec<String> = labels
            .skip(1)
            .filter_map(|message| {
                let rest = message.rsplit_once("(item ")?.1;
                let n: usize = rest.strip_suffix(')')?.parse().ok()?;
                Some((n - 1).to_string())
            })
            .collect();
        return Some(items.join(" "));
    }
    if code == SUM_BY {
        // Which container's own `sumBy` the fix writes, from the label.
        let first = labels.next()?;
        return if first.starts_with("write `s.sumBy") {
            Some("set".to_string())
        } else if first.starts_with("write `m.sumBy") {
            Some("map".to_string())
        } else {
            None
        };
    }
    if code == GUARD_REPEAT {
        // `a b`: the label reads "`b` is compared with `a` in the guard".
        let first = labels.next()?;
        let (b, rest) = first
            .strip_prefix('`')?
            .split_once("` is compared with `")?;
        let a = rest.split_once('`')?.0;
        return Some(format!("{a} {b}"));
    }
    if code == UNUSED_PATTERN {
        // The text written in the name's place: `_`, or `name = _` for a
        // record field written by its name alone.
        let first = labels.next()?;
        let name = first.strip_prefix('`')?.split_once('`')?.0;
        return Some(if first.ends_with(crate::lint_unused_pattern::PUNNED) {
            format!("{name} = _")
        } else {
            "_".to_string()
        });
    }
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

/// A conditional list written the long way, `if c then [x] else []`.
pub struct ConditionalParts<'a> {
    pub cond: &'a Expr,
    pub item: &'a Expr,
    /// The span of the `if`.
    pub span: Span,
}

/// `expr` as `if c then [x] else []` (in brackets or not), where `x` is not
/// a spread and the `if` has no proof binder: what `if c => x` lowers to.
pub fn conditional_parts(expr: &Expr) -> Option<ConditionalParts<'_>> {
    let Expr::If {
        binder: None,
        cond,
        then,
        otherwise,
        span,
    } = strip_brackets(expr)
    else {
        return None;
    };
    let Expr::List(items, _) = strip_brackets(then) else {
        return None;
    };
    let [item] = items.as_slice() else {
        return None;
    };
    if matches!(item, Expr::Spread(..))
        || !matches!(strip_brackets(otherwise), Expr::List(e, _) if e.is_empty())
    {
        return None;
    }
    Some(ConditionalParts {
        cond,
        item,
        span: *span,
    })
}

fn vec_brackets_diagnostic(span: Span, message: &str, label: &str) -> Diagnostic {
    Diagnostic::hint(VEC_BRACKETS, message)
        .with_label(span, label)
        .with_note(
            "a list literal where a `Vec` is expected is the `VCons` and `VNil` constructors, \
             or `Vec.append` for a spread that isn't last: the same term; where nothing says \
             which type, `[x]` is a `List`, so only code already checked against a `Vec` is \
             flagged; the quick fix \"Write brackets\" does it",
        )
}

fn conditional_item_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::hint(
        CONDITIONAL_ITEM,
        "an item that is there only when a condition holds: write `if c => x`",
    )
    .with_label(span, "write `if c => x` in the list")
    .with_note(
        "`[a, if c => x, b]` is `[a, ..(if c then [x] else []), b]`, the same term; the quick \
         fix \"Write `if c => x`\" does it",
    )
}

fn clause_lambda_diagnostic(code: &'static str, span: Span) -> Diagnostic {
    let (message, label, note) = match code {
        MATCH_SOME => (
            "this lambda only matches on its parameter: write `match some |`",
            "write `match some | p => e`, without the `Some`s and the `None` arms",
            "`match some | p => e` is the lambda `x => match x with | p => Some e | _ => None`, \
             the same term when `_ => None` is the only `None` arm and the last one, and \
             otherwise a convertible term, so the hash may change (docs/syntax.md, \"Clause \
             lambdas\"); the quick fix \"Write `match some |`\" does it",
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

/// Whether `expr` is a lambda the author wrote, `x => …`. A written lambda
/// starts at its first parameter; the one a list comprehension lowers to spans
/// the whole `[for …]`, code nobody wrote as a lambda, so a lint about how a
/// lambda is written must skip it.
pub fn written_lambda(expr: &Expr) -> bool {
    matches!(expr, Expr::Lam(names, ..)
        if names.first().is_some_and(|param| param.span.start == expr.span().start))
}

/// The method section a lambda `x => x.f.g args` is: its fields, `["f",
/// "g"]`, and whether arguments or an operator and its right operand follow
/// them (so the section needs brackets as an argument). The lambda has one
/// parameter, its body starts with a dot chain on that parameter (`x.f.g`,
/// with arguments, or the left operand of an operator, which a section at the
/// start of an expression takes whole), and the parameter is used nowhere
/// else. `x => f x` is eta, and `x => x` is the identity: neither is a
/// section.
pub fn method_section_of(expr: &Expr) -> Option<(Vec<&str>, bool)> {
    let Expr::Lam(names, body, _) = expr else {
        return None;
    };
    let [param] = names.as_slice() else {
        return None;
    };
    if param.text == "_" || param.text.starts_with('%') {
        return None;
    }
    if !written_lambda(expr) {
        return None;
    }
    // The leftmost operand: past the operators, then the arguments.
    let mut operand: &Expr = body;
    let mut more = false;
    while let Expr::Binary(
        BinOp::EqEq
        | BinOp::Ne(_)
        | BinOp::And
        | BinOp::Or
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Append
        | BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Mod
        | BinOp::In
        | BinOp::Subset
        | BinOp::Union
        | BinOp::Intersect,
        l,
        _,
        _,
    )
    | Expr::Pipe(l, _) = operand
    {
        more = true;
        operand = l;
    }
    while let Expr::App(f, _) = operand {
        more = true;
        operand = f;
    }
    let mut fields = Vec::new();
    while let Expr::Field(receiver, field, _) = operand {
        fields.push(field.text.as_str());
        operand = receiver;
    }
    let Expr::Var(head) = operand else {
        return None;
    };
    // A comparison is stored with its operands turned round (`a > b` is
    // `b < a`), which puts its first written operand elsewhere.
    if fields.is_empty() || head.text != param.text || head.span.start != body.span().start {
        return None;
    }
    let uses = free_names_of(body)
        .iter()
        .filter(|r| {
            let (Ref::Name(n) | Ref::Dot(n, ..)) = r;
            n.text.split('.').next() == Some(param.text.as_str())
        })
        .count();
    if uses != 1 {
        return None;
    }
    fields.reverse();
    Some((fields, more))
}

/// The functions a lambda `x => g (f x)`, or the deeper `x => h (g (f x))`,
/// composes: `[g, f]` and `[h, g, f]`, outermost first. The lambda has one
/// parameter, with no written type, which is used once, as the innermost
/// call's only argument; every function is a name written without mentioning
/// it ([`written_name`]). `x => f x` is eta, not a composition, and neither
/// is a lambda whose parameter is used anywhere else (a method chain on it,
/// say).
pub fn composition_of(expr: &Expr) -> Option<Vec<&Expr>> {
    let Expr::Lam(names, body, _) = expr else {
        return None;
    };
    let [param] = names.as_slice() else {
        return None;
    };
    if param.text == "_" || param.text.starts_with('%') || !written_lambda(expr) {
        return None;
    }
    // The body is one call per function, the innermost of them the
    // parameter: `h (g (f x))` is `App(h, App(g, App(f, x)))`.
    let mut functions = Vec::new();
    let mut call = strip_brackets(body);
    loop {
        let Expr::App(function, argument) = call else {
            return None;
        };
        let argument = strip_brackets(argument);
        if let Expr::Var(name) = argument
            && name.text == param.text
        {
            functions.push(&**function);
            break;
        }
        if !matches!(argument, Expr::App(..)) {
            return None;
        }
        functions.push(&**function);
        call = argument;
    }
    // A composition is of two or more functions: `x => f x` is eta.
    if functions.len() < 2 || functions.iter().any(|f| written_name(f).is_none()) {
        return None;
    }
    let uses = free_names_of(body)
        .iter()
        .filter(|r| {
            let (Ref::Name(n) | Ref::Dot(n, ..)) = r;
            n.text.split('.').next() == Some(param.text.as_str())
        })
        .count();
    if uses != 1 {
        return None;
    }
    Some(functions)
}

/// Notes the lambda `lambda`, if it is shaped as a composition ([`composition_of`])
/// and has no composition to suggest: its parameter, its result or the result of
/// one of its calls is a proof (`Function.compose` is between types in `Type`),
/// or a call inside another gives a function. To be called with the parameter, of type `parameter`, still bound
/// and the body checked against `result`.
pub(crate) fn note_composition(
    cx: &mut Ctx,
    lambda: &Expr,
    parameter: &Value,
    result: &Value,
) -> Result<()> {
    if !cx.e.lints_on() || composition_of(lambda).is_none() {
        return Ok(());
    }
    let none = crate::undo::for_a_hint(cx, |cx| no_composition(cx, lambda, parameter, result))?;
    // Not known is no hint.
    if none.unwrap_or(true) {
        cx.e.note_lint_no_composition(lambda.span());
    }
    Ok(())
}

/// Whether `lambda`, as [`note_composition`] has it, has no composition to
/// suggest.
fn no_composition(cx: &mut Ctx, lambda: &Expr, parameter: &Value, result: &Value) -> Result<bool> {
    let Expr::Lam(_, body, _) = lambda else {
        return Ok(false);
    };
    // `is_proof_type` says no where a type isn't known: the result of a
    // lambda passed where effects are still open is such a type.
    // A lambda that builds a type (`x => ProofBox (p x)`) has no composition
    // either: a type former used bare needs its argument (`E-STD`).
    let mut none = is_proof_type(cx, parameter)?
        || is_proof_type(cx, result)?
        || matches!(force(&cx.g(), result.clone())?, Value::Sort(_));
    // The calls inside the outermost: `f x` and `g (f x)` in `h (g (f x))`. One
    // that gives a function is a function given only some of its arguments:
    // `day.map (dated.onDay at)` maps with `dated.onDay at`, which
    // `day.map ∘ dated.onDay` no longer shows.
    let mut call = strip_brackets(body);
    while !none
        && let Expr::App(_, argument) = call
        && let inner @ Expr::App(..) = strip_brackets(argument)
    {
        let snapshot = Snapshot::take(cx);
        let found = infer(cx, inner).and_then(|(_, ty)| {
            Ok(is_proof_type(cx, &ty)? || matches!(force(&cx.g(), ty)?, Value::Pi(..)))
        });
        snapshot.restore(cx);
        none = match found {
            Ok(found) => found,
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            // A call that has no type of its own keeps the hint.
            Err(_) => false,
        };
        call = inner;
    }
    // `Function.compose` takes non-dependent functions: `x => mk (idep x)`
    // with `mk: (n: Nat) → Box n` is `E-TYPE-MISMATCH` as `mk ∘ idep`.
    if !none && let Some(functions) = composition_of(lambda) {
        for function in functions {
            let snapshot = Snapshot::take(cx);
            let found = infer(cx, function).and_then(|(_, ty)| is_dependent_function(cx, &ty));
            snapshot.restore(cx);
            none = match found {
                Ok(found) => found,
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                // A function with no type of its own keeps the hint.
                Err(_) => false,
            };
            if none {
                break;
            }
        }
    }
    Ok(none)
}

/// `lambda` as the method section it is, if that may be the function itself
/// (`dot::section_partial`): `x => x.f a` as `.f a`.
fn as_section(lambda: &Expr) -> Option<Expr> {
    let (fields, _) = method_section_of(lambda)?;
    let (Expr::Lam(names, body, span), [_]) = (lambda, &fields[..]) else {
        return None;
    };
    let mut args = Vec::new();
    let mut call: &Expr = body;
    while let Expr::App(f, arg) = call {
        args.push(arg);
        call = f;
    }
    let Expr::Field(_, field, _) = call else {
        return None;
    };
    let mut param = names[0].clone();
    param.text = stitchwort_syntax::ast::SECTION.to_string();
    let head = Expr::Field(
        Box::new(Expr::Var(param.clone())),
        field.clone(),
        stitchwort_syntax::ast::NodeId::fresh(),
    );
    let body = (args.into_iter().rev()).fold(head, |f, arg| Expr::App(Box::new(f), arg.clone()));
    Some(Expr::Lam(vec![param], Box::new(body), *span))
}

/// The row `lambda` is about to be checked in, from the type `result` of its
/// body, if it is still unknown and a hint may have the lambda replaced by the
/// function it calls. That function would then decide the row, and what it is
/// given to, `rows.map .view`, would be moved as a whole to the row around:
/// another program to a proof than `rows.map (room => room.view)`, in which each
/// call is moved (SW-8873).
pub(crate) fn row_of_named_calls(
    cx: &mut Ctx,
    lambda: &Expr,
    result: &Value,
) -> Result<Option<Value>> {
    if !cx.e.lints_on() || as_section(lambda).is_none() && composition_of(lambda).is_none() {
        return Ok(None);
    }
    Ok(crate::undo::for_a_hint(cx, |cx| crate::effects::row_to_come(cx, result))?.flatten())
}

/// Notes the abilities of the functions that `lambda` calls, with the `row` it
/// was checked in ([`row_of_named_calls`]). To be called with the parameter, of
/// type `parameter`, still bound.
pub(crate) fn note_moved_lambda(
    cx: &mut Ctx,
    lambda: &Expr,
    parameter: &Value,
    row: &Value,
) -> Result<()> {
    let abilities = crate::undo::for_a_hint(cx, |cx| {
        let snapshot = Snapshot::take(cx);
        let abilities = abilities_of_named(cx, lambda, parameter);
        snapshot.restore(cx);
        abilities
    });
    match abilities {
        // A function that performs nothing decides no row.
        Ok(Some(Some(abilities))) if !abilities.is_empty() => {
            cx.e.note_lint_named_calls(lambda.span(), row, Some(&abilities));
        }
        Ok(None) => cx.e.note_lint_named_calls(lambda.span(), row, None),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        // One with no type of its own keeps the hint.
        _ => {}
    }
    Ok(())
}

/// The abilities of the functions that `lambda` calls, if all are known.
fn abilities_of_named(
    cx: &mut Ctx,
    lambda: &Expr,
    parameter: &Value,
) -> Result<Option<Vec<usize>>> {
    if let Some(section) = as_section(lambda) {
        return match crate::dot::section_function_type(cx, &section, parameter)? {
            Some(ty) => crate::effects::abilities_of_call(cx, &ty),
            None => Ok(None),
        };
    }
    let mut all = Vec::new();
    for function in composition_of(lambda).unwrap_or_default() {
        let (_, ty) = infer(cx, function)?;
        match crate::effects::abilities_of_call(cx, &ty)? {
            Some(more) => all.extend(more),
            None => return Ok(None),
        }
    }
    Ok(Some(all))
}

/// Whether `ty` is a function type whose result mentions its argument.
fn is_dependent_function(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    Ok(match stitchwort_core::value::force(&g, ty.clone())? {
        Value::Pi(_, _, _, cod, _) => cod.body.mentions(0),
        _ => false,
    })
}

/// How `expr` reads as a name, for a message and for the fix: a variable or
/// a field chain, whose span is as long as the name. A name the lowering
/// makes is shorter than its text or longer (`!p` is `Std.Bool.not p`, a
/// name of twelve characters at the `!`), and can't be written back, so
/// such a function is no operand here.
fn written_name(expr: &Expr) -> Option<String> {
    let span = strip_brackets(expr).span();
    let mut fields = Vec::new();
    let mut expr = strip_brackets(expr);
    loop {
        match expr {
            Expr::Field(receiver, field, _) => {
                fields.push(field.text.as_str());
                expr = strip_brackets(receiver);
            }
            Expr::Var(name) => {
                let mut text = name.text.clone();
                for field in fields.iter().rev() {
                    text.push('.');
                    text.push_str(field);
                }
                return (text.len() == span.range().len()).then_some(text);
            }
            _ => return None,
        }
    }
}

/// `L-ARITHMETIC-REDUNDANT` on the `arithmetic [...]` at `span` that lists the
/// lemmas' calls `unused` for nothing, each with its place in the list.
fn arithmetic_unused_diagnostic(unused: &[(usize, &Expr)], span: Span) -> Option<Diagnostic> {
    let message = match unused {
        [] => return None,
        [_] => "`arithmetic` proves this without a fact it is given".to_string(),
        _ => format!(
            "`arithmetic` proves this without {} facts it is given",
            unused.len()
        ),
    };
    let mut d = Diagnostic::hint(ARITHMETIC_REDUNDANT, message)
        .with_label(span, "the proof found here doesn't use every fact listed");
    for (i, f) in unused {
        d = d.with_label(f.span(), format!("not used (item {})", i + 1));
    }
    Some(d.with_note(
        "the quick fix drops what isn't used (an emptied list becomes plain `arithmetic`); it \
         changes the proof, not the statement",
    ))
}

/// The definition `signature` by `equations` as a fold over one of its list
/// parameters, as `fold` reports it: by two arms (`| [] => … | [x, ..xs] =>
/// …`, the list in any column) or by one `match` on that parameter.
pub(crate) fn fold_lints(
    signature: &stitchwort_syntax::ast::Decl,
    equations: &[stitchwort_syntax::ast::Decl],
    is_list_type: &dyn Fn(&Expr) -> bool,
) -> Vec<Diagnostic> {
    fold_diagnostic(signature, equations, is_list_type)
        .into_iter()
        .collect()
}

/// Whether the definition `name` gives a type (`Row: List Nat → Type`), by
/// its type as the checker holds it, so through a synonym too.
pub(crate) fn gives_a_type(e: &Elaborator, name: &Name) -> bool {
    let Some((Global::Def(id), _)) = e.named(&name.text) else {
        return false;
    };
    let cx = Ctx::new(e, name.span);
    let g = cx.g();
    let Ok(mut ty) = crate::kernel::def_ty(&g, *id) else {
        return false;
    };
    let mut level = cx.level();
    loop {
        match force(&g, ty) {
            Ok(Value::Pi(_, _, _, cod, binder)) => {
                let Ok(next) = cod.open(&g, level, binder) else {
                    return false;
                };
                ty = next;
                level += 1;
            }
            Ok(Value::Sort(_)) => return true,
            _ => return false,
        }
    }
}

/// One of the two arms of a definition a fold might be: the name each
/// parameter has in it, by position (`None` for the list itself), and its
/// body.
struct FoldArm<'a> {
    names: Vec<Option<&'a str>>,
    body: &'a Expr,
}

fn fold_diagnostic(
    signature: &stitchwort_syntax::ast::Decl,
    equations: &[stitchwort_syntax::ast::Decl],
    is_list_type: &dyn Fn(&Expr) -> bool,
) -> Option<Diagnostic> {
    use stitchwort_syntax::ast::Decl;
    let Decl::Signature {
        name,
        ty,
        theorem: false,
        instance: false,
        synonym: false,
        decreasing: None,
        ..
    } = signature
    else {
        return None;
    };
    // The parameters' types, explicit ones only, and the result's.
    let mut doms = Vec::new();
    let mut binders = Vec::new();
    let mut layer = ty;
    loop {
        match layer {
            Expr::Pi {
                name: n,
                implicit,
                dom,
                cod,
                ..
            } => {
                binders.push(n.text.as_str());
                if !implicit {
                    doms.push(&**dom);
                }
                layer = cod;
            }
            Expr::Arrow(dom, cod) => {
                doms.push(&**dom);
                layer = cod;
            }
            _ => break,
        }
    }
    // A result that depends on a parameter, or a `Prop`, is not one a fold
    // gives; abilities in it are checked for a right fold below.
    if result_is_prop(layer)
        || binders
            .iter()
            .any(|b| *b != "_" && mentions_variable(layer, b))
    {
        return None;
    }
    let effectful = matches!(layer, Expr::Effect(..));

    // The arms: the list's column, the base arm and the step arm, with the
    // step's head and tail names; `own` is a name the list has in the
    // whole body (the `match` form's parameter), which no arm may use.
    let (list_at, base, step, head, tail, own) = fold_arms(equations)?;
    let positions = base.names.len();
    if doms.len() != positions || !is_list_type(doms[list_at]) {
        return None;
    }
    let last_segment = name.text.rsplit('.').next().unwrap_or("");
    let names_self =
        |expr: &Expr| written_name(expr).is_some_and(|n| n == name.text || n == last_segment);
    let self_refs = |expr: &Expr| {
        free_names_of(expr)
            .iter()
            .filter(|r| match r {
                Ref::Name(n) => n.text.rsplit('.').next() == Some(last_segment),
                Ref::Dot(_, field, _) => field.rsplit('.').next() == Some(last_segment),
            })
            .count()
    };
    let mentions_list = |expr: &Expr| {
        mentions_variable(expr, tail) || own.is_some_and(|own| mentions_variable(expr, own))
    };
    if self_refs(base.body) != 0 || self_refs(step.body) != 1 {
        return None;
    }
    if own.is_some_and(|own| mentions_variable(base.body, own)) {
        return None;
    }
    // A call of the definition on the tail, with each argument but the
    // list's either the parameter passed on (`Ok(i)` is the column of the one
    // that isn't, if any) or `None` if it isn't such a call.
    let recursive_call = |expr: &Expr| -> Option<Option<usize>> {
        let (head_expr, args) = call_parts(strip_brackets(expr));
        if !names_self(head_expr) || args.len() != positions {
            return None;
        }
        let mut changed = None;
        for (i, arg) in args.iter().enumerate() {
            let arg = strip_brackets(arg);
            if matches!(arg, Expr::NamedArg(..)) {
                return None;
            }
            let is_var = |want: &str| matches!(arg, Expr::Var(v) if v.text == want);
            if i == list_at {
                if !is_var(tail) {
                    return None;
                }
            } else if !step.names[i].is_some_and(is_var) {
                if changed.is_some() {
                    return None;
                }
                changed = Some(i);
            }
        }
        Some(changed)
    };
    let call = |list: &str| {
        let mut words = vec![name.text.clone()];
        for (i, n) in step.names.iter().enumerate() {
            words.push(if i == list_at {
                list.to_string()
            } else {
                n.unwrap_or("_").to_string()
            });
        }
        words.join(" ")
    };
    let x = head.unwrap_or("_");
    let list = own.unwrap_or(tail);

    if let Some(Some(acc_at)) = recursive_call(step.body) {
        // A left fold: `f (step acc x) xs`, the base the accumulator.
        let (_, args) = call_parts(strip_brackets(step.body));
        let next = args[acc_at];
        let acc = step.names[acc_at]?;
        let base_acc = base.names[acc_at]?;
        if mentions_list(next)
            || !matches!(strip_brackets(base.body), Expr::Var(v) if v.text == base_acc)
        {
            return None;
        }
        let function = step_function(next, acc, x).unwrap_or_else(|| format!("({acc} {x} => …)"));
        let written = format!("{list}.foldLeft {acc} {function}");
        let from = if x == "_" {
            format!("`{acc}`")
        } else {
            format!("`{acc}` and `{x}`")
        };
        return Some(
            Diagnostic::hint(
                FOLD,
                "this definition is a left fold: write it with `List.foldLeft`",
            )
            .with_label(name.span, format!("`{}` is `{written}`", call(list)))
            .with_label(next.span(), format!("the step, `…` above, from {from}"))
            .with_note(fold_note("foldLeft")),
        );
    }
    // A right fold: `step x (f xs)`, the call in a place that is always
    // evaluated, the base what the empty list gives.
    if effectful || mentions_list(base.body) {
        return None;
    }
    let inner = strict_self_call(step.body, &names_self)?;
    if !matches!(recursive_call(inner), Some(None))
        || std::ptr::eq(inner, strip_brackets(step.body))
    {
        return None;
    }
    // The step, other than the call on the tail, mustn't see the list.
    let mut outside = 0;
    let mut stack = vec![step.body];
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        if std::ptr::eq(e, inner) {
            continue;
        }
        if let Expr::Var(v) = e
            && (v.text == tail || own.is_some_and(|own| v.text == own))
        {
            outside += 1;
        }
        children.clear();
        sub_expressions(e, &mut children);
        stack.extend(children.iter().copied());
    }
    if outside != 0 {
        return None;
    }
    if let Some((simpler, written, label)) = simpler_than_fold(step.body, base.body, inner, x, list)
    {
        return Some(
            Diagnostic::hint(
                FOLD,
                format!("this definition is `List.{simpler}`: write it with that"),
            )
            .with_label(name.span, format!("`{}` is `{written}`", call(list)))
            .with_label(step.body.span(), label)
            .with_note(fold_note(simpler)),
        );
    }
    let acc = ["acc", "folded", "rest"]
        .into_iter()
        .find(|n| *n != x && !mentions_variable(step.body, n))?;
    let function =
        step_right_function(step.body, inner, x).unwrap_or_else(|| format!("({x} {acc} => …)"));
    let z = match strip_brackets(base.body) {
        Expr::Var(v) => v.text.clone(),
        Expr::Num(n, _) => n.to_string(),
        Expr::List(items, _) if items.is_empty() => "[]".to_string(),
        _ => "z".to_string(),
    };
    let written = format!("{list}.foldRight {z} {function}");
    let mut d = Diagnostic::hint(
        FOLD,
        "this definition is a right fold: write it with `List.foldRight`",
    )
    .with_label(name.span, format!("`{}` is `{written}`", call(list)))
    .with_label(
        step.body.span(),
        format!("the step, `…` above, with `{acc}` for this call on `{tail}`"),
    );
    if z == "z" {
        d = d.with_label(base.body.span(), "`z`, what the empty list gives");
    }
    Some(d.with_note(fold_note("foldRight")))
}

/// A right fold with `step` (whose one call of the definition is `inner`)
/// over `base` that a simpler list function says: `map` (`[e, ..f xs]` from
/// `[]`), `flatMap` (`g x ++ f xs` from `[]`), `sumBy` (`e + f xs` from `0`)
/// or `length` (`1 + f xs` or `Succ (f xs)` from `0`, the element unused).
/// Its name, the call written and the step's label.
fn simpler_than_fold(
    step: &Expr,
    base: &Expr,
    inner: &Expr,
    x: &str,
    list: &str,
) -> Option<(&'static str, String, String)> {
    let is_inner = |e: &Expr| std::ptr::eq(strip_brackets(e), inner);
    let step = strip_brackets(step);
    let base = strip_brackets(base);
    let base_nil = matches!(base, Expr::List(items, _) if items.is_empty());
    let base_zero = matches!(base, Expr::Num(n, _) if n.to_string() == "0");
    let one = |e: &Expr| matches!(strip_brackets(e), Expr::Num(n, _) if n.to_string() == "1");
    let lambda = |what: &str| format!("({x} => {what})");
    match step {
        Expr::List(items, _) if base_nil => {
            let [_, Expr::Spread(rest, _)] = items.as_slice() else {
                return None;
            };
            is_inner(rest).then(|| {
                (
                    "map",
                    format!("{list}.map {}", lambda("…")),
                    "the element's new value, `…` above".to_string(),
                )
            })
        }
        Expr::Binary(BinOp::Append, a, b, _) if base_nil && is_inner(b) => {
            let (head, args) = call_parts(strip_brackets(a));
            let function = match (written_name(head), args.as_slice()) {
                (Some(g), [arg])
                    if x != "_"
                        && g.split('.').next() != Some(x)
                        && matches!(strip_brackets(arg), Expr::Var(v) if v.text == x) =>
                {
                    g
                }
                _ => lambda("…"),
            };
            Some((
                "flatMap",
                format!("{list}.flatMap {function}"),
                "the list this element gives, `…` above".to_string(),
            ))
        }
        Expr::Binary(BinOp::Add, a, b, _) if base_zero && is_inner(b) => {
            if x == "_" && one(a) {
                return Some((
                    "length",
                    format!("{list}.length"),
                    "one for each element".to_string(),
                ));
            }
            Some((
                "sumBy",
                format!("{list}.sumBy {}", lambda("…")),
                "what this element adds, `…` above".to_string(),
            ))
        }
        _ => {
            if !base_zero || x != "_" {
                return None;
            }
            let (head, args) = call_parts(step);
            let succ = written_name(head).is_some_and(|n| n == "Succ" || n == "Nat.Succ");
            (succ && args.len() == 1 && is_inner(args[0])).then(|| {
                (
                    "length",
                    format!("{list}.length"),
                    "one for each element".to_string(),
                )
            })
        }
    }
}

fn fold_note(which: &str) -> String {
    if matches!(which, "map" | "flatMap" | "sumBy" | "length") {
        return format!(
            "`List.{which}` says what the fold does without a step to read. There is no quick \
             fix: the definition becomes another term, so proofs that use its equations \
             (`f.eq1`, `f.eq2`, `match induct`) or compute it need restating with \
             `List.{which}`'s lemmas, and a definition kept recursive for its proofs can stay as \
             it is (`@[allow \"fold\"]`)"
        );
    }
    format!(
        "`List.{which} xs initial step` runs `step` over the list{}; where `map`, `filter`, \
         `sumBy`, `all` or `any` says it, prefer that. There is no quick fix: the definition \
         becomes another term, so proofs that use its equations (`f.eq1`, `f.eq2`, `match \
         induct`) or compute it need restating with `List.{which}`'s lemmas, and a definition \
         kept recursive for its proofs can stay as it is (`@[allow \"fold\"]`)",
        if which == "foldLeft" {
            " from the left, as a loop"
        } else {
            " from the right, stack-safe"
        }
    )
}

/// The step function of a left fold whose next accumulator is `next`:
/// the name `g` when `next` is `g acc x`, a name that sees neither.
fn step_function(next: &Expr, acc: &str, x: &str) -> Option<String> {
    let (head, args) = call_parts(strip_brackets(next));
    let [a, b] = args.as_slice() else {
        return None;
    };
    let is = |e: &Expr, n: &str| matches!(strip_brackets(e), Expr::Var(v) if v.text == n);
    let g = written_name(head)?;
    let root = g.split('.').next().unwrap_or("");
    (is(a, acc) && is(b, x) && root != acc && root != x && x != "_").then_some(g)
}

/// The step function of a right fold `g x (f xs)`: the name `g`.
fn step_right_function(body: &Expr, call: &Expr, x: &str) -> Option<String> {
    let (head, args) = call_parts(strip_brackets(body));
    let [a, b] = args.as_slice() else {
        return None;
    };
    let g = written_name(head)?;
    let root = g.split('.').next().unwrap_or("");
    (matches!(strip_brackets(a), Expr::Var(v) if v.text == x)
        && std::ptr::eq(strip_brackets(b), call)
        && root != x
        && x != "_")
        .then_some(g)
}

/// The one call of the definition (`names_self` its head) inside `body`,
/// reached only through calls' arguments, operators that evaluate both
/// sides, brackets, pairs and list items: places a strict right fold also
/// evaluates. `None` if it is under an `if`, a `match`, a lambda, a `let`
/// or `&&`/`||`, or isn't there.
fn strict_self_call<'a>(body: &'a Expr, names_self: &dyn Fn(&Expr) -> bool) -> Option<&'a Expr> {
    let mut stack = vec![body];
    while let Some(e) = stack.pop() {
        let e = strip_brackets(e);
        if let Expr::App(..) = e {
            let (head, args) = call_parts(e);
            if names_self(head) {
                return Some(e);
            }
            stack.extend(args);
            continue;
        }
        match e {
            Expr::Binary(op, a, b, _) if !matches!(op, BinOp::And | BinOp::Or) => {
                stack.extend([&**a, &**b]);
            }
            Expr::Tuple(a, b, _) => stack.extend([&**a, &**b]),
            Expr::List(items, _) => stack.extend(items),
            Expr::Spread(inner, _) | Expr::Neg(inner, _, _) => stack.push(inner),
            _ => {}
        }
    }
    None
}

type FoldArms<'a> = (
    usize,
    FoldArm<'a>,
    FoldArm<'a>,
    Option<&'a str>,
    &'a str,
    Option<&'a str>,
);

/// The two arms of a definition that may be a fold: the list's column, the
/// `[]` arm, the `[x, ..xs]` arm, `x` (`None` for `_`), `xs`, and the
/// list parameter's own name in the `match` form.
fn fold_arms<'a>(equations: &'a [stitchwort_syntax::ast::Decl]) -> Option<FoldArms<'a>> {
    use stitchwort_syntax::ast::Decl;
    fn var(p: &Pattern) -> Option<&str> {
        match p {
            Pattern::Var(v) if v.text != "_" => Some(v.text.as_str()),
            _ => None,
        }
    }
    fn arm(alt: &stitchwort_syntax::ast::Alt) -> Option<(&Pattern, &Expr)> {
        match (&alt.patterns[..], &alt.guard) {
            ([p], None) => Some((p, alt.body.as_ref()?)),
            _ => None,
        }
    }
    let cons = |p: &'a Pattern| match p {
        Pattern::Cons(head, tail, _) => {
            let head = match &**head {
                Pattern::Wildcard(_) => None,
                other => Some(var(other)?),
            };
            Some((head, var(tail)?))
        }
        _ => None,
    };
    match equations {
        [
            Decl::Equation {
                patterns: first,
                guard: None,
                rhs: Some(first_body),
                arm: Some(h),
                ..
            },
            Decl::Equation {
                patterns: second,
                guard: None,
                rhs: Some(second_body),
                arm: Some(h2),
                ..
            },
        ] if h == h2 && first.len() == second.len() && first.len() > *h => {
            let list_at = (*h..first.len()).find(|&i| {
                matches!(first[i], Pattern::Nil(_)) && cons(&second[i]).is_some()
                    || matches!(second[i], Pattern::Nil(_)) && cons(&first[i]).is_some()
            })?;
            let (base_pats, base_body, step_pats, step_body) =
                if matches!(first[list_at], Pattern::Nil(_)) {
                    (first, first_body, second, second_body)
                } else {
                    (second, second_body, first, first_body)
                };
            // `ignored`: a `_` is allowed (a name of `None`). The `[]` arm
            // may ignore a parameter the step passes on, as
            // `L-UNUSED-PATTERN` asks of it; the step must name them.
            let names = |pats: &'a [Pattern], ignored: bool| -> Option<Vec<Option<&'a str>>> {
                (pats.iter().enumerate())
                    .map(|(i, p)| {
                        let wildcard = matches!(p, Pattern::Wildcard(_))
                            || matches!(p, Pattern::Var(v) if v.text == "_");
                        if i == list_at || (ignored && wildcard) {
                            Some(None)
                        } else {
                            var(p).map(Some)
                        }
                    })
                    .collect()
            };
            let (head, tail) = cons(&step_pats[list_at])?;
            Some((
                list_at,
                FoldArm {
                    names: names(base_pats, true)?,
                    body: base_body,
                },
                FoldArm {
                    names: names(step_pats, false)?,
                    body: step_body,
                },
                head,
                tail,
                None,
            ))
        }
        [
            Decl::Equation {
                patterns,
                guard: None,
                rhs:
                    Some(Expr::Match {
                        scrutinees,
                        alts,
                        kind: MatchKind::Match,
                        ..
                    }),
                arm: None,
                ..
            },
        ] => {
            let [scrutinee] = scrutinees.as_slice() else {
                return None;
            };
            let Expr::Var(own) = &scrutinee.expr else {
                return None;
            };
            let params: Vec<&str> = patterns.iter().map(var).collect::<Option<_>>()?;
            let list_at = params.iter().position(|p| *p == own.text)?;
            if scrutinee.name.is_some() {
                return None;
            }
            let [a, b] = alts.as_slice() else {
                return None;
            };
            let (pa, ba) = arm(a)?;
            let (pb, bb) = arm(b)?;
            let (base_body, step_pattern, step_body) = match (pa, pb) {
                (Pattern::Nil(_), other) => (ba, other, bb),
                (other, Pattern::Nil(_)) => (bb, other, ba),
                _ => return None,
            };
            let (head, tail) = cons(step_pattern)?;
            let names: Vec<Option<&str>> = (params.iter().enumerate())
                .map(|(i, p)| (i != list_at).then_some(*p))
                .collect();
            Some((
                list_at,
                FoldArm {
                    names: names.clone(),
                    body: base_body,
                },
                FoldArm {
                    names,
                    body: step_body,
                },
                head,
                tail,
                Some(own.text.as_str()),
            ))
        }
        _ => None,
    }
}

fn composition_diagnostic(expr: &Expr) -> Option<Diagnostic> {
    let functions = composition_of(expr)?;
    let names: Option<Vec<String>> = (functions.iter()).map(|f| written_name(f)).collect();
    let composed = names?.join(" ∘ ");
    Some(
        Diagnostic::hint(
            COMPOSE,
            format!("write this lambda as a composition: `{composed}`"),
        )
        .with_label(expr.span(), format!("write `{composed}`"))
        .with_note(
            "`g ∘ f` is `g` after `f`, the way `x => g (f x)` writes it, so the two are \
             convertible but not written alike and an edited declaration's hash moves \
             (docs/syntax.md, \"Composition\"); the quick fix \"Write a composition\" does it",
        ),
    )
}

/// Drops the `L-MEMBERSHIP-LIST` hints from `found[from..]`. In a proof the
/// test is a copy of a program's term, which `x ∈ xs` (only convertible with
/// it) would no longer match, and its fix is never applied to a theorem's
/// statement, so the hint would sit there unanswerable.
fn drop_membership_list(found: &mut Vec<Diagnostic>, from: usize) {
    let mut at = 0;
    found.retain(|d| {
        at += 1;
        at <= from || d.code != MEMBERSHIP_LIST
    });
}

fn method_section_diagnostic(expr: &Expr) -> Option<Diagnostic> {
    let (fields, more) = method_section_of(expr)?;
    let rest = if more { " …" } else { "" };
    let section = format!(".{}{rest}", fields.join("."));
    Some(
        Diagnostic::hint(
            METHOD_SECTION,
            format!("write this lambda as a method section: `{section}`"),
        )
        .with_label(
            expr.span(),
            if more {
                format!(
                    "write `{}`, then the rest of the body as written",
                    section.trim_end_matches(" …")
                )
            } else {
                format!("write `{section}`")
            },
        )
        .with_note(
            "a method section `.f.g args` is the lambda `x => x.f.g args`, with the receiver \
             left out, except that `.f` alone is the function `T.f` itself, a convertible but \
             different term, so the declaration's hash may change; as an argument it takes no \
             arguments, so a section with some is bracketed (docs/syntax.md, \"Method \
             sections\"); the quick fix \"Write a method section\" does it",
        ),
    )
}

/// How a membership written the long way is spelled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemberForm {
    /// `List.Mem x xs`.
    Mem,
    /// `c.contains x` or `contains c x`.
    Contains,
    /// `c.contains x = True`.
    ContainsTrue,
}

/// What a `contains` is called on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Container {
    List,
    Set,
    Map,
    Bag,
    BiMap,
}

/// A membership written the long way, possibly under `!` or `¬`, which
/// `x ∈ c` and `x ∉ c` write shorter: found in the syntax alone, before the
/// names are resolved.
pub struct Membership<'a> {
    pub form: MemberForm,
    pub negated: bool,
    pub elem: &'a Expr,
    pub container: &'a Expr,
    /// The function (`List.Mem`, `Set.contains`) or the field `contains`.
    pub head: &'a stitchwort_syntax::ast::Name,
    /// Whether it is written `c.contains x`.
    pub dotted: bool,
    /// The expressions inside that are part of it, so they are not reported
    /// on their own.
    pub inner: [*const Expr; 3],
}

pub fn strip_brackets(mut e: &Expr) -> &Expr {
    while let Expr::Bracketed(inner, _) = e {
        e = inner;
    }
    e
}

/// A chain step written `a.f` or `a |> .f`, with no arguments or further
/// fields: the field's name and the value it is applied to.
fn dot_step(expr: &Expr) -> Option<(&stitchwort_syntax::ast::Name, &Expr)> {
    match expr {
        Expr::Field(receiver, name, _) => Some((name, receiver)),
        Expr::Pipe(value, section) => {
            let Expr::Lam(names, body, _) = &**section else {
                return None;
            };
            let [param] = &names[..] else {
                return None;
            };
            let Expr::Field(receiver, name, _) = strip_brackets(body) else {
                return None;
            };
            (param.text == stitchwort_syntax::ast::SECTION
                && matches!(&**receiver, Expr::Var(v) if v.text == param.text))
            .then_some((name, value))
        }
        _ => None,
    }
}

/// `expr` as `r.map f` followed by `.sum`, or as `List.sum (r.map f)` or
/// `r.map f |> List.sum`, by its syntax alone: the `sum` and `map` names, the
/// receiver `r` and the function `f`. Whether the names are the library's is
/// for the checker's facts to say.
pub fn sum_by_parts(expr: &Expr) -> Option<SumByCall<'_>> {
    map_fold_parts(expr, "sum")
}

/// `sum_by_parts` for `product`: `r.map f` followed by `.product`.
pub fn product_by_parts(expr: &Expr) -> Option<SumByCall<'_>> {
    map_fold_parts(expr, "product")
}

/// `sum_by_parts` for `concat`: `r.map f` followed by `.concat`.
pub fn flat_map_parts(expr: &Expr) -> Option<SumByCall<'_>> {
    map_fold_parts(expr, "concat")
}

fn map_fold_parts<'a>(expr: &'a Expr, fold: &str) -> Option<SumByCall<'a>> {
    let called = |n: &str| n.rsplit('.').next() == Some(fold);
    let (sum, mid, dotted) = match expr {
        Expr::App(f, arg) if matches!(&**f, Expr::Var(n) if called(&n.text)) => {
            let Expr::Var(n) = &**f else { return None };
            (n, &**arg, false)
        }
        Expr::Pipe(value, f) if matches!(&**f, Expr::Var(n) if called(&n.text)) => {
            let Expr::Var(n) = &**f else { return None };
            (n, &**value, false)
        }
        _ => {
            let (sum, mid) = dot_step(expr)?;
            (sum, mid, true)
        }
    };
    if dotted && sum.text != fold {
        return None;
    }
    let (head, args) = call_parts(strip_brackets(mid));
    match (head, &args[..]) {
        (Expr::Field(receiver, map, _), [function]) => (map.text == "map").then_some(SumByCall {
            sum,
            dotted,
            map,
            map_dotted: true,
            receiver,
            function,
        }),
        // `List.map xs f`: the prefix call.
        (Expr::Var(map), [receiver, function]) => (map.text.rsplit('.').next() == Some("map"))
            .then_some(SumByCall {
                sum,
                dotted,
                map,
                map_dotted: false,
                receiver,
                function,
            }),
        _ => None,
    }
}

/// `expr` as a `get` followed by a `getOrElse`, by its syntax alone: the
/// names, the map, the key and the fallback. Whether the names are the
/// library's is for the checker's facts to say.
pub fn get_or_parts(expr: &Expr) -> Option<GetOrCall<'_>> {
    // The option and the `getOrElse` step: piped, a field call or applied.
    let (option, or, dotted_or, fallback) = match expr {
        Expr::Pipe(value, section) => {
            let Expr::Lam(names, body, _) = &**section else {
                return None;
            };
            let [param] = &names[..] else {
                return None;
            };
            if param.text != stitchwort_syntax::ast::SECTION {
                return None;
            }
            let Expr::App(f, fallback) = strip_brackets(body) else {
                return None;
            };
            let Expr::Field(receiver, or, _) = &**f else {
                return None;
            };
            if !matches!(&**receiver, Expr::Var(v) if v.text == param.text) {
                return None;
            }
            (&**value, or, true, &**fallback)
        }
        Expr::App(f, fallback) => match &**f {
            Expr::Field(option, or, _) => (&**option, or, true, &**fallback),
            Expr::App(g, option) => {
                let Expr::Var(or) = &**g else { return None };
                (&**option, or, false, &**fallback)
            }
            _ => return None,
        },
        _ => return None,
    };
    if or.text.rsplit('.').next() != Some("getOrElse") {
        return None;
    }
    let (head, args) = call_parts(strip_brackets(option));
    match (head, &args[..]) {
        (Expr::Field(map, get, _), [key]) if get.text == "get" => Some(GetOrCall {
            get,
            or,
            dotted_get: true,
            dotted_or,
            map,
            key,
            fallback,
        }),
        (Expr::Var(get), [map, key]) if get.text.rsplit('.').next() == Some("get") => {
            Some(GetOrCall {
                get,
                or,
                dotted_get: false,
                dotted_or,
                map,
                key,
                fallback,
            })
        }
        _ => None,
    }
}

/// The parts of a `get` followed by a `getOrElse`, as written.
pub struct GetOrCall<'a> {
    pub get: &'a stitchwort_syntax::ast::Name,
    pub or: &'a stitchwort_syntax::ast::Name,
    /// `get` written as `m.get key`, not `Map.get m key`.
    pub dotted_get: bool,
    /// `getOrElse` written after a dot or a `|> .`, not `Option.getOrElse`.
    pub dotted_or: bool,
    pub map: &'a Expr,
    pub key: &'a Expr,
    pub fallback: &'a Expr,
}

/// The parts of a `map` followed by a `sum`, as written.
pub struct SumByCall<'a> {
    /// Written `.sum` after the map, not as `List.sum` applied to it.
    pub dotted: bool,
    pub sum: &'a stitchwort_syntax::ast::Name,
    pub map: &'a stitchwort_syntax::ast::Name,
    /// Written `xs.map f`, not `List.map xs f`.
    pub map_dotted: bool,
    pub receiver: &'a Expr,
    pub function: &'a Expr,
}

/// A call of `union` or `intersect` on two operands, as written.
pub struct SetOperatorCall<'a> {
    /// `union`, not `intersect`.
    pub union: bool,
    /// Written `a.union b`, not `Set.union a b`.
    pub dotted: bool,
    pub left: &'a Expr,
    pub right: &'a Expr,
    /// The name of the function (or the field after the dot).
    pub head: &'a stitchwort_syntax::ast::Name,
}

/// `expr` as `a.union b`, `Set.union a b` or an `intersect` of the same
/// shapes, by its syntax alone: whether it is the library's `Set` function
/// is for the checker's facts to say.
pub fn set_operator_parts(expr: &Expr) -> Option<SetOperatorCall<'_>> {
    let Expr::App(f, right) = expr else {
        return None;
    };
    let which = |name: &str| match name.rsplit('.').next() {
        Some("union") => Some(true),
        Some("intersect") => Some(false),
        _ => None,
    };
    match &**f {
        Expr::Field(left, name, _) => Some(SetOperatorCall {
            union: which(&name.text)?,
            dotted: true,
            left,
            right,
            head: name,
        }),
        Expr::App(g, left) => match &**g {
            Expr::Var(n) => Some(SetOperatorCall {
                union: which(&n.text)?,
                dotted: false,
                left,
                right,
                head: n,
            }),
            _ => None,
        },
        _ => None,
    }
}

/// `expr` as the record `{ head = x, tail = [..] }`, a literal tail: its
/// head and its tail's items.
pub fn non_empty_record(expr: &Expr) -> Option<(&Expr, &[Expr])> {
    let Expr::Record {
        base: None, fields, ..
    } = expr
    else {
        return None;
    };
    let [(a, x), (b, y)] = &fields[..] else {
        return None;
    };
    let (head, tail) = match (a.text.as_str(), b.text.as_str()) {
        ("head", "tail") => (x, y),
        ("tail", "head") => (y, x),
        _ => return None,
    };
    let Expr::List(items, _) = tail else {
        return None;
    };
    Some((head, items))
}

/// The call `List.Mem x xs`, `c.contains x` or `contains c x`: its form,
/// element, container and head.
fn membership_call(
    e: &Expr,
) -> Option<(
    MemberForm,
    &Expr,
    &Expr,
    &stitchwort_syntax::ast::Name,
    bool,
)> {
    let Expr::App(f, x) = e else {
        return None;
    };
    match &**f {
        Expr::Field(receiver, name, _) if name.text == "contains" => {
            Some((MemberForm::Contains, x, receiver, name, true))
        }
        Expr::App(g, y) => match &**g {
            Expr::Var(n) if n.text.ends_with("Mem") => Some((MemberForm::Mem, y, x, n, false)),
            Expr::Var(n) if n.text.ends_with("contains") => {
                Some((MemberForm::Contains, x, y, n, false))
            }
            _ => None,
        },
        _ => None,
    }
}

/// `expr` as a membership written the long way, if it is one.
pub fn membership_parts(expr: &Expr) -> Option<Membership<'_>> {
    let mut inner = [std::ptr::null::<Expr>(); 3];
    let (negated, core) = match expr {
        Expr::App(f, arg) if matches!(&**f, Expr::Var(n) if n.text == "Std.Bool.not") => {
            inner[0] = &**arg as *const Expr;
            (true, strip_brackets(arg))
        }
        _ => (false, expr),
    };
    inner[1] = core as *const Expr;
    let (form, elem, container, head, dotted) = match core {
        Expr::Binary(BinOp::Eq, l, r, _) if matches!(&**r, Expr::Var(n) if n.text.ends_with("True")) =>
        {
            inner[2] = &**l as *const Expr;
            let (form, elem, container, head, dotted) = membership_call(l)?;
            if form != MemberForm::Contains {
                return None;
            }
            (MemberForm::ContainsTrue, elem, container, head, dotted)
        }
        _ => membership_call(core)?,
    };
    Some(Membership {
        form,
        negated,
        elem,
        container,
        head,
        dotted,
        inner,
    })
}

/// A `∀ (x: T) => x ∈ c → P` or `∃ (x: T) => x ∈ c ∧ P` that `∀ (x ∈ c) =>
/// P` writes shorter (docs/proposals/bounded-quantifiers.md §8): found in
/// the syntax alone.
pub struct BoundedFold<'a> {
    pub name: &'a stitchwort_syntax::ast::Name,
    /// The binder's written type; `None` for a bare name.
    pub ty: Option<&'a Expr>,
    pub premise: &'a Expr,
    pub range: &'a Expr,
    /// What follows the premise and its `→` or `∧`.
    pub rest: &'a Expr,
    /// The whole `∀` or `∃`, from its keyword.
    pub span: Span,
}

/// Whether `expr` mentions a variable written `name`, or a field of it.
pub(crate) fn mentions_variable(expr: &Expr, name: &str) -> bool {
    let mut stack = vec![expr];
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        if let Expr::Var(v) = e
            && (v.text == name
                || v.text
                    .strip_prefix(name)
                    .is_some_and(|r| r.starts_with('.')))
        {
            return true;
        }
        children.clear();
        sub_expressions(e, &mut children);
        stack.extend(children.iter().copied());
    }
    false
}

/// `expr`, a `∀` or an `∃`, as the long form of a bounded binder, if its
/// last binder is followed by its own membership. A function type's
/// binder that starts one byte after its span starts is a header's
/// parameter, `(x: T): x ∈ c → P`, which no `∀` can fold.
pub fn bounded_fold(expr: &Expr) -> Option<BoundedFold<'_>> {
    let (name, ty, premise, rest, span) = match expr {
        Expr::Pi {
            name,
            implicit: false,
            auto: false,
            dom,
            cod,
            span,
        } => {
            let Expr::Arrow(premise, rest) = &**cod else {
                return None;
            };
            if name.span.start == span.start + 1 {
                return None;
            }
            let ty = (!matches!(&**dom, Expr::Hole(h) if *h == name.span)).then_some(&**dom);
            (name, ty, &**premise, &**rest, *span)
        }
        Expr::App(f, lambda) => {
            let Expr::App(exists, _) = &**f else {
                return None;
            };
            let Expr::Var(keyword) = &**exists else {
                return None;
            };
            if keyword.text != "Std.Exists" {
                return None;
            }
            let (name, ty, body, lam) = match &**lambda {
                Expr::TypedLam(name, Mode::Explicit, ty, body, span) => {
                    (name, Some(&**ty), &**body, *span)
                }
                Expr::Lam(names, body, span) if names.len() == 1 => {
                    (&names[0], None, &**body, *span)
                }
                _ => return None,
            };
            let Expr::Binary(BinOp::And, premise, rest, _) = body else {
                return None;
            };
            (name, ty, &**premise, &**rest, keyword.span.to(lam))
        }
        _ => return None,
    };
    let Expr::Binary(BinOp::In, elem, range, _) = premise else {
        return None;
    };
    let Expr::Var(var) = &**elem else {
        return None;
    };
    // A short form's premise is built with the binder's own name.
    if var.text != name.text || var.span == name.span || mentions_variable(range, &name.text) {
        return None;
    }
    Some(BoundedFold {
        name,
        ty,
        premise,
        range,
        rest,
        span,
    })
}

/// A `∀ (x ∈ a) => x ∈ b` written with the bounded binder, whose body is
/// the same variable's membership in another collection: what `a ⊆ b`
/// writes shorter (D3930, docs/proposals/set-operators.md §2 P). Found in
/// the syntax alone; the lint also asks that both sides elaborated as
/// collections `⊆` takes.
pub struct SubsetFold<'a> {
    pub left: &'a Expr,
    pub right: &'a Expr,
    /// The whole `∀`, from its keyword.
    pub span: Span,
}

pub fn subset_fold(expr: &Expr) -> Option<SubsetFold<'_>> {
    let Expr::Pi {
        name,
        implicit: false,
        auto: false,
        dom,
        cod,
        span,
    } = expr
    else {
        return None;
    };
    // Only a binder written `(x ∈ a)` (or a bare `x`), not `(x: T)`:
    // `L-BOUNDED-FORALL` folds a written type first.
    if !matches!(&**dom, Expr::Hole(h) if *h == name.span) {
        return None;
    }
    // Not a function type's header parameter `(x: T): …`.
    if name.span.start == span.start + 1 {
        return None;
    }
    let Expr::Arrow(premise, rest) = &**cod else {
        return None;
    };
    // The premise's variable is the binder's own: the binder is `(x ∈ a)`.
    let Expr::Binary(BinOp::In, elem, left, _) = &**premise else {
        return None;
    };
    let Expr::Var(var) = strip_brackets(elem) else {
        return None;
    };
    if var.text != name.text || var.span != name.span {
        return None;
    }
    // The body is the variable's own membership, written once, in a
    // collection that doesn't mention it.
    let Expr::Binary(BinOp::In, elem, right, _) = strip_brackets(rest) else {
        return None;
    };
    let Expr::Var(var) = strip_brackets(elem) else {
        return None;
    };
    if var.text != name.text || var.span == name.span {
        return None;
    }
    if mentions_variable(left, &name.text) || mentions_variable(right, &name.text) {
        return None;
    }
    Some(SubsetFold {
        left,
        right,
        span: *span,
    })
}

/// The start and end of a written `List.range a b`, whatever the name.
pub fn range_args(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::App(f, end) = expr else {
        return None;
    };
    let Expr::App(head, start) = &**f else {
        return None;
    };
    // `List.rangeFrom count start` has its arguments the other way round
    // and no range is the same term as it; `range_from_args` is its case.
    matches!(&**head, Expr::Var(n) if n.text.ends_with("range")).then_some((&**start, &**end))
}

/// The start and end of a written `List.rangeFrom (b - a) a`, whatever the
/// name: the range `a ..< b` it unfolds from.
pub fn range_from_args(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::App(f, start) = expr else {
        return None;
    };
    let Expr::App(head, count) = &**f else {
        return None;
    };
    matches!(&**head, Expr::Var(n) if n.text.ends_with("rangeFrom"))
        .then(|| range_from_ends(count, start))
        .flatten()
}

/// The end `b` and start `a` of `rangeFrom count start`, if `count` is
/// `b - a` and `start` is `a`.
fn range_from_ends<'a>(count: &'a Expr, start: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
    let Expr::Binary(BinOp::Sub, end, taken, _) = strip_brackets(count) else {
        return None;
    };
    same_expr(taken, start).then_some((start, &**end))
}

/// Whether `end` is `b + 1`, and so `List.range a end` is `a ..= b`.
pub fn range_through_of(end: &Expr) -> bool {
    matches!(end, Expr::Binary(BinOp::Add, _, one, _) if matches!(&**one, Expr::Num(n, _) if n.bits() == 1))
}

fn range_diagnostic(span: Span, _start: &Expr, end: &Expr, from_call: bool) -> Diagnostic {
    let (call, range) = if range_through_of(end) {
        ("List.range a (b + 1)", "a ..= b")
    } else {
        ("List.range a b", "a ..< b")
    };
    let note = if from_call {
        "`List.range a b` unfolds to `List.rangeFrom (b - a) a`, so `a ..< b` has the same value \
         but is a different term (it converts to the call, it is not written the same); the quick \
         fix \"Write a range\" does it (docs/syntax.md, \"Ranges\")"
    } else {
        "`a ..< b` is `List.range a b` and `a ..= b` is `List.range a (b + 1)`, the same term \
         (docs/syntax.md, \"Ranges\"); the quick fix \"Write a range\" does it"
    };
    Diagnostic::hint(RANGE, format!("write `{call}` as the range `{range}`"))
        .with_label(span, format!("write `{range}`"))
        .with_note(note)
}

/// A block that reads a `List` with `<-` (`arrow-list`).
struct ArrowList {
    generators: usize,
    /// The `if c then … else []` around its last line.
    guards: usize,
    end: ArrowEnd,
    /// The arrows after the first, which aren't reported again.
    inner: Vec<*const Expr>,
}

enum ArrowEnd {
    /// `[r]`: the comprehension's result is `r`.
    Single,
    /// Any other list: the comprehension's result is a spread of it.
    Other,
}

/// The arrows lower to nested `List.flatMap`s and the comprehension's last
/// generator to `List.map` or `List.filterMap`: equal by
/// `List.mapIsFlatMap`, not by conversion, so the hint has no fix and shows
/// the comprehension instead.
fn arrow_list_diagnostic(span: Span, arrow: &ArrowList) -> Diagnostic {
    let mut qualifiers: Vec<&str> = ["p in xs", "q in ys", "r in zs"]
        .into_iter()
        .take(arrow.generators.min(3))
        .collect();
    if arrow.generators > 3 {
        qualifiers.push("…");
    }
    let guards = ["if c", "if d"];
    qualifiers.extend(guards.iter().take(arrow.guards.min(2)));
    if arrow.guards > 2 {
        qualifiers.push("…");
    }
    let result = match arrow.end {
        ArrowEnd::Single => "e",
        ArrowEnd::Other => "..e",
    };
    let comprehension = format!("[for {} => {result}]", qualifiers.join(", "));
    let d = Diagnostic::hint(
        ARROW_LIST,
        format!("this block reads a `List` with `<-`; a list comprehension says it directly: `{comprehension}`"),
    )
    .with_label(span, format!("could be `{comprehension}`"));
    match arrow.end {
        ArrowEnd::Single => d.with_note(
            "each `let p <- xs` is a generator `p in xs`, each `if c then … else []` around the \
             last line a guard `if c`, and the last line's single element `[e]` the result \
             (docs/syntax.md, \"List comprehensions\")",
        ),
        ArrowEnd::Other => d.with_note(
            "each `let p <- xs` is a generator `p in xs`, and the list the block ends with is \
             joined in as a spread result, `=> ..e` (docs/syntax.md, \"List comprehensions\")",
        ),
    }
}

/// The span of a call whose last argument is a lambda, with the bracket that
/// closes the lambda's: a lambda's span stops inside its brackets, which
/// would end the underline one character short.
fn with_closing_bracket(call: &Expr) -> Span {
    let mut last = call;
    while let Expr::App(_, b) | Expr::Pipe(_, b) = last {
        last = b;
    }
    let mut span = call.span();
    if matches!(last, Expr::Lam(..)) {
        span.end += 1;
    }
    span
}

fn comprehension_diagnostic(span: Span, spread: bool) -> Diagnostic {
    let result = if spread { "..e" } else { "e" };
    Diagnostic::hint(
        COMPREHENSION,
        "this nest of `flatMap`s is a list comprehension: write `[for … => …]`",
    )
    .with_label(
        span,
        format!("write `[for p in xs, q in ys => {result}]`, without the lambdas"),
    )
    .with_note(
        "`[for p in xs, q in ys, if c => e]` is the same term as the nest of `flatMap`, `map` \
         and `filterMap` calls (docs/syntax.md, \"List comprehensions\"); the quick fix \
         \"Write a list comprehension\" does it",
    )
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

fn to_set_to_list_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::hint(
        TO_SET_TO_LIST,
        "this list is turned into a set and straight back: `toSet.toList` sorts it and removes \
         its duplicates",
    )
    .with_label(
        span,
        "if the order doesn't matter, or first-occurrence order is wanted, write `xs.unique`",
    )
    .with_note(
        "`List.unique` keeps each element once, in the order it first appears, where \
         `toSet.toList` sorts them: the two lists hold the same elements (`List.memUnique`, \
         which takes the place of `Set.memToListFromList` in proofs), so pick the one you mean. \
         No fix is offered, since the orders differ.",
    )
}

/// A `/` or `%` whose right operand is a written zero, `0` or `0.0`.
fn literal_zero_divisor_diagnostic(divisor: &Expr, op: BinOp) -> Option<Diagnostic> {
    let zero = match divisor {
        Expr::Num(k, _) => k == &BigUint::default(),
        Expr::Float(text, _) => text.parse::<f64>().is_ok_and(|x| x == 0.0),
        _ => false,
    };
    if !zero {
        return None;
    }
    let (message, note) = if op == BinOp::Mod {
        (
            "`a % 0` gives the dividend on `Nat` and `Int`, and the NaN on `Float`",
            "`a % 0` is `a` on `Nat` and `Int` because `a % b` is `a - (a / b) * b` and \
             `a / 0` is `0`; on `Float` it is the NaN, as `x % 0` is in JavaScript",
        )
    } else {
        (
            "dividing by zero gives `0` on `Nat`, `Int` and `Rat`, and an infinity or the NaN \
             on `Float`",
            "`/` is total on every number type (D2469), so this is a value rather than an \
             error; `0 / 0` is the NaN on `Float` too",
        )
    };
    Some(
        Diagnostic::warning(LITERAL_ZERO_DIVISOR, message)
            .with_label(divisor.span(), "the divisor is zero")
            .with_note(note),
    )
}

/// The expression a block gives: what follows its `let`s, local definitions
/// and effect lines, or the expression itself if it is no block.
pub fn block_last(mut expr: &Expr) -> &Expr {
    while let Expr::Let { body, .. } | Expr::LocalDefs { body, .. } | Expr::Seq(_, body) = expr {
        expr = body;
    }
    expr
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

fn or_fail_diagnostic(result: bool, span: Span) -> Diagnostic {
    let (ty, written, call) = if result {
        (
            "Result",
            "`Ok x => x` and `Err e => Fail.fail e`",
            "`.orFail`",
        )
    } else {
        (
            "Option",
            "`Some x => x` and `None => Fail.fail msg`",
            "`.orFail msg`",
        )
    };
    Diagnostic::hint(
        OR_FAIL,
        format!(
            "this `match` on {} `{ty}` is `.orFail`",
            if result { "a" } else { "an" }
        ),
    )
    .with_label(span, format!("write {call} for {written}"))
    .with_note(format!(
        "`{ty}.orFail` is defined by exactly these two alternatives, so the result is the same \
         term up to unfolding; the quick fix \"Write `.orFail`\" does it"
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

fn generator_to_list_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::hint(
        GENERATOR_TO_LIST,
        "a generator reads a `NonEmptyList` itself: drop `.toList`".to_string(),
    )
    .with_label(span, "the generator's source can be the `NonEmptyList`")
    .with_note(
        "`for x in xs` on a `NonEmptyList` reads it through its `toList` first, so this is the same \
         term; the quick fix \"Drop `.toList`\" does it",
    )
}

fn match_or_fail_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::hint(
        MATCH_OR_FAIL,
        "write `let x := o.orFail msg`: the `match` only names an equation the lines below find"
            .to_string(),
    )
    .with_label(span, "this `match` is `let x := o.orFail msg`")
    .with_note(
        "`let x := o.orFail msg` gives the lines below it the fact `o = Some x` unnamed, as \
         the named `match` does, and `auto` finds it in an `[auto]` argument. The program here \
         doesn't write the equation's name where it would be needed, and the rewritten form \
         checks. There is no quick fix: the term changes",
    )
}

fn require_ensure_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::hint(
        REQUIRE_ENSURE,
        "write `Fail.ensure c msg`: the proof it gives is never named".to_string(),
    )
    .with_label(span, "this `Fail.require` is `Fail.ensure c msg`")
    .with_note(
        "`Fail.ensure c msg` as a line gives the lines below it the fact `c = True` unnamed, \
         and `auto` finds it; the program here doesn't write the proof's name where it would \
         be needed, and the rewritten form checks. There is no quick fix: the term changes",
    )
}

/// `L-THEN-UNUSED` on the `t` of a `cases then t`, written at `body`.
fn then_unused_diagnostic(body: Span) -> Diagnostic {
    Diagnostic::hint(THEN_UNUSED, "no case needed this `then`")
        .with_label(body, "never tried: each case closes before it")
        .with_note(
            "it isn't checked either, so a misspelt name in it goes unnoticed; without the \
             `then` the proof is the same",
        )
}

/// The hint for the name `h` of an `if h: cond`, underlining `h:`. A label on
/// each `arithmetic [...]` of the branches that lists `h` says which items
/// are `h` ("item 2", "items 1,3", counting from 1), which [`fix_data`] turns into the
/// fix's data: the fix cannot find those lists from the name alone.
fn if_name_unused_diagnostic(h: &Name, lists: &[crate::lint_if_name::ArithmeticUse]) -> Diagnostic {
    // The colon is written right after the name in every formatted source.
    let span = Span {
        end: h.span.end + 1,
        ..h.span
    };
    let mut d = if_name_unused_text(&h.text, !lists.is_empty(), span);
    for l in lists {
        let items: Vec<String> = l.names.iter().map(|i| (i + 1).to_string()).collect();
        let which = if items.len() == 1 { "item" } else { "items" };
        d = d.with_label(
            l.omega,
            format!("`{}` is listed here ({which} {})", h.text, items.join(",")),
        );
    }
    d
}

fn if_name_unused_text(name: &str, arithmetic: bool, span: Span) -> Diagnostic {
    if arithmetic {
        Diagnostic::hint(
            IF_NAME_UNUSED,
            format!("drop the name `{name}`: `arithmetic` reads the condition"),
        )
        .with_label(
            span,
            format!("`{name}` is only listed in `arithmetic [...]`"),
        )
        .with_note(format!(
            "the branches have the condition in scope without a name, and `arithmetic` reads \
             every fact in scope, so listing it adds nothing. The quick fix drops `{name}:` and \
             the listed `{name}`; it changes the proof terms, so `stitchwort lint \
             --fix=if-name-unused` applies it, and only where the check afterwards is clean"
        ))
    } else {
        Diagnostic::hint(
            IF_NAME_UNUSED,
            format!("drop the name `{name}`: the branches don't mention it"),
        )
        .with_label(span, format!("`{name}` isn't mentioned in either branch"))
        .with_note(format!(
            "the name is only for writing it in a branch: what reads the facts in scope \
             (`arithmetic`, `byFacts`, `cases`, `auto`) finds the condition of `if cond then … \
             else …` without one; the quick fix drops `{name}:`"
        ))
    }
}

fn bool_false_prop_diagnostic(name: &str, span: Span) -> Diagnostic {
    let (prop, what) = if name == "False" {
        ("Void", "the empty proposition")
    } else {
        ("Unit", "the trivially true proposition")
    };
    Diagnostic::hint(
        BOOL_FALSE_PROP,
        format!("`{name}` here is the `Bool`, read as `{name} = True`: write `{prop}`"),
    )
    .with_label(
        span,
        format!("a proposition is expected, so this is `{name} = True`"),
    )
    .with_note(format!(
        "`{prop}` is {what}. The quick fix writes it; the statement's term changes, so `stitchwort \
         lint --fix=bool-false-prop` applies it, and only where the check afterwards is clean. \
         Allow it with `@[allow \"bool-false-prop\"]` where the `Bool` is meant"
    ))
}

/// What a sum's `toList` was of, when `sumBy` has a form of its own there.
#[derive(Clone, Copy)]
enum SumByContainer {
    Set,
    Map,
}

fn sum_by_diagnostic(
    span: Span,
    container: Option<SumByContainer>,
    nat: bool,
    map_lambda: bool,
) -> Diagnostic {
    let (own, label) = match (container, nat) {
        (None, _) => ("", "write `xs.sumBy f`"),
        (Some(SumByContainer::Set), true) => (
            ". The values added are `Nat`s, so the fix skips the list too: a `Set` has its own \
             `s.sumBy f` (`Set.sumByToList` proves it equal to `s.toList.sumBy f`)",
            "write `s.sumBy f`",
        ),
        (Some(SumByContainer::Map), true) => (
            ". The values added are `Nat`s, so the fix skips the list of pairs too: a `Map` has \
             its own `m.sumBy (key value => …)` (`Map.sumByToList` proves it equal to \
             `m.toList.sumBy (entry => …)`); where the function isn't a lambda over the pair's \
             `.fst` and `.snd`, the fix keeps the list",
            if map_lambda {
                "write `m.sumBy (key value => …)`"
            } else {
                "write `m.toList.sumBy f`"
            },
        ),
        (Some(SumByContainer::Set), false) => (
            ". When the values added are `Nat`s, a `Set` has its own `s.sumBy f`, which skips \
             the list too (`Set.sumByToList` proves it equal to `s.toList.sumBy f`); the quick \
             fix keeps the list, which works for any number type",
            "write `xs.sumBy f`",
        ),
        (Some(SumByContainer::Map), false) => (
            ". When the values added are `Nat`s, a `Map` has its own `m.sumBy (key value => …)`, \
             which skips the list of pairs too (`Map.sumByToList` proves it equal to \
             `m.toList.sumBy (entry => …)`); the quick fix keeps the list, which works for any \
             number type",
            "write `xs.sumBy f`",
        ),
    };
    Diagnostic::hint(
        SUM_BY,
        "a `map` straight into a `sum`: write `xs.sumBy f`, one pass with no intermediate list"
            .to_string(),
    )
    .with_label(span, label)
    .with_note(format!(
        "`List.sumMap` proves `(xs.map f).sum` equal to `xs.sumBy f`; the quick fix \"Write \
         `.sumBy`\" does it, and `stitchwort lint --fix=sum-by` applies it only where the \
         check afterwards is clean{own}"
    ))
}

/// Whether `ty`, the type of a `map` call, is `List Nat`, or a computation
/// of one that performs nothing and can't diverge (`CompIn Empty (List
/// Nat)`, `CompD Total Empty (List Nat)`): only then does `s.sumBy f` say
/// the same. Each argument is forced on its own, since a `CompD` whose
/// unknowns were solved after it was made stays stuck under [`force`].
fn list_of_nats(ev: &stitchwort_core::Ev<'_>, nat: stitchwort_core::DataId, ty: Value) -> bool {
    use stitchwort_core::value::{Elim, Head};
    let registry = ev.env.registry();
    let list = registry.loaded_data(Builtin::List);
    let (comp_in, comp_d) = (registry.def(Builtin::CompIn), registry.def(Builtin::CompD));
    let is_ctor = |value: &Value, builtin| {
        matches!(force(ev, value.clone()), Ok(Value::Ctor(d, c, _))
            if Some((d, c)) == registry.ctor(builtin))
    };
    let mut ty = ty;
    // `CompD d row a` unfolds to `CompIn row a`: at most two steps.
    for _ in 0..3 {
        let Ok(forced) = force(ev, ty) else {
            return false;
        };
        ty = match forced {
            Value::Neutral(Head::Def(d), spine) if Some(d) == comp_in || Some(d) == comp_d => {
                let args: Vec<&Value> = spine
                    .iter()
                    .map(|elim| match elim {
                        Elim::App(arg, _) => Some(arg),
                        _ => None,
                    })
                    .collect::<Option<_>>()
                    .unwrap_or_default();
                match &args[..] {
                    [row, a] if Some(d) == comp_in && is_ctor(row, Builtin::RowEmpty) => {
                        (*a).clone()
                    }
                    [div, row, a]
                        if Some(d) == comp_d
                            && is_ctor(div, Builtin::DivTotal)
                            && is_ctor(row, Builtin::RowEmpty) =>
                    {
                        (*a).clone()
                    }
                    _ => return false,
                }
            }
            Value::Data(d, args) if Some(d) == list => {
                let [element] = &args[..] else {
                    return false;
                };
                return matches!(
                    force(ev, element.clone()),
                    Ok(Value::Data(e, args)) if e == nat && args.is_empty()
                );
            }
            _ => return false,
        };
    }
    false
}

/// How a `List` function is called on `xs.toList`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NonEmptyForm {
    /// `xs.toList.f …`
    Dot,
    /// `xs.toList |> .f …`
    Pipe,
    /// `List.f xs.toList …`
    Prefix,
}

/// A call of a `List` function on `xs.toList`, by its syntax alone.
pub struct NonEmptyCall<'a> {
    pub form: NonEmptyForm,
    /// The method: the field after `.toList`, or the written `List.f`.
    pub method: &'a stitchwort_syntax::ast::Name,
    /// The `toList` written after `xs`.
    pub to_list: &'a stitchwort_syntax::ast::Name,
    /// `xs`.
    pub receiver: &'a Expr,
}

/// `expr` as a call of a method on `xs.toList` (`NonEmptyForm`); whether the
/// names are the library's is for the checker's facts to say. A prefix call
/// is seen at its first application, `List.f xs.toList`, so that the rest of
/// the arguments are left as written.
pub fn non_empty_call(expr: &Expr) -> Option<NonEmptyCall<'_>> {
    match expr {
        Expr::Field(receiver, method, _) => {
            let Expr::Field(inner, to_list, _) = strip_brackets(receiver) else {
                return None;
            };
            Some(NonEmptyCall {
                form: NonEmptyForm::Dot,
                method,
                to_list,
                receiver: inner,
            })
        }
        Expr::Pipe(value, section) => {
            let Expr::Lam(names, body, _) = &**section else {
                return None;
            };
            let [param] = &names[..] else { return None };
            if param.text != stitchwort_syntax::ast::SECTION {
                return None;
            }
            let (head, _) = call_parts(strip_brackets(body));
            let Expr::Field(on, method, _) = head else {
                return None;
            };
            if !matches!(&**on, Expr::Var(v) if v.text == param.text) {
                return None;
            }
            let (to_list, inner) = dot_step(strip_brackets(value))?;
            Some(NonEmptyCall {
                form: NonEmptyForm::Pipe,
                method,
                to_list,
                receiver: inner,
            })
        }
        Expr::App(f, arg) => {
            let Expr::Var(method) = &**f else { return None };
            let (to_list, inner) = dot_step(strip_brackets(arg))?;
            Some(NonEmptyCall {
                form: NonEmptyForm::Prefix,
                method,
                to_list,
                receiver: inner,
            })
        }
        _ => None,
    }
}

/// The `List` functions that `NonEmptyList` has a twin of with the same
/// meaning and a `NonEmptyList.…ToList` lemma saying so: the method's name,
/// the `List` function and the `NonEmptyList` one. Not those whose twin
/// returns a value for the `List`'s `Option` (`maximum`, `last`) or a
/// `NonEmptyList` for its `List` (`map`, `sort`, `reverse`, `zip`).
const NON_EMPTY_METHODS: &[(&str, &str, &str)] = &[
    ("find", "List.find", "NonEmptyList.find"),
    ("findMap", "List.findMap", "NonEmptyList.findMap"),
    ("findIndex", "List.findIndex", "NonEmptyList.findIndex"),
    ("indexOf", "List.indexOf", "NonEmptyList.indexOf"),
    ("filter", "List.filter", "NonEmptyList.filter"),
    ("filterMap", "List.filterMap", "NonEmptyList.filterMap"),
    ("flatMap", "List.flatMap", "NonEmptyList.flatMap"),
    ("partition", "List.partition", "NonEmptyList.partition"),
    ("takeWhile", "List.takeWhile", "NonEmptyList.takeWhile"),
    ("dropWhile", "List.dropWhile", "NonEmptyList.dropWhile"),
    ("span", "List.span", "NonEmptyList.span"),
    ("take", "List.take", "NonEmptyList.take"),
    ("drop", "List.drop", "NonEmptyList.drop"),
    ("splitAt", "List.splitAt", "NonEmptyList.splitAt"),
    ("takeRight", "List.takeRight", "NonEmptyList.takeRight"),
    ("dropRight", "List.dropRight", "NonEmptyList.dropRight"),
    ("count", "List.count", "NonEmptyList.count"),
    ("any", "List.any", "NonEmptyList.any"),
    ("all", "List.all", "NonEmptyList.all"),
    ("contains", "List.contains", "NonEmptyList.contains"),
    ("get", "List.get", "NonEmptyList.get"),
    ("getOr", "List.getOr", "NonEmptyList.getOr"),
    ("length", "List.length", "NonEmptyList.length"),
    ("foldLeft", "List.foldLeft", "NonEmptyList.foldLeft"),
    ("foldRight", "List.foldRight", "NonEmptyList.foldRight"),
    ("sum", "List.sum", "NonEmptyList.sum"),
    ("product", "List.product", "NonEmptyList.product"),
    ("sumBy", "List.sumBy", "NonEmptyList.sumBy"),
    ("productBy", "List.productBy", "NonEmptyList.productBy"),
    ("only", "List.only", "NonEmptyList.only"),
    ("init", "List.init", "NonEmptyList.init"),
    ("scanLeft", "List.scanLeft", "NonEmptyList.scanLeft"),
    ("toSet", "List.toSet", "NonEmptyList.toSet"),
    ("concat", "List.concat", "NonEmptyList.concat"),
    ("startsWith", "List.startsWith", "NonEmptyList.startsWith"),
    ("chunksOf", "List.chunksOf", "NonEmptyList.chunksOf"),
    ("windows", "List.windows", "NonEmptyList.windows"),
];

fn non_empty_method_diagnostic(span: Span, method: &str, key: &str) -> Diagnostic {
    Diagnostic::hint(
        NON_EMPTY_METHOD,
        format!("a `NonEmptyList` turned into a list for `{method}`: `{key}` is there"),
    )
    .with_label(span, format!("drop the `.toList`: write `xs.{method} …`"))
    .with_note(format!(
        "`{key}` is `List.{method}` on `xs.toList` (the lemma `{key}ToList`); the quick fix \
         \"Drop the `.toList`\" does it, and `stitchwort lint --fix=non-empty-method` applies \
         it only where the check afterwards is clean"
    ))
}

fn product_by_diagnostic(span: Span, non_empty: bool) -> Diagnostic {
    let on = if non_empty {
        " on a `NonEmptyList`"
    } else {
        ""
    };
    Diagnostic::hint(
        PRODUCT_BY,
        format!(
            "a `map` straight into a `product`: write `xs.productBy f`, one pass with no \
             intermediate list{on}"
        ),
    )
    .with_label(span, "write `xs.productBy f`")
    .with_note(
        "`List.productMap` proves `(xs.map f).product` equal to `xs.productBy f`; the quick fix \
         \"Write `.productBy`\" does it, and `stitchwort lint --fix=product-by` applies it only \
         where the check afterwards is clean",
    )
}

fn flat_map_diagnostic(span: Span, non_empty: bool) -> Diagnostic {
    let on = if non_empty {
        " on a `NonEmptyList`"
    } else {
        ""
    };
    Diagnostic::hint(
        FLAT_MAP,
        format!(
            "a `map` straight into a `concat`: write `xs.flatMap f`, one pass with no \
             intermediate list{on}"
        ),
    )
    .with_label(span, "write `xs.flatMap f`")
    .with_note(
        "`List.flatMapEqConcatMap` proves `(xs.map f).concat` equal to `xs.flatMap f`; the \
         quick fix \"Write `.flatMap`\" does it, and `stitchwort lint --fix=flat-map` applies it \
         only where the check afterwards is clean",
    )
}

fn let_else_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::hint(
        LET_ELSE,
        "this `match` has a way out and a nested rest: write `let p := e else x`".to_string(),
    )
    .with_label(
        span,
        "write `let p := e else x`, and the rest one level out",
    )
    .with_note(
        "`let p := e else x` followed by the rest of the block is `match e with | p => <the \
         rest> | _ => x`, so a nested rest stops indenting (docs/syntax.md, \"let … else\"); \
         it is the same term, with the same hash; the quick fix \"Write `let … else`\" \
         does it, and `stitchwort lint --fix=let-else` applies it",
    )
}

fn get_or_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::hint(
        GET_OR,
        "a `get` straight into a `getOrElse`: write `m.getOr key fallback`".to_string(),
    )
    .with_label(span, "write `m.getOr key fallback`")
    .with_note(
        "`Map.getOr` is defined as `m.get key |> .getOrElse fallback`, so the two are \
         convertible; the quick fix \"Write `.getOr`\" does it, and `stitchwort lint \
         --fix=get-or` applies it only where the check afterwards is clean",
    )
}

fn memo_applied_diagnostic(span: Span, key: &str) -> Diagnostic {
    let bound = match key {
        "Function.memoiseOn" => "Function.memoiseOn keys f",
        "Function.memoiseBelow" => "Function.memoiseBelow n f",
        _ => "Function.memoise f",
    };
    Diagnostic::hint(
        MEMO_APPLIED,
        format!(
            "this builds the table on every call; bind `{bound}` once (a `let` outside the loop, \
             or a top-level `def`) and call that"
        ),
    )
    .with_label(span, "the memo table is rebuilt here each time")
    .with_note(
        "applied to all its arguments at once, the memoised function computes `f` over every key \
         before looking one up, which costs more than `f x`; the saving comes from sharing one \
         bound `Function.memoiseOn keys f` between calls. There is no quick fix: where to hoist \
         it depends on the surrounding code"
            .to_string(),
    )
}

pub(crate) fn redundant_brackets_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::hint(
        REDUNDANT_BRACKETS,
        "these brackets change nothing: drop them".to_string(),
    )
    .with_label(
        span,
        "brackets round a single name, literal or bracketed form",
    )
    .with_note(
        "an argument or operand that is one piece needs no brackets, and with them gone the \
         term is the same; the quick fix \"Drop the brackets\" does it",
    )
}

fn lambda_brackets_diagnostic(span: Span) -> Diagnostic {
    Diagnostic::hint(
        LAMBDA_BRACKETS,
        "a lambda's tuple pattern needs only its own brackets: write `(a, b) => e`".to_string(),
    )
    .with_label(span, "one pair of brackets too many")
    .with_note(
        "`((a, b)) => e` and `(a, b) => e` are the same term; the quick fix \"Drop the extra \
         brackets\" does it",
    )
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

#[cfg(test)]
mod deep_tests {
    use super::*;
    use stitchwort_syntax::{SourceMap, parse_expression_within};

    const SMALL_STACK: usize = 256 * 1024;

    /// An application the parser reads in a loop: 100,000 arguments must not
    /// take a stack frame each (SW-1874).
    #[test]
    fn a_100000_argument_call_is_compared_without_recursing() {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(|| {
                let text = format!("f {}", vec!["x"; 100_000].join(" "));
                let mut sources = SourceMap::new();
                let file = sources.add("deep.sw", &text);
                let expr = parse_expression_within(file, &text, SMALL_STACK / 2).expect("parses");
                assert!(matches!(expr, Expr::App(..)));
                assert!(same_expr(&expr, &expr));
                std::mem::forget(expr);
            })
            .expect("a thread")
            .join()
            .expect("no crash or panic");
    }
}
