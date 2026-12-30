//! The surface syntax tree the elaborator reads: what the user wrote, with
//! the shorthands below already expanded.
//!
//! It is not built by the parser. The parser marks constructs in the lossless
//! tree ([`crate::tree`]), and the lowering ([`crate::lower`]) builds this
//! tree from it. Five written forms arrive here expanded, not as written:
//!
//! - `let (a, b) := e` (or another pattern) is a one-alternative `match`;
//! - a chain `a <= b < c` is `a <= b && b < c`, a non-atomic middle operand
//!   bound once with `let %chain…`;
//! - a section `.f` is `%section => %section.f`;
//! - a tuple of three or more is nested pairs, `(a, (b, c))`;
//! - a text with interpolations is its pieces joined with `++`, each
//!   interpolation `Std.Show.toText e`.
//!
//! So a new construct's grammar goes in the parser and its meaning in the
//! lowering (docs/syntax.md, "Where to add syntax").

use num_bigint::BigUint;

use crate::Span;

/// The identity of one piece of syntax, for the elaborator's tables that
/// remember what a dot call was found to be (docs/proposals/syntax-node-ids.md).
/// Every node made gets a new one, and so does every copy: a copy may be
/// elaborated in another context, so it is another call. Comparing two ids
/// says whether they are the same node; there's nothing else to read from
/// one, and it prints as `_`, so that syntax compares by shape.
#[derive(PartialEq, Eq, Hash)]
pub struct NodeId(u64);

/// A [`NodeId`] as a table's key: copied, it still names the same node
/// (where a `NodeId`'s clone is a new identity).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NodeKey(u64);

impl NodeId {
    /// A new id, unequal to every other made in this process.
    pub fn fresh() -> NodeId {
        use std::sync::atomic::{AtomicU64, Ordering};
        // A u64 doesn't wrap in a long editor session, as a u32 could.
        static NEXT: AtomicU64 = AtomicU64::new(0);
        NodeId(NEXT.fetch_add(1, Ordering::Relaxed))
    }

    /// The key that finds this node, and no other, in a table.
    pub fn key(&self) -> NodeKey {
        NodeKey(self.0)
    }
}

impl Clone for NodeId {
    fn clone(&self) -> NodeId {
        NodeId::fresh()
    }
}

impl std::fmt::Debug for NodeId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("_")
    }
}

#[derive(Clone, Debug)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

/// The parameter of a method section's lambda: `.f a` is parsed as
/// `%section => %section.f a` (docs/syntax.md, Method sections). Users
/// can't write the name, so it never captures one of theirs.
pub const SECTION: &str = "%section";

/// The prefix of the hidden name a chain of comparisons binds its middle
/// operand to, `lo <= f x <= hi` being `let %chain… = f x; lo <= %chain… &&
/// %chain… <= hi` (SW-1339). Users can't write it.
pub const CHAIN: &str = "%chain";

/// The methods `let p <- e` calls on `e` (D3823,
/// docs/proposals/direct-style-option.md): `BIND` is `flatMap`, given the
/// rest of the block as a function of what `p` binds; `BIND_SOME` and
/// `BIND_OK` are `map`, for a rest written `Some r` or `Ok r`, given the
/// function to `r`. Users can't write them: the elaborator looks them up
/// only on `Option` and `Result`, by the library's full names.
pub const BIND: &str = "%bind";
pub const BIND_SOME: &str = "%bindSome";
pub const BIND_OK: &str = "%bindOk";

/// The methods a comprehension's generator calls on its source
/// (docs/syntax.md, List comprehensions): `List.map`, `List.filterMap`
/// and `List.flatMap`, by the library's full names, whatever the source's
/// type. A `NonEmptyList` source is read through its `toList` first, so
/// `x in xs` means what `x in xs.toList` does. Users can't write them.
pub const FOR_MAP: &str = "%forMap";
pub const FOR_FILTER_MAP: &str = "%forFilterMap";
pub const FOR_FLAT_MAP: &str = "%forFlatMap";

/// The `List` function a generator's method ([`FOR_MAP`] and the others)
/// calls, `None` for any other name.
pub fn generator_method(name: &str) -> Option<&'static str> {
    match name {
        FOR_MAP => Some("map"),
        FOR_FILTER_MAP => Some("filterMap"),
        FOR_FLAT_MAP => Some("flatMap"),
        _ => None,
    }
}

/// The name of an `auto` parameter written without one, `[auto Ord a]`
/// (docs/proposals/interfaces.md §5.3): it can't be referred to, or given by
/// name.
pub const NAMELESS: &str = "_";

/// The library functions the parser writes at an operator, so the function
/// of an application is at the operator rather than before its operands:
/// `p <-> q` is `Std.Iff p q`, `x !in xs` is `Std.Bool.not (x in xs)`, and
/// `g ∘ f` is `Std.Function.compose g f`.
pub const OPERATOR_HEADS: &[&str] = &["Std.Iff", "Std.Bool.not", COMPOSE];

/// The function `g ∘ f`, `g << f` and `f >> g` write.
pub const COMPOSE: &str = "Std.Function.compose";

/// Whether `e` is a composition written with an operator, `g ∘ f` or
/// `f >> g`: [`COMPOSE`] applied to two arguments, written after one of
/// them (a call `Std.Function.compose g f` writes it first).
pub fn is_composition(e: &Expr) -> bool {
    let Expr::App(gf, f) = e else {
        return false;
    };
    let Expr::App(head, g) = &**gf else {
        return false;
    };
    matches!(&**head, Expr::Var(n)
        if n.text == COMPOSE && n.span.start > g.span().start.min(f.span().start))
}

/// `compose g`: the function applied to the first operand.
fn is_compose_head(e: &Expr) -> bool {
    matches!(e, Expr::App(head, _) if matches!(&**head, Expr::Var(n) if n.text == COMPOSE))
}

/// `compose g f`, which may be applied further.
fn is_compose_call(e: &Expr) -> bool {
    matches!(e, Expr::App(gf, _) if is_compose_head(gf))
}

fn is_operator_head_var(e: &Expr) -> bool {
    matches!(e, Expr::Var(n) if OPERATOR_HEADS.contains(&n.text.as_str()))
}

/// The brackets a named argument is written in, which say what kind of
/// parameter it names (D1093).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bracket {
    /// `(x := e)`: an explicit parameter.
    Round,
    /// `[x := e]`: an implicit or `auto` parameter.
    Square,
}

/// How a lambda's parameter is passed: one mode for each kind of function
/// type, `(x: A) -> B`, `[x: A] -> B` and `[auto x: P] -> B`
/// (docs/proposals/lambda-syntax.md §4.3, D91).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// `(x: A) => body`, or `x => body`.
    Explicit,
    /// `[a: Type] => body`.
    Implicit,
    /// `[auto h: P] => body`, or without a name, `[auto P] => body`.
    Auto,
}

/// The type of the `let` a cost item of a bound's `where` is lowered to:
/// `compare costs ≤ c` is `let compare: %costs := c` around the bound,
/// beside the sizes' untyped `let`s. No source spells this name, so the
/// elaborator (`crates/elab/src/cost.rs`) can tell the two apart.
pub const COSTS: &str = "%costs";

#[derive(Clone, Debug)]
pub enum Expr {
    /// A variable, function, data type or constructor name.
    Var(Name),
    Num(BigUint, Span),
    /// A decimal or exponent literal, as written: `1.5`, `1e3`.
    Float(String, Span),
    /// A text literal: `"héllo"`.
    Str(String, Span),
    /// `include "path"`: the text of a file, read when the program is checked.
    Include(String, Span),
    /// A character literal: `'a'`.
    Char(char, Span),
    /// `Type` or `Type n`.
    Type(u32, Span),
    Prop(Span),
    App(Box<Expr>, Box<Expr>),
    /// `(f a) b`: a call in brackets, applied to more arguments. The
    /// brackets finish the call, so a function with parameter defaults has
    /// them filled before `b` (docs/proposals/signature-defaults.md §6.3).
    /// Only the head of an application is one.
    Bracketed(Box<Expr>, Span),
    /// `x y => body`
    Lam(Vec<Name>, Box<Expr>, Span),
    /// `(x: A) => body`, `[a: Type] => body` or `[auto h: P] => body`: a
    /// lambda whose parameter has a written type (one parameter; several
    /// are nested), with the mode saying which kind of function it is.
    TypedLam(Name, Mode, Box<Expr>, Box<Expr>, Span),
    /// `(x : A) -> B`, `[x : A] -> B` with `implicit`, or
    /// `[auto x : P] -> B` with `implicit` and `auto`.
    Pi {
        name: Name,
        implicit: bool,
        auto: bool,
        dom: Box<Expr>,
        cod: Box<Expr>,
        span: Span,
    },
    /// `[x := e]`, supplying an implicit or `auto` argument by name, or
    /// `(x := e)`, an explicit one (docs/proposals/named-arguments.md §4).
    /// Only valid as an argument in an application.
    NamedArg(Name, Box<Expr>, Span, Bracket),
    /// `_`: a hole the compiler fills in.
    Hole(Span),
    /// `?`: an open goal. The checker reports what must go here (its type
    /// and the names in scope) and carries on; the declaration is
    /// unfinished, not wrong (docs/proposals/lsp-goal-holes.md).
    Goal(Span),
    /// Where a syntax error left no expression: text the parser skipped, or
    /// an expression that wasn't written before the line or the declaration
    /// ended (then the span is empty, at the end of what came before). The
    /// checker treats it as an *error hole*: like `?`, checked around and
    /// never sent to the kernel, but with nothing reported about it or
    /// about anything that depends on it (docs/proposals/
    /// syntax-error-recovery.md §4). Only a declaration with a syntax error
    /// has one ([`Decl::Signature`]'s `syntax_error`).
    Missing(Span),
    /// `A -> B`
    Arrow(Box<Expr>, Box<Expr>),
    /// `a = b`, `a + b`, …, with the span of the operator's token (a
    /// synthesized operation: the span it is written at, or the whole's).
    Binary(BinOp, Box<Expr>, Box<Expr>, Span),
    /// `x |> f a b`: `f a b x`, with `x` elaborated (and run) first.
    Pipe(Box<Expr>, Box<Expr>),
    /// A prefix minus: `-e`, or a negative argument `f -e`.
    Neg(Box<Expr>, Span, NegForm),
    /// `"a${x}b"`: a text with interpolations, its pieces joined with `++`,
    /// spanning the whole literal, quotes included.
    Interpolated(Box<Expr>, Span),
    /// `if c then a else b`, or with a binder, `if h : P then a else b`, where
    /// `h` is a proof of `P` in `a` and of `Not P` in `b`.
    If {
        binder: Option<Name>,
        cond: Box<Expr>,
        then: Box<Expr>,
        otherwise: Box<Expr>,
        span: Span,
    },
    /// `if c then e` with no `else`, as a line of a block, followed by the
    /// block's lines after it, `rest` (docs/proposals/early-exit.md §5).
    /// The elaborator chooses its reading by `e`'s type: a step,
    /// `(if c then e else ()); rest`, or, when `e` can't return, a check,
    /// `if c then e else rest`. `span` runs from the `if` to the end of
    /// `rest`, as the nested `if`'s would; `line` is the `if` line's own.
    IfLine {
        binder: Option<Name>,
        cond: Box<Expr>,
        then: Box<Expr>,
        rest: Box<Expr>,
        span: Span,
        line: Span,
    },
    /// `(e : T)`
    Ann(Box<Expr>, Box<Expr>, Span),
    /// `[a, b, c]`
    List(Vec<Expr>, Span),
    /// `..xs`, an item of a list expression (and only there): the list `xs`
    /// joined in at that place (docs/proposals/list-spread.md).
    Spread(Box<Expr>, Span),
    /// `()`: the unit value, or the unit type.
    Unit(Span),
    /// `(a, b)`: a pair value or a pair type, decided by elaboration; three
    /// or more components nest to the right, `(a, (b, c))`.
    Tuple(Box<Expr>, Box<Expr>, Span),
    /// `{E} B`, the result of a function type that may perform the
    /// abilities in `E`: `Nat -> {State Nat} Nat`.
    Effect(Row, Box<Expr>),
    /// `let x = e` (or `let x : T = e`) on one line of a block, with the rest
    /// of the block as `body`.
    Let {
        name: Name,
        ty: Option<Box<Expr>>,
        value: Box<Expr>,
        body: Box<Expr>,
        span: Span,
    },
    /// One line of a block followed by the rest: `a` is run for its effects.
    Seq(Box<Expr>, Box<Expr>),
    /// Local definitions: `def`s and `theorem`s on consecutive lines of a
    /// block, with the rest of the block as `body`. They may refer to each
    /// other (docs/proposals/syntax-conveniences.md §3).
    LocalDefs {
        defs: Vec<LocalDef>,
        body: Box<Expr>,
        span: Span,
    },
    /// `handle e with | return x -> … | op p => k -> …`
    Handle {
        body: Box<Expr>,
        clauses: Vec<Clause>,
        span: Span,
    },
    /// `match reify t with | return x => … | Fail.stop msg, k => …`: in a
    /// proof, a split on what the computation `t ()` does first, with
    /// clauses written as a handler's (docs/proposals/proof-reification.md).
    Reify {
        thunk: Box<Expr>,
        clauses: Vec<Clause>,
        span: Span,
    },
    /// `match induct (f args) with | eq1 x ih => … | eq2 … => …`: in a proof,
    /// functional induction on `f`'s call by `f.induct`, one alternative per
    /// case, named after the equation, binding the case's variables,
    /// hypotheses and induction hypotheses in order
    /// (docs/proposals/function-equations.md §5.3). `alts` is empty for
    /// `match induct (f args) with ?`, which lists the cases.
    Induct {
        call: Box<Expr>,
        alts: Vec<InductAlt>,
        span: Span,
    },
    /// `match e with | p -> body | …`; several scrutinees `match a, b with | p, q -> …`;
    /// naming the equation `match h : e with …` (docs/proposals/syntax-conveniences.md §4).
    Match {
        scrutinees: Vec<Scrutinee>,
        alts: Vec<Alt>,
        span: Span,
        kind: MatchKind,
    },
    /// A record literal `{ name = e, age = e }`, or with a base, an update
    /// `{ p | age = e }`. Fields are in the order written; a punned field
    /// `{ name }` is `{ name = name }`.
    Record {
        base: Option<Box<Expr>>,
        fields: Vec<(Name, Expr)>,
        span: Span,
    },
    /// `C { f = e, g }`: braces right after an uppercase name. If `C` is a
    /// constructor declared with its fields in braces, this is `C` applied to
    /// its explicit fields, named, in any order (a punned field `{ g }` is
    /// `{ g = g }`). For any other `C` (declared with brackets, or a
    /// function) the braces are an ordinary record argument, `App(C,
    /// Record { … })`, as `C ({ … })` is. The parser can't tell which, so the
    /// elaborator decides (docs/proposals/brace-syntax-review.md §5).
    ///
    /// `argument`: written as an argument of an application, `f C { … }`,
    /// where a brace-declared `C` is refused.
    ///
    /// `base`: the record an update `f C { r | … }` starts from. Only an
    /// argument has one, kept so a brace-declared `C` is refused there as
    /// the literal is; anywhere else an update is never a construction, so
    /// `C { r | … }` lowers to `C` applied to the updated record.
    CtorFields {
        ctor: Name,
        base: Option<Box<Expr>>,
        fields: Vec<(Name, Expr)>,
        span: Span,
        argument: bool,
    },
    /// `calc e0` followed by steps `_ = e1 := proof`, one per line
    /// (docs/syntax.md, calc): a chain of relations from `e0` to the last
    /// step's expression.
    Calc {
        first: Box<Expr>,
        steps: Vec<CalcStep>,
        span: Span,
    },
    /// `rewrite p, <- q then t` (docs/syntax.md, rewrite): `t` proves the
    /// expected proposition with each rule's left side replaced by its right
    /// side, the rules applied left to right. Without `in t`, `t` is `byComputing`.
    ///
    /// With `at h` (docs/proposals/rewrite-hypothesis.md) the rules rewrite
    /// the type of `h` instead: `rewrite p at h then t` checks `t` with `h`
    /// rebound to the rewritten fact, and `rewrite p at h` is that fact.
    Rewrite {
        rules: Vec<RewriteRule>,
        target: Option<Box<Expr>>,
        body: Option<Box<Expr>>,
        /// The `rewrite` keyword's span.
        keyword: Span,
        /// `rewrite repeatedly [rules]` (docs/proposals/simp-revisited.md):
        /// the word `repeatedly`'s span. The rules are applied wherever they
        /// fit until none does, then the goal is closed (without `then`) or
        /// left to the body.
        repeatedly: Option<Span>,
        /// The `at` keyword's span, with a target.
        at: Option<Span>,
        /// Its `then`, if any, and whether a `)` ends it.
        end: RewriteEnd,
        span: Span,
    },
    /// `arithmetic`, or `arithmetic [e1, e2]` with extra facts (docs/syntax.md,
    /// omega): a proof of a linear arithmetic goal from the facts in scope
    /// and the ones listed, found by the compiler and checked by the kernel
    /// (docs/proposals/omega.md).
    Omega {
        facts: Vec<Expr>,
        span: Span,
    },
    /// `cases`, or `cases then t` (docs/syntax.md, cases): a proof found by
    /// splitting on what the goal and the hypotheses are stuck on, each case
    /// closed by computation, a contradiction, `arithmetic`, or `t`
    /// (docs/proposals/simp.md §5). The proof is the `match`es it writes.
    /// With `targets` (`cases x, y then t`), it splits those values and
    /// nothing else (SW-4474).
    Cases {
        targets: Vec<Name>,
        body: Option<Box<Expr>>,
        span: Span,
    },
    /// `byWalking [lemmas] then t` (docs/syntax.md, "byWalking";
    /// docs/proposals/proof-walk-step.md): a proof of a statement about
    /// effectful code that follows the code's body, using a lemma at each
    /// call and splitting where the code does. Boxed: rare, and it keeps
    /// `Expr` small.
    Walk(Box<Walk>),
    /// `byFacts [items] then t` (docs/syntax.md, "byFacts";
    /// docs/proposals/closer.md, stage 1): a proof of a proposition from
    /// the facts in scope, taken apart, and the terms listed, by a bounded
    /// search. Boxed, as a walk is.
    Facts(Box<Facts>),
    /// `algebra`, or `algebra [h1, h2]` with hypotheses (docs/syntax.md, algebra): a
    /// proof of an equation between polynomials over `Nat` or `Int`, checked
    /// by the kernel normalising both sides
    /// (docs/proposals/proof-automation.md §6.2).
    Ring {
        facts: Vec<Expr>,
        span: Span,
    },
    /// Field access `e.name`, or a dot call's head; the id is the call's
    /// identity, which the elaborator remembers what it called by.
    Field(Box<Expr>, Name, NodeId),
}

/// `byWalking [items] then t`.
#[derive(Clone, Debug)]
pub struct Walk {
    /// What the brackets list, as written: lemmas, and `unfold f`, which
    /// is read as such by the elaborator (an application of the word
    /// `unfold` to a name).
    pub items: Vec<Expr>,
    /// `t`, tried at each leaf the walk's closers don't close.
    pub body: Option<Expr>,
    /// The word `byWalking`'s span.
    pub keyword: Span,
    /// From the word to the `]`, or to the end of `t`.
    pub span: Span,
    /// Never written: set by the elaborator on the rest of a walk it
    /// builds, the number of the place in the walk it goes on from.
    pub resume: Option<u32>,
}

/// `byFacts [items] then t`.
#[derive(Clone, Debug)]
pub struct Facts {
    /// The terms the brackets list, as written; empty without brackets.
    pub items: Vec<Expr>,
    /// `t`, tried on each part of the goal the search leaves open.
    pub body: Option<Expr>,
    /// The word `byFacts`'s span.
    pub keyword: Span,
    /// From the word to the `]` (or the word itself), or to the end of `t`.
    pub span: Span,
}

/// One rule of a `rewrite`: a proof of an equation, used left to right or,
/// with `<-`, right to left.
#[derive(Clone, Debug)]
pub struct RewriteRule {
    pub reverse: bool,
    pub proof: Expr,
    /// One step of the definition `proof` names, its equation `f x… =
    /// <body>` made by the compiler: a definition's name given to `rewrite
    /// repeatedly` that has no generated arm equations. Never written.
    pub unfold: bool,
    /// From the `<-` (if any) to the end of the proof.
    pub span: Span,
}

/// How a `rewrite` ends. `bracketed` says that the closing `)` of a pair of
/// brackets, or of a tuple, ends it: `(rewrite p, q)` and
/// `(a, rewrite p, q)`, where the rules after its first could be meant as
/// the tuple's parts.
///
/// One enum, since `Expr::Rewrite` is among the largest expressions: a
/// `bool` beside an `Option<Span>` would make every [`Expr`] 8 bytes larger,
/// while a `bool` in each variant leaves this the size of the option.
#[derive(Clone, Copy, Debug)]
pub enum RewriteEnd {
    WithoutThen {
        bracketed: bool,
    },
    /// With a `then`, and so a body.
    Then {
        keyword: Span,
        bracketed: bool,
    },
}

impl RewriteEnd {
    /// The `then` keyword's span.
    pub fn then(self) -> Option<Span> {
        match self {
            RewriteEnd::WithoutThen { .. } => None,
            RewriteEnd::Then { keyword, .. } => Some(keyword),
        }
    }
}

/// One line of a `calc`: `_ R rhs := proof`. Without a proof the step is
/// closed by computation.
#[derive(Clone, Debug)]
pub struct CalcStep {
    pub rel: CalcRel,
    pub rel_span: Span,
    pub rhs: Expr,
    pub proof: Option<Expr>,
    /// From the `_` to the end of the line's proof or expression.
    pub span: Span,
}

/// A `calc` step's relation. `>` and `>=` are read as `<` and `<=` with the
/// chain reversed ([`crate::lower`]), so they have no variants of their own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalcRel {
    /// `=`, at any type.
    Eq,
    /// `<=`, on `Nat`.
    Le,
    /// `<`, on `Nat`.
    Lt,
    /// `<->` (or `↔`), between propositions.
    Iff,
}

/// A local `def` or `theorem`, lowered as at top level: a
/// [`Decl::Signature`] and its [`Decl::Equation`]s.
#[derive(Clone, Debug)]
pub struct LocalDef {
    pub signature: Decl,
    pub equations: Vec<Decl>,
}

/// An ability row, `{State s, Abort | e}`. A row ending in a lowercase name
/// without `|` (`{e}`) has only a tail.
#[derive(Clone, Debug)]
pub struct Row {
    pub abilities: Vec<Expr>,
    /// The row variable; `_` for a search pattern's "and maybe more" (`{A |
    /// _}`), which [`Row::open_tail`] tells.
    pub tail: Option<Name>,
    pub span: Span,
}

impl Row {
    /// Whether the tail is `_` (`{A | _}`).
    pub fn open_tail(&self) -> bool {
        self.tail.as_ref().is_some_and(|t| t.text == "_")
    }

    /// Whether it is a row variable alone (`{e}`).
    pub fn is_bare_tail(&self) -> bool {
        self.abilities.is_empty() && self.tail.is_some() && !self.open_tail()
    }
}

/// A handler clause.
#[derive(Clone, Debug)]
pub enum Clause {
    /// `return x -> body`, or `return _ -> body` when the result isn't used
    Return { var: Name, body: Expr },
    /// `| op arg, k => body`. An `arg` other than a variable, `_` or `()`
    /// is taken apart by a `let` at the start of `body`
    /// ([`MatchKind::ClauseArgument`]), so it has to match every value.
    Op {
        op: Name,
        arg: Pattern,
        k: Name,
        body: Expr,
    },
}

/// What a `match` was written as. A pattern in `let` or in a lambda is a
/// one-alternative `match` (docs/proposals/syntax-conveniences.md §5), whose
/// failure to cover every case is `E-LET-REFUTABLE` rather than
/// `E-NONEXHAUSTIVE`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchKind {
    /// `match … with`.
    Match,
    /// `let p = e`, followed by the rest of the block.
    Let,
    /// `let p := e else x`, followed by the rest of the block: the
    /// alternatives `p => rest` and `_ => x`, elaborated as a written
    /// `match`'s (docs/proposals/early-exit.md §6). The second's pattern
    /// spans the `else`.
    LetElse,
    /// The argument of a handler clause, `| op p, k => body`: `let p := x`
    /// before `body`, on the generated variable `x` the clause binds. The
    /// elaborator makes it; the lowered tree keeps the clause's pattern.
    ClauseArgument,
    /// `p => body`: the lambda's parameters are generated variables
    /// matched against its patterns.
    Lambda,
    /// `p in xs` in a list comprehension: as `Lambda`, the function given
    /// the elements, its parameter matched against `p`; a `p` that doesn't
    /// match every element is `E-FOR-REFUTABLE`, whose fix writes `some p`
    /// (docs/proposals/comprehensions.md §4.3).
    Generator,
    /// `match | p => e | …`: a clause lambda, whose parameters are
    /// generated variables matched against the alternatives
    /// (docs/proposals/partial-lambdas.md).
    Clause,
    /// `match some | p => e | …`: a clause lambda whose alternatives' results
    /// are wrapped in `Some`, with a last alternative `_ => None` the parser
    /// adds (it is zero-width, at the end of the construct).
    ClauseSome,
    /// `matches | p => c | …`: a clause lambda whose results are `Bool`s
    /// (`True` for an alternative with none), with a last alternative
    /// `_ => False` the parser adds.
    ClauseMatches,
}

/// One scrutinee of a `match`: the expression, and the name of its equation if written (`h : e`).
#[derive(Clone, Debug)]
pub struct Scrutinee {
    pub name: Option<Name>,
    pub expr: Expr,
}

/// One alternative of a `match`: `| p₁, p₂ -> body`, one pattern per scrutinee.
#[derive(Clone, Debug)]
pub struct Alt {
    pub patterns: Vec<Pattern>,
    /// `if c` after the patterns: the alternative applies only when it holds.
    pub guard: Option<Guard>,
    /// `None` for an absurd alternative, `| p, ()`: an alternative with an
    /// absurd pattern `()` and no body, as an equation can have.
    pub body: Option<Expr>,
    /// From the `|` to the end of the body (or of the patterns, with none).
    pub span: Span,
}

/// The condition of a guarded arm, `| p if c => e` or `| p if h: P => e`
/// (docs/proposals/pattern-guards.md). It covers every pattern of the arm.
#[derive(Clone, Debug)]
pub struct Guard {
    /// `h` in `if h: P`.
    pub binder: Option<Name>,
    pub cond: Expr,
    /// From the `if` to the end of the condition; for a condition made
    /// only from repeats, the first repeat's later occurrence.
    pub span: Span,
    /// The names written more than once in the arm's patterns, which the
    /// lowering turned into the equations at the front of `cond`
    /// (docs/proposals/equality-patterns.md §2.7). Empty for a condition
    /// the user wrote alone.
    pub repeats: Vec<Repeat>,
}

/// A later occurrence of a name in one arm's patterns: renamed to the
/// hidden binder `%repeat<k>.<name>` and compared with the first.
#[derive(Clone, Debug)]
pub struct Repeat {
    /// The first occurrence, which binds the name.
    pub first: Name,
    /// The later occurrence, as written.
    pub later: Name,
    /// The hidden binder at the later occurrence's place.
    pub hidden: Name,
}

/// The prefix of a hidden binder a repeated pattern name is renamed to:
/// `%repeat1.c` is the second `c`, `%repeat2.c` the third. Shown as `c✝`.
pub const REPEAT_PREFIX: &str = "%repeat";

/// One alternative of a `match induct`: `| eqK b₁ b₂ … => body`.
#[derive(Clone, Debug)]
pub struct InductAlt {
    /// The case's name, as `f.induct` names it.
    pub case: Name,
    /// The names for the case's binders, in order (`_` ignores one).
    pub binders: Vec<Name>,
    pub body: Expr,
    /// From the `|` to the end of the body.
    pub span: Span,
    /// Which written arm it is from, counting from 0: an arm with several
    /// cases (`| eq1 x | eq3 y => body`) gives one `InductAlt` for each,
    /// with the same `arm` and the same body.
    pub arm: usize,
    /// How many cases the written arm has.
    pub of: usize,
}

impl Expr {
    /// If this is a method section `.f ….g args`, the first name after the
    /// `.` (`f`), for messages.
    pub fn section_name(&self) -> Option<&Name> {
        let Expr::Lam(names, body, _) = self else {
            return None;
        };
        if names.len() != 1 || names[0].text != SECTION {
            return None;
        }
        let mut e: &Expr = body;
        loop {
            match e {
                Expr::App(f, _) => e = f,
                Expr::Field(r, name, _) => match &**r {
                    Expr::Var(v) if v.text == SECTION => return Some(name),
                    _ => e = r,
                },
                _ => return None,
            }
        }
    }

    /// The span of the whole expression as written, from its first part to
    /// its last. The brackets around a composite expression are no part of
    /// it: in `(a + b) * c` the sum's span is `a + b`.
    ///
    /// Chains like `f a b c …` and `1 + 2 + 3 + …` are parsed in a loop and
    /// nest as deeply as they're long, so this walks down each side of them
    /// in a loop. Two forms don't have their parts in written order, so
    /// their span covers both parts: a comparison `a > b` is stored as
    /// `b < a` (only `<`, `<=` and `⊆` are stored turned round, so only they
    /// pay for the check), and the function the parser writes at an operator
    /// ([`OPERATOR_HEADS`]) is at the operator, which may be in the middle
    /// of the application: `p <-> q` is `Std.Iff p q`.
    pub fn span(&self) -> Span {
        let mut first = self;
        let start = loop {
            match first {
                Expr::Binary(BinOp::Lt | BinOp::Le | BinOp::Subset, a, b, _) => {
                    break a.span().to(b.span());
                }
                Expr::App(f, arg) if is_operator_head_var(f) => {
                    break f.own_span().to(arg.span());
                }
                // `x |> g ∘ f` applies the composite to `x`, which is
                // written before it.
                Expr::App(c, x) if is_compose_call(c) => break c.span().to(x.span()),
                // `f >> g` is `compose g f`, its parts in neither order.
                Expr::App(gf, f)
                    if matches!(&**gf, Expr::App(head, _)
                        if matches!(&**head, Expr::Var(n) if n.text == COMPOSE)) =>
                {
                    break gf.span().to(f.span());
                }
                Expr::App(a, _)
                | Expr::Arrow(a, _)
                | Expr::Binary(_, a, _, _)
                | Expr::Pipe(a, _)
                | Expr::Seq(a, _) => {
                    first = a;
                }
                Expr::Effect(row, _) => break row.span,
                _ => break first.own_span(),
            }
        };
        let mut last = self;
        let end = loop {
            match last {
                Expr::Binary(BinOp::Lt | BinOp::Le | BinOp::Subset, a, b, _) => {
                    break a.span().to(b.span());
                }
                // A composition's operands are in neither order (above).
                Expr::App(c, x) if is_compose_call(c) => break c.span().to(x.span()),
                Expr::App(gf, f) if is_compose_head(gf) => break gf.span().to(f.span()),
                Expr::App(_, b)
                | Expr::Arrow(_, b)
                | Expr::Binary(_, _, b, _)
                | Expr::Pipe(_, b)
                | Expr::Seq(_, b)
                | Expr::Effect(_, b) => last = b,
                _ => break last.own_span(),
            }
        };
        start.to(end)
    }

    /// The span of anything but a chain.
    fn own_span(&self) -> Span {
        match self {
            Expr::Var(name) => name.span,
            Expr::Num(_, span)
            | Expr::Float(_, span)
            | Expr::Char(_, span)
            | Expr::Str(_, span)
            | Expr::Include(_, span)
            | Expr::Type(_, span)
            | Expr::Prop(span)
            | Expr::Lam(_, _, span)
            | Expr::TypedLam(_, _, _, _, span)
            | Expr::Pi { span, .. }
            | Expr::NamedArg(_, _, span, _)
            | Expr::If { span, .. }
            | Expr::IfLine { span, .. }
            | Expr::Hole(span)
            | Expr::Goal(span)
            | Expr::Missing(span)
            | Expr::Ann(_, _, span)
            | Expr::Bracketed(_, span)
            | Expr::Neg(_, span, _)
            | Expr::Interpolated(_, span)
            | Expr::List(_, span)
            | Expr::Spread(_, span)
            | Expr::Unit(span)
            | Expr::Tuple(_, _, span)
            | Expr::Let { span, .. }
            | Expr::LocalDefs { span, .. }
            | Expr::Record { span, .. }
            | Expr::CtorFields { span, .. }
            | Expr::Handle { span, .. }
            | Expr::Reify { span, .. }
            | Expr::Induct { span, .. }
            | Expr::Calc { span, .. }
            | Expr::Rewrite { span, .. }
            | Expr::Omega { span, .. }
            | Expr::Cases { span, .. }
            | Expr::Ring { span, .. }
            | Expr::Match { span, .. } => *span,
            Expr::Walk(walk) => walk.span,
            Expr::Facts(facts) => facts.span,
            // Down a chain of fields in a loop: `e.span()` here would reach
            // this arm for `e` too, twice per level (the start and the end),
            // so `x.f.g.h …` would take time exponential in its length.
            Expr::Field(e, name, _) => {
                let mut inner: &Expr = e;
                while let Expr::Field(i, _, _) = inner {
                    inner = i;
                }
                inner.span().to(name.span)
            }
            Expr::Effect(..)
            | Expr::App(..)
            | Expr::Arrow(..)
            | Expr::Binary(..)
            | Expr::Pipe(..)
            | Expr::Seq(..) => self.span(),
        }
    }
}

/// Freeing an expression frees its sub-expressions without recursing: the
/// lowering builds chains like `f a b c …` in a loop, so they can nest more
/// deeply than recursion could follow. Rust frees nested data recursively by
/// default, which would overflow the stack.
impl Drop for Expr {
    fn drop(&mut self) {
        if !has_nested(self) {
            return;
        }
        let mut pending = Vec::new();
        take_children(self, &mut pending);
        while let Some(mut child) = pending.pop() {
            take_children(&mut child, &mut pending);
            // `child` is freed here, with nothing left to free under it.
        }
    }
}

/// Whether freeing `expr` would free another expression with parts.
fn has_nested(expr: &Expr) -> bool {
    let nested = |e: &Expr| !is_leaf(e);
    match expr {
        Expr::App(a, b)
        | Expr::Arrow(a, b)
        | Expr::Binary(_, a, b, _)
        | Expr::Pipe(a, b)
        | Expr::Seq(a, b) => nested(a) || nested(b),
        Expr::Lam(_, b, _)
        | Expr::NamedArg(_, b, _, _)
        | Expr::Neg(b, _, _)
        | Expr::Interpolated(b, _)
        | Expr::Effect(_, b) => nested(b),
        Expr::Pi { dom, cod, .. } => nested(dom) || nested(cod),
        Expr::Ann(e, t, _) | Expr::Tuple(e, t, _) => nested(e) || nested(t),
        Expr::TypedLam(_, _, t, b, _) => nested(t) || nested(b),
        Expr::If {
            cond,
            then,
            otherwise,
            ..
        } => nested(cond) || nested(then) || nested(otherwise),
        Expr::IfLine {
            cond, then, rest, ..
        } => nested(cond) || nested(then) || nested(rest),
        Expr::Let {
            ty, value, body, ..
        } => ty.as_deref().is_some_and(nested) || nested(value) || nested(body),
        Expr::Handle { body, .. } => nested(body),
        Expr::Reify { thunk, .. } => nested(thunk),
        Expr::Calc { first, steps, .. } => {
            nested(first)
                || steps
                    .iter()
                    .any(|s| nested(&s.rhs) || s.proof.as_ref().is_some_and(nested))
        }
        Expr::Rewrite {
            rules,
            target,
            body,
            ..
        } => {
            rules.iter().any(|r| nested(&r.proof))
                || target.as_deref().is_some_and(nested)
                || body.as_deref().is_some_and(nested)
        }
        Expr::LocalDefs { body, .. } => nested(body),
        Expr::Omega { facts, .. } | Expr::Ring { facts, .. } => facts.iter().any(nested),
        Expr::Cases { body, .. } => body.as_deref().is_some_and(nested),
        Expr::Walk(walk) => walk.items.iter().any(nested) || walk.body.as_ref().is_some_and(nested),
        Expr::Facts(facts) => {
            facts.items.iter().any(nested) || facts.body.as_ref().is_some_and(nested)
        }
        Expr::Induct { call, alts, .. } => nested(call) || alts.iter().any(|a| nested(&a.body)),
        Expr::Match {
            scrutinees, alts, ..
        } => {
            scrutinees.iter().any(|s| nested(&s.expr))
                || alts.iter().any(|a| a.body.as_ref().is_some_and(nested))
        }
        Expr::List(items, _) => !items.is_empty(),
        Expr::Spread(e, _) => nested(e),
        Expr::Record { base, fields, .. } => base.is_some() || !fields.is_empty(),
        Expr::CtorFields { base, fields, .. } => base.is_some() || !fields.is_empty(),
        Expr::Field(e, _, _) => nested(e),
        _ => false,
    }
}

fn is_leaf(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Var(_)
            | Expr::Num(..)
            | Expr::Float(..)
            | Expr::Str(..)
            | Expr::Include(..)
            | Expr::Char(..)
            | Expr::Type(..)
            | Expr::Prop(_)
            | Expr::Hole(_)
            | Expr::Goal(_)
            | Expr::Missing(_)
            | Expr::Unit(_)
    )
}

/// Moves `expr`'s boxed sub-expressions and list items onto `pending`,
/// leaving placeholders. (Handler clauses and rows hold expressions too, but
/// only ones the parser reached by recursing, which it limits.)
fn take_children(expr: &mut Expr, pending: &mut Vec<Expr>) {
    let mut take = |e: &mut Box<Expr>| {
        if !is_leaf(e) {
            pending.push(std::mem::replace(&mut **e, Expr::Prop(Span::NOWHERE)));
        }
    };
    match expr {
        Expr::App(a, b)
        | Expr::Arrow(a, b)
        | Expr::Binary(_, a, b, _)
        | Expr::Pipe(a, b)
        | Expr::Seq(a, b) => {
            take(a);
            take(b);
        }
        Expr::Lam(_, b, _)
        | Expr::NamedArg(_, b, _, _)
        | Expr::Neg(b, _, _)
        | Expr::Interpolated(b, _)
        | Expr::Effect(_, b) => take(b),
        Expr::Pi { dom, cod, .. } => {
            take(dom);
            take(cod);
        }
        Expr::Ann(e, t, _) | Expr::Tuple(e, t, _) => {
            take(e);
            take(t);
        }
        Expr::TypedLam(_, _, t, b, _) => {
            take(t);
            take(b);
        }
        Expr::If {
            cond,
            then,
            otherwise,
            ..
        } => {
            take(cond);
            take(then);
            take(otherwise);
        }
        Expr::IfLine {
            cond, then, rest, ..
        } => {
            take(cond);
            take(then);
            take(rest);
        }
        Expr::Let {
            ty, value, body, ..
        } => {
            if let Some(ty) = ty {
                take(ty);
            }
            take(value);
            take(body);
        }
        Expr::Handle { body, .. } => take(body),
        Expr::Reify { thunk, .. } => take(thunk),
        Expr::Calc { first, steps, .. } => {
            take(first);
            for step in steps {
                pending.push(std::mem::replace(&mut step.rhs, Expr::Prop(Span::NOWHERE)));
                if let Some(proof) = &mut step.proof {
                    pending.push(std::mem::replace(proof, Expr::Prop(Span::NOWHERE)));
                }
            }
        }
        Expr::Rewrite {
            rules,
            target,
            body,
            ..
        } => {
            if let Some(body) = body {
                take(body);
            }
            if let Some(target) = target {
                take(target);
            }
            for rule in rules {
                pending.push(std::mem::replace(
                    &mut rule.proof,
                    Expr::Prop(Span::NOWHERE),
                ));
            }
        }
        // A long block of local definitions nests its rest here.
        Expr::LocalDefs { body, .. } => take(body),
        Expr::Omega { facts, .. } | Expr::Ring { facts, .. } => {
            for fact in facts {
                pending.push(std::mem::replace(fact, Expr::Prop(Span::NOWHERE)));
            }
        }
        Expr::Cases {
            body: Some(body), ..
        } => take(body),
        Expr::Cases { body: None, .. } => {}
        Expr::Walk(walk) => {
            for item in &mut walk.items {
                pending.push(std::mem::replace(item, Expr::Prop(Span::NOWHERE)));
            }
            if let Some(body) = &mut walk.body {
                pending.push(std::mem::replace(body, Expr::Prop(Span::NOWHERE)));
            }
        }
        Expr::Facts(facts) => {
            for item in &mut facts.items {
                pending.push(std::mem::replace(item, Expr::Prop(Span::NOWHERE)));
            }
            if let Some(body) = &mut facts.body {
                pending.push(std::mem::replace(body, Expr::Prop(Span::NOWHERE)));
            }
        }
        Expr::Induct { call, alts, .. } => {
            for e in std::iter::once(&mut **call).chain(alts.iter_mut().map(|a| &mut a.body)) {
                if !is_leaf(e) {
                    pending.push(std::mem::replace(e, Expr::Prop(Span::NOWHERE)));
                }
            }
        }
        // A pattern `let` nests the rest of its block in its alternative,
        // so a long block nests deeply there.
        Expr::Match {
            scrutinees, alts, ..
        } => {
            for e in scrutinees
                .iter_mut()
                .map(|s| &mut s.expr)
                .chain(alts.iter_mut().filter_map(|a| a.body.as_mut()))
            {
                if !is_leaf(e) {
                    pending.push(std::mem::replace(e, Expr::Prop(Span::NOWHERE)));
                }
            }
        }
        Expr::List(items, _) => pending.append(items),
        Expr::Spread(e, _) => take(e),
        Expr::Record { base, fields, .. } => {
            if let Some(base) = base {
                take(base);
            }
            for (_, value) in fields {
                pending.push(std::mem::replace(value, Expr::Prop(Span::NOWHERE)));
            }
        }
        Expr::CtorFields { base, fields, .. } => {
            if let Some(base) = base {
                take(base);
            }
            for (_, value) in fields {
                pending.push(std::mem::replace(value, Expr::Prop(Span::NOWHERE)));
            }
        }
        Expr::Field(e, _, _) => take(e),
        _ => {}
    }
}

/// How `!=` was written: the ASCII form or the Unicode spelling `≠`. They
/// mean the same thing; only messages that quote the source tell them apart
/// (SW-3125).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NeForm {
    /// `!=`
    Ascii,
    /// `≠`
    Unicode,
}

impl NeForm {
    /// Whether it was written `!=` (the ASCII spelling).
    pub fn is_ascii(self) -> bool {
        matches!(self, NeForm::Ascii)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    /// `=`: equality, a proposition.
    Eq,
    /// `!=` or `≠`: `Not (a = b)`, with how it was written.
    Ne(NeForm),
    /// `a == b`: whether `a = b`, as a `Bool`.
    EqEq,
    /// `&&`, `||`: on `Bool`s (short-circuiting), or on propositions
    /// (`And`, `Or`).
    And,
    Or,
    /// `<`, `<=`: propositions about `Nat`.
    Lt,
    Le,
    /// `++`: joins texts, or lists.
    Append,
    /// `a ..< b`: `List.range a b`, the numbers from `a` up to, not including,
    /// `b`.
    Range,
    /// `a ..= b`: `List.range a (b + 1)`, through `b`.
    RangeThrough,
    Add,
    Sub,
    Mul,
    /// `/`, `%`: need a proof that the divisor isn't zero.
    Div,
    Mod,
    /// `x in c` (or `x ∈ c`): membership in a list, a set, a map's keys or a
    /// bimap's (D1201); the operator's span is the `Binary`'s. `x !in c` is
    /// parsed as `!(x in c)`.
    In,
    /// `a ⊆ b`: every member of `a` is a member of `b`, the proposition
    /// `∀ (x ∈ a) => x ∈ b` (D3930). `a ⊇ b` is parsed as `b ⊆ a`.
    Subset,
    /// `a ∪ b`: `Union.union a b`, through the `Union` interface (D3931).
    Union,
    /// `a ∩ b`: `Intersect.intersect a b`, through `Intersect` (D3931).
    Intersect,
}

impl Expr {
    /// `let %chain… = value; body`, as a chain of comparisons builds it:
    /// the variable's name, its value and the body.
    pub fn as_chain_let(&self) -> Option<(&Name, &Expr, &Expr)> {
        match self {
            Expr::Let {
                name,
                ty: None,
                value,
                body,
                ..
            } if name.text.starts_with(CHAIN) => Some((name, value, body)),
            _ => None,
        }
    }
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Eq => "=",
            BinOp::Ne(_) => "!=",
            BinOp::EqEq => "==",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Append => "++",
            BinOp::Range => "..<",
            BinOp::RangeThrough => "..=",
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::In => "in",
            BinOp::Subset => "⊆",
            BinOp::Union => "∪",
            BinOp::Intersect => "∩",
        }
    }
}

#[derive(Clone, Debug)]
pub enum Pattern {
    Var(Name),
    Wildcard(Span),
    /// `()`: this argument's type has no values, so the equation needs no
    /// right-hand side.
    Absurd(Span),
    /// A number: that many `Succ`s around `Zero`.
    Num(BigUint, Span),
    /// A negative number `(-k)`, written in brackets.
    NegNum(BigUint, Span),
    /// A character `'L'`: `MkChar 76 _`, the code as a number pattern.
    Char(char, Span),
    /// A text literal `"def"`, without interpolations: on a `Text` it is
    /// `MkText ['d', 'e', 'f']`, on a `List Char` the list `['d', 'e',
    /// 'f']`, chosen by the type of what it matches
    /// (docs/proposals/text-patterns.md §4).
    Text(String, Span),
    /// `"--" ++ rest`: a text (or character list) that starts with `text`,
    /// whose literal is at `text_span`, the rest matched by `rest`
    /// (docs/proposals/text-patterns.md §4.2). On a `List Char` it is
    /// `['-', '-', ..rest]`; on a `Text`, `MkText ['-', '-', ..r]` with a
    /// variable `rest` bound to `MkText r`. The elaborator borrows those
    /// expansions like any other pattern ([`Pattern::prefix_chars`]).
    Prefix {
        text: String,
        text_span: Span,
        rest: Box<Pattern>,
        span: Span,
        on_list: std::sync::OnceLock<Box<Pattern>>,
        on_text: std::sync::OnceLock<Box<Pattern>>,
    },
    /// Only in a [`Pattern::Prefix`]'s expansion on a `Text`: the rest of
    /// the characters, a variable the arm doesn't name, with `x` bound to
    /// the text of them.
    TextRest(Name),
    Ctor(Name, Vec<Pattern>, Span),
    /// `(p, q)`: the library's pair constructor; three or more nest to the
    /// right.
    Tuple(Box<Pattern>, Box<Pattern>, Span),
    /// `[]`: the library's `Nil`.
    Nil(Span),
    /// `[p, q]` is `Cons p (Cons q Nil)`: the library's `Cons`, by identity.
    /// A list pattern is parsed to these, nested to the right.
    Cons(Box<Pattern>, Box<Pattern>, Span),
    /// `[n := p]` among a constructor pattern's arguments: implicit field
    /// `n` matched by `p` (docs/proposals/indexed-families.md §7.3).
    Named(Name, Box<Pattern>, Span),
    /// A record pattern `{ name = p, age }` (a punned field is a variable of
    /// its name), with `rest` for a trailing `..` that ignores the other
    /// fields.
    Record {
        /// For the braces of `C { … }` read as `C`'s argument: `C`
        /// ([`Pattern::as_record`]).
        after: Option<Name>,
        fields: Vec<(Name, Pattern)>,
        rest: bool,
        span: Span,
    },
    /// `C { f = p, g, .. }`: if `C` is declared with its fields in braces,
    /// constructor `C` with its explicit fields named, as in a record
    /// pattern; the fields left out are `_` (with `rest`). If `C` is declared
    /// with brackets, the braces are a record pattern for its argument,
    /// `Ctor(C, [Record { … }])`, as `C ({ … })` is; the elaborator decides
    /// (docs/proposals/brace-syntax-review.md §5).
    CtorFields {
        ctor: Name,
        fields: Vec<(Name, Pattern)>,
        rest: bool,
        span: Span,
        /// The `Record` pattern that is `C`'s argument if `C` is declared with
        /// brackets, made on first use so that the elaborator can borrow it
        /// like any other pattern ([`Pattern::as_record`]).
        record: std::sync::OnceLock<Box<Pattern>>,
    },
    /// `p | q | …`: matches if any alternative does. Every alternative binds
    /// the same names, which may have a different type in each: an arm with
    /// one is checked as one arm per alternative, with that alternative's
    /// bindings (D3694).
    Or(Vec<Pattern>, Span),
}

/// Freeing a pattern frees its sub-patterns without recursing: a list
/// pattern `[a, b, c, …]` is parsed in a loop and nests to the right, as
/// deep as it is long, so recursing would overflow the stack on a long one
/// (SW-1874).
impl Drop for Pattern {
    fn drop(&mut self) {
        if !pattern_has_nested(self) {
            return;
        }
        let mut pending = Vec::new();
        take_pattern_children(self, &mut pending);
        while let Some(mut child) = pending.pop() {
            take_pattern_children(&mut child, &mut pending);
            // `child` is freed here, with nothing left to free under it.
        }
    }
}

/// Whether `pattern` has no sub-patterns: freeing it frees nothing else.
fn pattern_is_leaf(pattern: &Pattern) -> bool {
    !pattern_has_nested(pattern)
}

/// Whether freeing `pattern` would free another pattern.
fn pattern_has_nested(pattern: &Pattern) -> bool {
    match pattern {
        // Its rest is a pattern of its own; looking at it here would recurse.
        Pattern::Prefix { .. } => true,
        Pattern::Ctor(_, args, _) => !args.is_empty(),
        Pattern::Tuple(..) | Pattern::Cons(..) | Pattern::Named(..) => true,
        Pattern::Record { fields, .. } => !fields.is_empty(),
        Pattern::CtorFields { fields, record, .. } => !fields.is_empty() || record.get().is_some(),
        Pattern::Or(alts, _) => !alts.is_empty(),
        Pattern::Var(_)
        | Pattern::Wildcard(_)
        | Pattern::Absurd(_)
        | Pattern::Num(..)
        | Pattern::NegNum(..)
        | Pattern::Char(..)
        | Pattern::Text(..)
        | Pattern::TextRest(_)
        | Pattern::Nil(_) => false,
    }
}

/// Moves `pattern`'s sub-patterns onto `pending`, leaving placeholders. The
/// match is exhaustive, so a new variant has to say where its patterns are.
fn take_pattern_children(pattern: &mut Pattern, pending: &mut Vec<Pattern>) {
    fn take(p: &mut Pattern, pending: &mut Vec<Pattern>) {
        if !pattern_is_leaf(p) {
            pending.push(std::mem::replace(p, Pattern::Nil(Span::NOWHERE)));
        }
    }
    match pattern {
        Pattern::Prefix {
            rest,
            on_list,
            on_text,
            ..
        } => {
            take(rest, pending);
            for cell in [on_list, on_text] {
                if let Some(mut expansion) = cell.take() {
                    take(&mut expansion, pending);
                }
            }
        }
        Pattern::Ctor(_, args, _) => pending.append(args),
        Pattern::Tuple(a, b, _) | Pattern::Cons(a, b, _) => {
            take(a, pending);
            take(b, pending);
        }
        Pattern::Named(_, p, _) => take(p, pending),
        Pattern::Record { fields, .. } => {
            pending.extend(fields.drain(..).map(|(_, p)| p));
        }
        Pattern::CtorFields { fields, record, .. } => {
            pending.extend(fields.drain(..).map(|(_, p)| p));
            if let Some(mut expansion) = record.take() {
                take(&mut expansion, pending);
            }
        }
        Pattern::Or(alts, _) => pending.append(alts),
        Pattern::Var(_)
        | Pattern::Wildcard(_)
        | Pattern::Absurd(_)
        | Pattern::Num(..)
        | Pattern::NegNum(..)
        | Pattern::Char(..)
        | Pattern::Text(..)
        | Pattern::TextRest(_)
        | Pattern::Nil(_) => {}
    }
}

impl Pattern {
    /// The pattern as source text, for messages: brackets only where a
    /// constructor's argument needs them, a list as `[a, ..rest]`.
    pub fn shown(&self) -> String {
        let mut out = String::new();
        self.show_into(&mut out, false);
        out
    }

    /// [`Self::shown`], into `out`; `argument` if it is a constructor's
    /// argument, which brackets an application or an or-pattern.
    fn show_into(&self, out: &mut String, argument: bool) {
        use std::fmt::Write;
        let fields = |out: &mut String, fields: &[(Name, Pattern)], rest: bool| {
            let mut parts: Vec<String> = (fields.iter())
                .map(|(name, p)| match p {
                    Pattern::Var(x) if x.text == name.text => name.text.clone(),
                    p => format!("{} = {}", name.text, p.shown()),
                })
                .collect();
            if rest {
                parts.push("..".into());
            }
            let _ = write!(out, "{{ {} }}", parts.join(", "));
        };
        match self {
            Pattern::Var(x) | Pattern::TextRest(x) => out.push_str(&x.text),
            Pattern::Wildcard(_) => out.push('_'),
            Pattern::Absurd(_) => out.push_str("()"),
            Pattern::Num(n, _) => {
                let _ = write!(out, "{n}");
            }
            Pattern::NegNum(n, _) => {
                let _ = write!(out, "(-{n})");
            }
            Pattern::Char(c, _) => {
                let _ = write!(out, "{c:?}");
            }
            Pattern::Text(text, _) => {
                let _ = write!(out, "{text:?}");
            }
            Pattern::Prefix { text, rest, .. } => {
                let _ = write!(out, "{text:?} ++ ");
                rest.show_into(out, false);
            }
            Pattern::Ctor(name, args, _) => {
                let bracket = argument && !args.is_empty();
                if bracket {
                    out.push('(');
                }
                out.push_str(&name.text);
                for arg in args {
                    out.push(' ');
                    arg.show_into(out, true);
                }
                if bracket {
                    out.push(')');
                }
            }
            Pattern::Tuple(a, b, _) => {
                out.push('(');
                a.show_into(out, false);
                out.push_str(", ");
                b.show_into(out, false);
                out.push(')');
            }
            Pattern::Nil(_) => out.push_str("[]"),
            Pattern::Cons(..) => {
                out.push('[');
                let mut p = self;
                let mut first = true;
                loop {
                    match p {
                        Pattern::Cons(head, tail, _) => {
                            if !first {
                                out.push_str(", ");
                            }
                            first = false;
                            head.show_into(out, false);
                            p = tail;
                        }
                        Pattern::Nil(_) => break,
                        rest => {
                            if !first {
                                out.push_str(", ");
                            }
                            out.push_str("..");
                            rest.show_into(out, true);
                            break;
                        }
                    }
                }
                out.push(']');
            }
            Pattern::Named(name, p, _) => {
                let _ = write!(out, "[{} := ", name.text);
                p.show_into(out, false);
                out.push(']');
            }
            Pattern::Record {
                fields: f, rest, ..
            } => fields(out, f, *rest),
            Pattern::CtorFields {
                ctor,
                fields: f,
                rest,
                ..
            } => {
                if argument {
                    out.push('(');
                }
                let _ = write!(out, "{} ", ctor.text);
                fields(out, f, *rest);
                if argument {
                    out.push(')');
                }
            }
            Pattern::Or(alternatives, _) => {
                if argument {
                    out.push('(');
                }
                for (i, alternative) in alternatives.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" | ");
                    }
                    alternative.show_into(out, false);
                }
                if argument {
                    out.push(')');
                }
            }
        }
    }

    /// `"--" ++ rest`.
    pub fn prefix(text: String, text_span: Span, rest: Pattern, span: Span) -> Pattern {
        Pattern::Prefix {
            text,
            text_span,
            rest: Box::new(rest),
            span,
            on_list: std::sync::OnceLock::new(),
            on_text: std::sync::OnceLock::new(),
        }
    }

    /// For a `Prefix`: the whole fixed start of a chain, `"a" ++ "b" ++ rest`
    /// being `"ab"`, and the pattern after it, which isn't a `Prefix`.
    pub fn prefix_start(&self) -> Option<(String, &Pattern)> {
        let Pattern::Prefix { .. } = self else {
            return None;
        };
        let mut start = String::new();
        let mut p = self;
        while let Pattern::Prefix { text, rest, .. } = p {
            start.push_str(text);
            p = rest;
        }
        Some((start, p))
    }

    /// For a `Prefix`: the characters of its whole start ([`Self::prefix_start`])
    /// as list cells, `[c₁, …, cₙ, ..rest]`, made on first use. Each
    /// character has a span of its own inside its literal, so that messages
    /// can tell them apart, and each cell this pattern's span. `on_text` for
    /// the list inside a `Text`'s `MkText`, where a variable `rest` stands
    /// for the text of the rest and is [`Pattern::TextRest`].
    pub fn prefix_chars(&self, on_text: bool) -> Option<&Pattern> {
        let Pattern::Prefix {
            span,
            on_list,
            on_text: text_list,
            ..
        } = self
        else {
            return None;
        };
        let cell = if on_text { text_list } else { on_list };
        Some(cell.get_or_init(|| {
            let mut chars = Vec::new();
            let mut p = self;
            while let Pattern::Prefix {
                text,
                text_span,
                rest,
                ..
            } = p
            {
                for (at, c) in text.char_indices() {
                    let start = text_span.start + 1 + at as u32;
                    let own = Span {
                        start,
                        end: start + c.len_utf8() as u32,
                        ..*text_span
                    };
                    chars.push(Pattern::Char(c, own));
                }
                p = rest;
            }
            let mut list = match p {
                Pattern::Var(x) if on_text => Pattern::TextRest(x.clone()),
                other => other.clone(),
            };
            for c in chars.into_iter().rev() {
                list = Pattern::Cons(Box::new(c), Box::new(list), *span);
            }
            Box::new(list)
        }))
    }

    /// `C { f = p, g, .. }`.
    pub fn ctor_fields(
        ctor: Name,
        fields: Vec<(Name, Pattern)>,
        rest: bool,
        span: Span,
    ) -> Pattern {
        Pattern::CtorFields {
            ctor,
            fields,
            rest,
            span,
            record: std::sync::OnceLock::new(),
        }
    }

    /// For a `CtorFields`: the same braces as a record pattern, the argument
    /// of a constructor declared with brackets.
    pub fn as_record(&self) -> Option<&Pattern> {
        let Pattern::CtorFields {
            ctor,
            fields,
            rest,
            span,
            record,
        } = self
        else {
            return None;
        };
        Some(record.get_or_init(|| {
            Box::new(Pattern::Record {
                after: Some(ctor.clone()),
                fields: fields.clone(),
                rest: *rest,
                span: *span,
            })
        }))
    }
}

impl Decl {
    pub fn span(&self) -> Span {
        match self {
            Decl::Data { span, .. }
            | Decl::Signature { span, .. }
            | Decl::Test { span, .. }
            | Decl::Rules { span, .. }
            | Decl::Ability { span, .. }
            | Decl::Equation { span, .. } => *span,
        }
    }
}

impl Pattern {
    pub fn span(&self) -> Span {
        match self {
            Pattern::Var(name) | Pattern::TextRest(name) => name.span,
            Pattern::Prefix { span, .. } => *span,
            Pattern::Wildcard(span)
            | Pattern::Absurd(span)
            | Pattern::Num(_, span)
            | Pattern::NegNum(_, span)
            | Pattern::Char(_, span)
            | Pattern::Text(_, span)
            | Pattern::Ctor(_, _, span)
            | Pattern::Tuple(_, _, span)
            | Pattern::Nil(span)
            | Pattern::Cons(_, _, span)
            | Pattern::Named(_, _, span)
            | Pattern::Record { span, .. }
            | Pattern::CtorFields { span, .. }
            | Pattern::Or(_, span) => *span,
        }
    }
}

/// An attribute, `js.name "CIRCLE"`, one of those written in `@[…]`
/// before a declaration, a constructor or a field (docs/syntax.md,
/// Attributes). The parser checks only its shape; the elaborator's registry
/// knows the names.
#[derive(Clone, Debug)]
pub struct Attribute {
    /// The name, as written: `js.name`.
    pub name: Name,
    /// The argument, a plain string, and where it's written.
    pub arg: Option<(String, Span)>,
    /// The argument, if it is the name of a value: `Json.seconds` in
    /// `@[json.as Json.seconds]`.
    pub value: Option<Name>,
    /// From the name to the end of the argument.
    pub span: Span,
}

/// `(x: A)`: one name; a written group `(x y: A)` is lowered to one
/// binder per name (D3679).
#[derive(Clone, Debug)]
pub struct Binder {
    pub name: Name,
    pub ty: Expr,
    /// The attributes written inside the brackets, before the names:
    /// `(@[js.name "center_x"] centerX: Nat)`. Only a constructor's or a
    /// record's field may have any; the parser refuses them elsewhere.
    pub attrs: Vec<Attribute>,
}

#[derive(Clone, Debug)]
pub struct CtorDecl {
    /// The attributes written after the constructor's `|`.
    pub attrs: Vec<Attribute>,
    pub name: Name,
    pub fields: Vec<Binder>,
    /// For each binder of `fields`, whether it's implicit, `[n: T]`.
    pub implicit: Vec<bool>,
    /// For each binder of `fields`, its default value, `(id: Text :=
    /// "anonymous")`, or in a record `step: Nat := 1`
    /// (docs/proposals/named-arguments.md §5.1). Empty when no field has
    /// one; only explicit fields can.
    pub defaults: Vec<Option<Expr>>,
    /// The result type, `: Vec a (Succ n)`, if written
    /// (docs/proposals/indexed-families.md §7.1).
    pub result: Option<Expr>,
    /// Whether the explicit fields are declared in braces, `| C { f: T }`,
    /// rather than in brackets, `| C (f: T)`. That decides what braces
    /// after `C` mean, in expressions and patterns
    /// (docs/proposals/brace-syntax-review.md §5, option D).
    pub braced: bool,
}

/// What `type T = new B` adds to the record it declares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NewType {
    /// `with literals`: a numeral or text literal where a `T` is expected
    /// is `T` applied to the literal (as Lean's `OfNat`).
    pub literals: bool,
    /// `with arithmetic`: `+`, `-`, `%` between two `T`s, scaling by a plain
    /// base number, and an `Add` instance (microtypes-2.md, stage 3).
    pub arithmetic: bool,
    /// The word `new`.
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Decl {
    /// `type List (a : Type) : Type = | Nil | Cons (head : a) (tail : List a)`,
    /// or with `record`, `type Person = { name : Text, age : Nat }`: one
    /// constructor, named `%mk` (which source can't write), with a
    /// field for each of the record's, in order.
    Data {
        name: Name,
        params: Vec<Binder>,
        /// For each binder of `params`, whether it's an `auto` parameter,
        /// `[auto ord: Ord k]`, filled in by instance search wherever the
        /// type is written (docs/proposals/interfaces.md §7.5).
        auto_params: Vec<bool>,
        /// The index telescope after the header's colon: `Nat -> Type`, or
        /// with names, `(len: Nat) -> Type` (docs/proposals/indexed-families.md).
        indices: Vec<(Option<Name>, Expr)>,
        sort: Option<Expr>,
        ctors: Vec<CtorDecl>,
        record: bool,
        /// `interface I (a: Type) = { … }`: a record whose values the
        /// compiler finds by type (docs/proposals/interfaces.md §5.1).
        interface: bool,
        /// `type GuardId = new Nat`: a record of one field, `value`, whose
        /// constructor is named as the type (docs/proposals/microtypes-2.md).
        new_type: Option<NewType>,
        /// `abstract type`: outside the type's home, its constructors,
        /// fields and patterns can't be written, and the home's functions
        /// compute only on closed values (docs/proposals/abstract-types.md).
        is_abstract: bool,
        /// The attributes written before the declaration.
        attrs: Vec<Attribute>,
        span: Span,
    },
    /// `name : Type`, optionally preceded by `theorem` or `export`.
    Signature {
        name: Name,
        ty: Expr,
        theorem: bool,
        export: bool,
        /// `type Name = …`: a transparent name for a type, checked as a
        /// definition but never recursive, so a cycle among synonyms is its
        /// own error (`E-SYNONYM-CYCLE`).
        synonym: bool,
        /// `instance N: I T := …`: a definition that `auto` finds by its
        /// type (docs/proposals/interfaces.md §5.2).
        instance: bool,
        /// `decreasing e` after the result type: the measure of a
        /// well-founded recursive definition or theorem
        /// (docs/proposals/well-founded-recursion.md §6.1).
        decreasing: Option<Box<Expr>>,
        /// `opaque def`: opaque to the checker, so other declarations see
        /// its type and not its body (docs/proposals/opaque-definitions.md
        /// §6.2).
        opaque: bool,
        /// `unfolding f, g` after the result type (and after `decreasing e`):
        /// the opaque definitions whose bodies this one's body may use
        /// (docs/proposals/opaque-definitions.md §6.3). Empty if not written.
        unfolding: Vec<Name>,
        /// The default values of the header's parameters, `(step: Nat := 1)`:
        /// empty when none has one, otherwise one entry per binder the
        /// header's parameters make, in order (each name of `(a b: T)` its
        /// own, `()` one), so its length is how many there are.
        defaults: Vec<Option<Expr>>,
        /// The attributes written before the declaration (before `export`,
        /// if it's there).
        attrs: Vec<Attribute>,
        /// Where its first syntax error is, when the parser recovered from
        /// one in it (docs/proposals/syntax-error-recovery.md §4.1): its
        /// header parsed, and its equations are what the parser made of the
        /// rest, with a missing expression ([`Expr::Missing`]) where text
        /// was skipped or ran out. The elaborator checks it, for the errors
        /// of its other lines, then fails it whatever it checks to, without
        /// a message of its own (the parser reported the error), so it never
        /// gets a kernel term; its signature stands in for it
        /// (docs/proposals/tests-with-errors.md §3.3). With no equations, a
        /// definition whose body the lowering refused.
        syntax_error: Option<Span>,
        span: Span,
    },
    /// `test "name" = expr`: a `Bool` that `stitchwort test` checks is `True`.
    Test {
        name: String,
        expr: Expr,
        span: Span,
    },
    /// `rules words := [r1, <- r2]`: a named set of rules for `rewrite
    /// repeatedly` (docs/proposals/simp-revisited.md §2.3). A member that
    /// names another set stands for that set's rules.
    Rules {
        name: Name,
        rules: Vec<RewriteRule>,
        span: Span,
    },
    /// `ability State (s : Type) where` followed by its operations, one per
    /// line: `get : () -> {State s} s`.
    Ability {
        name: Name,
        params: Vec<Binder>,
        ops: Vec<(Name, Expr)>,
        span: Span,
    },
    /// `name pattern* = expr`, or without `= expr` when a pattern is `()`.
    /// In the new declaration syntax, a `def` lowers to a signature and
    /// equations (docs/proposals/declaration-syntax.md §2.3).
    Equation {
        name: Name,
        patterns: Vec<Pattern>,
        /// `if c` after the patterns of an arm.
        guard: Option<Guard>,
        rhs: Option<Expr>,
        /// For an arm under a `def` or `theorem` header: how many of
        /// `patterns` are the header's named parameters (the rest are the
        /// arm's own). Arms have exact arity (§2.4). `None` for an old-style
        /// equation, or a `:=` body.
        arm: Option<usize>,
        span: Span,
    },
}

/// `import List (map, filter)`: makes `map` and `filter` from the namespace
/// `List` usable without `List.` in this file (docs/proposals/namespaces.md
/// §4.5). `import List (..)` makes every name declared directly in `List`
/// usable, below the names imported one by one
/// (docs/proposals/multi-file.md §4.5).
#[derive(Clone, Debug)]
pub struct Import {
    /// The namespace, as written: `List`, or `Std.List`.
    pub path: Name,
    /// The names listed: at least one, or none for `(..)`.
    pub items: Vec<ImportItem>,
    /// `(..)`: the span of the `..`.
    pub everything: Option<Span>,
    pub span: Span,
}

/// One name an `import` lists: `map`, or `map as each` to use the
/// namespace's `map` under the name `each` in this file
/// (docs/proposals/import-aliases.md §11).
#[derive(Clone, Debug)]
pub struct ImportItem {
    /// The name in the namespace.
    pub name: Name,
    /// `as y`: the name it has in this file instead.
    pub alias: Option<Name>,
}

impl ImportItem {
    /// The name this file uses: the alias if there is one.
    pub fn local(&self) -> &Name {
        self.alias.as_ref().unwrap_or(&self.name)
    }
}

/// What a declaration that failed to parse was, read from its keyword, so
/// that `audit` and `test` can still give it a verdict.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FailedKind {
    #[default]
    Other,
    Theorem,
    /// Its `name` is the test's label, which declares no name in scope.
    Test,
}

/// A name declared by a declaration that failed to parse
/// ([`Module::failed`]), and where that declaration's first error is
/// reported.
#[derive(Clone, Debug)]
pub struct FailedName {
    pub name: Name,
    pub kind: FailedKind,
    /// The primary span of the declaration's first error, if it has one.
    pub error_at: Option<Span>,
}

/// An `import` that failed to parse ([`Module::failed_imports`]): what it
/// brought in is nothing, so a name that doesn't resolve may be from it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FailedImport {
    /// The `import` keyword.
    pub span: Span,
    /// The keyword's line, counting from 1.
    pub line: u32,
    /// The namespace it names, if it got that far.
    pub path: Option<String>,
    /// The only names it can bring, if its brackets show them all: `None`
    /// for one with a `..`, a gap where a name is still to be written, or
    /// no whole pair of brackets, which may bring any.
    pub brings: Option<Vec<String>>,
}

impl FailedImport {
    /// Whether it may be what brings `first`, a name or the first part of
    /// a dotted one.
    pub fn may_bring(&self, first: &str) -> bool {
        (self.brings.as_ref()).is_none_or(|names| names.iter().any(|n| n == first))
    }
}

/// `namespace Day05`: the first line of a file, saying which namespace its
/// declarations go in (docs/proposals/multi-file.md §4.2).
#[derive(Clone, Debug)]
pub struct NamespaceDecl {
    /// The namespace, as written: `Day05` or `Aoc.Day05`.
    pub path: Name,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct Module {
    /// The file's namespace line, if it has one.
    pub namespace: Option<NamespaceDecl>,
    /// At the top of the file, before any declaration.
    pub imports: Vec<Import>,
    pub decls: Vec<Decl>,
    /// Names declared by declarations that failed to parse, so aren't in
    /// `decls` (only `parse_module_recovering` fills it).
    pub failed: Vec<FailedName>,
    /// The `import`s that failed to parse, in order, which brought in
    /// nothing (only `parse_module_recovering` fills it).
    pub failed_imports: Vec<FailedImport>,
    /// The doc links (``[`Name`]``) in the file's `--|` comments, in order:
    /// resolved after the namespace is checked
    /// (docs/proposals/documentation.md §7).
    pub doc_links: Vec<crate::docs::DocLink>,
    /// Pairs of brackets round an atom that could be dropped, `f (x) y`: the
    /// brackets leave no trace in the expressions, so the lowering notes
    /// them for the hint `redundant-brackets`.
    pub redundant_brackets: Vec<Span>,
    /// The types with an attribute, on the type, a constructor or a field,
    /// each with its source. What an attribute means is the elaborator's to
    /// say; one that asks for generated code (`@[json]`) needs the source.
    pub attributed: Vec<Attributed>,
}

/// A type declaration with attributes, and its source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Attributed {
    /// Which of the module's declarations it is.
    pub decl: usize,
    /// The declaration as written, from its first attribute's name.
    pub text: String,
    /// Where `text` starts in the file.
    pub base: u32,
}

impl Module {
    /// Notes the types with attributes ([`Module::attributed`]). `text` is
    /// the file's source.
    pub fn note_attributed(&mut self, text: &str) {
        self.attributed = (self.decls.iter().enumerate())
            .filter_map(|(i, decl)| {
                let Decl::Data { attrs, ctors, .. } = decl else {
                    return None;
                };
                let inside = (ctors.iter())
                    .any(|c| !c.attrs.is_empty() || c.fields.iter().any(|f| !f.attrs.is_empty()));
                if attrs.is_empty() && !inside {
                    return None;
                }
                let end = decl.span().end;
                let base = (attrs.iter().map(|a| a.span.start))
                    .chain([decl.span().start])
                    .min()
                    .unwrap_or(0);
                Some(Attributed {
                    decl: i,
                    text: (text.get(base as usize..end as usize))
                        .unwrap_or_default()
                        .to_string(),
                    base,
                })
            })
            .collect();
    }
}

/// How a [`Expr::Neg`] was written. Only the elaborator's messages read it;
/// the kernel never sees it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NegForm {
    /// `-e` at the start of an operand, or a negative numeral.
    Operand,
    /// An unbracketed argument, `f -e`: a space before the `-`, none after
    /// (docs/proposals/negative-arguments.md §4.2).
    Argument,
}
