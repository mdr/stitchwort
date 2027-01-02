use std::panic::Location;

use crate::Span;
use crate::origin::{self, Event};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    /// An open goal, `?`: what must go there, and the names in scope. Not
    /// an error, but a declaration with one is unfinished, so `check` still
    /// fails (docs/proposals/lsp-goal-holes.md).
    Goal,
    /// A suggestion: a hint-level lint (docs/proposals/lint.md §2). Shown
    /// in the editor and by `stitchwort lint`; `check` only counts them.
    Hint,
}

/// Why something failed, in the ways the compiler acts on, beside the
/// [`code`](DiagnosticData::code) users and tests see. Internal: not
/// printed, not in the JSON output, not cached (a cached warning is
/// `Other`), and not in `Debug`. Rewording an error keeps its kind; an
/// error built anew starts at `Other`
/// (docs/proposals/error-kinds.md, section 3 A).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Kind {
    #[default]
    Other,
    /// Ran out of a resource: there is no answer within the limits, so
    /// this is never a "no" (D2543).
    Resource(Limit),
    /// Blocked on an unknown: might work once more is known.
    CannotInfer,
    Ability,
    Partial,
    NotAConstructor,
    NoInstance,
    /// A name, as written in full, means nothing: a bare one, or `T.f` where
    /// `T` has no `f` (whose code is `E-UNKNOWN-FIELD`).
    UnknownName,
    RewritePremise,
    /// Until SW-1839 removes the unconfirmed path.
    RewriteBudget,
    /// A `rewrite`'s rule, whose proof the first label is at, proves
    /// something other than an equation.
    RewriteNotEquation,
    /// The side that a `rewrite`'s rule is looked for by starts with an
    /// unknown, so there is nothing to look for.
    RewriteUnknownHead,
    /// Instance search ran out of its step budget: a limit, not a missing
    /// instance. Deliberately not a [`Kind::Resource`]: the declaration can
    /// go on (a derive notes it, `findable` re-raises it), so it must not
    /// count as [`Diagnostic::is_resource`] or fatal to `undo`.
    InstanceBudget,
    /// A `cases` ran out of its cases or steps.
    CasesBudget,
    /// A `match` refused because one scrutinee is a part of another, or
    /// its type mentions another: the `match` may check without a
    /// scrutinee that is only carried along (SW-7730).
    ScrutineesOverlap,
    /// A `match` in a definition was met before it was lifted, where only
    /// a finished definition can be mentioned. The first label is that
    /// `match` (SW-8102).
    MatchUnfinished,
    /// The same of a local definition, whose name the first label is at
    /// (SW-8168).
    LocalUnfinished,
    /// All that is wrong is a goal left open, a `?`, here or in something
    /// this uses.
    OpenGoal,
    /// An item of a list, an `if` or a `match`, or a field of a record,
    /// needs a type with more abilities than those before it gave: the
    /// literal, which is checked again with one, takes this, so it is never
    /// shown (SW-8109, SW-7737).
    ItemsJoin,
    /// A `match` in a proof didn't find an expression it is on, which the
    /// first label is at, and nothing more is known of why. A failed arm's
    /// error that says what the goal has instead says it all, and takes this
    /// one's place (SW-8742).
    MatchNotFound,
    /// [`Kind::MatchNotFound`], where the goal as written shows the expression
    /// and the goal as it computes doesn't, so the `match` leaves in place what
    /// the reader sees it is on.
    MatchLeftAsWritten,
    /// `auto` could neither prove nor refute what it was asked.
    StuckGoal,
    /// `auto` found what it was asked false.
    FalseGoal,
    /// A search pattern that is a hole on its own, as written.
    HoleAlone,
    /// A recursive call without all its arguments, so the termination check
    /// can't see what they are.
    PartialRecursion,
    /// A recursion in which no argument is seen to get smaller.
    NoDescent,
    /// A call of the partial recursive definition it is in, where the row
    /// doesn't allow the definition's own calls.
    OwnCallEscapes,
    /// `arithmetic` or `algebra` made a proof that doesn't check: a bug in
    /// the compiler, never a "no".
    WrongProof,
    /// Not an error of the program: a check made only to look at one `match`
    /// of it has done so, and stops. Never shown (SW-8872).
    Looked,
}

impl Kind {
    /// Whether the error is only that part of a body was needed before it
    /// was finished.
    pub fn is_unfinished(self) -> bool {
        matches!(self, Kind::MatchUnfinished | Kind::LocalUnfinished)
    }
}

/// Which limit a [`Kind::Resource`] ran out of: `ResourceError` without its
/// payload, so that a `Diagnostic` stays small (a `Nesting`'s pass name stays
/// in the message).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Work,
    Depth,
    Nesting,
    Size,
    Deadline,
    Cancelled,
}

/// What a way of checking couldn't do, where another way may be tried or the
/// step left out ([`DiagnosticData::did_not_apply`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DidNotApply {
    /// The type of a `match` or a `match induct` can't be built, or isn't one
    /// once what is matched is a variable in it.
    MatchMotive,
    /// `rewrite` found nothing to replace.
    RewriteNothing,
    /// What `rewrite` replaces can't be a variable where it is: that isn't a
    /// type, or it can't be put back.
    RewriteMotive,
    /// `rewrite` would go into a function given to a call that has no
    /// congruence lemma.
    RewriteCongruence,
}

// `Diagnostic` is one pointer and its data doesn't grow: `Kind` is two
// bytes and `did_not_apply` one, which fit in the padding after `severity`
// (SW-1056, SW-1972).
const _: () = assert!(std::mem::size_of::<Diagnostic>() == std::mem::size_of::<usize>());
// Compared with the same fields without those two rather than a byte count,
// which differs between targets (104 on aarch64 macOS, not on Overmind's
// x86_64 Linux).
#[allow(dead_code)]
struct WithoutCause {
    severity: Severity,
    code: &'static str,
    message: String,
    labels: Vec<Label>,
    notes: Vec<String>,
    detail: Option<Box<Detail>>,
}
const _: () = assert!(std::mem::size_of::<DiagnosticData>() == std::mem::size_of::<WithoutCause>());

/// A message attached to a span of source code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    pub span: Span,
    pub message: String,
}

/// A problem reported to the user. Every compiler phase reports errors this way.
///
/// The first label, if any, is the primary location of the problem. Its
/// fields are [`DiagnosticData`]'s, read and written through `Deref`.
///
/// One pointer, so that a `Result<Term, Diagnostic>` is no bigger than the
/// term: the elaborator's recursive passes hold several such results in
/// every frame, and the deepest nesting the playground's stack takes (WebKit's
/// 192 KiB guard) is set by those frames (SW-6815, SW-6828).
#[derive(Clone, PartialEq, Eq)]
pub struct Diagnostic(Box<DiagnosticData>);

impl std::ops::Deref for Diagnostic {
    type Target = DiagnosticData;
    fn deref(&self) -> &DiagnosticData {
        &self.0
    }
}

impl std::ops::DerefMut for Diagnostic {
    fn deref_mut(&mut self) -> &mut DiagnosticData {
        &mut self.0
    }
}

impl From<DiagnosticData> for Diagnostic {
    fn from(data: DiagnosticData) -> Self {
        Diagnostic(Box::new(data))
    }
}

impl std::fmt::Debug for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let DiagnosticData {
            severity,
            kind: _,
            did_not_apply: _,
            code,
            message,
            labels,
            notes,
            detail,
        } = &*self.0;
        f.debug_struct("Diagnostic")
            .field("severity", severity)
            .field("code", code)
            .field("message", message)
            .field("labels", labels)
            .field("notes", notes)
            .field("detail", detail)
            .finish()
    }
}

/// What a [`Diagnostic`] says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiagnosticData {
    pub severity: Severity,
    /// The cause, for the compiler's decisions ([`Kind`]); never shown.
    pub kind: Kind,
    /// Which way of checking this says didn't apply, for the callers that then
    /// try another; never shown. Not a [`Kind`], as an error of
    /// [`Kind::Other`] is one that notes may be added to, and a `match` not
    /// finished yet has a kind of its own.
    pub did_not_apply: Option<DidNotApply>,
    /// Stable identifier such as `E-POSITIVITY`. Tests match on this rather than
    /// on the message, so a rejection only counts if it's for the right reason.
    pub code: &'static str,
    pub message: String,
    pub labels: Vec<Label>,
    pub notes: Vec<String>,
    /// What the code navigation index carries besides the text. One box for
    /// the three, which are rare, so that the diagnostics without them stay
    /// small (SW-1056).
    pub detail: Option<Box<Detail>>,
}

/// What the error of a `cases` that failed says ([`Detail::cases_failure`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CasesFailure {
    /// It names a part of the goal that nothing can prove, however the case it
    /// is in is split.
    Unprovable,
    /// A case is left open, with nothing left to split.
    Open,
    /// As [`CasesFailure::Open`], of a goal that wasn't all known: what it says is
    /// about what an unknown might be, and nothing that the proof is to show.
    OpenUnknown,
    /// It ran out of its cases or steps.
    RanOut,
    /// As [`CasesFailure::RanOut`], and it names a part that was left open before.
    RanOutOpen,
}

/// The index data of a [`Diagnostic`] (its `detail`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Detail {
    /// For a goal: its hypotheses and target, each printed apart, for the
    /// code navigation index (docs/proposals/code-navigation.md).
    pub goal: Option<GoalData>,
    /// A counterexample to the statement, when one of the notes says the
    /// statement is false: its bindings, for the index.
    pub counterexample: Option<Counterexample>,
    /// For `E-AUTO-FALSE`: its notes that show what a side computed to as a
    /// list of texts, one to a line. A note that the statement is false
    /// shows the sides too, and these are then dropped, so the list is
    /// shown once.
    pub listed_sides: Vec<String>,
    /// For `E-AUTO-FALSE`: the argument that the false condition is about.
    /// The label is moved to it once the declaration's errors are finished
    /// ([`Diagnostic::mark_argument`]), since which errors are the same one,
    /// and which a retry may put right, is told by where they are.
    pub false_of: Option<FalseOf>,
    /// For a missing instance: the one of its notes that says where an
    /// instance can be declared, which a caller with better advice leaves
    /// out.
    pub declare_note: Option<String>,
    /// Set where a type is wanted and the term written isn't one, in a type's
    /// declaration, which then looks for a name taken by a definition.
    pub type_wanted: bool,
    /// For `E-NONEXHAUSTIVE` on a constructor case: every case no arm
    /// matches, as patterns, for the index.
    pub missing: Option<MissingCases>,
    /// For `E-NONEXHAUSTIVE` worded as a coverage error (`no arm matches …`):
    /// what follows that phrase on the first line, and whether it is in the
    /// error's own words rather than a list of patterns (SW-1975).
    pub missing_words: Option<MissingWords>,
    /// For `E-NONEXHAUSTIVE` from a proof's `match` that didn't find one of
    /// its expressions: the hypotheses weren't refined for it, so a case
    /// listed may be one they rule out, and adding the cases is not the
    /// fix to offer.
    pub missing_unrefined: bool,
    /// For `E-NONEXHAUSTIVE`: arms that a `match` at the end of the last arm
    /// took and that may have been meant for the one the error is for.
    pub nested_arm: Option<NestedArm>,
    /// For a failed proof whose note says that the statement, a `match` or
    /// an `if`, was read as a `Bool`: where that `match` or `if` is.
    pub bool_statement: Option<Span>,
    /// For a `cases` that left a case open: the `match`es, by where they are
    /// written, that a side of the case's goal or a value split on waits at,
    /// however the message shows it.
    pub waits_at: Vec<Span>,
    /// The local definitions, by name, that a side this shows calls. One that
    /// waits for the definition it is in doesn't compute, which a note says.
    pub locals_shown: Vec<String>,
    /// For an error that a `cases` made of a case, or of running out: which it
    /// is, for choosing among those of its tries.
    pub cases_failure: Option<CasesFailure>,
    /// For `E-UNKNOWN-NAME` worded `unknown name \`name\``, and for an
    /// ability of a row or an operation of a clause that nothing has: the name, which the report's
    /// failed-import checks compare (SW-1975).
    pub unknown_name: Option<String>,
    /// For `E-ABILITY` where the row of a function or handler hasn't the
    /// ability performed: which it is, for the advice to a `main`, whose
    /// type can't have it (SW-8651).
    pub refused_ability: Option<RefusedAbility>,
    /// What is wrong between an ability and a row, kept as long as the message
    /// says just that, for the call around it to say it of its parameter.
    pub row_clash: Option<RowClash>,
    /// For `E-ABILITY` at a call that performs what a lambda in it does: where
    /// in the lambda that is. The label is moved there once the declaration's
    /// errors are finished ([`Diagnostic::mark_performer`]), for the reasons
    /// [`Detail::false_of`] gives.
    pub performed_at: Option<PerformedAt>,
    /// For `E-UNKNOWN-NAME` when an import would bring the name in: the
    /// import to add, for the editor's quick fix.
    pub import: Option<SuggestedImport>,
    /// For `E-UNKNOWN-FIELD`: the name that was probably meant, to write in
    /// place of the first label's span (a guess, so a fix to check). For
    /// `L-PROOF-CHAIN`: the parts of the `calc` to write there.
    pub replacement: Option<String>,
    /// For `E-TYPE-MISMATCH` where a test fact is expected and the term
    /// given proves one of its readings: where, and the fact. The
    /// declaration is checked again with the fact built there
    /// (docs/proposals/bool-as-proposition-building.md §2.2).
    pub build: Option<BuildSite>,
    /// The notes that explain a concept in the same words whatever the
    /// error's specifics (see [`Diagnostic::with_generic_note`]), by text.
    pub generic_notes: Vec<String>,
    /// For an error in the body of an arm with or-pattern alternatives:
    /// which alternatives it is in, so that the same error in several is
    /// reported once.
    pub alternative: Option<AlternativeError>,
    /// For `E-AUTO-NONE` from deciding a `match` arm by arm: the arm's
    /// proposition that nothing decides, as shown, for the caller that
    /// words the error for the `match`'s use.
    pub undecided_arm: Option<String>,
    /// Set on core's ill-typed error (a `J` on a non-proof, a call of a
    /// non-function, a field of a non-record), which the elaborator must
    /// stop on rather than take as "this way didn't work".
    pub ill_typed: bool,
    /// Set on an error that no other order of elaborating the call, and no
    /// retry, can avoid (a proof written `_` that nothing later can fix, a
    /// name written where nothing binds it that nothing in scope has):
    /// the elaborator reports it as it is, without trying again.
    pub certain: bool,
    /// Set on an error that running a computation can't avoid: what it
    /// depends on (`unavoidable` in the elaborator).
    pub unavoidable: Option<Unavoidable>,
    /// Set on the error that a computation isn't what its place needs: it has
    /// no such field, can't be compared, or isn't what the patterns match. It
    /// was taken as written, so where it is run instead, that way's error is
    /// about the result, or is another mistake, and is the one to report.
    pub unrun: bool,
    /// Set on the error that a value, or a constructor given fields by name,
    /// has no such field or function: `value.f`, not `T.f`.
    pub unknown_field: bool,
    /// Set on the mismatch of something whose type has a computation in it,
    /// where a call may be left as written and run in another way of
    /// checking. Wider than [`Self::unrun`], and nothing is chosen by it: it
    /// only keeps an arm that may be right from being reported beside an error
    /// that ended the check.
    pub awaits_run: bool,
    /// As [`Self::awaits_run`], set where that would change what is tried
    /// next: on an error that may be only that code was tried in the empty
    /// row, or as written. It decides only what is told.
    pub told_if_run: bool,
    /// Set on an error that was found not to be one of the program's, or may
    /// not be. It isn't told: of those beside it, if there are any, the first
    /// is reported in its place. The next try is chosen by it as by any other,
    /// unless it is [`Self::unnoted`] too.
    pub untold: bool,
    /// Set on an error that is there only to be told: which try is next, and
    /// which of two tries' errors is handed on, is decided without it.
    pub unnoted: bool,
    /// Set where a function's parameters have no type written, and nothing
    /// said one yet: what comes before it, once right, may.
    pub parameters_unknown: bool,
    /// Set on the errors in a `match` or an `if` checked with no type
    /// expected of it: one may be only that an arm isn't of the type that
    /// another gave, so it doesn't show that the arm is wrong by itself.
    pub type_from_arm: bool,
    /// Set on the error that a pattern takes apart a value whose type is a
    /// call of a definition that failed, which computes to nothing.
    pub of_failed: bool,
    /// Set on a type mismatch that prints an unknown nothing has worked out,
    /// so that one which knew what it is can be reported instead.
    pub unknown_shown: bool,
    /// For a type mismatch where a `new` type is expected and what was found is
    /// of the type it holds: which type that is, by its number.
    pub value_of_new: Option<usize>,
    /// Set on the type mismatch of something whose whole type nothing says.
    pub type_unknown: bool,
    /// Set once a note says which of two functions a `.name` called
    /// (`dot::other_method_note`), so it isn't added twice.
    pub method_note: bool,
    /// Set once the note explaining a literal that defaulted the type has
    /// been added (`numbers::explain_default`), so it isn't added twice.
    pub literal_default_note: bool,
    /// The same for a literal in the declaration's header
    /// (`numbers::explain_header_default`).
    pub header_literal_default_note: bool,
    /// Set on "this needs the prelude's `X`": a built-in used before the
    /// prelude has bound it, so the loader can say which file is misordered.
    pub needs_prelude: bool,
    /// For a resource error met by one way of checking something, after
    /// another had failed: what that one failed with. The resource error
    /// still stops the elaborator; this is what is reported in its place, with
    /// it as [`Self::ran_out`], once the declaration is done with.
    pub failed_first: Option<Diagnostic>,
    /// For an error of the program found by one way of checking it, where
    /// another way didn't finish: the resource error that stopped that one
    /// ([`Diagnostic::ran_out`]).
    pub ran_out: Option<Diagnostic>,
    /// With [`Self::failed_first`]: that one is the error of another arm of a
    /// `match` than the one that ran out, not of another way.
    pub in_another_arm: bool,
    /// The errors of other arms that the try which failed with this one found,
    /// where that try was undone. They are reported if this one is, and go
    /// with it if it is dropped; nothing the elaborator decides reads them.
    pub beside: Vec<Diagnostic>,
}

/// [`Detail::unavoidable`]: the error is the same wherever these are.
#[derive(Clone, Copy, Debug)]
pub struct Unavoidable {
    /// How many of the context's variables, outermost first.
    pub levels: usize,
    /// How many of the unknowns' solutions, oldest first.
    pub solutions: usize,
    /// The number of the receiver it is about: a later one was looked at
    /// later.
    pub receiver: usize,
    /// Whether it is about types known to hold no computation, which a run
    /// of what they are read from leaves as they are.
    pub of_values: bool,
}

impl Unavoidable {
    /// Of an error that is to be taken as avoidable everywhere: no context
    /// has all this.
    pub const NOWHERE: Unavoidable = Unavoidable {
        levels: usize::MAX,
        solutions: usize::MAX,
        receiver: 0,
        of_values: false,
    };
}

/// It says nothing of what the error is, so it doesn't tell two apart.
impl PartialEq for Unavoidable {
    fn eq(&self, _: &Unavoidable) -> bool {
        true
    }
}

impl Eq for Unavoidable {}

/// [`Detail::false_of`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FalseOf {
    /// The call that asks for the condition, where the label is at first.
    pub call: Span,
    pub argument: Span,
}

/// [`Detail::nested_arm`]. An arm's span is from its `|`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NestedArm {
    /// The outermost `match` that the last arm ends with, not in brackets.
    pub inner: Span,
    /// The last arm.
    pub around: Span,
    /// The first arm that is the outer `match`'s by its patterns, which the
    /// error's label is on.
    pub taken: Option<Span>,
    /// Whether the arms after `taken` can all be the outer `match`'s.
    pub rest_fits: bool,
    /// The arms before `taken` that either `match` could have, each with
    /// where its patterns are: a guess, for how the arms are lined up to
    /// settle.
    pub either: Vec<(Span, Span)>,
}

/// [`Detail::missing_words`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MissingWords {
    /// What follows `no arm matches ` on the message's first line (`numbers
    /// other than 0, such as 1`, `` `Some _` ``, `3 patterns`).
    pub what: String,
    /// Whether `what` describes a gap among numbers or texts in its own
    /// words, rather than naming patterns or counting them.
    pub own_words: bool,
}

/// [`Detail::alternative`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlternativeError {
    /// The arm's right-hand side, which every alternative shares.
    pub arm: Span,
    /// The alternatives the error is in, each as written (`Inr same`).
    pub shown: Vec<String>,
    /// How many times the arm is checked: once per alternative, and per
    /// case a split below it makes.
    pub cases: usize,
    /// The note that names them, among the diagnostic's notes.
    pub note: String,
}

/// [`Detail::build`]: the term's span and the expected test fact, as
/// shown, so the retry builds only where the same fact is expected again.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildSite {
    pub span: Span,
    pub fact: String,
}

/// `import <path> (<item>)`: the import a diagnostic suggests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuggestedImport {
    /// The namespace, in full (`Std`, `Std.List`).
    pub path: String,
    /// The name taken from it.
    pub item: String,
}

/// The cases a `match` leaves out (SW-1027): each a row of patterns, one
/// per scrutinee, separated by commas, that pastes as an arm's patterns
/// (`Tri _ _`, `Some _, True`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MissingCases {
    /// Every one of them, in the order of the constructors.
    pub patterns: Vec<String>,
    /// The same cases, for the editor's "add the missing arms": a field of
    /// a constructor that no arm looked at is `‹name›` (its declared
    /// name) where `patterns` has `_`, so the arm can bind a variable of
    /// that name. Then [`Self::ARITHMETIC`], if that is known to prove the
    /// case. Parallel to `patterns`.
    pub fills: Vec<String>,
    /// Where each of `patterns` is in the case tree: the constructor taken
    /// at each split, so that the cases from several branches sort in the
    /// order of the constructors. Not shown.
    pub order: Vec<Vec<usize>>,
}

impl MissingCases {
    /// The most cases a diagnostic lists.
    pub const CAP: usize = 20;

    /// The most cases the first line of the message names, and the most arms
    /// a `try:` line writes out: more are listed below the source.
    pub const NAMED: usize = 3;

    /// What follows the pattern in [`Self::fills`] for a case that
    /// `arithmetic` proves: the arm's right-hand side.
    pub const ARITHMETIC: &str = " => arithmetic";

    /// The ones listed: the first [`MissingCases::CAP`].
    pub fn shown(&self) -> &[String] {
        &self.patterns[..self.patterns.len().min(Self::CAP)]
    }

    /// How many are left out of the list.
    pub fn more(&self) -> usize {
        self.patterns.len().saturating_sub(Self::CAP)
    }
}

/// A goal as data: what its label shows, each part printed alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoalData {
    /// The declaration the goal is in, as the message names it.
    pub owner: String,
    pub hypotheses: Vec<Hypothesis>,
    /// What the arm's variables are known not to be (`m ≠ 5`), listed
    /// between the hypotheses and the target. They are facts of the arms
    /// above, not variables of the context; the lemma takes them as
    /// hypotheses.
    pub facts: Vec<String>,
    /// What must be shown, as after `⊢`, computed as the checker sees it
    /// (a call that matches at once is replaced by what it steps to). The
    /// proof search and the lemma are made from this text; a reader is
    /// shown [`GoalData::written`] first.
    pub target: String,
    /// The target as written, with the values of the context put in and no
    /// call computed (`beats Rock Rock = False` where `target` is
    /// `False = False`); `None` when it prints the same as `target`
    /// (D3522).
    pub written: Option<String>,
    /// Whether printing the target showed an unknown nothing has solved
    /// (`_` or `_n`). Proof search asks this instead of looking for the
    /// printed form.
    pub has_unknown: bool,
    /// Whether the target is a proposition (a proof goal), if that was
    /// known when the hole was checked: `None` when its sort couldn't be
    /// told.
    pub prop: Option<bool>,
    /// The goal as a declaration of its own, to paste at the top level of
    /// the file (`theorem fGoal1 (n: Nat): n + 0 = n := ?`), when every
    /// name in it means there what it means at the goal.
    pub lemma: Option<String>,
}

impl GoalData {
    /// What a reader sees first: the target as written, else the target.
    pub fn shown(&self) -> &str {
        self.written.as_deref().unwrap_or(&self.target)
    }

    /// The computed form to show under [`GoalData::shown`], if it differs.
    pub fn computed(&self) -> Option<&str> {
        self.written.as_ref().map(|_| self.target.as_str())
    }
}

/// The longest computed form a `computes to` line shows, in characters
/// (D3522's limit for a message's notes).
pub const COMPUTES_TO_LIMIT: usize = 240;

/// What the `computes to` line under a goal or a hypothesis printed as
/// written shows: `computed`, if it is short enough to help (D3954); a
/// longer one, cut, would show only its first part, which reads no better
/// than the form as written, so there is no line.
pub fn computes_to_shown(computed: &str) -> Option<&str> {
    (computed.chars().count() <= COMPUTES_TO_LIMIT).then_some(computed)
}

/// One name in scope at a goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hypothesis {
    pub name: String,
    /// Its type as written, calls kept (D3954), else as computed.
    pub ty: String,
    /// What `ty` computes to, when it is printed as written and that
    /// prints differently; shown on a `computes to` line
    /// ([`computes_to_shown`]).
    pub computed: Option<String>,
    /// For a `let` of data, its value.
    pub value: Option<String>,
    /// The patterns that split it into its type's constructors, as they
    /// resolve where it is in scope; `None` unless its type is a data type
    /// without indices (not a proposition or a function).
    pub splits: Option<Vec<String>>,
}

/// An ability performed where the row hasn't it ([`Detail::refused_ability`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefusedAbility {
    /// Its full name, `Std.Http.Client`.
    pub ability: String,
    /// Its name as the message shows it.
    pub name: String,
    /// How many notes, from the first, are advice for any function.
    pub advice: usize,
    /// Whether that says to handle it: not where nothing says what is thrown.
    pub to_handle: bool,
    /// Whether the message already says that a call's parameter refuses it, so
    /// that no advice about the enclosing function's type belongs.
    pub by_parameter: bool,
}

/// An ability, by its name as the message shows it ([`Detail::row_clash`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RowClash {
    /// It is performed where the row hasn't it.
    Lacks(String),
    /// The row has it twice.
    Twice(String),
}

/// [`Detail::performed_at`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerformedAt {
    /// The call that is refused, where the label is at first.
    pub call: Span,
    pub at: Span,
}

/// A counterexample the search found, as the note shows it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    /// `"false"`: the statement is false (the verdict as
    /// `check --counterexamples` names it).
    pub verdict: &'static str,
    /// Each type parameter, and the type it was tried at (`Nat`).
    pub types: Vec<(String, String)>,
    /// Each input's name and value.
    pub bindings: Vec<(String, String)>,
}

impl Diagnostic {
    /// Whether this is a resource error: running out of steps, stack, time
    /// or size, rather than a failure of the code checked.
    pub fn is_resource(&self) -> bool {
        matches!(self.kind, Kind::Resource(_))
    }

    /// The resource error that kept the check from finishing, if one did:
    /// this one, or the one that stopped another way of checking what this
    /// error is about ([`Detail::ran_out`]). Whether it is there may depend on
    /// the limits, so nothing that must not is to be kept of an error with one.
    pub fn ran_out(&self) -> Option<&Diagnostic> {
        match &self.detail {
            _ if self.is_resource() => Some(self),
            Some(detail) => detail.ran_out.as_ref(),
            None => None,
        }
    }

    /// This diagnostic with `kind` as its cause.
    pub fn with_kind(mut self, kind: Kind) -> Self {
        self.kind = kind;
        self
    }

    /// The index data, to set: made when first needed.
    pub fn detail_mut(&mut self) -> &mut Detail {
        self.detail.get_or_insert_with(Default::default)
    }

    /// Moves the label at a call whose condition is false to the argument the
    /// condition is about ([`Detail::false_of`]), if that is known.
    pub fn mark_argument(&mut self) {
        let Some(of) = self.detail.as_ref().and_then(|d| d.false_of.clone()) else {
            return;
        };
        if let Some(label) = self.labels.first_mut()
            && label.span == of.call
        {
            label.span = of.argument;
            label.message = "the condition that is false is about this".to_string();
        }
    }

    /// Moves the label at a call that performs an ability it may not to where
    /// a lambda in it performs that ([`Detail::performed_at`]), if known.
    pub fn mark_performer(&mut self) {
        let Some(inside) = self.performed_at() else {
            return;
        };
        if let Some(label) = self.labels.first_mut()
            && label.span == inside.call
        {
            label.span = inside.at;
        }
    }

    /// [`Detail::performed_at`].
    pub fn performed_at(&self) -> Option<PerformedAt> {
        self.detail.as_ref()?.performed_at
    }

    pub fn goal_data(&self) -> Option<&GoalData> {
        self.detail.as_ref()?.goal.as_ref()
    }

    pub fn counterexample_data(&self) -> Option<&Counterexample> {
        self.detail.as_ref()?.counterexample.as_ref()
    }

    pub fn missing_data(&self) -> Option<&MissingCases> {
        self.detail.as_ref()?.missing.as_ref()
    }

    /// Whether all it has beside the text is a replacement, if that: what a
    /// cache's entry keeps of a warning ([`Diagnostic::with_replacement`]).
    pub fn has_at_most_a_replacement(&self) -> bool {
        self.detail.as_deref().is_none_or(|detail| {
            *detail
                == Detail {
                    replacement: detail.replacement.clone(),
                    ..Detail::default()
                }
        })
    }

    pub fn replacement_data(&self) -> Option<&str> {
        self.detail.as_ref()?.replacement.as_deref()
    }

    pub fn import_data(&self) -> Option<&SuggestedImport> {
        self.detail.as_ref()?.import.as_ref()
    }

    /// [`Detail::nested_arm`].
    pub fn nested_arm_data(&self) -> Option<&NestedArm> {
        self.detail.as_ref()?.nested_arm.as_ref()
    }

    /// [`Detail::missing_words`].
    pub fn missing_words(&self) -> Option<&MissingWords> {
        self.detail.as_ref()?.missing_words.as_ref()
    }

    /// Records the words after `no arm matches` on a coverage error's first
    /// line, and whether they are in its own words ([`Detail::missing_words`]).
    pub fn with_missing_words(mut self, what: impl Into<String>, own_words: bool) -> Self {
        self.detail_mut().missing_words = Some(MissingWords {
            what: what.into(),
            own_words,
        });
        self
    }

    /// Takes [`Detail::missing_words`] off, so that a surrounding construct
    /// doesn't reword a message its own construct already reworded.
    pub fn clear_missing_words(&mut self) {
        if let Some(detail) = self.detail.as_mut() {
            detail.missing_words = None;
            if **detail == Detail::default() {
                self.detail = None;
            }
        }
    }

    /// [`Detail::refused_ability`].
    pub fn refused_ability(&self) -> Option<&RefusedAbility> {
        self.detail.as_ref()?.refused_ability.as_ref()
    }

    /// [`Detail::row_clash`].
    pub fn row_clash(&self) -> Option<&RowClash> {
        self.detail.as_ref()?.row_clash.as_ref()
    }

    /// [`Detail::unknown_name`].
    pub fn unknown_name_data(&self) -> Option<&str> {
        self.detail.as_ref()?.unknown_name.as_deref()
    }

    /// Records the name that an error is about because nothing has it
    /// ([`Detail::unknown_name`]).
    pub fn with_unknown_name(mut self, name: impl Into<String>) -> Self {
        self.detail_mut().unknown_name = Some(name.into());
        self
    }

    /// [`Detail::missing_unrefined`].
    pub fn is_missing_unrefined(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.missing_unrefined)
    }

    /// Marks the missing cases as reported with the hypotheses unrefined
    /// ([`Detail::missing_unrefined`]).
    pub fn with_missing_unrefined(mut self) -> Self {
        self.detail_mut().missing_unrefined = true;
        self
    }

    /// [`Detail::bool_statement`].
    pub fn bool_statement(&self) -> Option<Span> {
        self.detail.as_ref()?.bool_statement
    }

    /// Marks the diagnostic as having the note that the statement at `at`
    /// was read as a `Bool` ([`Detail::bool_statement`]).
    pub fn with_bool_statement(mut self, at: Span) -> Self {
        self.detail_mut().bool_statement = Some(at);
        self
    }

    /// Adds to [`Detail::waits_at`].
    pub fn with_waits_at(mut self, matches: &[Span]) -> Self {
        if !matches.is_empty() {
            self.detail_mut().waits_at.extend(matches);
        }
        self
    }

    /// Adds to [`Detail::locals_shown`].
    pub fn with_locals_shown(mut self, names: impl IntoIterator<Item = String>) -> Self {
        let mut names = names.into_iter().peekable();
        if names.peek().is_some() {
            self.detail_mut().locals_shown.extend(names);
        }
        self
    }

    /// The local definitions a side it shows calls
    /// ([`Detail::locals_shown`]).
    pub fn locals_shown(&self) -> &[String] {
        self.detail.as_ref().map_or(&[], |d| &d.locals_shown)
    }

    /// What it says, if it is of a `cases` that failed
    /// ([`Detail::cases_failure`]).
    pub fn cases_failure(&self) -> Option<CasesFailure> {
        self.detail.as_ref().and_then(|d| d.cases_failure)
    }

    /// Marks this as the error of a `cases` that says `failure`
    /// ([`Detail::cases_failure`]).
    pub fn with_cases_failure(mut self, failure: CasesFailure) -> Self {
        self.detail_mut().cases_failure = Some(failure);
        self
    }

    /// Whether this is the error for a built-in the prelude hasn't bound yet
    /// ([`Detail::needs_prelude`]).
    pub fn is_needs_prelude(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.needs_prelude)
    }

    /// Marks this as the error for a built-in the prelude hasn't bound yet
    /// ([`Detail::needs_prelude`]).
    pub fn with_needs_prelude(mut self) -> Self {
        self.detail_mut().needs_prelude = true;
        self
    }

    /// Whether this is core's ill-typed error ([`Detail::ill_typed`]).
    pub fn is_ill_typed(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.ill_typed)
    }

    /// The errors of other arms found with this one ([`Detail::beside`]).
    pub fn beside(&self) -> &[Diagnostic] {
        self.detail.as_ref().map_or(&[], |d| &d.beside)
    }

    /// [`Self::beside`], to change them.
    pub fn beside_mut(&mut self) -> &mut [Diagnostic] {
        self.detail.as_mut().map_or(&mut [], |d| &mut d.beside)
    }

    /// Adds the errors of other arms found with this one ([`Detail::beside`]),
    /// and those beside them. Each is there once, however many of the tries
    /// around an arm noted it: twice at each level would be 2^levels. It is
    /// told, or chosen by, if one of them was.
    pub fn with_beside(mut self, others: Vec<Diagnostic>) -> Self {
        if others.is_empty() {
            return self;
        }
        let place = |e: &Diagnostic| e.primary_span().map(|at| (at.start, at.end));
        let beside = &mut self.detail_mut().beside;
        let mut there: std::collections::BTreeMap<_, Vec<usize>> = Default::default();
        for (i, e) in beside.iter().enumerate() {
            there.entry(place(e)).or_default().push(i);
        }
        for mut other in others {
            let more = other.take_beside();
            for mut e in (std::iter::once(other).chain(more)).filter(|e| !e.is_dropped()) {
                let same = there.entry(place(&e)).or_default();
                let is_e = |b: &Diagnostic| {
                    (b.primary_span(), b.code, &b.message) == (e.primary_span(), e.code, &e.message)
                };
                let Some(&i) = same.iter().find(|&&i| is_e(&beside[i])) else {
                    same.push(beside.len());
                    beside.push(e);
                    continue;
                };
                let there = &mut beside[i];
                let untold = there.is_untold() && e.is_untold();
                if there.is_unnoted() && !e.is_unnoted() {
                    std::mem::swap(there, &mut e);
                }
                if there.is_untold() != untold {
                    there.detail_mut().untold = untold;
                }
            }
        }
        self
    }

    /// Drops the errors beside this one that aren't to be `kept`.
    #[track_caller]
    pub fn keep_beside(mut self, kept: impl Fn(&Diagnostic) -> bool) -> Self {
        let at = Location::caller();
        if let Some(detail) = &mut self.detail {
            detail.beside.retain(|e| {
                let kept = kept(e);
                if !kept {
                    origin::tell(e, Event::Untold, at);
                }
                kept
            });
        }
        self
    }

    /// [`Self::with_beside`], only to be told ([`Detail::unnoted`]).
    pub fn with_told(self, mut others: Vec<Diagnostic>) -> Self {
        for e in &mut others {
            e.detail_mut().unnoted = true;
            for more in e.beside_mut() {
                more.detail_mut().unnoted = true;
            }
        }
        self.with_beside(others)
    }

    /// [`Self::keep_beside`], where which are `noted`, for choosing what is
    /// tried, and which are `told` differ.
    #[track_caller]
    pub fn keep_beside_for(
        mut self,
        noted: impl Fn(&Diagnostic) -> bool,
        told: impl Fn(&Diagnostic) -> bool,
    ) -> Self {
        let at = Location::caller();
        if let Some(detail) = &mut self.detail {
            detail.beside.retain_mut(|e| {
                let (noted, told) = (noted(e), told(e));
                e.keep_for_at(noted, told, at);
                !e.is_dropped()
            });
        }
        self
    }

    /// Has this error no longer `noted`, for choosing what is tried, or no
    /// longer `told`.
    #[track_caller]
    pub fn keep_for(&mut self, noted: bool, told: bool) {
        self.keep_for_at(noted, told, Location::caller());
    }

    fn keep_for_at(&mut self, noted: bool, told: bool, at: &'static Location<'static>) {
        if !noted {
            self.detail_mut().unnoted = true;
        }
        if !told {
            if !self.is_untold() {
                origin::tell(self, Event::Untold, at);
            }
            self.detail_mut().untold = true;
        }
    }

    /// [`Self::take_beside`], those that are to be told.
    pub fn take_told_beside(&mut self) -> Vec<Diagnostic> {
        let mut taken = self.take_beside();
        taken.retain(|e| !e.is_untold());
        taken
    }

    /// Takes the errors beside this one, in the source's order.
    pub fn take_beside(&mut self) -> Vec<Diagnostic> {
        let mut taken = match &mut self.detail {
            Some(detail) => std::mem::take(&mut detail.beside),
            None => Vec::new(),
        };
        taken.sort_by_key(|e| e.primary_span().map(|at| at.start));
        taken
    }

    /// Whether this error is certain ([`Detail::certain`]).
    pub fn is_certain(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.certain)
    }

    /// Whether a pattern met a type that failed ([`Detail::of_failed`]).
    pub fn is_of_failed(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.of_failed)
    }

    /// Notes that a pattern met a type that failed ([`Detail::of_failed`]).
    pub fn with_of_failed(mut self) -> Self {
        self.detail_mut().of_failed = true;
        self
    }

    /// Marks this error certain ([`Detail::certain`]).
    pub fn with_certain(mut self) -> Self {
        self.detail_mut().certain = true;
        self
    }

    /// What this error depends on, if running can't avoid it
    /// ([`Detail::unavoidable`]).
    pub fn unavoidable(&self) -> Option<Unavoidable> {
        self.detail.as_ref().and_then(|d| d.unavoidable)
    }

    /// Marks this error as one that running can't avoid
    /// ([`Detail::unavoidable`]).
    pub fn with_unavoidable(mut self, needs: Unavoidable) -> Self {
        self.detail_mut().unavoidable = Some(needs);
        self
    }

    /// Whether this error is about a computation nothing has run
    /// ([`Detail::unrun`]).
    pub fn is_unrun(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.unrun)
    }

    /// [`Detail::unknown_field`].
    pub fn is_unknown_field(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.unknown_field)
    }

    /// Marks this error as one about a field ([`Detail::unknown_field`]).
    pub fn with_unknown_field(mut self) -> Self {
        self.detail_mut().unknown_field = true;
        self
    }

    /// Marks this error as one about a computation nothing has run
    /// ([`Detail::unrun`]).
    pub fn with_unrun(mut self) -> Self {
        self.detail_mut().unrun = true;
        self
    }

    /// Whether a run might have mended this error ([`Detail::unrun`],
    /// [`Detail::awaits_run`]).
    pub fn awaits_run(&self) -> bool {
        (self.detail.as_ref()).is_some_and(|d| d.unrun || d.awaits_run)
    }

    /// Marks this mismatch as one that a run might mend
    /// ([`Detail::awaits_run`]).
    pub fn with_awaits_run(mut self) -> Self {
        self.detail_mut().awaits_run = true;
        self
    }

    /// Whether a run might have mended this error, for whether it is told:
    /// wider than [`Self::awaits_run`], by which the next try is chosen
    /// ([`Detail::told_if_run`]).
    pub fn told_if_run(&self) -> bool {
        self.awaits_run() || self.detail.as_ref().is_some_and(|d| d.told_if_run)
    }

    /// Marks this error as one that a run might mend, only for whether it is
    /// told ([`Detail::told_if_run`]).
    pub fn with_told_if_run(mut self) -> Self {
        self.detail_mut().told_if_run = true;
        self
    }

    /// Whether this error isn't one to tell ([`Detail::untold`]).
    pub fn is_untold(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.untold)
    }

    /// Whether nothing is chosen by this error ([`Detail::unnoted`]).
    pub fn is_unnoted(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.unnoted)
    }

    /// Whether it is neither told nor chosen by.
    pub fn is_dropped(&self) -> bool {
        self.is_untold() && self.is_unnoted()
    }

    /// Has it not told ([`Detail::untold`]).
    #[track_caller]
    pub fn mark_untold(&mut self) {
        if !self.is_untold() {
            origin::tell(self, Event::Untold, Location::caller());
        }
        self.detail_mut().untold = true;
    }

    /// The `new` type that was expected of a value of the type it holds
    /// ([`Detail::value_of_new`]).
    pub fn value_of_new(&self) -> Option<usize> {
        self.detail.as_ref().and_then(|d| d.value_of_new)
    }

    /// Records that `new_type` was ([`Detail::value_of_new`]).
    pub fn with_value_of_new(mut self, new_type: usize) -> Self {
        self.detail_mut().value_of_new = Some(new_type);
        self
    }

    /// Whether the parameters of a function had no type here
    /// ([`Detail::parameters_unknown`]).
    pub fn has_parameters_unknown(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.parameters_unknown)
    }

    /// Records that they had none ([`Detail::parameters_unknown`]).
    pub fn with_parameters_unknown(mut self) -> Self {
        self.detail_mut().parameters_unknown = true;
        self
    }

    /// Whether the type an arm before it gave may be all that is wrong
    /// ([`Detail::type_from_arm`]).
    pub fn has_type_from_arm(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.type_from_arm)
    }

    /// Marks this error and those beside it as ones in a `match` or an `if`
    /// with no type expected of it ([`Detail::type_from_arm`]).
    pub fn mark_type_from_arm(&mut self) {
        let detail = self.detail_mut();
        detail.type_from_arm = true;
        for other in &mut detail.beside {
            other.detail_mut().type_from_arm = true;
        }
    }

    /// Whether this mismatch prints an unknown ([`Detail::unknown_shown`]).
    pub fn shows_unknown(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.unknown_shown)
    }

    /// Records that this mismatch prints an unknown
    /// ([`Detail::unknown_shown`]).
    pub fn with_unknown_shown(mut self) -> Self {
        self.detail_mut().unknown_shown = true;
        self
    }

    /// Whether nothing says the type of what this mismatch is about
    /// ([`Detail::type_unknown`]).
    pub fn has_type_unknown(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.type_unknown)
    }

    /// Records that nothing says the type of what this mismatch is about
    /// ([`Detail::type_unknown`]).
    pub fn with_type_unknown(mut self) -> Self {
        self.detail_mut().type_unknown = true;
        self
    }

    /// Whether a note says which function a `.name` called
    /// ([`Detail::method_note`]).
    pub fn has_method_note(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.method_note)
    }

    /// Adds `note`, which says which function a `.name` called
    /// ([`Detail::method_note`]).
    #[track_caller]
    pub fn with_method_note(self, note: String) -> Self {
        let mut d = self.with_note(note);
        d.detail_mut().method_note = true;
        d
    }

    /// [`Self::with_method_note`] for a note that says what to write and has
    /// been checked: before the others, which are what the reader could try
    /// without it.
    #[track_caller]
    pub fn with_checked_method_note(mut self, note: String) -> Self {
        self.add_note_at(0, note);
        self.detail_mut().method_note = true;
        self
    }

    /// Whether the note about a literal that defaulted the type was added
    /// ([`Detail::literal_default_note`]).
    pub fn has_literal_default_note(&self) -> bool {
        self.detail.as_ref().is_some_and(|d| d.literal_default_note)
    }

    /// Records that a literal's default note was added
    /// ([`Detail::literal_default_note`]).
    pub fn with_literal_default_note(mut self) -> Self {
        self.detail_mut().literal_default_note = true;
        self
    }

    /// Whether the header literal's default note was added
    /// ([`Detail::header_literal_default_note`]).
    pub fn has_header_literal_default_note(&self) -> bool {
        self.detail
            .as_ref()
            .is_some_and(|d| d.header_literal_default_note)
    }

    /// Records that the header literal's default note was added
    /// ([`Detail::header_literal_default_note`]).
    pub fn with_header_literal_default_note(mut self) -> Self {
        self.detail_mut().header_literal_default_note = true;
        self
    }

    /// [`Detail::undecided_arm`].
    pub fn undecided_arm(&self) -> Option<&str> {
        self.detail.as_ref()?.undecided_arm.as_deref()
    }

    pub fn build_site(&self) -> Option<&BuildSite> {
        self.detail.as_ref()?.build.as_ref()
    }

    /// Records that the term at `at` builds the expected test fact from a
    /// proof of its reading.
    pub fn with_build(mut self, span: Span, fact: String) -> Self {
        self.detail_mut().build = Some(BuildSite { span, fact });
        self
    }

    /// The diagnostic without [`Detail::build`], which only the retry that
    /// builds reads: what is reported once that is done.
    pub fn without_build(mut self) -> Self {
        self.clear_build();
        self
    }

    /// Takes [`Detail::build`] off.
    pub fn clear_build(&mut self) {
        if let Some(detail) = self.detail.as_mut() {
            detail.build = None;
            if **detail == Detail::default() {
                self.detail = None;
            }
        }
    }

    /// Records the name that was probably meant for the first label's span
    /// ([`Detail::replacement`]).
    pub fn with_replacement(mut self, name: impl Into<String>) -> Self {
        self.detail_mut().replacement = Some(name.into());
        self
    }

    /// Records the import that would fix this diagnostic.
    pub fn with_import(mut self, path: impl Into<String>, item: impl Into<String>) -> Self {
        self.detail_mut().import = Some(SuggestedImport {
            path: path.into(),
            item: item.into(),
        });
        self
    }

    #[track_caller]
    pub fn error(code: &'static str, message: impl Into<String>) -> Self {
        Self::new(Severity::Error, code, message)
    }

    #[track_caller]
    pub fn warning(code: &'static str, message: impl Into<String>) -> Self {
        Self::new(Severity::Warning, code, message)
    }

    #[track_caller]
    pub fn hint(code: &'static str, message: impl Into<String>) -> Self {
        Self::new(Severity::Hint, code, message)
    }

    #[track_caller]
    pub fn goal(message: impl Into<String>) -> Self {
        Self::new(Severity::Goal, "GOAL", message)
    }

    /// An `E-RESOURCE` error: ran out of `limit`.
    #[track_caller]
    pub fn resource(limit: Limit, message: impl Into<String>) -> Self {
        Self::error("E-RESOURCE", message).with_kind(Kind::Resource(limit))
    }

    /// An `E-CANNOT-INFER` error ([`Kind::CannotInfer`]).
    #[track_caller]
    pub fn cannot_infer(message: impl Into<String>) -> Self {
        Self::error("E-CANNOT-INFER", message).with_kind(Kind::CannotInfer)
    }

    /// An `E-ABILITY` error ([`Kind::Ability`]).
    #[track_caller]
    pub fn ability(message: impl Into<String>) -> Self {
        Self::error("E-ABILITY", message).with_kind(Kind::Ability)
    }

    /// An `E-PARTIAL` error ([`Kind::Partial`]).
    #[track_caller]
    pub fn partial(message: impl Into<String>) -> Self {
        Self::error("E-PARTIAL", message).with_kind(Kind::Partial)
    }

    /// An `E-NOT-A-CONSTRUCTOR` error ([`Kind::NotAConstructor`]).
    #[track_caller]
    pub fn not_a_constructor(message: impl Into<String>) -> Self {
        Self::error("E-NOT-A-CONSTRUCTOR", message).with_kind(Kind::NotAConstructor)
    }

    /// An `E-AUTO-NONE` error: nothing decides the proposition
    /// ([`Kind::NoInstance`]).
    #[track_caller]
    pub fn auto_none(message: impl Into<String>) -> Self {
        Self::error("E-AUTO-NONE", message).with_kind(Kind::NoInstance)
    }

    /// An `E-INSTANCE-NONE` error: no instance found
    /// ([`Kind::NoInstance`]).
    #[track_caller]
    pub fn instance_none(message: impl Into<String>) -> Self {
        Self::error("E-INSTANCE-NONE", message).with_kind(Kind::NoInstance)
    }

    /// An `E-UNKNOWN-NAME` error ([`Kind::UnknownName`]).
    #[track_caller]
    pub fn unknown_name(message: impl Into<String>) -> Self {
        Self::error("E-UNKNOWN-NAME", message).with_kind(Kind::UnknownName)
    }

    /// An `E-UNKNOWN-FIELD` error for a name written `T.f` whose `T` is
    /// known and has no `f`. Of [`Kind::UnknownName`], as nothing has the
    /// name; the code is what `value.f` gets, which reads the same.
    #[track_caller]
    pub fn unknown_member(message: impl Into<String>) -> Self {
        Self::error("E-UNKNOWN-FIELD", message).with_kind(Kind::UnknownName)
    }

    /// An `E-UNKNOWN-FIELD` error for a field ([`Detail::unknown_field`]).
    #[track_caller]
    pub fn unknown_field(message: impl Into<String>) -> Self {
        Self::error("E-UNKNOWN-FIELD", message).with_unknown_field()
    }

    /// An `E-UNKNOWN-NAME` error for the bare name `name`: `unknown name
    /// \`name\``, with the name recorded ([`Detail::unknown_name`]).
    #[track_caller]
    pub fn bare_unknown_name(name: impl Into<String>) -> Self {
        let name = name.into();
        let message = format!("unknown name `{name}`");
        Self::unknown_name(message).with_unknown_name(name)
    }

    /// An `E-REWRITE-PREMISE` error ([`Kind::RewritePremise`]).
    #[track_caller]
    pub fn rewrite_premise(message: impl Into<String>) -> Self {
        Self::error("E-REWRITE-PREMISE", message).with_kind(Kind::RewritePremise)
    }

    /// An `E-MATCH-MOTIVE` error ([`DidNotApply::MatchMotive`]).
    #[track_caller]
    pub fn match_motive(message: impl Into<String>) -> Self {
        Self::error("E-MATCH-MOTIVE", message).of_way(DidNotApply::MatchMotive)
    }

    /// An `E-REWRITE-NOTHING` error ([`DidNotApply::RewriteNothing`]).
    #[track_caller]
    pub fn rewrite_nothing(message: impl Into<String>) -> Self {
        Self::error("E-REWRITE-NOTHING", message).of_way(DidNotApply::RewriteNothing)
    }

    /// An `E-REWRITE-MOTIVE` error ([`DidNotApply::RewriteMotive`]).
    #[track_caller]
    pub fn rewrite_motive(message: impl Into<String>) -> Self {
        Self::error("E-REWRITE-MOTIVE", message).of_way(DidNotApply::RewriteMotive)
    }

    /// An `E-REWRITE-CONG` error ([`DidNotApply::RewriteCongruence`]).
    #[track_caller]
    pub fn rewrite_congruence(message: impl Into<String>) -> Self {
        Self::error("E-REWRITE-CONG", message).of_way(DidNotApply::RewriteCongruence)
    }

    fn of_way(mut self, way: DidNotApply) -> Self {
        self.did_not_apply = Some(way);
        self
    }

    /// An `E-REWRITE-BUDGET` error ([`Kind::RewriteBudget`]).
    #[track_caller]
    pub fn rewrite_budget(message: impl Into<String>) -> Self {
        Self::error("E-REWRITE-BUDGET", message).with_kind(Kind::RewriteBudget)
    }

    /// An `E-INSTANCE-BUDGET` error ([`Kind::InstanceBudget`]).
    #[track_caller]
    pub fn instance_budget(message: impl Into<String>) -> Self {
        Self::error("E-INSTANCE-BUDGET", message).with_kind(Kind::InstanceBudget)
    }

    /// An `E-CASES-BUDGET` error ([`Kind::CasesBudget`]).
    #[track_caller]
    pub fn cases_budget(message: impl Into<String>) -> Self {
        Self::error("E-CASES-BUDGET", message).with_kind(Kind::CasesBudget)
    }

    #[track_caller]
    fn new(severity: Severity, code: &'static str, message: impl Into<String>) -> Self {
        let made = Diagnostic::from(DiagnosticData {
            severity,
            kind: Kind::Other,
            did_not_apply: None,
            code,
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
            detail: None,
        });
        origin::tell(&made, Event::Made, Location::caller());
        made
    }

    /// What it says, taken out of its box.
    pub fn into_data(self) -> DiagnosticData {
        *self.0
    }

    #[track_caller]
    pub fn with_label(mut self, span: Span, message: impl Into<String>) -> Self {
        let label = Label {
            span,
            message: message.into(),
        };
        origin::tell(&self, Event::Label(&label), Location::caller());
        self.labels.push(label);
        self
    }

    #[track_caller]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.add_note(note);
        self
    }

    /// Adds a note, after the others.
    #[track_caller]
    pub fn add_note(&mut self, note: impl Into<String>) {
        self.add_note_at(self.notes.len(), note);
    }

    /// Adds a note before the one at `index`, so before all of them at 0.
    #[track_caller]
    pub fn add_note_at(&mut self, index: usize, note: impl Into<String>) {
        let note = note.into();
        origin::tell(self, Event::Note(&note), Location::caller());
        self.notes.insert(index, note);
    }

    /// Adds a note that explains a concept, the same text whatever this
    /// error's specifics (no name or value of the user's in it). The command
    /// line prints it in full once per run and later errors point back to it;
    /// the index and the editor keep it in every diagnostic.
    #[track_caller]
    pub fn with_generic_note(mut self, note: impl Into<String>) -> Self {
        let note = note.into();
        self.detail_mut().generic_notes.push(note.clone());
        self.add_note(note);
        self
    }

    /// Whether `note` was added with [`Diagnostic::with_generic_note`].
    pub fn is_generic_note(&self, note: &str) -> bool {
        self.detail
            .as_ref()
            .is_some_and(|d| d.generic_notes.iter().any(|n| n == note))
    }

    /// Takes out the notes added with [`Diagnostic::with_generic_note`]: for
    /// an error whose cause has been found, and isn't the concept they explain.
    pub fn without_generic_notes(mut self) -> Self {
        if let Some(detail) = &mut self.0.detail {
            let generic = std::mem::take(&mut detail.generic_notes);
            self.0.notes.retain(|note| !generic.contains(note));
        }
        self
    }

    pub fn primary_span(&self) -> Option<Span> {
        self.labels.first().map(|label| label.span)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two tries at each of 20 levels note the errors of the arms inside, and
    /// each is kept once, not 2^20 times.
    #[test]
    fn an_error_beside_another_is_kept_once() {
        let mut e = Diagnostic::error("E-TEST", "innermost");
        for level in 0..20 {
            let arm = Diagnostic::error("E-TEST", format!("arm {level}"));
            let noted = vec![e.clone(), arm.clone()];
            e = arm.with_beside(noted.clone()).with_beside(noted);
        }
        let mut beside: Vec<String> = (e.take_beside().into_iter())
            .inspect(|e| assert!(e.beside().is_empty()))
            .map(|e| e.message.clone())
            .collect();
        beside.sort();
        let mut expected: Vec<String> = (0..20).map(|level| format!("arm {level}")).collect();
        expected.push("innermost".to_string());
        expected.sort();
        assert_eq!(beside, expected);
    }

    /// Each kind's constructor sets the code users see and the kind the
    /// compiler reads together (SW-1974).
    #[test]
    fn the_kind_constructors_set_code_and_kind() {
        let made = [
            (
                Diagnostic::resource(Limit::Size, "m"),
                "E-RESOURCE",
                Kind::Resource(Limit::Size),
            ),
            (
                Diagnostic::cannot_infer("m"),
                "E-CANNOT-INFER",
                Kind::CannotInfer,
            ),
            (Diagnostic::ability("m"), "E-ABILITY", Kind::Ability),
            (Diagnostic::partial("m"), "E-PARTIAL", Kind::Partial),
            (
                Diagnostic::not_a_constructor("m"),
                "E-NOT-A-CONSTRUCTOR",
                Kind::NotAConstructor,
            ),
            (Diagnostic::auto_none("m"), "E-AUTO-NONE", Kind::NoInstance),
            (
                Diagnostic::instance_none("m"),
                "E-INSTANCE-NONE",
                Kind::NoInstance,
            ),
            (
                Diagnostic::unknown_name("m"),
                "E-UNKNOWN-NAME",
                Kind::UnknownName,
            ),
            (
                Diagnostic::unknown_member("m"),
                "E-UNKNOWN-FIELD",
                Kind::UnknownName,
            ),
            (
                Diagnostic::rewrite_premise("m"),
                "E-REWRITE-PREMISE",
                Kind::RewritePremise,
            ),
            (
                Diagnostic::rewrite_budget("m"),
                "E-REWRITE-BUDGET",
                Kind::RewriteBudget,
            ),
            (
                Diagnostic::instance_budget("m"),
                "E-INSTANCE-BUDGET",
                Kind::InstanceBudget,
            ),
            (
                Diagnostic::cases_budget("m"),
                "E-CASES-BUDGET",
                Kind::CasesBudget,
            ),
        ];
        for (d, code, kind) in made {
            assert_eq!((d.severity, d.code, d.kind), (Severity::Error, code, kind));
            assert_eq!(d.message, "m");
        }
    }
}
