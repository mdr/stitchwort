//! Elaboration: turns surface syntax into complete core terms. It resolves
//! names, desugars (numbers, lists, `+`), fills in implicit arguments by
//! unification, and compiles pattern-matching equations into case trees.
//!
//! Every declaration it produces is then re-checked by the kernel
//! (`stitchwort-core`), so a bug here can cause a confusing error but can't
//! make the kernel accept something false.

/// An internal invariant of the elaborator (the queue's, the state's): a real
/// `assert!` in debug builds and under the `invariants` feature, which the
/// test tiers turn on although they build `--release`; compiled out of every
/// other build. Textually scoped, so it is defined before the modules.
macro_rules! invariant {
    ($($arg:tt)*) => {
        if cfg!(any(debug_assertions, feature = "invariants")) {
            assert!($($arg)*);
        }
    };
}

/// `invariant!` for `assert_eq!`.
macro_rules! invariant_eq {
    ($($arg:tt)*) => {
        if cfg!(any(debug_assertions, feature = "invariants")) {
            assert_eq!($($arg)*);
        }
    };
}

use stitchwort_core::ProofMark;
#[cfg(test)]
use stitchwort_test_alloc as _;

mod abstract_types;
mod arm_display;
mod array_copy;
mod arrow_bind;
mod assume;
pub use assume::Waits;
mod attributes;
mod auto;
mod autobind;
mod beta_members;
mod bind;
mod bound_names;
mod build;
mod builtin_docs;
pub use arrow_forall::keep_written_arrows;
pub use builtin_docs::is_builtin;
pub use module::declaration_being_checked;
pub mod cache;
mod calc;
mod call_grouping;
mod carry;
mod cases_followed;
mod chain;
mod check;
mod closed_arms;
pub mod closing;
mod congruence;
pub mod construct_needs;
pub mod consume;
mod container_recursion;
mod cost;
mod last_check;
mod leaf_types;
pub use congruence::std_congruence_failures;
pub use derive_index::made_with_a_type;
mod arms_after_stop;
mod arrow_forall;
#[cfg(test)]
mod body_reads_tests;
pub mod counterexample;
mod data_auto;
mod decide_match;
mod decided_form;
mod decreasing;
mod defaults;
mod denied;
mod denied_test;
mod derive;
mod derive_decide;
mod derive_ext;
mod derive_finite;
mod derive_index;
mod derive_induct;
mod derive_mark;
mod derive_ord;
mod derive_show;
mod doc_links;
mod dot;
mod effects;
mod equation_notes;
mod equations;
mod evaluated;
mod families;
mod field_value;
mod goals;
mod guess;
mod guessed_links;
mod hidden_copies;
mod hidden_use;
mod if_line;
mod import_hints;
mod induct_match;
mod interfaces;
mod kernel;
mod known_arms;
mod left_out;
mod let_facts;
mod library;
mod library_needs;
#[cfg(test)]
mod library_tests;
pub mod library_wait;
mod lift;
pub mod lint;
mod lint_arbitrary_fuel;
pub mod lint_comprehension;
mod lint_constant_pattern;
mod lint_fact_hints;
pub mod lint_guard_repeat;
pub mod lint_if_name;
mod lint_import_shadow;
mod lint_length_in_loop;
mod lint_let_else;
mod lint_match_some;
mod lint_redundant_brackets;
mod lint_shadow;
mod lint_spec_only;
mod lint_spec_shape;
mod lint_split;
mod lint_unused_ability;
mod lint_unused_import;
mod lint_unused_pattern;
mod literal_facts;
mod local;
mod logic;
mod lost_names;
pub mod main_abilities;
pub mod marks;
mod matching;
mod membership;
pub mod metrics;
mod missing;
mod module;
mod moved_loop;
mod moved_pure;
mod named;
mod nav;
mod nested_match;
mod new_types;
mod no_effect;
mod not_empty;
mod performs_memo;
mod proof_chain;
mod proof_time;
mod proof_word;
mod record_difference;
mod rewrite_then;
#[cfg(feature = "test-bypass")]
pub mod work_counts;
pub use dot::DUMMY as COMPLETION_DUMMY;
pub use nav::{NavIndex, NavRef, NavSymbol, NavTarget, ScopeName, method_part, std_source};
mod case_path;
mod cases;
mod cases_failed;
mod cases_says;
mod facts;
mod failed_part;
pub mod false_part;
mod further;
mod given_instances;
mod met;
mod numbers;
mod omega;
mod omega_search;
mod opaque;
mod partial;
mod passed_whole;
mod patlet;
mod pipe;
mod probe;
pub mod progress;
pub mod project;
mod queue;
mod quot;
mod reading;
mod reads;
mod records;
mod redundant;
mod reify;
mod rest_count;
pub mod retries;
mod rewind;
mod rewrite;
mod unfold_path;
mod walk;
mod written_call;
pub use nested_match::matches_at_end;
pub use rewrite::{Closer, ExpandedRule, Expansion, RuleSource, expand_call, expand_file};
pub use walk::{
    Piece as WalkPiece, WalkExpansion, expand_file as expand_walk_file,
    trace_line as walk_trace_line,
};
mod both_branches;
mod ring;
mod row_joins;
mod row_moves;
mod rows;
mod run_lets;
mod said_where;
mod saturate;
#[cfg(test)]
mod scan_tests;
mod scope;
mod seals;
pub mod search;
mod search_cap;
mod set_operators;
mod shared;
pub mod shown;
mod shown_apart;
mod signature_types;
mod silent;
mod size_measure;
mod spared_facts;
mod state;
mod statement_again;
mod subset;
mod term_util;
mod test_body;
pub mod timings;
pub mod trace;
pub use kernel::{
    Rejection, RejectionLocation, record_rejections as record_kernel_rejections,
    take_rejections as take_kernel_rejections,
};
pub use library::{
    ByWord, IndexCache, IndexError, LibraryIndex, core_files_named, use_index_cache,
};
pub use lost_names::lost_names;
pub mod std_dir;
pub use equations::{is_equation_name, is_function_induct, is_generated_name};
pub use goals::{ContextAt, EqDecider, GoalSnapshot, StepAt, StepForm};
pub use module::{UNPARSED_BODY, guard_lemma_names, with_syntax_errors};
pub use rewind::{FreshMark, Mark};
pub use scope::edit_distance;
pub use state::JournalStats;
pub use std_dir::{
    CORE_ORDER, STD_DIR_VAR, StdOrigin, StdText, build_tree, load_std_text, set_build_tree,
    std_mismatch_note, std_origin, std_text, use_std_bundle, use_std_dir,
};
mod method_cost;
mod tailrec;
mod time;
mod type_arguments;
mod unavoidable;
mod undo;
mod unify;
#[cfg(test)]
mod unify_conv_tests;
mod unrolled_literal;
mod unrun;
mod update_lemmas;

use crate::derive::Derivation;
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use num_bigint::BigUint;
use stitchwort_core::chars;
use stitchwort_core::native::{self, Native};
use stitchwort_core::partial::Primitive;
use stitchwort_core::pins;
use stitchwort_core::registry::{self, Builtin};
use stitchwort_core::term::{Branch, NumArm};
use stitchwort_core::value::{Apart, Head, Spine, eval, force, quote_short_proofs};
use stitchwort_core::{DataId, DefId, Ev, Icit, Kernel, Name, Sort, Term, Value, pretty};
use stitchwort_syntax::ast::{Decl, Expr, Pattern};
use stitchwort_syntax::{Diagnostic, Kind, Span, ast};

use check::{Ctx, check, check_type, infer};
use module::Phase;
use state::SettleOff;

/// The core's text this process uses: the files of `std/core/`, joined
/// (see [`std_dir`] for where it is read from).
pub fn prelude() -> &'static str {
    std_text().prelude
}

/// Each core file's path under `std/` and length, in order, for [`prelude`].
pub fn core_layout() -> &'static [(&'static str, usize)] {
    std_text().core_layout
}

/// The library files this process uses, `(path under std/, text)`, sorted
/// by path.
pub fn library_files() -> &'static [(&'static str, &'static str)] {
    std_text().library
}

/// The core's file that holds `offset` of [`prelude`]: its path (under
/// `std/`), where it starts in [`prelude`], and its index in
/// [`core_layout`].
pub fn core_file_at(offset: usize) -> (&'static str, usize, usize) {
    let mut start = 0;
    let layout = core_layout();
    for (i, (path, len)) in layout.iter().enumerate() {
        if offset < start + len || i + 1 == layout.len() {
            return (path, start, i);
        }
        start += len;
    }
    unreachable!("the core has files")
}

type Result<T> = std::result::Result<T, Diagnostic>;

/// The constructor name of the unit pattern `()` the compiler writes: the
/// prelude's `UnitValue`, by identity. Source can't spell it.
const UNIT_PATTERN: &str = "%unit";

/// The unit pattern `()` at `span`.
fn unit_pattern(span: Span) -> Pattern {
    Pattern::Ctor(
        ast::Name {
            text: UNIT_PATTERN.into(),
            span,
        },
        Vec::new(),
        span,
    )
}

/// A constructor pattern the compiler writes for a constructor it knows by
/// identity rather than by name (`Done`, `Plus.L`, an operation's
/// `Fail.%stop`, for `match reify`): `%ctor d c`. Source can't spell it.
pub(crate) fn internal_ctor_pattern(
    data: stitchwort_core::DataId,
    ctor: usize,
    args: Vec<Pattern>,
    span: Span,
) -> Pattern {
    let text = format!("%ctor {} {ctor}", data.0);
    Pattern::Ctor(ast::Name { text, span }, args, span)
}

/// The constructor an [`internal_ctor_pattern`] names.
fn internal_ctor(text: &str) -> Option<(stitchwort_core::DataId, usize)> {
    let (data, ctor) = text.strip_prefix("%ctor ")?.split_once(' ')?;
    Some((
        stitchwort_core::DataId(data.parse().ok()?),
        ctor.parse().ok()?,
    ))
}

/// Names with built-in meanings, which can't be redefined.
const RESERVED: &[&str] = &[
    "byComputing",
    "J",
    "Partial",
    "Quot",
    "Quot.mk",
    "Quot.lift",
    "Quot.ind",
    "Quot.sound",
];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Global {
    Def(DefId),
    Data(DataId),
    Ctor(DataId, usize),
    /// An ability, by its index in `Elaborator::abilities`.
    Ability(usize),
    /// Operation `i` of an ability.
    Op(usize, usize),
    /// Declared by this item of the module being elaborated, which hasn't
    /// been checked yet (`module::ModuleState::items`).
    Unchecked(usize),
    /// Declared by a declaration that failed before it was checked.
    Failed,
    /// Declared by a library file that isn't loaded yet: the name index's
    /// entry (`library.rs`). Resolution sees it like any declaration; what
    /// it names is only checked once the file loads. It is equal to itself
    /// alone, so two names of one file are told apart; but not to what the
    /// name is once the file has loaded, so what is kept over a load is
    /// looked up again.
    Pending(library::PendingAt, library::PendingKind),
}

/// An expression typed in, evaluated ([`Elaborator::evaluate_expr`]), as text.
pub struct Evaluated {
    pub value: String,
    pub ty: String,
    /// The first part of the value that couldn't be computed, if one couldn't:
    /// a cast along an equation that doesn't hold, say.
    pub uncomputed: Option<String>,
}

impl Evaluated {
    /// What is to be said of a value that isn't whole.
    pub fn note(&self) -> Option<String> {
        let part = self.uncomputed.as_ref()?;
        Some(format!(
            "this isn't a whole value: `{part}` can't be computed further"
        ))
    }
}

/// A `test "name" = expr` declaration, checked as a definition of type `Bool`.
/// What [`Elaborator::check_proof`] found.
pub enum Checked {
    /// It elaborated with no `?`, and the kernel accepted it.
    Closed,
    /// It elaborated, with these goals open: one diagnostic per `?`, each
    /// with its [`stitchwort_syntax::GoalData`].
    Goals(Vec<Diagnostic>),
}

pub struct TestDecl {
    /// A test of the core or of a library file: run by the library test
    /// target, never by a project's `stitchwort test`
    /// (docs/proposals/std-library.md §4.7).
    pub library: bool,
    pub name: String,
    /// The namespace of the module that declares it; empty if the module
    /// has none.
    pub namespace: String,
    pub def: DefId,
    pub span: Span,
    /// What a failure can say about the test's expression (D601): its
    /// comparison, or the part of an `&&` that is false.
    pub probe: Option<Probe>,
    /// For a test that uses a declaration with an open goal (`?`), the open
    /// goal's declaration: `stitchwort test` fails it, saying so (SW-2909).
    pub unfinished: Option<String>,
    /// For a test that uses a declaration of its module that hides an
    /// import, what `stitchwort test` says of it when the test fails
    /// (SW-6387).
    pub hidden_imports: Vec<String>,
}

/// The library function a test that may fail or give up is checked through.
pub(crate) const TEST_OUTCOME: &str = "Std.Fail.testOutcome";

/// `body` as a test that may fail or give up is checked, and as a failure's
/// explanation computes a side of its comparison (`probe.rs`):
/// `Std.Fail.testOutcome ((%test => body) : () -> {Std.Abort, Std.Fail} T)`,
/// with `Partial` in the row too if `partial`, and `T` the `result` type
/// (`Std.Bool` if `None`; `_` for a side, to be worked out). The row is
/// closed, so the body may perform only those (D4045); the parameter's name
/// can't be written, so it hides nothing the body uses.
pub(crate) fn test_outcome_call(body: &Expr, partial: bool, result: Option<Expr>) -> Expr {
    let span = body.span();
    let var = |text: &str| {
        Expr::Var(ast::Name {
            text: text.to_string(),
            span,
        })
    };
    let mut abilities = vec![var("Std.Abort"), var("Std.Fail")];
    if partial {
        abilities.push(var("Partial"));
    }
    let row = ast::Row {
        abilities,
        tail: None,
        span,
    };
    let result = result.unwrap_or_else(|| var("Std.Bool"));
    let ty = Expr::Arrow(
        Box::new(Expr::Unit(span)),
        Box::new(Expr::Effect(row, Box::new(result))),
    );
    let thunk = Expr::Lam(
        vec![ast::Name {
            text: "%test".to_string(),
            span,
        }],
        Box::new(body.clone()),
        span,
    );
    Expr::App(
        Box::new(var(TEST_OUTCOME)),
        Box::new(Expr::Ann(Box::new(thunk), Box::new(ty), span)),
    )
}

/// A test that couldn't be checked because it uses a declaration with an
/// error (D3523): it isn't a [`TestDecl`], having no definition, but
/// `stitchwort test` fails it, saying why, and runs the others.
#[derive(Clone, Debug)]
pub struct BrokenTest {
    pub name: String,
    /// The namespace of the module that declares it; empty if it has none.
    pub namespace: String,
    pub span: Span,
    /// The declaration it uses that has an error.
    pub uses: String,
    /// The declaration the error is in: `uses` itself, or something it uses.
    pub broken: String,
    /// Where the error is reported, if it has a place.
    pub error_at: Option<Span>,
    /// The error is in the test's own body, not in what it uses.
    pub own: bool,
}

impl BrokenTest {
    /// `Namespace.test "label"`, as [`FailedDecl::full_name`] has it.
    pub fn full_name(&self) -> String {
        match self.namespace.as_str() {
            "" => format!("test \"{}\"", self.name),
            namespace => format!("{namespace}.test \"{}\"", self.name),
        }
    }
}

/// A declaration that has an error, or can't be checked until one is fixed
/// (SW-2943): what `check`'s summary, `test` and `audit` report. Each
/// declaration of a failed component is listed, whether the error is its
/// own or its dependency's.
#[derive(Clone, Debug)]
pub struct FailedDecl {
    /// The namespace of the module that declares it; empty if it has none.
    pub namespace: String,
    /// As written; a test's is `test "label"`.
    pub name: String,
    pub theorem: bool,
    pub test: bool,
    /// The declaration the error is in, by its own name: this one if `own`.
    pub root: String,
    /// Where that error is reported, if it has a place.
    pub error_at: Option<Span>,
    /// What waits for `root` though nothing it uses leads there: this one,
    /// or one that it uses. `None` if what this one uses leads to `root`.
    pub held_back: Option<HeldBack>,
    /// The error is in this declaration, not in what it uses.
    pub own: bool,
    /// It is the core's or the library's.
    pub library: bool,
    /// A `check` left out its error because its namespace uses one with a
    /// syntax error (SW-3501), so the summary doesn't count it.
    pub hidden: bool,
    /// For an instance, the interface its written signature names (`Ord`
    /// for `Ord Colr`). An instance whose signature failed is never
    /// registered, so a search that needed it says so with this.
    pub instance_of: Option<String>,
    /// For the instance a mark asks for, the marked type's name: what the
    /// user wrote, which a message gives in place of `name`.
    pub shown: Option<String>,
}

/// A declaration that isn't checked only because it is checked together
/// with one that has an error, or that needs one with an error, and that it
/// isn't seen to use (`guessed_links.rs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeldBack {
    /// Its own name.
    pub name: String,
    /// The one it is checked together with.
    pub with: String,
}

impl FailedDecl {
    /// `Namespace.name` as its scope has it, whatever it is shown as.
    pub(crate) fn key(&self) -> String {
        match self.namespace.as_str() {
            "" => self.name.clone(),
            namespace => format!("{namespace}.{}", self.name),
        }
    }

    /// [`Self::held_back`], if it is this one, not one that it uses.
    pub fn held_itself(&self) -> Option<&HeldBack> {
        let name = self.shown.as_ref().unwrap_or(&self.name);
        self.held_back.as_ref().filter(|h| h.name == *name)
    }

    /// `Namespace.name`, the name audit and the summary give it.
    pub fn full_name(&self) -> String {
        let name = self.shown.as_ref().unwrap_or(&self.name);
        if self.namespace.is_empty() {
            name.to_string()
        } else {
            format!("{}.{name}", self.namespace)
        }
    }
}

/// The shape of a test's expression, for showing why it failed: through
/// `let`s and `&&`, down to the comparisons. Its terms are closed (the
/// `let`s around them are put back), and only run after the test has failed.
pub struct Probe {
    /// The expression it is.
    pub span: Span,
    /// Whether it holds, as a `Bool`: known for an operand of `&&`.
    pub truth: Option<Term>,
    /// Whether it is the whole of the test's expression, `let`s aside: a
    /// failure then needn't say where in the test it is.
    pub whole: bool,
    pub kind: ProbeKind,
}

pub enum ProbeKind {
    /// A comparison, with its two sides in the order the user wrote them
    /// (`a > b` is elaborated as `b < a`, but its left side is `a`).
    Compare {
        /// The operator as written: `==`, `!=`, `=`, `<`, `<=`, `>` or `>=`.
        op: &'static str,
        left: Term,
        right: Term,
    },
    /// `a && b`.
    And(Box<Probe>, Box<Probe>),
    /// A `match` whose arms end in comparisons (SW-3736): `term` is the
    /// test's term with each such arm answering, in place of its `Bool`,
    /// `Cons k (Cons left right)` of the `marker` data type (`List`): `k`
    /// numbers the arm in `arms`, with its operator and its comparison's
    /// span, and `left` and `right` are its sides. Any other arm still
    /// answers a `Bool`.
    Arms {
        term: Term,
        marker: stitchwort_core::DataId,
        arms: Vec<(&'static str, Span)>,
    },
    /// Anything else: nothing to look into.
    Other,
}

/// What elaborating a test records for its [`Probe`] (`probe.rs`): the
/// expressions to watch for, then the closed terms found for them.
#[derive(Default)]
pub(crate) struct SidesCapture {
    pub(crate) wanted: stitchwort_core::collections::HashSet<Span>,
    pub(crate) sides: stitchwort_core::collections::HashMap<Span, (&'static str, Term, Term)>,
    pub(crate) truths: stitchwort_core::collections::HashMap<Span, Term>,
    /// The right-hand sides of a `match`'s arms that are comparisons, which
    /// the probe looks for in the arms' own contexts (`probe::ArmShape`).
    pub(crate) arm_bodies: stitchwort_core::collections::HashSet<Span>,
    /// A comparison's sides as elaborated, still in the context of the
    /// arm (the variables its pattern binds are free in them).
    pub(crate) raw_sides: stitchwort_core::collections::HashMap<Span, (&'static str, Term, Term)>,
    pub(crate) arms: Vec<probe::ArmRaw>,
}

impl SidesCapture {
    pub(crate) fn is_empty(&self) -> bool {
        self.wanted.is_empty()
            && self.sides.is_empty()
            && self.truths.is_empty()
            && self.arm_bodies.is_empty()
    }
}

#[derive(Default)]
pub struct Elaborator {
    /// The declarations admitted, the evaluator's machine and its derived
    /// caches: no metavariables, which are the attempt's
    /// (`Attempt::store`). The evaluator reaches both through
    /// [`Elaborator::ev`].
    pub kernel: Kernel,
    /// Every declaration, by its full name (`scope.rs`).
    scope: scope::Scope,
    /// The inference state a failed attempt takes back (`state::Attempt`).
    pub(crate) attempt: state::Attempt,
    /// The scratch state of the declaration being elaborated, emptied
    /// after it (`state::Decl`).
    pub(crate) decl: state::Decl,
    /// The state of the unit being elaborated, set aside while a library
    /// file loads inside it (`state::Unit`).
    pub(crate) unit: state::Unit,
    /// Settings and test switches, fixed when the session is built
    /// (`state::Options`).
    pub options: state::Options,
    /// Project and cache bookkeeping, and statistics (`state::Session`).
    pub session: state::Session,
    /// Memo tables that can be emptied at any time (`state::Caches`).
    pub(crate) caches: state::Caches,
    /// What later units read of the declarations checked (`state::Tables`).
    pub(crate) tables: state::Tables,
    /// The open goals, `?`, of the declaration being checked (`goals.rs`).
    pub(crate) goals: RefCell<goals::Goals>,
    /// What the editor and `search` read back: navigation, the goals
    /// shown, the counterexample logs (`state::Presentation`).
    pub present: state::Presentation,
    /// Warnings the library's own files reported while loading, which
    /// programs don't see: kept for tests that check the library itself.
    pub library_warnings: Vec<Diagnostic>,
}

/// The elaborator's hints for the printer (globals-split.md §3.5): its
/// placeholders and labels (in the meta store), the helpers' defaults and
/// updates (in its tables), and the failed-mention flag (in `Decl`).
impl stitchwort_core::Shown for Elaborator {
    fn placeholder(&self, m: usize) -> Option<stitchwort_core::globals::PlaceholderSyntax> {
        self.attempt.store.mirrors.syntax(m)
    }

    fn unknown(&self, m: usize, names: &[Name], args: &[&Term]) -> Option<String> {
        if lift::is_match_draft(self, m) {
            return Some(lift::DRAFT_SHOWN.into());
        }
        self.note_unknown_printed();
        if let Some(made) = self.attempt.store.meta_instance(m) {
            // Printed under fewer or other variables than it was made with,
            // its type is about what it is applied to there.
            return Some(pretty::value_from(
                &self.ev(),
                names,
                &made.ty,
                made.level,
                &made.scope,
                args,
            ));
        }
        Some(
            self.attempt
                .store
                .meta_param_label(m)
                .unwrap_or_else(|| "_".into()),
        )
    }

    fn unknown_context(&self, m: usize) -> Option<usize> {
        self.attempt.store.meta_context(m)
    }

    fn has_print_labels(&self) -> bool {
        !self.attempt.store.print_labels.borrow().is_empty()
    }

    fn print_label(
        &self,
        found: &mut dyn FnMut(&stitchwort_core::globals::PrintLabel) -> bool,
    ) -> Option<(
        stitchwort_core::Name,
        usize,
        Option<Rc<stitchwort_core::globals::CallDefaults>>,
        bool,
    )> {
        let labels = self.attempt.store.print_labels.borrow();
        let label = labels.iter().find(|l| found(l))?;
        self.note_local_shown(&label.name);
        Some((
            label.name.clone(),
            label.levels.len(),
            label.defaults.clone(),
            label.method,
        ))
    }

    fn update_shown(&self, id: DefId) -> Option<Rc<stitchwort_core::globals::UpdateShown>> {
        self.tables.update_shown.get(&id).cloned()
    }

    fn match_columns(&self, id: DefId) -> Option<Rc<[usize]>> {
        let recorded = self.tables.match_columns.get(&id)?;
        Some(recorded.cols.as_slice().into())
    }

    fn note_match_shown(&self, id: DefId, text: &str) {
        let mut shown = self.decl.matches_shown.borrow_mut();
        if !shown.iter().any(|(t, i)| *i == id && t == text) {
            shown.push((text.to_string(), id));
        }
    }

    fn param_defaults(&self, id: DefId) -> Option<Rc<stitchwort_core::globals::ParamDefaults>> {
        self.tables.param_defaults.get(&id).cloned()
    }

    fn wants_failed_mention(&self) -> bool {
        !self.decl.failed_mentioned.get()
    }

    fn note_meta_shown(&self, m: usize) {
        Elaborator::note_meta_shown(self, m);
    }

    fn note_failed_mentioned(&self, def: DefId) {
        self.decl.failed_mentioned.set(true);
        // The declaration waits for it, if that is all that is wrong.
        crate::module::note_failed_used(self.kernel.def(def).name());
    }

    /// A definition that relies on an open goal and computes, so a term
    /// that calls it may be stuck on the goal's assumption
    /// (docs/proposals/using-unfinished-proofs.md §4, "Blocked users"). A
    /// theorem is a proof, which nothing computes with.
    fn waits_on_goal(&self, id: DefId) -> bool {
        !self.kernel.def(id).theorem() && self.relies_on_goal(id)
    }

    /// Always: each message may show a term stuck on goals the others
    /// don't, and the declaration waits for all of them.
    fn wants_stuck_mention(&self) -> bool {
        true
    }

    fn note_stuck_on_goal(&self, goals: &[DefId]) {
        let mut stuck = self.decl.stuck_on_goal.borrow_mut();
        stuck.extend_from_slice(goals);
        stuck.sort_by_key(|id| id.0);
        stuck.dedup();
    }
}

/// How many times the match compiler has asked which constructor a pattern
/// matches (`Elaborator::pattern_ctor`), in this process: for the test that
/// a match of n arms asks about n times, not n².
pub static CTOR_PATTERNS_RESOLVED: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

/// A pattern that matches a constructor.
struct CtorPattern<'a> {
    data: DataId,
    ctor: usize,
    args: Vec<Pat<'a>>,
    span: Span,
}

/// A pattern during compilation: one from the source, or one made by the
/// compiler (a wildcard for a field, or `n - 1` inside a number pattern `n`).
type Pat<'a> = Cow<'a, Pattern>;

/// An arm's or equation's patterns as a row's: a `()` on its own is the
/// unit pattern when the arm has a right side (`| () => e`), and absurd
/// when it has none (`| Rock, ()`). Equations and `match` alternatives
/// both come through here, so the two forms mean the same.
fn row_patterns(patterns: &[Pattern], has_rhs: bool) -> Vec<Pat<'_>> {
    (patterns.iter())
        .map(|p| match p {
            Pattern::Absurd(span) if has_rhs => Cow::Owned(unit_pattern(*span)),
            p => Cow::Borrowed(p),
        })
        .collect()
}

/// The variable a pattern binds, if it's a variable from the source.
fn pattern_var<'a>(pattern: &Pat<'a>) -> Option<&'a ast::Name> {
    match pattern {
        Cow::Borrowed(Pattern::Var(x)) => Some(x),
        _ => None,
    }
}

/// Whether `rest`, after a prefix's start on a `Text`, is a pattern of a
/// `Text` that its characters can stand for: a variable (the text of
/// them), `_`, a text, or alternatives of those.
fn rest_of_text(rest: &Pattern) -> bool {
    match rest {
        Pattern::Var(_) | Pattern::Wildcard(_) | Pattern::Text(..) => true,
        Pattern::Prefix { .. } => rest.prefix_start().is_some_and(|(_, p)| rest_of_text(p)),
        Pattern::Or(alternatives, _) => alternatives.iter().all(rest_of_text),
        _ => false,
    }
}

/// The name a [`Pattern::TextRest`] binds to the text of the characters it
/// matches.
fn pattern_text_rest<'a>(pattern: &Pat<'a>) -> Option<&'a ast::Name> {
    match pattern {
        Cow::Borrowed(Pattern::TextRest(x)) => Some(x),
        _ => None,
    }
}

/// The variables the patterns bind, left to right as written.
pub(crate) fn written_names(patterns: &[Pattern]) -> Vec<&str> {
    fn walk<'a>(pattern: &'a Pattern, out: &mut Vec<&'a str>) {
        match pattern {
            Pattern::Var(x) | Pattern::TextRest(x) => out.push(&x.text),
            Pattern::Prefix { rest, .. } => walk(rest, out),
            Pattern::Ctor(_, args, _) => args.iter().for_each(|p| walk(p, out)),
            Pattern::Tuple(a, b, _) | Pattern::Cons(a, b, _) => {
                walk(a, out);
                walk(b, out);
            }
            Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
                fields.iter().for_each(|(_, p)| walk(p, out))
            }
            Pattern::Named(_, p, _) => walk(p, out),
            Pattern::Or(alternatives, _) => alternatives.iter().for_each(|p| walk(p, out)),
            Pattern::Wildcard(_)
            | Pattern::Absurd(_)
            | Pattern::Num(..)
            | Pattern::NegNum(..)
            | Pattern::Char(..)
            | Pattern::Text(..)
            | Pattern::Nil(_) => {}
        }
    }
    let mut out = Vec::new();
    patterns.iter().for_each(|p| walk(p, &mut out));
    out
}

/// The rows with their or-patterns expanded: a row with `p | q` in a column
/// is a row with `p` there, then one with `q`, each spanning its
/// alternative, with the same right-hand side. An or-pattern inside a
/// constructor's argument is expanded when the split brings it to a column.
fn expand_or_patterns<'a>(rows: &[Row<'a>]) -> Vec<Row<'a>> {
    let mut expanded = Vec::new();
    let mut pending: Vec<Row<'a>> = rows.iter().rev().cloned().collect();
    while let Some(row) = pending.pop() {
        let Some(j) = row.pats.iter().position(|p| matches!(**p, Pattern::Or(..))) else {
            expanded.push(row);
            continue;
        };
        let alternatives: Vec<Pat<'a>> = match &row.pats[j] {
            Cow::Borrowed(Pattern::Or(alternatives, _)) => {
                alternatives.iter().map(Cow::Borrowed).collect()
            }
            Cow::Owned(Pattern::Or(alternatives, _)) => {
                alternatives.iter().cloned().map(Cow::Owned).collect()
            }
            _ => unreachable!("an or-pattern"),
        };
        for alternative in alternatives.into_iter().rev() {
            let mut one = row.clone();
            one.span = alternative.span();
            one.alternatives.push(alternative.clone());
            one.pats[j] = alternative;
            pending.push(one);
        }
    }
    expanded
}

/// The first absurd node of `tree`: the column's level and the pattern's span.
fn first_absurd(tree: &Tree) -> Option<(usize, Span)> {
    match tree {
        Tree::Absurd { level, span } => Some((*level, *span)),
        Tree::Guard {
            leaf, otherwise, ..
        } => first_absurd(leaf).or_else(|| first_absurd(otherwise)),
        Tree::Case { branches, .. } => branches.iter().find_map(|(_, t)| first_absurd(t)),
        Tree::NumCase { arms, default, .. } => arms
            .iter()
            .find_map(|(_, t)| first_absurd(t))
            .or_else(|| first_absurd(default)),
        Tree::FinNumbers { numbers, .. } => numbers.subtrees().find_map(first_absurd),
        Tree::Leaf { .. } | Tree::Missing { .. } => None,
    }
}

/// Whether `tree` has no `case`: only leaves, guards and missing cases,
/// which can stand in the `else` of a guard.
fn is_flat(tree: &Tree) -> bool {
    match tree {
        Tree::Leaf { .. } | Tree::Missing { .. } => true,
        Tree::Guard {
            leaf, otherwise, ..
        } => is_flat(leaf) && is_flat(otherwise),
        Tree::Absurd { .. }
        | Tree::Case { .. }
        | Tree::NumCase { .. }
        | Tree::FinNumbers { .. } => false,
    }
}

/// How many guarded rows' `else` trees one `match` may make. A guard keeps
/// the rows below it where they would have been dropped, so guarded rows that
/// split different columns copy them exponentially. Linear shapes (a dozen
/// guarded catch-alls above a few dozen character arms) make hundreds; the
/// exponential case doubles per guarded row (measured: nine guarded rows on
/// different columns pass, ten fail).
const MAX_GUARD_NODES: usize = 4096;

/// One equation during pattern-match compilation: the patterns still to be
/// matched, and the pattern variables already bound (to de Bruijn levels).
#[derive(Clone)]
struct Row<'a> {
    pats: Vec<Pat<'a>>,
    aliases: Vec<(&'a str, usize)>,
    /// The variables a text prefix pattern binds to the rest of a `Text`
    /// (`"--" ++ rest`): each name with the level of the characters it is
    /// the text of, bound as `let rest := MkText r` in the arm
    /// (docs/proposals/text-patterns.md §4.2).
    texts: Vec<(&'a str, usize)>,
    /// The variables the equation's patterns bind, in the order written.
    written: Vec<&'a str>,
    /// Where each variable in `aliases` is written, with its level: only
    /// while navigation is on, for the types hover shows at binders
    /// the arm doesn't use.
    binders: Vec<(usize, Span)>,
    /// `None` for an equation with an absurd pattern `()`.
    rhs: Option<&'a Expr>,
    span: Span,
    /// The or-pattern alternatives the row was expanded to, outermost
    /// first.
    alternatives: Vec<Pat<'a>>,
    /// `if c` after the arm's patterns: the arm applies only when it holds,
    /// and otherwise the rows below it are tried.
    guard: Option<&'a ast::Guard>,
    /// The levels of the variables the compiler split (or compared with
    /// numbers) while this row was still in the running, and whose pattern
    /// in this row was a variable or `_`: the splits the arm's own patterns
    /// didn't need. A goal at the arm undoes them (`arm_display.rs`).
    unsplit: Vec<usize>,
}

/// A compiled pattern match, before its right-hand sides are checked.
#[derive(Clone)]
enum Tree<'a> {
    Leaf {
        aliases: Vec<(&'a str, usize)>,
        /// [`Row::texts`], for the row that chose the arm.
        texts: Vec<(&'a str, usize)>,
        /// The variables the arm binds, in the order written.
        written: Vec<&'a str>,
        /// [`Row::binders`], for the row that chose the arm.
        binders: Vec<(usize, Span)>,
        rhs: Option<&'a Expr>,
        span: Span,
        /// The or-pattern alternatives that chose the arm, outermost first.
        alternatives: Vec<Pat<'a>>,
        /// The spans of the rows after the arm's that could match here too:
        /// without the arm, one of them would take the case, so
        /// `W-UNREACHABLE` can promise the arm can be deleted only along
        /// with all of them.
        later: Vec<Span>,
        /// [`Row::unsplit`], for the row that chose the arm.
        unsplit: Vec<usize>,
        /// How many leaves of the whole tree take this arm: how many times
        /// its right-hand side is checked.
        cases: usize,
        /// What the arm is known not to be, from the literal arms above it.
        facts: Rc<[arm_display::ArmFact]>,
    },
    /// The first row matched whatever is left, under a condition: `leaf` if
    /// it holds, otherwise `otherwise`, the rows after it. Checked as the
    /// `if` it is, so `otherwise` is compiled one variable deeper than
    /// `leaf`: both branches of an `if` bind one (docs/proposals/pattern-guards.md §3).
    Guard {
        guard: &'a ast::Guard,
        leaf: Box<Tree<'a>>,
        otherwise: Box<Tree<'a>>,
    },
    /// The variable at `level` has a type with no values.
    Absurd { level: usize, span: Span },
    /// No arm matches this constructor of an indexed family: right if it
    /// can't be here, or if one of the variables at `columns` has a type
    /// with no possible constructor (docs/proposals/indexed-families.md §7.3).
    Missing {
        columns: Vec<usize>,
        span: Span,
        /// The case, as an arm's patterns (`missing.rs`).
        arm: missing::Arm,
    },
    Case {
        /// The level of the variable being matched.
        level: usize,
        data: DataId,
        /// The number of variables in scope: the constructor's fields are
        /// bound at the levels from here.
        depth: usize,
        /// Each branch's bound names: `None` where the pattern left a `_`,
        /// filled from the constructor actually split (`check_tree` knows it
        /// once the column's type is known; a tuple read as a pair first may
        /// turn out to be `∧` or `∃`).
        branches: Vec<(Vec<Option<Name>>, Tree<'a>)>,
        span: Span,
        /// The pattern that split the variable: where a fact it can't take
        /// apart is reported.
        pattern: Span,
        /// Split by a tuple pattern whose column's type wasn't yet known to
        /// be a proof, so `data` is `Pair`: `check_tree` reads it as `∧` or
        /// `∃` (or a test fact's reading) if the type turns out to be one
        /// (docs/proposals/proof-tuples.md §4.2). The three each have one
        /// constructor of two fields, so the tree's shape is the same.
        tuple: bool,
    },
    /// The variable at `level` is a `Nat`, compared with numbers in
    /// increasing order (docs/proposals/number-patterns.md).
    NumCase {
        level: usize,
        arms: Vec<(BigUint, Tree<'a>)>,
        default: Box<Tree<'a>>,
        span: Span,
    },
    /// The `Fin` number patterns of a column, from the `at`th `FSucc` of the
    /// value matched down: the case on the value there, built when it is
    /// checked (`FinNumbers::case`).
    FinNumbers {
        numbers: Rc<FinNumbers<'a>>,
        at: usize,
    },
}

/// A column of `Fin` number patterns (with variables and `_`), compiled as
/// numbers, so that the tree has a subtree per number written, not per
/// `FSucc` below it. The kernel still matches a `Fin` one `FSucc` at a
/// time: number k is `FSucc` k times around `FZero`, a chain of cases whose
/// i-th `FZero` branch is the arm for i (or `zero`) and whose last `FSucc`
/// branch is `rest`. Each link is made from these when it is checked, so a
/// chain is only as long as checking gets: it stops at the first number no
/// arm matches. The subtrees are compiled as if their link's fields were
/// bound at `depth`; the i-th link binds them `i` `FSucc`s further down,
/// and `case` shifts them there (docs/proposals/fin-literals.md).
#[derive(Clone)]
struct FinNumbers<'a> {
    /// The level of the value matched.
    level: usize,
    depth: usize,
    fin: DataId,
    /// `FZero` and `FSucc` among `Fin`'s constructors, and their fields.
    zero_ctor: usize,
    succ_ctor: usize,
    zero_fields: Vec<Name>,
    succ_fields: Vec<Name>,
    /// For each number written, the rows with it or a variable there.
    arms: BTreeMap<BigUint, Tree<'a>>,
    /// The rows with a variable, at a number below the largest that no arm
    /// has; `None` if there is no such number, or no such row.
    zero: Option<Tree<'a>>,
    /// The rows with a variable, at the numbers above the largest.
    rest: Option<Tree<'a>>,
    /// The columns of an `FZero` and an `FSucc` branch, for one no row
    /// reaches.
    zero_columns: Vec<usize>,
    succ_columns: Vec<usize>,
    span: Span,
    /// The span of the largest number's pattern.
    largest_span: Span,
}

impl<'a> Tree<'a> {
    /// The tree with each level from `from` up `by` further on.
    fn shifted(&self, from: usize, by: usize) -> Tree<'a> {
        if by == 0 {
            return self.clone();
        }
        self.moved(&|level: usize| if level >= from { level + by } else { level })
    }

    /// Where the right-hand sides of the arms of a tree with no splits are
    /// written: a guarded arm's, or those of the arms below it.
    fn written_arms(&self) -> Vec<Span> {
        let mut arms = Vec::new();
        let mut tree = self;
        loop {
            let (arm, below) = match tree {
                Tree::Guard {
                    leaf, otherwise, ..
                } => (&**leaf, Some(&**otherwise)),
                _ => (tree, None),
            };
            if let Tree::Leaf { rhs: Some(rhs), .. } = arm {
                arms.push(rhs.span());
            }
            match below {
                Some(below) => tree = below,
                None => return arms,
            }
        }
    }

    /// The levels below `below` that the tree splits, or may split to show
    /// a case impossible, added to `out`.
    fn split_levels(&self, below: usize, out: &mut Vec<usize>) {
        let mut add = |level: usize| {
            if level < below && !out.contains(&level) {
                out.push(level);
            }
        };
        match self {
            Tree::Leaf { .. } => {}
            Tree::Guard {
                leaf, otherwise, ..
            } => {
                leaf.split_levels(below, out);
                otherwise.split_levels(below, out);
            }
            Tree::Absurd { level, .. } => add(*level),
            Tree::Missing { columns, .. } => columns.iter().for_each(|&c| add(c)),
            Tree::Case {
                level, branches, ..
            } => {
                add(*level);
                for (_, t) in branches {
                    t.split_levels(below, out);
                }
            }
            Tree::NumCase {
                level,
                arms,
                default,
                ..
            } => {
                add(*level);
                for (_, t) in arms {
                    t.split_levels(below, out);
                }
                default.split_levels(below, out);
            }
            Tree::FinNumbers { numbers, .. } => {
                add(numbers.level);
                for t in numbers.subtrees() {
                    t.split_levels(below, out);
                }
            }
        }
    }

    /// The tree with each level `l` at `at(l)` instead. A split's fields
    /// are bound from its `depth` up, so `at` must keep them in order and
    /// above every level it sends anything else to. The one map that
    /// doesn't keep levels in order, `check_guard`'s onto a refinement's
    /// copies, is only used on the flat trees of a guard's arms ([`is_flat`]),
    /// which bind no fields.
    fn moved(&self, at: &dyn Fn(usize) -> usize) -> Tree<'a> {
        match self {
            Tree::Leaf {
                aliases,
                texts,
                written,
                binders,
                rhs,
                span,
                alternatives,
                later,
                unsplit,
                cases,
                facts,
            } => Tree::Leaf {
                aliases: aliases.iter().map(|&(x, level)| (x, at(level))).collect(),
                texts: texts.iter().map(|&(x, level)| (x, at(level))).collect(),
                written: written.clone(),
                binders: binders.iter().map(|&(level, s)| (at(level), s)).collect(),
                rhs: *rhs,
                span: *span,
                alternatives: alternatives.clone(),
                later: later.clone(),
                unsplit: unsplit.iter().map(|&level| at(level)).collect(),
                cases: *cases,
                facts: facts
                    .iter()
                    .map(|f| arm_display::ArmFact {
                        level: at(f.level),
                        literal: f.literal.clone(),
                    })
                    .collect(),
            },
            Tree::Guard {
                guard,
                leaf,
                otherwise,
            } => Tree::Guard {
                guard,
                leaf: Box::new(leaf.moved(at)),
                otherwise: Box::new(otherwise.moved(at)),
            },
            Tree::Absurd { level, span } => Tree::Absurd {
                level: at(*level),
                span: *span,
            },
            Tree::Missing { columns, span, arm } => Tree::Missing {
                columns: columns.iter().map(|&c| at(c)).collect(),
                span: *span,
                arm: arm.clone(),
            },
            Tree::Case {
                level,
                data,
                depth,
                branches,
                span,
                pattern,
                tuple,
            } => Tree::Case {
                level: at(*level),
                data: *data,
                depth: at(*depth),
                branches: (branches.iter())
                    .map(|(names, t)| (names.clone(), t.moved(at)))
                    .collect(),
                span: *span,
                pattern: *pattern,
                tuple: *tuple,
            },
            Tree::NumCase {
                level,
                arms,
                default,
                span,
            } => Tree::NumCase {
                level: at(*level),
                arms: (arms.iter())
                    .map(|(n, t)| (n.clone(), t.moved(at)))
                    .collect(),
                default: Box::new(default.moved(at)),
                span: *span,
            },
            Tree::FinNumbers { numbers, at: link } => Tree::FinNumbers {
                numbers: Rc::new(numbers.moved(at)),
                at: *link,
            },
        }
    }
}

impl<'a> FinNumbers<'a> {
    /// The subtrees links are made of.
    fn subtrees(&self) -> impl Iterator<Item = &Tree<'a>> {
        self.arms.values().chain(&self.zero).chain(&self.rest)
    }

    fn subtrees_mut(&mut self) -> impl Iterator<Item = &mut Tree<'a>> {
        self.arms
            .values_mut()
            .chain(self.zero.as_mut())
            .chain(self.rest.as_mut())
    }

    /// The subtrees, each with how many links of the chain are made of it:
    /// the `zero` subtree serves every number below the largest that no arm
    /// has.
    fn weighted_subtrees(&self) -> impl Iterator<Item = (&Tree<'a>, usize)> {
        let largest = self.arms.keys().next_back().expect("a number pattern");
        let below = self.arms.keys().filter(|k| *k < largest).count();
        let gaps = usize::try_from(largest)
            .unwrap_or(usize::MAX)
            .saturating_sub(below);
        (self.arms.values().map(|t| (t, 1)))
            .chain(self.zero.iter().map(move |t| (t, gaps)))
            .chain(self.rest.iter().map(|t| (t, 1)))
    }

    fn moved(&self, at: &dyn Fn(usize) -> usize) -> FinNumbers<'a> {
        let tree = |t: &Tree<'a>| t.moved(at);
        FinNumbers {
            level: at(self.level),
            depth: at(self.depth),
            arms: (self.arms.iter())
                .map(|(n, t)| (n.clone(), tree(t)))
                .collect(),
            zero: self.zero.as_ref().map(tree),
            rest: self.rest.as_ref().map(tree),
            zero_columns: self.zero_columns.iter().map(|&c| at(c)).collect(),
            succ_columns: self.succ_columns.iter().map(|&c| at(c)).collect(),
            zero_fields: self.zero_fields.clone(),
            succ_fields: self.succ_fields.clone(),
            ..*self
        }
    }

    /// The `at`th link of the chain: the case on the value `at` `FSucc`s
    /// down from the one matched, which is the last field of the `FSucc`
    /// above it.
    fn case(self: &Rc<Self>, at: usize) -> Result<Tree<'a>> {
        let largest = self.arms.keys().next_back().expect("a number pattern");
        if at > MAX_FIN_PATTERN {
            return Err(fin_too_large(largest, self.largest_span));
        }
        let by = at * self.succ_fields.len();
        let level = if at == 0 {
            self.level
        } else {
            self.depth + by - 1
        };
        let shift = |t: &Tree<'a>| t.shifted(self.depth, by);
        let missing = |columns: &[usize]| Tree::Missing {
            columns: (columns.iter())
                .map(|&c| if c >= self.depth { c + by } else { c })
                .collect(),
            span: self.span,
            arm: missing::Arm::default(),
        };
        let number = BigUint::from(at);
        let zero = match (self.arms.get(&number), &self.zero) {
            (Some(arm), _) | (None, Some(arm)) => shift(arm),
            (None, None) => missing(&self.zero_columns),
        };
        let succ = if number < *largest {
            Tree::FinNumbers {
                numbers: Rc::clone(self),
                at: at + 1,
            }
        } else {
            match &self.rest {
                Some(rest) => shift(rest),
                None => missing(&self.succ_columns),
            }
        };
        let mut branches = vec![
            (self.zero_fields.iter().cloned().map(Some).collect(), zero),
            (self.succ_fields.iter().cloned().map(Some).collect(), succ),
        ];
        if self.zero_ctor > self.succ_ctor {
            branches.swap(0, 1);
        }
        Ok(Tree::Case {
            level,
            data: self.fin,
            depth: self.depth + by,
            branches,
            span: self.span,
            pattern: self.largest_span,
            tuple: false,
        })
    }
}

/// How many `FSucc`s down a `Fin` number pattern may be matched: one case
/// per `FSucc`, each refining the context, makes a large number take time
/// and memory that grow faster than it does. 256 keeps a full `Fin 256`
/// table (about 20 s); twice that takes minutes (SW-2467).
const MAX_FIN_PATTERN: usize = 256;

/// What a pattern column's type is, as far as number patterns go.
#[derive(Clone, Copy, PartialEq, Eq)]
enum NumberKind {
    Nat,
    Int,
    /// The library's `Fin n`: a number pattern is `FZero` or `FSucc`
    /// (docs/proposals/fin-literals.md).
    Fin,
    /// The core's `Byte`: a number pattern is the record pattern `{ value =
    /// k, small = _ }` ([`Elaborator::byte_pattern`]).
    Byte,
    /// Some other type, or not known.
    Other,
}

/// Makes each case of `tree` left out among parts of the text patterns at
/// `texts` (and no others) the case of the texts they don't list, which
/// `words` describes (what follows `no arm matches `); `what` is one of
/// them (`"text"`).
fn mark_text_gaps(tree: &mut Tree, texts: &[Span], words: &str, what: &'static str, level: usize) {
    match tree {
        Tree::Leaf { .. } | Tree::Absurd { .. } => {}
        Tree::Guard { otherwise, .. } => mark_text_gaps(otherwise, texts, words, what, level),
        Tree::Missing { arm, .. } => {
            if !arm.text_gap.is_empty() && arm.text_gap.iter().all(|at| texts.contains(at)) {
                *arm = missing::Arm::other_texts(words.to_string(), what, level);
            }
        }
        Tree::Case { branches, .. } => {
            for (_, branch) in branches {
                mark_text_gaps(branch, texts, words, what, level);
            }
        }
        Tree::NumCase { arms, default, .. } => {
            for (_, arm) in arms {
                mark_text_gaps(arm, texts, words, what, level);
            }
            mark_text_gaps(default, texts, words, what, level);
        }
        Tree::FinNumbers { numbers, .. } => {
            for sub in Rc::make_mut(numbers).subtrees_mut() {
                mark_text_gaps(sub, texts, words, what, level);
            }
        }
    }
}

/// What a text pattern is on a column's type ([`Elaborator::text_kind`]).
enum TextKind {
    /// `MkText` of the characters.
    Text,
    /// The list of the characters, on a `List Char`.
    Chars,
    /// Neither: the type, as a message names it.
    Other(String),
}

pub(crate) use stitchwort_syntax::{a_type, article};

/// The error for a negative number pattern where a `Nat` is matched.
fn negative_nat(span: Span) -> Diagnostic {
    Diagnostic::error("E-TYPE-MISMATCH", "a `Nat` can't be negative")
        .with_label(span, "this is negative, but it matches a `Nat`")
        .with_generic_note("use an `Int` for numbers that can be negative")
}

/// The error for the number pattern `k` on a `Fin`, above `MAX_FIN_PATTERN`.
fn fin_too_large(k: &BigUint, span: Span) -> Diagnostic {
    error(
        "E-MATCH-SIZE",
        span,
        format!(
            "this number is too large to match a `Fin`: that takes a case for each number up \
             to it, and the limit is {MAX_FIN_PATTERN}"
        ),
    )
    .with_note(format!(
        "compare the number instead, with a variable and a condition: \
         `| i if i.toNat == {k} => …`"
    ))
}

/// The error for a negative number pattern where a `Fin` is matched.
fn fin_negative(span: Span) -> Diagnostic {
    error("E-FIN-LITERAL", span, "a `Fin` can't be negative")
        .with_note("a `Fin n` is a number from 0 up to n - 1")
}

/// Lists numbers for an error: all of up to five, or the first five and `…`.
/// `count` is how many `keys` yields.
/// A character as written inside single quotes in source.
fn escape_char(c: char) -> String {
    match c {
        '\n' => "\\n".into(),
        '\t' => "\\t".into(),
        '\r' => "\\r".into(),
        '\\' => "\\\\".into(),
        '\'' => "\\'".into(),
        c if c.is_ascii_graphic() || c == ' ' || c.is_alphanumeric() => c.to_string(),
        c => format!("\\u{{{:X}}}", u32::from(c)),
    }
}

/// A text as a literal in source: `"def"`, escapes and all.
pub(crate) fn quoted_text(text: &str) -> String {
    let mut out = String::from('"');
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' => out.push_str("\\\""),
            '\'' => out.push('\''),
            '$' if chars.peek() == Some(&'{') => out.push_str("\\$"),
            c => out.push_str(&escape_char(c)),
        }
    }
    out.push('"');
    out
}

/// Lists numbers for an error: all of up to five, or the first five and `…`.
/// `count` is how many `keys` yields.
pub(crate) fn list_numbers(keys: impl Iterator<Item = String>, count: usize) -> String {
    let mut shown: Vec<String> = keys.take(5).collect();
    match (count, shown.pop()) {
        (n, Some(last)) if n <= 5 && !shown.is_empty() => {
            format!("{} and {last}", shown.join(", "))
        }
        (n, Some(last)) if n <= 5 => last,
        (_, last) => format!("{}, {}, …", shown.join(", "), last.unwrap_or_default()),
    }
}

fn error(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
    let message = message.into();
    Diagnostic::error(code, message.clone()).with_label(span, message)
}

/// An `E-DUPLICATE` at `span`, with `earlier` labelling the first declaration
/// and `note` a note added after it.
fn duplicate(
    span: Span,
    message: impl Into<String>,
    earlier: Option<(Span, &'static str)>,
    note: Option<String>,
) -> Diagnostic {
    let d = error("E-DUPLICATE", span, message);
    let d = match earlier {
        Some((at, label)) => d.with_label(at, label),
        None => d,
    };
    match note {
        Some(note) => d.with_note(note),
        None => d,
    }
}

fn name(n: &ast::Name) -> Name {
    n.text.as_str().into()
}

/// The nodes a value may grow to while a proof being tried is checked.
const TRIED_PROOF_SIZE: u64 = 200_000;

impl stitchwort_core::budget::HasBudget for Elaborator {
    fn budget(&self) -> &stitchwort_core::budget::Budget {
        &self.kernel.machine.budget
    }

    fn operation_limits(&self) -> stitchwort_core::budget::Limits {
        self.options.limits
    }
}

/// What an expression typed in is for ([`Elaborator::infer_expr`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum ExprUse {
    /// Evaluated (`eval`, the REPL): nothing unfinished, except what relies
    /// only on `?`s standing for data.
    Evaluate,
    /// The call of a `main` to run or build: what relies on any `?` too.
    Run,
    /// Only its type is shown.
    TypeOnly,
}

/// A built-in whose run body differs from its definition: the kernel checks
/// a structural definition, and the runtimes run the loop form instead, so a
/// long list doesn't run out of stack. A third such built-in is one row.
/// Setting the body up ([`Elaborator::run_loop_body`]) and checking a
/// replayed entry's ([`Elaborator::run_loop_body_is_ours`]) both read it.
struct RunLoop {
    /// The built-in that runs as its loop form, a core or library one.
    builtin: Builtin,
    /// The loop form: applied to every parameter of `builtin`, then to
    /// `extra_nats`.
    loop_form: Builtin,
    /// Natural-number arguments after the parameters (an accumulator's start).
    extra_nats: &'static [u32],
}

/// The built-ins with a loop-form run body. The lemmas proving each equal to
/// its definition are std's (not read by the elaborator).
const RUN_LOOPS: &[RunLoop] = &[
    // `List.lengthOnto xs 0`; `List.lengthOntoEq`.
    RunLoop {
        builtin: Builtin::ListLength,
        loop_form: Builtin::ListLengthOnto,
        extra_nats: &[0],
    },
    // A left fold over the reversed list; `List.foldRightLoopEq`. The
    // definition itself stays structural, so proofs compute through its cons
    // case.
    RunLoop {
        builtin: Builtin::ListFoldRight,
        loop_form: Builtin::ListFoldRightLoop,
        extra_nats: &[],
    },
];

/// A generated definition ([`Elaborator::definitions_of`]).
struct Generated<'a> {
    /// The module item it is generated for, in whose file its names are
    /// looked up, where that may not be the one being checked.
    item: Option<usize>,
    signature: &'a Decl,
    equations: &'a [Decl],
}

impl Elaborator {
    /// The unifier, on this elaborator's metavariables and attempt.
    /// What the evaluator reads: the kernel's side, with this elaborator's
    /// metavariables and printing hints. Never what the kernel's admission
    /// sees, which builds its own with none (globals-split.md §3.6).
    pub fn ev(&self) -> Ev<'_> {
        Ev {
            env: &self.kernel.env,
            machine: &self.kernel.machine,
            caches: &self.kernel.caches,
            metas: &self.attempt.store,
            shown: self,
        }
    }

    /// The metavariables (`Attempt::store`).
    pub fn metas(&self) -> &state::MetaStore {
        &self.attempt.store
    }

    pub(crate) fn unifier(&self) -> unify::Unifier<'_> {
        unify::Unifier {
            ev: self.ev(),
            store: &self.attempt.store,
            attempt: &self.attempt,
            stats: &self.session.stats,
            instances: Some(&self.tables.instances),
            types: None,
        }
    }

    /// The postponement queue's counters in this session (`queue.rs`),
    /// each with its name, for measuring the stages that queue checks
    /// (docs/proposals/postponement.md, "As built (stage 1)").
    pub fn queue_counts(&self) -> Vec<(&'static str, usize)> {
        self.session.stats.counts().to_vec()
    }

    pub fn new() -> Self {
        trace::watch_errors();
        // Glued evaluation (docs/proposals/folded-calls.md) is on while
        // elaborating; `STITCHWORT_GLUE=0` turns it off for programs, for
        // comparison (the library always glues: `Elaborator::gluing`).
        let e = Self {
            options: state::Options::from_env(),
            ..Self::default()
        };
        // The names some syntax refers to, built once per process: built
        // here rather than on first use, so that the first program to use
        // them doesn't count work later ones don't (the bench's `repeat`
        // test). After the first time, this does nothing.
        if timings::enabled() {
            timings::register_stats(std::sync::Arc::clone(&e.session.stats));
        }
        std::sync::LazyLock::force(&module::FLOAT_TYPE);
        std::sync::LazyLock::force(&module::RAT_TYPE);
        std::sync::LazyLock::force(&omega::LIBRARY_NAMES);
        std::sync::LazyLock::force(&ring::LIBRARY_NAMES);
        std::sync::LazyLock::force(&module::REWRITE_MARKER);
        std::sync::LazyLock::force(&module::RING_MARKER);
        std::sync::LazyLock::force(&module::AND_SIDES_MARKER);
        std::sync::LazyLock::force(&module::HANDLER_MARKER);
        std::sync::LazyLock::force(&ring::GENERIC_NAMES);
        std::sync::LazyLock::force(&module::MEMBERSHIP);
        std::sync::LazyLock::force(&module::RANGE);
        std::sync::LazyLock::force(&module::GENERATOR);
        e
    }

    /// An elaborator for a unit test, with an operation open: the kernel's
    /// stack guards need one.
    #[cfg(test)]
    pub(crate) fn test_elaborator() -> Elaborator {
        let e = Elaborator::new();
        let _operation = e.kernel.machine.budget.start(e.options.limits);
        e
    }

    /// Whether the body being checked is one of the library's definitions
    /// by cases on a divergence index (`Effect.doneD`, `bindDv`, `liftD`,
    /// `delayD`; docs/proposals/partial-stage-3.md §2.1). Each case is
    /// written as the computation it is, in the row the case gives (a
    /// `Delay` over `rowOp row`, or a `CompIn row`), so it's checked as a
    /// plain term, not in computation mode, which would take it for the
    /// result of one.
    pub(crate) fn divergence_case_body(&self) -> bool {
        self.unit.loading_prelude
            && self.decl.owner.borrow().first().is_some_and(|key| {
                let name = key.strip_prefix("Std.").unwrap_or(key);
                matches!(
                    name,
                    "Effect.doneD"
                        | "Effect.bindDv"
                        | "Effect.bindAlwaysDv"
                        | "Effect.liftD"
                        | "Effect.delayD"
                        | "Effect.foldCompD"
                        | "Effect.translateD"
                        | "Effect.callD"
                )
            })
    }

    /// Elaborates a closed expression, and infers its type with the kernel.
    /// One operation, with its own resource limits.
    pub fn infer_expr(&mut self, expr: &Expr) -> Result<(Term, Value)> {
        let saved = self.kernel.machine.budget.start(self.options.limits);
        let result = self.infer_expr_in_operation(expr, ExprUse::Evaluate);
        self.kernel.machine.budget.restore(saved);
        result.map_err(|d| self.locate(d, expr.span()))
    }

    /// [`Elaborator::infer_expr`] for the call of a `main` that `run` or
    /// `build` goes ahead with, warning of the holes it relies on (D3818):
    /// a definition that relies on `?`s standing for a proof or a type is
    /// fine too, since they're erased.
    pub fn infer_expr_to_run(&mut self, expr: &Expr) -> Result<(Term, Value)> {
        let saved = self.kernel.machine.budget.start(self.options.limits);
        let result = self.infer_expr_in_operation(expr, ExprUse::Run);
        self.kernel.machine.budget.restore(saved);
        result.map_err(|d| self.locate(d, expr.span()))
    }

    /// [`Elaborator::infer_expr`] for a caller that only shows the type and
    /// never runs the term (`:t`): a declaration with an open goal is fine
    /// there, since its header is checked and the `?` is an assumption.
    pub fn infer_expr_type_only(&mut self, expr: &Expr) -> Result<(Term, Value)> {
        let saved = self.kernel.machine.budget.start(self.options.limits);
        let result = self.infer_expr_in_operation(expr, ExprUse::TypeOnly);
        self.kernel.machine.budget.restore(saved);
        result.map_err(|d| self.locate(d, expr.span()))
    }

    /// From now on, records what each `rewrite repeatedly` checked does,
    /// for [`Elaborator::take_expansions`]. Units the check cache answers
    /// for aren't checked, so record without it.
    pub fn record_expansions(&self) {
        *self.session.expansions.borrow_mut() = Some(Vec::new());
    }

    /// What each `rewrite repeatedly` checked since
    /// [`Elaborator::record_expansions`] did, one per check of a call;
    /// [`expansion_text`] writes the `rewrite` steps of a call. Ends the
    /// recording.
    pub fn take_expansions(&self) -> Vec<Expansion> {
        self.end_check_afresh();
        self.session.expansions.take().unwrap_or_default()
    }

    /// The definition with key `key` (its full name), if there is one.
    pub fn lookup_def(&self, key: &str) -> Option<DefId> {
        match self.scope.get(key) {
            Some((Global::Def(id), _)) => Some(id),
            _ => None,
        }
    }

    /// Admits the definition `key` (its full name) of type `ty` with body
    /// `body`, both kernel terms, and puts it in scope; with `tailrec`, it is
    /// `@[tailrec]` and checked as one (`E-TAILREC`). For tests of terms no
    /// source elaborates to yet, such as an `Effect.bindAlways` before the
    /// elaborator emits one (docs/proposals/effectful-let-facts.md).
    #[cfg(feature = "test-bypass")]
    pub fn admit_term_for_test(
        &mut self,
        key: &str,
        ty: &Term,
        body: &Term,
        tailrec: bool,
    ) -> Result<DefId> {
        let name = Name::from(key);
        let id = stitchwort_core::check::declare_def(
            &mut self.kernel,
            &name,
            &name,
            ty,
            false,
            false,
            Span::NOWHERE,
        )?;
        if tailrec {
            stitchwort_core::check::mark_tailrec(&mut self.kernel, id);
        }
        stitchwort_core::check::define_def(&mut self.kernel, id, body)?;
        self.scope
            .insert(key, Global::Def(id), Span::NOWHERE, false);
        if tailrec {
            self.check_tailrec(id)?;
        }
        Ok(id)
    }

    /// The helpers lifted out of declarations so far (a `match`'s, or a
    /// plain view's), as indices into `globals.defs`. Source never writes
    /// them, and an edit can renumber them, so their names don't say which
    /// helper is which across an edit.
    pub fn lifted_helpers(&self) -> std::collections::BTreeSet<usize> {
        self.lifted_matches().map(|(id, _)| id.0).collect()
    }

    /// [`Self::lifted_helpers`], each with the `match` it was lifted from.
    pub fn lifted_matches(&self) -> impl Iterator<Item = (DefId, Span)> + '_ {
        self.tables.lifted.iter().copied()
    }

    /// Each ability's dispatcher (`A.elim`, which a handler applies to its
    /// clauses, one for each operation in constructor order) with the data
    /// type of the ability's operations: what `stitchwort audit` needs to
    /// tell a handler's clauses apart.
    pub fn handler_dispatchers(&self) -> Vec<(DefId, DataId)> {
        (self.tables.abilities.rows_unrecorded().iter())
            .map(|ability| (ability.elim, ability.op_data))
            .collect()
    }

    /// The definitions checked as part of namespace `namespace` of the
    /// project, as indices into `globals.defs`; empty if it wasn't checked.
    pub fn namespace_def_range(&self, namespace: &str) -> std::ops::Range<usize> {
        self.tables
            .namespace_defs
            .get(namespace)
            .cloned()
            .unwrap_or(0..0)
    }

    /// The tests declared so far, in the order they run.
    pub fn tests(&self) -> &[TestDecl] {
        &self.tables.tests
    }

    /// The tests the last load couldn't check because they use a
    /// declaration with an error, in load order (D3523).
    pub fn broken_tests(&self) -> &[BrokenTest] {
        &self.session.broken_tests
    }

    /// The declarations the last load found errors in or couldn't check
    /// because of one, in the order the namespaces were checked.
    pub fn failed_decls(&self) -> &[FailedDecl] {
        &self.session.failed_decls
    }

    /// Marks the declarations of `namespace` with an error of their own as
    /// hidden: a `check` leaves their diagnostics out after a syntax error
    /// (SW-3501). What waits for them still waits, so it stays counted.
    pub fn hide_failed_decls(&mut self, namespace: &str) {
        let failed = &mut self.session.failed_decls;
        for f in failed
            .iter_mut()
            .filter(|f| f.namespace == namespace && f.own)
        {
            f.hidden = true;
        }
    }

    /// Why the declaration whose definition has the path `name`, which waits
    /// for an open goal or for one with an error, waits though nothing it
    /// uses does. `None` if something it uses does.
    pub fn held_waiting(&self, name: &str) -> Option<&HeldBack> {
        let entry = (self.session.held_waiting.iter()).find(|(_, path, _)| path == name)?;
        Some(&entry.2)
    }

    /// Forgets [`Self::broken_tests`], [`Self::failed_decls`] and
    /// [`Self::held_waiting`]: a host does, before it loads a project.
    pub fn clear_broken_tests(&mut self) {
        self.session.held_waiting.clear();
        self.session.failed_decls.clear();
        self.session.broken_tests.clear();
    }

    /// Forgets the entries of [`Self::broken_tests`] and
    /// [`Self::failed_decls`] of the namespaces `keep` doesn't keep: a host
    /// that rewinds past some namespaces and checks them again does, so
    /// the logs describe each namespace's latest check only.
    pub fn retain_broken_tests(&mut self, keep: impl Fn(&str) -> bool) {
        (self.session.held_waiting).retain(|(namespace, _, _)| keep(namespace));
        self.session.failed_decls.retain(|f| keep(&f.namespace));
        self.session.broken_tests.retain(|t| keep(&t.namespace));
    }

    /// The first declaration with an open goal (`?`) that definition `id`
    /// uses, directly or through what it uses: its name, for `test` to say
    /// why it skipped the test. `None` if `id` doesn't use one (or isn't a
    /// declaration of the module being elaborated).
    pub fn unfinished_use(&self, id: DefId) -> Option<String> {
        let item = *self.unit.module.def_items.get(&id)?;
        self.unfinished_use_of(item, &mut stitchwort_core::collections::HashSet::default())
    }

    fn unfinished_use_of(
        &self,
        item: usize,
        seen: &mut stitchwort_core::collections::HashSet<usize>,
    ) -> Option<String> {
        if !seen.insert(item) {
            return None;
        }
        let info = self.unit.module.items.get(item)?;
        // The open goal's own declaration is a leaf of the unfinished part
        // of the dependency graph.
        for dep in &info.deps {
            let used = self.unit.module.items.get(dep.item)?;
            if used.status != crate::module::Status::Unfinished {
                continue;
            }
            return self
                .unfinished_use_of(dep.item, seen)
                .or_else(|| Some(used.name.clone()));
        }
        (info.status == crate::module::Status::Unfinished).then(|| info.name.clone())
    }

    /// How many declarations there are.
    pub(crate) fn ids(&self) -> state::Ids {
        state::Ids {
            defs: self.kernel.env.def_count(),
            datas: self.kernel.env.data_count(),
        }
    }

    /// Whether definition `id` isn't finished: not checked by the kernel,
    /// or checked assuming an open goal (`?`) holds, as read off its terms
    /// (`assume.rs`). In a session that loaded without errors, it, or
    /// something it uses, has an open goal.
    pub fn is_unfinished(&self, id: DefId) -> bool {
        self.kernel.def(id).state() != stitchwort_core::globals::State::Final
            || self
                .tables
                .is_unfinished(stitchwort_core::globals::HashKey::Def(id))
            || self.relies_on_goal(id)
    }

    /// Whether the elaborator gave up on declaration `key` for an open goal
    /// (`?`) rather than an error. It means "gave up for an open goal", not
    /// "not finished": a declaration with an error also becomes a stand-in,
    /// checked as a final assumption. Use [`Self::is_unfinished`] for "not
    /// finished" (a body not checked, or checked with a stand-in or an open
    /// goal it relies on). The driver's audit reads this one, to report a
    /// declaration as unfinished rather than failed (`audit_one`,
    /// `crates/driver/src/audit.rs`).
    pub fn marked_unfinished(&self, key: stitchwort_core::globals::HashKey) -> bool {
        self.tables.is_unfinished(key)
    }

    /// Definition `id`'s parameters' default values, if it has any
    /// (docs/proposals/signature-defaults.md §7.1).
    pub fn param_defaults_of(
        &self,
        id: DefId,
    ) -> Option<Rc<stitchwort_core::globals::ParamDefaults>> {
        self.tables.param_defaults.get(&id).cloned()
    }

    /// The session's declarations with the elaborator's facts about them
    /// that the extraction backends read (`stitchwort_core::backend`).
    pub fn backend(&self) -> stitchwort_core::backend::View<'_> {
        stitchwort_core::backend::View::new(self.ev(), &self.tables)
    }

    /// Whether anything at all has key `key`.
    pub fn has_key(&self, key: &str) -> bool {
        self.scope.get(key).is_some()
    }

    /// The single-component names directly under namespace `namespace`
    /// (`namespace.x`, not `%` names), from the scope: what `import N (..)`
    /// brings once `N` is checked.
    pub fn direct_keys(&self, namespace: &str) -> std::collections::BTreeSet<String> {
        let prefix = format!("{namespace}.");
        self.scope
            .keys()
            .filter_map(|k| k.strip_prefix(&prefix))
            .filter(|x| !x.contains('.') && !x.starts_with('%'))
            .map(str::to_string)
            .collect()
    }

    /// The keys of the definitions whose keys start with `prefix`, sorted.
    pub fn def_keys_under(&self, prefix: &str) -> Vec<String> {
        let mut keys: Vec<String> = self
            .scope
            .keys()
            .filter(|k| k.starts_with(prefix))
            .filter(|k| matches!(self.scope.get(k), Some((Global::Def(_), _))))
            .cloned()
            .collect();
        keys.sort();
        keys
    }

    /// Forgets the module's namespace and imports, so names typed in
    /// afterwards (the `run` call, `eval`) see no namespace and no imports,
    /// and reach a project's names only qualified
    /// (docs/proposals/multi-file.md §9.1).
    pub fn leave_namespace(&mut self) {
        self.record_symbol_texts();
        self.unit.namespace_root = String::new();
        self.scope.clear_imports();
        self.unit.module = module::ModuleState::default();
    }

    /// After a namespace was elaborated (and not left): names typed in from
    /// now on are looked up as `file`, one of its files, writes them, with
    /// that file's imports (`search --at` in a project's file, SW-915).
    /// False if `file` isn't one of the namespace's files.
    pub fn use_file_scope(&mut self, file: stitchwort_syntax::FileId) -> bool {
        let found = (self.unit.module.files.iter()).position(|f| f.id == Some(file));
        if found.is_some() {
            self.unit.module.file = found;
        }
        found.is_some()
    }

    /// Adds `import` lines typed into the REPL to the imports names typed in
    /// see, after any the loaded file has: they accumulate. Returns the
    /// errors and warnings, as a file's imports would give.
    pub fn add_session_imports(
        &mut self,
        imports: &[stitchwort_syntax::ast::Import],
    ) -> Vec<Diagnostic> {
        let mut diagnostics = Vec::new();
        self.add_imports(imports, false, &mut diagnostics);
        self.add_imports(imports, true, &mut diagnostics);
        diagnostics
    }

    /// For the REPL, where a declaration typed again replaces the earlier
    /// one: frees each name in `names` (written as in the source), and the
    /// names under it (a type's constructors, a definition's generated
    /// equations), so that the next load can declare them again. Earlier
    /// definitions that used the old ones keep them: they refer to them by
    /// hash, not by name. Returns how many names were freed. Undone by
    /// rewinding to a mark taken before.
    pub fn retire_names(&mut self, names: &[String]) -> usize {
        let root = self.root().to_string();
        let mut retired = Vec::new();
        for name in names {
            let key = format!("{root}{name}");
            let under = format!("{key}.");
            retired.extend(
                self.scope
                    .keys()
                    .filter(|k| **k == key || k.starts_with(&under))
                    .cloned(),
            );
        }
        for key in &retired {
            self.scope.forget(key);
        }
        retired.len()
    }

    /// Whether what is loaded next is checked as the prelude is: its
    /// built-in types and natively implemented definitions registered with
    /// the kernel by name.
    pub fn set_loading_prelude(&mut self, on: bool) {
        self.unit.loading_prelude = on;
    }

    /// While a single file from inside a project is loaded: what to say
    /// when it uses the project (`E-FILE-MODE`).
    pub fn set_file_mode(&mut self, context: Option<project::FileModeContext>) {
        self.unit.file_mode = context;
    }

    /// Ends loading the core, whose text was `core`: every core built-in
    /// must be bound by now. (A library built-in is bound when its file
    /// loads.) The check cache keys every unit on `core`, the text really
    /// elaborated, not on the library index's copy of the core.
    pub fn finish_core(&mut self, core: &str) -> Result<()> {
        self.unit.loading_prelude = false;
        self.session.core_digest = Some(*blake3::hash(core.as_bytes()).as_bytes());
        // One worked out before now would name no core.
        self.session.library_interface_digest.take();
        // The prelude's imports are its own.
        self.scope.clear_imports();
        // So is its module's scratch (items, waits, the declarations each
        // made): nothing after the core reads it, and a core loaded from
        // the check cache has none (`cache::core_entry`).
        self.unit.module = module::ModuleState::default();
        self.tables.prelude_defs = self.kernel.env.def_count();
        registry::check_complete_core(&self.ev())
    }

    /// Checks that every built-in is bound, library ones too: for a test
    /// that has loaded every library file.
    pub fn check_registry_complete(&self) -> Result<()> {
        registry::check_complete(&self.ev())
    }

    /// Elaborates and evaluates a closed expression: its value and its type,
    /// printed. One operation, with its own resource limits, including
    /// printing the value.
    pub fn eval_expr(&mut self, expr: &Expr) -> Result<(String, String)> {
        let evaluated = self.evaluate_expr(expr)?;
        Ok((evaluated.value, evaluated.ty))
    }

    /// [`Elaborator::eval_expr`], with what of the value isn't computed.
    pub fn evaluate_expr(&mut self, expr: &Expr) -> Result<Evaluated> {
        let saved = self.kernel.machine.budget.start(self.options.limits);
        let inferred = self.infer_expr_in_operation(expr, ExprUse::Evaluate);
        let run = || -> Result<Evaluated> {
            let (term, ty) = inferred?;
            let value = eval(&self.ev(), &[], &term)?;
            let g = &self.ev();
            let mut quoted = quote_short_proofs(g, 0, &value)?;
            let mut left = None;
            if quoted.subterms().any(|(t, _)| matches!(t, Term::Def(_)))
                && self.is_data_type(&ty, expr.span())?
            {
                let computed = self.computed(&term)?;
                quoted = quote_short_proofs(g, 0, &computed.value)?;
                left = computed.left;
            }
            // A value stuck on an open goal standing for data stops, as a
            // run does there (D3777).
            if let Some(id) = quoted.subterms().find_map(|(t, _)| match t {
                Term::Def(id) if self.is_data_goal(*id) => Some(*id),
                _ => None,
            }) {
                return Err(goals::reached(self, id));
            }
            let show = |v: &Value| -> std::result::Result<String, stitchwort_core::ResourceError> {
                pretty::term_in_full(g, &[], &quote_short_proofs(g, 0, v)?)
            };
            Ok(Evaluated {
                value: pretty::term_in_full(g, &[], &quoted)?,
                ty: show(&ty)?,
                uncomputed: left.as_ref().map(show).transpose()?,
            })
        };
        let result = run();
        self.kernel.machine.budget.restore(saved);
        result.map_err(|d| self.locate(d, expr.span()))
    }

    /// A diagnostic without a location (running out of resources) is
    /// reported at `span`.
    fn locate(&self, d: Diagnostic, span: Span) -> Diagnostic {
        if d.labels.is_empty() {
            d.with_label(span, "while evaluating this")
        } else {
            d
        }
    }

    /// Whether declarations are elaborated glued now: `options.glue`, except
    /// that the library always is. The pins (`pins.rs`) hash library terms,
    /// and a solved unknown is read back as the call it stands for only when
    /// gluing is on (`unify::zonk_changed`), so an unglued library would
    /// hash differently (`Float.neg`'s `byComputing` argument, SW-2254).
    pub(crate) fn gluing(&self) -> bool {
        self.options.glue || self.unit.loading_prelude
    }

    /// `f` with the machine's glue as while checking ([`Elaborator::gluing`]),
    /// restored after. Every place that prints a type or goal for a message,
    /// hover, goal or probe runs inside it, also when called outside a check
    /// (after a component, `elaborate_namespace`): unglued, calls unfold and
    /// a type can print as a definition's whole body.
    pub(crate) fn printing_as_checked<R>(&self, f: impl FnOnce() -> R) -> R {
        let was = self.kernel.machine.glue.replace(self.gluing());
        let out = f();
        self.kernel.machine.glue.set(was);
        out
    }

    /// `f` with gluing on if [`Elaborator::gluing`] says so: around the
    /// elaboration of one declaration (or component) or one expression.
    /// Evaluation outside it (running a program, the driver's own uses of
    /// the environment) never sees a glued call. `f` starts with an empty
    /// [`state::Decl`], and what it leaves there is dropped.
    pub(crate) fn glued<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.decl.reset();
        self.decl.matches_shown.take();
        self.decl.matches_waiting.clear();
        if self.options.clear_caches_per_declaration {
            self.caches.clear();
        } else {
            self.caches.forget_dot_calls();
            self.caches.forget_ran_out();
        }
        (self.decl.failed_cases.get_mut()).begin(self.kernel.env.def_count());
        let was = self.kernel.machine.glue.replace(self.gluing());
        let out = f(self);
        self.kernel.machine.glue.set(was);
        self.decl.reset();
        out
    }

    fn infer_expr_in_operation(&mut self, expr: &Expr, usage: ExprUse) -> Result<(Term, Value)> {
        self.glued(|e| e.infer_expr_glued(expr, usage))
    }

    /// The limits of one tried proof: the options', but no value larger
    /// than [`TRIED_PROOF_SIZE`] nodes. A proof that fails by growing a value
    /// (`cases` on `Float.Theory.magUnits a ≤ …`) does so up to the size
    /// limit, 1.4 GB live, before it gives up (SW-1082). Not through
    /// `options.limits`: those are part of the check cache's key.
    fn proof_limits(&self) -> stitchwort_core::budget::Limits {
        let mut limits = self.options.limits;
        limits.size = limits.size.min(TRIED_PROOF_SIZE);
        limits
    }

    /// Checks a closed expression, a proof being tried by `stitchwort
    /// search --at` (SW-915 stage 2): if it has no `?`, it is elaborated and
    /// its type inferred by the kernel, as [`Elaborator::infer_expr`] does
    /// ([`Checked::Closed`]); if it has some, the goals at them, printed as
    /// a file's are ([`Checked::Goals`]), and nothing reaches the kernel.
    /// One operation, with its own resource limits.
    pub fn check_proof(&mut self, expr: &Expr) -> Result<Checked> {
        self.check_tried(expr, |e| e.check_proof_glued(expr))
    }

    /// Runs `check`, of the proof `body` that a search tries, with a proof's
    /// limits.
    ///
    /// A proof that takes more than `READ_WORDS` words of big-number work to
    /// check isn't offered: its limits on steps don't bound that, and a tactic
    /// tried on a goal that states `Nat.bitLengthSquaring 64 n 1 2 []` heads
    /// for 2^(2^64) (SW-7639, SW-8522).
    fn check_tried(
        &mut self,
        body: &Expr,
        check: impl FnOnce(&mut Self) -> Result<Checked>,
    ) -> Result<Checked> {
        let saved = self.kernel.machine.budget.start(self.proof_limits());
        let words = stitchwort_core::budget::read_words();
        let allowance = self.kernel.machine.budget.start_words(words);
        let result = self.glued(check);
        let result = match self.kernel.machine.budget.end_words(allowance) {
            true => Err(stitchwort_core::ResourceError::Work.into()),
            false => result,
        };
        self.kernel.machine.budget.restore(saved);
        self.clear_metas();
        self.clear_goals();
        result.map_err(|d| self.locate(d, body.span()))
    }

    fn check_proof_glued(&mut self, expr: &Expr) -> Result<Checked> {
        self.clear_metas();
        self.clear_goals();
        self.session.standalone_inputs += 1;
        let key = format!("<input {}>", self.session.standalone_inputs);
        *self.decl.owner.borrow_mut() = vec![key.clone()];
        self.attempt.local_keys.borrow_mut().clear();
        let elaborated = (|| -> Result<(Term, Term)> {
            let mut cx = Ctx::new(self, expr.span());
            let (term, ty) = infer(&mut cx, expr)?;
            Ok((term, cx.quote_folded(&ty)?))
        })();
        let goals = if elaborated.is_ok() && self.pending_goals() > 0 {
            Some(self.take_goals())
        } else {
            None
        };
        self.decl.owner.borrow_mut().clear();
        let (term, _) = elaborated?;
        if let Some(goals) = goals {
            return Ok(Checked::Goals(goals));
        }
        self.lift(&key, false)?;
        let term = self.finish(&term, 0)?;
        if self.mentions_unfinished(&term) {
            return Err(goals::uses_unfinished(Some(expr.span())));
        }
        kernel::without_glue(&self.ev(), || {
            kernel::infer_closed(&self.ev(), &term, expr.span())
        })?;
        Ok(Checked::Closed)
    }

    /// [`Elaborator::check_proof`] at a goal as the elaborator had it
    /// (`search --at`, SW-989): `body` checked against the target of
    /// `snapshot` with its variables bound, and `extra` hypotheses (each a
    /// name and a type, written) after them. With no `?` left, the closed
    /// term (the context's variables abstracted) goes to the kernel.
    ///
    /// With `recursive`, the goal's own definition (`snapshot`'s owner) is
    /// bound too, under the name the proof calls it by, as a hypothesis of
    /// its type: the induction hypothesis (SW-993). What is checked is then
    /// the proof given it; that the call is on a smaller argument is
    /// checked only with the proof in its declaration.
    pub fn check_proof_at(
        &mut self,
        snapshot: &GoalSnapshot,
        extra: &[(String, Expr)],
        recursive: Option<&str>,
        body: &Expr,
    ) -> Result<Checked> {
        self.check_tried(body, |e| {
            e.check_proof_at_glued(snapshot, extra, recursive, body)
        })
    }

    fn check_proof_at_glued(
        &mut self,
        snapshot: &GoalSnapshot,
        extra: &[(String, Expr)],
        recursive: Option<&str>,
        body: &Expr,
    ) -> Result<Checked> {
        self.clear_metas();
        self.clear_goals();
        self.session.standalone_inputs += 1;
        let key = format!("<input {}>", self.session.standalone_inputs);
        *self.decl.owner.borrow_mut() = vec![key.clone()];
        self.attempt.local_keys.borrow_mut().clear();
        let elaborated = (|| -> Result<Term> {
            let (mut cx, target, mut binders) = self.enter_snapshot(snapshot, body.span())?;
            for (name, ty) in extra {
                let (ty_term, _) = check::check_type(&mut cx, ty)?;
                let ty = cx.eval(&ty_term)?;
                cx.bind(name, ty);
                binders.push(goals::SnapBinder::Lam(name.as_str().into(), ty_term));
            }
            if let (Some(name), Some(owner)) = (recursive, snapshot.owner()) {
                let ty_term = self.kernel.def(owner).ty().clone();
                let ty = cx.eval(&ty_term)?;
                cx.bind(name, ty);
                binders.push(goals::SnapBinder::Lam(name.into(), ty_term));
            }
            let target_term = cx.quote_folded(&target)?;
            let term = check::check(&mut cx, body, &target)?;
            Ok(goals::close_over(&binders, term, target_term))
        })();
        let goals = if elaborated.is_ok() && self.pending_goals() > 0 {
            Some(self.take_goals())
        } else {
            None
        };
        self.decl.owner.borrow_mut().clear();
        let term = elaborated?;
        if let Some(goals) = goals {
            return Ok(Checked::Goals(goals));
        }
        self.lift(&key, false)?;
        let term = self.finish(&term, 0)?;
        if self.mentions_unfinished(&term) {
            return Err(goals::uses_unfinished(Some(body.span())));
        }
        kernel::without_glue(&self.ev(), || {
            kernel::infer_closed(&self.ev(), &term, body.span())
        })?;
        Ok(Checked::Closed)
    }

    fn infer_expr_glued(&mut self, expr: &Expr, usage: ExprUse) -> Result<(Term, Value)> {
        self.session.standalone_inputs += 1;
        let key = format!("<input {}>", self.session.standalone_inputs);
        goals::take_used_unfinished();
        let start = self.kernel.mark();
        let term = self.stated_further(|e| e.input_term(expr, &key, None))?;
        self.clear_metas();
        // A `?` typed in is never shown as a goal; and nothing unfinished
        // runs, except what relies only on goals standing for data, which
        // runs until it reaches one (D3777).
        self.clear_goals();
        let unfinished = match usage {
            ExprUse::TypeOnly => false,
            ExprUse::Evaluate => self.mentions_unfinished_beyond_goals(&term, true),
            ExprUse::Run => self.mentions_unfinished_beyond_holes(&term),
        };
        if unfinished {
            self.note_unfinished_in(&term);
            return Err(goals::uses_unfinished(Some(expr.span())));
        }
        if usage != ExprUse::Run {
            self.runs_what_it_calls(expr, &term, &key, &start)?;
        }
        kernel::without_glue(&self.ev(), || {
            kernel::infer_closed(&self.ev(), &term, expr.span())
        })
    }

    /// The expression typed in, elaborated and finished under `key`: as one that
    /// performs nothing, or as the body of a function that may perform `row`.
    pub(crate) fn input_term(
        &mut self,
        expr: &Expr,
        key: &str,
        row: Option<&effects::Row>,
    ) -> Result<Term> {
        self.clear_metas();
        *self.decl.owner.borrow_mut() = vec![key.to_string()];
        self.attempt.local_keys.borrow_mut().clear();
        let elaborated = (|| -> Result<(Term, Term)> {
            let mut cx = Ctx::new(self, expr.span());
            if let Some(row) = row {
                let result = cx.eval(&cx.fresh_meta())?;
                let ty = effects::comp_type(&cx, row, result)?;
                let term = check::check(&mut cx, expr, &ty)?;
                return Ok((term, cx.quote_folded(&ty)?));
            }
            let (mut term, mut ty) = infer(&mut cx, expr)?;
            // A call gets its trailing implicit and auto arguments too (so
            // `div 7 2` gets its proof); a bare name like `length` keeps its
            // polymorphic type.
            if matches!(expr, Expr::App(..) | Expr::Binary(..)) {
                (term, ty) = check::insert(&mut cx, term, ty)?;
            }
            Ok((term, cx.quote_folded(&ty)?))
        })();
        self.decl.owner.borrow_mut().clear();
        // An input that fails leaves no metavariables behind, so that the
        // REPL can take a mark (a declaration) after it.
        let (term, ty) = elaborated.inspect_err(|_| self.clear_metas())?;
        // A `match` typed in is lifted to a helper, as in a definition.
        self.lift(key, false)?;
        let term = self.finish(&term, 0)?;
        self.finish(&ty, 0)?;
        Ok(term)
    }

    pub fn eval(&self, term: &Term) -> std::result::Result<Value, stitchwort_core::ResourceError> {
        eval(&self.ev(), &[], term)
    }

    /// Prints a closed value, as one operation: a part too large or nested
    /// too deeply to print within its limits is shown as `…`.
    pub fn show(&self, value: &Value) -> String {
        let _op = self.kernel.machine.budget.operation(self.options.limits);
        pretty::value(&self.ev(), &[], value)
    }

    /// The only way the elaborator forgets kernel definitions since `mark`
    /// (`Kernel::forget_since`): it also drops the module's notes of which
    /// item declared each forgotten definition, which would otherwise index
    /// past the environment's end or, once an id is reused, name another
    /// item's definition (SW-6427, SW-6430). The running operation's budget
    /// is kept.
    pub(crate) fn forget_globals_since(&mut self, mark: &stitchwort_core::globals::KernelMark) {
        let defs_before = self.kernel.env.def_count();
        self.kernel.forget_since(mark);
        let defs_after = self.kernel.env.def_count();
        self.unit.module.forget_defs(defs_after, defs_before);
    }

    /// Rewinds the environment to `mark`, which also clears the
    /// metavariables: the types navigation has noted are printed first,
    /// while their metavariables still have their solutions (SW-1072), and so
    /// are the open goals noted: a definition with a `?` is rewound past
    /// when an equation about it is skipped (`equations.rs`), and its goals
    /// are printed only at the end of the component (SW-7875). Called partway
    /// through a declaration's check, so the running operation's budget is
    /// kept (`Kernel::forget_since`, not `rewind`).
    pub(crate) fn rewind_globals(&mut self, mark: &stitchwort_core::globals::KernelMark) {
        self.flush_navigation();
        self.flush_goals();
        let defs_before = self.kernel.env.def_count();
        self.forget_globals_since(mark);
        // With all that is kept of the metavariables: their numbers will be
        // reused, and a check still queued would wait on another's.
        self.clear_metas();
        let ids = self.ids();
        self.session.owners.truncate(ids);
        self.session.paths.get_mut().truncate(ids);
        // A declaration's run-twin records name definitions by id, which a
        // retry after this rewind reuses.
        let live = |id: &DefId| id.0 < ids.defs;
        self.decl.pending_run_bodies.retain(|(id, _)| live(id));
        self.decl.run_seeds.retain(|(id, _)| live(id));
        self.decl
            .run_twins
            .retain(|t| live(&t.helper) && live(&t.twin) && t.members.iter().all(live));
        if ids.defs < defs_before {
            self.forget_numbers_from(ids.defs);
        }
    }

    /// Forgets what is kept about the definitions numbered `defs` and up,
    /// which [`Self::rewind_globals`] forgot and whose numbers the next ones
    /// made reuse: the rows of lifted helpers, what the caches worked out,
    /// the goals kept as terms for `search --at`, and the declaration's own
    /// notes. A memo's entry goes if a term in it mentions one.
    fn forget_numbers_from(&mut self, defs: usize) {
        let live = |id: &DefId| id.0 < defs;
        self.tables.forget_helpers_from(defs);
        self.caches.forget_from(defs);
        (self.present.goal_snapshots.get_mut()).retain(|(_, s)| !s.mentions_from(defs));
        (self.attempt.store).forget_opened_from(&self.kernel.machine.transparent, defs);
        let decl = &mut self.decl;
        decl.local_helpers.retain(|(_, id, _)| live(id));
        decl.owner_helpers.get_mut().retain(live);
        decl.matches_shown.get_mut().retain(|(_, id)| live(id));
        decl.matches_waiting.retain(|(id, _)| live(id));
        decl.case_lines.get_mut().forget_from(defs);
        decl.stuck_on_goal.get_mut().retain(live);
        for contexts in decl.wanted_equation.get_mut().values_mut() {
            contexts.retain(|(context, _)| !context.mentions_from(defs));
        }
        for contexts in decl.auto_equation.get_mut().values_mut() {
            contexts.retain(|(context, _)| !context.mentions_from(defs));
        }
    }

    /// Forgets what the attempts at a body that failed declared and nothing
    /// kept for the next one (`Preadmitted::kept`): a `match` or lifted
    /// proof the kernel refused, or that it admitted before the body failed.
    /// The next attempt makes its own, under the same names, so nothing
    /// declares one twice. Only between attempts, when no term of the
    /// failed one is left.
    fn forget_failed_attempt(&mut self) {
        let kept = self.decl.preadmitted.borrow().kept.clone();
        let Some(mark) = kept.filter(|m| m.defs() < self.kernel.env.def_count()) else {
            return;
        };
        self.rewind_globals(&mark);
    }

    /// [`Self::forget_failed_attempt`] after a whole run at a body failed
    /// ([`Self::with_local_retries`]) and before what the next needs is made
    /// (a time function, a library file), which must stay.
    pub(crate) fn forget_failed_run(&mut self) {
        self.clear_metas();
        self.forget_failed_attempt();
    }

    /// The open goals an error so far is stuck on, by the assumptions'
    /// labels, which an attempt's own assumptions keep when the next makes
    /// them again under other numbers.
    fn stuck_goals(&self, ids: &[DefId]) -> Vec<stitchwort_core::globals::Assumption> {
        (ids.iter())
            .filter_map(|id| self.kernel.def(*id).assumption().cloned())
            .collect()
    }

    /// Puts back the goals a first attempt's error was stuck on
    /// ([`Self::stuck_goals`]), as they are numbered after the second. One
    /// the second never assumed is left out, unless all were: then the
    /// second's own are kept.
    fn restore_stuck_goals(&self, first: &[stitchwort_core::globals::Assumption]) {
        let found: Vec<DefId> = if first.is_empty() {
            Vec::new()
        } else {
            (self.kernel.env.defs().iter().enumerate())
                .filter(|(_, d)| d.assumption().is_some_and(|a| first.contains(a)))
                .map(|(i, _)| DefId(i))
                .collect()
        };
        if first.is_empty() || !found.is_empty() {
            *self.decl.stuck_on_goal.borrow_mut() = found;
        }
    }

    pub(crate) fn clear_metas(&self) {
        self.flush_navigation();
        self.flush_goals();
        self.drop_lint_map_elements();
        self.drop_lint_moved_lambdas();
        self.attempt.reset();
    }

    /// Proves outstanding auto arguments, then substitutes metavariable
    /// solutions into `term`, failing if any are unsolved. The end of a
    /// declaration part for the queued checks too: they are resumed with
    /// the obligations, defaulted, or reported stuck (`queue.rs`, W4); and
    /// for the `rewrite` motives that held unknowns, now checked
    /// (`rewrite::KeptMotive`).
    pub(crate) fn finish(&self, term: &Term, level: usize) -> Result<Term> {
        self.compare_awaiting_helpers()?;
        let stuck = self.settle_queue()?;
        self.settle_rows(stuck)?;
        self.specialise_fills()?;
        self.check_kept_motives()?;
        let zonked = match self.specialise_operators(term, level)? {
            Some(term) => self.zonk(&term, level)?,
            None => self.zonk(term, level)?,
        };
        self.settle_lint_map_elements();
        self.settle_lint_moved_lambdas();
        // The zonk can solve an unknown with its fallback
        // (`zonk_reporting`), settling a motive the check above skipped.
        self.check_kept_motives()?;
        self.attempt.kept_motives.borrow_mut().clear();
        Ok(zonked)
    }

    /// Substitutes metavariable solutions into `term`, failing if any are
    /// unsolved.
    fn zonk(&self, term: &Term, level: usize) -> Result<Term> {
        self.zonk_keeping(term, level, &|_| false)
    }

    /// [`Elaborator::zonk`], leaving the unsolved metavariables `keep`
    /// allows in place.
    pub(crate) fn zonk_keeping(
        &self,
        term: &Term,
        level: usize,
        keep: &dyn Fn(usize) -> bool,
    ) -> Result<Term> {
        self.zonk_around(term, level, keep, &[])
    }

    /// [`Elaborator::zonk_keeping`] for a term inside the `let`s `lets` of
    /// its context (`unify::zonk_in`).
    pub(crate) fn zonk_around(
        &self,
        term: &Term,
        level: usize,
        keep: &dyn Fn(usize) -> bool,
        lets: &[unify::Around],
    ) -> Result<Term> {
        // An open goal's metavariable is never solved: a term with one in
        // it can't be finished (`goals.rs`). Zonked keeping them, so that
        // any other unsolved metavariable is still reported as itself.
        if self.pending_goals() > 0 {
            let keep_goals = |m: usize| keep(m) || self.is_goal(m);
            let zonked = self.zonk_reporting(term, level, &keep_goals, lets)?;
            let open = zonked.subterms().find_map(|(t, _)| match t {
                Term::Meta(m) if !keep(*m) && self.is_goal(*m) => Some(*m),
                _ => None,
            });
            if let Some(m) = open {
                let span = self.attempt.store.metas.borrow()[m].span;
                return Err(goals::open_goal(span));
            }
            return Ok(zonked);
        }
        self.zonk_reporting(term, level, keep, lets)
    }

    /// [`Elaborator::zonk_around`], with an unsolved metavariable reported
    /// as what it stands for.
    fn zonk_reporting(
        &self,
        term: &Term,
        level: usize,
        keep: &dyn Fn(usize) -> bool,
        lets: &[unify::Around],
    ) -> Result<Term> {
        let mut zonked = unify::zonk_in(&self.unifier(), level, term, keep, lets);
        // An unknown left unsolved that an argument of a call fixed, where
        // the call's unfolding never read it (`unify::fill_arguments`):
        // its fallback, rather than an error.
        while let Err(unify::ZonkError::Unsolved(m)) = &zonked {
            let Some(fallback) = unify::fallback(&self.unifier(), *m)? else {
                break;
            };
            self.attempt.store.solve_meta(*m, fallback);
            zonked = unify::zonk_in(&self.unifier(), level, term, keep, lets);
        }
        zonked.map_err(|e| match e {
            unify::ZonkError::Resource(e) => e.into(),
            // An unknown that a syntax error's gap left unsolved: no error
            // of the program's (`goals::error_hole`).
            unify::ZonkError::Unsolved(m) if self.is_error_hole(m) => {
                goals::open_goal(self.attempt.store.metas.borrow()[m].span)
            }
            unify::ZonkError::Unsolved(m) => self.unsolved_error(m),
        })
    }

    /// The name of the bounded binder (`∀ (x ∈ c)`, D3841) whose variable
    /// and range `span` lies within, if any.
    fn bounded_at(&self, span: Span) -> Option<String> {
        self.attempt
            .bounded_binders
            .borrow()
            .iter()
            .find(|(name, range, _)| {
                name.file == span.file && name.start <= span.start && span.end <= range.end
            })
            .map(|(_, _, text)| text.clone())
    }

    /// An unsolved proof written `_` inside the place where unknown `m`
    /// was made, if `m` isn't one itself: the cause to report first. A
    /// call's implicit that only its `_` argument would fix (`first` of
    /// `Parse.readsThen _ …`) stays unknown because the proof is missing,
    /// and the proof is an error either way.
    fn proof_hole_within(&self, m: usize) -> Option<usize> {
        let holes = self.attempt.proof_holes.borrow();
        // A local definition's or a lifted `match`'s unknown has an error
        // of its own, about where it is used.
        if holes.contains(&m)
            || self.attempt.local_metas.borrow().contains_key(&m)
            || self.attempt.store.meta_frozen(m)
        {
            return None;
        }
        let metas = self.attempt.store.metas.borrow();
        let around = metas[m].span;
        holes
            .iter()
            .copied()
            .filter(|&h| {
                let at = metas[h].span;
                metas[h].solution.is_none()
                    && at.file == around.file
                    && around.start <= at.start
                    && at.end <= around.end
            })
            .min_by_key(|&h| (metas[h].span.start, h))
    }

    /// The error of metavariable `m`, unsolved where a term is finished:
    /// also a waiting `match`'s, stuck on it at the end (`matching.rs`).
    pub(crate) fn unsolved_error(&self, m: usize) -> Diagnostic {
        let m = self.proof_hole_within(m).unwrap_or(m);
        if let Some(error) = queue::waiting_for_its_type(self, m) {
            return error;
        }
        match m {
            m if self.attempt.local_metas.borrow().contains_key(&m) => {
                let span = self.attempt.store.metas.borrow()[m].span;
                let name = self.attempt.local_metas.borrow()[&m].clone();
                // In a body it is lifted: it was only met too early.
                if self.unit.module.phase == Phase::Body {
                    return lift::unfinished_local(span, &name);
                }
                Diagnostic::error(
                    "E-LOCAL-DEFINITION",
                    format!("the local definition `{name}` can't be used here"),
                )
                .with_label(span, "defined here")
                .with_note(
                    "local definitions can be used in a definition's, theorem's or test's \
                     body; here, define it at top level instead",
                )
            }
            // In a definition's signature or body, a `match` is lifted: it
            // was only met too early.
            m if self.attempt.store.meta_frozen(m)
                && matches!(self.unit.module.phase, Phase::Signature | Phase::Body) =>
            {
                lift::unfinished_match(
                    self.attempt.store.metas.borrow()[m].span,
                    self.unit.module.phase == Phase::Signature,
                )
            }
            m if self.attempt.store.meta_frozen(m) => {
                let span = self.attempt.store.metas.borrow()[m].span;
                Diagnostic::match_motive(
                    "a `match` can't be used here: there is no definition to lift it into",
                )
                .with_label(span, "this `match`")
                .with_note(
                    "a `match` becomes a helper definition next to the definition it is in; a \
                     `type` or `ability` declaration has no definition to put one beside",
                )
                .with_note(
                    "a top-level helper with a written signature can always do what this \
                     `match` would: define one and call it",
                )
            }
            // A metavariable made for a goal whose type nothing worked out
            // (`?` where a type isn't known): the goal says so; it isn't an
            // error of its own.
            m if self.has_goal_at(self.attempt.store.metas.borrow()[m].span) => {
                goals::open_goal(self.attempt.store.metas.borrow()[m].span)
            }
            m if self.attempt.parameter_metas.borrow().contains_key(&m)
                && self
                    .bounded_at(self.attempt.store.metas.borrow()[m].span)
                    .is_none() =>
            {
                let span = self.attempt.store.metas.borrow()[m].span;
                let name = self.attempt.parameter_metas.borrow()[&m].name.clone();
                // One nobody wrote, a pattern's or a section's, isn't shown.
                let written = !name.starts_with('%');
                Diagnostic::cannot_infer(match written {
                    true => {
                        format!("can't work out the type of this function's parameter `{name}`")
                    }
                    false => "can't work out the type of this function's parameter".to_string(),
                })
                .with_label(
                    span,
                    match written {
                        true => format!("add a type annotation: `({name}: T)`"),
                        false => "add a type annotation".to_string(),
                    },
                )
                .with_note(
                    "without an annotation, a parameter's type comes from its pattern, the \
                     function's body or how the function is used, and none of them fixes it here",
                )
            }
            // A proof left as `_` (D641): nothing works one out from the
            // goal, as unification only fills in what the rest fixes.
            m if self.attempt.proof_holes.borrow().contains(&m) => {
                let span = self.attempt.store.metas.borrow()[m].span;
                let error = Diagnostic::error("E-UNSOLVED", "can't work out the proof written `_`")
                    .with_label(
                        span,
                        "a proof isn't worked out from the goal: write it here",
                    );
                let error = match self.attempt.store.meta_origin(m) {
                    // The call and the parameter it is for, as in
                    // `Parse.readsThen`'s `readsFirst`: what lemma goes here.
                    Some(origin) => error.with_note(format!("it is {origin}")),
                    None => error,
                };
                error.with_note("write `?` here to see what's needed")
            }
            m => {
                let span = self.attempt.store.metas.borrow()[m].span;
                let bounded = self.bounded_at(span);
                let written = self.attempt.written_holes.borrow().contains(&m);
                let bounded_note;
                let origin_note;
                let note = if let Some(name) = bounded {
                    bounded_note = format!(
                        "a bounded binder's variable has the type of its range's elements, and \
                         nothing here fixes it: write the type, `(({name}: T) ∈ …)`"
                    );
                    &bounded_note
                } else if let Some(origin) = self.attempt.store.meta_origin(m) {
                    // The call that made the unknown, and its parameter.
                    origin_note =
                        (rows::never_performed_note(self, m)).unwrap_or_else(|| origin.to_string());
                    &origin_note
                } else if matches!(self.unit.module.phase, Phase::Signature | Phase::Header) {
                    // A `_` in a declaration's type is checked before its
                    // body, so no argument or body can fill it (SW-2850).
                    "a `_` in a declaration's type must be worked out from the type alone, \
                     since the header is checked before the body: write the type here"
                } else if written {
                    "nothing around it says what this is, only what type it has: write it, or \
                     write `?` here to see what's needed"
                } else {
                    "supply it explicitly with `f [x := …]`, or add a type annotation"
                };
                let title = match written {
                    true => "can't work out what `_` stands for",
                    false => "can't work out an implicit argument",
                };
                let unsolved = Diagnostic::error("E-UNSOLVED", title);
                // A record literal before it whose type was only chosen at
                // the end, from its field names: what came after it needed
                // the type sooner (SW-946).
                let late = self
                    .attempt
                    .defaulted_records
                    .borrow()
                    .iter()
                    .rev()
                    .find(|(at, _)| at.file == span.file && at.start < span.start)
                    .cloned();
                match late {
                    Some((at, name)) => unsolved
                        .with_label(
                            at,
                            format!(
                                "this record literal's type, `{name}`, was only worked out at \
                                 the end, from its field names"
                            ),
                        )
                        .with_label(span, "and so this couldn't be worked out")
                        .with_note(format!(
                            "what uses the literal needed its type sooner: give it where the \
                             literal is made, as in `({{ … }}: {name})`, or annotate the `let` \
                             it's bound to"
                        )),
                    None => unsolved
                        .with_label(span, "the compiler couldn't work out what goes here")
                        .with_note(note),
                }
            }
        }
    }

    fn test(&mut self, name: &str, expr: &Expr, span: Span) -> Result<()> {
        self.unit.module.phase = Phase::Body;
        // A test's name is unique in its namespace in a project, and in the
        // session for a file.
        let from = if self.unit.module.closure.is_some() {
            self.unit.module.first_test
        } else {
            0
        };
        // To the read recorder, one question of this name: the tests are
        // the namespace's, so the rows before `from` aren't asked about.
        crate::reads::note(|| crate::reads::Ask::Test(name.to_string()), || [0; 32]);
        let tests = self.tables.tests.rows_unrecorded();
        if let Some(earlier) = tests[from..].iter().find(|t| t.name == name) {
            return Err(duplicate(
                span,
                format!("there's already a test called \"{name}\""),
                Some((earlier.span, "first defined here")),
                None,
            ));
        }
        if self.kernel.env.registry().data(Builtin::Bool).is_none() {
            return Err(
                error("E-UNKNOWN-NAME", span, "tests need the prelude's `Bool`")
                    .with_kind(Kind::UnknownName),
            );
        }
        let label: Name = if self.unit.loading_prelude {
            format!("test \"{name}\"")
        } else {
            format!("{}test \"{name}\"", self.root())
        }
        .into();
        let checked = self.test_body(&label, expr, span)?;
        let test_body::Checked {
            body, probe, ty, ..
        } = checked;
        *self.decl.sides_capture.borrow_mut() = SidesCapture::default();
        self.decl.local_helpers.clear();
        let id = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &label,
            &ty,
            false,
            false,
            span,
        )?;
        if let Some(item) = self.unit.module.item {
            self.unit.module.note_def(id, item);
        }
        let defined = kernel::define_def(&mut self.kernel, &self.tables, id, &body);
        let unfinished = match &defined {
            Err(d) if d.kind == Kind::OpenGoal => self.unfinished_use(id).or_else(|| {
                // A dependency from another namespace isn't one of this
                // module's items; name the first unfinished declaration the
                // test's body mentions.
                body.subterms().find_map(|(term, _)| match term {
                    Term::Def(other)
                        if *other != id
                            && self
                                .tables
                                .is_unfinished(stitchwort_core::globals::HashKey::Def(*other)) =>
                    {
                        Some(self.kernel.def(*other).name().to_string())
                    }
                    _ => None,
                })
            }),
            // Checked assuming an open goal holds: named as before, or by
            // the declaration the goal is in.
            Ok(()) => self
                .goal_relied_on(id)
                .and_then(|a| self.unfinished_use(id).or_else(|| self.assumption_owner(a))),
            _ => None,
        };
        let hidden_imports = match self.unit.module.item {
            Some(item) => self.hidden_import_notes(&[item]),
            None => Vec::new(),
        };
        let test = TestDecl {
            library: self.unit.loading_prelude,
            name: name.to_string(),
            namespace: self.unit.module.namespace.clone().unwrap_or_default(),
            def: id,
            span,
            probe: Some(probe),
            unfinished,
            hidden_imports,
        };
        match defined {
            Ok(()) => self.tables.tests.push(test),
            Err(d) => {
                // A test that uses an unfinished declaration is still a
                // test: `stitchwort test` fails it, naming the `?` (SW-2909).
                if d.kind == Kind::OpenGoal {
                    self.tables.tests.push(test);
                }
                return Err(d);
            }
        }
        Ok(())
    }

    /// Whether a handler can resume some operation of the ability just
    /// declared: whether some operation's result isn't a type with no
    /// constructors (an ability has at least one operation: none is
    /// `E-PARSE`).
    /// `res` is its result function, `op_data` its operations' type, with
    /// `params` parameters and `ops` operations.
    ///
    /// The result is read as the kernel computes it with the parameters
    /// and the argument unknown, so an alias of `Empty` counts and an
    /// opaque definition that is `Empty` inside doesn't: nothing outside
    /// it can tell. The type must have no constructors at all, so
    /// `Fin 0` doesn't count either, nor `Throw`-like `op: () → {A t} t`
    /// at an empty `t`: an ability sorts in one place whatever its
    /// arguments.
    fn some_operation_resumes(
        &self,
        res: DefId,
        op_data: DataId,
        params: usize,
        ops: usize,
    ) -> Result<bool> {
        for op in 0..ops {
            let answer = self.operation_answers(res, op_data, params, op)?;
            if !answer.is_some_and(|d| self.kernel.data(d).ctors().is_empty()) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The data type that operation `op` of an ability answers with a value
    /// of, if its answer is of one: `res` and `op_data` are the ability's
    /// ([`effects::AbilityInfo`]), which has `params` parameters.
    pub(crate) fn operation_answers(
        &self,
        res: DefId,
        op_data: DataId,
        params: usize,
        op: usize,
    ) -> Result<Option<DataId>> {
        // The variables stand for the parameters and the operation's
        // argument, and only the head of the result is read: nothing
        // compares them with a proof, so they carry no mark.
        let g = self.ev();
        let mut result_of = eval(&g, &[], &Term::Def(res))?;
        for level in 0..params {
            result_of = stitchwort_core::value::apply(&g, result_of, Value::var_unmarked(level))?;
        }
        let performed = eval(
            &g,
            &[Value::var_unmarked(params)],
            &Term::ctor(op_data, op, vec![Term::Var(0)]),
        )?;
        let result = stitchwort_core::value::apply(&g, result_of, performed)?;
        Ok(match stitchwort_core::value::force(&g, result)? {
            Value::Data(id, _) => Some(id),
            _ => None,
        })
    }

    /// `ability A params where op : X -> {A params} Y …`, as three generated
    /// declarations (see `effects`): the data type of its operations
    /// (constructors `A.op`), `A.res` giving each operation's result type,
    /// and the eliminator `A.elim` that handlers use.
    fn ability(&mut self, decl: &Decl) -> Result<()> {
        let done = self.generating_unsealed(|e| e.ability_generated(decl));
        // The type of its operations is declared before what they give is
        // read, so the name may mean that type: its uses report a failure.
        if done.is_err()
            && let Decl::Ability { name, .. } = decl
            && let Ok(key) = self.declaration_key(name)
            && let Some((Global::Data(_), at)) = self.scope.get(&key)
            && at == name.span
        {
            (self.scope).set_global(&key, |global| *global = Global::Failed);
        }
        done
    }

    fn ability_generated(&mut self, decl: &Decl) -> Result<()> {
        use ast::{Binder, CtorDecl, Expr};
        let Decl::Ability {
            name: ability,
            params,
            ops,
            span,
        } = decl
        else {
            unreachable!()
        };
        if ability.text == scope::STD && !self.unit.loading_prelude {
            return Err(derive::named_std("an ability", ability.span));
        }
        let ability_key = self.check_new_name(ability)?;
        let n = |text: String| ast::Name { text, span: *span };
        let var = |text: &str| Expr::Var(n(text.to_string()));
        let apps = |head: Expr, args: Vec<Expr>| {
            args.into_iter()
                .fold(head, |f, a| Expr::App(Box::new(f), Box::new(a)))
        };
        let param_names: Vec<ast::Name> = params.iter().map(|b| b.name.clone()).collect();
        let applied = apps(
            var(&ability.text),
            param_names.iter().map(|p| var(&p.text)).collect(),
        );

        // Each operation is `x : A -> {Ability params} B`.
        let mut sigs = Vec::new();
        // The ability as each operation's row names it.
        let mut own_rows: Vec<ast::Name> = Vec::new();
        for (op, ty) in ops {
            self.check_new_key(&Self::member_key(&ability_key, &op.text), op)?;
            let bad = || {
                error(
                    "E-ABILITY",
                    ty.span(),
                    format!(
                        "an operation's type must be `A -> {{{} …}} B`",
                        ability.text
                    ),
                )
                .with_kind(Kind::Ability)
            };
            let (x, dom, row, cod) = match ty {
                Expr::Arrow(a, b) => match b.as_ref() {
                    Expr::Effect(row, cod) => (None, a.as_ref(), row, cod.as_ref()),
                    _ => return Err(bad()),
                },
                Expr::Pi {
                    name,
                    implicit: false,
                    dom,
                    cod,
                    ..
                } => match cod.as_ref() {
                    Expr::Effect(row, cod) => (Some(name.clone()), dom.as_ref(), row, cod.as_ref()),
                    _ => return Err(bad()),
                },
                _ => return Err(bad()),
            };
            let head = row.abilities.first().map(|mut h| {
                while let Expr::App(f, _) = h {
                    h = f;
                }
                h
            });
            let only_self = row.tail.is_none()
                && row.abilities.len() == 1
                && matches!(head, Some(Expr::Var(v)) if v.text == ability.text);
            if let Some(Expr::Var(v)) = head
                && only_self
            {
                // Noted once the ability is declared, as a use of it.
                own_rows.push(v.clone());
            }
            if !only_self {
                return Err(error(
                    "E-ABILITY",
                    row.span,
                    format!(
                        "an operation of `{}` performs just `{}`",
                        ability.text, ability.text
                    ),
                )
                .with_kind(Kind::Ability));
            }
            // Its argument and result can't use the ability itself: that's
            // Landin's knot (`Cell` in DESIGN.md §8).
            for (part, what) in [(dom, "argument"), (cod, "result")] {
                if mentions_ability(part, &ability.text) {
                    return Err(error(
                        "E-ABILITY",
                        part.span(),
                        format!(
                            "an operation's {what} can't perform `{}` itself",
                            ability.text
                        ),
                    )
                    .with_kind(Kind::Ability)
                    .with_note(
                        "storing or returning a computation that uses the same ability could \
                         loop forever (Landin's knot)",
                    ));
                }
            }
            sigs.push((op.clone(), x, dom.clone(), cod.clone()));
        }
        // Each operation's constructor has a name source can't write, so the
        // operation's own name is free for the operation (`State.get`).
        let ctor_name = |op: &ast::Name| n(format!("%{}", op.text));
        let ctor_ref = |op: &ast::Name| n(format!("{}.%{}", ability.text, op.text));
        let x_name = |x: &Option<ast::Name>| x.clone().unwrap_or_else(|| n("x".into()));

        // type A params : Type = | A.op (x : X) …
        let data_decl = Decl::Data {
            name: ability.clone(),
            params: params.clone(),
            auto_params: vec![false; params.len()],
            indices: Vec::new(),
            sort: None,
            ctors: sigs
                .iter()
                .map(|(op, x, dom, _)| CtorDecl {
                    attrs: Vec::new(),
                    name: ctor_name(op),
                    fields: vec![Binder {
                        name: x_name(x),
                        ty: dom.clone(),
                        attrs: Vec::new(),
                    }],
                    implicit: Vec::new(),
                    defaults: Vec::new(),
                    result: None,
                    braced: false,
                })
                .collect(),
            record: false,
            interface: false,
            new_type: None,
            is_abstract: false,
            attrs: Vec::new(),
            span: *span,
        };
        self.data(&data_decl)?;
        let Some((Global::Data(op_data), _)) = self.scope.get(&ability_key) else {
            unreachable!("just declared");
        };

        // A.res : (params) -> A params -> Type
        let res_name = n(format!("{}.%res", ability.text));
        let mut res_ty = Expr::Arrow(Box::new(applied.clone()), Box::new(Expr::Type(0, *span)));
        for binder in params.iter().rev() {
            res_ty = Expr::Pi {
                name: binder.name.clone(),
                implicit: false,
                auto: false,
                dom: Box::new(binder.ty.clone()),
                cod: Box::new(res_ty),
                span: *span,
            };
        }
        let res_sig = Decl::Signature {
            name: res_name.clone(),
            ty: res_ty,
            theorem: false,
            export: false,
            synonym: false,
            instance: false,
            decreasing: None,
            opaque: false,
            unfolding: Vec::new(),
            defaults: Vec::new(),
            attrs: Vec::new(),
            syntax_error: None,
            span: *span,
        };
        let res_eqs: Vec<Decl> = sigs
            .iter()
            .map(|(op, x, _, cod)| {
                let mut patterns: Vec<Pattern> = param_names
                    .iter()
                    .map(|p| Pattern::Var(p.clone()))
                    .collect();
                patterns.push(Pattern::Ctor(
                    ctor_ref(op),
                    vec![Pattern::Var(x_name(x))],
                    *span,
                ));
                Decl::Equation {
                    guard: None,
                    name: res_name.clone(),
                    patterns,
                    rhs: Some(cod.clone()),
                    arm: None,
                    span: *span,
                }
            })
            .collect();
        self.definition(&res_sig, &res_eqs)?;
        let Some((Global::Def(res), _)) = self.scope.get(&Self::member_key(&ability_key, "%res"))
        else {
            unreachable!("just defined");
        };

        // A.elim : [params] -> [r : Type] -> ((x : X) -> (Y -> r) -> r) -> … ->
        //   (o : A params) -> (A.res params o -> r) -> r
        let elim_name = n(format!("{}.%elim", ability.text));
        let r = || var("%r");
        let clause = |i: usize| format!("%clause{i}");
        let res_of_o = apps(
            var(&res_name.text),
            param_names
                .iter()
                .map(|p| var(&p.text))
                .chain([var("%o")])
                .collect(),
        );
        let mut elim_ty = Expr::Pi {
            name: n("%o".into()),
            implicit: false,
            auto: false,
            dom: Box::new(applied.clone()),
            cod: Box::new(Expr::Arrow(
                Box::new(Expr::Arrow(Box::new(res_of_o), Box::new(r()))),
                Box::new(r()),
            )),
            span: *span,
        };
        for (i, (_, x, dom, cod)) in sigs.iter().enumerate().rev() {
            let k_ty = Expr::Arrow(Box::new(cod.clone()), Box::new(r()));
            let clause_ty = Expr::Pi {
                name: x_name(x),
                implicit: false,
                auto: false,
                dom: Box::new(dom.clone()),
                cod: Box::new(Expr::Arrow(Box::new(k_ty), Box::new(r()))),
                span: *span,
            };
            elim_ty = Expr::Pi {
                name: n(clause(i)),
                implicit: false,
                auto: false,
                dom: Box::new(clause_ty),
                cod: Box::new(elim_ty),
                span: *span,
            };
        }
        elim_ty = Expr::Pi {
            name: n("%r".into()),
            implicit: true,
            auto: false,
            dom: Box::new(Expr::Type(0, *span)),
            cod: Box::new(elim_ty),
            span: *span,
        };
        for binder in params.iter().rev() {
            elim_ty = Expr::Pi {
                name: binder.name.clone(),
                implicit: true,
                auto: false,
                dom: Box::new(binder.ty.clone()),
                cod: Box::new(elim_ty),
                span: *span,
            };
        }
        let elim_sig = Decl::Signature {
            name: elim_name.clone(),
            ty: elim_ty,
            theorem: false,
            export: false,
            synonym: false,
            instance: false,
            decreasing: None,
            opaque: false,
            unfolding: Vec::new(),
            defaults: Vec::new(),
            attrs: Vec::new(),
            syntax_error: None,
            span: *span,
        };
        let elim_eqs: Vec<Decl> = sigs
            .iter()
            .enumerate()
            .map(|(i, (op, x, _, _))| {
                let mut patterns: Vec<Pattern> = (0..sigs.len())
                    .map(|j| Pattern::Var(n(clause(j))))
                    .collect();
                patterns.push(Pattern::Ctor(
                    ctor_ref(op),
                    vec![Pattern::Var(x_name(x))],
                    *span,
                ));
                patterns.push(Pattern::Var(n("%k".into())));
                Decl::Equation {
                    guard: None,
                    name: elim_name.clone(),
                    patterns,
                    rhs: Some(apps(var(&clause(i)), vec![var(&x_name(x).text), var("%k")])),
                    arm: None,
                    span: *span,
                }
            })
            .collect();
        self.definition(&elim_sig, &elim_eqs)?;
        let Some((Global::Def(elim), _)) = self.scope.get(&Self::member_key(&ability_key, "%elim"))
        else {
            unreachable!("just defined");
        };

        let resumes = self.some_operation_resumes(res, op_data, params.len(), sigs.len())?;
        let path = (self.unit.path(&scope::display(&ability_key).into())).to_string();
        let index = self.tables.abilities.len();
        self.tables.abilities.push(effects::AbilityInfo {
            name: scope::display(&ability_key).to_string(),
            op_data,
            res,
            elim,
            ops: sigs.iter().map(|(op, ..)| op.text.clone()).collect(),
            order: effects::RowOrder {
                resumes,
                outside_library: !ability_key.starts_with("Std."),
                path: self.options.row_names.get(&path).cloned().unwrap_or(path),
            },
        });
        self.scope
            .insert(&ability_key, Global::Ability(index), ability.span, false);
        for (i, (op, ..)) in sigs.iter().enumerate() {
            let key = Self::member_key(&ability_key, &op.text);
            self.scope.insert(&key, Global::Op(index, i), op.span, true);
        }
        for name in &own_rows {
            self.note_name(name);
        }
        Ok(())
    }

    /// The key a declaration named `n` gets, if it's free.
    fn check_new_name(&self, n: &ast::Name) -> Result<String> {
        let key = self.declaration_key(n)?;
        self.check_new_key(&key, n)?;
        Ok(key)
    }

    fn check_new_key(&self, key: &str, n: &ast::Name) -> Result<()> {
        // A qualified name's last part can be a keyword: `def Shape.match`
        // lexes as one name, but no reference can call it, since `s.match`
        // reads `match` as the keyword. The parser accepts it so that both
        // formatters can format the line; a field named `match` is refused
        // by the parser itself.
        if n.text.rsplit('.').next() == Some("match") {
            let len = u32::try_from("match".len()).expect("small");
            let span = Span {
                start: n.span.end - len,
                ..n.span
            };
            return Err(error(
                "E-PARSE",
                span,
                "expected a name, but found the keyword `match`",
            )
            .with_note("`match` is a keyword, so it can't be used as a name"));
        }
        if self.is_reserved(&n.text) {
            return Err(duplicate(
                n.span,
                format!("`{}` is built in and can't be redefined", n.text),
                None,
                None,
            ));
        }
        // `f.eq3`, `f.eq3.or1`, … are the names of `f`'s generated
        // equations (D2176).
        if let Some((owner, suffix)) = equations::reserved_suffix(key) {
            let is_def = match self.scope.get(owner) {
                Some((Global::Def(_), _)) => true,
                Some((Global::Pending(_, library::PendingKind::Def), _)) => true,
                Some((Global::Unchecked(item), _)) => {
                    matches!(
                        self.unit.module.items.get(item).map(|i| i.kind),
                        Some(module::Kind::Def)
                    )
                }
                _ => false,
            };
            if is_def && suffix == "induct" {
                let owner = scope::display(owner);
                return Err(duplicate(
                    n.span,
                    format!(
                        "`{}` is the name of `{owner}`'s generated functional induction",
                        n.text
                    ),
                    None,
                    Some(format!(
                        "a recursive definition gets `{owner}.induct`, an induction principle \
                         with a case for each of its equations; the name is reserved for it. \
                         Give this declaration another name"
                    )),
                ));
            }
            if is_def {
                let owner = scope::display(owner);
                return Err(duplicate(
                    n.span,
                    format!(
                        "`{}` is the name of one of `{owner}`'s generated equations",
                        n.text
                    ),
                    None,
                    Some(format!(
                        "each arm of a definition gets an equation `{owner}.eqK` (and `.eqK.orN` \
                         for an or-pattern's alternatives); `{suffix}` is reserved for it. Give \
                         this declaration another name"
                    )),
                ));
            }
        }
        // Claimed for this declaration when the module's names were
        // collected.
        if let Some((Global::Unchecked(item), _)) = self.scope.get(key)
            && self.unit.module.in_current(item)
        {
            return Ok(());
        }
        if let Some((global, previous)) = self.scope.get(key) {
            let note = self.generated_accessor(key, global);
            return Err(duplicate(
                n.span,
                format!("`{}` is already defined", n.text),
                Some((previous, "first defined here")),
                note,
            ));
        }
        Ok(())
    }

    /// If `global`, at `key`, is a data type's generated accessor for a
    /// shared field `T.f` (docs/proposals/variant-fields.md §5.4): the note
    /// saying so, for the error when a declaration takes its name.
    fn generated_accessor(&self, key: &str, global: Global) -> Option<String> {
        let Global::Def(id) = global else {
            return None;
        };
        let (owner, field) = key.rsplit_once('.')?;
        let Some((Global::Data(d), _)) = self.scope.get(owner) else {
            return None;
        };
        let data = self.kernel.data(d);
        if self.kernel.def(id).span() != data.span() || data.record() {
            return None;
        }
        let ctors: Vec<String> = data
            .ctors()
            .iter()
            .map(|c| format!("`{}`", c.name))
            .collect();
        let every = if ctors.len() == 1 {
            format!("its constructor {} has", ctors[0])
        } else {
            format!("every constructor ({}) has", ctors.join(", "))
        };
        Some(format!(
            "`{field}` is a shared field of `{}`: {every} it, so `{}` is generated; delete \
             this definition and use the field",
            scope::display(owner),
            scope::display(key)
        ))
    }

    /// A data type on its own (one in a component of its own, or one an
    /// ability generates).
    fn data(&mut self, decl: &Decl) -> Result<()> {
        let item = self.unit.module.item;
        match self.data_group(&[(item, decl)]).into_iter().next() {
            Some((_, d)) => Err(d),
            None => Ok(()),
        }
    }

    /// A group of data types whose constructors may mention each other (or
    /// one data type), each with the module item that declares it: every
    /// header, then every constructor, then the kernel admits them together,
    /// or none of them (docs/proposals/mutual-recursion.md §5.4). Members
    /// must have the same parameters and universe, which the kernel checks
    /// once, for the whole group. The diagnostics, each with the item it's
    /// about.
    pub(crate) fn data_group(
        &mut self,
        members: &[(Option<usize>, &Decl)],
    ) -> Vec<(Option<usize>, Diagnostic)> {
        let mut out = Vec::new();
        let mut headers = Vec::new();
        let mut member_indices = Vec::new();
        for &(item, decl) in members {
            if item.is_some() {
                self.unit.module.item = item;
            }
            match self.declaring_type(decl, |e| e.stated_further(|e| e.data_header(decl))) {
                Ok((params, indices, sort)) => {
                    headers.push((params, sort));
                    member_indices.push(indices);
                }
                Err(d) => out.push((item, self.explain_taken_name(decl, d))),
            }
        }
        if !out.is_empty() {
            return out;
        }
        let ((params, sort), first) = (headers[0].clone(), members[0].1);
        for (&(item, decl), header) in members.iter().zip(&headers).skip(1) {
            if let Err(d) = self.same_header(first, &headers[0], decl, header) {
                out.push((item, d));
            } else if let Err(d) = Self::same_auto_params(first, decl) {
                out.push((item, d));
            }
        }
        if !out.is_empty() {
            return out;
        }
        let names: Vec<kernel::DataDecl> = members
            .iter()
            .zip(member_indices)
            .map(|(&(_, decl), indices)| match decl {
                Decl::Data {
                    name: n,
                    span,
                    record,
                    ..
                } => {
                    let name: Name = self
                        .declaration_key(n)
                        .map_or_else(|_| name(n), |k| scope::display(&k).into());
                    kernel::DataDecl {
                        path: self.unit.path(&name),
                        name,
                        span: *span,
                        record: *record,
                        indices,
                    }
                }
                _ => unreachable!(),
            })
            .collect();
        let ids = match kernel::declare_indexed_data_group(&mut self.kernel, params, sort, names) {
            Ok(ids) => ids,
            Err(d) => return vec![(members[0].0, d)],
        };
        // Every member can be mentioned in fields now, as a type. None has
        // constructors until the kernel admits them all.
        let owner = self.module_owner();
        let mut group_interfaces = Vec::new();
        for (&(_, decl), d) in members.iter().zip(&ids) {
            kernel::mark_auto_params(&mut self.kernel, *d, Self::data_auto_params(decl));
            self.tables
                .data_owners
                .insert(&self.session.owners, *d, owner.clone());
            if let Decl::Data {
                interface: true, ..
            } = decl
            {
                // Dictionaries are folded by name and compared by instance:
                // no record eta (D2502).
                kernel::mark_no_eta(&mut self.kernel, *d);
                group_interfaces.push(*d);
            }
            if let Decl::Data { name: n, .. } = decl
                && let Ok(key) = self.declaration_key(n)
            {
                self.scope.insert(&key, Global::Data(*d), n.span, false);
            }
        }
        let mut defined = Vec::new();
        for (&(item, decl), d) in members.iter().zip(&ids) {
            if item.is_some() {
                self.unit.module.item = item;
            }
            match self.declaring_type(decl, |e| {
                e.stated_further(|e| e.data_ctors(decl, *d, &group_interfaces))
            }) {
                Ok(ctors) => defined.push((*d, ctors)),
                Err(d) => out.push((item, self.explain_taken_name(decl, d))),
            }
        }
        if !out.is_empty() {
            self.fail_data_names(members);
            return out;
        }
        if members[0].0.is_some() {
            self.unit.module.item = members[0].0;
        }
        // Each constructor's fields, kept for a better message if the kernel
        // finds a member used inside a quotient (R10).
        let fields: Vec<Vec<(Name, Term, Span)>> = defined
            .iter()
            .flat_map(|(_, ctors)| ctors.iter().map(|c| c.fields.clone()))
            .collect();
        if let Err(d) = kernel::define_data_group(&mut self.kernel, defined) {
            let params: Vec<Name> = self
                .kernel
                .data(ids[0])
                .params()
                .iter()
                .map(|(x, _)| x.clone())
                .collect();
            // `Map` isn't loaded in a program that only reaches `Map.Raw`.
            let data = |key| match self.scope.get(key) {
                Some((Global::Data(d), _)) => Some(d),
                _ => None,
            };
            let holders: Vec<_> = ["Std.Map", "Std.Map.Raw"]
                .into_iter()
                .filter_map(data)
                .collect();
            let maps = data("Std.Map.Tree").map(|tree| (holders.as_slice(), tree));
            let d = quot::recursive_through_quotient(&self.ev(), &ids, &params, &fields, maps, &d)
                .unwrap_or(d);
            self.fail_data_names(members);
            return vec![(members[0].0, d)];
        }
        for (&(item, decl), d) in members.iter().zip(&ids) {
            if item.is_some() {
                self.unit.module.item = item;
            }
            self.warn_if_no_values(decl, *d);
        }
        // Each with its own item, so that what it derives is checked against
        // its own module's instances; the group's instances are derived with
        // the last.
        let mut admitted = Vec::new();
        for (&(item, decl), d) in members.iter().zip(&ids) {
            if item.is_some() {
                self.unit.module.item = item;
            }
            let generated = match self.is_abstract_decl(decl) {
                true => self.after_data(decl, *d),
                false => self.generating_unsealed(|e| e.after_data(decl, *d)),
            };
            match generated {
                Ok(()) => admitted.push((item, decl, *d)),
                Err(e) => out.push((item, e)),
            }
        }
        // Fields' defaults (docs/proposals/named-arguments.md §5.1) may use
        // what was derived for any type of the group, and any of its
        // constructors, so they wait until every type is done.
        for (item, decl, d) in admitted {
            if item.is_some() {
                self.unit.module.item = item;
            }
            let defaults = match self.is_abstract_decl(decl) {
                true => self.field_defaults(decl, d),
                false => self.generating_unsealed(|e| e.field_defaults(decl, d)),
            };
            if let Err(e) = defaults {
                out.push((item, e));
            }
        }
        if members[0].0.is_some() {
            self.unit.module.item = members[0].0;
        }
        out
    }

    /// A data group that was declared but not admitted has no constructors
    /// (a record, no field list), so its names stop meaning anything: uses
    /// report that they refer to something that failed.
    fn fail_data_names(&mut self, members: &[(Option<usize>, &Decl)]) {
        for (_, decl) in members {
            if let Decl::Data { name: n, .. } = decl
                && let Ok(key) = self.declaration_key(n)
            {
                self.scope
                    .set_global(&key, |global| *global = Global::Failed);
            }
        }
    }

    /// Elaborates a data type's parameters and universe.
    #[allow(clippy::type_complexity)]
    fn data_header(&mut self, decl: &Decl) -> Result<(Vec<(Name, Term)>, Vec<(Name, Term)>, Sort)> {
        let Decl::Data {
            name: data_name,
            params,
            auto_params,
            indices,
            sort,
            record,
            span,
            ..
        } = decl
        else {
            unreachable!()
        };
        self.check_new_name(data_name)?;
        self.clear_metas();
        self.unit.module.phase = Phase::Header;
        let mut cx = Ctx::new(self, *span);
        let mut checked = Vec::new();
        for (binder, auto) in params.iter().zip(auto_params) {
            let (ty, _) = check_type(&mut cx, &binder.ty)?;
            if *auto {
                let interface = matches!(
                    decl,
                    Decl::Data {
                        interface: true,
                        ..
                    }
                );
                self.check_data_auto(&mut cx, binder, &ty, interface)?;
            }
            let ty = self.finish(&ty, cx.level())?;
            let value = cx.eval(&ty)?;
            checked.push((name(&binder.name), ty));
            cx.bind(&binder.name.text, value);
        }
        // The indices, in the context of the parameters (docs/proposals/indexed-families.md).
        if *record && let Some((_, ty)) = indices.first() {
            return Err(
                error("E-RECORD-INDICES", ty.span(), "a record can't have indices")
                    .with_note("declare it with `|` and a constructor instead of `{ … }`"),
            );
        }
        let mut checked_indices = Vec::new();
        let mut index_sorts = Vec::new();
        for (k, (x, written)) in indices.iter().enumerate() {
            let (ty, s) = check_type(&mut cx, written)?;
            index_sorts.push((s, written.span()));
            let ty = self.finish(&ty, cx.level())?;
            let value = cx.eval(&ty)?;
            let x: Name = x.as_ref().map_or_else(|| format!("i{k}").into(), name);
            cx.bind(&x, value);
            checked_indices.push((x, ty));
        }
        let sort = match sort {
            // An interface over a type constructor holds polymorphic
            // fields, so it's in `Type 1` (lawful-monad.md §4.5 item 1).
            None if matches!(
                decl,
                Decl::Data {
                    interface: true,
                    ..
                }
            ) && checked
                .first()
                .is_some_and(|(_, ty)| crate::interfaces::is_type_former(ty)) =>
            {
                Sort::Type(1)
            }
            None => Sort::Type(0),
            Some(e) => {
                let mut cx = Ctx::new(self, e.span());
                match check_type(&mut cx, e)?.0.strip_loc() {
                    Term::Sort(s) => *s,
                    _ => {
                        return Err(error(
                            "E-NOT-A-SORT",
                            e.span(),
                            "expected `Type`, `Type n` or `Prop`",
                        ));
                    }
                }
            }
        };
        if let Decl::Data {
            interface: true, ..
        } = decl
        {
            self.check_interface_header(decl, &checked, sort)?;
        }
        // No large indices (D142): an index's type fits the universe, as a
        // field's must. (The kernel checks it too.)
        if let Some((s, at)) = index_sorts.iter().find(|(s, _)| !s.fits_in(sort)) {
            let show = |s: &Sort| pretty::term(&self.ev(), &[], &Term::Sort(*s));
            return Err(error(
                "E-UNIVERSE",
                *at,
                format!(
                    "this index is too large for `{}`: its type is in `{}`, but `{}` is in `{}`",
                    data_name.text,
                    show(s),
                    data_name.text,
                    show(&sort)
                ),
            )
            .with_note(
                "an index's type must fit in the data type's universe, as a field's must: a \
                 type indexed by types lives one universe up, as in `Ty: Type -> Type 1`",
            ));
        }
        Ok((checked, checked_indices, sort))
    }

    /// Whether data type `decl` has the same parameters (names and types) and
    /// universe as `first`, which it's defined together with. The kernel
    /// takes one telescope for the whole group, so this is only for a clear
    /// error.
    fn same_header(
        &self,
        first: &Decl,
        (first_params, first_sort): &(Vec<(Name, Term)>, Sort),
        decl: &Decl,
        (params, sort): &(Vec<(Name, Term)>, Sort),
    ) -> Result<()> {
        let (
            Decl::Data {
                name: first_name, ..
            },
            Decl::Data { name: n, .. },
        ) = (first, decl)
        else {
            unreachable!()
        };
        let g = &self.ev();
        let show_params = |params: &[(Name, Term)]| {
            if params.is_empty() {
                return "no parameters".to_string();
            }
            let mut names: Vec<Name> = Vec::new();
            let mut shown = Vec::new();
            for (x, ty) in params {
                shown.push(format!("({x}: {})", pretty::term(g, &names, ty)));
                names.push(x.clone());
            }
            shown.join(" ")
        };
        let mut same = params.len() == first_params.len();
        let mut env = Vec::new();
        for ((x, ty), (y, first_ty)) in params.iter().zip(first_params) {
            if !same {
                break;
            }
            let level = env.len();
            let (a, b) = (eval(g, &env, ty)?, eval(g, &env, first_ty)?);
            same = x == y && stitchwort_core::value::conv(g, level, &a, &b)?;
            env.push(Value::var_unmarked(level));
        }
        if !same {
            return Err(Diagnostic::error(
                "E-MUTUAL-PARAMETERS",
                format!(
                    "`{}` and `{}` are defined together, so they must have the same parameters",
                    first_name.text, n.text
                ),
            )
            .with_label(n.span, format!("`{}` has {}", n.text, show_params(params)))
            .with_label(
                first_name.span,
                format!("`{}` has {}", first_name.text, show_params(first_params)),
            )
            .with_note(
                "data types that refer to each other share one list of parameters: write the \
                 same parameters, with the same names, for each",
            ));
        }
        if sort != first_sort {
            let show = |s: &Sort| pretty::term(g, &[], &Term::Sort(*s));
            return Err(Diagnostic::error(
                "E-MUTUAL-PARAMETERS",
                format!(
                    "`{}` and `{}` are defined together, so they must be in the same universe",
                    first_name.text, n.text
                ),
            )
            .with_label(n.span, format!("`{}` is in `{}`", n.text, show(sort)))
            .with_label(
                first_name.span,
                format!("`{}` is in `{}`", first_name.text, show(first_sort)),
            ));
        }
        Ok(())
    }

    /// Elaborates the constructors of data type `d`, declared from `decl`.
    /// `group_interfaces` are the members of its group that are interfaces.
    fn data_ctors(
        &mut self,
        decl: &Decl,
        d: DataId,
        group_interfaces: &[DataId],
    ) -> Result<Vec<kernel::CtorDecl>> {
        let Decl::Data {
            name: data_name,
            ctors,
            span,
            interface,
            ..
        } = decl
        else {
            unreachable!()
        };
        let data_key = self.declaration_key(data_name)?;
        self.unit.module.phase = Phase::Fields;
        let mut core_ctors = Vec::new();
        for (c, ctor) in ctors.iter().enumerate() {
            self.check_new_key(&Self::member_key(&data_key, &ctor.name.text), &ctor.name)?;
            if let Some(earlier) = ctors[..c].iter().find(|e| e.name.text == ctor.name.text) {
                return Err(duplicate(
                    ctor.name.span,
                    format!("`{}` is already defined", ctor.name.text),
                    Some((earlier.name.span, "first defined here")),
                    None,
                ));
            }
            // With indices, a result type or implicit fields
            // (docs/proposals/indexed-families.md §7.1).
            if !self.kernel.data(d).indices().is_empty()
                || ctor.result.is_some()
                || ctor.implicit.contains(&true)
            {
                core_ctors.push(self.family_ctor(d, ctor, *span)?);
                continue;
            }
            self.clear_metas();
            let mut cx = Ctx::new(self, *span);
            for (x, ty) in self.kernel.data(d).params() {
                let value = cx.eval(ty)?;
                cx.bind(x, value);
            }
            let mut fields = Vec::new();
            for (k, binder) in ctor.fields.iter().enumerate() {
                if let Some(earlier) = ctor.fields[..k]
                    .iter()
                    .map(|b| &b.name)
                    .find(|e| binder.name.text == e.text)
                {
                    return Err(duplicate(
                        binder.name.span,
                        format!("there's already a field `{}`", earlier.text),
                        Some((earlier.span, "first declared here")),
                        None,
                    ));
                }
                let (ty, _) = check_type(&mut cx, &binder.ty)
                    .map_err(|e| unbound_type_variable(e, &data_name.text))?;
                let n = &binder.name;
                let ty = self.finish(&ty, cx.level())?;
                let value = cx.eval(&ty)?;
                if *interface {
                    self.check_interface_field(d, group_interfaces, n, &value)?;
                }
                fields.push((name(n), ty, binder.ty.span()));
                cx.bind(&n.text, value);
            }
            core_ctors.push(kernel::CtorDecl {
                name: name(&ctor.name),
                fields,
                result: Vec::new(),
                implicit: Vec::new(),
                braced: ctor.braced,
            });
        }
        Ok(core_ctors)
    }

    /// `W-NO-VALUES` (SW-4965): every constructor of `d` has a field whose
    /// type is `d` itself, so a value would have to contain a value of the
    /// same type and none can be built. Only direct self-reference counts: a
    /// field under another type former (`List (Co a)`), a function returning
    /// `Co a` or a mutual member is left alone. The type is still accepted.
    fn warn_if_no_values(&mut self, decl: &Decl, d: DataId) {
        let Decl::Data {
            name: data_name,
            ctors,
            ..
        } = decl
        else {
            return;
        };
        let data = self.kernel.data(d);
        if !data.indices().is_empty()
            || data.ctors().is_empty()
            || ctors.len() != data.ctors().len()
        {
            return;
        }
        let mut spans = Vec::new();
        for (ctor, core) in ctors.iter().zip(data.ctors()) {
            let found = core
                .fields
                .iter()
                .zip(&ctor.fields)
                .find(|((_, ty), _)| matches!(ty.strip_loc(), Term::Data(e, _) if *e == d));
            match found {
                Some((_, binder)) => spans.push(binder.ty.span()),
                None => return,
            }
        }
        let record = data.record();
        let what = if record { "record" } else { "type" };
        let mut warning = Diagnostic::warning(
            "W-NO-VALUES",
            format!(
                "`{}` has no values: every {} needs a value of `{0}` first",
                data_name.text,
                if record { "value" } else { "constructor" },
            ),
        )
        .with_label(data_name.span, format!("this {what} can never be built"));
        for span in spans {
            warning =
                warning.with_label(span, format!("{} is needed here", a_type(&data_name.text)));
        }
        self.unit.warnings.push(warning.with_note(
            "a value is built from finitely many constructors, so a type whose every \
             constructor holds one of itself is empty. Give a constructor without that \
             field (an end case, as `Nil` is for a list), or, for an endless stream, a \
             function from the position: `Nat -> a`",
        ));
    }

    /// `W-CTOR-HIDES`: the constructor `name` (declared as `key`) is called
    /// what a constructor this file imports, or the prelude's, is called, so
    /// from here the short name means the new one (D3615: a constructor name
    /// has one meaning in a file). Only where the file writes the hidden
    /// constructor (`Option.None`): a file that redefines a library type on
    /// purpose and never reaches for the original has nothing to be warned
    /// about.
    fn warn_if_hides_constructor(&mut self, name: &ast::Name, key: &str) {
        if self.unit.loading_prelude || key.starts_with("Std.") {
            return;
        }
        let hidden = self.imported_constructors(&name.text);
        let hidden: Vec<String> = hidden
            .into_iter()
            .filter(|k| {
                let referenced = self.unit.module.referenced.contains(k);
                // The module's own items are what the warning reads (a
                // declaration below may be the one that writes the
                // constructor), so a record of this component must miss
                // when that changes (SW-6417).
                crate::reads::note(
                    || crate::reads::Ask::Referenced(k.clone()),
                    || crate::reads::answer_of([&[u8::from(referenced)][..]]),
                );
                referenced
            })
            .collect();
        if hidden.is_empty() {
            return;
        }
        let shown: Vec<String> = hidden
            .iter()
            .map(|k| format!("`{}`", scope::display(k)))
            .collect();
        let qualified = scope::display(key);
        self.unit.warnings.push(
            Diagnostic::warning(
                "W-CTOR-HIDES",
                format!(
                    "the constructor `{0}` hides {1} in this file",
                    name.text,
                    shown.join(" and ")
                ),
            )
            .with_label(
                name.span,
                format!(
                    "`{0}` here means `{qualified}`, not {1}",
                    name.text,
                    shown.join(" or ")
                ),
            )
            .with_note(format!(
                "a constructor name means one thing in a file: write {} for the hidden one. \
                 Better, rename `{qualified}`, or keep this type in a file that doesn't need \
                 the other",
                shown.join(" or "),
            )),
        );
    }

    /// Whether `decl` declares an `abstract type`.
    fn is_abstract_decl(&self, decl: &Decl) -> bool {
        matches!(
            decl,
            Decl::Data {
                is_abstract: true,
                ..
            }
        )
    }

    /// After a data type is admitted: registering builtins (in the prelude),
    /// and making its constructors' names refer to them.
    fn after_data(&mut self, decl: &Decl, d: DataId) -> Result<()> {
        let Decl::Data {
            name: data_name,
            ctors,
            ..
        } = decl
        else {
            unreachable!()
        };
        let data_key = self.declaration_key(data_name)?;
        for (c, ctor) in ctors.iter().enumerate() {
            let key = Self::member_key(&data_key, &ctor.name.text);
            self.warn_if_hides_constructor(&ctor.name, &key);
            self.scope
                .insert(&key, Global::Ctor(d, c), ctor.name.span, true);
        }
        if self.unit.loading_prelude {
            self.bind_builtin_data(d)?;
        }
        if let Decl::Data {
            is_abstract: true, ..
        } = decl
        {
            self.mark_abstract(d);
        }
        // A type whose attribute is wrong is still the type: it gets its fields
        // and the rest, so that what uses it has no error of its own.
        let attributes = self.data_attributes(decl, d);
        let rest = self.after_data_attributes(decl, d);
        attributes.and(rest)
    }

    /// [`Self::after_data`], once the type's attributes are read.
    fn after_data_attributes(&mut self, decl: &Decl, d: DataId) -> Result<()> {
        let Decl::Data {
            name: data_name,
            ctors,
            ..
        } = decl
        else {
            unreachable!()
        };
        if let Decl::Data {
            new_type: Some(new_type),
            ..
        } = decl
            && new_type.literals
        {
            // `with literals`, kept as a definition beside the type
            // (`new_types.rs`).
            self.mark_new_type(data_name, new_type, crate::new_types::LITERALS)?;
        }
        if self.kernel.data(d).record() {
            let interface = matches!(
                decl,
                Decl::Data {
                    interface: true,
                    ..
                }
            );
            self.after_record(d, interface)?;
            self.after_new_type(decl, d)?;
        } else {
            // Its shared fields' accessors (docs/proposals/variant-fields.md
            // §5), unless it's an ability's operations (constructors `%op`,
            // which source can't name).
            let operations = ctors.iter().any(|c| c.name.text.starts_with('%'));
            if !operations {
                self.accessors(d, "")?;
            }
            let is_abstract = self.is_abstract(d);
            self.unnoted(|e| {
                if is_abstract {
                    e.no_derived_instances(d);
                } else {
                    e.derived(d, "`==`", Some(Derivation::Eq), |e| e.derive_data_eq(d))?;
                    e.derived(d, "`${…}`", Some(Derivation::Show), |e| {
                        e.derive_data_show(d)
                    })?;
                    e.derived(d, "`<`", Some(Derivation::Ord), |e| e.derive_data_ord(d))?;
                    e.derived(d, "its finiteness", None, |e| e.derive_data_finite(d))?;
                    e.derived(d, "its index", None, |e| e.derive_data_index(d))?;
                    if !operations {
                        e.derived(d, "its isomorphism", None, |e| e.derive_iso(d))?;
                    }
                }
                e.derived(d, "its nested helpers", None, |e| e.derive_nested(d))?;
                if !operations {
                    e.derived(d, "its update lemmas", None, |e| {
                        e.derive_update_lemmas(d, decl)
                    })?;
                }
                Ok::<(), Diagnostic>(())
            })?;
        }
        Ok(())
    }

    /// A definition on its own (one an ability generates): its signature,
    /// then its body.
    fn definition(&mut self, signature: &Decl, equations: &[Decl]) -> Result<()> {
        let Decl::Signature { name: def_name, .. } = signature else {
            unreachable!()
        };
        let id = self.signature(signature)?;
        // Registered before the body is elaborated, so it can refer to itself.
        // If the body fails, the definition stays declared but failed, so
        // later uses don't cascade into "unknown name" errors.
        let key = self.declaration_key(def_name)?;
        self.scope
            .insert(&key, Global::Def(id), def_name.span, false);
        self.clear_metas();
        self.unit.module.phase = Phase::Body;
        self.decl.local_helpers.clear();
        self.decl.preadmitted.borrow_mut().clear();
        let (body, mut members) = self.lifted_body(id, def_name, equations)?;
        members.insert(0, (id, body));
        kernel::define_group(&mut self.kernel, &self.tables, &members)
            .map_err(|d| self.explain_lifted(d))?;
        self.bind_local_helpers()?;
        self.after_definition(signature, id)
    }

    /// Generated definitions that may call each other (a derived instance's
    /// function and its helpers for the containers a nested type is in,
    /// `derive.rs`): every signature, then every body, then the kernel
    /// admits them together. One on its own is [`Self::definition`].
    fn definitions(&mut self, group: &[(Decl, Vec<Decl>)]) -> Result<()> {
        let group: Vec<Generated> = (group.iter())
            .map(|(signature, equations)| Generated {
                item: None,
                signature,
                equations,
            })
            .collect();
        self.definitions_of(&group)
    }

    /// [`Self::definitions`], each for the module item it names, if any: on
    /// an error that item is left as the current one.
    fn definitions_of(&mut self, group: &[Generated]) -> Result<()> {
        if let [one] = group {
            self.at_item(one.item);
            return self.definition(one.signature, one.equations);
        }
        let mut ids = Vec::new();
        for &Generated {
            item, signature, ..
        } in group
        {
            self.at_item(item);
            let Decl::Signature { name: def_name, .. } = signature else {
                unreachable!()
            };
            self.clear_metas();
            let id = self.signature(signature)?;
            let key = self.declaration_key(def_name)?;
            self.scope
                .insert(&key, Global::Def(id), def_name.span, false);
            ids.push(id);
        }
        let mut bodies = Vec::new();
        self.decl.local_helpers.clear();
        self.decl.preadmitted.borrow_mut().clear();
        for (one, id) in group.iter().zip(&ids) {
            self.at_item(one.item);
            let Decl::Signature { name: def_name, .. } = one.signature else {
                unreachable!()
            };
            self.clear_metas();
            self.unit.module.phase = Phase::Body;
            let (body, members) = self.lifted_body(*id, def_name, one.equations)?;
            bodies.push((*id, body));
            bodies.extend(members);
        }
        kernel::define_group(&mut self.kernel, &self.tables, &bodies)
            .map_err(|d| self.explain_lifted(d))?;
        self.bind_local_helpers()?;
        for (one, id) in group.iter().zip(&ids) {
            self.at_item(one.item);
            self.after_definition(one.signature, *id)?;
        }
        Ok(())
    }

    /// Makes `item`, if there is one, the module item being checked.
    fn at_item(&mut self, item: Option<usize>) {
        if item.is_some() {
            self.unit.module.item = item;
        }
    }

    /// Once their owner is final, its local definitions can be named from
    /// outside: `sumTo.go` (docs/proposals/syntax-conveniences.md §3.6).
    fn bind_local_helpers(&mut self) -> Result<()> {
        for (key, id, span) in std::mem::take(&mut self.decl.local_helpers) {
            if let Some((_, other)) = self.scope.get(&key) {
                return Err(duplicate(
                    span,
                    format!(
                        "`{}` is the name of a local definition and of a declaration",
                        scope::display(&key)
                    ),
                    Some((other, "the declaration is here")),
                    None,
                ));
            }
            self.scope.insert(&key, Global::Def(id), span, false);
            self.tables.helper_keys.add(key);
            let copies = self.array_copy_warnings(id);
            self.unit.warnings.extend(copies);
            if self.kernel.def(id).tailrec() {
                self.check_tailrec(id)?;
            }
        }
        Ok(())
    }

    /// After a derive met a field's instance with an error: remembers that
    /// the types of `group` wait for it, so a use of `interface` on one of
    /// them waits for the instance rather than saying "no instance"
    /// (SW-3078).
    pub(crate) fn note_derive_waiting(&self, group: &[DataId], interface: DataId) {
        let Some(def) = self.decl.failed_instance.take() else {
            return;
        };
        let mut waiting = self.session.derive_waiting.borrow_mut();
        for &r in group {
            waiting.insert((r, interface), def);
        }
    }

    /// A definition's body, with the `match`es in it lifted
    /// (docs/proposals/syntax-conveniences.md §2.2): those that are in a
    /// cycle with the definition are returned, to be admitted with it.
    fn lifted_body(
        &mut self,
        id: DefId,
        def_name: &ast::Name,
        equations: &[Decl],
    ) -> Result<(Term, Vec<(DefId, Term)>)> {
        let key = self.declaration_key(def_name)?;
        self.with_local_retries(&key, def_name, |e| {
            let term = e.body_term(id, def_name, equations)?;
            let joined = e.lift_seeing(&key, true, lift::Reach::Named(Some(&term)))?;
            Ok((e.finish(&term, 0)?, joined))
        })
        .map_err(|d| {
            let bodies: Vec<&ast::Expr> = equations
                .iter()
                .filter_map(|eq| match eq {
                    Decl::Equation { rhs: Some(rhs), .. } => Some(rhs),
                    _ => None,
                })
                .collect();
            crate::arrow_bind::last_line_note(d, &bodies)
        })
    }

    /// Runs `attempt`, the elaboration of the body of the declaration `key`
    /// (named `owner` in messages); if it fails, admits the local
    /// definitions it elaborated that can be, and tries again with them
    /// final (`local.rs`), until it succeeds or no more can be.
    fn with_local_retries<T>(
        &mut self,
        key: &str,
        owner: &ast::Name,
        mut attempt: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let mut attempt = |e: &mut Self| {
            let began = e.kernel.machine.budget.total_work();
            let result = attempt(e);
            let took = (e.kernel.machine.budget.total_work()).saturating_sub(began);
            retries::note_body(took, result.is_ok());
            result
        };
        self.decl.let_rows.borrow_mut().clear();
        self.decl.given_props.borrow_mut().clear();
        let outer = std::mem::take(&mut *self.decl.builds.borrow_mut());
        let result = self.trying_failed_part(|e| {
            e.keep_declared();
            e.checked_further(|e| {
                e.rows_known(|e| {
                    e.rows_joined(|e| {
                        e.propositions_retried(|e| {
                            e.variables_retried(|e| {
                                e.settle_retried(|e| e.local_retries(key, owner, &mut attempt))
                            })
                        })
                    })
                })
            })
        });
        // After a failure the mark stays, for a caller that has the body
        // checked again in another way to forget this run's helpers first
        // (`Self::forget_failed_run`).
        if result.is_ok() {
            self.decl.preadmitted.borrow_mut().kept = None;
        }
        *self.decl.builds.borrow_mut() = outer;
        result.map_err(|d| effects::explain_let_rows(self, d))
    }

    /// Runs `attempt`, the elaboration of a body; if it fails and a named
    /// condition or an annotation in it was a proposition with literals or
    /// dictionaries still to be settled (`if h: 1200 ≤ 30000 then …`), runs
    /// it once more with those settled before the proof is used
    /// ([`Self::settle_proposition`], SW-7790). A body that checks without
    /// is the same term as before the rule. If both fail, the first error is
    /// given (unless the second found false what the first couldn't
    /// decide), with what the first attempt left for the messages; the goals
    /// and the types noted for the editor are the second's, as in
    /// [`Self::settle_retried`].
    ///
    /// There is no second attempt where it would only fail again (SW-8883):
    /// where nothing that the first one failed for would be settled or
    /// restated as something else ([`Restating`],
    /// `Decl::proposition_differs`), and the first left nothing for a second
    /// to begin with ([`Self::left_for_attempts`]).
    fn propositions_retried<T>(
        &mut self,
        mut attempt: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let outer_on = self.decl.settle_propositions.replace(false);
        let outer_waited = self.decl.proposition_waited.replace(false);
        let outer_differs = self.decl.proposition_differs.replace(false);
        let before = (known_arms::steps(self), self.left_for_attempts());
        let warnings = self.unit.warnings.len();
        let lambda_warnings = self.attempt.lambda_warnings.borrow().len();
        let branch_errors = self.attempt.branch_errors.borrow().len();
        let flags = (
            self.decl.failed_mentioned.get(),
            self.decl.stuck_on_goal.borrow().clone(),
        );
        let first = attempt(self);
        let waited = self.decl.proposition_waited.replace(outer_waited);
        let differs = self.decl.proposition_differs.replace(outer_differs);
        let first_error = match first {
            Err(e) if waited && !undo::fatal(&e) && e.kind != Kind::OpenGoal => e,
            first => {
                self.decl.settle_propositions.set(outer_on);
                return first;
            }
        };
        if !differs && before.1 == self.left_for_attempts() {
            self.decl.settle_propositions.set(outer_on);
            known_arms::count_again(self, before.0);
            return Err(first_error);
        }
        // Pending since `attempt`'s first `clear_metas`, so all its own.
        self.drop_goals_since(0);
        self.drop_local_types_since(0);
        self.drop_steps_since(0);
        self.drop_probe_pending();
        let first_warnings = self.unit.warnings.split_off(warnings);
        let first_lambda_warnings =
            (self.attempt.lambda_warnings.borrow_mut()).split_off(lambda_warnings);
        let first_branches = (self.attempt.branch_errors.borrow_mut()).split_off(branch_errors);
        let first_flags = (
            self.decl.failed_mentioned.replace(flags.0),
            self.stuck_goals(&self.decl.stuck_on_goal.replace(flags.1)),
        );
        self.decl.settle_propositions.set(true);
        let telling = progress::retrying(self, &first_error);
        let fired = retries::fire(retries::Site::PropositionsBody, None, &first_error);
        let again = attempt(self);
        drop(telling);
        let again = fired.finish(again);
        self.decl.settle_propositions.set(outer_on);
        self.decl.proposition_waited.set(outer_waited);
        self.decl.proposition_differs.set(outer_differs);
        match again {
            // Settled, `most ≤ 100000` is `300000 ≤ 100000`: that it is false
            // says more than that it couldn't be decided.
            Err(again) if first_error.kind == Kind::StuckGoal && again.kind == Kind::FalseGoal => {
                Err(again)
            }
            Err(again) if !undo::fatal(&again) && again.kind != Kind::OpenGoal => {
                self.unit.warnings.truncate(warnings);
                self.unit.warnings.extend(first_warnings);
                let mut lambda = self.attempt.lambda_warnings.borrow_mut();
                lambda.truncate(lambda_warnings);
                lambda.extend(first_lambda_warnings);
                drop(lambda);
                let mut branches = self.attempt.branch_errors.borrow_mut();
                branches.truncate(branch_errors);
                branches.extend(first_branches);
                drop(branches);
                self.decl.failed_mentioned.set(first_flags.0);
                self.restore_stuck_goals(&first_flags.1);
                Err(first_error)
            }
            again => again,
        }
    }

    /// How much there is of what one attempt at a body leaves for the next one
    /// to begin with: helpers admitted, facts it may build, and further tries that
    /// ran out of the steps they were allowed, which grow.
    fn left_for_attempts(&self) -> (usize, usize, u64) {
        (
            self.decl.preadmitted.borrow().len(),
            self.decl.builds.borrow().allowed.len(),
            self.decl.further.times_ran_out(),
        )
    }

    /// Runs `attempt`, the elaboration of a body, with variables a call's
    /// result type mentions checked first with its `_`s
    /// (`check::propagate`, SW-5220); if it fails after that rule made a
    /// plan, runs it once more without, and that attempt's result is the
    /// answer. The rule changes the order unknowns are solved in, which can
    /// make a call far from the one it planned fail (AoC 2020 day 16: a
    /// `Parse.runsPure _ after` planned this way left a later comparison of
    /// the enclosing `Parse.runsBind` unable to solve its `j`), so the
    /// rule never makes a body fail that checks without it. One retry for
    /// the whole body, as [`Self::settle_retried`]'s, and the rule is on
    /// nowhere else.
    ///
    /// Neither is made where what the body failed for had nothing to do with the
    /// rule ([`Self::fails_without`]).
    fn variables_retried<T>(
        &mut self,
        mut attempt: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let before = (known_arms::steps(self), self.before_rules());
        let outer_plans = self.decl.variable_plans.replace(0);
        let outer_on = self.decl.variable_propagation.replace(true);
        let warnings = self.unit.warnings.len();
        let lambda_warnings = self.attempt.lambda_warnings.borrow().len();
        let branch_errors = self.attempt.branch_errors.borrow().len();
        let flags = (
            self.decl.failed_mentioned.get(),
            self.decl.stuck_on_goal.borrow().clone(),
        );
        let first = attempt(self);
        let planned = self.decl.variable_plans.replace(outer_plans) > 0;
        let first_error = match first {
            Err(e) if planned && !undo::fatal(&e) && e.kind != Kind::OpenGoal => e,
            first => {
                self.decl.variable_propagation.set(outer_on);
                return first;
            }
        };
        if self.fails_without(known_arms::Rule::Variables, &before.1) {
            self.decl.variable_propagation.set(outer_on);
            known_arms::count_again(self, before.0);
            return Err(first_error);
        }
        let outer_part = self.failed_part_retrying(&first_error, branch_errors);
        // Pending since `attempt`'s first `clear_metas`, so all its own.
        self.drop_goals_since(0);
        self.drop_local_types_since(0);
        self.drop_steps_since(0);
        self.drop_probe_pending();
        self.unit.warnings.truncate(warnings);
        self.attempt
            .lambda_warnings
            .borrow_mut()
            .truncate(lambda_warnings);
        self.attempt
            .branch_errors
            .borrow_mut()
            .truncate(branch_errors);
        self.decl.failed_mentioned.set(flags.0);
        *self.decl.stuck_on_goal.borrow_mut() = flags.1;
        self.decl.variable_propagation.set(false);
        self.decl.known_arms.once_more_without_a_rule();
        let telling = progress::retrying(self, &first_error);
        let fired = retries::fire(retries::Site::VariablesBody, None, &first_error);
        let again = attempt(self);
        drop(telling);
        let again = fired.finish(again);
        self.failed_part_retried(outer_part);
        self.decl.variable_propagation.set(outer_on);
        self.decl.variable_plans.set(outer_plans);
        again
    }

    /// Runs `attempt`, the elaboration of a body; if it fails after
    /// `check::settle_from_expected` gave some call type arguments from its
    /// expected type, runs it once more with none given. The guess is
    /// right whenever a call's type matches its expected type argument by
    /// argument, but a match may need unfolding (`Ph Nat 0` against `Ph Char
    /// 0`, where `Ph` doesn't use its type parameter), so a body is
    /// accepted whenever it is without settling. One retry for the whole
    /// body, not one per call: inside a chain of lemmas most failures are
    /// speculative (an argument held for after the expected type, a plan
    /// redone from the start), and a retry at each would make a failing
    /// nested chain cost more than linear time.
    ///
    /// `attempt` starts by forgetting every metavariable, and makes its own
    /// local definitions and helpers again (`Self::local_retries`); what is
    /// left of the first attempt is put back here: its goals, the types and
    /// steps noted for presentation, its warnings, the other bad branches'
    /// errors and the flags its messages set.
    ///
    /// If both fail, the first error is mostly given ([`settled_error_first`]):
    /// it blames the argument whose row clashes with the goal's, where the
    /// second blames the whole call with the goal unfolded, or an unrelated
    /// argument; with a note saying where the type argument came from
    /// ([`settle_note`]). The goals, navigation types and probe are then
    /// the second attempt's, so the editor's goal at a settled argument may
    /// show the type it has without settling.
    ///
    /// Settling is on only in the first attempt here: nowhere else
    /// (signatures, expressions typed in) is there a retry.
    ///
    /// While [`Self::rows_known`] has a way of its own to try first, the
    /// second attempt here waits for it (`state::SettleOff`).
    fn settle_retried<T>(&mut self, mut attempt: impl FnMut(&mut Self) -> Result<T>) -> Result<T> {
        if self.decl.settle_off.get() == SettleOff::Alone {
            let outer = self.decl.settled.take();
            let outer_settling = self.decl.settling.replace(false);
            let result = attempt(self);
            self.decl.settling.set(outer_settling);
            self.decl.settled.replace(outer);
            return result;
        }
        let before = (known_arms::steps(self), self.before_rules());
        let outer = self.decl.settled.take();
        let outer_settling = self.decl.settling.replace(true);
        let warnings = self.unit.warnings.len();
        let lambda_warnings = self.attempt.lambda_warnings.borrow().len();
        let branch_errors = self.attempt.branch_errors.borrow().len();
        let flags = (
            self.decl.failed_mentioned.get(),
            self.decl.stuck_on_goal.borrow().clone(),
        );
        let first = attempt(self);
        let settled = self.decl.settled.replace(outer);
        let e = match first {
            Err(e) if !settled.is_empty() && !undo::fatal(&e) && e.kind != Kind::OpenGoal => e,
            first => {
                self.decl.settling.set(outer_settling);
                return first;
            }
        };
        if self.waits_for_rows(&e) {
            if self.decl.settle_off.get() == SettleOff::MayWait {
                self.decl.settle_off.set(SettleOff::Waited);
            }
            self.decl.settling.set(outer_settling);
            return Err(e);
        }
        if self.fails_without(known_arms::Rule::Settling, &before.1) {
            self.decl.settling.set(outer_settling);
            known_arms::count_again(self, before.0);
            return Err(settle_note(e, &settled));
        }
        let outer_part = self.failed_part_retrying(&e, branch_errors);
        // Pending since `attempt`'s first `clear_metas`, so all its own.
        self.drop_goals_since(0);
        self.drop_local_types_since(0);
        self.drop_steps_since(0);
        self.drop_probe_pending();
        self.unit.warnings.truncate(warnings);
        self.attempt
            .lambda_warnings
            .borrow_mut()
            .truncate(lambda_warnings);
        let first_branches = self
            .attempt
            .branch_errors
            .borrow_mut()
            .split_off(branch_errors);
        let first_flags = (
            self.decl.failed_mentioned.replace(flags.0),
            self.stuck_goals(&self.decl.stuck_on_goal.replace(flags.1)),
        );
        self.decl.settling.set(false);
        self.decl.known_arms.once_more_without_a_rule();
        let telling = progress::retrying(self, &e);
        retries::note_settled(&settled);
        let fired = retries::fire(retries::Site::SettleBody, None, &e);
        let again = attempt(self);
        drop(telling);
        let again = fired.finish(again);
        self.failed_part_retried(outer_part);
        self.decl.settling.set(outer_settling);
        match again {
            Err(again) if !undo::fatal(&again) && settled_error_first(&e, &again) => {
                let mut branches = self.attempt.branch_errors.borrow_mut();
                branches.truncate(branch_errors);
                branches.extend(first_branches);
                drop(branches);
                self.decl.failed_mentioned.set(first_flags.0);
                self.restore_stuck_goals(&first_flags.1);
                Err(settle_note(e, &settled))
            }
            again => again,
        }
    }

    fn before_rules(&self) -> known_arms::BeforeRules {
        let met_unjudged = self.decl.further.met_unjudged();
        (self.decl.known_arms).before_rules(self.begins_with(), met_unjudged)
    }

    /// Whether the body, which has failed since `before`, would only fail as it
    /// did if it were checked now without `rule`
    /// ([`known_arms::KnownArms::fails_without`]).
    fn fails_without(&self, rule: known_arms::Rule, before: &known_arms::BeforeRules) -> bool {
        let met_unjudged = self.decl.further.met_unjudged();
        (self.decl.known_arms).fails_without(rule, before, &self.begins_with(), met_unjudged)
    }

    /// Whether another way to check a body that failed with `e` waits for the
    /// one with its rows known ([`Self::rows_known`]).
    fn waits_for_rows(&self, e: &Diagnostic) -> bool {
        !matches!(
            self.decl.settle_off.get(),
            SettleOff::AtOnce | SettleOff::Alone
        ) && e.kind != Kind::OpenGoal
            && effects::some_row_moved_open(self)
    }

    /// What an attempt at a body that begins now begins with, of what the ones
    /// before it in one [`Self::settle_retried`] or [`Self::variables_retried`]
    /// may have left.
    fn begins_with(&self) -> known_arms::BeginsWith {
        let p = self.decl.preadmitted.borrow();
        let lengths = [
            p.len(),
            p.proofs.len(),
            p.sealed.len(),
            p.local_spans.len(),
            p.marks.facts_wanted.len(),
            p.marks.proofs_in_place.len(),
            p.marks.taken.len(),
            self.decl.builds.borrow().allowed.len(),
        ];
        known_arms::BeginsWith {
            lengths,
            ran_out: self.decl.further.times_ran_out(),
            switches: [p.declining, p.sealed_alone, p.stand, p.lifts_once],
            row_seeds: self.decl.row_seeds.borrow().clone(),
        }
    }

    /// Before an attempt at the body of the declaration `key`: forgets the
    /// last attempt's unknowns, the helpers it declared that weren't kept,
    /// and what it noted for itself. `others` is how many bad branches'
    /// errors there were before the first attempt.
    fn start_body_attempt(&mut self, key: &str, others: usize) {
        self.clear_metas();
        self.forget_failed_attempt();
        *self.decl.owner.borrow_mut() = vec![key.to_string()];
        self.attempt.local_keys.borrow_mut().clear();
        self.attempt.branch_errors.borrow_mut().truncate(others);
        build::start_attempt(self);
        let met_unjudged = self.decl.further.met_unjudged();
        (self.decl.known_arms).begin_attempt(self.begins_with(), met_unjudged);
        self.decl.locals_waiting.clear();
        let preadmitted = self.decl.preadmitted.borrow();
        preadmitted.deferred.set(false);
        preadmitted.lifted_again.set(false);
    }

    /// Runs `attempt`, the elaboration of a body, which
    /// [`Self::start_body_attempt`] has prepared; if it left a row in
    /// another order than a written row has
    /// ([`effects::rows_out_of_order`]), runs it once more with each such
    /// row given all its abilities at once, sorted, and that body, if it
    /// checks, is the answer (SW-7986). The same program then names the
    /// same row however its lines are ordered, which is what lets a law
    /// about a service be matched against the service
    /// (`Http.Routes.everyRespond _ …`).
    ///
    /// A body that failed is tried again too: it may have failed only by
    /// comparing its own row, in the order it performs things, with one of
    /// a definition whose rows were sorted this way. Not after an error
    /// that no other way avoids, or one that only says the body isn't
    /// finished.
    ///
    /// The second attempt also counts as failed if a row it seeded ended
    /// with other abilities than its seed
    /// ([`effects::seeded_rows_hold_their_seeds`]): the seed reached a row
    /// it wasn't taken from.
    ///
    /// If the second attempt fails, the first is run again as it was and is
    /// the answer, its terms or its error, so nothing that checks is
    /// refused and no message changes. Each further attempt has the
    /// declaration's limits afresh and isn't charged to it: the
    /// declaration pays for one, as before. A deadline or the stack that
    /// runs out in one is the declaration's too.
    ///
    /// One retry for the whole body, like [`Self::settle_retried`], so calls
    /// inside calls don't multiply. It is run for each pass of
    /// [`Self::local_retries`]' loop, inside the body's other retries, so a
    /// body is checked three times as often as without it, at most.
    /// Between attempts everything the last
    /// noted is taken back: its unknowns and helpers
    /// ([`Self::start_body_attempt`]), its warnings, and what it left for
    /// the editor and the lints.
    fn rows_in_order<T>(
        &mut self,
        key: &str,
        others: usize,
        attempt: &mut impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let warnings = self.unit.warnings.len();
        let lambda_warnings = self.attempt.lambda_warnings.borrow().len();
        let lint_facts = self.pending_lint_facts();
        let step_lines = self.decl.step_lines.borrow().len();
        let refused = self.decl.preadmitted.borrow().marks.refused.len();
        let first = attempt(self);
        if !self.decl.row_seeds.borrow().is_empty() {
            return first;
        }
        if let Err(e) = &first
            && (undo::fatal(e) || e.kind == Kind::OpenGoal)
        {
            return first;
        }
        let seeds = effects::rows_out_of_order(self);
        let Some(at) = seeds.first().map(|seed| seed.span) else {
            return first;
        };
        if matches!(&first, Err(e) if self.waits_for_rows(e)) {
            self.decl.settle_off.set(SettleOff::OrderWaited);
            return first;
        }
        drop(first);
        let mut again = |e: &mut Self| {
            e.drop_goals_since(0);
            e.drop_local_types_since(0);
            e.drop_steps_since(0);
            e.drop_probe_pending();
            e.drop_refs_since(0);
            e.drop_lint_facts_since(lint_facts);
            e.unit.warnings.truncate(warnings);
            (e.attempt.lambda_warnings.borrow_mut()).truncate(lambda_warnings);
            e.decl.step_lines.borrow_mut().truncate(step_lines);
            (e.decl.preadmitted.borrow_mut().marks.refused).truncate(refused);
            e.start_body_attempt(key, others);
            let limits = e.kernel.machine.budget.limits();
            let saved = e.kernel.machine.budget.start_attempt(limits);
            let result = attempt(e);
            // What it passes on (the stack, a deadline) is the declaration's.
            let _ = e.kernel.machine.budget.restore_attempt(saved);
            result
        };
        let fired = retries::fire_unfailed(retries::Site::RowOrder, at);
        effects::trace_seeds(self, &seeds);
        *self.decl.row_seeds.borrow_mut() = seeds;
        // A seed that reached a row it wasn't taken from leaves that row
        // wider than the body makes it: such a check isn't kept.
        let second = again(self).and_then(|second| {
            if effects::seeded_rows_hold_their_seeds(self) {
                Ok(second)
            } else {
                Err(Diagnostic::error(
                    "E-INTERNAL",
                    "a row was given abilities its body doesn't perform",
                ))
            }
        });
        fired.outcome(&second);
        self.decl.row_seeds.borrow_mut().clear();
        let ran_out = retries::ran_out(&second);
        match second {
            Ok(second) => Ok(second),
            Err(_) => retries::with_ran_out(again(self), ran_out),
        }
    }

    /// Runs `attempt`; if it fails and a row in the body that isn't written
    /// was used before it was known, once more with it known (SW-8537). The
    /// body may have failed only by comparing the program it made then with a
    /// service whose rows are written, as a property given to
    /// `Http.Routes.everyRespond` is. There are two such uses, each with its
    /// own further attempt:
    ///
    /// - A computation was moved between two rows while the rest of them was
    ///   unknown, which is another term than a move between those they turn
    ///   out to be ([`effects::rows_moved_open`]). Each of those rows is
    ///   given all its abilities from the start, as [`Self::rows_in_order`]
    ///   gives them.
    /// - A call in a place that has abilities performed only what a row of
    ///   the code around it says, not known yet, and that row was settled as
    ///   empty ([`effects::OuterRows`]). The call is run there instead, and
    ///   the row is the place's. The first kind can follow from this.
    ///
    /// Outside the body's other retries, so a body one of them saves is as
    /// it was, and one that checks keeps its terms. If no further attempt
    /// checks, but for goals left open (`?`), the first is run again and its
    /// error is the answer; or an attempt's own error is, if it is further on
    /// than the first's ([`further_on`]): what the first failed at was right,
    /// and this is what is wrong.
    ///
    /// The rows known are tried before the body with no type argument settled
    /// ([`Self::settle_retried`]) and the one with its rows in order
    /// ([`Self::rows_in_order`]), which compare the same programs with their
    /// rows unknown again, up to five times more: for a service's routes
    /// written out, most of the work (SW-8766). If they don't help, those are
    /// made after all, and what follows is as if they had been made at once.
    fn rows_known<T>(&mut self, mut attempt: impl FnMut(&mut Self) -> Result<T>) -> Result<T> {
        use effects::OuterRows;
        // Not inside another body's further attempt.
        if !self.decl.row_seeds.borrow().is_empty() || self.decl.outer_rows.get() == OuterRows::Run
        {
            return attempt(self);
        }
        let warnings = self.unit.warnings.len();
        let lambda_warnings = self.attempt.lambda_warnings.borrow().len();
        let branch_errors = self.attempt.branch_errors.borrow().len();
        let flags = (
            self.decl.failed_mentioned.get(),
            self.decl.stuck_on_goal.borrow().clone(),
        );
        let outer = self.decl.moved_open.replace(Some(Vec::new()));
        let outer_rows = self.decl.outer_rows.replace(OuterRows::Plain);
        let outer_off = self.decl.settle_off.replace(SettleOff::MayWait);
        let mut first = attempt(self);
        let waited = self.decl.settle_off.replace(SettleOff::AtOnce);
        let mut again = |e: &mut Self| {
            // Pending since `attempt`'s first `clear_metas`, so all its own.
            e.drop_goals_since(0);
            e.drop_local_types_since(0);
            e.drop_steps_since(0);
            e.drop_probe_pending();
            e.unit.warnings.truncate(warnings);
            (e.attempt.lambda_warnings.borrow_mut()).truncate(lambda_warnings);
            (e.attempt.branch_errors.borrow_mut()).truncate(branch_errors);
            e.decl.failed_mentioned.set(flags.0);
            *e.decl.stuck_on_goal.borrow_mut() = flags.1.clone();
            // Its own limits, as in [`Self::rows_in_order`].
            let limits = e.kernel.machine.budget.limits();
            let saved = e.kernel.machine.budget.start_attempt(limits);
            let result = attempt(e);
            let _ = e.kernel.machine.budget.restore_attempt(saved);
            result
        };
        // A goal left open is no failure of this kind: then what the body has
        // is what is left to prove.
        let answers = |result: &Result<T>| match result {
            Ok(_) => true,
            Err(e) => e.kind == Kind::OpenGoal,
        };
        let mut early = None;
        // What one of the further attempts ran out of.
        let mut ran_out = None;
        // Another of the body's retries may have saved it since.
        first = match first {
            Err(e) if matches!(waited, SettleOff::Waited | SettleOff::OrderWaited) => {
                // The rows known first, then what waited: from here on all is as
                // if it had been done at once.
                let settled = self.decl.outer_rows.get();
                let seeds = effects::rows_moved_open(self);
                let telling = progress::retrying(self, &e);
                let fired = retries::fire(retries::Site::RowsKnown, None, &e);
                effects::trace_seeds(self, &seeds);
                *self.decl.row_seeds.borrow_mut() = seeds.clone();
                let seeded = again(self);
                let held = effects::seeded_rows_hold_their_seeds(self);
                fired.outcome(&seeded);
                ran_out = retries::ran_out(&seeded);
                self.decl.row_seeds.borrow_mut().clear();
                if held && answers(&seeded) {
                    *self.decl.moved_open.borrow_mut() = outer;
                    self.decl.outer_rows.set(outer_rows);
                    self.decl.settle_off.set(outer_off);
                    return seeded;
                }
                if let Err(error) = seeded
                    && held
                    && !undo::fatal(&error)
                {
                    early = Some(FailedEarly {
                        seeds: seeds.clone(),
                        error,
                        warnings: self.unit.warnings.split_off(warnings),
                        lambda_warnings: (self.attempt.lambda_warnings.borrow_mut())
                            .split_off(lambda_warnings),
                        branch_errors: (self.attempt.branch_errors.borrow_mut())
                            .split_off(branch_errors),
                        failed_mentioned: self.decl.failed_mentioned.get(),
                        stuck: self.stuck_goals(&self.decl.stuck_on_goal.borrow()),
                    });
                }
                self.decl.moved_open.replace(Some(seeds));
                self.decl.outer_rows.set(settled);
                if waited == SettleOff::OrderWaited {
                    // All of the first attempt again, with every retry.
                    self.decl.moved_open.replace(Some(Vec::new()));
                    let first = again(self);
                    drop(telling);
                    first
                } else {
                    self.decl.settle_off.set(SettleOff::Alone);
                    let fired = retries::fire(retries::Site::SettleBody, None, &e);
                    let alone = again(self);
                    drop(telling);
                    let alone = fired.finish(alone);
                    self.decl.settle_off.set(SettleOff::AtOnce);
                    match alone {
                        Err(alone) if !undo::fatal(&alone) && settled_error_first(&e, &alone) => {
                            Err(e)
                        }
                        alone => alone,
                    }
                }
            }
            first => first,
        };
        let settled = self.decl.outer_rows.replace(OuterRows::Plain) == OuterRows::Settled;
        let mut seeds = effects::rows_moved_open(self);
        let first_error = match first {
            Err(e)
                if (settled || !seeds.is_empty())
                    && !undo::fatal(&e)
                    && e.kind != Kind::OpenGoal =>
            {
                e
            }
            first => {
                *self.decl.moved_open.borrow_mut() = outer;
                self.decl.outer_rows.set(outer_rows);
                self.decl.settle_off.set(outer_off);
                return first;
            }
        };
        let telling = progress::retrying(self, &first_error);
        let mut known = None;
        for rows in [OuterRows::Plain, OuterRows::Run] {
            if rows == OuterRows::Run {
                if !settled {
                    break;
                }
                self.decl.outer_rows.set(OuterRows::Run);
                let fired = retries::fire(retries::Site::RowsKnown, None, &first_error);
                let run = again(self);
                fired.outcome(&run);
                ran_out = ran_out.or_else(|| retries::ran_out(&run));
                seeds = effects::rows_moved_open(self);
                if answers(&run) {
                    known = Some(run);
                    break;
                }
            }
            if seeds.is_empty() {
                continue;
            }
            // It failed with these before, and would again.
            if rows == OuterRows::Plain
                && let Some(early) = early.take_if(|early| early.seeds == seeds)
            {
                seeds.clear();
                if !further_on(&early.error, &first_error) {
                    continue;
                }
                self.unit.warnings.truncate(warnings);
                self.unit.warnings.extend(early.warnings);
                {
                    let mut lambda = self.attempt.lambda_warnings.borrow_mut();
                    lambda.truncate(lambda_warnings);
                    lambda.extend(early.lambda_warnings);
                    let mut branches = self.attempt.branch_errors.borrow_mut();
                    branches.truncate(branch_errors);
                    branches.extend(early.branch_errors);
                }
                self.decl.failed_mentioned.set(early.failed_mentioned);
                self.restore_stuck_goals(&early.stuck);
                known = Some(Err(early.error));
                break;
            }
            let fired = retries::fire(retries::Site::RowsKnown, None, &first_error);
            effects::trace_seeds(self, &seeds);
            *self.decl.row_seeds.borrow_mut() = std::mem::take(&mut seeds);
            let seeded = again(self);
            // As in [`Self::rows_in_order`].
            let held = effects::seeded_rows_hold_their_seeds(self);
            fired.outcome(&seeded);
            ran_out = ran_out.or_else(|| retries::ran_out(&seeded));
            self.decl.row_seeds.borrow_mut().clear();
            let past = matches!(&seeded, Err(e) if !undo::fatal(e) && further_on(e, &first_error));
            if held && (answers(&seeded) || past) {
                known = Some(seeded);
                break;
            }
        }
        drop(telling);
        *self.decl.moved_open.borrow_mut() = outer;
        self.decl.outer_rows.set(outer_rows);
        let known = known.unwrap_or_else(|| again(self));
        self.decl.settle_off.set(outer_off);
        retries::with_ran_out(known, ran_out)
    }

    /// Runs `attempt`; if it fails and a list, an `if` or a `match` in the
    /// body had items, or a record or constructor had fields, that are
    /// functions with different abilities, once more, with such a literal's
    /// type made one that has them all (`row_joins`, SW-8109, SW-7737); and so
    /// if a row was refused in a call after a named function that had said what
    /// the row is, with a lambda in the name's place (SW-8721).
    /// Outside the body's other retries, so a body one of them saves is as
    /// it was, and once for the whole body, however the literals nest. The
    /// second attempt is the answer, its terms or its error. A clash that a
    /// literal may only have to do with gets an attempt of its own after that,
    /// which is the answer only if it checks (SW-9208).
    fn rows_joined<T>(&mut self, mut attempt: impl FnMut(&mut Self) -> Result<T>) -> Result<T> {
        let outer = std::mem::take(&mut *self.decl.row_joins.borrow_mut());
        let warnings = self.unit.warnings.len();
        let lambda_warnings = self.attempt.lambda_warnings.borrow().len();
        let branch_errors = self.attempt.branch_errors.borrow().len();
        let flags = (
            self.decl.failed_mentioned.get(),
            self.decl.stuck_on_goal.borrow().clone(),
        );
        let first = attempt(self);
        let noted = self.decl.row_joins.borrow().clone();
        let wanted = noted.again_wanted();
        let first_error = match first {
            Err(e)
                if (wanted || noted.again_loosely(&noted).is_some())
                    && !undo::fatal(&e)
                    && e.kind != Kind::OpenGoal =>
            {
                e
            }
            first => {
                *self.decl.row_joins.borrow_mut() = outer;
                return first;
            }
        };
        let mut again = |e: &mut Self, joins: row_joins::Joins| {
            // Pending since `attempt`'s first `clear_metas`, so all its own.
            e.drop_goals_since(0);
            e.drop_local_types_since(0);
            e.drop_steps_since(0);
            e.drop_probe_pending();
            e.unit.warnings.truncate(warnings);
            (e.attempt.lambda_warnings.borrow_mut()).truncate(lambda_warnings);
            (e.attempt.branch_errors.borrow_mut()).truncate(branch_errors);
            e.decl.failed_mentioned.set(flags.0);
            *e.decl.stuck_on_goal.borrow_mut() = flags.1.clone();
            *e.decl.row_joins.borrow_mut() = joins;
            attempt(e)
        };
        let telling = progress::retrying(self, &first_error);
        let mut second = if wanted {
            let fired = retries::fire(retries::Site::RowsJoined, None, &first_error);
            let second = again(self, noted.again());
            fired.finish(second)
        } else {
            Err(first_error.clone())
        };
        let refused = |e: &Diagnostic| {
            e.kind == Kind::ItemsJoin || !undo::fatal(e) && e.kind != Kind::OpenGoal
        };
        // An item's clash that its literal didn't take, or a named function
        // that a lambda in its place doesn't help: the error is the first
        // attempt's.
        let mut answer = match &second {
            Err(e) if e.kind == Kind::ItemsJoin || wanted && !noted.wanted && refused(e) => {
                Some(row_joins::Joins::default())
            }
            _ => None,
        };
        let loosely = match &second {
            Err(e) if refused(e) => noted.again_loosely(&self.decl.row_joins.borrow()),
            _ => None,
        };
        if let Some(loosely) = loosely {
            let fired = retries::fire(retries::Site::RowsJoined, None, &first_error);
            let third = again(self, loosely);
            fired.outcome(&third);
            match third {
                Err(e) if e.kind != Kind::OpenGoal => {
                    // What the answer's attempt left is gone.
                    let before = if wanted && noted.wanted {
                        noted.again()
                    } else {
                        row_joins::Joins::default()
                    };
                    answer.get_or_insert(before);
                }
                third => {
                    second = third;
                    answer = None;
                }
            }
        }
        if let Some(joins) = answer {
            second = again(self, joins);
        }
        drop(telling);
        *self.decl.row_joins.borrow_mut() = outer;
        second
    }

    /// [`Self::with_local_retries`]'s loop. A body that fails where a
    /// test fact is expected and a proof of its reading is given is also
    /// tried again, with the fact built there (`build.rs`).
    fn local_retries<T>(
        &mut self,
        key: &str,
        owner: &ast::Name,
        attempt: &mut impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        // The other failed arms' errors an attempt leaves are its own: a
        // later attempt, which may get past them, mustn't report them too.
        let others = self.attempt.branch_errors.borrow().len();
        // So is its warning that a `match` didn't find its expression, in
        // code the next attempt elaborates again: it may find it, once a
        // helper is admitted (SW-5213), and warns again if not. What was
        // admitted early isn't elaborated again, so its warnings are kept,
        // as are the other warnings.
        let warned = self.attempt.lambda_warnings.borrow().len();
        // The error that made the loop go round again, for the retry counts.
        let mut previous: Option<Diagnostic> = None;
        // The `match` for which the last attempt had lifted proofs stand for
        // themselves.
        let stood: std::cell::Cell<Option<Span>> = Default::default();
        loop {
            self.forget_not_found_since(warned);
            self.start_body_attempt(key, others);
            let fired = (previous.take())
                .map(|first| retries::fire(retries::Site::LocalRetries, None, &first));
            let defs_before = self.kernel.env.def_count();
            let warnings = self.attempt.lambda_warnings.borrow().len();
            let result = self.rows_in_order(key, others, attempt);
            let result = self.failed_part_attempted(result, warnings);
            if let Some(fired) = fired {
                fired.outcome(&result);
            }
            self.decl.owner.borrow_mut().clear();
            let d = match result {
                Ok(found) => return Ok(found),
                Err(d) if undo::fatal(&d) || self.failed_part_undecided() => return Err(d),
                Err(d) => d,
            };
            previous = retries::enabled().then(|| d.clone());
            // The next may admit a `match` that this one lifted late.
            if d.kind != Kind::OpenGoal {
                let mut preadmitted = self.decl.preadmitted.borrow_mut();
                if preadmitted.lifted_again.get() {
                    preadmitted.lifts_once = true;
                    continue;
                }
            }
            let again = {
                let mut errors = self.attempt.branch_errors.borrow_mut();
                build::again(self, d, &mut errors[others..])
            };
            let d = match again {
                Ok(()) => continue,
                Err(d) => d,
            };
            // A body with a syntax error is never admitted, nor are its
            // local definitions.
            if self.has_error_holes() {
                return Err(d);
            }
            // An attempt that called a `match` admitted early before its
            // goal's ability row or number type was known may have failed for that alone:
            // once nothing more can be admitted, the next drafts such
            // `match`es afresh, as if they weren't admitted.
            let declining = |e: &Self| {
                let mut preadmitted = e.decl.preadmitted.borrow_mut();
                let decline = preadmitted.deferred.get() && !preadmitted.declining;
                preadmitted.declining |= decline;
                decline
            };
            // The proofs too where they are admitted for themselves.
            let admitted = |e: &Self| {
                let preadmitted = e.decl.preadmitted.borrow();
                let proofs = match e.decl.last_check.finishes() {
                    true => preadmitted.proofs.len(),
                    false => 0,
                };
                let sealed = match preadmitted.sealed_alone {
                    true => preadmitted.sealed.len(),
                    false => 0,
                };
                preadmitted.len() + proofs + sealed
            };
            let before = admitted(self);
            let unfinished = d.kind.is_unfinished();
            // A helper the kernel refused while a variable it captures was
            // marked by a catch-all arm is lifted again with the marks kept
            // (`lift::MarkRetries`), once nothing else can be admitted.
            // The next numbers its own past the attempt's, whose helpers are
            // forgotten as any failed attempt's are.
            let marks = |e: &Self| {
                let mut preadmitted = e.decl.preadmitted.borrow_mut();
                if !preadmitted.marks.want_refused() {
                    return false;
                }
                let defs = &e.kernel.env.defs()[defs_before..];
                (preadmitted.marks.taken).extend(
                    defs.iter()
                        .map(|d| d.name().to_string())
                        .filter(|n| n.contains(".%")),
                );
                true
            };
            // Nothing more could be admitted, for a definition or a `match`
            // that was needed finished, and there is a `match` whose own check
            // met a lifted proof: the next attempts have such proofs stand
            // for themselves there (SW-8961). As a tactic's further try
            // (`further.rs`), so no body that checks without has it.
            let standing = |e: &Self| {
                let found = e.decl.preadmitted.borrow().unstood.first().copied();
                let Some(at) = found.filter(|_| unfinished) else {
                    return false;
                };
                let steps = known_arms::steps(e);
                if e.decl.further.allowed(at, steps, u64::MAX).is_none() {
                    return false;
                }
                e.decl.preadmitted.borrow_mut().stand = true;
                stood.set(Some(at));
                true
            };
            // Nor was anything but a computation through sealed definitions
            // that a `match` is on: it is admitted alone (SW-8962), where
            // nothing else is left to try.
            let sealed_alone = |e: &Self| {
                let left = e.decl.preadmitted.borrow().sealed_left;
                let Some(at) = left.filter(|_| unfinished) else {
                    return false;
                };
                let steps = known_arms::steps(e);
                if (e.decl.further.allowed_alone(at, steps, u64::MAX)).is_none() {
                    return false;
                }
                e.decl.preadmitted.borrow_mut().sealed_alone = true;
                stood.set(Some(at));
                true
            };
            let preadmitted = self.preadmit(key);
            if matches!(&preadmitted, Ok(p) if p.admitted) {
                self.keep_declared();
            }
            let progress = matches!(&preadmitted, Ok(p) if p.admitted) && admitted(self) > before;
            if let Some(at) = stood.take() {
                self.decl.further.tried(at, progress, 0);
            }
            match preadmitted {
                Ok(_) if progress => {}
                Err(e) if undo::fatal(&e) => return Err(e),
                Ok(_) | Err(_) if declining(self) => {}
                Ok(_) | Err(_) if marks(self) => {}
                Ok(_) | Err(_) if standing(self) => {}
                Ok(_) | Err(_) if sealed_alone(self) => {}
                Ok(p) => {
                    let mut waiting = p.waiting;
                    waiting.extend(self.decl.locals_waiting.drain(..).map(|(name, called)| {
                        local::LocalWaits {
                            name,
                            called,
                            through: None,
                        }
                    }));
                    let d = local::unfinished(d, &waiting, owner);
                    return Err(lift::draft_note(d, p.left, owner));
                }
                Err(early) => {
                    let errors = self.attempt.branch_errors.borrow();
                    return Err(local::admission_failed(d, &early, &errors[others..], owner));
                }
            }
        }
    }

    /// Drops the warnings that a `match` didn't find its expression added
    /// after the first `warned`, in code that is about to be elaborated
    /// again: it may find it this time, and warns again if not. Those in
    /// what was admitted early, which isn't elaborated again, are kept.
    pub(crate) fn forget_not_found_since(&self, warned: usize) {
        let mut i = 0;
        trace::retain(&mut self.attempt.lambda_warnings.borrow_mut(), |w| {
            i += 1;
            i <= warned || !self.not_found_again(w)
        });
    }

    /// The warnings that [`Self::forget_not_found_since`] drops.
    pub(crate) fn not_found_since(&self, warned: usize) -> Vec<Diagnostic> {
        let warnings = self.attempt.lambda_warnings.borrow();
        (warnings.iter().skip(warned))
            .filter(|w| self.not_found_again(w))
            .cloned()
            .collect()
    }

    /// Whether `w` says that a `match` didn't find its expression, in code
    /// that is elaborated again if the attempt is made again.
    fn not_found_again(&self, w: &Diagnostic) -> bool {
        w.code == "W-MATCH-NOT-FOUND"
            && (w.labels.first())
                .is_some_and(|l| self.decl.preadmitted.borrow().elaborated_again(l.span))
    }

    /// Keeps none of the helpers a whole run at a body declared, which began
    /// at `start`, for the next run, which checks it at another type
    /// ([`Self::forget_failed_run`]).
    fn keep_nothing_since(&self, start: stitchwort_core::globals::KernelMark) {
        let mut preadmitted = self.decl.preadmitted.borrow_mut();
        preadmitted.clear();
        preadmitted.kept = Some(start);
    }

    /// Keeps every helper declared so far for the next attempts at the body
    /// ([`Self::forget_failed_attempt`]).
    fn keep_declared(&self) {
        let mark = self.kernel.mark();
        self.decl.preadmitted.borrow_mut().kept = Some(mark);
    }

    /// Adds to `out` the errors to report for the body of declaration `item`,
    /// which failed for good with `d`: that one, or the one told in its place
    /// ([`retries::take_beside`]), and those of the other branches. `d` itself is
    /// often only what the last way of checking the body ended with, so every
    /// kind of definition reports its body's errors here.
    pub(crate) fn report_failed_body(
        &mut self,
        item: usize,
        mut d: Diagnostic,
        out: &mut Vec<(usize, Diagnostic)>,
    ) {
        let start = out.len();
        let mut others = self.attempt.branch_errors.take();
        let mut beside = retries::take_beside(&mut d);
        beside.extend(others.iter_mut().flat_map(Diagnostic::take_told_beside));
        d = both_branches::one_that_ended_it(d, &mut others, &mut beside);
        others.retain(|e| !e.is_untold());
        if d.is_certain() {
            // It ended the check before anything was run, so an arm that fails
            // for want of that may be right.
            others.retain(|e| !e.told_if_run());
            beside.retain(|e| !e.told_if_run());
        }
        let told: Vec<&Diagnostic> = others.iter().chain(retries::told(&d)).collect();
        let beside = (self.decl.said_where).without_follow_ups(&told, beside);
        out.push((item, d));
        // The other bad branches of the case it failed in.
        let mut seen: Vec<Span> = Vec::new();
        for d in others {
            let at = d.labels.first().map(|l| l.span);
            // The same error in another alternative of an or-pattern's arm is
            // one error, in both.
            if out
                .iter_mut()
                .any(|(_, o)| same_in_another_alternative(o, &d))
            {
                continue;
            }
            let first_ways = |(_, o): &(usize, Diagnostic)| {
                (o.detail.as_ref()).and_then(|detail| detail.failed_first.clone())
            };
            let firsts: Vec<Diagnostic> = out.iter().filter_map(first_ways).collect();
            let repeated = at.is_some_and(|at| seen.contains(&at))
                || (out.iter().map(|(_, o)| o)).chain(&firsts).any(|o| {
                    o.code == d.code
                        && o.message == d.message
                        && o.labels.first().map(|l| l.span) == at
                });
            if !repeated {
                seen.extend(at);
                out.push((item, d));
            }
        }
        // Those of a try that was undone may be about what is reported already,
        // in other words.
        for d in beside {
            if out
                .iter_mut()
                .any(|(_, o)| same_in_another_alternative(o, &d))
            {
                continue;
            }
            let repeated = out.iter().skip(start).any(|(_, o)| {
                let first = o.detail.as_ref().and_then(|d| d.failed_first.as_ref());
                undo::same_place(first.unwrap_or(o), &d)
            });
            if !repeated {
                out.push((item, d));
            }
        }
    }

    /// The errors of the body of definition `id` (one of the group `ids`),
    /// which has a syntax error: those of its other lines. Its terms are
    /// thrown away. An error whose message shows an error hole, or that
    /// stands for one being unfinished, is about the gap the syntax error
    /// left, not the program, so it isn't reported (§4.2's backstop), and
    /// neither are the body's warnings.
    fn broken_body(
        &mut self,
        id: DefId,
        ids: &[DefId],
        name: &ast::Name,
        equations: &[Decl],
    ) -> Vec<Diagnostic> {
        self.unit.module.phase = Phase::Body;
        self.clear_metas();
        self.attempt.branch_errors.take();
        self.attempt.take_rigid_divergence();
        self.take_error_hole_shown();
        let checked = self.in_body_of(id, ids, |e| e.lifted_body(id, name, equations));
        let shown = self.take_error_hole_shown();
        self.attempt.lambda_warnings.take();
        let mut branches = self.attempt.branch_errors.take();
        let Err(mut d) = checked else {
            return Vec::new();
        };
        let instead: Vec<Diagnostic> = (branches.iter_mut().filter(|e| e.is_untold()))
            .flat_map(Diagnostic::take_told_beside)
            .collect();
        trace::retain(&mut branches, |e| !e.is_untold());
        branches.extend(instead);
        let fatal = undo::fatal(&d);
        if shown {
            // The others may be about the gap too.
            d.take_beside();
        }
        if !fatal && (shown || d.code == goals::UNFINISHED) {
            return Vec::new();
        }
        if fatal {
            branches.clear();
        }
        let beside = retries::take_beside(&mut d);
        let told: Vec<&Diagnostic> = branches.iter().chain(retries::told(&d)).collect();
        let beside = (self.decl.said_where).without_follow_ups(&told, beside);
        branches.extend(beside);
        let mut out = vec![d];
        for b in branches {
            let at = b.labels.first().map(|l| l.span);
            if b.code == goals::UNFINISHED {
                continue;
            }
            match out
                .iter_mut()
                .find(|o| o.labels.first().map(|l| l.span) == at)
            {
                Some(o) => {
                    same_in_another_alternative(o, &b);
                }
                None => out.push(b),
            }
        }
        out
    }

    /// A refusal of the group as a whole, attributed to the member whose
    /// source holds all its labels. One that is about no one member (no
    /// label, labels in several members, or outside them all: a cycle of
    /// calls that don't terminate, say) is every member's: one copy each,
    /// which the caller reports once.
    fn blame_group(members: &[(usize, &Decl, &[Decl])], d: Diagnostic) -> Vec<(usize, Diagnostic)> {
        let holds = |signature: &Decl, equations: &[Decl], at: Span| {
            let (start, end) = equations
                .iter()
                .map(Decl::span)
                .chain([signature.span()])
                .filter(|s| s.file == at.file)
                .fold((u32::MAX, 0), |(a, b), s| (a.min(s.start), b.max(s.end)));
            start <= at.start && at.end <= end
        };
        if members.len() > 1
            && let Some(&(item, signature, equations)) = members
                .iter()
                .find(|(_, s, e)| d.primary_span().is_some_and(|at| holds(s, e, at)))
            && d.labels.iter().all(|l| holds(signature, equations, l.span))
        {
            return vec![(item, d)];
        }
        if members.len() > 1 {
            return members.iter().map(|m| (m.0, d.clone())).collect();
        }
        vec![(members[0].0, d)]
    }

    /// A group of definitions that may call each other (or one definition),
    /// given as module items: every signature, then every body, then the
    /// kernel admits them together, or none of them
    /// (docs/proposals/mutual-recursion.md §5.3). The diagnostics, each with
    /// the item it's about.
    /// A recursive group whose members are all `Partial` is translated
    /// instead (`partial.rs`); one mixing partial and total members is
    /// refused, after which its parts may be checked (`guessed_links.rs`).
    fn group(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
        recursive: bool,
    ) -> Vec<(usize, Diagnostic)> {
        for (_, _, equations) in members {
            self.look_for_nests(equations);
        }
        let mut found = self.group_checked(members, recursive);
        self.end_proof_time(members, &mut found);
        // Lints only for a declaration that checked: the errors come first.
        let failed = found
            .iter()
            .any(|(_, d)| d.severity == stitchwort_syntax::Severity::Error);
        let replayed = self.proofs_replayed();
        if replayed {
            self.goals.borrow_mut().lint_facts = lint::LintFacts::default();
        }
        for (index, decl, equations) in members.iter().filter(|_| !failed && !replayed) {
            if !matches!(decl, Decl::Signature { .. }) {
                continue;
            }
            let bodies: Vec<&Expr> = (equations.iter())
                .flat_map(|eq| match eq {
                    Decl::Equation { guard, rhs, .. } => {
                        guard.iter().map(|g| &g.cond).chain(rhs).collect()
                    }
                    _ => Vec::new(),
                })
                .collect();
            self.unit.module.item = Some(*index);
            let site = lint::Site {
                theorem: matches!(decl, Decl::Signature { theorem: true, .. }),
                instance: matches!(decl, Decl::Signature { instance: true, .. }),
                test: false,
                name: match decl {
                    Decl::Signature { name, .. } => Some(name.text.as_str()),
                    _ => None,
                },
                name_span: match decl {
                    Decl::Signature { name, .. } => Some(name.span),
                    _ => None,
                },
                group: (members.iter())
                    .filter_map(|(_, member, _)| match member {
                        Decl::Signature { name, .. } => Some(name.text.as_str()),
                        _ => None,
                    })
                    .collect(),
                signature: match decl {
                    Decl::Signature { ty, .. } => Some(ty),
                    _ => None,
                },
                extent: (members.len() > 1).then(|| {
                    (equations.iter())
                        .map(Decl::span)
                        .filter(|s| s.file == decl.span().file)
                        .fold(decl.span(), |at, s| at.to(s))
                }),
            };
            found.extend(
                self.lints_at(&site, &bodies)
                    .into_iter()
                    .map(|d| (*index, d)),
            );
            if self.lints_on() {
                let theorem = matches!(decl, Decl::Signature { theorem: true, .. });
                found.extend(
                    self.definition_clause_lints(decl, equations)
                        .into_iter()
                        .map(|d| (*index, d)),
                );
                // A member of a mutual group recurses through the others: a
                // fold's step calling them back wouldn't be structural.
                let mut folds = if members.len() == 1 {
                    lint::fold_lints(decl, equations, &|ty| self.is_std_list_type(ty))
                } else {
                    Vec::new()
                };
                // `List.foldRight` and `List.foldLeft` give values: neither
                // takes a result in `Type` (E-UNIVERSE).
                if let (false, Decl::Signature { name, .. }) = (folds.is_empty(), decl)
                    && lint::gives_a_type(self, name)
                {
                    folds.clear();
                }
                self.drop_unusable_replacements(&mut folds, site.name);
                found.extend(folds.into_iter().map(|d| (*index, d)));
                let mut patterns = self.shadowing(equations, theorem);
                self.add_unused_patterns(&mut patterns, self.unused_patterns(equations, theorem));
                found.extend(
                    (patterns.into_iter())
                        .chain(self.guard_repeats(equations))
                        .map(|d| (*index, d)),
                );
            }
        }
        let chains: Vec<Vec<Diagnostic>> = (members.iter())
            .map(|(_, _, equations)| {
                (crate::proof_chain::nests(equations).into_iter())
                    .map(|nest| crate::proof_chain::hint(nest, self.take_lint_calc(nest.span())))
                    .collect()
            })
            .collect();
        self.forget_lint_facts();
        for ((index, _, equations), chains) in (members.iter().zip(chains)).filter(|_| !replayed) {
            found.extend(
                chains
                    .into_iter()
                    .chain(crate::rewrite_then::warnings(equations))
                    .chain(crate::proof_word::warnings(equations))
                    .map(|d| (*index, d)),
            );
        }
        let attrs: Vec<(usize, &[stitchwort_syntax::ast::Attribute])> = (members.iter())
            .filter_map(|(index, decl, _)| match decl {
                Decl::Signature { attrs, .. } => Some((*index, attrs.as_slice())),
                _ => None,
            })
            .collect();
        self.note_proof_diagnostics(&found);
        if !failed {
            self.apply_allows(&attrs, &mut found);
        }
        found
    }

    fn group_checked(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
        recursive: bool,
    ) -> Vec<(usize, Diagnostic)> {
        // A library file's own definitions' equations its proofs name.
        self.ensure_loading_file_equations();
        let start = (self.kernel.env.def_count(), self.kernel.env.data_count());
        // `Builtins.sw`'s documentation of the names the checker knows.
        if let Some(done) = self.builtin_group(members) {
            return done;
        }
        // A `decreasing` definition gets no stand-in, so one whose body
        // didn't parse is failed without checking anything.
        let unparsed = |s: &Decl| match s {
            Decl::Signature {
                syntax_error: Some(at),
                ..
            } => Some(*at),
            _ => None,
        };
        let refused: Vec<(usize, Diagnostic)> = (members.iter())
            .filter(|(_, s, _)| {
                matches!(
                    s,
                    Decl::Signature {
                        decreasing: Some(_),
                        ..
                    }
                )
            })
            .filter_map(|(item, s, _)| Some((*item, module::unparsed_body(unparsed(s)?))))
            .collect();
        if !refused.is_empty() {
            return refused;
        }
        // In an interface pass, theorems whose proofs are left to the proof
        // job, decided from the source before anything is elaborated
        // (`cache/deferral.rs`). A `decreasing` theorem is then declared as
        // any other: its measure is part of its proof.
        let in_parts = self.unit.module.parts.checking;
        let deferred = !in_parts && self.defers_proofs(members);
        // Recursion on a measure (`decreasing.rs`).
        if !deferred
            && members.iter().any(|(_, s, _)| {
                matches!(
                    s,
                    Decl::Signature {
                        decreasing: Some(_),
                        ..
                    }
                )
            })
        {
            self.begin_proof_time(members);
            return self.decreasing_group(members);
        }
        let mut out = Vec::new();
        let mut ids = Vec::new();
        for &(item, signature, _) in members {
            self.unit.module.item = Some(item);
            let result = self.signature(signature);
            out.extend(self.unit.warnings.drain(..).map(|w| (item, w)));
            out.extend(
                self.attempt
                    .lambda_warnings
                    .take()
                    .into_iter()
                    .map(|w| (item, w)),
            );
            match result {
                Ok(id) => ids.push(id),
                Err(d) => out.push((item, d)),
            }
        }
        if ids.len() < members.len() {
            return out;
        }
        // What the statement is read again with if the proof fails, which
        // only the proof tells (`statement_again.rs`).
        let statement_rows = self.statement_rows(members);
        let deferred = deferred && statement_rows.is_empty();
        // `Delay` and its constants: signatures without equations in the
        // prelude, which the kernel admits as primitives.
        if let [(item, Decl::Signature { name: n, .. }, [])] = members
            && self.unit.loading_prelude
            && let Some(prim) = Primitive::named(&n.text)
            && let Ok(key) = self.declaration_key(n)
        {
            self.scope.insert(&key, Global::Def(ids[0]), n.span, false);
            match stitchwort_core::partial::define_primitive(&mut self.kernel, ids[0], prim) {
                Ok(()) => {
                    if let Some(b) = registry::bind_def(&mut self.kernel, ids[0]) {
                        debug_assert!(stitchwort_core::pins::pin(b).is_none(), "{b:?}");
                        if let Err(d) = registry::check_shape(&mut self.kernel, ids[0], b) {
                            out.push((*item, d));
                        }
                    }
                }
                Err(d) => out.push((*item, d)),
            }
            return out;
        }
        // `Float.add` and the other float primitives, likewise, in the
        // library's `std/Float/Float.sw` (crates/core/src/float.rs).
        if let [(item, Decl::Signature { name: n, .. }, [])] = members
            && self.unit.loading_prelude
            && let Some(op) = stitchwort_core::float::FloatOp::named(&n.text)
            && let Ok(key) = self.declaration_key(n)
        {
            self.scope.insert(&key, Global::Def(ids[0]), n.span, false);
            match stitchwort_core::float::define_primitive(&mut self.kernel, ids[0], op) {
                Ok(()) => {
                    if let Some(b) = registry::bind_def(&mut self.kernel, ids[0]) {
                        debug_assert!(stitchwort_core::pins::pin(b).is_none(), "{b:?}");
                        if let Err(d) = registry::check_shape(&mut self.kernel, ids[0], b) {
                            out.push((*item, d));
                        }
                    }
                }
                Err(d) => out.push((*item, d)),
            }
            return out;
        }
        // Every member can be referred to now, by its signature. None has a
        // body until the kernel admits them all, so none unfolds while the
        // others are checked.
        for (&(_, signature, _), id) in members.iter().zip(&ids) {
            if let Decl::Signature { name: n, .. } = signature
                && let Ok(key) = self.declaration_key(n)
            {
                self.scope.insert(&key, Global::Def(*id), n.span, false);
            }
        }
        // Their `unfolding` clauses, now that every member can be named.
        let mut refused = false;
        for (&(item, signature, _), id) in members.iter().zip(&ids) {
            self.unit.module.item = Some(item);
            if let Err(d) = self.resolve_unfolding(signature, *id, &ids) {
                out.push((item, d));
                refused = true;
            }
        }
        if refused {
            return out;
        }
        // Each default's helper, from the header alone, before any body.
        // Where they begin, and the warnings before theirs: they are made
        // again when a member with defaults is given another type (below).
        let defaults_start = self.kernel.mark();
        let before_defaults = self.unit.warnings.len();
        let reported_before_defaults = out.len();
        let made = self.group_defaults(members, &ids, &[], &mut out);
        if !made.is_empty() {
            out.extend(made);
            return out;
        }
        // A definition with a syntax error: its statement is checked (a
        // stand-in can be made for it), and its body for the errors of its
        // other lines, but it fails whatever that finds, so nothing in the
        // group is admitted (docs/proposals/syntax-error-recovery.md §4.1).
        if members.iter().any(|(_, s, _)| unparsed(s).is_some()) {
            for (&(item, signature, equations), id) in members.iter().zip(&ids) {
                let Some(at) = unparsed(signature) else {
                    continue;
                };
                self.unit.module.item = Some(item);
                if !equations.is_empty() {
                    let Decl::Signature { name, .. } = signature else {
                        unreachable!()
                    };
                    out.extend(
                        self.broken_body(*id, &ids, name, equations)
                            .into_iter()
                            .map(|d| (item, d)),
                    );
                }
                out.push((item, module::unparsed_body(at)));
            }
            return out;
        }
        if recursive {
            let partial = match members
                .iter()
                .zip(&ids)
                .map(|(&(_, _, equations), id)| self.partial_member(*id, equations))
                .collect::<Result<Vec<bool>>>()
            {
                Ok(partial) => partial,
                Err(d) => {
                    out.extend(Self::blame_group(members, d));
                    return out;
                }
            };
            if partial.iter().all(|p| *p) {
                out.extend(self.partial_group(members, &ids));
                return out;
            }
            if partial.iter().any(|p| *p) {
                let d = self.mixed_partial(members, &ids, &partial);
                self.unit
                    .module
                    .parts
                    .whole
                    .set(guessed_links::Whole::Refused);
                out.extend(Self::blame_group(members, d));
                return out;
            }
        }
        // A proof record (`cache::proof_record`): the proofs replayed from
        // one, or elaborated and recorded once the component is checked: the
        // whole component, so not for a part of one.
        if !deferred
            && !recursive
            && !in_parts
            && let Some(found) = self.proof_record_start(members, &ids, start, out.len())
        {
            out.extend(found);
            return out;
        }
        self.begin_proof_time(members);
        let mut bodies: Vec<(DefId, Term)> = Vec::new();
        let mut helpers: Vec<(DefId, Term)> = Vec::new();
        // What may be done that the body is checked again without if it fails
        // (`cases_followed.rs`).
        let may_start_over = matches!(members, [(_, Decl::Signature { theorem: true, .. }, _)]);
        let mut ways = cases_followed::Ways::all_if(may_start_over);
        // The check of a body that is made again without.
        let mut started_over = None;
        // What the kernel said of the group, if that was before its turn below.
        let mut settled = None;
        self.decl.local_helpers.clear();
        self.decl.preadmitted.borrow_mut().clear();
        // Where the bodies begin again when a member is given another type
        // after a body that calls it was checked (below).
        let bodies_start = self.kernel.mark();
        // What is reported before any body, the defaults' warnings included:
        // a restart keeps it.
        let mut reported = out.len();
        // The members given a total row so far, each with the place that
        // needed it.
        let mut retyped: Vec<(DefId, Option<Span>)> = Vec::new();
        let mut index = 0;
        // A deferred proof isn't elaborated: its theorem is left stated
        // below, where the full check defines it.
        while index < members.len() && !deferred {
            let ((item, signature, equations), id) = (members[index], &ids[index]);
            index += 1;
            let Decl::Signature { name: def_name, .. } = signature else {
                unreachable!()
            };
            self.unit.module.item = Some(item);
            self.unit.module.phase = Phase::Body;
            self.clear_metas();
            self.attempt.branch_errors.take();
            self.attempt.take_rigid_divergence();
            self.caches.cost_wanted.borrow_mut().clear();
            let mut start = self.kernel.mark();
            self.keep_declared();
            let before = self.before_body(ways);
            let mut checked =
                self.in_body_of(*id, &ids, |e| e.lifted_body(*id, def_name, equations));
            // A body that failed at a `M.cost` whose time functions aren't
            // made yet is checked again once they are (`time.rs`,
            // `make_cost_times_after_failure`), as below for a total row.
            while matches!(&checked, Err(d) if !undo::fatal(d))
                && self.make_cost_times_after_failure()
            {
                let fired = checked
                    .as_ref()
                    .err()
                    .map(|first| retries::fire(retries::Site::CostTimes, None, first));
                start = self.kernel.mark();
                self.clear_metas();
                self.attempt.branch_errors.take();
                self.attempt.take_rigid_divergence();
                checked = self.in_body_of(*id, &ids, |e| e.lifted_body(*id, def_name, equations));
                if let Some(fired) = fired {
                    fired.outcome(&checked);
                }
            }
            // Before its type is changed for what it failed with.
            if let Err(first) = &checked
                && self.starts_over(first, &before, start.clone())
            {
                let site = self.decl.cases_followed.site();
                started_over = Some(retries::fire(site, None, first));
                ways = self.decl.cases_followed.fewer();
                index = 0;
                continue;
            }
            // A body that moves a computation in its bare row `{e}` into a
            // handler's row needs `e` total: checked again with it
            // (docs/proposals/partial-stage-3.md §2.2, D1215). So is one
            // that fails after comparing such a computation with something
            // it couldn't be compared with while `e` may be partial. Only
            // those: any other failure would fail the same way again, so
            // isn't checked twice (SW-439).
            if self.attempt.take_rigid_divergence()
                && let Err(d) = &checked
                && !undo::fatal(d)
            {
                let at = d.labels.first().map(|l| l.span);
                match self.retype_total(signature, *id, start.clone()) {
                    Ok(true) => {
                        let first = !retyped.iter().any(|(r, _)| r == id);
                        if first {
                            retyped.push((*id, at));
                        }
                        // An earlier member's body that calls this one was
                        // checked against the type it had, so its call
                        // passes a divergence index the new type doesn't
                        // take, and the kernel would refuse it: every body
                        // is checked again from the first, against the
                        // types the members have now. Once for each member
                        // retyped, so this ends.
                        let stale = (bodies.iter().chain(&helpers))
                            .flat_map(|(_, body)| body.subterms())
                            .any(|(t, _)| matches!(t, Term::Def(d) if d == id));
                        // Its defaults' helpers and their table are in terms
                        // of its parameters by position, and the new type
                        // has no divergence index among them: the group's
                        // helpers are made again against the types the
                        // members have now, and so every body is checked
                        // again too, as the helpers' numbers may differ.
                        let defaulted = first && self.tables.param_defaults.contains_key(id);
                        if defaulted {
                            bodies.clear();
                            helpers.clear();
                            out.truncate(reported_before_defaults);
                            self.attempt.lambda_warnings.take();
                            self.decl.local_helpers.clear();
                            self.keep_nothing_since(defaults_start.clone());
                            self.forget_failed_run();
                            self.unit.warnings.truncate(before_defaults);
                            let total: Vec<DefId> = retyped.iter().map(|(r, _)| *r).collect();
                            let made = self.group_defaults(members, &ids, &total, &mut out);
                            if !made.is_empty() {
                                out.extend(made);
                                return out;
                            }
                            reported = out.len();
                            index = 0;
                            continue;
                        }
                        if first && stale {
                            bodies.clear();
                            helpers.clear();
                            out.truncate(reported);
                            self.attempt.lambda_warnings.take();
                            self.decl.local_helpers.clear();
                            self.keep_nothing_since(bodies_start.clone());
                            self.forget_failed_run();
                            index = 0;
                            continue;
                        }
                        let fired = retries::fire(retries::Site::RetypeTotal, None, d);
                        self.clear_metas();
                        self.attempt.branch_errors.take();
                        checked =
                            self.in_body_of(*id, &ids, |e| e.lifted_body(*id, def_name, equations));
                        fired.outcome(&checked);
                    }
                    Ok(false) => {}
                    Err(e) => checked = Err(e),
                }
            }
            if let Err(first) = &checked
                && self.starts_over(first, &before, start.clone())
            {
                let site = self.decl.cases_followed.site();
                started_over = Some(retries::fire(site, None, first));
                ways = self.decl.cases_followed.fewer();
                index = 0;
                continue;
            }
            // The declaration has failed for good.
            let checked = checked.or_else(|first| {
                let attempt = |e: &mut Self| {
                    e.in_body_of(*id, &ids, |e| e.lifted_body(*id, def_name, equations))
                };
                match self.has_last_check(&first) {
                    true => self.checked_last(first, &before, start.clone(), attempt),
                    false => self.cases_followed(first, &before, start.clone(), attempt),
                }
            });
            let checked = checked.map_err(|first| self.decl.last_check.told_for(first));
            // Not at a type it was given for its proof, which has other rows.
            let checked = checked.or_else(|first| {
                if !retyped.is_empty() {
                    return Err(first);
                }
                let theorem = (*id, signature, equations);
                let rows = &statement_rows;
                let again = self.statement_again(theorem, rows, first, &before, start.clone())?;
                settled = Some(Ok(()));
                Ok(again)
            });
            let checked = checked.map_err(|first| {
                self.said_where(first, &before, start.clone(), |e| {
                    e.in_body_of(*id, &ids, |e| e.lifted_body(*id, def_name, equations))
                })
            });
            let checked = checked.map_err(|first| {
                self.both_branches(first, &before, start.clone(), |e| {
                    e.in_body_of(*id, &ids, |e| e.lifted_body(*id, def_name, equations))
                })
            });
            let checked = checked.map_err(|first| {
                self.closed_arms(first, &before, start.clone(), |e| {
                    e.in_body_of(*id, &ids, |e| e.lifted_body(*id, def_name, equations))
                })
            });
            if let Some(again) = started_over.take() {
                again.outcome(&checked);
            }
            match checked {
                Ok((body, joined)) => {
                    if settled.is_none() && self.decl.cases_followed.may_start_over() {
                        let group: Vec<_> = std::iter::once((*id, body.clone()))
                            .chain(joined.iter().cloned())
                            .collect();
                        let (kernel, tables) = (&mut self.kernel, &self.tables);
                        match kernel::define_group_or_leave(kernel, tables, &group) {
                            Ok(()) => settled = Some(Ok(())),
                            Err(d) if self.starts_over(&d, &before, start) => {
                                let site = self.decl.cases_followed.site();
                                started_over = Some(retries::fire(site, None, &d));
                                ways = self.decl.cases_followed.fewer();
                                index = 0;
                                continue;
                            }
                            Err(d) => settled = Some(Err(d)),
                        }
                    }
                    bodies.push((*id, body));
                    helpers.extend(joined);
                    if let Some((_, Some(at))) = retyped.iter().find(|(r, _)| r == id) {
                        self.tables
                            .total_rows
                            .insert(&self.session.owners, *id, *at);
                    }
                }
                Err(d) => self.report_failed_body(item, d, &mut out),
            }
            out.extend(
                self.attempt
                    .lambda_warnings
                    .take()
                    .into_iter()
                    .map(|w| (item, w)),
            );
        }
        self.decl.cases_followed.no_more_looks();
        self.decl.last_check.begin(true);
        if !deferred && bodies.len() < members.len() {
            bodies.extend(helpers);
            self.note_real_uses(members, &ids, &bodies);
            return out;
        }
        self.unit.module.item = Some(members[0].0);
        bodies.extend(helpers);
        // A group of several declarations may be joined only by a guess at
        // what a dot call means: the kernel gets the groups the checked
        // bodies really make. One declaration stays one group with its
        // helpers.
        let defined = if let Some(settled) = settled {
            settled
        } else if deferred {
            // Each member is final once stated, so a mutual group is
            // settled one member at a time. The deferral rule left out
            // everything `leave_stated` refuses but a statement that
            // relies on a failed declaration, which fails the pass.
            ids.iter().try_for_each(|&id| {
                kernel::leave_stated(&mut self.kernel, id)?;
                self.session.cache_stats.deferred += 1;
                Ok(())
            })
        } else if members.len() > 1 {
            kernel::define_reference_groups(&mut self.kernel, &self.tables, &bodies)
        } else {
            kernel::define_group(&mut self.kernel, &self.tables, &bodies)
        };
        if let Err(d) = defined {
            self.note_real_uses(members, &ids, &bodies);
            let d = self.explain_lifted(self.explain_type_argument(d));
            let d = self.explain_container_recursion(d, &bodies);
            // The kernel checks the long term the group built, so the
            // source expression is still here to explain it (D2844).
            let d = if d.is_resource() {
                let chain = members
                    .iter()
                    .flat_map(|(_, _, equations)| equations.iter())
                    .find_map(|decl| match decl {
                        Decl::Equation {
                            rhs: Some(expr), ..
                        } => Some(expr),
                        _ => None,
                    });
                match chain {
                    Some(expr) => crate::numbers::long_chain_note(expr, d),
                    None => d,
                }
            } else {
                d
            };
            out.extend(Self::blame_group(members, d));
            return out;
        }
        let local_helpers = self.decl.local_helpers.clone();
        if let Err(d) = self.bind_local_helpers() {
            out.extend(Self::blame_group(members, d));
        }
        for (&(item, signature, _), id) in members.iter().zip(&ids) {
            self.unit.module.item = Some(item);
            if let Err(d) = self.after_definition(signature, *id) {
                out.push((item, d));
            }
            out.extend(self.unit.warnings.drain(..).map(|w| (item, w)));
            if let Decl::Signature {
                name, unfolding, ..
            } = signature
                && unfolding.is_empty()
                && let Err(d) = self.opaque_unfold(name, *id)
            {
                out.push((item, d));
            }
        }
        // Each member's equations (`equations.rs`), once all are final,
        // and their local definitions'. The library's and the core's are
        // made on demand (their local definitions' still here).
        if let Err(d) = self.local_equations(&local_helpers, false) {
            out.extend(Self::blame_group(members, d));
        }
        if self.defers_equations() {
            return out;
        }
        for &(item, signature, equations) in members {
            self.unit.module.item = Some(item);
            let Decl::Signature { name, opaque, .. } = signature else {
                continue;
            };
            let Ok(key) = self.declaration_key(name) else {
                continue;
            };
            let Some(id) = self.lookup_def(&key) else {
                continue;
            };
            // A sealed definition (`abstract_types.rs`) is opaque with no
            // `opaque` written.
            let kind = if *opaque || self.kernel.def(id).opaque() {
                equations::Kind::Opaque
            } else {
                equations::Kind::Plain
            };
            if let Err(d) = self.generate_equations(id, signature, equations, kind) {
                out.push((item, d));
            }
        }
        out
    }

    /// Elaborates a definition's signature and declares it to the kernel,
    /// without making its name refer to it.
    fn signature(&mut self, signature: &Decl) -> Result<DefId> {
        let Decl::Signature {
            name: def_name,
            ty,
            theorem,
            export,
            synonym,
            instance,
            decreasing: _,
            opaque: _,
            unfolding: _,
            defaults,
            attrs: _,
            syntax_error: _,
            span,
        } = signature
        else {
            unreachable!()
        };
        self.check_unfolding_clause(signature)?;
        if *export && let Some(default) = defaults.iter().flatten().next() {
            return Err(Diagnostic::error(
                "E-EXPORT",
                format!("`{}` can't be exported yet", def_name.text),
            )
            .with_label(default.span(), "a parameter with a default value")
            .with_note(
                "an exported function's parameters can't have default values yet; export a \
                 function without them that calls this one",
            ));
        }
        let attributes = self.definition_attributes(signature)?;
        let no_receiver = attributes.no_receiver;
        if let Some(span) = attributes.tailrec
            && mentions_ability(ty, "Partial")
        {
            return Err(Diagnostic::error(
                "E-ATTRIBUTE",
                "`tailrec` can't be used on a partial definition yet",
            )
            .with_label(span, "on a definition with `{Partial}` in its type")
            .with_note(
                "a partial definition is run by its own machine, which loops its tail calls \
                 already (docs/proposals/partial.md); @[tailrec] checks terms of a different \
                 shape, which it doesn't cover yet",
            ));
        }
        let key = self.check_new_name(def_name)?;
        self.clear_metas();
        self.unit.module.phase = Phase::Signature;
        self.caches.cost_wanted.borrow_mut().clear();
        let warnings = self.unit.warnings.len();
        let lambda_warnings = self.attempt.lambda_warnings.borrow().len();
        let lint_facts = self.pending_lint_facts();
        let mut start = self.kernel.mark();
        self.attempt.take_rigid_divergence();
        let mut typed = self.signature_type(ty, *instance, *span, &key);
        // A `M.cost` in it that needs time functions not made yet: nothing
        // is declared so far, so they are made and the type read again
        // (`time.rs`, `make_wanted_cost_times`).
        while matches!(&typed, Err(d) if !undo::fatal(d)) && self.make_wanted_cost_times() {
            self.unit.warnings.truncate(warnings);
            self.clear_metas();
            start = self.kernel.mark();
            self.attempt.take_rigid_divergence();
            typed = self.signature_type(ty, *instance, *span, &key);
        }
        // Like a body ([`Self::group`]), a signature that failed after meeting
        // a computation in `{e}` where only total code can go is read again
        // with `e` total: a statement that gives its `run` to a law whose own
        // row is declared (docs/proposals/partial-stage-3.md §2.2, D1215).
        let mut total = None;
        if self.attempt.take_rigid_divergence()
            && let Err(first) = &typed
            && !undo::fatal(first)
            && !autobind::auto_bound(self, ty)?.indexed_rows.is_empty()
        {
            total = Some(first.labels.first().map_or(*span, |l| l.span));
            let fired = retries::fire(retries::Site::RetypeTotal, None, first);
            self.keep_nothing_since(start);
            self.forget_failed_run();
            self.decl.preadmitted.borrow_mut().kept = None;
            (self.attempt.lambda_warnings.borrow_mut()).truncate(lambda_warnings);
            self.drop_lint_facts_since(lint_facts);
            typed = self.total_signature_type(ty, *instance, *span, &key, warnings);
            fired.outcome(&typed);
        }
        let (ty, notes) = typed?;
        self.check_redundant(&ty, def_name.span)?;
        let id = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &scope::display(&key).into(),
            &ty,
            *theorem,
            *export,
            *span,
        )
        .map_err(|d| {
            let d = self.explain_type_argument(d);
            notes.iter().fold(d, |d, n| d.with_note(n.clone()))
        })?;
        if let Some(at) = total {
            self.tables.total_rows.insert(&self.session.owners, id, at);
        }
        if let Some(item) = self.unit.module.item {
            self.unit.module.note_def(id, item);
        }
        if attributes.tailrec.is_some() {
            kernel::mark_tailrec(&mut self.kernel, id);
        }
        self.mark_opaque_signature(signature, id);
        // A dictionary keeps its name in what uses it (stage 1, item 13).
        if self.is_dictionary_type(&self.kernel.def(id).ty().clone())? {
            kernel::mark_folded(&mut self.kernel, id);
        }
        if *instance {
            self.register_instance(id, def_name)?;
        }
        // D307: a function in a type's namespace takes that type's value
        // first, unless it opts out (D309). Theorems follow their functions'
        // order (D308) without the warning.
        let plain = !*theorem && !*instance && !*export && !*synonym;
        if plain && !no_receiver && !self.tables.helper_keys.contains_key(&key) {
            let cx = Ctx::new(self, *span);
            if let Some(warning) = dot::receiver_not_first(&cx, id, def_name.span)? {
                self.unit.warnings.push(warning);
            }
        }
        Ok(id)
    }

    /// A helper for each default value in the headers of `members` (the
    /// definitions `ids`), those in `total` read with their row variables
    /// total ([`Self::retype_total`]), as those are whose signature was:
    /// the errors, none if all were made.
    ///
    /// The warnings found in the default values go to `warnings` here, each
    /// with its own member: left waiting, they would be taken for the first
    /// body's, and dropped with them when the bodies are checked again.
    fn group_defaults(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
        ids: &[DefId],
        total: &[DefId],
        warnings: &mut Vec<(usize, Diagnostic)>,
    ) -> Vec<(usize, Diagnostic)> {
        let mut out = Vec::new();
        for (&(item, signature, _), id) in members.iter().zip(ids) {
            self.unit.module.item = Some(item);
            let total = total.contains(id) || self.tables.total_rows.contains_key(id);
            if let Err(d) = self.param_defaults(signature, *id, total) {
                out.push((item, d));
            }
            let found = self.attempt.lambda_warnings.take();
            warnings.extend(found.into_iter().map(|w| (item, w)));
        }
        out
    }

    /// Checks pending definition `id`'s signature again with its row
    /// variables total, and gives it that type: its body needs them total,
    /// as it moves a computation in `{e}` into a total row, such as a pure
    /// helper's (docs/proposals/partial-stage-3.md §2.2, D1215). `false` if
    /// the signature has no row variable with a divergence index, or was read
    /// so already, so nothing changes.
    ///
    /// The earlier run at the body, begun at `start`, is forgotten, what it
    /// admitted early with it: that has the row it was checked at.
    pub(crate) fn retype_total(
        &mut self,
        signature: &Decl,
        id: DefId,
        start: stitchwort_core::globals::KernelMark,
    ) -> Result<bool> {
        let Decl::Signature {
            name: def_name,
            ty,
            instance,
            span,
            ..
        } = signature
        else {
            unreachable!()
        };
        let key = self.declaration_key(def_name)?;
        let auto = autobind::auto_bound(self, ty)?;
        if auto.indexed_rows.is_empty() || self.tables.total_rows.contains_key(&id) {
            return Ok(false);
        }
        self.keep_nothing_since(start);
        self.forget_failed_run();
        self.unit.module.phase = Phase::Signature;
        let warnings = self.unit.warnings.len();
        let retyped = self.total_signature_type(ty, *instance, *span, &key, warnings);
        // It says again what the first reading said.
        self.unit.warnings.truncate(warnings);
        kernel::retype_def(&mut self.kernel, &self.tables, id, &retyped?.0)?;
        self.unit.module.phase = Phase::Body;
        Ok(true)
    }

    /// [`Self::signature_type`] with the row variables of the signature
    /// total, the warnings from `warnings` on (an earlier reading's)
    /// dropped.
    fn total_signature_type(
        &mut self,
        ty: &Expr,
        instance: bool,
        span: Span,
        key: &str,
        warnings: usize,
    ) -> Result<(Term, Vec<String>)> {
        self.unit.warnings.truncate(warnings);
        self.decl.total_rows_only.set(true);
        let typed = self.signature_type(ty, instance, span, key);
        self.decl.total_rows_only.set(false);
        typed
    }

    /// [`Self::signature_type_once`], checked further if it fails.
    fn signature_type(
        &mut self,
        ty: &Expr,
        instance: bool,
        span: Span,
        key: &str,
    ) -> Result<(Term, Vec<String>)> {
        self.stated_further(|e| e.signature_type_once(ty, instance, span, key))
    }

    /// A definition's signature `ty`, elaborated and finished, with its
    /// implicitly bound variables in front, and the notes the kernel's
    /// errors about it should carry.
    fn signature_type_once(
        &mut self,
        ty: &Expr,
        instance: bool,
        span: Span,
        key: &str,
    ) -> Result<(Term, Vec<String>)> {
        self.decl.bool_statement.set(None);
        let auto = autobind::auto_bound(self, ty)?;
        // A name that would have been a type variable, but is the name of
        // something in this module.
        let mut notes = Vec::new();
        for used in &auto.shadowing {
            let (defined, declared, label) = match self.resolve(&used.text) {
                scope::Resolved::Found {
                    span,
                    level: scope::Level::Module,
                    ..
                } => (
                    span,
                    "the declaration of that name in this module".to_string(),
                    format!("this is the module's `{}`", used.text),
                ),
                scope::Resolved::Found { span, key, .. } => {
                    let full = scope::display(key);
                    (span, format!("`{full}`"), format!("this is `{full}`"))
                }
                _ => continue,
            };
            self.unit.warnings.push(
                Diagnostic::warning(
                    "W-MODULE-NAME",
                    format!(
                        "`{}` in this type is {declared}, not a type variable",
                        used.text
                    ),
                )
                .with_label(used.span, label)
                .with_label(defined, format!("`{}` is defined here", used.text))
                .with_note(autobind::shadowing_cure(&used.text)),
            );
            notes.push(autobind::shadowing_note(&used.text));
        }
        let with_notes = |e: &Self, d: Diagnostic| {
            let at = d.labels.first().map(|l| l.span);
            let d = e.explain_shadowing(&auto.shadowing, auto.explain(e, d));
            // The name the error is at has its note already.
            (auto.shadowing.iter())
                .filter(|n| Some(n.span) != at)
                .fold(d, |d, n| d.with_note(autobind::shadowing_note(&n.text)))
        };
        *self.decl.owner.borrow_mut() = vec![key.to_string()];
        self.attempt.local_keys.borrow_mut().clear();
        // A row variable used only as a row's tail, `{e}` or `{A | e}`, gets
        // a divergence index beside it, so it may stand for a partial row
        // (docs/proposals/partial-stage-3.md §2.2, D1214;
        // docs/proposals/partial-handlers.md §4, D1255).
        let divergence = match self.kernel.env.registry().data(Builtin::Divergence) {
            Some(d) if !self.decl.total_rows_only.get() => Some(d),
            _ => None,
        };
        let ty = (|| {
            let mut cx = Ctx::new(self, span);
            let mut binders: Vec<(Name, Term)> = Vec::new();
            for n in &auto.names {
                // The type of an implicitly bound variable is worked out from
                // how it's used (usually `Type`).
                cx.span = n.span;
                let dom = cx.fresh_meta();
                let value = cx.eval(&dom)?;
                binders.push((name(n), dom));
                cx.bind(&n.text, value);
                if let Some(d) = divergence
                    && auto.indexed_rows.contains(&n.text)
                {
                    let x = effects::divergence_name(&n.text);
                    binders.push((x.as_str().into(), Term::Data(d, Vec::new())));
                    cx.bind(&x, Value::Data(d, Vec::new().into()));
                }
            }
            cx.span = span;
            cx.e.decl.in_instance_signature.set(instance);
            let checked = crate::queue::framed(&mut cx, |cx| check_type(cx, ty), |_| auto.frame());
            cx.e.decl.in_instance_signature.set(false);
            let (mut term, _) = checked?;
            for (x, dom) in binders.into_iter().rev() {
                term = Term::Pi(
                    x,
                    Icit::Implicit,
                    Rc::new(dom),
                    Rc::new(term),
                    ProofMark::Unknown,
                );
            }
            Ok(term)
        })();
        self.decl.owner.borrow_mut().clear();
        let ty = ty.map_err(|d| with_notes(self, d))?;
        // A `match` in the signature is admitted before it (§2.2): it can't
        // refer to the definition, which isn't declared yet.
        self.lift_signature(key, &ty)
            .map_err(|d| with_notes(self, d))?;
        // (The unfinished term is dropped here, not kept alive while the
        // kernel checks the finished one.)
        let unfinished = ty;
        let waiting = rows::waiting_rows(self)?;
        let ty = self
            .finish(&unfinished, 0)
            .map_err(|d| with_notes(self, d))?;
        *self.decl.header_rows.borrow_mut() = rows::header_rows(self, waiting);
        *self.decl.header_literals.borrow_mut() = numbers::header_literals(self);
        Ok((ty, notes))
    }

    /// After a definition is admitted: registering natives (in the prelude)
    /// and an export's validators.
    fn after_definition(&mut self, signature: &Decl, id: DefId) -> Result<()> {
        self.set_run_bodies()?;
        self.route_run_twins(id)?;
        let Decl::Signature {
            export, instance, ..
        } = signature
        else {
            unreachable!()
        };
        if *instance {
            self.validate_instance(id)?;
            let at = self.kernel.def(id).span();
            self.check_instance_readings(id, at);
        }
        // Filed once proved, so its own proof reads its test as it would
        // without it.
        let attributes = self.definition_attributes(signature)?;
        if let Some(at) = attributes.reading {
            self.register_reading(id, at)?;
            self.check_reading_decisions(id, at);
        }
        if let Some((tag, at)) = attributes.walk {
            self.register_walk(id, tag, at)?;
        }
        if let Some((tag, what)) = attributes.shared {
            (self.tables.shared_marks).insert(&self.session.owners, id, (tag.to_string(), what));
        }
        if let Some(help) = attributes.auto_help {
            (self.tables.auto_helps).insert(&self.session.owners, id, help);
        }
        if let Some((owner, at)) = &attributes.time {
            self.declare_time_of(id, owner, *at)?;
        }
        if let Some((owner, at)) = &attributes.native_time {
            self.declare_native_time(id, owner, *at)?;
        }
        if self.kernel.def(id).tailrec() {
            self.check_tailrec(id)?;
        }
        if self.unit.loading_prelude {
            self.bind_builtin_def(id)?;
        }
        if *export {
            self.add_validators(id)?;
        }
        let copies = self.array_copy_warnings(id);
        self.unit.warnings.extend(copies);
        Ok(())
    }

    /// Binds the built-in data type the prelude's or a library file's final
    /// data type `d` is, if any, and tells the evaluator about it. Replaying
    /// a library file from the check cache binds through this too.
    pub(crate) fn bind_builtin_data(&mut self, d: DataId) -> Result<()> {
        let bound = registry::bind_data(&mut self.kernel, d);
        if let Some(b) = bound {
            pins::check_bound_data(&mut self.kernel, d, b)?;
        }
        match bound {
            Some(Builtin::Nat) => native::register_nat(&mut self.kernel, d)?,
            Some(Builtin::Bool) => native::register_bool(&mut self.kernel, d)?,
            Some(Builtin::Float) => stitchwort_core::float::register_data(&mut self.kernel, d)?,
            // `Char` comes after `List`. If either isn't the declaration
            // the compact representation of text was written for, text
            // literals are constructors instead (and a test fails).
            Some(Builtin::Char) => {
                if let Some(list) = self.kernel.env.registry().data(Builtin::List) {
                    chars::register(&mut self.kernel, list, d);
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Binds the built-in definition the prelude's or a library file's
    /// final definition `id` is, if any, with its native implementation.
    /// Replaying a library file from the check cache binds through this too.
    /// A pinned definition that isn't the pinned one refuses the library
    /// (`stitchwort_core::pins`), unless a test lets it fall back.
    pub(crate) fn bind_builtin_def(&mut self, id: DefId) -> Result<()> {
        let Some(b) = registry::bind_def(&mut self.kernel, id) else {
            return Ok(());
        };
        registry::check_shape(&mut self.kernel, id, b)?;
        if self.pins_fall_back() && pins::stale_def(&mut self.kernel, id, b) {
            return Ok(());
        }
        pins::check_bound_def(&mut self.kernel, id, b)?;
        match b {
            // `+` computes on its second argument too from here on.
            Builtin::NatAddSucc => stitchwort_core::nat_add::register(&mut self.kernel, id)?,
            b if stitchwort_core::float::PINNED_DEFS.contains(&b) => {
                stitchwort_core::float::register_def(&mut self.kernel, id, b)?;
            }
            b if RUN_LOOPS.iter().any(|row| row.builtin == b) => self.run_loop_body(id, b)?,
            b if stitchwort_core::row_shortcut::DEFS.contains(&b) => {
                stitchwort_core::row_shortcut::register(&mut self.kernel, id, b)?;
            }
            b => {
                if let Some(op) = Native::ALL.into_iter().find(|n| n.builtin() == b) {
                    native::register_native(&mut self.kernel, id, op)?;
                }
            }
        }
        Ok(())
    }

    /// Whether a stale pin falls back to the definition as written (tests
    /// only; the flake's binaries always refuse).
    fn pins_fall_back(&self) -> bool {
        #[cfg(feature = "test-bypass")]
        return self.options.stale_pins_fall_back;
        #[cfg(not(feature = "test-bypass"))]
        false
    }

    /// Gives built-in `b` (`id`), if it has a row in [`RUN_LOOPS`], the run
    /// body that row names. A replayed one has it already.
    fn run_loop_body(&mut self, id: DefId, b: Builtin) -> Result<()> {
        if self.kernel.def(id).own_run_body().is_some() {
            return Ok(());
        }
        let Some(row) = RUN_LOOPS.iter().find(|row| row.builtin == b) else {
            return Ok(());
        };
        #[cfg(feature = "test-bypass")]
        let wrong = self.options.wrong_run_body == Some(b);
        #[cfg(not(feature = "test-bypass"))]
        let wrong = false;
        let Some(body) = self.run_loop_term(id, row, wrong) else {
            return Ok(());
        };
        kernel::set_run_body(&mut self.kernel, id, &body)
    }

    /// The run body for `id` from its row: the loop form applied to every
    /// parameter of `id`, read off `id`'s type, then to the row's
    /// `extra_nats`. The kernel checks it has `id`'s type, so a loop whose
    /// parameters differ is refused there. `wrong` is only for a test that
    /// writes an entry with a wrong run body: the outer binder gets another
    /// name, which the replay's comparison sees.
    fn run_loop_term(&self, id: DefId, row: &RunLoop, wrong: bool) -> Option<Term> {
        let lp = self.kernel.env.registry().def(row.loop_form)?;
        let def = self.kernel.def(id);
        let arity = def.arity();
        let mut binders = Vec::with_capacity(arity);
        let mut ty = def.ty().strip_loc();
        while binders.len() < arity {
            let Term::Pi(name, icit, _, cod, _) = ty else {
                return None;
            };
            binders.push((name.clone(), *icit));
            ty = cod.strip_loc();
        }
        let mut call = Term::Def(lp);
        for (i, (_, icit)) in binders.iter().enumerate() {
            call = Term::app_icit(call, Term::Var(arity - 1 - i), *icit);
        }
        for &n in row.extra_nats {
            call = Term::app(call, Term::Nat(Rc::new(n.into())));
        }
        Some(
            binders
                .into_iter()
                .enumerate()
                .rev()
                .fold(call, |body, (i, (name, icit))| {
                    let name = if wrong && i == 0 {
                        "wrong".into()
                    } else {
                        name
                    };
                    Term::Lam(name, icit, Rc::new(body), ProofMark::Unknown)
                }),
        )
    }

    /// Whether `id` is a built-in with a row in [`RUN_LOOPS`] and, if so,
    /// whether its run body is the one [`Self::run_loop_body`] gives it, for
    /// a replay that admitted the entry's without checking: the body is made
    /// again as the elaborator makes it and compared with what is there (the
    /// kernel stores a body as checked, so the raw one can't be compared).
    /// Leaves the made one in. `None` for a definition without a row; the
    /// row is looked up by `is_def`, which is false while a library
    /// built-in's file hasn't loaded.
    pub(crate) fn run_loop_body_is_ours(&mut self, id: DefId) -> Result<Option<(Builtin, bool)>> {
        let Some(row) = RUN_LOOPS
            .iter()
            .find(|row| self.kernel.env.registry().is_def(row.builtin, id))
        else {
            return Ok(None);
        };
        let replayed = self.kernel.def(id).own_run_body().map(|t| format!("{t:?}"));
        kernel::clear_run_body(&mut self.kernel, id);
        self.run_loop_body(id, row.builtin)?;
        let ours = self.kernel.def(id).own_run_body().map(|t| format!("{t:?}"));
        Ok(Some((row.builtin, ours == replayed)))
    }

    /// For each proof parameter of an export, a decision procedure that the
    /// extracted JS runs on its inputs (DESIGN.md §12). A proof parameter with
    /// no decision procedure can't be checked at runtime, so the export is
    /// refused. The parameters are read as the runtimes read them, through
    /// the opaque definitions it unfolds (`erase::def_telescope`), and the
    /// procedures are found under its transparency set, as the kernel checks
    /// them.
    fn add_validators(&mut self, id: DefId) -> Result<()> {
        let Some(decidable) = self.kernel.env.registry().data(Builtin::Decidable) else {
            return Ok(()); // no prelude
        };
        let def = self.kernel.def(id);
        let (name, span) = (def.name().clone(), def.span());
        let tel = stitchwort_core::erase::def_telescope(&self.ev(), id)?;
        let set = kernel::transparency_set(&self.ev(), id, &[id])?;
        let guard = (self.attempt.store).open_only(&self.kernel.machine.transparent, set);
        let found = self.find_validators(&tel, &name, span);
        drop(guard);
        self.clear_metas();
        for (i, decision) in found? {
            kernel::add_validator(&mut self.kernel, id, i, decidable, &decision)?;
        }
        // Records crossing the boundary with proof fields need decision
        // procedures for those too (docs/proposals/records.md §11.3).
        let crossing: Vec<Value> = tel
            .params
            .iter()
            .filter(|(_, _, erased)| !erased)
            .map(|(_, ty, _)| ty.clone())
            .chain([tel.result.clone()])
            .collect();
        let mut seen = stitchwort_core::collections::HashSet::default();
        for ty in &crossing {
            self.record_validators(ty, &name, span, &mut seen)?;
        }
        Ok(())
    }

    /// A decision procedure for each proof parameter in `tel`, by position,
    /// or `E-EXPORT` for the first that has none.
    fn find_validators(
        &mut self,
        tel: &kernel::Telescope,
        name: &str,
        span: Span,
    ) -> Result<Vec<(usize, Term)>> {
        let mut found = Vec::new();
        for (i, (_, ty, erased)) in tel.params.iter().enumerate() {
            if !erased || kernel::is_type_former(&self.ev(), i, ty)? {
                continue; // runtime data, or a type parameter (refused when exporting)
            }
            self.clear_metas();
            let mut cx = Ctx::from_parts(
                self,
                (0..i).map(Value::var_unmarked).collect(),
                tel.params[..i].iter().map(|(_, t, _)| t.clone()).collect(),
                tel.params[..i].iter().map(|(x, _, _)| x.clone()).collect(),
                span,
            );
            let shown = cx.show(ty);
            let decision = auto::decide(&mut cx, ty, 0).map_err(|_| {
                Diagnostic::error("E-EXPORT", format!("`{name}` can't be exported"))
                    .with_label(
                        span,
                        format!("its precondition `{shown}` can't be checked at runtime"),
                    )
                    .with_note("an exported function's proof arguments need a decision procedure (an `instance` returning `Decidable …`)")
            })?;
            found.push((i, self.finish(&decision, i)?));
        }
        Ok(found)
    }

    /// A definition's body, before metavariable solutions are substituted.
    fn body_term(&self, id: DefId, def_name: &ast::Name, equations: &[Decl]) -> Result<Term> {
        let g = &self.ev();
        let mut cx = Ctx::new(self, def_name.span);
        let written = Rc::new(g.def(id).ty().clone());
        // Its type, as the body sees it: `codes: List Code` keeps `Code`
        // (`kernel::def_ty`).
        let ty_value = kernel::def_ty(g, id)?;
        self.with_body_type(&ty_value, def_name.span, || {
            self.body_in(
                &mut cx,
                ty_value.clone(),
                Some(written),
                def_name,
                equations,
            )
        })
    }

    /// Runs `f`, the elaboration of the body of a top-level declaration of
    /// type `ty`, with `state::Decl::body_type` set to it.
    pub(crate) fn with_body_type<T>(&self, ty: &Value, span: Span, f: impl FnOnce() -> T) -> T {
        let was = self.decl.body_type.replace(Some((ty.clone(), span)));
        let result = f();
        *self.decl.body_type.borrow_mut() = was;
        result
    }

    /// Whether the result of the declaration whose body is being elaborated
    /// is erased (a proof or a type): the kernel's test, from its declared
    /// type alone (`check::telescope`, as `erase::of_def` uses it). `None`
    /// outside a top-level declaration's body.
    pub(crate) fn body_erased(&self) -> Result<Option<bool>> {
        let Some((ty, span)) = self.decl.body_type.borrow().clone() else {
            return Ok(None);
        };
        Ok(Some(
            stitchwort_core::check::telescope(&self.ev(), &ty, span)?.result_erased,
        ))
    }

    /// The body of a definition of type `ty` (with `written`, its type as
    /// written, in `cx`'s context), elaborated in `cx`: a top-level
    /// definition's in an empty context, a local one's where it's written.
    /// A term in `cx`'s context; `cx` is left as it was.
    pub(crate) fn body_in(
        &self,
        cx: &mut Ctx,
        ty: Value,
        written: Option<Rc<Term>>,
        def_name: &ast::Name,
        equations: &[Decl],
    ) -> Result<Term> {
        let mark = cx.mark();
        let span = cx.span;
        let goal = cx.goal.take();
        let statement = cx.statement.take();
        let statement_arms = std::mem::replace(&mut cx.statement_arms, false);
        let result = self.body_in_parts(cx, ty, written, def_name, equations);
        cx.goal = goal;
        cx.statement = statement;
        cx.statement_arms = statement_arms;
        cx.reset(mark);
        cx.span = span;
        result
    }

    fn body_in_parts(
        &self,
        cx: &mut Ctx,
        ty: Value,
        written: Option<Rc<Term>>,
        def_name: &ast::Name,
        equations: &[Decl],
    ) -> Result<Term> {
        let g = &self.ev();
        // Arms under a `def` header: how many patterns are the header's
        // named parameters (docs/proposals/declaration-syntax.md §2.4).
        let header = match equations.first() {
            Some(Decl::Equation { arm, .. }) => *arm,
            _ => None,
        };
        let guards: Vec<Option<&ast::Guard>> = equations
            .iter()
            .map(|eq| match eq {
                Decl::Equation { guard, .. } => guard.as_ref(),
                _ => unreachable!(),
            })
            .collect();
        let equations: Vec<(&Vec<Pattern>, Option<&Expr>, Span)> = equations
            .iter()
            .map(|eq| match eq {
                Decl::Equation {
                    patterns,
                    rhs,
                    span,
                    ..
                } => (patterns, rhs.as_ref(), *span),
                _ => unreachable!(),
            })
            .collect();
        let Some(&(first_patterns, first_rhs, first_span)) = equations.first() else {
            return Err(error(
                "E-MISSING-DEFINITION",
                def_name.span,
                format!("`{}` has no body", def_name.text),
            )
            .with_note(
                "give it a body after `:=`, or arms under its header; only the prelude's \
                 primitives are declared without one",
            ));
        };
        let arity = first_patterns.len();
        for &(patterns, _, span) in &equations {
            if patterns.len() != arity {
                let (form, h) = match header {
                    Some(h) => ("arm", h),
                    None => ("arm", 0),
                };
                let e = error(
                    "E-ARITY",
                    span,
                    format!(
                        "this {form} has {} patterns, but the first one has {}",
                        patterns.len() - h,
                        arity - h
                    ),
                );
                let rows =
                    stitchwort_syntax::or_rows_note(&patterns[h..], arity - h).or_else(|| {
                        stitchwort_syntax::or_rows_note(&first_patterns[h..], patterns.len() - h)
                    });
                return Err(match rows {
                    Some(note) => e.with_note(note),
                    None => e,
                });
            }
        }
        let span = first_span.to(equations.last().expect("non-empty").2);

        // Bind the parameters: implicit ones by their names in the signature,
        // explicit ones to be matched by the patterns. Implicit parameters after
        // the last pattern are bound too, so they can be used by name.
        cx.span = span;
        let mut lams: Vec<(Name, Icit)> = Vec::new();
        let mut columns = Vec::new();
        let mut column_types = Vec::new();
        let mut ty = ty;
        // Each type is then of the variables before it alone.
        let declared = cx.level() == 0;
        // The signature as written, alongside, for dot notation's namespaces.
        let mut written = written;
        let mut next_written = |cx: &mut Ctx| {
            let pi = written.take();
            if let Some(Term::Pi(_, _, dom, cod, _)) = pi.as_deref().map(Term::strip_loc) {
                cx.set_written(crate::dot::Written::Here(dom.clone()));
                written = Some(cod.clone());
            }
        };
        // A right-hand side written as a lambda with an implicit or auto
        // parameter, `[a: Type] => …`, takes the implicit parameters after
        // the last pattern itself (docs/proposals/lambda-syntax.md §4.3), so
        // they're left in the type it's checked against.
        let binds_itself = equations.iter().all(|&(_, rhs, _)| {
            matches!(rhs, Some(Expr::TypedLam(_, mode, ..)) if *mode != ast::Mode::Explicit)
        });
        loop {
            match force(g, ty.clone())? {
                Value::Pi(_, icit, ..)
                    if icit.is_implicit() && binds_itself && columns.len() == arity =>
                {
                    break;
                }
                // Implicit and auto parameters are in scope by name, wherever
                // they are in the signature.
                Value::Pi(x, icit, dom, cod, _) if icit.is_implicit() => {
                    cx.bind(&x, (*dom).clone());
                    let var = cx.last_var();
                    cx.set_kind(icit);
                    next_written(cx);
                    if declared {
                        cx.sign_parameter(&dom);
                    }
                    lams.push((x, icit));
                    ty = cod.apply(g, var)?;
                }
                Value::Pi(x, Icit::Explicit, dom, cod, _) if columns.len() < arity => {
                    let param = match &first_patterns[columns.len()] {
                        Pattern::Var(v) => name(v),
                        _ => x,
                    };
                    let var = cx.fresh_var(&dom);
                    columns.push(cx.level());
                    column_types.push(Some((*dom).clone()));
                    cx.bind_hidden(param.clone(), (*dom).clone());
                    next_written(cx);
                    if declared {
                        cx.sign_parameter(&dom);
                    }
                    lams.push((param, Icit::Explicit));
                    ty = cod.apply(g, var)?;
                }
                _ => break,
            }
        }
        // A test fact's column keeps its test's function, so a pattern on it
        // compiles against what the function reads as.
        for (ty, &level) in column_types.iter_mut().zip(&columns) {
            if let Some(t) = ty {
                *t = reading::variable_as_written(cx, level, t)?;
            }
        }
        let rest_written = written.clone();
        cx.goal = written.map(|w| (cx.level(), w));
        cx.statement = cx.goal.as_ref().map(|(level, term)| {
            Rc::new(crate::check::Statement {
                term: term.clone(),
                level: *level,
                at: Span::NOWHERE,
                outer: None,
            })
        });
        cx.statement_arms = cx.statement.is_some();
        if let Some(h) = header {
            // Arms have exact arity: a pattern for every explicit argument
            // after the colon, counted up to the first thing that isn't a
            // function type (an ability row, say).
            let fewer = columns.len() == arity
                && matches!(force(g, ty.clone())?, Value::Pi(_, Icit::Explicit, ..));
            if columns.len() == h {
                return Err(error(
                    "E-ARITY",
                    first_span,
                    "arms need an argument after the colon to match; use `:=`",
                ));
            }
            if columns.len() < arity || fewer {
                let message = if fewer {
                    let message = format!(
                        "this arm has {} pattern(s), but `{}` takes more arguments after the colon",
                        arity - h,
                        def_name.text
                    );
                    if let Some(note) =
                        unfolded_arguments_note(cx, rest_written.as_deref(), ty.clone())?
                    {
                        return Err(error("E-ARITY", first_span, message).with_note(note));
                    }
                    message
                } else if h > 0 {
                    // More patterns than arguments after the colon, and the
                    // header names parameters: the likely mistake is trying
                    // to match one of those (E-ARM-PARAMETER).
                    let named: Vec<&str> = first_patterns[..h]
                        .iter()
                        .filter_map(|p| match p {
                            Pattern::Var(n) => Some(n.text.as_str()),
                            _ => None,
                        })
                        .collect();
                    let first = named.first().copied().unwrap_or("x");
                    let list = named
                        .iter()
                        .map(|n| format!("`{n}`"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    return Err(error(
                        "E-ARM-PARAMETER",
                        first_span,
                        format!(
                            "named parameters can't be matched in arms: move {list} after the colon, \
                             or use `match {first} with`"
                        ),
                    )
                    .with_note(format!(
                        "`{}` takes {} argument(s) after the colon, but this arm has {} patterns",
                        def_name.text,
                        columns.len() - h,
                        arity - h
                    )));
                } else {
                    format!(
                        "`{}` takes {} argument(s) after the colon, but this arm has {} patterns",
                        def_name.text,
                        columns.len() - h,
                        arity - h
                    )
                };
                return Err(error("E-ARITY", first_span, message).with_note(
                    "an arm has a pattern for each explicit argument after the colon; to return \
                     a function, add the argument as a pattern, or write a lambda",
                ));
            }
        }
        if columns.len() < arity {
            return Err(error(
                "E-ARITY",
                first_span,
                format!(
                    "`{}` takes {} explicit argument(s), but this arm has {arity} patterns",
                    def_name.text,
                    columns.len()
                ),
            ));
        }

        let mut rows: Vec<Row> = Vec::new();
        let tree = if arity == 0 {
            if let Some(&(_, _, span)) = equations.get(1) {
                return Err(duplicate(
                    span,
                    format!("`{}` is defined more than once", def_name.text),
                    None,
                    None,
                ));
            }
            Tree::Leaf {
                aliases: Vec::new(),
                texts: Vec::new(),
                written: Vec::new(),
                binders: Vec::new(),
                rhs: first_rhs,
                span: first_span,
                alternatives: Vec::new(),
                later: Vec::new(),
                unsplit: Vec::new(),
                cases: 1,
                facts: Rc::from([]),
            }
        } else {
            rows = equations
                .iter()
                .zip(&guards)
                .map(|(&(patterns, rhs, span), &guard)| Row {
                    pats: row_patterns(patterns, rhs.is_some()),
                    aliases: Vec::new(),
                    texts: Vec::new(),
                    written: written_names(patterns),
                    binders: Vec::new(),
                    rhs,
                    span,
                    alternatives: Vec::new(),
                    guard,
                    unsplit: Vec::new(),
                })
                .collect();
            let skip = header.unwrap_or(0);
            let tree = (self.compile_top(cx, &rows, &columns, &column_types, skip, span))
                .map_err(|d| self.with_nested_arm(d, &rows, skip, span))?;
            self.warn_redundant(&rows, &tree, false);
            tree
        };
        let root = self.decl.leaf_log.borrow_mut().enter_root(def_name.span);
        let start = columns.first().copied().unwrap_or(cx.level());
        let recheck = Recheck {
            rows: &rows,
            columns: &columns,
            types: &column_types,
            skip: header.unwrap_or(0),
            span,
            start,
            goal: &ty,
        };
        let term =
            families::warn_unreachable(cx, &recheck, |cx| check_tree_from(cx, start, &tree, &ty));
        self.decl.leaf_log.borrow_mut().leave_root(root);
        let mut term = term?;
        for (x, icit) in lams.into_iter().rev() {
            term = Term::Lam(x, icit, Rc::new(term), ProofMark::Unknown);
        }
        Ok(term)
    }

    /// Whether a `()` at type `ty` may be refuted without splitting
    /// anything first: `ty` is a data type with no constructors, an indexed
    /// family (which only the checker can tell), or an equation of two
    /// different constructors.
    fn empty_as_it_is(&self, ty: Option<&Value>) -> Result<bool> {
        let Some(ty) = ty else {
            return Ok(false);
        };
        let ev = self.ev();
        Ok(match force(&ev, ty.clone())? {
            Value::Data(d, _) => {
                let data = self.kernel.data(d);
                data.ctors().is_empty() || !data.indices().is_empty()
            }
            Value::Eq(_, l, r) => matches!(
                (force(&ev, (*l).clone())?, force(&ev, (*r).clone())?),
                (Value::Ctor(d1, c1, _), Value::Ctor(d2, c2, _)) if d1 == d2 && c1 != c2
            ),
            _ => false,
        })
    }

    /// [`Self::compile`] for a whole match: the cases certainly missing are
    /// reported together, each as the arm that would cover it. The first
    /// `skip` columns are a header's parameters, which arms don't match.
    /// The variables in scope are `cx`'s.
    fn compile_top<'a>(
        &self,
        cx: &Ctx,
        rows: &[Row<'a>],
        columns: &[usize],
        types: &[Option<Value>],
        skip: usize,
        span: Span,
    ) -> Result<Tree<'a>> {
        self.decl.guard_nodes.set(0);
        let tree = self.compile(rows.into(), cx.level(), columns.into(), types.into(), span);
        self.decl.guard_nodes.set(0);
        let mut tree = tree?;
        self.annotate(&mut tree, &columns[skip..]);
        arm_display::count_cases(&mut tree);
        let facts = self.arm_facts(rows, columns, types, skip);
        arm_display::set_facts(&mut tree, &facts);
        match missing::definite(&tree, span) {
            // The checker reports the cases that are possible after all.
            Some(_) if may_be_impossible(cx, columns)? => Ok(tree),
            Some(d) => Err(d),
            None => Ok(tree),
        }
    }

    /// For each arm of a match (by the address of its right-hand side,
    /// used only to put them on the compiled leaves), what its catch-all
    /// columns are known not to be (`arm_display::ArmFact`): the numbers, characters
    /// and texts that earlier arms without a condition match in that
    /// column alone, every other column of theirs being a variable or `_`.
    fn arm_facts(
        &self,
        rows: &[Row],
        columns: &[usize],
        types: &[Option<Value>],
        skip: usize,
    ) -> stitchwort_core::collections::HashMap<usize, Rc<[arm_display::ArmFact]>> {
        let mut found = stitchwort_core::collections::HashMap::default();
        let literal = |pattern: &Pattern, kind: &Result<NumberKind>, text: bool| match pattern {
            Pattern::Num(n, _) if matches!(kind, Ok(NumberKind::Nat | NumberKind::Int)) => {
                Some(n.to_string())
            }
            Pattern::NegNum(n, _) if matches!(kind, Ok(NumberKind::Int)) => Some(format!("-{n}")),
            Pattern::Char(c, _) => Some(format!("'{}'", escape_char(*c))),
            Pattern::Text(t, _) if text => Some(quoted_text(t)),
            _ => None,
        };
        let catch_all =
            |pattern: &Pattern| matches!(pattern, Pattern::Var(_) | Pattern::Wildcard(_));
        let mut kinds = Vec::new();
        for j in 0..columns.len() {
            let ty = types.get(j).and_then(|t| t.as_ref());
            kinds.push((
                self.number_kind(ty),
                matches!(self.text_kind(ty), Ok(TextKind::Text)) && ty.is_some(),
            ));
        }
        for (i, row) in rows.iter().enumerate() {
            let Some(rhs) = row.rhs else { continue };
            let mut facts = Vec::new();
            for j in skip..columns.len().min(row.pats.len()) {
                if !catch_all(&row.pats[j]) {
                    continue;
                }
                let mut seen: Vec<String> = Vec::new();
                for earlier in &rows[..i] {
                    if earlier.guard.is_some() || earlier.pats.len() != row.pats.len() {
                        continue;
                    }
                    let others_open = (skip..columns.len().min(earlier.pats.len()))
                        .filter(|&k| k != j)
                        .all(|k| catch_all(&earlier.pats[k]));
                    if !others_open {
                        continue;
                    }
                    let alternatives: Vec<&Pattern> = match &*earlier.pats[j] {
                        Pattern::Or(alts, _) => alts.iter().collect(),
                        other => vec![other],
                    };
                    let shown: Option<Vec<String>> = alternatives
                        .iter()
                        .map(|p| literal(p, &kinds[j].0, kinds[j].1))
                        .collect();
                    for text in shown.into_iter().flatten() {
                        if !seen.contains(&text) {
                            seen.push(text);
                        }
                    }
                }
                facts.extend(seen.into_iter().map(|literal| arm_display::ArmFact {
                    level: columns[j],
                    literal,
                }));
            }
            if !facts.is_empty() {
                let key = std::ptr::from_ref(rhs) as usize;
                found.insert(key, facts.into());
            }
        }
        found
    }

    /// Compiles equations into a case tree. `columns[j]` is the de Bruijn level
    /// of the value each row's `j`th pattern matches, and `types[j]` its type
    /// if known (a record pattern needs it); `depth` is the number of
    /// variables in scope.
    fn compile<'a>(
        &self,
        rows: Cow<'_, [Row<'a>]>,
        depth: usize,
        columns: Cow<'_, [usize]>,
        types: Cow<'_, [Option<Value>]>,
        span: Span,
    ) -> Result<Tree<'a>> {
        self.kernel.machine.budget.nesting(check::PASS)?;
        if rows
            .iter()
            .any(|row| row.pats.iter().any(|p| matches!(**p, Pattern::Or(..))))
        {
            return self.compile(
                expand_or_patterns(&rows).into(),
                depth,
                columns,
                types,
                span,
            );
        }
        // A column of text patterns alone leaves out every other text. Its
        // characters are split as any others are, and the cases they leave
        // out are then reported as texts.
        let texts = (0..columns.len()).find_map(|j| {
            if rows.is_empty() {
                return None;
            }
            let literals: Option<Vec<(String, Span)>> = (rows.iter())
                .map(|row| match &*row.pats[j] {
                    Pattern::Text(text, at) => Some((quoted_text(text), *at)),
                    Pattern::Prefix { span, .. } => {
                        let (start, rest) = row.pats[j].prefix_start().expect("a prefix");
                        Some(match rest {
                            Pattern::Text(end, _) => (quoted_text(&(start + end)), *span),
                            _ => (format!("{} ++ _", quoted_text(&start)), *span),
                        })
                    }
                    _ => None,
                })
                .collect();
            literals.map(|l| (types[j].clone(), columns[j], l))
        });
        let mut tree = self.compile_rows(rows, depth, columns, types, span)?;
        if let Some((ty, level, literals)) = texts {
            let (what, one) = match self.text_kind(ty.as_ref())? {
                TextKind::Chars => ("character lists", "character list"),
                _ => ("texts", "text"),
            };
            let mut shown: Vec<String> = Vec::new();
            for (text, _) in &literals {
                if !shown.contains(text) {
                    shown.push(text.clone());
                }
            }
            let count = shown.len();
            let words = format!(
                "{what} other than {}",
                list_numbers(shown.into_iter(), count)
            );
            let spans: Vec<Span> = literals.iter().map(|(_, at)| *at).collect();
            mark_text_gaps(&mut tree, &spans, &words, one, level);
        }
        Ok(tree)
    }

    /// [`Self::compile`], once or-patterns are expanded.
    fn compile_rows<'a>(
        &self,
        mut rows: Cow<'_, [Row<'a>]>,
        depth: usize,
        mut columns: Cow<'_, [usize]>,
        mut types: Cow<'_, [Option<Value>]>,
        span: Span,
    ) -> Result<Tree<'a>> {
        let first = &rows[0];
        if let Some(j) = first
            .pats
            .iter()
            .position(|p| matches!(**p, Pattern::Absurd(_)))
        {
            // `()` inside a pattern (`let ((), n) := …`, `| (x, ()) => …`)
            // where what it matches is the unit type: the unit pattern, as
            // `()` on its own is in an equation with a right-hand side
            // (SW-886). At a type with no values it stays absurd.
            if first.rhs.is_some() && self.is_unit_type(types[j].as_ref())? {
                let rows: Vec<Row<'a>> = rows
                    .iter()
                    .map(|row| {
                        let mut row = row.clone();
                        if let Pattern::Absurd(span) = *row.pats[j]
                            && row.rhs.is_some()
                        {
                            row.pats[j] = Cow::Owned(unit_pattern(span));
                        }
                        row
                    })
                    .collect();
                return self.compile(rows.into(), depth, columns, types, span);
            }
            // The row's constructor patterns are matched first: in
            // `| Rock, ()`, the `()` is about the type its column has once
            // the first is `Rock`. The split below leaves `()` alone. A
            // type that may be empty as it is (a data type with no
            // constructors, an indexed family, an equation of different
            // constructors) is refuted at once, without the splits.
            let mut splits_first = false;
            if !self.empty_as_it_is(types[j].as_ref())? {
                for (k, p) in first.pats.iter().enumerate() {
                    if k != j && self.pattern_ctor(p, types[k].as_ref())?.is_some() {
                        splits_first = true;
                        break;
                    }
                }
            }
            if !splits_first {
                return Ok(Tree::Absurd {
                    level: columns[j],
                    span: first.pats[j].span(),
                });
            }
        }
        let mut split = None;
        // A guarded first row that has nothing left to match still waits for
        // the splits the rows below it need: the arms below it are tried when
        // its condition fails, in the `else` of an `if`, where the kernel
        // allows no `case`. So they are split first, above the condition.
        // Rows after the first one that cannot fail are dead.
        'rows: for row in rows.iter() {
            for (j, pattern) in row.pats.iter().enumerate() {
                // A `()` nested in a later row is the unit pattern too when
                // what it matches is the unit type (as for the first row).
                if matches!(**pattern, Pattern::Absurd(_))
                    && !std::ptr::eq(row, first)
                    && row.rhs.is_some()
                    && self.is_unit_type(types[j].as_ref())?
                {
                    let rows: Vec<Row<'a>> = rows
                        .iter()
                        .map(|row| {
                            let mut row = row.clone();
                            if let Pattern::Absurd(span) = *row.pats[j]
                                && row.rhs.is_some()
                            {
                                row.pats[j] = Cow::Owned(unit_pattern(span));
                            }
                            row
                        })
                        .collect();
                    return self.compile(rows.into(), depth, columns, types, span);
                }
                // A column of numbers (with variables and `_`) is compared with
                // numbers. One with a `Zero` or `Succ` pattern is split into
                // those constructors, and numbers in it count down as it's split.
                // A column of `Int`s is split by sign first (see `pattern_ctor`),
                // and one of `Byte`s into its record, whose `value` column is
                // then compared with numbers.
                if matches!(**pattern, Pattern::Num(..))
                    && !self.options.numbers_as_succ
                    && !rows.iter().any(|r| {
                        matches!(*r.pats[j], Pattern::Ctor(..) | Pattern::CtorFields { .. })
                    })
                    && !matches!(
                        self.number_kind(types[j].as_ref())?,
                        NumberKind::Int | NumberKind::Fin | NumberKind::Byte
                    )
                {
                    return self.compile_numbers(&rows, depth, &columns, &types, j, span);
                }
                // So is a column of numbers on a `Fin`, but as `FZero` and
                // `FSucc` cases in the end (`FinNumbers`).
                if matches!(**pattern, Pattern::Num(..)) && self.is_fin_numbers(&rows, &types, j)? {
                    return self.compile_fin_numbers(&rows, depth, &columns, &types, j, span);
                }
                if let Some(ctor) = self.pattern_ctor(pattern, types[j].as_ref())? {
                    let tuple = matches!(**pattern, Pattern::Tuple(..));
                    split = Some((j, ctor.data, ctor.span, tuple));
                    break 'rows;
                }
            }
            if row.guard.is_none() {
                break;
            }
        }
        let Some((j, d, pattern, tuple)) = split else {
            // The first row matches whatever is left: it's the result.
            let mut aliases = first.aliases.clone();
            let mut texts = first.texts.clone();
            let mut binders = first.binders.clone();
            let navigating = self.present.nav.is_some();
            for (pattern, level) in first.pats.iter().zip(columns.iter()) {
                if let Some(x) = pattern_var(pattern) {
                    aliases.push((&x.text, *level));
                    if navigating {
                        binders.push((*level, x.span));
                    }
                } else if let Some(x) = pattern_text_rest(pattern) {
                    texts.push((&x.text, *level));
                }
            }
            let leaf = Tree::Leaf {
                aliases,
                texts,
                written: first.written.clone(),
                binders,
                rhs: first.rhs,
                span: first.span,
                alternatives: first.alternatives.clone(),
                later: rows[1..].iter().map(|row| row.span).collect(),
                unsplit: first.unsplit.clone(),
                cases: 1,
                facts: Rc::from([]),
            };
            let Some(guard) = first.guard else {
                return Ok(leaf);
            };
            return self.compile_guard(guard, leaf, &rows, depth, &columns, &types, span);
        };

        // The split is a tuple one only if every row that splits this column
        // wrote a tuple: a written `MkPair` stays a pair. A written `Both` or
        // `Witness` among tuples names the data the tuples are `Both` or
        // `Witness` shorter, whatever the row order.
        let (d, tuple) = {
            let mut d = d;
            let mut tuple = tuple;
            for row in rows.iter() {
                let pattern = &row.pats[j];
                if matches!(**pattern, Pattern::Tuple(..)) {
                    continue;
                }
                if let Some(ctor) = self.pattern_ctor(pattern, types[j].as_ref())? {
                    tuple = false;
                    if self.is_proof_pair(ctor.data) && !self.is_proof_pair(d) {
                        d = ctor.data;
                    }
                }
            }
            (d, tuple)
        };
        let level = columns[j];
        let data = self.kernel.data(d);
        if Some(d) == self.kernel.env.registry().data(Builtin::Int) {
            self.int_coverage(&rows, j, types[j].as_ref(), span)?;
        }
        let mut branches = Vec::new();
        // Each row's pattern in column `j` is resolved once, as the first
        // branch reaches the row (so a type with no constructors resolves
        // none, and the errors come in the order of the rows). That sorts
        // the rows by branch, so a match of n arms on n constructors looks
        // at each arm once, not n times (SW-7331). `waiting[i]` is row
        // `i`'s constructor pattern until its branch takes it; `members[c]`
        // is the rows of branch `c` in order: the ones that wrote its
        // constructor and the ones that match any.
        let mut waiting: Vec<Option<CtorPattern<'a>>> = rows.iter().map(|_| None).collect();
        let mut members: Vec<Vec<usize>> = vec![Vec::new(); data.ctors().len()];
        for (c, ctor) in data.ctors().iter().enumerate() {
            let k = ctor.fields.len();
            // In this branch, column `j` is replaced by the constructor's
            // fields, which are bound at levels `depth..depth + k`.
            let branch_columns: Vec<usize> = columns[..j]
                .iter()
                .copied()
                .chain(depth..depth + k)
                .chain(columns[j + 1..].iter().copied())
                .collect();
            let branch_types: Vec<Option<Value>> = types[..j]
                .iter()
                .cloned()
                .chain(self.field_types(types[j].as_ref(), d, c, depth)?)
                .chain(types[j + 1..].iter().cloned())
                .collect();
            let mut names: Vec<Option<Name>> = vec![None; k];
            let mut branch_rows = Vec::new();
            let turn: Vec<usize> = if c == 0 {
                (0..rows.len()).collect()
            } else {
                std::mem::take(&mut members[c])
            };
            for i in turn {
                let row = &rows[i];
                let pattern = &row.pats[j];
                let found = if c == 0 {
                    let found = self.pattern_ctor(pattern, types[j].as_ref())?;
                    if let Some(CtorPattern {
                        data: d2,
                        ctor: c2,
                        span: pattern_span,
                        ..
                    }) = &found
                    {
                        let (d2, c2, pattern_span) = (*d2, *c2, *pattern_span);
                        // A tuple pattern is a `Pair` for the compiler, and
                        // `Both` or `Witness` where the column's other rows
                        // wrote those.
                        let tuple_row = matches!(**pattern, Pattern::Tuple(..))
                            && self.is_proof_pair(d)
                            && Some(d2) == self.kernel.env.registry().data(Builtin::Pair);
                        if d2 != d && !tuple_row {
                            let written = self.kernel.data(d2).ctors()[c2].name.clone();
                            // The other type has a constructor of this name
                            // too: this one hides it (`W-CTOR-HIDES`).
                            let hidden = data.ctors().iter().position(|k| k.name == written);
                            let mismatch = error(
                                "E-TYPE-MISMATCH",
                                pattern_span,
                                format!(
                                    "this pattern is {} `{}`, but other patterns here are `{}`",
                                    article(self.kernel.data(d2).name()),
                                    self.kernel.data(d2).name(),
                                    data.name()
                                ),
                            );
                            return Err(match hidden {
                                Some(k) => self.with_hides_note(mismatch, d2, (d, k)),
                                // Or the rows above meant this type, and one
                                // of their names is the other's.
                                None => match self.hiding_above(&rows, i, j, d, d2, &types[j])? {
                                    Some(k) => self.with_hides_note(mismatch, d, (d2, k)),
                                    None => mismatch,
                                },
                            });
                        }
                        if c2 != 0 {
                            members[c2].push(i);
                            waiting[i] = found;
                            continue;
                        }
                    } else {
                        for later in &mut members[1..] {
                            later.push(i);
                        }
                    }
                    found
                } else {
                    waiting[i].take()
                };
                let mut aliases = row.aliases.clone();
                let mut binders = row.binders.clone();
                let mut texts = row.texts.clone();
                let mut unsplit = row.unsplit.clone();
                let fields: Vec<Pat> = match found {
                    Some(CtorPattern {
                        args,
                        span: pattern_span,
                        ..
                    }) => {
                        let args = self.ctor_pattern_args(d, c, args, pattern_span)?;
                        for (f, arg) in args.iter().enumerate() {
                            if let Some(x) = pattern_var(arg) {
                                names[f].get_or_insert_with(|| name(x));
                            } else if let Some(x) = pattern_text_rest(arg) {
                                names[f].get_or_insert_with(|| {
                                    format!("{}{}", stitchwort_core::pretty::TEXT_REST, x.text)
                                        .into()
                                });
                            }
                        }
                        args
                    }
                    None => {
                        if let Some(x) = pattern_var(pattern) {
                            aliases.push((&x.text, level));
                            if self.present.nav.is_some() {
                                binders.push((level, x.span));
                            }
                        } else if let Some(x) = pattern_text_rest(pattern) {
                            texts.push((&x.text, level));
                        }
                        unsplit.push(level);
                        let wildcard = Pattern::Wildcard(pattern.span());
                        vec![Cow::Owned(wildcard); k]
                    }
                };
                let pats = row.pats[..j]
                    .iter()
                    .cloned()
                    .chain(fields)
                    .chain(row.pats[j + 1..].iter().cloned())
                    .collect();
                branch_rows.push(Row {
                    pats,
                    aliases,
                    texts,
                    binders,
                    written: row.written.clone(),
                    rhs: row.rhs,
                    span: row.span,
                    alternatives: row.alternatives.clone(),
                    guard: row.guard,
                    unsplit,
                });
            }
            let other_family = || -> Result<bool> {
                for (i, t) in types.iter().enumerate() {
                    if let Some(t) = t
                        && i != j
                        && let Value::Data(d2, _) = force(&self.ev(), t.clone())?
                        && !self.kernel.data(d2).indices().is_empty()
                    {
                        return Ok(true);
                    }
                }
                Ok(false)
            };
            if branch_rows.is_empty() && (!data.indices().is_empty() || other_family()?) {
                // It may be impossible: `check_tree` unifies, and decides
                // (docs/proposals/indexed-families.md §7.3). Without
                // indices, only if another column's type becomes empty in
                // this branch (`Fin n` with `n := Zero`): SW-181.
                let names = (0..ctor.fields.len()).map(|_| None).collect();
                branches.push((
                    names,
                    Tree::Missing {
                        columns: branch_columns,
                        span,
                        arm: missing::Arm::default(),
                    },
                ));
                continue;
            }
            if branch_rows.is_empty() {
                // Certainly missing; the others are found before it is
                // reported (`compile_top`).
                let names = (0..ctor.fields.len()).map(|_| None).collect();
                let mut arm = missing::Arm::definite();
                arm.text_gap = self.text_gap(rows.iter().map(|row| row.pats[j].span()));
                branches.push((
                    names,
                    Tree::Missing {
                        columns: branch_columns,
                        span,
                        arm,
                    },
                ));
                continue;
            }
            if c + 1 == data.ctors().len() {
                // Nothing else reads these. A tuple is a pair in a pair, and
                // each level's rows have a column for every component before
                // it: kept to the end, those of 8,000 components would take 5 GB.
                rows = Cow::Borrowed(&[]);
                columns = Cow::Borrowed(&[]);
                types = Cow::Borrowed(&[]);
            }
            let body = self.compile(
                branch_rows.into(),
                depth + k,
                branch_columns.into(),
                branch_types.into(),
                span,
            )?;
            branches.push((names, body));
        }
        Ok(Tree::Case {
            level,
            data: d,
            depth,
            branches,
            span,
            pattern,
            tuple,
        })
    }

    /// Whether `d` is `∧` or `∃`, whose proofs a tuple builds and opens.
    fn is_proof_pair(&self, d: DataId) -> bool {
        let registry = self.kernel.env.registry();
        registry.is_data(Builtin::And, d) || registry.is_data(Builtin::Exists, d)
    }

    /// The first row of `rows` is guarded and has nothing left to match
    /// (`leaf`): the tree that tries its condition, and the rows below it
    /// when it fails. Those are compiled one variable deeper, since the
    /// `else` of the `if` the guard is checked as binds one
    /// (docs/proposals/pattern-guards.md §3.2).
    #[allow(clippy::too_many_arguments)]
    fn compile_guard<'a>(
        &self,
        guard: &'a ast::Guard,
        leaf: Tree<'a>,
        rows: &[Row<'a>],
        depth: usize,
        columns: &[usize],
        types: &[Option<Value>],
        span: Span,
    ) -> Result<Tree<'a>> {
        let made = self.decl.guard_nodes.get() + 1;
        self.decl.guard_nodes.set(made);
        if made > MAX_GUARD_NODES {
            return Err(error(
                "E-MATCH-SIZE",
                guard.span,
                "this `match`'s conditions would copy its arms too many times",
            )
            .with_note(
                "move some of the guarded arms into a helper function, or test the condition inside one arm",
            ));
        }
        let otherwise = if rows.len() > 1 {
            let tree = self.compile(
                (&rows[1..]).into(),
                depth + 1,
                columns.into(),
                types.into(),
                span,
            )?;
            if !is_flat(&tree) {
                // `()` for data with constructors: the error it is without
                // the guard. An indexed family may be empty here, which only
                // the checker finds, and so it is about the order of the arms.
                if let Some((level, at)) = first_absurd(&tree)
                    && let Some(j) = columns.iter().position(|&c| c == level)
                    && let Some(Value::Data(d, _)) =
                        types[j].clone().map(|t| force(&self.ev(), t)).transpose()?
                    && !self.kernel.data(d).ctors().is_empty()
                    && self.kernel.data(d).indices().is_empty()
                {
                    let ty = types[j].as_ref().expect("its data type is known");
                    let sure = not_empty::sure_value(&self.ev(), depth, ty)?;
                    let name = self.kernel.data(d).name().to_string();
                    return Err(not_empty::refusal(at, &name, sure));
                }
                return Err(error(
                    "E-GUARD-ARMS",
                    guard.span,
                    "the arms below this arm's condition need a case split the condition can't \
                     wait for",
                )
                .with_note(
                    "this happens with an absurd arm (`()`) below it; move that arm above the \
                     arm with the condition",
                ));
            }
            tree
        } else {
            // In an indexed family the case may be impossible, which only
            // the checker can tell (as for a missing constructor).
            let mut indexed = false;
            for t in types.iter().flatten() {
                if let Value::Data(d, _) = force(&self.ev(), t.clone())?
                    && !self.kernel.data(d).indices().is_empty()
                {
                    indexed = true;
                }
            }
            let mut arm = missing::Arm::through_guard(guard);
            arm.definite = !indexed;
            Tree::Missing {
                columns: columns.to_vec(),
                span,
                arm,
            }
        };
        Ok(Tree::Guard {
            guard,
            leaf: Box::new(leaf),
            otherwise: Box::new(otherwise),
        })
    }

    /// Compiles a split on column `j`, which holds numbers, variables and
    /// `_` (and maybe `()`), into a number case: one arm per number, keeping the rows that have
    /// that number or a variable there, in order, and a default keeping the
    /// rows with a variable. The same number in several rows is one arm.
    #[allow(clippy::too_many_arguments)]
    fn compile_numbers<'a>(
        &self,
        rows: &[Row<'a>],
        depth: usize,
        columns: &[usize],
        types: &[Option<Value>],
        j: usize,
        span: Span,
    ) -> Result<Tree<'a>> {
        // The rows with each number there, and the rest, by index.
        let mut by_key: BTreeMap<&BigUint, Vec<usize>> = BTreeMap::new();
        let mut others = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            match &*row.pats[j] {
                Pattern::Num(n, _) => by_key.entry(n).or_default().push(i),
                Pattern::NegNum(_, s) => return Err(negative_nat(*s)),
                _ => others.push(i),
            }
        }
        // No arm for the other numbers: the case is missing, unless the
        // checker finds it impossible (`impossible_case`), as for the
        // constructors a split leaves out.
        let default_missing = if others.is_empty() {
            let chars = self.decl.char_patterns.borrow();
            let bytes = self.decl.byte_patterns.borrow();
            let as_chars: Option<Vec<String>> = by_key
                .values()
                .map(|rs| match &*rows[rs[0]].pats[j] {
                    Pattern::Num(_, s) => chars.get(s).map(|c| format!("'{}'", escape_char(*c))),
                    _ => None,
                })
                .collect();
            let (what, listed) = match as_chars {
                Some(items) => {
                    let n = items.len();
                    let example = (u32::from('a')..)
                        .filter_map(char::from_u32)
                        .find(|c| !by_key.contains_key(&&BigUint::from(u32::from(*c))))
                        .expect("some character is left");
                    (
                        "characters",
                        format!(
                            "{}, such as '{}'",
                            list_numbers(items.into_iter(), n),
                            escape_char(example)
                        ),
                    )
                }
                // The values of number patterns on a `Byte`: the example is
                // a byte too. With all 256 written there is none to offer;
                // the case is still missing, since coverage doesn't read the
                // record's proof that the value is under 256.
                None if by_key.values().all(
                    |rs| matches!(&*rows[rs[0]].pats[j], Pattern::Num(_, s) if bytes.contains(s)),
                ) =>
                {
                    let listed = list_numbers(by_key.keys().map(|k| k.to_string()), by_key.len());
                    let example = (0u32..=u32::from(u8::MAX))
                        .map(BigUint::from)
                        .find(|k| !by_key.contains_key(&k));
                    (
                        "bytes",
                        match example {
                            Some(example) => format!("{listed}, such as {example}"),
                            None => format!(
                                "{listed}: all 256 are written, but the last arm must still \
                                 be a variable or `_`"
                            ),
                        },
                    )
                }
                None => {
                    let example = (0u32..)
                        .map(BigUint::from)
                        .find(|k| !by_key.contains_key(&k))
                        .expect("some number is left");
                    (
                        "numbers",
                        format!(
                            "{}, such as {example}",
                            list_numbers(by_key.keys().map(|k| k.to_string()), by_key.len())
                        ),
                    )
                }
            };
            let mut arm =
                missing::Arm::other_numbers(format!("{what} other than {listed}"), columns[j]);
            arm.text_gap = self.text_gap(rows.iter().map(|row| row.pats[j].span()));
            Some(arm)
        } else {
            None
        };
        let mut arms = Vec::new();
        for (key, matching) in by_key {
            // In the order of the source.
            let mut indices: Vec<usize> =
                matching.into_iter().chain(others.iter().copied()).collect();
            indices.sort_unstable();
            let arm_rows: Vec<Row> = indices
                .into_iter()
                .map(|i| {
                    let mut row = rows[i].clone();
                    if let Pattern::Num(_, s) = &*row.pats[j] {
                        row.pats[j] = Cow::Owned(Pattern::Wildcard(*s));
                    } else {
                        row.unsplit.push(columns[j]);
                    }
                    row
                })
                .collect();
            let tree = self.compile(arm_rows.into(), depth, columns.into(), types.into(), span)?;
            arms.push((key.clone(), tree));
        }
        let default = match default_missing {
            Some(arm) => Tree::Missing {
                columns: columns.to_vec(),
                span,
                arm,
            },
            None => {
                let default_rows: Vec<Row> = (others.iter())
                    .map(|&i| {
                        let mut row = rows[i].clone();
                        row.unsplit.push(columns[j]);
                        row
                    })
                    .collect();
                self.compile(
                    default_rows.into(),
                    depth,
                    columns.into(),
                    types.into(),
                    span,
                )?
            }
        };
        Ok(Tree::NumCase {
            level: columns[j],
            arms,
            default: Box::new(default),
            span,
        })
    }

    /// Whether column `j` holds `Fin` number patterns (with variables, `_`
    /// and `()`) in every row. Kept out of line: `compile` recurses, so its
    /// frame counts against the stack guard (`tests/elaboration/nesting.rs`).
    #[inline(never)]
    fn is_fin_numbers(&self, rows: &[Row], types: &[Option<Value>], j: usize) -> Result<bool> {
        Ok(!self.options.numbers_as_succ
            && rows.iter().all(|r| {
                matches!(
                    *r.pats[j],
                    Pattern::Num(..)
                        | Pattern::NegNum(..)
                        | Pattern::Var(_)
                        | Pattern::Wildcard(_)
                        | Pattern::Absurd(_)
                )
            })
            && self.number_kind(types[j].as_ref())? == NumberKind::Fin)
    }

    /// Compiles a split on column `j`, a `Fin` holding numbers, variables
    /// and `_` (and maybe `()`), into `FinNumbers`: for each number, the rows
    /// with it or a variable there, in order; and the rows with a variable,
    /// at the numbers no arm has. A variable names the whole value.
    #[allow(clippy::too_many_arguments)]
    fn compile_fin_numbers<'a>(
        &self,
        rows: &[Row<'a>],
        depth: usize,
        columns: &[usize],
        types: &[Option<Value>],
        j: usize,
        span: Span,
    ) -> Result<Tree<'a>> {
        let ty = types[j].as_ref();
        let (fin, zero_ctor) = self.builtin_ctor(Builtin::FZero, span)?;
        let (_, succ_ctor) = self.builtin_ctor(Builtin::FSucc, span)?;
        let mut by_key: BTreeMap<&BigUint, Vec<usize>> = BTreeMap::new();
        let mut others = Vec::new();
        let mut largest_span = span;
        for (i, row) in rows.iter().enumerate() {
            match &*row.pats[j] {
                Pattern::Num(k, s) => {
                    self.fin_in_range(k, ty, *s)?;
                    if by_key.keys().next_back().is_none_or(|m| k > *m) {
                        largest_span = *s;
                    }
                    by_key.entry(k).or_default().push(i);
                }
                Pattern::NegNum(_, s) => return Err(fin_negative(*s)),
                _ => others.push(i),
            }
        }
        let level = columns[j];
        let branch_columns = |fields: usize| -> Vec<usize> {
            (columns[..j].iter().copied())
                .chain(depth..depth + fields)
                .chain(columns[j + 1..].iter().copied())
                .collect()
        };
        // The rows at `indices`, in a branch for constructor `c`: column `j`
        // is its fields, bound from `depth`.
        let branch = |indices: &[usize], c: usize| -> Result<Tree<'a>> {
            let fields = self.kernel.data(fin).ctors()[c].fields.len();
            let branch_types: Vec<Option<Value>> = (types[..j].iter().cloned())
                .chain(self.field_types(ty, fin, c, depth)?)
                .chain(types[j + 1..].iter().cloned())
                .collect();
            let branch_rows: Vec<Row<'a>> = (indices.iter())
                .map(|&i| {
                    let row = &rows[i];
                    let pattern = &row.pats[j];
                    let mut aliases = row.aliases.clone();
                    let mut binders = row.binders.clone();
                    if let Some(x) = pattern_var(pattern) {
                        aliases.push((&x.text, level));
                        if self.present.nav.is_some() {
                            binders.push((level, x.span));
                        }
                    }
                    let wildcard = Cow::Owned(Pattern::Wildcard(pattern.span()));
                    Row {
                        pats: (row.pats[..j].iter().cloned())
                            .chain(std::iter::repeat_n(wildcard, fields))
                            .chain(row.pats[j + 1..].iter().cloned())
                            .collect(),
                        aliases,
                        binders,
                        ..row.clone()
                    }
                })
                .collect();
            self.compile(
                branch_rows.into(),
                depth + fields,
                branch_columns(fields).into(),
                branch_types.into(),
                span,
            )
        };
        let largest = by_key.keys().next_back().expect("a number pattern");
        let gap = BigUint::from(by_key.len()) <= **largest;
        // Checking goes down to the largest number, unless it stops at a
        // number below the limit that no row matches (`FinNumbers::case`
        // refuses a link past the limit, too).
        let stops = others.is_empty()
            && (0..=MAX_FIN_PATTERN).any(|i| !by_key.contains_key(&BigUint::from(i)));
        if **largest > BigUint::from(MAX_FIN_PATTERN) && !stops {
            return Err(fin_too_large(largest, largest_span));
        }
        let mut arms = BTreeMap::new();
        for (key, matching) in &by_key {
            // In the order of the source.
            let mut indices: Vec<usize> = matching.iter().chain(&others).copied().collect();
            indices.sort_unstable();
            arms.insert((*key).clone(), branch(&indices, zero_ctor)?);
        }
        let zero = match others.is_empty() || !gap {
            true => None,
            false => Some(branch(&others, zero_ctor)?),
        };
        let rest = match others.is_empty() {
            true => None,
            false => Some(branch(&others, succ_ctor)?),
        };
        let fields = |c: usize| -> Vec<Name> {
            (self.kernel.data(fin).ctors()[c].fields.iter())
                .map(|(x, _)| x.clone())
                .collect()
        };
        let ctors = self.kernel.data(fin).ctors();
        Ok(Tree::FinNumbers {
            numbers: Rc::new(FinNumbers {
                level,
                depth,
                fin,
                zero_ctor,
                succ_ctor,
                zero_fields: fields(zero_ctor),
                succ_fields: fields(succ_ctor),
                arms,
                zero,
                rest,
                zero_columns: branch_columns(ctors[zero_ctor].fields.len()),
                succ_columns: branch_columns(ctors[succ_ctor].fields.len()),
                span,
                largest_span,
            }),
            at: 0,
        })
    }

    /// The types of the fields of constructor `c` of `d`, bound at levels
    /// from `depth`, when the matched value's type `ty` is known.
    fn field_types(
        &self,
        ty: Option<&Value>,
        d: DataId,
        c: usize,
        depth: usize,
    ) -> Result<Vec<Option<Value>>> {
        let g = &self.ev();
        let fields = &g.data(d).ctors()[c].fields;
        // A test fact split by a proposition's constructors is split by
        // what its test reads as (`read_case`). That binds one variable
        // more than the tree is compiled for, so a field type here that
        // mentions an earlier field is a level short: these types only
        // pick patterns' data types, never meet the context.
        let ty = match ty {
            Some(t) => Some(crate::reading::read_type(g, self, t)?.unwrap_or_else(|| t.clone())),
            None => None,
        };
        let params = match ty.map(|t| force(g, t)).transpose()? {
            Some(Value::Data(d2, params)) if d2 == d => params,
            _ => return Ok(vec![None; fields.len()]),
        };
        // `params` holds the type's indices after its parameters; the fields
        // are in the context of the parameters only.
        let mut env = params.into_vec();
        env.truncate(g.data(d).params().len());
        let mut out = Vec::new();
        for (f, (_, field_ty)) in fields.iter().enumerate() {
            out.push(Some(eval(g, &env, field_ty)?));
            env.push(Value::var_unmarked(depth + f));
        }
        Ok(out)
    }

    /// `error`, for patterns of the types `hides` and `meant`, with a note if
    /// the short name of constructor `k` of `meant` means one of `hides` here.
    #[cold]
    #[inline(never)]
    fn with_hides_note(
        &self,
        error: Diagnostic,
        hides: DataId,
        (meant, k): (DataId, usize),
    ) -> Diagnostic {
        let written = &self.kernel.data(meant).ctors()[k].name;
        // `[]` is a `List`'s whatever `Nil` means.
        let hidden = self.scope.while_printing(|| {
            matches!(
                self.resolve_any(written),
                scope::Resolved::Found { global: Global::Ctor(d, _), rest, .. }
                    if d == hides && rest.is_empty()
            )
        });
        if !hidden {
            return error;
        }
        error.with_note(format!(
            "`{written}` here means `{}.{written}`, which hides the `{written}` of `{}`: write \
             `{}` for that one",
            self.kernel.data(hides).name(),
            self.kernel.data(meant).name(),
            self.ctor_written(meant, k),
        ))
    }

    /// The first constructor of `meant` whose name one of the first `before`
    /// rows wrote alone in column `j`, where it means one of `d`: the type of
    /// the column by those rows, unless `ty` says that it is `d` for sure.
    #[cold]
    #[inline(never)]
    fn hiding_above(
        &self,
        rows: &[Row],
        before: usize,
        j: usize,
        d: DataId,
        meant: DataId,
        ty: &Option<Value>,
    ) -> Result<Option<usize>> {
        if let Some(ty) = ty
            && matches!(force(&self.ev(), ty.clone())?, Value::Data(known, _) if known == d)
        {
            return Ok(None);
        }
        let ctors = self.kernel.data(meant).ctors();
        Ok(rows[..before].iter().find_map(|row| match &*row.pats[j] {
            Pattern::Ctor(name, ..) | Pattern::CtorFields { ctor: name, .. } => {
                ctors.iter().position(|c| *c.name == *name.text)
            }
            _ => None,
        }))
    }

    /// The constructor `pattern` matches, if any, and its argument patterns.
    /// A number `n` is `Succ` of `n - 1`, or `OfNat n` where `ty` is `Int`;
    /// a record pattern is resolved by `ty`, the type of what it matches.
    /// `E-ABSTRACT` for a pattern of an abstract type outside its home.
    fn pattern_ctor<'a>(
        &self,
        pattern: &Pat<'a>,
        ty: Option<&Value>,
    ) -> Result<Option<CtorPattern<'a>>> {
        CTOR_PATTERNS_RESOLVED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let found = self.pattern_ctor_any(pattern, ty)?;
        if let Some(found) = &found {
            self.check_abstract(found.data, found.span, abstract_types::Use::Match)?;
        }
        Ok(found)
    }

    /// [`Self::pattern_ctor`], whatever the type.
    fn pattern_ctor_any<'a>(
        &self,
        pattern: &Pat<'a>,
        ty: Option<&Value>,
    ) -> Result<Option<CtorPattern<'a>>> {
        self.kernel.machine.budget.nesting(check::PASS)?;
        match &**pattern {
            Pattern::Var(_) | Pattern::TextRest(_) | Pattern::Wildcard(_) | Pattern::Absurd(_) => {
                Ok(None)
            }
            Pattern::Prefix { .. } => self.prefix_pattern(pattern, ty),
            Pattern::Or(..) => unreachable!("`compile` expands or-patterns before it splits"),
            Pattern::Named(_, _, span) => Err(error(
                "E-ARITY",
                *span,
                "`[n := p]` only matches an implicit field, among a constructor's arguments",
            )),
            // A number pattern on an `Int` is `OfNat k` or `NegSucc (k - 1)`
            // around a number pattern on the `Nat` field (`-0` is `OfNat 0`).
            // A negative one on a type not known to be `Int` is one too, and
            // the split reports the mismatch.
            Pattern::NegNum(n, span) => match self.number_kind(ty)? {
                NumberKind::Nat => Err(negative_nat(*span)),
                NumberKind::Fin => Err(fin_negative(*span)),
                _ => self.int_pattern(n, true, *span).map(Some),
            },
            Pattern::Num(n, span) if self.number_kind(ty)? == NumberKind::Int => {
                self.int_pattern(n, false, *span).map(Some)
            }
            Pattern::Num(n, span) if self.number_kind(ty)? == NumberKind::Fin => {
                self.fin_pattern(n, ty, *span).map(Some)
            }
            Pattern::Num(n, span) if self.number_kind(ty)? == NumberKind::Byte => {
                self.byte_pattern(n, *span).map(Some)
            }
            Pattern::Record {
                after,
                fields,
                rest,
                span,
            } => Ok(Some(match pattern {
                Cow::Borrowed(Pattern::Record { fields, .. }) => {
                    self.record_pattern(after.as_ref(), fields, *rest, *span, ty)?
                }
                _ => {
                    let found = self.record_pattern(after.as_ref(), fields, *rest, *span, ty)?;
                    CtorPattern {
                        args: found
                            .args
                            .into_iter()
                            .map(|a| Cow::Owned(a.into_owned()))
                            .collect(),
                        ..found
                    }
                }
            })),
            // `C { f = p, .. }`: `C`'s explicit fields by name, `_` for
            // those left out (docs/proposals/variant-fields.md §4).
            Pattern::CtorFields {
                ctor: name,
                fields,
                rest,
                span,
                ..
            } => {
                let (data, ctor) = self.pattern_ctor_named(&name.text, name.span, ty)?;
                // Declared with brackets, the braces are a record pattern for
                // its argument, as `C ({ … })` is
                // (docs/proposals/brace-syntax-review.md §5).
                if !self.ev().data(data).ctors()[ctor].braced {
                    return Ok(Some(CtorPattern {
                        data,
                        ctor,
                        args: vec![match pattern {
                            Cow::Borrowed(p @ Pattern::CtorFields { .. }) => {
                                Cow::Borrowed(p.as_record().expect("a CtorFields"))
                            }
                            _ => Cow::Owned(pattern.as_record().expect("a CtorFields").clone()),
                        }],
                        span: *span,
                    }));
                }
                Ok(Some(match pattern {
                    Cow::Borrowed(Pattern::CtorFields { fields, .. }) => {
                        self.ctor_fields_pattern(data, ctor, name, fields, *rest, *span, ty)?
                    }
                    _ => {
                        let found =
                            self.ctor_fields_pattern(data, ctor, name, fields, *rest, *span, ty)?;
                        CtorPattern {
                            args: found
                                .args
                                .into_iter()
                                .map(|a| Cow::Owned(a.into_owned()))
                                .collect(),
                            ..found
                        }
                    }
                }))
            }
            // On a proof of `∃` or `∧` (docs/proposals/proof-tuples.md
            // §4.2), `(p, q)` is `Witness p q` or `Both p q`, so a longer
            // tuple, nesting to the right, opens a chain of them; on
            // anything else it is `MkPair p q`.
            Pattern::Tuple(p, q, span) => {
                let (data, ctor) = match self.proof_tuple(ty)? {
                    Some(data) => (data, 0),
                    None => self.builtin_ctor(Builtin::MkPair, *span)?,
                };
                let args = match pattern {
                    Cow::Borrowed(Pattern::Tuple(p, q, _)) => {
                        vec![Cow::Borrowed(&**p), Cow::Borrowed(&**q)]
                    }
                    _ => vec![Cow::Owned((**p).clone()), Cow::Owned((**q).clone())],
                };
                Ok(Some(CtorPattern {
                    data,
                    ctor,
                    args,
                    span: *span,
                }))
            }
            // On a `Vec` (docs/proposals/vec-literals.md), `[]` is `VNil`
            // and `[p, ..q]` is `VCons p q`, so they refine the length as
            // those constructor patterns do.
            Pattern::Nil(span) if let Some(data) = self.vec_data(ty)? => Ok(Some(CtorPattern {
                data,
                ctor: 0,
                args: Vec::new(),
                span: *span,
            })),
            Pattern::Cons(p, q, span) if let Some(data) = self.vec_data(ty)? => {
                let args = match pattern {
                    Cow::Borrowed(Pattern::Cons(p, q, _)) => {
                        vec![Cow::Borrowed(&**p), Cow::Borrowed(&**q)]
                    }
                    _ => vec![Cow::Owned((**p).clone()), Cow::Owned((**q).clone())],
                };
                Ok(Some(CtorPattern {
                    data,
                    ctor: 1,
                    args,
                    span: *span,
                }))
            }
            // On a `NonEmptyList` (docs/proposals/non-empty-lists.md §7),
            // `[p, ..q]` is the record `{ head = p, tail = q }`, with `q` a
            // list pattern on the tail: `[x]` is `{ head = x, tail = [] }`.
            // So the record's coverage is the match's, and `[x, ..rest]`
            // covers everything.
            Pattern::Nil(span) if self.non_empty_list(ty)?.is_some() => Err(error(
                "E-NONEMPTY-EMPTY",
                *span,
                "a `NonEmptyList` can't be empty, so `[]` can't match one",
            )
            .with_note(
                "`[x, ..rest]` matches every `NonEmptyList`, and `[x]` one with a single element",
            )),
            Pattern::Cons(p, q, span) if self.non_empty_list(ty)?.is_some() => {
                let data = self.non_empty_list(ty)?.expect("checked by the guard");
                let args = match pattern {
                    Cow::Borrowed(Pattern::Cons(p, q, _)) => {
                        vec![Cow::Borrowed(&**p), Cow::Borrowed(&**q)]
                    }
                    _ => vec![Cow::Owned((**p).clone()), Cow::Owned((**q).clone())],
                };
                Ok(Some(CtorPattern {
                    data,
                    ctor: 0,
                    args,
                    span: *span,
                }))
            }
            Pattern::Nil(span) => {
                let (data, ctor) = self.builtin_ctor(Builtin::Nil, *span)?;
                Ok(Some(CtorPattern {
                    data,
                    ctor,
                    args: Vec::new(),
                    span: *span,
                }))
            }
            Pattern::Cons(p, q, span) => {
                let (data, ctor) = self.builtin_ctor(Builtin::Cons, *span)?;
                let args = match pattern {
                    Cow::Borrowed(Pattern::Cons(p, q, _)) => {
                        vec![Cow::Borrowed(&**p), Cow::Borrowed(&**q)]
                    }
                    _ => vec![Cow::Owned((**p).clone()), Cow::Owned((**q).clone())],
                };
                Ok(Some(CtorPattern {
                    data,
                    ctor,
                    args,
                    span: *span,
                }))
            }
            Pattern::Text(text, span) => self.text_pattern(text, *span, ty).map(Some),
            // `'L'` is `MkChar 76 _`.
            Pattern::Char(c, span) => {
                let (data, ctor) = self.builtin_ctor(Builtin::MkChar, *span)?;
                self.decl.char_patterns.borrow_mut().insert(*span, *c);
                Ok(Some(CtorPattern {
                    data,
                    ctor,
                    args: vec![
                        Cow::Owned(Pattern::Num(BigUint::from(u32::from(*c)), *span)),
                        Cow::Owned(Pattern::Wildcard(*span)),
                    ],
                    span: *span,
                }))
            }
            Pattern::Num(n, span) => {
                let (ctor, args) = if n.bits() == 0 {
                    (Builtin::Zero, Vec::new())
                } else {
                    let pred = Pattern::Num(n - 1u32, *span);
                    (Builtin::Succ, vec![Cow::Owned(pred)])
                };
                let (data, ctor) = self.builtin_ctor(ctor, *span)?;
                Ok(Some(CtorPattern {
                    data,
                    ctor,
                    args,
                    span: *span,
                }))
            }
            Pattern::Ctor(n, args, span) => {
                let (data, ctor) = if n.text == UNIT_PATTERN {
                    self.builtin_ctor(Builtin::UnitValue, n.span)?
                } else if let Some(found) = internal_ctor(&n.text) {
                    found
                } else {
                    self.pattern_ctor_named(&n.text, n.span, ty)?
                };
                if self.vec_data(ty)? == Some(data)
                    && args.len() == if ctor == 0 { 0 } else { 2 }
                    && !args.iter().any(|a| matches!(a, Pattern::Named(..)))
                {
                    self.note_lint_vec_pattern(*span, ctor == 0);
                }
                let args = match pattern {
                    Cow::Borrowed(Pattern::Ctor(_, args, _)) => {
                        args.iter().map(Cow::Borrowed).collect()
                    }
                    _ => args.iter().cloned().map(Cow::Owned).collect(),
                };
                Ok(Some(CtorPattern {
                    data,
                    ctor,
                    args,
                    span: *span,
                }))
            }
        }
    }

    /// The text patterns that the patterns at `spans` are parts of, if each
    /// is part of one ([`missing::Arm::text_gap`]).
    fn text_gap(&self, spans: impl Iterator<Item = Span>) -> Vec<Span> {
        let from_text = self.decl.text_spans.borrow();
        let mut out = Vec::new();
        for at in spans {
            match from_text.get(&at) {
                Some(text) => out.push(*text),
                None => return Vec::new(),
            }
        }
        out
    }

    /// The constructor pattern for the text pattern `text` at `span`, on a
    /// column of type `ty`: `MkText` of its characters' list pattern on a
    /// `Text`, or when the type isn't known (the literal's own type); that
    /// list pattern itself on a `List Char` (docs/proposals/text-patterns.md
    /// §4.3). Each character gets a span of its own inside the literal, so
    /// that [`Self::text_gap`] and the character messages can tell them
    /// apart.
    fn text_pattern<'a>(
        &self,
        text: &str,
        span: Span,
        ty: Option<&Value>,
    ) -> Result<CtorPattern<'a>> {
        let on_list = self.text_on_list(ty, span)?;
        let mut list = Pattern::Nil(span);
        {
            let mut from_text = self.decl.text_spans.borrow_mut();
            from_text.insert(span, span);
            for (at, c) in text.char_indices().rev() {
                let start = span.start + 1 + at as u32;
                let own = Span {
                    start,
                    end: start + c.len_utf8() as u32,
                    ..span
                };
                from_text.insert(own, span);
                list = Pattern::Cons(Box::new(Pattern::Char(c, own)), Box::new(list), span);
            }
        }
        if !on_list {
            let (data, ctor) = self.builtin_ctor(Builtin::MkText, span)?;
            return Ok(CtorPattern {
                data,
                ctor,
                args: vec![Cow::Owned(list)],
                span,
            });
        }
        let (builtin, args) = match &mut list {
            Pattern::Cons(head, tail, _) => {
                let placeholder = || Box::new(Pattern::Nil(span));
                let head = std::mem::replace(head, placeholder());
                let tail = std::mem::replace(tail, placeholder());
                (Builtin::Cons, vec![Cow::Owned(*head), Cow::Owned(*tail)])
            }
            _ => (Builtin::Nil, Vec::new()),
        };
        let (data, ctor) = self.builtin_ctor(builtin, span)?;
        Ok(CtorPattern {
            data,
            ctor,
            args,
            span,
        })
    }

    /// Whether a text pattern at `span` on a column of type `ty` is a list
    /// of characters rather than a `Text`; an error on any other type.
    fn text_on_list(&self, ty: Option<&Value>, span: Span) -> Result<bool> {
        match self.text_kind(ty)? {
            TextKind::Text => Ok(false),
            TextKind::Chars => Ok(true),
            TextKind::Other(what) => Err(error(
                "E-TYPE-MISMATCH",
                span,
                format!("a text pattern matches a `Text` or a `List Char`, but this is {what}"),
            )),
        }
    }

    /// The constructor pattern for a prefix pattern `"--" ++ rest`
    /// (docs/proposals/text-patterns.md §4.2): on a `List Char`, the list
    /// `['-', '-', ..rest]`; on a `Text`, `MkText` of that list, where a
    /// variable `rest` is a [`Pattern::TextRest`], bound to the text of the
    /// characters left. (The lowering makes `"" ++ p` just `p`.)
    fn prefix_pattern<'a>(
        &self,
        pattern: &Pat<'a>,
        ty: Option<&Value>,
    ) -> Result<Option<CtorPattern<'a>>> {
        let span = pattern.span();
        let on_list = self.text_on_list(ty, span)?;
        if !on_list {
            let (_, rest) = pattern.prefix_start().expect("a prefix");
            if !rest_of_text(rest) {
                return Err(error(
                    "E-TEXT-PATTERN",
                    rest.span(),
                    "the rest of a `Text` is a `Text`, but this pattern isn't one",
                )
                .with_note(
                    "after `++`, write a variable, `_`, a text or another prefix; to match the \
                     characters themselves, match on `t.toList`, where `\"->\" ++ [c, ..cs]` \
                     works",
                ));
            }
        }
        let chars: Pat<'a> = match pattern {
            Cow::Borrowed(p) => Cow::Borrowed(p.prefix_chars(!on_list).expect("a prefix")),
            Cow::Owned(p) => Cow::Owned(p.prefix_chars(!on_list).expect("a prefix").clone()),
        };
        {
            // The cells and characters are parts of this pattern, for the
            // missing-case message; what `rest` matches isn't.
            let mut from_text = self.decl.text_spans.borrow_mut();
            from_text.insert(span, span);
            let mut cell = &*chars;
            while let Pattern::Cons(c, tail, at) = cell
                && *at == span
            {
                from_text.insert(c.span(), span);
                cell = tail;
            }
        }
        if on_list {
            return self.pattern_ctor(&chars, ty);
        }
        let (data, ctor) = self.builtin_ctor(Builtin::MkText, span)?;
        Ok(Some(CtorPattern {
            data,
            ctor,
            args: vec![chars],
            span,
        }))
    }

    /// What a text pattern means on a column of type `ty` (§4.1 of
    /// docs/proposals/text-patterns.md). A type not known yet is read as
    /// `Text`, the type of the literal as an expression, as a number pattern
    /// falls back to `Nat`.
    fn text_kind(&self, ty: Option<&Value>) -> Result<TextKind> {
        let g = &self.ev();
        let reg = g.env.registry();
        let Some(ty) = ty else {
            return Ok(TextKind::Text);
        };
        Ok(match force(g, ty.clone())? {
            Value::Data(d, _) if reg.is_data(Builtin::Text, d) => TextKind::Text,
            Value::Data(d, params) if reg.is_data(Builtin::List, d) => {
                match params.first().map(|p| force(g, p.clone())).transpose()? {
                    Some(Value::Data(c, _)) if reg.is_data(Builtin::Char, c) => TextKind::Chars,
                    Some(Value::Data(..)) => {
                        TextKind::Other("a `List` of something other than characters".into())
                    }
                    // The characters' own patterns check the elements.
                    _ => TextKind::Chars,
                }
            }
            Value::Data(d, params) => {
                let name = g.data(d).name();
                TextKind::Other(if params.is_empty() {
                    format!("`{name}`")
                } else {
                    format!("{} `{name}`", article(name))
                })
            }
            _ => TextKind::Text,
        })
    }

    /// Whether `ty`, the type of a column, is the built-in `Nat` or `Int`
    /// (by registry identity, as `numbers::classify` decides).
    fn number_kind(&self, ty: Option<&Value>) -> Result<NumberKind> {
        let g = &self.ev();
        let Some(ty) = ty else {
            return Ok(NumberKind::Other);
        };
        Ok(match force(g, ty.clone())? {
            Value::Data(d, params) if params.is_empty() && Some(d) == g.env.builtins().nat => {
                NumberKind::Nat
            }
            Value::Data(d, params)
                if params.is_empty() && Some(d) == g.env.registry().data(Builtin::Int) =>
            {
                NumberKind::Int
            }
            Value::Data(d, params)
                if params.len() == 1 && Some(d) == g.env.registry().loaded_data(Builtin::Fin) =>
            {
                NumberKind::Fin
            }
            Value::Data(d, params)
                if params.is_empty() && Some(d) == g.env.registry().loaded_data(Builtin::Byte) =>
            {
                NumberKind::Byte
            }
            _ => NumberKind::Other,
        })
    }

    /// The library's `NonEmptyList`, when `ty`, the type of a column, is one.
    /// `ty`'s data type, if it is `∃` or `∧`, whose proofs a tuple builds
    /// and opens (docs/proposals/proof-tuples.md): each has one constructor.
    fn proof_tuple(&self, ty: Option<&Value>) -> Result<Option<DataId>> {
        let Some(ty) = ty else {
            return Ok(None);
        };
        let g = &self.ev();
        let registry = g.env.registry();
        Ok(match force(g, ty.clone())? {
            Value::Data(d, _)
                if registry.is_data(Builtin::And, d) || registry.is_data(Builtin::Exists, d) =>
            {
                Some(d)
            }
            _ => None,
        })
    }

    /// The library's `Vec`, when `ty`, the type of a column, is one.
    fn vec_data(&self, ty: Option<&Value>) -> Result<Option<DataId>> {
        let g = &self.ev();
        let (Some(ty), Some(vec)) = (ty, g.env.registry().loaded_data(Builtin::Vec)) else {
            return Ok(None);
        };
        Ok(match force(g, ty.clone())? {
            Value::Data(d, _) if d == vec => Some(d),
            _ => None,
        })
    }

    fn non_empty_list(&self, ty: Option<&Value>) -> Result<Option<DataId>> {
        let g = &self.ev();
        let (Some(ty), Some(non_empty)) = (ty, g.env.registry().loaded_data(Builtin::NonEmptyList))
        else {
            return Ok(None);
        };
        Ok(match force(g, ty.clone())? {
            Value::Data(d, _) if d == non_empty => Some(d),
            _ => None,
        })
    }

    /// The constructor pattern for the number pattern `k` on `ty`, a `Fin n`:
    /// `FZero`, or `FSucc` around `k - 1`. Refused when n is a known number
    /// not above k (docs/proposals/fin-literals.md).
    fn fin_pattern<'a>(
        &self,
        k: &BigUint,
        ty: Option<&Value>,
        span: Span,
    ) -> Result<CtorPattern<'a>> {
        self.fin_in_range(k, ty, span)?;
        let (ctor, args) = if k.bits() == 0 {
            (Builtin::FZero, Vec::new())
        } else {
            (
                Builtin::FSucc,
                vec![Cow::Owned(Pattern::Num(k - 1u32, span))],
            )
        };
        let (data, ctor) = self.builtin_ctor(ctor, span)?;
        Ok(CtorPattern {
            data,
            ctor,
            args,
            span,
        })
    }

    /// Refuses the number pattern `k` on `ty`, a `Fin n`, when n is a known
    /// number not above k.
    fn fin_in_range(&self, k: &BigUint, ty: Option<&Value>, span: Span) -> Result<()> {
        if let Some(ty) = ty
            && let Some(Some(n)) = numbers::fin_bound(&self.ev(), ty)?
            && *k >= n
        {
            return Err(error(
                "E-FIN-LITERAL",
                span,
                format!("{k} isn't below {n}, so it can't match a `Fin {n}`"),
            )
            .with_note(format!("a `Fin {n}` is a number below {n}")));
        }
        Ok(())
    }

    /// The constructor pattern for the number pattern `k` on a `Byte`: its
    /// record's constructor around `k` on the `value` field and `_` on the
    /// proof that it is small, as `'L'` is `MkChar 76 _`. Refused when `k`
    /// is above 255, which no byte's value is.
    fn byte_pattern<'a>(&self, k: &BigUint, span: Span) -> Result<CtorPattern<'a>> {
        if *k > BigUint::from(u8::MAX) {
            return Err(error(
                "E-BYTE-LITERAL",
                span,
                format!("{k} is above 255, so it can't match a `Byte`"),
            )
            .with_note("a `Byte` is a number from 0 to 255"));
        }
        let data = (self.kernel.env.registry())
            .loaded_data(Builtin::Byte)
            .expect("the column's type is `Byte`");
        self.decl.byte_patterns.borrow_mut().insert(span);
        Ok(CtorPattern {
            data,
            ctor: 0,
            args: vec![
                Cow::Owned(Pattern::Num(k.clone(), span)),
                Cow::Owned(Pattern::Wildcard(span)),
            ],
            span,
        })
    }

    /// The constructor pattern for the `Int` literal `k` or `-k`.
    fn int_pattern<'a>(&self, k: &BigUint, negative: bool, span: Span) -> Result<CtorPattern<'a>> {
        let (ctor, field) = if negative && k.bits() != 0 {
            (Builtin::NegSucc, k - 1u32)
        } else {
            (Builtin::OfNat, k.clone())
        };
        let (data, ctor) = self.builtin_ctor(ctor, span)?;
        Ok(CtorPattern {
            data,
            ctor,
            args: vec![Cow::Owned(Pattern::Num(field, span))],
            span,
        })
    }

    /// Before column `j` of `rows`, an `Int`, is split by sign: if a sign
    /// has no equation for the numbers other than those written (no
    /// variable, `_`, or `OfNat`/`NegSucc` around one), the match is
    /// incomplete, and the error names the numbers as integers rather than
    /// as the `Nat` fields the split leaves.
    fn int_coverage(&self, rows: &[Row], j: usize, ty: Option<&Value>, span: Span) -> Result<()> {
        if !rows
            .iter()
            .any(|r| matches!(*r.pats[j], Pattern::Num(..) | Pattern::NegNum(..)))
        {
            return Ok(());
        }
        let (Some((_, of_nat)), Some((_, neg_succ))) = (
            self.kernel.env.registry().ctor(Builtin::OfNat),
            self.kernel.env.registry().ctor(Builtin::NegSucc),
        ) else {
            return Ok(());
        };
        // The numbers written, as the `Nat` fields of `OfNat` and `NegSucc`,
        // and whether each sign has a row matching all its values.
        let mut keys: [BTreeSet<BigUint>; 2] = Default::default();
        let mut covered = [false, false];
        for row in rows.iter().filter(|r| r.guard.is_none()) {
            let Some(found) = self.pattern_ctor(&row.pats[j], ty)? else {
                covered = [true, true];
                continue;
            };
            let sign = if found.ctor == of_nat {
                0
            } else if found.ctor == neg_succ {
                1
            } else {
                // Some other type's constructor: the split reports it.
                return Ok(());
            };
            match found.args.first().map(|a| &**a) {
                Some(Pattern::Num(k, _)) => {
                    keys[sign].insert(k.clone());
                }
                _ => covered[sign] = true,
            }
        }
        let which = match covered {
            [false, false] => "numbers",
            [false, true] => "non-negative numbers",
            [true, false] => "negative numbers",
            [true, true] => return Ok(()),
        };
        let mut listed: Vec<String> = Vec::new();
        if !covered[1] {
            listed.extend(keys[1].iter().rev().map(|k| format!("-{}", k + 1u32)));
        }
        if !covered[0] {
            listed.extend(keys[0].iter().map(|k| k.to_string()));
        }
        let what = if listed.is_empty() {
            which.to_string()
        } else {
            let n = listed.len();
            let example = if covered[0] {
                format!(
                    "-{}",
                    (1u32..)
                        .map(BigUint::from)
                        .find(|k| !keys[1].contains(&(k - 1u32)))
                        .expect("some number is left")
                )
            } else {
                (0u32..)
                    .map(BigUint::from)
                    .find(|k| !keys[0].contains(k))
                    .expect("some number is left")
                    .to_string()
            };
            format!(
                "{which} other than {}, such as {example}",
                list_numbers(listed.into_iter(), n)
            )
        };
        Err(missing::in_words(span, what)
            .with_note("add an arm with a variable or `_` in that position"))
    }

    /// The prelude's constructor `b`, for a pattern the compiler writes.
    /// Whether `ty`, if known, is the unit type `()`.
    fn is_unit_type(&self, ty: Option<&Value>) -> Result<bool> {
        let (Some(ty), Some(unit)) = (ty, self.kernel.env.registry().data(Builtin::UnitType))
        else {
            return Ok(false);
        };
        Ok(matches!(force(&self.ev(), ty.clone())?, Value::Data(d, _) if d == unit))
    }

    fn builtin_ctor(&self, b: Builtin, span: Span) -> Result<(DataId, usize)> {
        self.kernel.env.registry().ctor(b).ok_or_else(|| {
            error(
                "E-UNKNOWN-NAME",
                span,
                format!("this needs the prelude's `{}`", b.name()),
            )
            .with_kind(Kind::UnknownName)
            .with_needs_prelude()
        })
    }

    /// The record or `new` type that `written` names alone, its constructor not
    /// found by that name: a `new` type renamed by an import or named with
    /// its namespace, or a record written before braces.
    fn type_for_pattern(&self, written: &str) -> Option<DataId> {
        match self.resolve_any(written) {
            scope::Resolved::Found {
                global: Global::Data(d),
                rest,
                ..
            } if rest.is_empty() => {
                let data = self.kernel.data(d);
                (data.record() || data.new_type()).then_some(d)
            }
            _ => None,
        }
    }

    /// [`Self::ctor_named`] for a pattern: outside an abstract type's home,
    /// one of its constructors there takes a value apart (`E-ABSTRACT`).
    /// `ty` is the type the pattern matches, when known. It never chooses
    /// the constructor (a constructor name means one thing in a file,
    /// D3615): it only tells an ambiguous name's error which one to propose.
    fn pattern_ctor_named(
        &self,
        ctor: &str,
        span: Span,
        ty: Option<&Value>,
    ) -> Result<(DataId, usize)> {
        let named = (self.ctor_data_named(ctor)).or_else(|| self.type_for_pattern(ctor));
        if let Some(d) = named {
            self.check_abstract(d, span, abstract_types::Use::Match)?;
        }
        self.ctor_named(ctor, span).map_err(|error| {
            let matched = ty.and_then(|ty| match force(&self.ev(), ty.clone()) {
                Ok(Value::Data(d, _)) => Some(d),
                _ => None,
            });
            matched
                .and_then(|d| {
                    self.ambiguous_in_pattern(ctor, span, d)
                        .or_else(|| self.internal_in_pattern(ctor, span, d))
                        .or_else(|| self.unimported_in_pattern(ctor, &error, d))
                })
                .unwrap_or(error)
        })
    }

    /// `error`, that nothing here is named `ctor`, for a pattern on a value of
    /// type `matched` that has a constructor of that name: only that one can
    /// have been meant, whatever else the library has of the name.
    fn unimported_in_pattern(
        &self,
        ctor: &str,
        error: &Diagnostic,
        matched: DataId,
    ) -> Option<Diagnostic> {
        let data = self.kernel.data(matched);
        if error.kind != Kind::UnknownName
            || error.unknown_name_data() != Some(ctor)
            || !data.ctors().iter().any(|c| &*c.name == ctor)
        {
            return None;
        }
        let path = data.path().to_string();
        let mut error = error.clone();
        error.notes.clear();
        Some(
            error
                .with_note(format!(
                    "it is a constructor of `{}`, the type of the value matched: write `{}` in \
                     full, or `import {path} ({ctor})`",
                    scope::display(&path),
                    scope::display(&format!("{path}.{ctor}")),
                ))
                .with_import(path, ctor),
        )
    }

    /// The error for a pattern `ctor` on a value of type `matched`, where the
    /// name finds only a constructor internal to the library, of another
    /// type: `Empty`, meant as the end of a list. It says what the patterns
    /// of `matched` are, since what is internal can't have been meant.
    fn internal_in_pattern(&self, ctor: &str, span: Span, matched: DataId) -> Option<Diagnostic> {
        let scope::Resolved::Found { global, key, .. } = self.resolve_any(ctor) else {
            return None;
        };
        if self.unit.loading_prelude
            || !self.is_internal(global)
            || matches!(global, Global::Ctor(d, _) if d == matched)
        {
            return None;
        }
        let error = Diagnostic::error(
            "E-STD-INTERNAL",
            format!(
                "`{}` is internal to the standard library",
                scope::display(key)
            ),
        )
        .with_label(span, "only the standard library can name this");
        let ctors = self.kernel.data(matched).ctors();
        let of = scope::display(self.kernel.data(matched).path()).to_string();
        Some(
            if self.kernel.env.registry().data(Builtin::List) == Some(matched) {
                error.with_note(
                    "the value matched is a `List`: its patterns are `[]`, for the empty list, and \
                 `[x, ..rest]`",
                )
            } else if (1..=PATTERNS_NAMED).contains(&ctors.len()) {
                let names: Vec<String> = ctors.iter().map(|c| format!("`{}`", c.name)).collect();
                error.with_note(format!(
                    "the value matched is of type `{of}`, whose patterns begin with {}",
                    scope::or_list(&names)
                ))
            } else {
                error
            },
        )
    }

    fn ctor_named(&self, ctor: &str, span: Span) -> Result<(DataId, usize)> {
        let used = ast::Name {
            text: ctor.to_string(),
            span,
        };
        // `Quot.mk` is a quotient form, not a constructor (R2). It can't be
        // the name of one either (those start with a capital letter).
        if ctor == "Quot.mk" {
            return Err(quot::mk_pattern_error(span));
        }
        match self.resolve_exact(&used)? {
            (Global::Ctor(d, c), target, key) => {
                self.note_found(span, &key, Global::Ctor(d, c), target);
                Ok((d, c))
            }
            (Global::Unchecked(item), ..) => Err(self.unchecked(&used, item)),
            (Global::Failed, ..) => Err(self.failed_global(&used)),
            (Global::Pending(file, _), ..) => Err(self.unloaded(&used, file)),
            (Global::Data(d), target, key) if self.new_type_alone(ctor) == Some(d) => {
                self.note_found(span, &key, Global::Data(d), target);
                match self.abstract_outside(d) {
                    Some(_) => Err(self.abstract_error(d, span, abstract_types::Use::Build)),
                    None => Ok((d, 0)),
                }
            }
            _ => {
                let error = error(
                    "E-NOT-A-CONSTRUCTOR",
                    span,
                    format!("`{ctor}` isn't a constructor"),
                )
                .with_kind(Kind::NotAConstructor);
                Err(match self.hiding_note(ctor) {
                    Some(note) => error.with_note(note),
                    None => error,
                })
            }
        }
    }
}

/// How many constructors [`Elaborator::internal_in_pattern`] names at most.
const PATTERNS_NAMED: usize = 4;

/// `e`, an error in the type of a field of the type `data`: a letter that
/// nothing binds there is a type variable, which a definition's header binds
/// by itself and a type's has to declare.
fn unbound_type_variable(e: Diagnostic, data: &str) -> Diagnostic {
    let letter = match e.unknown_name_data().map(str::as_bytes) {
        Some([x @ b'a'..=b'z']) => char::from(*x),
        _ => return e,
    };
    e.with_note(format!(
        "if `{letter}` stands for any type, it is a parameter of the type: write \
         `({letter}: Type)` after `{data}`"
    ))
}

/// Checks a compiled pattern match against `goal`, refining the goal in each
/// branch (the kernel does the same when it re-checks the result).
/// The order of every variable in scope at a leaf, for the captures of a
/// helper lifted from the arm (D228): the variables bound before the case
/// tree, in the order they already had (so an enclosing arm's order is kept
/// and a header's parameters come first), then the variables the tree binds,
/// the ones the arm names in the order written and the rest by level.
fn written_order(cx: &Ctx, aliases: &[(&str, usize)], written: &[&str]) -> Vec<usize> {
    let start = cx.tree_start.min(cx.level());
    // `lift::rank` of each level below `start`, from one pass over
    // `cx.order` (a search per level made every leaf quadratic in the
    // depth of the variables in scope).
    let mut place = vec![usize::MAX; start];
    for (i, &l) in cx.order.iter().enumerate().rev() {
        if l < start {
            place[l] = i;
        }
    }
    let rank = |l: usize| match place[l] {
        usize::MAX => cx.order.len() + l,
        i => i,
    };
    let mut order: Vec<usize> = (0..start).collect();
    order.sort_by_key(|&l| rank(l));
    // Levels from `start` up, to keep each once.
    let mut placed = vec![false; cx.level().saturating_sub(start)];
    for name in written {
        if let Some(&(_, level)) = aliases.iter().rev().find(|(x, _)| x == name)
            && level >= start
        {
            // A level past the scope can't be marked in `placed`; it is
            // kept once by a search, as before.
            let seen = match placed.get_mut(level - start) {
                Some(slot) => std::mem::replace(slot, true),
                None => order.contains(&level),
            };
            if !seen {
                order.push(level);
            }
        }
    }
    for level in start..cx.level() {
        if !placed[level - start] {
            order.push(level);
        }
    }
    order
}

/// For an arm with too few patterns: when the result type after the colon is
/// written as a definition's call (`Holds n`) that unfolds to a function
/// type, a note naming the definition and the arguments it adds. `ty` is
/// that result type, unfolded.
fn unfolded_arguments_note(
    cx: &mut Ctx,
    written: Option<&Term>,
    ty: Value,
) -> Result<Option<String>> {
    let Some(written) = written else {
        return Ok(None);
    };
    let Term::Def(id) = written.spine().0 else {
        return Ok(None);
    };
    let g = &cx.g();
    let shown = pretty::term_for_message_in(g, cx.e, &cx.shown_names(false), written);
    let definition = g.def(*id).name().to_string();
    let mut added = Vec::new();
    let mut ty = ty;
    while let Value::Pi(x, icit, dom, cod, _) = force(g, ty.clone())? {
        if icit == Icit::Explicit {
            added.push(format!("`{}: {}`", x, cx.show(&dom)));
        }
        cx.bind_hidden(x, (*dom).clone());
        let var = cx.last_var();
        ty = cod.apply(g, var)?;
    }
    if added.is_empty() {
        return Ok(None);
    }
    Ok(Some(format!(
        "the result `{shown}` unfolds to a function type, since `{definition}` is defined as \
         one, and so it adds {} argument(s) to match: {}. Add a pattern for each to every arm, \
         or return a lambda",
        added.len(),
        added.join(", ")
    )))
}

/// [`check_tree`] for a tree that binds only fields, from the current level.
fn check_tree_here(cx: &mut Ctx, tree: &Tree, goal: &Value) -> Result<Term> {
    let start = cx.level();
    check_tree_from(cx, start, tree, goal)
}

/// [`check_tree`] for a tree whose variables start at level `start`: one
/// walk of a `match`'s cases, with its own record of the arms that have
/// failed ([`FailedArms`]). The walk around it has its own put aside in a
/// box, by [`enter_walk`], since nested walks stand on this frame.
fn check_tree_from(cx: &mut Ctx, start: usize, tree: &Tree, goal: &Value) -> Result<Term> {
    let saved = std::mem::replace(&mut cx.tree_start, start);
    let outer = enter_walk(cx);
    let _made_up = check::made_up::where_open(cx, goal);
    let noted = cx.e.attempt.branch_errors.borrow().len();
    let walk = known_arms::walk_began(cx);
    let mut result = check_tree(cx, tree, goal);
    known_arms::walk_ended(cx, walk, result.is_err());
    if result.is_err() {
        both_branches::note_by_another(cx, goal);
    }
    if let Err(e) = &mut result
        && cx.e.decl.failed_arms.borrow().type_open
    {
        e.mark_type_from_arm();
        let mut others = cx.e.attempt.branch_errors.borrow_mut();
        (others.iter_mut().skip(noted)).for_each(Diagnostic::mark_type_from_arm);
    }
    leave_walk(cx, outer);
    cx.tree_start = saved;
    result
}

/// Starts a walk's record of failed arms: what the walk around it had
/// recorded, if anything, for [`leave_walk`] to put back.
#[inline(never)]
fn enter_walk(cx: &Ctx) -> Option<Box<FailedArms>> {
    let outer = cx.e.decl.failed_arms.take();
    (!outer.is_empty() || outer.fixed.is_some() || outer.type_open).then(|| Box::new(outer))
}

#[inline(never)]
fn leave_walk(cx: &Ctx, outer: Option<Box<FailedArms>>) {
    let outer = outer.map(|outer| *outer).unwrap_or_default();
    cx.e.decl.failed_arms.replace(outer);
}

/// The arms of the `match` whose cases are being checked that have failed
/// in one of them, each with its body's error (SW-7996).
///
/// A failed branch's error is kept and the other branches are checked, so
/// that one run reports every bad arm ([`branch_failed`]). But one arm can
/// be the body of many cases (text patterns split a character at a time:
/// 112 cases for one arm of four), and its body usually fails in each the
/// same way, after the same retries. So once an arm's error has reached
/// [`branch_failed`], which makes the whole walk fail, the arm's body
/// isn't checked in its other cases: there it fails with the same error,
/// which is reported once for the place anyway. What can differ is only
/// what a failing `match` says: an arm with a different error in a later
/// case shows the first one's. Only an arm that is the body of several
/// cases, with an error that is reported for its first failing case
/// alone (`arm_display::in_case`): an open goal is shown in every case,
/// and `cases` counts how each alternative it made ended.
///
/// An arm is `settled` only from there, never when its body fails: a
/// guarded arm's body is checked by `if`, which may check it again
/// another way. `last` is the leaf that failed most recently, with no
/// leaf started since, so the error a branch fails with is that leaf's.
/// Each walk has a record of its own ([`check_tree_from`]): a `match`
/// that failed is often checked again another way, where its arms may
/// check.
#[derive(Default)]
pub(crate) struct FailedArms {
    last: Option<(ArmAt, Diagnostic)>,
    settled: Vec<(ArmAt, Diagnostic)>,
    /// The body of the arm whose check gave the `match` its type, where
    /// none was expected ([`note_arm_type`]).
    fixed: Option<Span>,
    /// Whether an arm was checked with the type still unknown.
    type_open: bool,
    /// Whether one of those is a function, and failed for something else
    /// than that its parameters have no type ([`after_failed_function`]).
    function_failed: bool,
}

/// An arm for [`FailedArms`]: where its row and its body are written.
type ArmAt = (Span, Span);

impl FailedArms {
    pub(crate) fn is_empty(&self) -> bool {
        self.last.is_none() && self.settled.is_empty()
    }

    /// The error `arm` has failed with.
    fn of(&self, arm: ArmAt) -> Option<Diagnostic> {
        (self.settled.iter())
            .find(|(at, _)| *at == arm)
            .map(|(_, e)| e.clone())
    }
}

/// A branch of a case failed: keep its error and go on with the other
/// branches, which don't depend on it, so one run reports every bad branch.
/// Running out of resources stops everything instead.
fn branch_failed(cx: &Ctx, error: Diagnostic, failed: &mut Vec<Diagnostic>) -> Result<()> {
    if crate::undo::stops_arms(&error) || cx.g().machine.budget.exhausted().is_some() {
        cx.e.decl.failed_arms.borrow_mut().last = None;
        return Err(retries::stopped_beside(cx, error, std::mem::take(failed)));
    }
    {
        // The leaf's error with the arm's notes on it, as far as can be
        // told: an `if` around a guarded arm may have got past the arm's
        // error and failed later, elsewhere.
        let at = |e: &Diagnostic| e.labels.first().map(|label| label.span);
        let mut arms = cx.e.decl.failed_arms.borrow_mut();
        if let Some(arm) = arms.last.take()
            && arm.1.kind == error.kind
            && at(&arm.1) == at(&error)
        {
            arms.settled.push(arm);
        }
    }
    failed.push(error);
    Ok(())
}

/// Whether the branches after one that failed needn't be checked: the `match` is
/// undone and made another way ([`known_arms::KnownArms::failure_undone`]), which
/// checks them all, and nobody reads what this way says of them. Checked here
/// too, the right ones cost most of a refusal: a wrong first arm of a `match`
/// that is made fourteen times had all below the other arm checked as often
/// (SW-9470).
///
/// Nothing is refused for it. The branch that failed would fail again in any
/// other check of the body that differs only by a rule which had nothing to do
/// in it or before it; and what it noted for those checks is noted.
///
/// Not where the type of the `match` is unknown, which a later branch may say,
/// nor where one failed with a certain error, after which there is no other way:
/// then what this one says is reported.
fn others_unread(cx: &Ctx, failed: &[Diagnostic]) -> bool {
    !failed.is_empty()
        && !failed.iter().any(Diagnostic::is_certain)
        && cx.e.decl.known_arms.failure_undone()
        && !cx.e.decl.failed_arms.borrow().type_open
}

/// Fails with one failed branch's error ([`crate::undo::first_failed`]),
/// leaving the others (those not already reported at the same place) for the
/// definition to report after it (`Elaborator::branch_errors`).
fn report_failed_branches(cx: &Ctx, failed: Vec<Diagnostic>) -> Result<()> {
    let Some((first, failed)) = crate::undo::first_failed(failed) else {
        return Ok(());
    };
    cx.e.attempt.branch_errors.borrow_mut().extend(failed);
    Err(first)
}

/// The tree's variables the current arm's patterns don't name are shown as
/// `head✝`: another arm's name, or the field's, can't be used there.
fn hide_unnamed_variables(cx: &mut Ctx) {
    for level in cx.tree_start.min(cx.level())..cx.level() {
        let own = matches!(&cx.env[level],
            Value::Neutral(Head::Var(l, _, _), s) if *l == level && s.is_empty());
        let name = &cx.names[level];
        if own
            && cx.lets[level].is_none()
            && !name.starts_with('%')
            && !name.ends_with('✝')
            && &**name != "_"
            && cx.name_of_level(level).is_none()
        {
            cx.rename(level, format!("{name}✝").into());
        }
    }
}

/// A leaf of the case tree: its arm's right-hand side, checked with the
/// arm's pattern variables in scope. `guarded` if the arm has a condition,
/// which puts it inside the `if` that tests it, where a `match` that is the
/// whole right-hand side can't split the arm's variables further.
fn check_leaf(cx: &mut Ctx, tree: &Tree, goal: &Value, guarded: bool) -> Result<Term> {
    check_leaf_in(cx, tree, goal, guarded, false)
}

/// [`check_leaf`], where `texts_bound` says that the guard around the arm
/// has already bound its [`Row::texts`].
///
/// The arm's set-up and the putting back after are out of line
/// ([`enter_leaf`], [`leave_leaf`]), as is what the walk's record of failed
/// arms takes ([`failed_before`], [`note_leaf`]), and what is live across
/// the check is boxed,
/// so that `match`es nested in the right-hand side, and the cases a
/// `cases` in it splits, don't stand on them (SW-6809).
fn check_leaf_in(
    cx: &mut Ctx,
    tree: &Tree,
    goal: &Value,
    guarded: bool,
    texts_bound: bool,
) -> Result<Term> {
    let Tree::Leaf { rhs, .. } = tree else {
        unreachable!("a leaf")
    };
    // Coverage alone is checked (`deletable`): the arms' bodies aren't.
    if cx.e.decl.coverage_only.get() > 0 && rhs.is_some() {
        return Ok(Term::Refl);
    }
    let open = enter_leaf(cx, tree, goal, guarded, texts_bound)?;
    let rhs = rhs.expect("enter_leaf refuses an arm without a right-hand side");
    if let Some(error) = failed_before(cx, tree) {
        return leave_leaf(cx, tree, open, Err(error));
    }
    if let Some(error) = known_to_fail(cx, tree, goal, guarded) {
        known_arms::walked(cx, &open.began, true, guarded);
        return leave_leaf(cx, tree, open, Err(error));
    }
    let open_type = type_open(cx, goal)?;
    // A `case` can't be inside a `let`, such as the one that binds the rest
    // of a text (`"--" ++ rest`), so a `match` there has its own definition.
    let in_tree = match rhs {
        Expr::Match { .. } if !guarded && open.text_lets.is_empty() => {
            cx.statement_arms = open.statement_arms;
            let in_tree = matching::in_tree(cx, rhs, goal);
            cx.statement_arms = false;
            in_tree
        }
        _ => None,
    };
    let mut split = false;
    let result = match in_tree {
        Some(result) => result,
        // An alternative of a split `cases` made goes straight on to the
        // next case (SW-6814).
        None => match cases::split_arm(cx, rhs, goal) {
            Some(result) => {
                split = true;
                result
            }
            None => check(cx, rhs, goal),
        },
    };
    leaf_checked(cx, tree, goal, guarded, open, (open_type, split), result)
}

/// [`check_leaf_in`] once its arm's right-hand side is checked: what is noted
/// of the `result` ([`note_leaf`], [`known_arms::keep`]), and the context put
/// back.
#[inline(never)]
fn leaf_checked(
    cx: &mut Ctx,
    tree: &Tree,
    goal: &Value,
    guarded: bool,
    open: Box<OpenLeaf>,
    (open_type, split): (bool, bool),
    result: Result<Term>,
) -> Result<Term> {
    let Tree::Leaf {
        rhs: Some(rhs),
        span,
        ..
    } = tree
    else {
        unreachable!("a leaf with a right-hand side")
    };
    // A `match` has its own arms' done.
    let result = match rhs {
        Expr::Match { .. } => result,
        _ => result.map(|term| leaf_types::write_types(cx, term, open.began.metas())),
    };
    #[cfg(feature = "test-bypass")]
    if let Ok(term) = &result {
        work_counts::arguments_left(leaf_types::arguments_left(cx, term));
    }
    known_arms::walked(cx, &open.began, result.is_err(), open_type || guarded);
    let result = note_leaf(cx, tree, goal, open_type, split, result);
    if let Err(error) = &result
        && !split
    {
        known_arms::keep(
            cx,
            (*span, rhs.span(), guarded),
            rhs,
            goal,
            error,
            &open.began,
        );
    }
    leave_leaf(cx, tree, open, result)
}

/// What a body left that failed with its rows known, tried before its other
/// ways ([`Elaborator::rows_known`]): its error is reported after all if they
/// fail too and it is further on.
struct FailedEarly {
    seeds: Vec<effects::RowSeed>,
    error: Diagnostic,
    warnings: Vec<Diagnostic>,
    lambda_warnings: Vec<Diagnostic>,
    branch_errors: Vec<Diagnostic>,
    failed_mentioned: bool,
    stuck: Vec<stitchwort_core::globals::Assumption>,
}

/// Whether `error` is written after all of what `first` is at, in the same file.
fn further_on(error: &Diagnostic, first: &Diagnostic) -> bool {
    match (error.primary_span(), first.primary_span()) {
        (Some(error), Some(first)) => error.file == first.file && error.start >= first.end,
        _ => false,
    }
}

/// The error the arm of the leaf `tree` is known to fail with here, in an
/// attempt that is to be undone ([`known_arms`]).
#[inline(never)]
fn known_to_fail(cx: &Ctx, tree: &Tree, goal: &Value, guarded: bool) -> Option<Diagnostic> {
    let Tree::Leaf {
        rhs: Some(rhs),
        span,
        ..
    } = tree
    else {
        return None;
    };
    let error = known_arms::known(cx, (*span, rhs.span(), guarded), rhs, goal)?;
    if let Some(arm) = shared_arm(tree)
        && arm_display::first_case_only(&error)
    {
        cx.e.decl.failed_arms.borrow_mut().last = Some((arm, error.clone()));
    }
    Some(error)
}

/// The arm of the leaf `tree` as [`FailedArms`] knows it, if it is the body
/// of several cases.
fn shared_arm(tree: &Tree) -> Option<ArmAt> {
    match tree {
        Tree::Leaf {
            rhs: Some(rhs),
            span,
            cases,
            ..
        } if *cases > 1 => Some((*span, rhs.span())),
        _ => None,
    }
}

/// The error the arm of the leaf `tree` has already failed with in another
/// case of this walk; the leaf is now the walk's latest.
#[inline(never)]
fn failed_before(cx: &Ctx, tree: &Tree) -> Option<Diagnostic> {
    let mut arms = cx.e.decl.failed_arms.borrow_mut();
    arms.last = None;
    shared_arm(tree).and_then(|arm| arms.of(arm))
}

/// Records on the walk what the check of the leaf `tree` gave
/// ([`note_arm_type`], [`FailedArms`]). `split` if the arm is an alternative
/// `cases` made: it counts how each one ended, so its error isn't kept.
#[inline(never)]
fn note_leaf(
    cx: &mut Ctx,
    tree: &Tree,
    goal: &Value,
    open_type: bool,
    split: bool,
    result: Result<Term>,
) -> Result<Term> {
    let Tree::Leaf { rhs: Some(rhs), .. } = tree else {
        unreachable!("a leaf with a right-hand side")
    };
    cx.e.decl.failed_arms.borrow_mut().type_open |= open_type;
    let result = note_arm_type(cx, rhs, goal, open_type, result);
    cx.e.decl.failed_arms.borrow_mut().last = match (&result, shared_arm(tree)) {
        (Err(e), Some(arm)) if !split && arm_display::first_case_only(e) => Some((arm, e.clone())),
        _ => None,
    };
    result
}

/// Whether the type an arm is checked against is still unknown: no type
/// was expected of its `match`, and no arm checked so far has said one.
#[inline(never)]
pub(crate) fn type_open(cx: &Ctx, goal: &Value) -> Result<bool> {
    Ok(matches!(
        force(&cx.g(), goal.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ))
}

/// `error`, which the arm `rhs` failed with where the type of its `match`
/// was unknown. If that is only that the parameters of a function have no
/// type, and an arm before it is a function that failed for something else,
/// that one, once right, says what they are: so it isn't told. What is tried
/// next goes by it as before.
#[cold]
fn after_failed_function(cx: &Ctx, rhs: &Expr, mut error: Diagnostic) -> Diagnostic {
    let mut arms = cx.e.decl.failed_arms.borrow_mut();
    if error.has_parameters_unknown() {
        if arms.function_failed {
            error.mark_untold();
        }
    } else if matches!(
        lint::strip_brackets(rhs),
        Expr::Lam(..) | Expr::TypedLam(..)
    ) {
        arms.function_failed = true;
    }
    error
}

/// The arms of a `match` of which no type is expected have the type of the
/// first one checked, and they are checked in the order of the cases, which
/// needn't be the order written: so an arm may be refused for the type a
/// later line gave. `result` is the check of the arm `rhs` against `goal`,
/// which was unknown before it if `open`. An arm that settles the type is
/// noted on the walk's record; the error of a later arm whose own type,
/// worked out with none expected, is another one then marks that arm and
/// says what it did. Decided from the two types, not from the error.
fn note_arm_type(
    cx: &mut Ctx,
    rhs: &Expr,
    goal: &Value,
    open: bool,
    result: Result<Term>,
) -> Result<Term> {
    let error = match result {
        Ok(term) => {
            if open && !type_open(cx, goal)? {
                cx.e.decl.failed_arms.borrow_mut().fixed = Some(rhs.span());
            }
            return Ok(term);
        }
        Err(error) => error,
    };
    let error = match open {
        true => after_failed_function(cx, rhs, error),
        false => error,
    };
    let fixed = cx.e.decl.failed_arms.borrow().fixed;
    let Some(fixer) = fixed.filter(|at| !open && *at != rhs.span()) else {
        return Err(error);
    };
    if undo::fatal(&error) || cx.e.decl.in_arm_probe.get() {
        return Err(error);
    }
    cx.e.decl.in_arm_probe.set(true);
    // With counters of its own: running out here leaves the declaration's
    // budget, and so its errors, as they were.
    let budget = &cx.e.kernel.machine.budget;
    let differs = budget.aside(crate::assume::side_limits(), || {
        undo::only_to_say(cx, |cx| match infer(cx, rhs) {
            Ok((_, own)) => undo::unify(cx, &own, goal).map(|same| !same),
            Err(_) => Ok(false),
        })
    });
    cx.e.decl.in_arm_probe.set(false);
    if !matches!(differs, Ok(true)) {
        return Err(error);
    }
    let shown = cx.show(goal);
    Err(error
        .with_label(
            fixer,
            format!("this arm gives the `match` its type, `{shown}`"),
        )
        .with_note(
            "no type is expected of this `match`, so the first arm checked gives it one: the \
             arm marked, since arms are checked in the order of the cases, not as written. If \
             this arm is the one that is right, change that one, or state the type",
        ))
}

/// What [`enter_leaf`] changed in the context and the goals view, for
/// [`leave_leaf`] to put back.
struct OpenLeaf {
    alternative_spans: Vec<Span>,
    mark: check::Mark,
    saved_names: Vec<Name>,
    saved_order: Vec<usize>,
    text_lets: Vec<(Name, Term, Term)>,
    shown_arm: (Option<Rc<arm_display::Split>>, Option<Rc<arm_display::Arm>>),
    shown_alternative: Option<Rc<str>>,
    saved_alternative: Option<Rc<str>>,
    saved_binders: (Vec<(String, Span)>, usize),
    saved_statement: Option<Rc<check::Statement>>,
    statement_arms: bool,
    began: known_arms::Began,
}

/// [`check_leaf_in`]'s set-up of an arm: its notes, its pattern variables
/// in scope, and the goals view's arm.
#[inline(never)]
fn enter_leaf(
    cx: &mut Ctx,
    tree: &Tree,
    goal: &Value,
    guarded: bool,
    texts_bound: bool,
) -> Result<Box<OpenLeaf>> {
    let Tree::Leaf {
        aliases,
        texts,
        written,
        binders,
        rhs,
        span,
        alternatives,
        later,
        unsplit,
        cases,
        facts,
    } = tree
    else {
        unreachable!("a leaf")
    };
    families::reached(cx, *span);
    // An arm `cases` makes as it splits has its `cases` as the whole arm:
    // nothing written there can be deleted.
    if let Some(body) = rhs
        && *span != Span::NOWHERE
        && body.span() != *span
        && !guarded
    {
        note_written_arm(cx, aliases, *span, goal, !alternatives.is_empty(), later)?;
    }
    let alternative_spans: Vec<Span> = alternatives.iter().map(|p| p.span()).collect();
    cx.e.decl
        .leaf_log
        .borrow_mut()
        .record(*span, &alternative_spans);
    let Some(rhs) = rhs else {
        return Err(error(
            "E-ARITY",
            *span,
            "this arm needs `=> …`: only an arm with a `()` pattern can leave it out",
        ));
    };
    let mark = cx.mark();
    for (x, level) in aliases {
        cx.alias(x, *level);
    }
    if !binders.is_empty() {
        cx.e.note_pattern_binders(cx, binders);
    }
    let saved_names = cx.names.clone();
    hide_unnamed_variables(cx);
    let order = written_order(cx, aliases, written);
    let saved_order = std::mem::replace(&mut cx.order, order);
    let text_lets = match bind_text_rests(cx, if texts_bound { &[] } else { texts }) {
        Ok(lets) => lets,
        Err(e) => {
            cx.reset(mark);
            cx.set_shown_names(saved_names);
            cx.order = saved_order;
            return Err(e);
        }
    };
    let head = Span {
        end: rhs.span().start,
        ..*span
    };
    if cx.e.records_steps(head) {
        note_arm_step(cx, head, goal, aliases);
    }
    // A `match` that's the whole right-hand side, on variables of the
    // equation, splits them further here
    // (docs/proposals/syntax-conveniences.md §4.3).
    let shown_arm = arm_display::enter_arm(cx, unsplit, *cases, facts);
    let shown_alternative: Option<Rc<str>> =
        (!alternatives.is_empty()).then(|| shown_alternatives(alternatives).into());
    let saved_alternative = std::mem::replace(
        &mut cx.e.goals.borrow_mut().alternative,
        shown_alternative.clone(),
    );
    let binders: Vec<(String, Span)> = {
        let mut names = Vec::new();
        alternatives
            .iter()
            .for_each(|p| nav::pattern_binder_spans(p, &mut names));
        names.into_iter().map(|(n, s)| (n.to_string(), s)).collect()
    };
    let binders_end = cx.names_len();
    let saved_binders = {
        let mut goals = cx.e.goals.borrow_mut();
        let end = std::mem::replace(&mut goals.alternative_scope_end, binders_end);
        (
            std::mem::replace(&mut goals.alternative_binders, binders),
            end,
        )
    };
    // An arm of the statement's tree is checked against the statement, with
    // the arm's patterns put in (`Ctx::statement`).
    let saved_statement = cx.statement.clone();
    let statement_arms = std::mem::replace(&mut cx.statement_arms, false);
    if statement_arms && let Some(s) = &saved_statement {
        cx.statement = Some(Rc::new(s.at(rhs.span())));
    }
    Ok(Box::new(OpenLeaf {
        alternative_spans,
        mark,
        saved_names,
        saved_order,
        text_lets,
        shown_arm,
        shown_alternative,
        saved_alternative,
        saved_binders,
        saved_statement,
        statement_arms,
        began: known_arms::began(cx),
    }))
}

/// [`check_leaf_in`]'s putting back of what [`enter_leaf`] changed, and
/// the arm's notes on its error.
#[inline(never)]
fn leave_leaf(
    cx: &mut Ctx,
    tree: &Tree,
    open: Box<OpenLeaf>,
    result: Result<Term>,
) -> Result<Term> {
    let Tree::Leaf {
        aliases,
        rhs: Some(rhs),
        alternatives,
        cases,
        ..
    } = tree
    else {
        unreachable!("a leaf with a right-hand side")
    };
    let OpenLeaf {
        alternative_spans,
        mark,
        saved_names,
        saved_order,
        text_lets,
        shown_arm,
        shown_alternative,
        saved_alternative,
        saved_binders,
        saved_statement,
        statement_arms,
        began: _,
    } = *open;
    cx.statement = saved_statement;
    cx.statement_arms = statement_arms;
    let result = result.map_err(|e| {
        let had_note = e.notes.len();
        let mut e = arm_display::in_case(cx, e);
        // The case note can't say which alternative of an or-pattern the
        // error is in, so the alternatives that chose this leaf are marked.
        if e.notes.len() > had_note {
            for span in &alternative_spans {
                e = e.with_label(*span, "the error is in the case this alternative matches");
            }
        }
        if let Some(shown) = &shown_alternative {
            e = in_alternative(cx, e, shown, alternatives, aliases, rhs.span(), *cases);
        }
        e
    });
    cx.e.goals.borrow_mut().alternative = saved_alternative;
    {
        let mut goals = cx.e.goals.borrow_mut();
        (goals.alternative_binders, goals.alternative_scope_end) = saved_binders;
    }
    arm_display::leave_arm(cx, shown_arm);
    cx.reset(mark);
    cx.set_shown_names(saved_names);
    cx.order = saved_order;
    if let Ok(body) = &result
        && text_lets.is_empty()
    {
        probe::record_arm(cx, rhs, body);
    }
    result.map(|body| around_lets(text_lets, body))
}

/// [`check_leaf_in`]'s note of an arm written in the source, for
/// `deletable`. Out of line, as is [`note_arm_step`], so that the frame
/// nested arms stand on doesn't hold them (SW-6782).
#[inline(never)]
fn note_written_arm(
    cx: &mut Ctx,
    aliases: &[(&str, usize)],
    span: Span,
    goal: &Value,
    alternatives: bool,
    later: &[Span],
) -> Result<()> {
    // The false fact in scope behind a mistake makes every arm impossible, and
    // the look at each has steps of its own, which the limit of the last check
    // doesn't count (`both_branches`).
    if cx.e.decl.both_branches.looking() {
        families::note_arm_case(cx, span, alternatives, None, later);
        return Ok(());
    }
    let bound: Vec<usize> = aliases.iter().map(|&(_, level)| level).collect();
    let why = undo::for_a_hint(cx, |cx| {
        Ok(match impossible_reason(cx, &bound)? {
            Some(why) if fills_in(cx, goal)? => Some(why),
            _ => None,
        })
    })?
    .flatten();
    families::note_arm_case(cx, span, alternatives, why, later);
    Ok(())
}

/// [`check_leaf_in`]'s step note for an arm, for the goals view.
#[inline(never)]
fn note_arm_step(cx: &mut Ctx, head: Span, goal: &Value, aliases: &[(&str, usize)]) {
    cx.e.note_step(
        cx,
        goals::StepNote {
            form: goals::StepForm::Arm,
            head,
            index: None,
            before: None,
            after: goal.clone(),
            after_term: None,
            adds: aliases.iter().map(|(_, level)| *level).collect(),
            rule: None,
            parts: Vec::new(),
            target: None,
            extra: Vec::new(),
        },
    );
}

/// The or-pattern alternatives that chose a leaf, as written, with an
/// or-pattern nested in an alternative shown as the alternative chosen
/// there: `` `Inl (Inr same)` ``, or `` `OrOr` and `Inr same` `` for one in
/// each of two columns.
fn shown_alternatives(alternatives: &[Pat]) -> String {
    let within = |inner: Span, outer: Span| {
        inner != outer && outer.start <= inner.start && inner.end <= outer.end
    };
    let shown: Vec<String> = (alternatives.iter().enumerate())
        .filter(|(i, p)| {
            !alternatives[..*i]
                .iter()
                .any(|o| within(p.span(), o.span()))
        })
        .map(|(_, p)| format!("`{}`", chosen_in(p, alternatives).shown()))
        .collect();
    match shown.as_slice() {
        [rest @ .., last] if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => shown.concat(),
    }
}

/// `pattern` with each or-pattern in it that one of `chosen` is an
/// alternative of replaced by that alternative.
fn chosen_in(pattern: &Pattern, chosen: &[Pat]) -> Pattern {
    let one = |p: &Pattern| Box::new(chosen_in(p, chosen));
    let fields = |fields: &[(ast::Name, Pattern)]| -> Vec<(ast::Name, Pattern)> {
        (fields.iter())
            .map(|(x, p)| (x.clone(), chosen_in(p, chosen)))
            .collect()
    };
    match pattern {
        Pattern::Or(alternatives, _) => {
            match (alternatives.iter()).find(|a| chosen.iter().any(|c| c.span() == a.span())) {
                Some(a) => chosen_in(a, chosen),
                None => pattern.clone(),
            }
        }
        Pattern::Ctor(name, args, span) => Pattern::Ctor(
            name.clone(),
            args.iter().map(|p| chosen_in(p, chosen)).collect(),
            *span,
        ),
        Pattern::Tuple(a, b, span) => Pattern::Tuple(one(a), one(b), *span),
        Pattern::Cons(a, b, span) => Pattern::Cons(one(a), one(b), *span),
        Pattern::Named(x, p, span) => Pattern::Named(x.clone(), one(p), *span),
        Pattern::Record {
            after,
            fields: f,
            rest,
            span,
        } => Pattern::Record {
            after: after.clone(),
            fields: fields(f),
            rest: *rest,
            span: *span,
        },
        Pattern::CtorFields {
            ctor,
            fields: f,
            rest,
            span,
            ..
        } => Pattern::ctor_fields(ctor.clone(), fields(f), *rest, *span),
        Pattern::Prefix {
            text,
            text_span,
            rest,
            span,
            ..
        } => Pattern::prefix(text.clone(), *text_span, chosen_in(rest, chosen), *span),
        _ => pattern.clone(),
    }
}

/// `error`, from the body of an arm with or-pattern alternatives, with a
/// note naming the alternatives that chose the leaf and the types the
/// names they bind have there: the body is checked once per alternative,
/// and a name may have a different type in each (D3694). The innermost
/// arm's note is kept.
fn in_alternative(
    cx: &Ctx,
    mut error: Diagnostic,
    shown: &str,
    alternatives: &[Pat],
    aliases: &[(&str, usize)],
    arm: Span,
    cases: usize,
) -> Diagnostic {
    if error.code == goals::UNFINISHED
        || crate::undo::fatal(&error)
        || error
            .detail
            .as_ref()
            .is_some_and(|d| d.alternative.is_some())
    {
        return error;
    }
    let mut names: Vec<&str> = Vec::new();
    for alternative in alternatives {
        for name in written_names(std::slice::from_ref(&**alternative)) {
            if !names.contains(&name) {
                names.push(name);
            }
        }
    }
    let typed: Vec<String> = (names.iter())
        .filter_map(|name| {
            let &(_, level) = aliases.iter().rev().find(|(x, _)| x == name)?;
            let ty = cx.types.get(level)?;
            Some(format!("`{name}: {}`", cx.show(ty)))
        })
        .collect();
    let plural = if shown.contains("` and `") { "s" } else { "" };
    let mut note = format!("this error is in the alternative{plural} {shown}");
    if !typed.is_empty() {
        note.push_str(&format!(", where {}", typed.join(" and ")));
    }
    error.add_note(note.clone());
    error.detail_mut().alternative = Some(stitchwort_syntax::AlternativeError {
        arm,
        shown: vec![shown.to_string()],
        cases,
        note,
    });
    error
}

/// `error` with `again`, the same error in another alternative of the same
/// arm, folded in: its note names both, or says the error is in every one.
/// False, leaving `error` as it was, if `again` says something else (its
/// code, message or main label differ) or isn't from another alternative of
/// the same arm.
fn same_in_another_alternative(error: &mut Diagnostic, again: &Diagnostic) -> bool {
    if error.code != again.code
        || error.message != again.message
        || error.labels.first() != again.labels.first()
    {
        return false;
    }
    let (Some(first), Some(other)) = (
        error.detail.as_mut().and_then(|d| d.alternative.as_mut()),
        again.detail.as_ref().and_then(|d| d.alternative.as_ref()),
    ) else {
        return false;
    };
    if first.arm != other.arm {
        return false;
    }
    for shown in &other.shown {
        if !first.shown.contains(shown) {
            first.shown.push(shown.clone());
        }
    }
    let note = match first.shown.as_slice() {
        all if all.len() == first.cases => {
            format!("this error is in each of the {} alternatives", all.len())
        }
        [rest @ .., last] if !rest.is_empty() => format!(
            "this error is in the alternatives {} and {last}",
            rest.join(", ")
        ),
        _ => return true,
    };
    let old = std::mem::replace(&mut first.note, note.clone());
    if let Some(n) = error.notes.iter_mut().find(|n| **n == old) {
        *n = note;
    }
    true
}

/// Binds each name of a leaf's [`Row::texts`] to the text of the characters
/// at its level, `let rest := MkText r`, returning the `let`s for
/// [`around_lets`] to put around the arm's term. The runtimes build that
/// text from the list, O(its length); once a `Text` can be a slice of
/// another (fast Text, SW-3337), this is where `rest` becomes a slice of
/// the text matched, in the runtimes alone (text-patterns.md §4.6).
fn bind_text_rests(cx: &mut Ctx, texts: &[(&str, usize)]) -> Result<Vec<(Name, Term, Term)>> {
    let mut lets = Vec::new();
    if texts.is_empty() {
        return Ok(lets);
    }
    let (text, mk_text) = check::builtin_ctor(cx, Builtin::MkText)?;
    let ty = Value::Data(text, Vec::new().into());
    for &(x, level) in texts {
        let ty_term = cx.quote_internal(&ty)?;
        let value = Term::ctor(text, mk_text, vec![Term::Var(cx.level() - 1 - level)]);
        let shown: Name = x.into();
        cx.define(
            Some(x),
            shown.clone(),
            ty.clone(),
            ty_term.clone(),
            value.clone(),
        )?;
        lets.push((shown, ty_term, value));
    }
    Ok(lets)
}

/// `body` inside the `let`s [`bind_text_rests`] made, the first outermost.
fn around_lets(lets: Vec<(Name, Term, Term)>, body: Term) -> Term {
    (lets.into_iter().rev()).fold(body, |body, (x, ty, value)| Term::let_(x, ty, value, body))
}

/// Where a leaf is, in the leaf log's path, when it is a guard's: before and
/// after the condition holds. Outside the range of constructor indices.
pub(crate) const GUARD_THEN: u32 = u32::MAX;
pub(crate) const GUARD_ELSE: u32 = u32::MAX - 1;

/// The tree below a guard, which has no `case`: a leaf is under the
/// guard's `if`, so a `match` that is its whole right side is lifted.
fn check_flat(cx: &mut Ctx, tree: &Tree, goal: &Value) -> Result<Term> {
    match tree {
        Tree::Leaf { .. } => check_leaf(cx, tree, goal, true),
        Tree::Missing { columns, span, arm } => {
            if let Some(term) = impossible_case(cx, columns, goal)? {
                // A guard's `else` can't hold a `case`, which an empty
                // type's proof is: it goes in a helper of its own.
                if matches!(term, Term::Case(..)) && cx.e.decl.errors_only.get() == 0 {
                    return lift::draft(cx, cx.level(), Vec::new(), term, goal, *span);
                }
                return Ok(term);
            }
            let mut d = arm.diagnostic(*span);
            if let Some(guard) = &arm.guard {
                d = guard
                    .label(d)
                    .with_note(missing::GuardAt::note(std::slice::from_ref(guard)));
            }
            Err(d)
        }
        _ => check_tree(cx, tree, goal),
    }
}

/// A proof of `goal` where no arm covers the case: the term an absurd arm
/// `()` would give (`check_tree`'s `Tree::Absurd`), when a variable in
/// scope has a type with no values once the splits above the case have
/// refined it (D3534). Indexed families are tried first on the case's
/// `columns`, so a case they rule out keeps its term; then each column and
/// each other variable in scope, from the outermost, is tried as an
/// equation of two different constructors (`h: False = True` once
/// `beats Rock Rock` computes) or a data type with no constructors; last,
/// the other variables as indexed families (`i: Fin 0` once `n` is `0`).
fn impossible_case(cx: &mut Ctx, columns: &[usize], goal: &Value) -> Result<Option<Term>> {
    for &level in columns {
        if let Some(term) = families::empty_case(cx, level, None)? {
            return Ok(Some(term));
        }
    }
    let others = (0..cx.level()).filter(|level| !columns.contains(level));
    for level in columns.iter().copied().chain(others) {
        if let Some(term) = cases::refute_equation(cx, level, goal)? {
            return Ok(Some(term));
        }
        if let Some(term) = empty_data_case(cx, level)? {
            return Ok(Some(term));
        }
    }
    for level in (0..cx.level()).filter(|level| !columns.contains(level)) {
        if let Some(term) = families::empty_case(cx, level, None)? {
            return Ok(Some(term));
        }
    }
    Ok(None)
}

/// Whether the checker would fill in the case being checked if its arm
/// were deleted ([`impossible_case`]), which `W-UNREACHABLE` promises:
/// building that proof can still fail where the arm's own proof doesn't (a
/// hypothesis too large to show). Nothing it does is kept.
fn fills_in(cx: &mut Ctx, goal: &Value) -> Result<bool> {
    let snapshot = undo::Snapshot::take(cx);
    let result = impossible_case(cx, &[], goal);
    snapshot.restore(cx);
    match result {
        Ok(term) => Ok(term.is_some()),
        Err(e) if undo::recoverable(cx, &e) => {
            undo::recovered(cx);
            Ok(false)
        }
        Err(e) if undo::fatal(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

/// What a compiled `match` was compiled from, so that [`deletable`] can
/// compile it again without some of its arms: `compile_top`'s inputs, and
/// the level and goal its tree is checked at.
struct Recheck<'r, 'a> {
    rows: &'r [Row<'a>],
    columns: &'r [usize],
    types: &'r [Option<Value>],
    skip: usize,
    span: Span,
    start: usize,
    goal: &'r Value,
}

/// Whether the `match` would still check with the arms or or-pattern
/// alternatives at `deleted` taken out of its source, as far as its cases
/// go: it's compiled again, as the source without them would be, and each
/// case no arm covers must be one the checker fills in. The other arms'
/// bodies aren't checked again: none of them takes a case it didn't have
/// (`Tree::Leaf::later`). Nothing it does is kept; `W-UNREACHABLE`
/// promises what it says (SW-3008).
fn deletable(cx: &mut Ctx, recheck: &Recheck, deleted: &[Span]) -> Result<bool> {
    let rows: Vec<Row> = (recheck.rows.iter())
        .filter(|row| !deleted.contains(&row.span))
        .filter_map(|row| {
            let pats = (row.pats.iter())
                .map(|p| without_alternatives(p, deleted).map(Cow::Owned))
                .collect::<Option<Vec<_>>>()?;
            Some(Row {
                pats,
                ..row.clone()
            })
        })
        .collect();
    if rows.is_empty() {
        // A `match` needs an arm.
        return Ok(false);
    }
    let snapshot = undo::Snapshot::take(cx);
    let reach = cx.e.decl.arm_reach.take();
    let decl = &cx.e.decl;
    decl.coverage_only.set(decl.coverage_only.get() + 1);
    decl.errors_only.set(decl.errors_only.get() + 1);
    let result = undo::for_a_hint(cx, |cx| {
        let checked = (cx.e.compile_top(
            cx,
            &rows,
            recheck.columns,
            recheck.types,
            recheck.skip,
            recheck.span,
        ))
        .and_then(|tree| check_tree_from(cx, recheck.start, &tree, recheck.goal));
        snapshot.restore(cx);
        checked.map(drop)
    });
    let decl = &cx.e.decl;
    decl.coverage_only.set(decl.coverage_only.get() - 1);
    decl.errors_only.set(decl.errors_only.get() - 1);
    cx.e.decl.arm_reach.replace(reach);
    match result {
        Ok(checked) => Ok(checked.is_some()),
        Err(e) if undo::fatal(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

/// `pattern` without its or-pattern alternatives at `deleted`, at any
/// depth: `None` if an or-pattern loses them all, so nothing matches.
fn without_alternatives(pattern: &Pattern, deleted: &[Span]) -> Option<Pattern> {
    let all = |ps: &[Pattern]| -> Option<Vec<Pattern>> {
        ps.iter()
            .map(|p| without_alternatives(p, deleted))
            .collect()
    };
    let one = |p: &Pattern| without_alternatives(p, deleted).map(Box::new);
    let fields = |fs: &[(ast::Name, Pattern)]| -> Option<Vec<(ast::Name, Pattern)>> {
        (fs.iter())
            .map(|(x, p)| Some((x.clone(), without_alternatives(p, deleted)?)))
            .collect()
    };
    Some(match pattern {
        Pattern::Or(alternatives, span) => {
            let kept: Vec<Pattern> = (alternatives.iter())
                .filter(|p| !deleted.contains(&p.span()))
                .map(|p| without_alternatives(p, deleted))
                .collect::<Option<_>>()?;
            match kept.len() {
                0 => return None,
                _ => Pattern::Or(kept, *span),
            }
        }
        Pattern::Ctor(c, args, span) => Pattern::Ctor(c.clone(), all(args)?, *span),
        Pattern::Tuple(p, q, span) => Pattern::Tuple(one(p)?, one(q)?, *span),
        Pattern::Cons(p, q, span) => Pattern::Cons(one(p)?, one(q)?, *span),
        Pattern::Named(x, p, span) => Pattern::Named(x.clone(), one(p)?, *span),
        Pattern::Record {
            after,
            fields: fs,
            rest,
            span,
        } => Pattern::Record {
            after: after.clone(),
            fields: fields(fs)?,
            rest: *rest,
            span: *span,
        },
        Pattern::CtorFields {
            ctor,
            fields: fs,
            rest,
            span,
            ..
        } => Pattern::ctor_fields(ctor.clone(), fields(fs)?, *rest, *span),
        other => other.clone(),
    })
}

/// Why the case an arm's body is checked in can't happen, for its warning
/// (`W-UNREACHABLE`): a variable in scope whose type is an equation of
/// different constructors, an empty data type or an indexed family with no
/// constructor that fits, in the order [`impossible_case`] tries them. The
/// arm's own pattern variables (`bound`) don't count: `| h => absurd h` is
/// how an arm uses an impossible hypothesis, not a case a hypothesis rules out.
/// Numbers count as their constructors (`Succ k = 0`), as in
/// [`impossible_case`].
fn impossible_reason(cx: &mut Ctx, bound: &[usize]) -> Result<Option<String>> {
    let g = cx.g();
    for level in (0..cx.level()).filter(|level| !bound.contains(level)) {
        // Built only once a reason is found: this runs on every arm, for
        // every variable in scope.
        let name = |cx: &Ctx| match &*cx.names[level] {
            n if n == "_" || n.starts_with('%') || n.ends_with('✝') => "an argument".to_string(),
            n => format!("`{n}`"),
        };
        // Shown only once a reason is found: this runs on every arm.
        let shown = |cx: &mut Ctx| cx.show(&cx.types[level].clone());
        if cases::equates_different_ctors(cx, level)? {
            let shown = shown(cx);
            let computed = match cases::computed_equation(cx, level)? {
                Some(eq) => format!(", that is `{eq}`"),
                None => String::new(),
            };
            return Ok(Some(format!(
                "here {} is `{shown}`{computed}, which can't hold",
                name(cx)
            )));
        }
        let head = match &*stitchwort_core::value::force_ref(&g, &cx.types[level])? {
            Value::Data(d, _) => Some(*d),
            _ => None,
        };
        match head {
            Some(d) if g.data(d).ctors().is_empty() => {
                let shown = shown(cx);
                return Ok(Some(format!(
                    "here {} is {}, which has no values",
                    name(cx),
                    a_type(&shown)
                )));
            }
            Some(d)
                if !g.data(d).indices().is_empty()
                    && families::empty_case(cx, level, None)?.is_some() =>
            {
                let shown = shown(cx);
                return Ok(Some(format!(
                    "here {} is {}, which has no constructor that fits",
                    name(cx),
                    a_type(&shown)
                )));
            }
            _ => {}
        }
    }
    Ok(None)
}

/// `case x of {}` for the variable `x` at `level`, when its type is a data
/// type with no constructors.
fn empty_data_case(cx: &Ctx, level: usize) -> Result<Option<Term>> {
    let g = cx.g();
    Ok(match force(&g, cx.types[level].clone())? {
        Value::Data(d, _) if g.data(d).ctors().is_empty() => {
            Some(Term::Case(cx.level() - 1 - level, d, Vec::new().into()))
        }
        _ => None,
    })
}

/// Whether a case no arm covers may yet be impossible, so that coverage
/// waits for the checker ([`impossible_case`]) rather than reporting it
/// when the arms are compiled: some variable in scope has a type with no
/// values already, a type that mentions a matched variable, which a
/// split may make empty (`h: IsSome o` is `Void` once `o` is `None`), or an
/// indexed family, which may have no constructor that fits. Only
/// asked when a case is missing.
fn may_be_impossible(cx: &Ctx, columns: &[usize]) -> Result<bool> {
    let g = cx.g();
    for level in 0..cx.level() {
        if cases::equates_different_ctors(cx, level)? {
            return Ok(true);
        }
        if let Value::Data(d, _) = force(&g, cx.types[level].clone())?
            && g.data(d).ctors().is_empty()
        {
            return Ok(true);
        }
        if let Value::Data(d, _) = force(&g, cx.types[level].clone())?
            && !g.data(d).indices().is_empty()
        {
            return Ok(true);
        }
        let ty = cx.quote_unfolded(&cx.types[level])?;
        // The variable may be bound before the column: an outer split
        // refines the types of hypotheses bound before the variables it
        // binds (`h: r.flatMap check = Ok ys` becomes `(Ok values).flatMap
        // check = Ok ys`, with `values` bound after `h`; SW-5040).
        if (columns.iter()).any(|&c| c != level && ty.mentions(cx.level() - 1 - c)) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Checks `tree` for its arms' errors only: its term is thrown away.
#[inline(never)]
fn check_for_errors(cx: &mut Ctx, tree: &Tree, goal: &Value) -> Result<Term> {
    let errors_only = &cx.e.decl.errors_only;
    errors_only.set(errors_only.get() + 1);
    let result = check_tree(cx, tree, goal);
    let errors_only = &cx.e.decl.errors_only;
    errors_only.set(errors_only.get() - 1);
    result
}

/// The missing case at the end of a chain of guards, if that is how the
/// tree ends.
fn guard_chain_missing<'t, 'a>(tree: &'t Tree<'a>) -> Option<&'t Tree<'a>> {
    match tree {
        Tree::Guard { otherwise, .. } => match &**otherwise {
            m @ Tree::Missing { .. } => Some(m),
            other => guard_chain_missing(other),
        },
        _ => None,
    }
}

/// `E-INSTANCE-NONE` for the condition a repeated name made: worded about
/// the repeat, since the user wrote no `=` (docs/proposals/equality-patterns.md
/// §2.4). The instance's own notes (functions can't be compared, ask for a
/// type variable's instance) are kept.
fn repeat_without_eq(e: Diagnostic, repeats: &[ast::Repeat]) -> Diagnostic {
    let ty = e
        .message
        .split_once(" instance for ")
        .map_or("its type", |(_, ty)| ty)
        .to_string();
    let first = &repeats[0];
    let one_name = repeats.iter().all(|r| r.first.text == first.first.text);
    let message = if one_name {
        format!(
            "`{}` is written twice in this arm, which compares the two, but {ty} has no `DecEq`",
            first.first.text
        )
    } else {
        let names: Vec<String> = repeats
            .iter()
            .map(|r| format!("`{}`", r.first.text))
            .collect();
        format!(
            "{} are each written twice in this arm, which compares them, but {ty} has no `DecEq`",
            names.join(", ")
        )
    };
    let mut d = Diagnostic::error(e.code, message).with_kind(e.kind);
    for r in repeats
        .iter()
        .take(if one_name { 1 } else { repeats.len() })
    {
        d = d
            .with_label(
                r.later.span,
                format!("compared with the first `{}`", r.first.text),
            )
            .with_label(r.first.span, "first written here");
    }
    for note in e.into_data().notes {
        d = d.with_note(note);
    }
    d.with_note("if these are different values, give the second its own name")
}

/// A guarded arm: `if c then <arm> else <the arms below it>`, checked as an
/// `if` is (docs/proposals/pattern-guards.md §3.3). The condition sees the
/// arm's pattern variables by the names written; the arms below don't.
#[inline(never)]
fn check_guard<'a>(
    cx: &mut Ctx,
    guard: &ast::Guard,
    leaf: &Tree<'a>,
    otherwise: &Tree<'a>,
    goal: &Value,
) -> Result<Term> {
    let Tree::Leaf {
        aliases,
        texts,
        written,
        rhs,
        span,
        ..
    } = leaf
    else {
        unreachable!("a guard's arm is a leaf")
    };
    if !guard.repeats.is_empty() {
        let mut log = cx.e.decl.repeat_arms.borrow_mut();
        if !log.iter().any(|a| a.span == *span) {
            log.push(state::RepeatArm {
                span: *span,
                names: guard.repeats.iter().map(|r| r.first.text.clone()).collect(),
            });
        }
    }
    let scope_start = cx.names_len();
    let mark = cx.mark();
    for (x, level) in aliases {
        cx.alias(x, *level);
    }
    let saved_names = cx.names.clone();
    hide_unnamed_variables(cx);
    let order = written_order(cx, aliases, written);
    let saved_order = std::mem::replace(&mut cx.order, order.clone());
    // The condition sees a prefix's `rest` too, so its `let`s go around the
    // whole `if`, and the arms below, compiled without them, move up.
    let lets_from = cx.level();
    let text_lets = match bind_text_rests(cx, texts) {
        Ok(lets) => lets,
        Err(e) => {
            cx.reset(mark);
            cx.set_shown_names(saved_names);
            cx.order = saved_order;
            return Err(e);
        }
    };
    let mut moved = None;
    for _ in &text_lets {
        moved = Some(moved.as_ref().unwrap_or(otherwise).shifted(lets_from, 1));
    }
    let otherwise = moved.as_ref().unwrap_or(otherwise);
    // `otherwise` is compiled for the context here and the one variable
    // the `if` binds, and both arms against the variables as they are here.
    // A guard that refines a proof's goal (`matching::refined_guard`) binds
    // more before that variable, among them copies of the variables whose
    // types mention its condition, which both arms then see in place of
    // the originals, as a `match`'s arms do.
    let split_at = cx.level();
    let refined = |cx: &Ctx, tree: &Tree<'a>| -> Option<Tree<'a>> {
        // `compile_guard` keeps the arms below a guard to leaves, missing
        // cases and guards, and the guarded arm is a leaf: no split binds
        // fields that the map onto the copies could reorder.
        debug_assert!(is_flat(tree));
        let added = cx
            .level()
            .checked_sub(split_at + 1)
            .expect("a guard's arms are checked with at least the `if`'s one fact bound");
        if added == 0 {
            return None;
        }
        let copies = cx.guard_copies.clone();
        let at = |level: usize| match level {
            l if l >= split_at => l + added,
            l => (copies.iter())
                .find(|&&(original, _)| original == l)
                .map_or(l, |&(_, copy)| copy),
        };
        Some(tree.moved(&at))
    };
    let aliased = scope_start..cx.names_len();
    let entered = std::cell::Cell::new(false);
    let mut then = check::CheckedBranch {
        run: |cx: &mut Ctx, expected: &Value| {
            entered.set(true);
            cx.e.decl.leaf_log.borrow_mut().path.push(GUARD_THEN);
            let moved = refined(cx, leaf);
            let result = check_leaf_in(cx, moved.as_ref().unwrap_or(leaf), expected, true, true);
            cx.e.decl.leaf_log.borrow_mut().path.pop();
            result
        },
        hides_proof: false,
        spans: || leaf.written_arms(),
    };
    // The arms below see none of what this arm named, even where the
    // refinement made the name refer to a copy.
    let mut rest = check::CheckedBranch {
        run: |cx: &mut Ctx, expected: &Value| {
            let names: Vec<_> = cx.names[..lets_from].to_vec();
            cx.set_shown_names_before(lets_from, &saved_names);
            let hidden = cx.suspend_names(aliased.start, aliased.end);
            let moved = refined(cx, otherwise);
            // What the refinement named (copies, by the names that referred
            // to the originals, this arm's among them) is named again from
            // the names outside this arm.
            let renamed = moved.as_ref().map(|_| {
                let made = cx.suspend_names(aliased.start, cx.names_len());
                for &(original, copy) in cx.guard_copies.clone().iter() {
                    cx.rebind(original, copy);
                }
                made
            });
            let order = std::mem::replace(&mut cx.order, saved_order.clone());
            cx.e.decl.leaf_log.borrow_mut().path.push(GUARD_ELSE);
            let tree = moved.as_ref().unwrap_or(otherwise);
            let result = check_flat(cx, tree, expected);
            cx.e.decl.leaf_log.borrow_mut().path.pop();
            cx.order = order;
            if let Some(made) = renamed {
                cx.suspend_names(aliased.start, cx.names_len());
                cx.restore_names(aliased.start, made);
            }
            cx.restore_names(aliased.start, hidden);
            cx.set_shown_names_before(lets_from, &names);
            result
        },
        hides_proof: true,
        spans: || otherwise.written_arms(),
    };
    let mut splits = Vec::new();
    otherwise.split_levels(split_at, &mut splits);
    let outer_splits = std::mem::replace(&mut cx.guard_splits, splits.into());
    let before = both_branches::before(cx, goal);
    let result = check::check_guard_if(
        cx,
        guard.binder.as_ref(),
        &guard.cond,
        &mut then,
        &mut rest,
        goal,
    );
    let result = result
        // The condition failed to elaborate as a pure expression: an operation
        // in it is refused here, where nothing can be sequenced.
        .map_err(|e| {
            if !entered.get() && e.code == "E-INSTANCE-NONE" && !guard.repeats.is_empty() {
                return repeat_without_eq(e, &guard.repeats);
            }
            if entered.get() || e.kind != Kind::Ability {
                return e;
            }
            let refused = error(
                "E-ABILITY",
                guard.span,
                "a condition after a pattern can't perform operations",
            )
            .with_kind(Kind::Ability)
            .with_note("run it before the `match` with `let`, or test it inside the arm");
            // Of a name for what a computation that wasn't run gives: right,
            // it may be, once that is run before the `match`.
            match effects::names_computation(cx, &guard.cond) {
                true => refused.with_told_if_run(),
                false => refused,
            }
        })
        .map_err(|e| {
            // The arm can't be checked if it uses the guard's proof.
            let uses_proof = guard
                .binder
                .as_ref()
                .is_some_and(|h| rhs.is_some_and(|rhs| lint::mentions_variable(rhs, &h.text)));
            let mut no_arm = check::CheckedBranch {
                run: |cx: &mut Ctx, goal: &Value| Ok(cx.fresh_meta_of(goal)),
                hides_proof: false,
                spans: Vec::new,
            };
            let then: &mut dyn check::IfBranch = match uses_proof {
                true => &mut no_arm,
                false => &mut then,
            };
            let arms = [then.spans(), otherwise.written_arms()].concat();
            let check = &mut |cx: &mut Ctx, test: &Expr| {
                check::check_guard_if(cx, None, test, &mut *then, &mut rest, goal)
            };
            both_branches::behind_test(cx, e, before, guard.span, arms, goal, check)
        });
    cx.guard_splits = outer_splits;
    cx.reset(mark);
    cx.set_shown_names(saved_names);
    cx.order = saved_order;
    result.map(|body| around_lets(text_lets, body))
}

/// A split on `x` by the constructors of proposition `d` where `x`'s type
/// `ty` is a test fact: the split on what its test reads as
/// (docs/proposals/bool-as-proposition.md §6.1), or `None` where `ty`
/// isn't a test fact. The reading is bound to a new variable after the
/// context, which the split then matches: a `case` is only on a variable,
/// and only at the top of a definition, so the split is a helper of its
/// own, lifted as a `match` is, called with `Iff.forward (r args) x`.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn read_case(
    cx: &mut Ctx,
    x: usize,
    d: DataId,
    depth: usize,
    branches: &[(Vec<Option<Name>>, Tree)],
    span: Span,
    pattern: Span,
    tuple: bool,
    ty: &Value,
    goal: &Value,
) -> Result<Option<Term>> {
    if !(tuple || reading::readable_data(cx, d)) || cx.level() != depth {
        return Ok(None);
    }
    let ty = reading::variable_as_written(cx, x, ty)?;
    let Some((test, polarity)) = reading::test_fact(cx, &ty)? else {
        return Ok(None);
    };
    // A tuple pattern takes apart a reading that is `∧` or `∃`.
    let mut d = d;
    let found = match reading::read_through(cx, &test, polarity)? {
        reading::Read::Found(found) if matches!(force(&cx.g(), found.prop.clone())?, Value::Data(d2, _) if d2 == d) => {
            found
        }
        reading::Read::Found(found)
            if tuple && let Some(d2) = proof_data(cx, &force(&cx.g(), found.prop.clone())?) =>
        {
            d = d2;
            found
        }
        // A tuple pattern can't be a pair here either: say what the fact
        // reads as, as `Both` or `Witness` written out does.
        read if tuple => {
            return Err(reading::no_reading(
                cx,
                pattern,
                &test,
                polarity,
                "taken apart with a tuple pattern",
                &read,
                None,
            )
            .with_note(
                "a tuple pattern takes apart a proof of `∧` or `∃`, and this test fact's \
                 reading isn't one",
            ));
        }
        read => {
            let how = format!("taken apart with {}", reading::constructors_shown(cx, d));
            return Err(reading::no_reading(
                cx,
                pattern,
                &test,
                polarity,
                &how,
                &read,
                Some((d, "this pattern matches")),
            ));
        }
    };
    let read = found.forward(cx, Term::Var(depth - 1 - x))?;
    // The fields the split binds come one variable later than the tree was
    // compiled for.
    let split = Tree::Case {
        level: depth,
        data: d,
        tuple: false,
        depth: depth + 1,
        branches: branches
            .iter()
            .map(|(names, t)| (names.clone(), t.shifted(depth, 1)))
            .collect(),
        span,
        pattern,
    };
    let mark = cx.mark();
    cx.bind_hidden("read".into(), found.prop.clone());
    let body = check_tree(cx, &split, goal)
        .and_then(|body| lift::draft(cx, depth, vec![read], body, goal, span));
    cx.reset(mark);
    Ok(Some(body?))
}

/// `∧` or `∃`, if `ty` (forced) is one of them: what a tuple takes apart
/// there instead of a pair.
fn proof_data(cx: &Ctx, ty: &Value) -> Option<DataId> {
    let registry = cx.g().env.registry();
    match ty {
        Value::Data(d, _)
            if registry.is_data(Builtin::And, *d) || registry.is_data(Builtin::Exists, *d) =>
        {
            Some(*d)
        }
        _ => None,
    }
}

/// Whether `ty` (forced), the type of what the pattern or lambda at `at` takes,
/// is an unknown whose own type is `Prop`. One that pruning made is only taken
/// for that in the last check of the body, and `at` noted before
/// ([`last_check`]).
pub(crate) fn prop_unknown(cx: &Ctx, ty: &Value, at: Span) -> bool {
    let Value::Neutral(Head::Meta(m), spine) = ty else {
        return false;
    };
    let g = cx.g();
    matches!(
        cx.metas().meta_type(*m),
        Some((t, arity)) if arity == spine.len()
            && matches!(force(&g, t.clone()), Ok(Value::Sort(Sort::Prop)))
    ) || (cx.metas().pruned_proposition(*m) == Some(spine.len())
        && cx.e.decl.last_check.takes_pruned(at))
}

fn check_tree(cx: &mut Ctx, tree: &Tree, goal: &Value) -> Result<Term> {
    cx.g().machine.budget.nesting(check::PASS)?;
    // Every form is checked out of line, so that the frame each level of a
    // nested match stands on holds the locals of its own form only: the
    // playground's stack is small (WebKit's 192 KiB guard, SW-6776).
    match tree {
        Tree::Leaf { .. } => check_leaf(cx, tree, goal, false),
        Tree::FinNumbers { numbers, at } => check_fin_numbers(cx, numbers, *at, goal),
        Tree::Guard {
            guard,
            leaf,
            otherwise,
        } => check_guard(cx, guard, leaf, otherwise, goal),
        Tree::Missing { columns, span, arm } => check_missing(cx, columns, *span, arm, goal),
        Tree::Absurd { level, span } => check_absurd(cx, *level, *span, goal),
        Tree::Case { .. } => check_case_tree(cx, tree, goal),
        Tree::NumCase { .. } => check_num_case_tree(cx, tree, goal),
    }
}

#[inline(never)]
fn check_fin_numbers<'a>(
    cx: &mut Ctx,
    numbers: &Rc<FinNumbers<'a>>,
    at: usize,
    goal: &Value,
) -> Result<Term> {
    check_tree(cx, &numbers.case(at)?, goal)
}

#[inline(never)]
fn check_missing(
    cx: &mut Ctx,
    columns: &[usize],
    span: Span,
    arm: &missing::Arm,
    goal: &Value,
) -> Result<Term> {
    match impossible_case(cx, columns, goal)? {
        Some(term) => Ok(term),
        None => Err(arm.diagnostic(span)),
    }
}

/// A `()` arm: the case it covers has no values.
#[inline(never)]
fn check_absurd(cx: &mut Ctx, level: usize, span: Span, goal: &Value) -> Result<Term> {
    // An indexed family whose every constructor conflicts here is empty
    // too (docs/proposals/indexed-families.md §7.3).
    if let Some(term) = families::empty_case(cx, level, Some(span))? {
        return Ok(Term::Loc(span, Rc::new(term)));
    }
    // An equation of two different constructors has no proofs, nor has one of
    // two different literals, which may differ only deep inside.
    if let Some(term) = cases::refute_equation(cx, level, goal)? {
        return Ok(Term::Loc(span, Rc::new(term)));
    }
    if let Some(term) = literal_facts::refute(cx, level, goal)? {
        return Ok(Term::Loc(span, Rc::new(term)));
    }
    if let Some(term) = empty_data_case(cx, level)? {
        return Ok(Term::Loc(span, Rc::new(term)));
    }
    Err(not_empty::refused(cx, level, span, goal)?)
}

/// A tuple pattern at a proposition not yet worked out (`ty`).
#[cold]
#[inline(never)]
fn tuple_at_unknown_prop(cx: &Ctx, pattern: Span, ty: &Value) -> Diagnostic {
    error(
        "E-CANNOT-INFER",
        pattern,
        "can't tell which proof this tuple takes apart",
    )
    .with_kind(Kind::CannotInfer)
    .with_note(format!(
        "it was read as a pair because nothing said what it proves when it was \
         checked, but its type is a proposition not yet worked out (`{}`): give \
         the parameter's type",
        cx.show(ty)
    ))
}

/// A tuple pattern on a proof of `∃` where data is produced.
#[cold]
#[inline(never)]
fn tuple_on_exists(pattern: Span) -> Diagnostic {
    error(
        "E-PROP-ELIM",
        pattern,
        "can't match on a proof of `Exists` to produce data",
    )
    .with_note(
        "`Exists` is a proposition, so its proofs are erased at runtime. Matching on \
         one can only produce data when the proposition has at most one constructor \
         and every field is itself a proof. A tuple pattern is `Witness` written \
         shorter (`(n, p)` is `Witness n p`), so it isn't a way out",
    )
}

/// Patterns of data type `d` matching an argument of type `other`.
#[cold]
#[inline(never)]
fn case_mismatch(cx: &Ctx, d: DataId, span: Span, tuple: bool, other: &Value) -> Diagnostic {
    let g = cx.g();
    let data = g.data(d);
    let mut e = error(
        "E-TYPE-MISMATCH",
        span,
        format!(
            "these patterns match {} `{}`, but the argument has type `{}`",
            article(data.name()),
            data.name(),
            cx.show(other)
        ),
    );
    if let Some(note) = quot::match_note(other) {
        e = e.with_note(note);
    }
    if Some(d) == g.env.registry().loaded_data(Builtin::UnitType) {
        e = e.with_note(
            "`()` in an arm with `=>` is the unit value; for a case that can't \
                 happen, write the arm with `()` and no `=>`",
        );
    }
    if tuple && Some(d) == g.env.registry().loaded_data(Builtin::Pair) {
        let note =
            match crate::check::tuple_target_note(cx, other, crate::check::TupleNote::Pattern) {
                Some(tail) => format!(
                    "a tuple pattern opens a pair, a proof of `∧` or a proof of \
                     `∃`; {tail}"
                ),
                // Not a data type at all: any part after the first
                // has no part of it to meet.
                None => "a tuple pattern opens a pair, a proof of `∧` or a proof of \
                         `∃`; with more parts than the proof has, the last ones meet \
                         a part that is none of these"
                    .to_string(),
            };
        e = e.with_note(note);
    }
    e
}

/// A split by constructors ([`Tree::Case`]).
///
/// Every branch's check, and so every `match` nested in an arm, stands on
/// this frame: what comes before the branches is in [`case_tree_start`],
/// and each branch is opened and closed out of line (SW-6809).
#[inline(never)]
fn check_case_tree(cx: &mut Ctx, tree: &Tree, goal: &Value) -> Result<Term> {
    let Tree::Case {
        level: x,
        branches,
        span,
        ..
    } = tree
    else {
        unreachable!("a case")
    };
    let split = match case_tree_start(cx, tree, goal)? {
        CaseStart::Done(term) => return Ok(term),
        CaseStart::Split(split) => split,
    };
    let mut checked = Box::<CheckedBranches>::default();
    for (c, (_, subtree)) in branches.iter().enumerate() {
        let Some(entry) = enter_branch(cx, *x, branches, &split, c)? else {
            break;
        };
        let result = match subtree {
            Tree::Missing { .. } | Tree::Guard { .. } => {
                check_branch_missing(cx, subtree, &entry.goal)
            }
            _ => check_tree(cx, subtree, &entry.goal),
        };
        if let Err(stop) = leave_branch(cx, entry, result, &mut checked) {
            return Err(branches_after_stop(cx, *x, branches, &split, c + 1, stop));
        }
        if others_unread(cx, &checked.failed) {
            break;
        }
    }
    branches_checked(cx, *x, *span, split.d, checked)
}

/// `stop`, which ended [`check_case_tree`] at the branch before `next`, with
/// the errors of the branches from there on ([`arms_after_stop`]).
#[cold]
#[inline(never)]
fn branches_after_stop(
    cx: &mut Ctx,
    x: usize,
    branches: &[(Vec<Option<Name>>, Tree)],
    split: &CaseSplit,
    next: usize,
    stop: Diagnostic,
) -> Diagnostic {
    arms_after_stop::looked_at(cx, stop, next..branches.len(), &mut |cx, c| {
        let Some(entry) = enter_branch(cx, x, branches, split, c)? else {
            return Ok(());
        };
        let subtree = &branches[c].1;
        let result = match subtree {
            Tree::Missing { .. } | Tree::Guard { .. } => {
                check_branch_missing(cx, subtree, &entry.goal)
            }
            _ => check_tree(cx, subtree, &entry.goal),
        };
        let mut checked = CheckedBranches::default();
        leave_branch(cx, entry, result, &mut checked)?;
        checked.failed.pop().map_or(Ok(()), Err)
    })
}

/// The branches [`check_case_tree`] has checked so far, boxed, as the next
/// one's check stands on its frame.
#[derive(Default)]
struct CheckedBranches {
    out: Vec<Branch>,
    failed: Vec<Diagnostic>,
    /// Whether the first to fail does so in a body's second attempt too
    /// ([`Restating::note`]), and whether something was noted before them all
    /// that may be another there.
    fails_in_both: bool,
    before: Option<bool>,
}

/// [`check_case_tree`]'s term, once every branch is checked.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn branches_checked(
    cx: &Ctx,
    x: usize,
    span: Span,
    d: DataId,
    checked: Box<CheckedBranches>,
) -> Result<Term> {
    let CheckedBranches {
        out,
        failed,
        fails_in_both,
        before,
    } = *checked;
    if fails_in_both && let Some(before) = before {
        cx.e.decl.proposition_differs.set(before);
    }
    report_failed_branches(cx, failed)?;
    Ok(Term::Loc(
        span,
        Rc::new(Term::Case(cx.level() - 1 - x, d, out.into())),
    ))
}

/// What [`case_tree_start`] found.
enum CaseStart {
    /// The split's whole term: read another way, or a split of an indexed
    /// family.
    Done(Term),
    /// The branches to check, one a constructor.
    Split(Box<CaseSplit>),
}

/// A [`Tree::Case`] split whose branches [`check_case_tree`] checks.
struct CaseSplit {
    /// The type split, which a tuple pattern may have switched.
    d: DataId,
    params: stitchwort_core::value::DataArgs,
    goal: Value,
    split_start: (Option<Rc<arm_display::Split>>, Rc<arm_display::Root>),
}

/// [`check_case_tree`]'s start: the matched variable's type worked out and
/// checked against the patterns, and the goal read back for the branches.
#[inline(never)]
fn case_tree_start(cx: &mut Ctx, tree: &Tree, goal: &Value) -> Result<CaseStart> {
    match tree {
        Tree::Case {
            level: x,
            data: d,
            branches,
            span,
            pattern,
            depth,
            tuple,
        } => {
            let g = cx.g();
            let mut ty = force(&g, cx.types[*x].clone())?;
            // A tuple split as a pair before its column's type was known
            // takes apart the proof that type turns out to be.
            let switched = match &ty {
                _ if !*tuple => None,
                Value::Data(d2, _) if d2 == d => None,
                other => proof_data(cx, other),
            };
            let d = &switched.unwrap_or(*d);
            let data = g.data(*d);
            // At an unknown proposition a pair can't be right: the tuple
            // fails here, and an argument that does is checked again once
            // the later arguments have fixed the unknown.
            if *tuple && prop_unknown(cx, &ty, *pattern) {
                return Err(tuple_at_unknown_prop(cx, *pattern, &ty));
            }
            // A tuple pattern on a proof of `∃` is `Witness` written shorter:
            // taking the witness out as data is `E-PROP-ELIM`, and the note
            // shows the tuple form (docs/proposals/proof-tuples.md §6).
            if *tuple
                && g.env.registry().is_data(Builtin::Exists, *d)
                && matches!(force(&g, goal.clone())?, Value::Data(..) | Value::Eq(..))
                && !crate::rewrite::is_proof_type(cx, goal)?
            {
                return Err(tuple_on_exists(*pattern));
            }
            if let Value::Neutral(Head::Meta(_), _) = ty {
                // A variable of a type not yet known, matched by a
                // constructor: a pattern lambda's parameter checked before
                // the argument that fixes its type, as in `List.map ((a, b)
                // => …) ps` (docs/proposals/syntax-conveniences.md §5.5). Its
                // type is the constructor's, with parameters still unknown.
                let params =
                    crate::check::fresh_telescope(cx, data.params().iter().chain(data.indices()))?;
                let known = Value::Data(*d, params.into());
                if cx.unify(&ty, &known)? {
                    ty = known;
                    if Some(*d) == g.env.registry().data(Builtin::Text)
                        && cx.e.decl.text_spans.borrow().get(pattern) == Some(pattern)
                    {
                        cx.e.decl.text_fallbacks.borrow_mut().push(*pattern);
                        cx.e.decl.text_fixed_vars.borrow_mut().push((*x, *pattern));
                    }
                }
            }
            let params = match ty {
                Value::Data(d2, params) if d2 == *d => params,
                other => {
                    if let Some(term) = read_case(
                        cx, *x, *d, *depth, branches, *span, *pattern, *tuple, &other, goal,
                    )? {
                        return Ok(CaseStart::Done(term));
                    }
                    let mut e = case_mismatch(cx, *d, *span, *tuple, &other);
                    // An arm's constructor whose name the type matched has too.
                    if let Value::Data(meant, _) = &other
                        && let Some(k) = (g.data(*meant).ctors().iter()).position(|c| {
                            (data.ctors().iter().zip(branches)).any(|(own, (_, arm))| {
                                own.name == c.name && !matches!(arm, Tree::Missing { .. })
                            })
                        })
                    {
                        e = cx.e.with_hides_note(e, *d, (*meant, k));
                    }
                    let e = matching::note_of_failed(cx.e, &other, e);
                    return Err(effects::marked_unrun(cx, &other, e));
                }
            };
            effects::unpin_goal(cx, goal, *x)?;
            check::unpin_parameter_types(cx, *x)?;
            if !data.indices().is_empty() {
                // The branches also substitute the variables the type's
                // indices are made of (`k` for `v: Vec a k`).
                let level = cx.level();
                for index in &params[data.params().len()..] {
                    let index = cx.quote_folded(index)?;
                    for free in matching::free_levels(&index, level) {
                        check::unpin_parameter_types(cx, free)?;
                    }
                }
                let term = families::check_case(cx, *x, *d, &params, branches, goal, *span)?;
                return Ok(CaseStart::Done(Term::Loc(*span, Rc::new(term))));
            }
            let split_goal = branch_goal(cx, goal)?;
            let split_start = arm_display::root_of(cx, goal);
            Ok(CaseStart::Split(Box::new(CaseSplit {
                d: *d,
                params,
                goal: split_goal,
                split_start,
            })))
        }
        _ => unreachable!("a case"),
    }
}

/// A split's goal, read back once and evaluated once, for every branch to
/// substitute the matched variable in. A call the read-back leaves in it that
/// one branch computes is then there for the next, as long as no solved
/// unknown has been taken back since. It is computed again where the goal is
/// under a binder, which makes a new call each time it is applied, and after
/// such a rollback, which drops the unfoldings kept so far.
fn branch_goal(cx: &Ctx, goal: &Value) -> Result<Value> {
    let term = cx.quote_folded(goal)?;
    Ok(eval(&cx.g(), &cx.env, &term)?)
}

/// A branch [`enter_branch`] opened, for [`leave_branch`] to close: what
/// the branch's check runs under, boxed so the frame nested splits stand on
/// holds only a pointer (SW-6809).
struct OpenBranch<'e> {
    names: Vec<Name>,
    mark: check::Mark,
    saved_values: check::Values,
    saved_split: arm_display::SplitGuard<'e>,
    goal: Value,
    restating: Restating,
}

/// What is known, while a branch is checked in a body's first attempt, of
/// whether the attempt with propositions restated would fail too
/// ([`Elaborator::propositions_retried`]). [`state::Decl::proposition_differs`]
/// is of the branch alone meanwhile.
struct Restating {
    /// Whether the branch would have a hypothesis that says something else
    /// ([`check::Ctx::restate`]).
    restated: bool,
    /// Where the branch is a proof, of a named proposition's `match`, and
    /// nothing around it waits for anything, how many helpers were drafted when
    /// it began. What is found of it is then its own: no other branch can
    /// change it, nor be changed by it.
    alone: Option<usize>,
    /// What was noted before the branch, and in those before it.
    differs: bool,
}

impl Restating {
    /// The branch is checked, with `result`.
    ///
    /// A restated one that passes with nothing left open may have another
    /// proof in the second attempt, or none, but what failed elsewhere fails
    /// the same. And if the first branch to fail would be the same in both,
    /// the `match` fails in both with its error, whatever comes of the others.
    /// Only in the first of the two checks ([`further`]): the second reads
    /// the errors of all.
    fn note(self, cx: &Ctx, result: &Result<Term>, checked: &mut CheckedBranches) {
        let decl = &cx.e.decl;
        if decl.settle_propositions.get() {
            decl.proposition_differs.set(self.differs);
            return;
        }
        let passed = || {
            result.is_ok()
                && self.alone == Some(cx.e.attempt.drafts.borrow().len())
                && known_arms::nothing_open(cx)
        };
        let own = decl.proposition_differs.get() || (self.restated && !passed());
        checked.before.get_or_insert(self.differs);
        if let Err(e) = result
            && checked.failed.is_empty()
            && !own
            && self.alone.is_some()
            && decl.further.check() == further::Check::First
            && !undo::fatal(e)
        {
            checked.fails_in_both = true;
        }
        decl.proposition_differs.set(own || self.differs);
    }
}

/// Opens constructor `c`'s branch of a [`Tree::Case`]: binds its fields and
/// substitutes the constructor value for the matched variable in the goal
/// and the context (as the kernel does). Out of line, as is
/// [`leave_branch`], so that the check of the branch's subtree, which
/// [`check_case_tree`] makes between them, doesn't stand on their frames
/// (SW-6809). `None` past the type's last constructor.
#[inline(never)]
fn enter_branch<'e>(
    cx: &mut Ctx<'e>,
    x: usize,
    branches: &[(Vec<Option<Name>>, Tree)],
    split: &CaseSplit,
    c: usize,
) -> Result<Option<Box<OpenBranch<'e>>>> {
    let CaseSplit {
        d,
        params,
        goal: split_goal,
        split_start,
    } = split;
    let g = cx.g();
    let (Some((names, _)), Some(ctor)) = (branches.get(c), g.data(*d).ctors().get(c)) else {
        return Ok(None);
    };
    // A `_` takes the field name of the constructor this split actually
    // uses, which may differ from the one it was compiled against
    // (`fst`/`snd` before a tuple turned out to be `∧`/`∃`).
    let names: Vec<Name> = names
        .iter()
        .zip(&ctor.fields)
        .map(|(name, (field, _))| name.clone().unwrap_or_else(|| field.clone()))
        .collect();
    let mark = cx.mark();
    let base = cx.level();
    // Each field's variable carries its constructor's mark, as the one
    // `bind_hidden` puts in the environment below does: these are the
    // copies that go into the refined goal and context and into the later
    // fields' types (`right: q left`), where a proof field left unmarked
    // was compared with other proofs of its proposition and found
    // different (rule I reads only marks; SW-7702).
    let fields = ctor.field_vars(base);
    let value = Value::Ctor(*d, c, fields.clone().into());
    let refined = cx.refined(x, &value, split_goal)?;
    let goal = refined.goal.clone();
    let saved_values = cx.narrow_refined(refined);
    let restated = cx.restate(x)?;
    let stated = !cx.e.decl.settle_propositions.get() && cx.stated.iter().any(|s| s.matched == x);
    let alone = (stated && known_arms::nothing_open(cx) && matching::proves(cx, &goal))
        .then(|| cx.e.attempt.drafts.borrow().len());
    let mut field_env = params.to_vec();
    for ((_, field_ty), (name, field)) in ctor.fields.iter().zip(names.iter().zip(&fields)) {
        let ty = eval(&g, &field_env, field_ty)?;
        field_env.push(field.clone());
        cx.bind_hidden(name.clone(), ty);
    }
    cx.e.decl.leaf_log.borrow_mut().path.push(c as u32);
    let saved_split = arm_display::enter_split(cx, split_start, x, &value, base);
    // Last, as only a branch that is entered puts it back.
    let restating = Restating {
        restated,
        alone,
        differs: cx.e.decl.proposition_differs.replace(false),
    };
    Ok(Some(Box::new(OpenBranch {
        names,
        mark,
        saved_values,
        saved_split,
        goal,
        restating,
    })))
}

/// A branch no arm covers ([`Tree::Missing`]), or a guard chain, whose
/// check may find the branch empty instead.
#[inline(never)]
fn check_branch_missing(cx: &mut Ctx, subtree: &Tree, goal: &Value) -> Result<Term> {
    match subtree {
        // No arm covers this constructor: fine if it makes another column's
        // type empty (`Fin n` with `n := Zero`).
        Tree::Missing { columns, span, arm } => {
            if let Some(term) = impossible_case(cx, columns, goal)? {
                return Ok(term);
            }
            Err(arm.diagnostic(*span))
        }
        // Where a column's type is empty, a guard chain is that empty case
        // (a `case` can't sit in the `else`). The arms are still checked,
        // for their own errors.
        Tree::Guard { .. }
            if let Some(Tree::Missing { columns, .. }) = guard_chain_missing(subtree)
                && let Some(term) = impossible_case(cx, columns, goal)? =>
        {
            check_for_errors(cx, subtree, goal).map(|_| term)
        }
        _ => check_tree(cx, subtree, goal),
    }
}

/// Closes a branch [`enter_branch`] opened, keeping its body or its error
/// in `checked`. The branch comes boxed, as [`enter_branch`]
/// made it, so that [`check_case_tree`]'s frame holds only the pointer.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn leave_branch(
    cx: &mut Ctx,
    entry: Box<OpenBranch>,
    result: Result<Term>,
    checked: &mut CheckedBranches,
) -> Result<()> {
    let OpenBranch {
        names,
        mark,
        saved_values,
        saved_split,
        goal: _,
        restating,
    } = *entry;
    restating.note(cx, &result, checked);
    drop(saved_split);
    cx.e.decl.leaf_log.borrow_mut().path.pop();
    cx.reset(mark);
    cx.restore_values(saved_values);
    match result {
        Ok(body) => checked.out.push(Branch {
            names,
            body: Some(Rc::new(body)),
        }),
        Err(e) => branch_failed(cx, e, &mut checked.failed)?,
    }
    Ok(())
}

/// Number patterns matching an argument of type `other`.
#[cold]
#[inline(never)]
fn num_case_mismatch(cx: &Ctx, span: Span, other: &Value) -> Diagnostic {
    let unknown = matches!(other, Value::Neutral(Head::Meta(_), _));
    let mut e = error(
        "E-TYPE-MISMATCH",
        span,
        if unknown {
            "these patterns match a `Nat`, but the argument's type isn't known here".to_string()
        } else {
            format!(
                "these patterns match a `Nat`, but the argument has type `{}`",
                cx.show(other)
            )
        },
    );
    if let Some(note) = quot::match_note(other) {
        e = e.with_note(note);
    }
    if unknown {
        e = e.with_note(
            "the type isn't known where the match is checked, so a number \
             pattern is read as a `Nat`: annotate the matched value's type \
             (`(x : Int)`) if it should be another",
        );
    }
    e
}

/// What the default arm of a split of the variable `x` by the numbers of `arms`
/// knows of it: only that it is none of them (as the kernel does: a number case
/// on it with no others takes its default; docs/proposals/literal-match-facts.md).
/// If its type mentions the variable, the programmer may have expected more.
/// `None` where the variable has a value.
#[inline(never)]
fn default_number(cx: &Ctx, x: usize, arms: &[(BigUint, Tree)]) -> Option<Value> {
    let g = cx.g();
    let Value::Neutral(Head::Var(l, known, _), spine) = &cx.env[x] else {
        return None;
    };
    if *l != x || !spine.is_empty() {
        return None;
    }
    let mut numbers: Vec<BigUint> = arms.iter().map(|(k, _)| k.clone()).collect();
    numbers.extend(known.numbers(&g).iter().cloned());
    numbers.sort_unstable();
    numbers.dedup();
    Some(Value::Neutral(
        Head::Var(x, Apart::new(&g, numbers.into()), ProofMark::Unknown),
        Spine::new(),
    ))
}

/// The goal of a split, for its arms to substitute in, and what its arms are
/// shown by.
type NumberSplit<'s> = (
    &'s Value,
    &'s (Option<Rc<arm_display::Split>>, Rc<arm_display::Root>),
);

/// The arm numbered `index` of a split by numbers of the variable `x`, whose
/// `value` in it is substituted into the goal and the whole context (as the
/// kernel does). With no `value` the arm is checked against `goal`.
fn check_number(
    cx: &mut Ctx,
    (x, index, value): (usize, usize, Option<&Value>),
    arm: &Tree,
    goal: &Value,
    (split_goal, split_start): NumberSplit,
) -> Result<Term> {
    // Before the path is longer, so that running out here leaves it as it was.
    let refined = match value {
        Some(value) => Some((value, cx.refined(x, value, split_goal)?)),
        None => None,
    };
    cx.e.decl.leaf_log.borrow_mut().path.push(index as u32);
    let result = if let Some((value, refined)) = refined {
        let arm_goal = refined.goal.clone();
        let saved_values = cx.narrow_refined(refined);
        let saved_split = arm_display::enter_split(cx, split_start, x, value, cx.level());
        let result = check_tree(cx, arm, &arm_goal);
        drop(saved_split);
        cx.restore_values(saved_values);
        result
    } else {
        check_tree(cx, arm, goal)
    };
    cx.e.decl.leaf_log.borrow_mut().path.pop();
    result
}

/// `stop`, which ended [`check_num_case_tree`] at the arm before `next`, with
/// the errors of the arms from there on ([`arms_after_stop`]).
#[cold]
#[inline(never)]
fn numbers_after_stop(
    cx: &mut Ctx,
    (x, arms, default): (usize, &[(BigUint, Tree)], &Tree),
    goal: &Value,
    split: NumberSplit,
    next: usize,
    stop: Diagnostic,
) -> Diagnostic {
    arms_after_stop::looked_at(cx, stop, next..arms.len() + 1, &mut |cx, i| {
        let (value, arm) = match arms.get(i) {
            Some((key, arm)) => (Some(Value::Nat(Rc::new(key.clone()))), arm),
            None => (default_number(cx, x, arms), default),
        };
        check_number(cx, (x, i, value.as_ref()), arm, goal, split).map(|_| ())
    })
}

/// A split by numbers ([`Tree::NumCase`]).
#[inline(never)]
fn check_num_case_tree(cx: &mut Ctx, tree: &Tree, goal: &Value) -> Result<Term> {
    match tree {
        Tree::NumCase {
            level: x,
            arms,
            default,
            span,
        } => {
            let g = cx.g();
            let nat = g.env.builtins().nat;
            match force(&g, cx.types[*x].clone())? {
                Value::Data(d, params) if Some(d) == nat && params.is_empty() => {}
                other => {
                    let e = num_case_mismatch(cx, *span, &other);
                    return Err(effects::marked_unrun(cx, &other, e));
                }
            }
            effects::unpin_goal(cx, goal, *x)?;
            check::unpin_parameter_types(cx, *x)?;
            let split_goal = branch_goal(cx, goal)?;
            let split_start = arm_display::root_of(cx, goal);
            let mut out = Vec::new();
            let mut failed = Vec::new();
            for (arm_index, (key, subtree)) in arms.iter().enumerate() {
                let value = Value::Nat(Rc::new(key.clone()));
                let at = (*x, arm_index, Some(&value));
                let result = check_number(cx, at, subtree, goal, (&split_goal, &split_start));
                match result {
                    Ok(body) => out.push(NumArm {
                        value: Rc::new(key.clone()),
                        body: Rc::new(body),
                    }),
                    Err(e) => {
                        if let Err(stop) = branch_failed(cx, e, &mut failed) {
                            let split = (&split_goal, &split_start);
                            let numbers = (*x, arms.as_slice(), &**default);
                            let next = arm_index + 1;
                            return Err(numbers_after_stop(cx, numbers, goal, split, next, stop));
                        }
                        if others_unread(cx, &failed) {
                            break;
                        }
                    }
                }
            }
            if others_unread(cx, &failed) {
                report_failed_branches(cx, std::mem::take(&mut failed))?;
            }
            // The variable as the default arm shows it: `n✝` unless that arm
            // names it.
            let default_name = match &**default {
                Tree::Leaf { aliases, .. } => aliases
                    .iter()
                    .find(|(_, l)| l == x)
                    .map(|(n, _)| n.to_string()),
                _ => None,
            }
            .or_else(|| cx.name_of_level(*x).map(str::to_string))
            .unwrap_or_else(|| format!("{}✝", cx.names[*x]));
            let value = default_number(cx, *x, arms);
            let at = (*x, arms.len(), value.as_ref());
            let default = check_number(cx, at, default, goal, (&split_goal, &split_start));
            let default = default.map_err(|d| {
                let ix = cx.level() - 1 - x;
                let mentioned = |v: &Value| cx.quote_unfolded(v).is_ok_and(|t| t.mentions(ix));
                let depends = mentioned(goal)
                    || cx
                        .types
                        .iter()
                        .enumerate()
                        .any(|(l, t)| l != *x && mentioned(t));
                if depends && ["E-TYPE-MISMATCH", "E-NOT-EMPTY", "E-REFL"].contains(&d.code) {
                    let n = default_name;
                    d.with_note(format!(
                        "number patterns only test values: an arm with a variable or `_` \
                         where the others have numbers knows only that `{n}` is none of those \
                         numbers, not what it is. To use the shape of `{n}`, match on `Zero` and \
                         `Succ` instead"
                    ))
                } else {
                    d
                }
            });
            let default = match default {
                Ok(default) => default,
                Err(e) => {
                    branch_failed(cx, e, &mut failed)?;
                    report_failed_branches(cx, failed)?;
                    unreachable!("a failed default leaves an error to report")
                }
            };
            report_failed_branches(cx, failed)?;
            Ok(Term::Loc(
                *span,
                Rc::new(Term::NumCase(
                    cx.level() - 1 - x,
                    out.into(),
                    Rc::new(default),
                )),
            ))
        }
        _ => unreachable!("a number case"),
    }
}

/// Whether a body's error `e`, elaborated with type arguments taken from
/// calls' expected types, is given rather than `again`, its error without
/// them ([`Elaborator::settle_retried`]). Not when `again` stands for open
/// goals: without settling, the body is only unfinished. Otherwise
/// whichever comes first in the source, `e` on a tie or when one is
/// around the other: elaboration runs mostly left to right, so the later
/// error is more often a consequence of a wrong guess earlier (a wrong
/// parser, then a field its lambda reads) than a slip of its own, and an
/// error around the other (the whole call, with the goal unfolded) says
/// less.
fn settled_error_first(e: &Diagnostic, again: &Diagnostic) -> bool {
    if again.code == goals::UNFINISHED {
        return false;
    }
    match (e.primary_span(), again.primary_span()) {
        (Some(at), Some(there))
            if at.file == there.file && !lift::within(at, there) && !lift::within(there, at) =>
        {
            at.start <= there.start
        }
        _ => true,
    }
}

/// `e`, the error of a body elaborated with type arguments taken from
/// calls' expected types, with a note saying where the type argument came
/// from, at the innermost failed call around `e` that was given one
/// (`Decl::settled`): the guess may have been the mistake (`Ph Char 0 :=
/// ph natSrc True`, where `Ph` doesn't use its type parameter, so
/// `natSrc`'s `Nat` would have done), and the note invites unfolding the
/// goal. Only on a type mismatch: an unknown name or a failed `byComputing` isn't
/// explained by it.
fn settle_note(e: Diagnostic, settled: &[state::Settled]) -> Diagnostic {
    let Some(at) = e.primary_span().filter(|_| e.code == "E-TYPE-MISMATCH") else {
        return e;
    };
    let entry = settled
        .iter()
        .filter(|s| s.note.is_some() && lift::within(s.span, at))
        .min_by_key(|s| s.span.end - s.span.start);
    match entry {
        Some(entry)
            if entry
                .given_shown
                .as_deref()
                .is_some_and(|g| is_about(&e, g)) =>
        {
            let note = entry.note.clone().unwrap_or_default();
            e.with_note(note)
        }
        _ => e,
    }
}

/// Whether the type mismatch `e` is about `given`, a type taken from the
/// expected type: it is where the two sides differ, or named in a message
/// that has no sides. A mismatch elsewhere in the call (the other
/// ability's argument, the result) isn't explained by where `given` came
/// from, and the note would only send the reader after it.
fn is_about(e: &Diagnostic, given: &str) -> bool {
    let names = |text: &str| {
        text.match_indices(given).any(|(i, _)| {
            let before = text[..i].chars().next_back();
            let after = text[i + given.len()..].chars().next();
            let part = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
            !part(before) && !part(after)
        })
    };
    if let Some(differ) = e.notes.iter().find(|n| n.contains("they first differ at")) {
        return names(differ);
    }
    let text = e.labels.first().map_or("", |l| l.message.as_str());
    match check::mismatch_sides(e) {
        Some((expected, found)) => names(expected) && !names(found),
        None => names(&e.message) || names(text),
    }
}

/// Whether a row in `expr` mentions ability `name`. Uses a work list: the
/// expression can nest more deeply than recursion could follow.
pub(crate) fn mentions_ability(expr: &ast::Expr, name: &str) -> bool {
    use ast::Expr;
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        match expr {
            Expr::Effect(row, ty) => {
                let mentioned = row.abilities.iter().any(|a| {
                    let mut h = a;
                    while let Expr::App(f, _) = h {
                        h = f;
                    }
                    matches!(h, Expr::Var(v) if v.text == name)
                });
                if mentioned {
                    return true;
                }
                pending.push(ty);
            }
            Expr::App(a, b)
            | Expr::Arrow(a, b)
            | Expr::Binary(_, a, b, _)
            | Expr::Pipe(a, b)
            | Expr::Seq(a, b) => {
                pending.extend([&**a, &**b]);
            }
            Expr::Pi { dom, cod, .. } => pending.extend([&**dom, &**cod]),
            Expr::Lam(_, b, _)
            | Expr::Ann(b, _, _)
            | Expr::NamedArg(_, b, _, _)
            | Expr::Interpolated(b, _) => pending.push(b),
            Expr::TypedLam(_, _, t, b, _) => pending.extend([&**t, &**b]),
            Expr::Tuple(a, b, _) => pending.extend([&**a, &**b]),
            Expr::List(items, _) => pending.extend(items),
            Expr::Spread(e, _) => pending.push(e),
            Expr::Record { base, fields, .. } => {
                pending.extend(base.as_deref());
                pending.extend(fields.iter().map(|(_, e)| e));
            }
            Expr::CtorFields { base, fields, .. } => {
                pending.extend(base.as_deref());
                pending.extend(fields.iter().map(|(_, e)| e));
            }
            Expr::Field(e, _, _) => pending.push(e),
            Expr::Match {
                scrutinees, alts, ..
            } => {
                pending.extend(scrutinees.iter().map(|s| &s.expr));
                pending.extend(alts.iter().flat_map(|a| a.guard.iter().map(|g| &g.cond)));
                pending.extend(alts.iter().filter_map(|a| a.body.as_ref()));
            }
            _ => {}
        }
    }
    false
}
