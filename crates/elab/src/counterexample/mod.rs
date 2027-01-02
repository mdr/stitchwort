//! Counterexample search (docs/proposals/counterexample-search.md,
//! D1154-D1159), stages 1 and 2.
//!
//! When a theorem's statement checks but its proof doesn't (or its whole
//! proof is `?`), the statement is tried on inputs: small ones first, then
//! random larger ones. An input that makes every hypothesis true and the
//! conclusion false is a counterexample: the statement is false, and the
//! error says so in a note. `stitchwort check --counterexamples` runs the
//! same search on every theorem, with a larger budget (D1159).
//!
//! - The statement is turned into a *checker* (§6.1), an ordinary closed
//!   term: a function of the statement's data parameters to a `Nat`, `j` if
//!   hypothesis `j` is false (the input is discarded), `k` (the number of
//!   hypotheses) if the conclusion holds, `k + 1` if it's false. Each
//!   hypothesis and the conclusion is decided by the decision search `if`
//!   uses (`bind::decide`), each hypothesis's proof in scope for the rest.
//!   Type parameters are `Nat` (D1157); instance parameters are found at
//!   `Nat`, or where an interface has none there, at types that it has one for
//!   ([`Elaborator::types_beside`], [`Elaborator::types_with_an_instance`]). A
//!   statement nothing decides, or with a parameter there are no inputs for,
//!   is out of scope: nothing is said.
//! - Of a statement `Effect.Always P comp`, a parameter that is a function, a
//!   property or a computation is one of a few made for it, in one instance of
//!   the statement after another ([`functions`]).
//! - Inputs come from the parameters' types ([`inputs`], §5): first every
//!   input up to a size, smallest total size first, so a counterexample
//!   found then is a smallest one; then random inputs of a growing size,
//!   seeded from the statement, and a counterexample found then is shrunk
//!   (§5.5). Of two inputs that a hypothesis mentions, a random one is often
//!   taken from inside the other, where their types allow that: made apart,
//!   they almost never meet `claim ∈ claims` (SW-5245). Such an input is
//!   run like any other, every hypothesis evaluated on it.
//! - The checker runs on the fast runtime when the host gives one
//!   ([`FastRunner`], the driver's), else on the reference evaluator, as
//!   tests do; a counterexample is run again on the reference evaluator
//!   before it's shown (§6.2). A [`Budget`] limits the inputs and the steps
//!   (D1154), so that a search comes out the same on every run; where there's a
//!   clock, time is a backstop.
//! - It's advisory: nothing here makes a declaration check, and finding no
//!   counterexample is never shown on a failing proof (§8).

mod functions;
mod inputs;

use std::cell::Cell;
use std::collections::VecDeque;
use std::rc::Rc;
use stitchwort_core::ProofMark;

use crate::check::quote_internal;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{
    apply, eval, expand_step, force, quote_or_proofs_as_written_at_most, surely_too_large,
};
use stitchwort_core::{
    BigUint, DataId, DefId, Icit, Limits, Name, ResourceError, Sort, Term, Value,
};

use crate::check::{Ctx, builtin_data, builtin_def};
use crate::{Elaborator, shown};
use functions::Instance;
use inputs::{Inputs, Rng, Size, Stated};

/// How much one search may do (§6.3): inputs tried (half enumerated, half
/// random), evaluation steps, and wall time where there's a clock.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    pub inputs: usize,
    /// The reference evaluator's steps; one of the fast runtime's counts for
    /// more ([`FAST_STEP`]).
    pub steps: u64,
    /// The most of those steps for running the statement on inputs not known yet
    /// ([`Elaborator::narrow`]), once the inputs tried are all done: it gets what
    /// they left. None for a statement that is proved.
    pub narrow: u64,
    pub millis: u64,
}

/// The search on a failing proof (D1154).
pub const ON_FAILURE: Budget = Budget {
    inputs: MAX_INPUTS,
    steps: STEPS,
    narrow: STEPS / 5,
    millis: BACKSTOP_MS,
};

/// The search `check --counterexamples` runs on each theorem by default
/// (§6.3).
pub const ON_REQUEST: Budget = Budget {
    inputs: 10_000,
    ..ON_FAILURE
};

/// The search `stitchwort audit` runs on each theorem. Its inputs normally end
/// it; the steps are for a statement that is slow to run.
pub const ON_AUDIT: Budget = Budget {
    inputs: 1500,
    steps: 4 * STEPS,
    narrow: 0,
    millis: BACKSTOP_MS,
};

impl Budget {
    /// This budget; or, with `millis` (`--counterexample-budget`), the same
    /// inputs for at most that time, however many steps they take.
    pub fn for_time(self, millis: Option<u64>) -> Budget {
        match millis {
            Some(millis) => Budget {
                steps: u64::MAX,
                millis,
                ..self
            },
            None => self,
        }
    }
}

/// The most inputs a search on a failing proof tries (§6.3).
pub const MAX_INPUTS: usize = 2000;

/// The steps a search on a failing proof may take (§6.3): about half a second
/// of the reference evaluator, at 40 to 60 ns a step on an M-series Mac.
/// Counted in steps, the search finds the same on a busy machine.
const STEPS: u64 = 10_000_000;

/// How many of [`Budget::steps`] one step of the fast runtime counts for: they
/// take about as long.
const FAST_STEP: u64 = 2;

/// The wall-time backstop of a search: far more than its steps take on a busy
/// machine, for what takes time without taking steps.
const BACKSTOP_MS: u64 = 10_000;

/// Evaluation steps one input may take on the fast runtime.
pub const FAST_STEPS: u64 = 1_000_000;

/// Evaluation steps one input may take on the reference evaluator.
pub const REFERENCE_STEPS: u64 = 1_000_000;

/// Evaluation steps confirming a counterexample on the reference
/// evaluator may take.
const CONFIRM_STEPS: u64 = 50_000_000;

/// Evaluation steps that one search for a bad result ([`Sought::BadResult`])
/// may spend on running the computation, over all its inputs: it runs on the
/// reference evaluator, where this is under a second. Counted in steps, the
/// search is the same on every run.
const RESULT_STEPS: u64 = 5_000_000;

/// After this many inputs in a row ran out of steps, or this many in all,
/// the search stops.
const OUT_OF_STEPS_IN_A_ROW: usize = 20;
const OUT_OF_STEPS: usize = 50;

/// How many random inputs are drawn and run at a time, so that a search
/// that stops early (on its steps) has drawn no more than it ran.
const RANDOM_CHUNK: usize = 250;

/// The size the random inputs grow to (§5.1): a random list is up to this
/// long, a random number up to this large (or at a machine word's edge).
pub const RANDOM_SIZE: usize = 40;

/// The most nodes the checker reads back of a part of the statement (a
/// hypothesis, an input's type, the conclusion) in normal form.
const STATEMENT_NODES: u64 = 100_000;

/// The most evaluation steps reading a theorem's statement back may take
/// (building the checker, deciding whether it concludes `Void`): reading the
/// statement back in normal form runs any computation it names, which can be
/// as large as a theorem about the 30,000,000th turn of a game. Past this the
/// theorem is out of scope for the search.
pub const STATEMENT_STEPS: u64 = 5_000_000;

/// The normal form of `value`, a part of the statement, or why the search
/// won't run on it: past [`STATEMENT_NODES`], reading it back would build a
/// huge term only to give up at the budget's size limit, and past
/// `READ_WORDS` words of big-number work, a number of any size
/// ([`stitchwort_core::budget::READ_WORDS`]).
fn statement_part(cx: &Ctx, value: &Value) -> Result<Term, String> {
    let g = &cx.g();
    let read = || quote_or_proofs_as_written_at_most(g, cx.level(), value, STATEMENT_NODES);
    let words = stitchwort_core::budget::read_words();
    match g.machine.budget.limited_words(words, read) {
        Ok(Some(Some(term))) => Ok(term),
        Ok(None) => Err("reading the statement computes numbers that are too large".to_string()),
        Ok(Some(None)) => Err(format!(
            "the statement's normal form has more than {STATEMENT_NODES} nodes"
        )),
        Err(e) => Err(stitchwort_syntax::Diagnostic::from(e).into_data().message),
    }
}

/// The evaluation steps a search may spend making its inputs (deciding how a
/// type's values are made, and the proof fields of each), for each input it
/// may try ([`Budget::inputs`]), all of them together: two million on a
/// failing proof for those it lists, and as many for those it draws. The search
/// is for a note on an error, so it may not cost what a declaration may. A proof
/// field that takes long to compute (`ok: slow 30000000 = True`) uses them up;
/// the search then goes on with the inputs it has (SW-7876). They are of
/// [`Budget::steps`] too, and no more than a fifth of those for the ones it
/// lists: else a search with many inputs would spend its first share on making
/// them, and run none (SW-9293).
const MAKING_STEPS: u64 = 1000;

/// What a search has left of its [`MAKING_STEPS`].
struct Making<'e> {
    e: &'e Elaborator,
    left: Cell<u64>,
}

impl<'e> Making<'e> {
    /// The inputs listed.
    fn listing(e: &'e Elaborator, budget: Budget) -> Self {
        let steps = (MAKING_STEPS * budget.inputs as u64).min(budget.steps / 5);
        Self::within(e, steps)
    }

    /// The inputs drawn at random.
    fn drawing(e: &'e Elaborator, budget: Budget) -> Self {
        Self::within(e, MAKING_STEPS * budget.inputs as u64)
    }

    /// The smaller inputs made from one that was found, which has all that the
    /// search has left: a round makes each of them, and where one has proofs
    /// about many parts, ten rounds can take what drawing has.
    fn shrinking(spent: &Taken<'e>) -> Self {
        Self::within(spent.e, spent.left().map_or(0, |left| left.steps))
    }

    fn within(e: &'e Elaborator, steps: u64) -> Self {
        Making {
            e,
            left: Cell::new(e.options.limits.work.min(steps)),
        }
    }

    /// Runs `f`, which makes inputs, within what is left.
    fn run<T>(&self, f: impl FnOnce() -> T) -> T {
        let budget = &self.e.kernel.machine.budget;
        // Where the check itself ran out is what its report names.
        let ran_out_in = budget.take_ran_out_in();
        let _op = budget.operation(Limits {
            work: self.left.get(),
            ..self.e.options.limits
        });
        let made = f();
        self.left.set(match budget.exhausted() {
            Some(ResourceError::Work) => 0,
            _ => budget.work_left(),
        });
        budget.set_ran_out_in(ran_out_in);
        made
    }

    fn used_up(&self) -> bool {
        self.left.get() == 0
    }
}

/// What a search has taken of its [`Budget`].
struct Taken<'e> {
    e: &'e Elaborator,
    budget: Budget,
    started: Option<clock::Instant>,
    /// All the steps the session had taken when it began.
    before: u64,
    /// Steps on the fast runtime.
    fast: Cell<u64>,
    /// Whether the clock was what said that a share of it was used up.
    by_clock: Cell<bool>,
}

/// Which of the types that an interface has instances for a statement is read
/// at, where there are several to choose from.
#[derive(Default)]
struct Choice {
    /// The place in [`Elaborator::types_with_an_instance`]'s order.
    nth: usize,
    /// How many there are: 0 where nothing was to be chosen.
    of: usize,
}

impl<'e> Taken<'e> {
    fn new(e: &'e Elaborator, budget: Budget) -> Self {
        Taken {
            e,
            budget,
            started: clock::now(),
            before: e.kernel.machine.budget.steps_so_far(),
            fast: Cell::new(0),
            by_clock: Cell::new(false),
        }
    }

    fn steps(&self) -> u64 {
        let reference = self.e.kernel.machine.budget.steps_so_far();
        (reference.saturating_sub(self.before))
            .saturating_add(self.fast.get().saturating_mul(FAST_STEP))
    }

    /// What is left of the budget for another search, if anything.
    fn left(&self) -> Option<Budget> {
        let steps = self.budget.steps.saturating_sub(self.steps());
        let micros = clock::elapsed_micros(self.started).unwrap_or(0);
        let millis = (self.budget.millis).saturating_sub(micros / 1000);
        (steps > 0 && millis > 0).then_some(Budget {
            steps,
            millis,
            ..self.budget
        })
    }

    /// Whether more than this many fifths of the budget are used up.
    fn past(&self, fifths: u64) -> bool {
        if self.steps() > (self.budget.steps / 5).saturating_mul(fifths) {
            return true;
        }
        let late = clock::past(self.started, self.budget.millis * fifths / 5);
        self.by_clock.set(self.by_clock.get() || late);
        late
    }
}

/// The most rounds of shrinking (§5.5).
const SHRINK_ROUNDS: usize = 200;

/// Runs a checker on the fast runtime: `checker` applied to each of
/// `inputs` in turn (closed terms, one per data parameter), telling `each`
/// the input's index, its result (`None` if it didn't finish) and the steps
/// it took; stops when `each` says to. Returns `false`, having run nothing, if the
/// checker can't run there (the reference evaluator runs it instead).
pub type FastRunner = fn(
    g: &stitchwort_core::Ev,
    limits: Limits,
    checker: &Term,
    inputs: &[Vec<Term>],
    each: &mut dyn FnMut(usize, Option<u64>, u64) -> bool,
) -> bool;

/// Which evaluator ran a search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Runner {
    Fast,
    Reference,
}

/// Which phase of a search found its counterexample (§5.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Enumerated,
    Random,
    /// By running the statement on inputs not known yet
    /// ([`Elaborator::narrow`]).
    Narrowed,
}

/// What one search did, for tests, measurements and
/// `check --counterexamples`.
#[derive(Clone, Debug, Default)]
pub struct SearchLog {
    /// The theorem's name.
    pub theorem: String,
    /// Why it wasn't searched, if it wasn't (out of scope).
    pub out_of_scope: Option<String>,
    pub runner: Option<Runner>,
    /// Inputs enumerated, and those run (enumerated and random).
    pub inputs: usize,
    pub tried: usize,
    /// Random inputs run.
    pub random: usize,
    /// Inputs some hypothesis was false for.
    pub discarded: usize,
    /// The hypotheses as shown, and for each how many inputs it was the
    /// first false one for (they sum to `discarded`).
    pub hypotheses: Vec<String>,
    pub rejected_by: Vec<usize>,
    pub out_of_steps: usize,
    /// In a search about every result of a computation
    /// ([`Elaborator::search_counterexample`]): how many inputs it gave a
    /// result for, and for how many it can't be said whether the results are
    /// good, as that depends on what an operation answers.
    pub results: usize,
    pub unanswered: usize,
    /// A type in an input that no value was found of, since its proof fields
    /// held for none tried: every input tried is one without it.
    pub no_values_of: Option<String>,
    /// A type in an input that only few different values were found of, for the
    /// same reason, and how many: inputs made of those are much alike.
    pub few_values_of: Option<(String, usize)>,
    /// The steps that [`Elaborator::narrow`] took.
    pub narrow_steps: u64,
    /// The largest total size enumerated, and the size random inputs grew
    /// to.
    pub enumerated_size: usize,
    pub random_size: usize,
    /// The largest size of an input every hypothesis held for (SW-903):
    /// its total size as enumeration counts it ([`Size::total`]), a random
    /// one's no more than the size it was drawn at. With no input
    /// discarded, every input tried counts, and this is the size they
    /// reached, the larger of `enumerated_size` and `random_size`.
    pub held_size: usize,
    /// The largest shape ([`Size::shape`]) of an input tried, and of one
    /// every hypothesis held for (with none discarded, the same).
    pub tried_shape: usize,
    pub held_shape: usize,
    /// Whether the enumeration covered every input there is.
    pub exhaustive: bool,
    /// The counterexample's bindings as shown, if one was found; the phase
    /// that found it; and how many times it was shrunk.
    pub found: Option<Vec<String>>,
    /// With `found`: the type parameters, each with the type it was tried at.
    pub found_types: Vec<(String, String)>,
    pub found_by: Option<Phase>,
    /// With `found`: whether the note shows a side that is a list of texts
    /// one to a line ([`shown::texts_listed`]).
    pub listed_side: bool,
    pub shrinks: usize,
    /// Whether the fast runtime's counterexample was not confirmed by the
    /// reference evaluator (an internal error).
    pub disagreed: bool,
    /// Whether its steps or its time ran out before its inputs did.
    pub cut_short: bool,
    /// Whether the clock had a say in that: another run could come out
    /// differently.
    pub by_clock: bool,
    /// Microseconds the search took, where there's a clock.
    pub micros: Option<u64>,
}

/// One step of a statement's telescope that the checker binds.
enum Step {
    /// A data parameter: an input.
    Data { name: Name, ty: Term },
    /// Hypothesis `index`, decided by `decision`.
    Hypothesis {
        index: usize,
        prop: Term,
        decision: Term,
    },
    /// A hypothesis that holds by how an input was made ([`Derived`]).
    Assumed { prop: Term },
}

/// A hypothesis `e = C x y` (or `C x y = e`), with `x` and `y` data
/// parameters `e` doesn't mention: instead of making `x` and `y` and
/// comparing, the search runs `e`, and takes them from its value. So a
/// statement about what a service answered, `(shown: shownTo world user id =
/// Ok parcel)`, is tried on the parcel it did answer with, whether or not
/// parcels can be compared.
///
/// The equation may be one part of a hypothesis `P ∧ Q`, and there may be
/// several to choose from: `x ∈ [a, ..f xs]` says `a = x`, or `y = x` for an
/// element `y` of `f xs`.
struct Derived {
    /// Whether something decides the hypothesis: the checker then still
    /// checks it, and the search can do without this
    /// ([`Checker::make_all`]).
    decided: bool,
    /// The hypothesis's index, which an input it doesn't hold for is
    /// counted against.
    index: usize,
    /// Every binder before the hypothesis.
    binders: Vec<Binder>,
    /// Where the parameters can be taken from. With more than one place, or
    /// a list, which one is an input of its own ([`Checker::choices`]).
    sources: Sources,
}

/// The equations a [`Derived`] hypothesis holds by: any one of them. Each
/// gives the same parameters.
struct Sources {
    /// Those written out.
    known: Vec<Source>,
    /// For `C x y ∈ xs`: `xs`, as a function of the binders, and the
    /// equation for an element of it, which `left` takes as one more
    /// argument.
    among: Option<(Term, Source)>,
}

/// An equation `e = C x y`.
struct Source {
    /// `e`, as a function of the binders.
    left: Term,
    /// `C x y`.
    pattern: Pattern,
}

impl Sources {
    fn all(&self) -> impl Iterator<Item = &Source> {
        self.known.iter().chain(self.among.iter().map(|(_, s)| s))
    }

    /// The parameters given, the same by every source.
    fn parameters(&self) -> Vec<usize> {
        let mut out = Vec::new();
        if let Some(source) = self.all().next() {
            source.pattern.parameters(&mut out);
        }
        out
    }

    /// Whether which source to take is a choice.
    fn choice(&self) -> bool {
        self.among.is_some() || self.known.len() > 1
    }
}

/// A binder of the statement that the checker's context has.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Binder {
    /// Data parameter `i`.
    Data(usize),
    /// A hypothesis's proof.
    Proof,
}

/// The side of a [`Derived`] hypothesis that gives parameters: its parts in
/// the order a left-to-right walk meets them, a constructor before its
/// fields. A side can be a list of any length, which nests a level an item,
/// so it is kept flat and walked with a work list: nested, reading it and
/// freeing it would each take stack for every item.
struct Pattern(Vec<Part>);

/// One part of a [`Pattern`].
enum Part {
    /// Anything: a part the hypothesis's decision checks.
    Any,
    /// Data parameter `i`.
    Var(usize),
    /// A constructor (its type and index) and how many fields it has, which
    /// are the parts that follow.
    Ctor(stitchwort_core::DataId, usize, usize),
}

/// What [`Elaborator::complete`] made of the inputs drawn.
enum Completed {
    /// Every data parameter's value.
    Full(Vec<Term>),
    /// Derived hypothesis `index` doesn't hold: its left side is another
    /// constructor.
    Rejected(usize),
    /// A left side didn't finish, or its value isn't data (it performs
    /// something no handler in it takes, say).
    NoAnswer,
}

/// A statement made runnable.
struct Checker {
    /// `x1 … xn => …: Nat`, closed.
    term: Term,
    /// The data parameters: name and closed type.
    params: Vec<(Name, Value)>,
    /// Which of them are made as inputs, in order; the others are taken
    /// from a hypothesis's left side (`derived`).
    generated: Vec<usize>,
    derived: Vec<Derived>,
    /// Each hypothesis and the conclusion on its own, for
    /// [`Elaborator::narrow`]; none where the search runs a computation.
    stated: Vec<Stated>,
    /// The data parameters each hypothesis mentions.
    mentioned: Vec<Vec<usize>>,
    /// The numbers the statement and the program it reaches compare
    /// against, and one either side of each.
    constants: Vec<BigUint>,
    /// The texts written in the same places.
    texts: Vec<String>,
    /// Those that the program's own definitions write ([`Elaborator::own_texts`]).
    own_texts: Vec<String>,
    /// The characters.
    chars: Vec<char>,
    hypotheses: usize,
    /// The hypotheses as shown, `b <= a`.
    shown_hypotheses: Vec<String>,
    /// The type parameters, each with the type taken for it as shown.
    type_params: Vec<(Name, String)>,
    /// The conclusion as shown.
    shown_conclusion: String,
    /// If the conclusion is written as an equation: its sides, inside the
    /// statement's binders.
    sides: Option<(Term, Term)>,
    /// What each of the statement's binders stands for, in order.
    slots: Vec<Slot>,
    /// The parameters that aren't data, each with how many of `params` come
    /// before it, its name and what this instance of the statement has in its
    /// place, as shown ([`functions`]).
    made: Vec<(usize, Name, String)>,
    /// If the search runs the computation that the statement is about: that
    /// computation. The term above then says only whether the hypotheses
    /// hold.
    result_of: Option<Computation>,
    /// With `result_of`: what the statement says of each result, if the
    /// search is for a result that it's false of, and not for any result
    /// ([`Elaborator::search_for_result`]).
    claim: Option<Claim>,
    /// With `claim`: the steps spent on running the computation so far, and
    /// how many times it gave a result.
    spent: Cell<u64>,
    results: Cell<usize>,
}

/// Why a statement has no [`Checker`].
enum Unbuilt {
    Because(String),
    /// Its parameter at the position `at` is of an `interface` that has no
    /// instance at the types `tried` for the type parameters before it.
    NoInstance {
        at: usize,
        interface: DataId,
        tried: Vec<Term>,
        why: String,
    },
}

impl From<String> for Unbuilt {
    fn from(why: String) -> Unbuilt {
        Unbuilt::Because(why)
    }
}

impl From<&str> for Unbuilt {
    fn from(why: &str) -> Unbuilt {
        Unbuilt::Because(why.to_string())
    }
}

/// The computation that a statement `Effect.Always P comp` is about. Its
/// terms are in the scope of the statement's binders.
#[derive(Clone)]
struct Computation {
    comp: Term,
    /// `res: op → Type`, the type of the response to each operation.
    res: Term,
    /// The type of `comp`'s results.
    result: Term,
    /// `P`.
    property: Term,
}

/// What a search that runs a [`Computation`] looks for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sought {
    /// Any result.
    Result,
    /// A result that `P` is false of.
    BadResult,
}

/// `P` of `Effect.Always P comp`, made runnable.
struct Claim {
    /// A closed function of the checker's binders and a result: 0 if `P`
    /// holds of the result, 1 if it's false.
    fails: Term,
    binders: Vec<Binder>,
    /// `comp` as shown.
    computation: String,
}

/// How running a computation ended.
enum End {
    /// With a result, in which `responses` variables may be free: each
    /// stands for any response of its type to an operation performed.
    Result { value: Value, responses: Vec<Value> },
    /// With an operation that has no response (`Fail`'s), whatever the
    /// responses before it.
    NoResult,
    /// It depends on a response.
    Unknown,
}

impl Checker {
    /// Whether the search is for any result of a computation.
    fn seeks_a_result(&self) -> bool {
        self.result_of.is_some() && self.claim.is_none()
    }

    /// Whether running the computation has taken all the steps it may.
    fn spent_all(&self) -> bool {
        self.spent.get() > RESULT_STEPS
    }

    /// Whether some parameter is taken from a hypothesis that could be
    /// checked instead.
    fn takes_by_choice(&self) -> bool {
        self.derived.iter().any(|d| d.decided)
    }

    /// How many numbers each input ends with, after the parameters made:
    /// one for each derived hypothesis with several sources, saying which,
    /// counted round them.
    fn choices(&self) -> usize {
        self.derived.iter().filter(|d| d.sources.choice()).count()
    }

    /// For each hypothesis, which of the inputs made are parameters that it
    /// mentions.
    fn generated_together(&self) -> Vec<Vec<usize>> {
        let place = |p: &usize| self.generated.iter().position(|q| q == p);
        (self.mentioned.iter())
            .map(|params| params.iter().filter_map(place).collect())
            .collect()
    }

    /// Makes every parameter it can as an input, taking from a hypothesis
    /// only what nothing could check.
    fn make_all(&mut self) {
        self.derived.retain(|d| !d.decided);
        let taken = given(&self.derived);
        self.generated = (0..self.params.len())
            .filter(|p| !taken.contains(p))
            .collect();
    }
}

/// The parameters that `derived` give.
fn given(derived: &[Derived]) -> Vec<usize> {
    (derived.iter())
        .flat_map(|d| d.sources.parameters())
        .collect()
}

impl Pattern {
    fn parameters(&self, out: &mut Vec<usize>) {
        out.extend(self.0.iter().filter_map(|part| match part {
            Part::Var(p) => Some(*p),
            Part::Any | Part::Ctor(..) => None,
        }));
    }
}

/// How a batch of inputs ran.
struct Batch {
    /// The index of the first counterexample.
    found: Option<usize>,
    /// Whether the fast runtime ran it.
    fast: bool,
    /// Whether too many inputs ran out of steps.
    stopped: bool,
}

/// The most answers the session remembers; past it, the memo starts again.
const MEMO_LIMIT: usize = 256;

/// What a remembered answer is for.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct MemoKey {
    hash: stitchwort_core::hash::ContentHash,
    theorem: String,
    names: Vec<String>,
    fast: bool,
}

/// What one of a statement's binders stands for in the checker.
enum Slot {
    /// Input `i`.
    Input(usize),
    /// A hypothesis's proof.
    Proof,
    /// A type parameter's type, or an instance found: a term in the scope
    /// of the binders before it.
    Fixed(Term),
}

impl Elaborator {
    /// After the theorem `def` failed, a note saying its statement is
    /// false, with a counterexample, if one is found. Leaves the
    /// metavariables cleared.
    ///
    /// Also returns what the search did, for the caller to keep or drop: the
    /// session keeps nothing of its own, except a memo of the answer per
    /// statement, so the same statement isn't searched twice (SW-1937).
    pub(crate) fn counterexample_note(&mut self, def: DefId) -> Option<(String, SearchLog)> {
        if self.options.no_counterexamples {
            return None;
        }
        let key = self.memo_key(def);
        let cached = key
            .as_ref()
            .and_then(|key| self.present.counterexample_memo.borrow().get(key).cloned());
        let (note, log) = match cached {
            Some(answer) => answer,
            None => {
                let (log, note) = self.search_counterexample(def, ON_FAILURE);
                if let Some(key) = key.filter(|_| !log.by_clock) {
                    let mut memo = self.present.counterexample_memo.borrow_mut();
                    if memo.len() >= MEMO_LIMIT {
                        memo.clear();
                    }
                    memo.insert(key, (note.clone(), log.clone()));
                }
                (note, log)
            }
        };
        if self.options.log_counterexamples {
            self.present
                .counterexample_log
                .borrow_mut()
                .push(log.clone());
        }
        let note = note?;
        Some((self.with_opaque_counterexample_note(def, note), log))
    }

    /// What a search's answer depends on: the statement's content (with its
    /// dependencies'), the names it shows, and how the search runs.
    fn memo_key(&self, def: DefId) -> Option<MemoKey> {
        let g = &self.ev();
        let hash = stitchwort_core::hash::type_hash(g, def).ok()??;
        let mut names = Vec::new();
        let mut written = g.def(def).ty().strip_loc();
        while let Term::Pi(x, _, _, cod, _) = written {
            names.push(x.to_string());
            written = cod.strip_loc();
        }
        Some(MemoKey {
            hash,
            theorem: g.def(def).name().to_string(),
            names,
            fast: self.options.counterexample_runner.is_some(),
        })
    }

    /// The search runs the program, so it uses the real body of an opaque
    /// definition the statement mentions; the proof can't, unless the theorem
    /// unfolds it (docs/proposals/opaque-definitions.md §6.10).
    fn with_opaque_counterexample_note(&self, def: DefId, note: String) -> String {
        let g = &self.ev();
        let Ok(statement) = quote_internal(g, 0, g.def(def).ty_value()) else {
            return note;
        };
        let ids: Vec<DefId> = crate::opaque::declined_in(g, [&statement])
            .into_iter()
            .filter(|id| !g.def(def).unfolding().contains(id) && !g.def(*id).theorem())
            .collect();
        if ids.is_empty() {
            return note;
        }
        let names: Vec<String> = ids
            .iter()
            .map(|id| format!("`{}`", g.def(*id).name()))
            .collect();
        let (are, its) = if ids.len() == 1 {
            ("is", "its")
        } else {
            ("are", "their")
        };
        let clause: Vec<String> = ids.iter().map(|id| g.def(*id).name().to_string()).collect();
        format!(
            "{note}\nthe search ran the real code, but {} {are} opaque, so a proof can't use \
             {its} body unless the theorem says `unfolding {}`",
            names.join(", "),
            clause.join(", ")
        )
    }

    /// Searches the statement of theorem `def`, whether its proof checked
    /// or not, within `budget` (`check --counterexamples` runs it on every
    /// theorem, D1159): what the search did, and the note if it found a
    /// counterexample. Leaves the metavariables cleared.
    ///
    /// Nothing decides `Effect.Always P comp`, "every result of `comp`
    /// satisfies `P`", as it stands. For such a statement the search runs
    /// `comp`, and an input that it gives a result for that `P` is false of
    /// is a counterexample.
    pub fn search_counterexample(
        &mut self,
        def: DefId,
        budget: Budget,
    ) -> (SearchLog, Option<String>) {
        let (log, note) = self.search_about(def, budget, None, &mut Instance::default());
        if log.out_of_scope.is_some()
            && let Some((_, computation)) = self.always_about(def)
        {
            return self.search_instances(def, budget, computation);
        }
        (log, note)
    }

    /// For a theorem `def` that states `Effect.Always P comp`, "every result
    /// of `comp` satisfies `P`": whether `comp` gives a result for any input
    /// that makes the hypotheses true, for if it never does, the theorem says
    /// nothing. `comp` as shown, and what the search did, where `found` is an
    /// input that `comp` gives a result for, and an input that isn't known to
    /// give one or to give none counts in `out_of_steps`.
    ///
    /// `None` for any other statement, and for one whose `P` is written
    /// `_ => Void`: that says that `comp` never gives a result.
    pub fn search_for_result(&mut self, def: DefId, budget: Budget) -> Option<(String, SearchLog)> {
        let (shown, computation) = self.always_about(def)?;
        let g = &self.ev();
        if let Term::Lam(_, _, claim, _) = computation.property.strip_loc()
            && let Term::Data(d, _) = claim.strip_loc()
            && g.env.registry().is_data(Builtin::Void, *d)
        {
            return None;
        }
        let about = Some((computation, Sought::Result));
        let (log, _) = self.search_about(def, budget, about, &mut Instance::default());
        Some((shown, log))
    }

    /// The computation that theorem `def`'s statement is about, if as written
    /// it is `Effect.Always P comp` under its binders; and `comp` as shown.
    fn always_about(&self, def: DefId) -> Option<(String, Computation)> {
        let g = &self.ev();
        let mut names: Vec<Name> = Vec::new();
        let mut written = g.def(def).ty().strip_loc();
        while let Term::Pi(x, _, _, cod, _) = written {
            names.push(x.clone());
            written = cod.strip_loc();
        }
        let (Term::Def(head), args) = written.spine() else {
            return None;
        };
        let [_, res, result, property, comp] = args[..] else {
            return None;
        };
        if always(g) != Some(*head) {
            return None;
        }
        let reduced = comp.beta_normal(g).unwrap_or_else(|_| comp.clone());
        let shown = stitchwort_core::pretty::term_for_message_in(g, self, &names, &reduced);
        let computation = Computation {
            comp: comp.clone(),
            res: res.clone(),
            result: result.clone(),
            property: property.clone(),
        };
        Some((shown, computation))
    }

    /// The search of [`Elaborator::search_counterexample`] for an input that
    /// the statement of `def` is false at, or with `about` for one that the
    /// computation gives the result sought for; of the `instance` of the
    /// statement, if it has parameters that aren't data.
    fn search_about(
        &mut self,
        def: DefId,
        budget: Budget,
        about: Option<(Computation, Sought)>,
        instance: &mut Instance,
    ) -> (SearchLog, Option<String>) {
        let started = clock::now();
        let theorem = self.kernel.def(def).name().to_string();
        let limits = Limits {
            work: self.options.limits.work.min(STATEMENT_STEPS),
            ..self.options.limits
        };
        let saved = self.kernel.machine.budget.start(limits);
        let datas = (self.kernel.env.def_count(), self.kernel.env.data_count());
        let mut choice = Choice::default();
        let built = self.build_checker(def, about.clone(), instance, &mut choice);
        let ran_out = self.kernel.machine.budget.exhausted();
        self.clear_metas();
        self.decl.reset();
        self.kernel.machine.budget.restore(saved);
        let built = match (built, ran_out) {
            (Err(_), Some(ResourceError::Work)) => Err(format!(
                "reading the statement back took more than {STATEMENT_STEPS} evaluation steps"
            )),
            (built, _) => built,
        };
        let mut log = SearchLog {
            theorem,
            ..SearchLog::default()
        };
        let mut checker = match built {
            Ok(checker) => checker,
            Err(why) => {
                log.out_of_scope = Some(why);
                return (log, None);
            }
        };
        let budget = if instance.chooses() {
            checker.spent.set(RESULT_STEPS - functions::INSTANCE_STEPS);
            budget.of_an_instance()
        } else {
            budget
        };
        // Building a checker declares nothing (§12); were it ever to, the
        // search stops there.
        if datas != (self.kernel.env.def_count(), self.kernel.env.data_count()) {
            log.out_of_scope = Some("building the checker declared something".to_string());
            return (log, None);
        }
        // From here, not from before the build, which has its own step limit.
        let mut spent = Taken::new(self, budget);
        let mut note = self.search_with(&mut checker, &spent, &mut log);
        let mut by_clock = spent.by_clock.get();
        // It may be false only at another of the types that have the instance.
        while note.is_none()
            && log.found.is_none()
            && !log.disagreed
            && !instance.chooses()
            && choice.nth + 1 < choice.of
            && let Some(left) = spent.left()
        {
            choice.nth += 1;
            // From here, so that reading the statement again counts.
            let began = clock::now();
            let before = self.kernel.machine.budget.steps_so_far();
            let saved = self.kernel.machine.budget.start(limits);
            let built = self.build_checker(def, about.clone(), instance, &mut choice);
            self.clear_metas();
            self.decl.reset();
            self.kernel.machine.budget.restore(saved);
            spent = Taken {
                started: began,
                before,
                ..Taken::new(self, left)
            };
            let Ok(mut checker) = built else {
                continue;
            };
            let mut further = SearchLog {
                theorem: log.theorem.clone(),
                ..SearchLog::default()
            };
            note = self.search_with(&mut checker, &spent, &mut further);
            by_clock |= spent.by_clock.get();
            let held = |log: &SearchLog| log.tried > log.discarded;
            if note.is_some() || further.found.is_some() || held(&further) && !held(&log) {
                log = further;
            }
        }
        log.by_clock = by_clock;
        log.micros = clock::elapsed_micros(started);
        (log, note)
    }

    /// Runs `checker` within the budget of `spent`: the note, if it found a
    /// counterexample.
    fn search_with(
        &self,
        checker: &mut Checker,
        spent: &Taken,
        log: &mut SearchLog,
    ) -> Option<String> {
        // A panic in the runtime says nothing of what it was searching.
        let searched = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let note = self.run_search(checker, spent, log);
            if note.is_some() || !checker.takes_by_choice() || log.out_of_steps == 0 {
                return note;
            }
            // A side parameters were to be taken from gave no answer on the
            // reference evaluator: the search is made as if it gave none,
            // with every input run on the fast runtime.
            checker.make_all();
            *log = SearchLog {
                theorem: std::mem::take(&mut log.theorem),
                ..SearchLog::default()
            };
            self.run_search(checker, spent, log)
        }));
        match searched {
            Ok(note) => note,
            Err(payload) => {
                let why = (payload.downcast_ref::<String>().map(String::as_str))
                    .or_else(|| payload.downcast_ref::<&str>().copied())
                    .unwrap_or("<non-string panic>");
                panic!(
                    "the counterexample search of theorem `{}` panicked: {why}",
                    log.theorem
                )
            }
        }
    }

    /// For hypothesis `index` of theorem `def`, as the search counts them:
    /// the list, as shown, that it says something of, if that is computed
    /// from a list the theorem takes and is of the same type, as in
    /// `Map.get (naps.filter lasting |> .groupBy .guard) guard = Some group`.
    /// The theorem could then be stated for any list in its place.
    pub fn list_made_from_a_parameter(&self, def: DefId, index: usize) -> Option<String> {
        let g = &self.ev();
        let _op = g.machine.budget.operation(Limits {
            work: self.options.limits.work.min(STATEMENT_STEPS),
            ..self.options.limits
        });
        let is_list = |ty: &Value| -> bool {
            matches!(ty, Value::Data(d, _) if g.env.registry().is_data(Builtin::List, *d))
        };
        let statement = g.def(def).ty_value();
        let erased = stitchwort_core::check::telescope(g, statement, g.def(def).span()).ok()?;
        let mut names: Vec<Name> = Vec::new();
        let mut env: Vec<Value> = Vec::new();
        // The parameters that are lists: their levels and types.
        let mut lists: Vec<(usize, Value)> = Vec::new();
        let mut hypotheses = 0;
        let mut written = g.def(def).ty().strip_loc();
        while let Term::Pi(x, _, dom, cod, _) = written {
            let level = env.len();
            let (_, _, erased) = erased.params.get(level)?;
            let ty = force(g, eval(g, &env, dom).ok()?).ok()?;
            if *erased && !stitchwort_core::check::is_type_former(g, level, &ty).ok()? {
                if hypotheses == index {
                    let list = dom.subterms().find_map(|(term, depth)| match term {
                        Term::App(_, list, Icit::Explicit) if depth == 0 => {
                            let (Term::Def(_), args) = list.spine() else {
                                return None;
                            };
                            let taken = |(at, _): &&(usize, Value)| {
                                args.iter().any(|a| a.mentions(level - 1 - at))
                            };
                            let of = self.type_of_call(list, &env)?;
                            (lists.iter().filter(taken))
                                .any(|(_, ty)| {
                                    is_list(&of)
                                        && stitchwort_core::value::conv(g, level, ty, &of)
                                            == Ok(true)
                                })
                                .then_some(list)
                        }
                        _ => None,
                    })?;
                    let reduced = list.beta_normal(g).ok()?;
                    let shown =
                        stitchwort_core::pretty::term_for_message_in(g, self, &names, &reduced);
                    return Some(shown);
                }
                hypotheses += 1;
            } else if is_list(&ty) {
                lists.push((level, ty));
            }
            names.push(x.clone());
            env.push(Value::var_unmarked(level));
            written = cod.strip_loc();
        }
        None
    }

    /// The type of `call`, a definition applied to arguments, in `env`.
    fn type_of_call(&self, call: &Term, env: &[Value]) -> Option<Value> {
        let g = &self.ev();
        let (Term::Def(head), args) = call.spine() else {
            return None;
        };
        let mut ty = g.def(*head).ty_value().clone();
        for arg in args {
            let Value::Pi(_, _, _, cod, _) = force(g, ty).ok()? else {
                return None;
            };
            ty = cod.apply(g, eval(g, env, arg).ok()?).ok()?;
        }
        force(g, ty).ok()
    }

    /// Whether the theorem `def`'s statement is in scope for the search:
    /// `Err` says why not. For measuring (the proposal's §12); leaves the
    /// metavariables and the declaration's state cleared.
    pub fn counterexample_scope(&mut self, def: DefId) -> Result<(), String> {
        let saved = self.kernel.machine.budget.start(self.options.limits);
        let instance = &mut Instance::default();
        let built = self.build_checker(def, None, instance, &mut Choice::default());
        let built = built.and_then(|checker| {
            let g = &self.ev();
            let _op = g.machine.budget.operation(self.options.limits);
            let mut inputs = Inputs::new(self, g, 4 * MAX_INPUTS);
            for (name, ty) in checker.generated.iter().map(|&p| &checker.params[p]) {
                if inputs.plan(ty).is_none() {
                    return Err(format!("no inputs for `{name}`"));
                }
            }
            Ok(())
        });
        self.clear_metas();
        self.decl.reset();
        self.kernel.machine.budget.restore(saved);
        built
    }

    /// The checker of theorem `def`'s statement, or why there's none; with
    /// `about`, of its hypotheses alone ([`Checker::result_of`]). Its
    /// parameters that aren't data are those of `instance`. Where several types
    /// have the first instance that `Nat` hasn't, it is read at the one that
    /// `choice` says, and at the best for any other.
    fn build_checker(
        &self,
        def: DefId,
        about: Option<(Computation, Sought)>,
        instance: &mut Instance,
        choice: &mut Choice,
    ) -> Result<Checker, String> {
        let met = instance.met();
        let mut chosen = false;
        let mut types = Vec::new();
        // Each round gives at least one more of them a type other than `Nat`.
        loop {
            match self.build_checker_at(def, about.clone(), instance, &types) {
                Ok(checker) => return Ok(checker),
                Err(Unbuilt::Because(why)) => return Err(why),
                Err(Unbuilt::NoInstance {
                    at,
                    interface,
                    tried,
                    why,
                }) => {
                    types = match self.types_beside(def, &tried, at) {
                        Some(found) => found,
                        None => {
                            let mut all = self.types_with_an_instance(def, &tried, at, interface);
                            let nth = match std::mem::replace(&mut chosen, true) {
                                true => 0,
                                false => {
                                    choice.of = all.len();
                                    choice.nth
                                }
                            };
                            if nth >= all.len() {
                                return Err(why);
                            }
                            all.swap_remove(nth)
                        }
                    };
                    instance.forget_since(met);
                    self.clear_metas();
                }
            }
        }
    }

    /// The types to try for the type parameters of theorem `def`'s statement
    /// before its parameter at the position `at`, for which there is no
    /// instance at `types`: some of those taken as `Nat` have another there. An
    /// interface's first argument determines the others, so with an instance of
    /// `Extremal Nat Int`, `Extremal a b` has `b := Int`. `None` if no instance
    /// says so.
    fn types_beside(&self, def: DefId, types: &[Term], at: usize) -> Option<Vec<Term>> {
        let nat = self.kernel.env.registry().data(Builtin::Nat)?;
        let is_nat = |t: &Term| matches!(t, Term::Data(d, _) if *d == nat);
        // Which of them the first argument has in it: each in turn.
        for kept in (0..types.len()).filter(|&i| is_nat(&types[i])) {
            self.clear_metas();
            let open = |i: usize| i != kept && is_nat(&types[i]);
            // An error is that there is no instance for that either.
            if let Ok(beside) = self.types_of_an_instance(def, types, open, at)
                && (beside.iter().zip(types)).any(|(t, was)| is_nat(was) && !is_nat(t))
            {
                return Some(beside);
            }
        }
        None
    }

    /// The types to try where there is no instance with any of them left as
    /// `Nat` ([`Elaborator::types_beside`]): one is that of an instance of
    /// `interface`, each parameter of it `Nat`, and those beside it as that
    /// instance has them. `Coloured a`, with an instance for `Shade` alone, has
    /// `a := Shade`. Only types that inputs are made of. Those with which the
    /// most of the statement's other parameters have their instances come first,
    /// and of these the first by name.
    fn types_with_an_instance(
        &self,
        def: DefId,
        types: &[Term],
        at: usize,
        interface: DataId,
    ) -> Vec<Vec<Term>> {
        let g = &self.ev();
        let Some(nat) = g.env.registry().data(Builtin::Nat) else {
            return Vec::new();
        };
        let is_nat = |t: &Term| matches!(t, Term::Data(d, _) if *d == nat);
        let mut heads: Vec<DataId> = (self.tables.instances.iter())
            .filter(|((i, _), info)| {
                *i == interface && info.valid && crate::auto::visible(self, info.def)
            })
            .map(|((_, head), _)| *head)
            .collect();
        heads.sort_by_cached_key(|d| g.data(*d).name().to_string());
        let mut found: Vec<(usize, Vec<Term>)> = Vec::new();
        for head in heads {
            let params = g.data(head).params();
            if !(params.iter()).all(|(_, ty)| matches!(ty.strip_loc(), Term::Sort(Sort::Type(0)))) {
                continue;
            }
            let of_nat = Rc::new(Term::Data(nat, Vec::new()));
            let nats = vec![of_nat; params.len()];
            let of_head = Term::Data(head, nats);
            for kept in (0..types.len()).filter(|&i| is_nat(&types[i])) {
                let mut with = types.to_vec();
                with[kept] = of_head.clone();
                self.clear_metas();
                let open = |i: usize| i != kept && is_nat(&types[i]);
                let Ok(with) = self.types_of_an_instance(def, &with, open, at) else {
                    continue;
                };
                let has_values = |ty: &Term| {
                    eval(g, &[], ty).is_ok_and(|ty| self.all_have_values(&[ty], STATEMENT_STEPS))
                };
                if !(with.iter().filter(|t| !is_nat(t))).all(has_values) {
                    continue;
                }
                self.clear_metas();
                found.push((self.instances_found(def, &with), with));
            }
        }
        found.sort_by_key(|(reached, _)| std::cmp::Reverse(*reached));
        found.into_iter().map(|(_, types)| types).collect()
    }

    /// `types` with those that are `open` as the instance for the parameter at
    /// `at` has them, where it says ([`Elaborator::types_beside`]).
    fn types_of_an_instance(
        &self,
        def: DefId,
        types: &[Term],
        open: impl Fn(usize) -> bool,
        at: usize,
    ) -> Result<Vec<Term>, stitchwort_syntax::Diagnostic> {
        let mut cx = Ctx::new(self, self.kernel.def(def).span());
        let mut taken: Vec<Term> = Vec::new();
        self.pass_parameters(&mut cx, def, |cx, position, dom| {
            if position > at {
                return Ok(None);
            }
            if let Value::Sort(Sort::Type(0)) = dom {
                let term = match open(taken.len()) {
                    true => cx.fresh_meta_of(dom),
                    false => types[taken.len()].clone(),
                };
                taken.push(term.clone());
                return Ok(Some(term));
            }
            let instance = crate::check::implicit_arg(cx, Icit::Auto, dom);
            self.solve_tree(&instance, position == at)?;
            Ok(Some(instance))
        })?;
        let level = cx.level();
        (taken.iter().zip(types))
            .map(|(term, was)| {
                let found = self.zonk_keeping(term, level, &|_| true)?;
                let closed = !(0..level).any(|ix| found.mentions(ix))
                    && !(found.subterms()).any(|(t, _)| matches!(t, Term::Meta(_)));
                Ok(if closed { found } else { was.clone() })
            })
            .collect()
    }

    /// The position of the first of theorem `def`'s parameters that has no
    /// instance with `types` for the first type parameters and `Nat` for the
    /// others, or past them all.
    fn instances_found(&self, def: DefId, types: &[Term]) -> usize {
        let Some(nat) = self.kernel.env.registry().data(Builtin::Nat) else {
            return 0;
        };
        let mut cx = Ctx::new(self, self.kernel.def(def).span());
        let mut taken = types.iter();
        let mut reached = 0;
        let passed = self.pass_parameters(&mut cx, def, |cx, position, dom| {
            reached = position;
            if let Value::Sort(Sort::Type(0)) = dom {
                let nat = || Term::Data(nat, Vec::new());
                return Ok(Some(taken.next().cloned().unwrap_or_else(nat)));
            }
            let instance = crate::check::implicit_arg(cx, Icit::Auto, dom);
            self.solve_tree(&instance, true)?;
            Ok(Some(instance))
        });
        match passed {
            Ok(()) => usize::MAX,
            Err(_) => reached,
        }
    }

    /// Goes through the parameters of theorem `def`'s statement, with what
    /// `given` says, by its position and type, for each that is a type or an
    /// instance, and a variable in `cx` for the others; until it says nothing.
    fn pass_parameters(
        &self,
        cx: &mut Ctx,
        def: DefId,
        mut given: impl FnMut(
            &mut Ctx,
            usize,
            &Value,
        ) -> Result<Option<Term>, stitchwort_syntax::Diagnostic>,
    ) -> Result<(), stitchwort_syntax::Diagnostic> {
        let g = &self.ev();
        let mut ty = force(g, g.def(def).ty_value().clone())?;
        let mut position = 0;
        while let Value::Pi(x, icit, dom, cod, _) = ty {
            let dom = force(g, (*dom).clone())?;
            let value = if matches!(dom, Value::Sort(Sort::Type(0)))
                || (icit == Icit::Auto && crate::interfaces::interface_goal(self, &dom)?.is_some())
            {
                let Some(term) = given(cx, position, &dom)? else {
                    break;
                };
                cx.eval(&term)?
            } else {
                let var = cx.fresh_var(&dom);
                cx.bind(&x, dom);
                var
            };
            ty = force(g, cod.apply(g, value)?)?;
            position += 1;
        }
        Ok(())
    }

    /// [`Elaborator::build_checker`] with `types` for the first type
    /// parameters, and `Nat` for the others.
    fn build_checker_at(
        &self,
        def: DefId,
        about: Option<(Computation, Sought)>,
        instance: &mut Instance,
        types: &[Term],
    ) -> Result<Checker, Unbuilt> {
        let g = &self.ev();
        let span = g.def(def).span();
        let mut cx = Ctx::new(self, span);
        let failed = |e: stitchwort_syntax::Diagnostic| e.into_data().message;
        let nat = builtin_data(&cx, Builtin::Nat).map_err(failed)?;
        let erased = stitchwort_core::check::telescope(g, g.def(def).ty_value(), span)
            .map_err(failed)?
            .params
            .into_iter()
            .map(|(_, _, erased)| erased)
            .collect::<Vec<bool>>();
        let mut steps = Vec::new();
        let mut params = Vec::new();
        let mut slots = Vec::new();
        let mut made = Vec::new();
        let computation_data = g.env.registry().ctor(Builtin::Done).map(|(d, _)| d);
        let is_computation =
            |ty: &Value| matches!(ty, Value::Data(d, _) if Some(*d) == computation_data);
        // The value of each of the statement's binders in the context.
        let mut values: Vec<Value> = Vec::new();
        // What the context binds, and each hypothesis so far.
        let mut binders: Vec<Binder> = Vec::new();
        let mut hypotheses_so_far: Vec<Term> = Vec::new();
        let mut derived: Vec<Derived> = Vec::new();
        let mut mentioned: Vec<Vec<usize>> = Vec::new();
        // Each hypothesis, what decides it, and the binders before it.
        let mut parts: Vec<(Term, Option<Term>, Vec<Binder>)> = Vec::new();
        let mut type_params = Vec::new();
        let mut tried: Vec<Term> = Vec::new();
        let mut shown_hypotheses = Vec::new();
        // The statement as written, for showing its parts: its binders'
        // names and types, and its conclusion.
        let mut written_binders: Vec<(Name, Term)> = Vec::new();
        let mut written = g.def(def).ty().strip_loc();
        while let Term::Pi(x, _, dom, cod, _) = written {
            written_binders.push((x.clone(), (**dom).clone()));
            written = cod.strip_loc();
        }
        let written_conclusion = written.clone();
        let shown_written = |at: usize, term: &Term| -> String {
            let names: Vec<Name> = written_binders[..at]
                .iter()
                .map(|(x, _)| x.clone())
                .collect();
            let reduced = term.beta_normal(g).unwrap_or_else(|_| term.clone());
            stitchwort_core::pretty::term_for_message_in(g, self, &names, &reduced)
        };
        let mut ty = force(g, g.def(def).ty_value().clone()).map_err(|e| e.to_string())?;
        // An equation with nothing before it, one side of which is certain to be
        // too large to read back in [`statement_part`], is read with its calls
        // kept: a long proof in a value is then written as a field of the call
        // that the value is of (SW-9408). No other statement is, since a search
        // takes longer so.
        let large = match &ty {
            Value::Eq(_, a, b) => {
                let large = |side: &Value| {
                    let side = force(g, side.clone())?;
                    Ok(surely_too_large(g, &side, STATEMENT_NODES))
                };
                let sides = large(a).and_then(|a| Ok(a || large(b)?));
                sides.map_err(|e: ResourceError| e.to_string())?
            }
            _ => false,
        };
        let _glued = crate::state::ScopedCell::set(&g.machine.glue, large || g.machine.glue.get());
        if large {
            ty = crate::kernel::def_ty(g, def)
                .and_then(|ty| force(g, ty))
                .map_err(|e| e.to_string())?;
        }
        let mut position = 0;
        while let Value::Pi(x, icit, dom, cod, _) = ty.clone() {
            // Past the binders written is what `Effect.Always` computes to.
            if about.is_some() && position == written_binders.len() {
                break;
            }
            let dom = force(g, (*dom).clone()).map_err(|e| e.to_string())?;
            let is_erased = *erased.get(position).ok_or("the telescope changed")?;
            position += 1;
            let next = if is_erased
                && stitchwort_core::check::is_type_former(g, cx.level(), &dom)
                    .map_err(|e| e.to_string())?
            {
                if matches!(dom, Value::Sort(Sort::Type(0))) {
                    // A type parameter: at `Nat` (D1157), if nothing says
                    // otherwise.
                    let term = (types.get(tried.len()).cloned())
                        .unwrap_or_else(|| Term::Data(nat, Vec::new()));
                    let value = eval(g, &[], &term).map_err(|e| e.to_string())?;
                    let shown = stitchwort_core::pretty::term_in(g, self, &[], &term);
                    type_params.push((x.clone(), shown));
                    tried.push(term.clone());
                    slots.push(Slot::Fixed(term));
                    values.push(value.clone());
                    cod.apply(g, value)
                } else if let Some(property) = self.made_for(&cx, &dom, instance)? {
                    let value = eval(g, &[], &property.term).map_err(|e| e.to_string())?;
                    made.push((params.len(), x.clone(), property.shown));
                    slots.push(Slot::Fixed(property.term));
                    values.push(value.clone());
                    cod.apply(g, value)
                } else {
                    return Err(format!("`{x}` isn't a type of data").into());
                }
            } else if is_erased {
                // A hypothesis: decided, and assumed from here on.
                let prop = statement_part(&cx, &dom)?;
                let index = shown_hypotheses.len();
                let decision = crate::undo::attempt(&mut cx, |cx| {
                    crate::bind::decide(cx, &prop).and_then(|d| d.term(cx))
                })
                .map_err(failed)?;
                let decided = decision.is_some();
                let taking = derive(g, &prop, index, &binders, &mut derived, decided);
                let innermost = binders.iter().rev().enumerate();
                let mut mentions: Vec<usize> = innermost
                    .filter_map(|(ix, binder)| match binder {
                        Binder::Data(p) if prop.mentions(ix) => Some(*p),
                        _ => None,
                    })
                    .collect();
                mentions.reverse();
                mentioned.push(mentions);
                parts.push((prop.clone(), decision.clone(), binders.clone()));
                let step = match decision {
                    Some(decision) => Step::Hypothesis {
                        index,
                        prop: prop.clone(),
                        decision,
                    },
                    // Nothing decides it: it holds only by its parameters
                    // being taken from its other side, if it has that form.
                    None if taking => Step::Assumed { prop: prop.clone() },
                    None => {
                        let why = crate::bind::decide(&mut cx, &prop)
                            .and_then(|d| d.term(&cx))
                            .err()
                            .map_or_else(String::new, |e| e.into_data().message);
                        return Err(format!("nothing decides `{}`: {why}", cx.show(&dom)).into());
                    }
                };
                shown_hypotheses.push(
                    if about.is_some() || erased.len() == written_binders.len() {
                        shown_written(position - 1, &written_binders[position - 1].1)
                    } else {
                        cx.show(&dom)
                    },
                );
                hypotheses_so_far.push(prop);
                binders.push(Binder::Proof);
                steps.push(step);
                slots.push(Slot::Proof);
                let level = cx.level();
                cx.bind(&x, dom);
                values.push(cx.env[level].clone());
                cod.apply(g, cx.env[level].clone())
            } else if icit == Icit::Auto
                && let Some((interface, _)) =
                    crate::interfaces::interface_goal(self, &dom).map_err(failed)?
            {
                // An instance: found, at the types chosen.
                let meta = crate::check::implicit_arg(&mut cx, Icit::Auto, &dom);
                if let Err(e) = self.solve_tree(&meta, true) {
                    let at = position - 1;
                    let fatal = crate::undo::fatal(&e);
                    let why = failed(e);
                    return Err(match fatal {
                        true => Unbuilt::Because(why),
                        false => Unbuilt::NoInstance {
                            at,
                            interface,
                            tried,
                            why,
                        },
                    });
                }
                let found = self.zonk(&meta, cx.level()).map_err(failed)?;
                let value = cx.eval(&found).map_err(failed)?;
                slots.push(Slot::Fixed(found));
                values.push(value.clone());
                cod.apply(g, value)
            } else if (matches!(dom, Value::Pi(..)) || is_computation(&dom))
                && let Some(function) = self.made_for(&cx, &dom, instance)?
            {
                let value = eval(g, &[], &function.term).map_err(|e| e.to_string())?;
                made.push((params.len(), x.clone(), function.shown));
                slots.push(Slot::Fixed(function.term));
                values.push(value.clone());
                cod.apply(g, value)
            } else if matches!(dom, Value::Pi(..)) {
                return Err(format!("`{x}` is a function").into());
            } else {
                // A data parameter: an input. Its type mustn't depend on the
                // ones before (stage 1).
                let ty_term = statement_part(&cx, &dom)?;
                if (0..cx.level()).any(|ix| ty_term.mentions(ix)) {
                    return Err(format!("the type of `{x}` depends on another parameter").into());
                }
                slots.push(Slot::Input(params.len()));
                binders.push(Binder::Data(params.len()));
                params.push((x.clone(), dom.clone()));
                steps.push(Step::Data {
                    name: x.clone(),
                    ty: ty_term,
                });
                let level = cx.level();
                cx.bind(&x, dom);
                values.push(cx.env[level].clone());
                cod.apply(g, cx.env[level].clone())
            };
            ty = force(g, next.map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        }
        let conclusion = match &about {
            None => statement_part(&cx, &ty)?,
            Some(_) => {
                let zero = Rc::new(Term::Nat(Rc::new(BigUint::from(0u32))));
                let nat = Rc::new(Term::Data(nat, Vec::new()));
                Term::Eq(Some(nat), Rc::clone(&zero), zero)
            }
        };
        let shown_conclusion = if about.is_some() || erased.len() == written_binders.len() {
            shown_written(written_binders.len(), &written_conclusion)
        } else {
            cx.show(&ty)
        };
        // The sides of an equation as written (not of what a `<` computes
        // to).
        let sides = match written_conclusion.strip_loc() {
            Term::Eq(_, a, b) if slots.len() == written_binders.len() => {
                Some(((**a).clone(), (**b).clone()))
            }
            _ => None,
        };
        let decided = crate::bind::decide(&mut cx, &conclusion)
            .and_then(|d| d.term(&cx))
            .map_err(|e| format!("nothing decides the conclusion: {}", e.message))?;
        let hypotheses = shown_hypotheses.len();
        let subjects = match &about {
            None => vec![&conclusion],
            Some((c, Sought::Result)) => vec![&c.comp],
            Some((c, Sought::BadResult)) => vec![&c.comp, &c.property],
        };
        let types = steps.iter().filter_map(|step| match step {
            Step::Data { ty, .. } => Some(ty),
            _ => None,
        });
        let written = || (hypotheses_so_far.iter()).chain(subjects.iter().copied());
        let own_texts = self.own_texts(written());
        let (constants, texts, chars) = self.constants(written().chain(types));
        let whole = about.is_none();
        if whole {
            parts.push((conclusion.clone(), Some(decided.clone()), binders.clone()));
        }
        let term = assemble(&cx, steps, conclusion, decided, hypotheses).map_err(failed)?;
        let says = |n: u32| under(1, &Term::Nat(Rc::new(BigUint::from(n))));
        let stated = (parts.into_iter().enumerate())
            .filter(|_| whole)
            .map(|(at, (prop, decision, binders))| {
                let nat = Term::Data(nat, Vec::new());
                let decided = (decision)
                    .map(|d| by_deciding(&cx, prop.clone(), nat, d, says(1), says(0)))
                    .transpose()?;
                Ok((at < hypotheses, prop, decided, binders))
            })
            .collect::<crate::check::Result<Vec<_>>>()
            // Without them the search is only of inputs made blindly.
            .unwrap_or_default();
        let claim = match &about {
            Some((computation, Sought::BadResult)) => {
                let result = eval(g, &values, &computation.result).map_err(|e| e.to_string())?;
                let property =
                    eval(g, &values, &computation.property).map_err(|e| e.to_string())?;
                let level = cx.level();
                cx.bind("result", result);
                let prop = apply(g, property, cx.env[level].clone()).map_err(|e| e.to_string())?;
                let prop = statement_part(&cx, &prop)?;
                let decision = crate::bind::decide(&mut cx, &prop)
                    .and_then(|d| d.term(&cx))
                    .map_err(|e| {
                        format!("nothing decides what it says of a result: {}", e.message)
                    })?;
                let number = |n: u32| under(1, &Term::Nat(Rc::new(BigUint::from(n))));
                let nat = Term::Data(nat, Vec::new());
                let decided =
                    by_deciding(&cx, prop, nat, decision, number(0), number(1)).map_err(failed)?;
                Some(under(cx.level(), &decided))
            }
            _ => None,
        };
        drop(cx);
        let term = self.finish(&term, 0).map_err(failed)?;
        let stated = (stated.into_iter())
            .map(|(holds, prop, decision, binders)| {
                let closed = |term: &Term| self.finish(&under(binders.len(), term), 0);
                Ok(Stated {
                    prop: closed(&prop)?,
                    decision: decision.as_ref().map(closed).transpose()?,
                    binders,
                    holds,
                })
            })
            .collect::<crate::check::Result<Vec<_>>>()
            .unwrap_or_default();
        let claim = match (claim, &about) {
            (Some(fails), Some((computation, _))) => Some(Claim {
                fails: self.finish(&fails, 0).map_err(failed)?,
                binders,
                computation: shown_written(written_binders.len(), &computation.comp),
            }),
            _ => None,
        };
        let taken = given(&derived);
        let generated = (0..params.len()).filter(|p| !taken.contains(p)).collect();
        Ok(Checker {
            term,
            generated,
            derived,
            stated,
            mentioned,
            constants,
            texts,
            own_texts,
            chars,
            params,
            hypotheses,
            shown_hypotheses,
            type_params,
            shown_conclusion,
            sides,
            slots,
            made,
            result_of: about.map(|(computation, _)| computation),
            claim,
            spent: Cell::new(0),
            results: Cell::new(0),
        })
    }

    /// Runs the search for `checker` within `spent`'s budget, and makes the note if
    /// it finds a counterexample: every input up to a size first, then
    /// random ones of a growing size, a random counterexample shrunk
    /// (§5.1, §5.5).
    fn run_search(&self, checker: &Checker, spent: &Taken, log: &mut SearchLog) -> Option<String> {
        let g = &self.ev();
        let budget = spent.budget;
        log.hypotheses = checker.shown_hypotheses.clone();
        log.rejected_by = vec![0; checker.hypotheses];
        let mut inputs = Inputs::new(self, g, 4 * budget.inputs)
            .with_constants(checker.constants.clone())
            .with_texts(&checker.texts, &checker.own_texts)
            .with_chars(&checker.chars)
            .with_statement(&checker.stated);
        let mut plans = Vec::new();
        let mut taken = Vec::new();
        // Every parameter's, for running the statement on unknown ones.
        let mut all = Vec::new();
        let making = Making::listing(self, budget);
        let drawing = Making::drawing(self, budget);
        let planned = making.run(|| {
            for (name, ty) in checker.generated.iter().map(|&p| &checker.params[p]) {
                match inputs.plan(ty) {
                    Some(plan) => plans.push(plan),
                    None => {
                        log.out_of_scope = Some(format!("no inputs for `{name}`"));
                        return false;
                    }
                }
            }
            // Which of its sources each derived hypothesis takes.
            if checker.choices() > 0 {
                let nat = g.env.registry().data(Builtin::Nat);
                let nat = nat.and_then(|nat| inputs.plan(&Value::Data(nat, Vec::new().into())));
                let Some(nat) = nat else { return false };
                plans.extend(std::iter::repeat_n(nat, checker.choices()));
            }
            // For their sizes; a type with no inputs counts as size 0.
            for (p, (_, ty)) in checker.params.iter().enumerate() {
                if !checker.generated.contains(&p)
                    && let Some(plan) = inputs.plan(ty)
                {
                    taken.push((p, plan));
                }
            }
            if !checker.stated.is_empty() {
                for (_, ty) in &checker.params {
                    let plan = inputs.plan(ty);
                    all.push(plan.unwrap_or_else(|| inputs.unplanned()));
                }
            }
            true
        });
        if !planned {
            return None;
        }
        let inputs = inputs;
        let links = inputs.links(&plans, &checker.generated_together());
        // Phase 1: every input up to a size, in at most two fifths of the
        // budget.
        let (enumerated, largest, exhaustive) =
            making.run(|| inputs.enumerate(&plans, budget.inputs.div_ceil(2)));
        log.inputs = enumerated.len();
        log.enumerated_size = largest;
        log.exhaustive = exhaustive;
        let first = self.run_batch(
            checker,
            &enumerated,
            // One made of a pattern can have a number far above the sizes listed,
            // which says nothing of how far the search went.
            &|i| {
                let size = inputs.size_tuple(&plans, &enumerated[i]);
                Size {
                    total: size.total.min(largest),
                    ..size
                }
            },
            (spent, 2),
            true,
            log,
        )?;
        log.runner = Some(if first.fast {
            Runner::Fast
        } else {
            Runner::Reference
        });
        let mut found = first.found.map(|i| {
            let i = if checker.derived.is_empty() || checker.seeks_a_result() {
                i
            } else {
                let size = |input: &[Term]| inputs.size_tuple(&plans, input).total;
                let whole = |input: &[Term], full: &[Term]| {
                    taken.iter().fold(size(input), |total, &(p, plan)| {
                        let its = inputs.size_tuple(&[plan], std::slice::from_ref(&full[p]));
                        total.saturating_add(its.total)
                    })
                };
                let past = || spent.past(2);
                self.smallest_whole(checker, &enumerated, i, &size, &whole, &past)
            };
            (enumerated[i].clone(), first.fast, Phase::Enumerated)
        });
        // Phase 2: random inputs, in chunks drawn as they are needed, the
        // sizes sweeping from 1 to `RANDOM_SIZE` again and again, until
        // four fifths of the budget.
        let more = budget.inputs.saturating_sub(log.tried);
        if found.is_none() && !first.stopped && !exhaustive && !plans.is_empty() && more > 0 {
            let mut rng = Rng::new(Rng::seed_of(&format!(
                "{:?} {:?} {}",
                checker
                    .params
                    .iter()
                    .map(|(x, _)| x.to_string())
                    .collect::<Vec<_>>(),
                checker.shown_hypotheses,
                checker.shown_conclusion
            )));
            let before = log.tried;
            let mut drawn_so_far = 0;
            while drawn_so_far < more && !drawing.used_up() && !spent.past(4) {
                // Drawing them counts toward the same budget as running them:
                // past it, the batch would run none of them anyway (SW-900).
                // Each with the size it was drawn at.
                let chunk = RANDOM_CHUNK.min(more - drawn_so_far);
                let (random, drawn): (Vec<Vec<Term>>, Vec<usize>) = drawing.run(|| {
                    (drawn_so_far..drawn_so_far + chunk)
                        .take_while(|_| !spent.past(4))
                        .filter_map(|i| {
                            // Mostly small: a larger input costs more to run, and
                            // the hypotheses hold for fewer.
                            let sweep = i % RANDOM_SIZE;
                            let size = 1 + sweep * sweep / (RANDOM_SIZE - 1);
                            log.random_size = log.random_size.max(size);
                            let mut input = inputs.random_tuple(&plans, size, &mut rng)?;
                            inputs.link(&plans, &links, &mut input, &mut rng);
                            Some((input, size))
                        })
                        .unzip()
                });
                drawn_so_far += chunk;
                // A random input counts at its own size, but no more than it
                // was drawn at: a number at an edge is large, but no sign
                // that the search reached large inputs.
                let batch = self.run_batch(
                    checker,
                    &random,
                    &|i| {
                        let size = inputs.size_tuple(&plans, &random[i]);
                        Size {
                            total: size.total.min(drawn[i]),
                            ..size
                        }
                    },
                    (spent, 4),
                    true,
                    log,
                )?;
                if let Some(i) = batch.found {
                    found = Some((random[i].clone(), batch.fast, Phase::Random));
                }
                if batch.found.is_some() || batch.stopped {
                    break;
                }
            }
            log.random = log.tried - before;
        }
        log.no_values_of = inputs.without_values(&plans);
        log.few_values_of = inputs.with_few_values(&plans).filter(|_| !exhaustive);
        // Phase 3: what running the statement on inputs not known yet finds.
        if found.is_none() && !exhaustive && !all.is_empty() {
            let before = spent.steps();
            found = (self.narrow(checker, &inputs, &all, spent))
                .map(|input| (input, false, Phase::Narrowed));
            log.narrow_steps = spent.steps() - before;
        }
        // Nothing discarded: the hypotheses held for every input tried, so
        // for as large ones as were made (SW-903), if they were all run.
        if log.discarded == 0 && !log.cut_short && !checker.spent_all() {
            log.held_size = log.enumerated_size.max(log.random_size);
            log.held_shape = log.tried_shape;
        }
        log.results = checker.results.get();
        let (mut input, mut fast, phase) = found?;
        log.found_by = Some(phase);
        // That there is such an input is all that is asked.
        if checker.seeks_a_result() {
            log.found = Some(Vec::new());
            return None;
        }
        // Shrinking (§5.5): the first smaller input that is still a
        // counterexample, again and again, in what is left.
        if phase != Phase::Enumerated {
            let shrinking = Making::shrinking(spent);
            for _ in 0..SHRINK_ROUNDS {
                if spent.past(5) {
                    log.cut_short = true;
                    break;
                }
                let candidates: Vec<Vec<Term>> = shrinking.run(|| {
                    let smaller = inputs.shrink_tuple(&plans, &input).into_iter();
                    smaller
                        .flat_map(|new| {
                            let followed = inputs.follow(&plans, &links, &input, &new);
                            std::iter::once(new).chain(followed)
                        })
                        .collect()
                });
                let batch = self.run_batch(
                    checker,
                    &candidates,
                    &|_| Size::default(),
                    (spent, 5),
                    false,
                    log,
                )?;
                let Some(i) = batch.found else { break };
                input = candidates[i].clone();
                fast = batch.fast;
                log.shrinks += 1;
            }
        }
        let falsified = checker.hypotheses as u64 + 1;
        // With what the hypotheses' left sides give, which the reference
        // evaluator computes.
        let full = match self.complete(checker, &input) {
            Ok(Completed::Full(full)) => full,
            _ => return None,
        };
        // Confirmed by the reference evaluator, the trusted semantics.
        let confirmed = matches!(
            self.run_reference(checker, &full, CONFIRM_STEPS),
            Ok(Some(code)) if code == falsified
        );
        let bindings = self.show_inputs(checker, &inputs, &plans, &full);
        let input = full;
        if !confirmed {
            if fast {
                log.disagreed = true;
                return Some(format!(
                    "internal error: the fast runtime found a counterexample to this statement \
                     that the reference evaluator doesn't confirm ({}); please report it",
                    bindings.join(", ")
                ));
            }
            return None;
        }
        log.found = Some(bindings.clone());
        log.found_types = (checker.type_params.iter())
            .map(|(a, ty)| (a.to_string(), ty.clone()))
            .collect();
        let (text, listed_side) = self.counterexample_text(checker, &input, &bindings);
        log.listed_side = listed_side;
        Some(text)
    }

    /// An input that the statement is false at, by running its hypotheses and its
    /// conclusion on parameters not known yet, each of the plan in `plans`, and
    /// taking apart what they wait for (docs/proposals/counterexample-values.md),
    /// within [`Budget::narrow`]. It is for what the inputs made without looking
    /// at the statement don't meet: a text that a parser accepts, a number just
    /// past a bound.
    fn narrow(
        &self,
        checker: &Checker,
        inputs: &Inputs,
        plans: &[usize],
        spent: &Taken,
    ) -> Option<Vec<Term>> {
        let falsified = checker.hypotheses as u64 + 1;
        let left = spent.budget.steps.saturating_sub(spent.steps());
        let steps = spent.budget.narrow.min(left);
        if steps == 0 {
            return None;
        }
        let zero = || Term::Nat(Rc::new(BigUint::from(0u32)));
        let mut found = None;
        Making::within(self, steps).run(|| {
            inputs.falsify(plans, steps, &mut |values| {
                let mut input: Vec<Term> = Vec::new();
                for p in &checker.generated {
                    let Some(value) = &values[*p] else {
                        return false;
                    };
                    input.push(value.clone());
                }
                input.extend((0..checker.choices()).map(|_| zero()));
                let budget = &self.kernel.machine.budget;
                let before = budget.steps_so_far();
                let fails = match self.complete(checker, &input) {
                    Ok(Completed::Full(full)) => {
                        self.run_reference(checker, &full, REFERENCE_STEPS) == Ok(Some(falsified))
                    }
                    _ => false,
                };
                // Out of steps, the search ends at its next look.
                let _ = budget.take_in(budget.steps_so_far() - before);
                if fails {
                    found = Some(input);
                }
                fails
            })
        });
        found
    }

    /// Runs `checker` on each of `inputs`, on the fast runtime if it can,
    /// until one is a counterexample or `fifths` of the budget are used up; if `counted`, each is counted in `log`, the
    /// largest `size` of those the hypotheses held for is kept, and too
    /// many running out of steps stops it. `None` if the check was
    /// cancelled.
    fn run_batch(
        &self,
        checker: &Checker,
        inputs: &[Vec<Term>],
        size: &dyn Fn(usize) -> Size,
        (spent, fifths): (&Taken, u64),
        counted: bool,
        log: &mut SearchLog,
    ) -> Option<Batch> {
        let g = &self.ev();
        let falsified = checker.hypotheses as u64 + 1;
        let out_of_steps_limit = if checker.takes_by_choice() || checker.seeks_a_result() {
            // One is enough to make the inputs the other way, and to leave
            // it open whether there is a result.
            1
        } else {
            OUT_OF_STEPS
        };
        let mut found = None;
        let mut stopped = false;
        let mut cut_short = false;
        let mut in_a_row = 0;
        let mut each = |i: usize, result: Option<u64>, fast: u64| -> bool {
            spent.fast.set(spent.fast.get().saturating_add(fast));
            if counted {
                log.tried += 1;
                let size = size(i);
                log.tried_shape = log.tried_shape.max(size.shape);
                match result {
                    Some(code) if code < falsified - 1 => {
                        log.discarded += 1;
                        if let Some(n) = log.rejected_by.get_mut(code as usize) {
                            *n += 1;
                        }
                    }
                    None => log.out_of_steps += 1,
                    Some(code) if code > falsified => log.unanswered += 1,
                    Some(_) => {
                        log.held_size = log.held_size.max(size.total);
                        log.held_shape = log.held_shape.max(size.shape);
                    }
                }
            }
            if result == Some(falsified) {
                found = Some(i);
                return false;
            }
            let unknown = result.is_none_or(|code| code > falsified);
            in_a_row = if unknown { in_a_row + 1 } else { 0 };
            if counted
                && (in_a_row >= OUT_OF_STEPS_IN_A_ROW
                    || log.out_of_steps + log.unanswered >= out_of_steps_limit
                    || checker.spent_all())
            {
                stopped = true;
                return false;
            }
            if spent.past(fifths) {
                cut_short = true;
                return false;
            }
            true
        };
        let fast = match self.options.counterexample_runner {
            // A derived input is made on the reference evaluator, one at a
            // time, so its checker runs there too.
            Some(run)
                if !checker.params.is_empty()
                    && !inputs.is_empty()
                    && checker.derived.is_empty()
                    && checker.result_of.is_none() =>
            {
                run(g, self.options.limits, &checker.term, inputs, &mut each)
            }
            _ => false,
        };
        if !fast {
            for (i, input) in inputs.iter().enumerate() {
                // Cancelled: no answer.
                let result = match self.complete(checker, input).ok()? {
                    Completed::Full(full) => {
                        self.run_reference(checker, &full, REFERENCE_STEPS).ok()?
                    }
                    Completed::Rejected(index) => Some(index as u64),
                    Completed::NoAnswer => None,
                };
                if !each(i, result, 0) {
                    break;
                }
            }
        }
        if cut_short {
            log.cut_short = true;
        }
        Some(Batch {
            found,
            fast,
            stopped,
        })
    }

    /// The inputs are in order of `size`, which leaves out the parameters
    /// taken from hypotheses: with `b = c`, `(a, b) = (0, 1)` comes before
    /// `(1, 0)`, but `c` makes it the larger. So, given the first
    /// counterexample, `inputs[first]`, the one whose `whole` size, with
    /// those parameters, is smallest: the inputs after it are run while
    /// their size leaves room for a smaller whole, until `past`, and for as
    /// many steps as one input may take.
    fn smallest_whole(
        &self,
        checker: &Checker,
        inputs: &[Vec<Term>],
        first: usize,
        size: &dyn Fn(&[Term]) -> usize,
        whole: &dyn Fn(&[Term], &[Term]) -> usize,
        past: &dyn Fn() -> bool,
    ) -> usize {
        let falsified = checker.hypotheses as u64 + 1;
        let budget = &self.kernel.machine.budget;
        let before = budget.total_work();
        let mut best = (first, usize::MAX);
        for (i, input) in inputs.iter().enumerate().skip(first) {
            let spent = budget.total_work() - before;
            if size(input) >= best.1 || spent >= REFERENCE_STEPS || past() {
                break;
            }
            let full = match self.complete(checker, input) {
                Ok(Completed::Full(full)) => full,
                Ok(_) => continue,
                Err(()) => break,
            };
            let its = whole(input, &full);
            if its < best.1
                && self.run_reference(checker, &full, REFERENCE_STEPS) == Ok(Some(falsified))
            {
                best = (i, its);
            }
        }
        best.0
    }

    /// Every data parameter's value, from the ones drawn (`input`, the
    /// checker's `generated`) and the left sides of its derived hypotheses,
    /// each run on the reference evaluator within [`REFERENCE_STEPS`] and
    /// matched against its pattern. `Err` if the check was cancelled.
    fn complete(&self, checker: &Checker, input: &[Term]) -> Result<Completed, ()> {
        if checker.derived.is_empty() {
            return Ok(Completed::Full(input.to_vec()));
        }
        let g = &self.ev();
        let mut full: Vec<Option<Term>> = vec![None; checker.params.len()];
        for (drawn, &p) in input.iter().zip(&checker.generated) {
            full[p] = Some(drawn.clone());
        }
        let mut choices = input[checker.generated.len()..].iter();
        for derived in &checker.derived {
            let sources = &derived.sources;
            let choice = match sources.choice() {
                true => choices.next(),
                false => None,
            };
            // A binder with no value yet is one the left side doesn't
            // mention: a parameter this or a later hypothesis gives, or a
            // proof, which nothing computes on.
            let applied = |f: &Term, full: &[Option<Term>]| {
                derived.binders.iter().fold(f.clone(), |f, b| {
                    let argument = match b {
                        Binder::Data(p) => full[*p].clone().unwrap_or(Term::Refl),
                        Binder::Proof => Term::Refl,
                    };
                    Term::app(f, argument)
                })
            };
            let _op = g.machine.budget.operation(Limits {
                work: REFERENCE_STEPS,
                ..self.options.limits
            });
            let counted = g.machine.budget.count_number_words(true);
            let mut run = || {
                let elements = match &sources.among {
                    None => Vec::new(),
                    Some((list, _)) => match elements(g, eval(g, &[], &applied(list, &full))?)? {
                        Some(elements) => elements,
                        None => return Ok(None),
                    },
                };
                // Counted round them, so that every number is a choice.
                let at = match (choice, sources.known.len() + elements.len()) {
                    (_, 0) => return Ok(Some(false)),
                    (Some(Term::Nat(choice)), count) => {
                        let at = &**choice % BigUint::from(count);
                        usize::try_from(at).expect("less than the count")
                    }
                    _ => 0,
                };
                let (source, element) = match (sources.known.get(at), &sources.among) {
                    (Some(source), _) => (source, None),
                    (None, Some((_, source))) => {
                        (source, elements.into_iter().nth(at - sources.known.len()))
                    }
                    (None, None) => return Ok(Some(false)),
                };
                let mut value = eval(g, &[], &applied(&source.left, &full))?;
                if let Some(element) = element {
                    value = apply(g, value, element)?;
                }
                pattern_match(g, &source.pattern, value, &mut full)
            };
            let matched = match run() {
                // A definition by well-founded recursion computes only with
                // proofs erased, as a program runs. A value with a proof in
                // it isn't data then, so it's still no answer.
                Ok(None) => {
                    let _erasing = g.machine.erasure.running();
                    run()
                }
                matched => matched,
            };
            g.machine.budget.count_number_words(counted);
            match matched {
                Ok(Some(true)) => {}
                Ok(Some(false)) => return Ok(Completed::Rejected(derived.index)),
                Ok(None) => return Ok(Completed::NoAnswer),
                Err(ResourceError::Cancelled) => return Err(()),
                Err(_) => return Ok(Completed::NoAnswer),
            }
        }
        Ok(match full.into_iter().collect::<Option<Vec<Term>>>() {
            Some(full) => Completed::Full(full),
            None => Completed::NoAnswer,
        })
    }

    /// The numbers over [`RANDOM_SIZE`] written in `parts`, in the bodies of
    /// the program's definitions they reach and in the fields of its types (not
    /// the library's), each with the number before and after it; and the texts
    /// of up to [`MAX_TEXT_CHARS`] characters, and the characters, written or
    /// matched against alone. At most [`MAX_CONSTANTS`] of each, from at most
    /// [`MAX_CONSTANT_DEFS`] definitions and types, the statement's own first.
    fn constants<'t>(
        &self,
        parts: impl Iterator<Item = &'t Term>,
    ) -> (Vec<BigUint>, Vec<String>, Vec<char>) {
        let g = &self.ev();
        let char_ = g.env.registry().data(Builtin::Char);
        let mut chars: Vec<char> = Vec::new();
        let mut char = |c: char| {
            if chars.len() < MAX_CONSTANTS && !chars.contains(&c) {
                chars.push(c);
            }
        };
        let floor = BigUint::from(RANDOM_SIZE);
        let mut found: Vec<BigUint> = Vec::new();
        let mut texts: Vec<String> = Vec::new();
        let mut seen: Vec<DefId> = Vec::new();
        let mut types: Vec<stitchwort_core::DataId> = Vec::new();
        let mut pending: Vec<Rc<Term>> = parts.map(|t| Rc::new(t.clone())).collect();
        pending.reverse();
        let mut text = |text: String| {
            if (1..=MAX_TEXT_CHARS).contains(&text.chars().count())
                && texts.len() < MAX_CONSTANTS
                && !texts.contains(&text)
            {
                texts.push(text);
            }
        };
        while let Some(term) = pending.pop() {
            matched_texts(g, &term, &mut |matched| {
                let mut alone = matched.chars();
                if let (Some(c), None) = (alone.next(), alone.next()) {
                    char(c);
                }
                text(matched);
            });
            for (t, _) in term.subterms() {
                let mut number = |n: &BigUint| {
                    if *n > floor && found.len() < MAX_CONSTANTS && !found.contains(n) {
                        found.push(n.clone());
                    }
                };
                let mut code = |term: &Term| {
                    if let Term::Nat(code) = term.strip_loc()
                        && let Some(c) = u32::try_from(&**code).ok().and_then(char::from_u32)
                    {
                        char(c);
                    }
                };
                let code_of_one =
                    |t: &Term| matches!(t.strip_loc(), Term::Proj(d, 0, _) if Some(*d) == char_);
                match t {
                    Term::Nat(n) => number(n),
                    Term::Ctor(d, _, fields) if Some(*d) == char_ => {
                        fields.iter().take(1).for_each(|f| code(f));
                    }
                    // `c == '|'` compares the characters' codes.
                    Term::App(first, b, _) => {
                        if let Term::App(_, a, _) = first.strip_loc() {
                            if code_of_one(a) {
                                code(b);
                            } else if code_of_one(b) {
                                code(a);
                            }
                        }
                    }
                    Term::NumCase(_, arms, _) => arms.iter().for_each(|arm| number(&arm.value)),
                    Term::Chars(chars) => text(chars.as_slice().iter().collect()),
                    Term::Data(id, _)
                        if seen.len() + types.len() < MAX_CONSTANT_DEFS && !types.contains(id) =>
                    {
                        let data = g.data(*id);
                        if !data.path().starts_with("Std.") {
                            types.push(*id);
                            for (_, ty) in data.ctors().iter().flat_map(|c| &c.fields) {
                                pending.insert(0, Rc::new(ty.clone()));
                            }
                        }
                    }
                    Term::Def(id)
                        if seen.len() + types.len() < MAX_CONSTANT_DEFS && !seen.contains(id) =>
                    {
                        seen.push(*id);
                        let def = g.def(*id);
                        if !def.name().starts_with("Std.")
                            && let Some(body) = def.computing_body()
                        {
                            pending.insert(0, Rc::clone(body));
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut out: Vec<BigUint> = Vec::new();
        for n in found {
            for near in [n.clone() - 1u32, n.clone(), n + 1u32] {
                if !out.contains(&near) {
                    out.push(near);
                }
            }
        }
        (out, texts, chars)
    }

    /// The texts that `parts` and the definitions of the program they reach, not
    /// the library's, write or match against, the nearest first: at most
    /// [`MAX_CONSTANTS`] of up to [`MAX_TEXT_CHARS`] characters, from at most
    /// [`MAX_CONSTANT_DEFS`] definitions.
    fn own_texts<'t>(&self, parts: impl Iterator<Item = &'t Term>) -> Vec<String> {
        let g = &self.ev();
        let mut texts: Vec<String> = Vec::new();
        let mut seen: Vec<DefId> = Vec::new();
        let mut pending: VecDeque<Rc<Term>> = parts.map(|t| Rc::new(t.clone())).collect();
        while let Some(term) = pending.pop_front() {
            let mut add = |text: String| {
                let fits = (1..=MAX_TEXT_CHARS).contains(&text.chars().count());
                if fits && texts.len() < MAX_CONSTANTS && !texts.contains(&text) {
                    texts.push(text);
                }
            };
            matched_texts(g, &term, &mut add);
            for (part, _) in term.subterms() {
                match part {
                    Term::Chars(chars) => add(chars.as_slice().iter().collect()),
                    Term::Def(id) if seen.len() < MAX_CONSTANT_DEFS && !seen.contains(id) => {
                        let def = g.def(*id);
                        if !def.path().starts_with("Std.")
                            && let Some(body) = def.computing_body()
                        {
                            seen.push(*id);
                            pending.push_back(Rc::clone(body));
                        }
                    }
                    _ => {}
                }
            }
        }
        texts
    }

    /// `checker` applied to `input` on the reference evaluator, within
    /// `steps`: its result, `None` if it didn't finish, `Err` if the check
    /// was cancelled. Where the search runs a computation, a result of the
    /// kind sought stands for a false conclusion, so that it ends the
    /// search; and in a search for a bad result the number after that says
    /// that the end depends on a response.
    fn run_reference(
        &self,
        checker: &Checker,
        input: &[Term],
        steps: u64,
    ) -> Result<Option<u64>, ()> {
        let code = self.run_checker(checker, input, steps)?;
        let held = checker.hypotheses as u64;
        let Some(computation) = checker.result_of.as_ref().filter(|_| code == Some(held)) else {
            return Ok(code);
        };
        let budget = &self.kernel.machine.budget;
        let before = budget.total_work();
        let run = || {
            let end = self.run_computation(checker, computation, input, steps, true)?;
            Ok(match (end, &checker.claim) {
                (End::NoResult, _) => Some(held),
                (End::Result { .. }, None) => Some(held + 1),
                (End::Unknown, None) => None,
                (End::Unknown, Some(_)) => Some(held + 2),
                (End::Result { value, responses }, Some(claim)) => {
                    checker.results.set(checker.results.get() + 1);
                    match self.fails(claim, input, value, steps)? {
                        Some(false) => Some(held),
                        // A statement about every response of a type with no
                        // values is true.
                        Some(true) if self.all_have_values(&responses, steps) => Some(held + 1),
                        _ => Some(held + 2),
                    }
                }
            })
        };
        let result = run();
        let spent = budget.total_work().saturating_sub(before);
        checker.spent.set(checker.spent.get().saturating_add(spent));
        match result {
            Ok(code) => Ok(code),
            Err(ResourceError::Cancelled) => Err(()),
            Err(_) => Ok(None),
        }
    }

    /// Runs `computation` at `input` within `steps`, with proofs erased, as
    /// a program runs, if `erasing`.
    fn run_computation(
        &self,
        checker: &Checker,
        computation: &Computation,
        input: &[Term],
        steps: u64,
        erasing: bool,
    ) -> Result<End, ResourceError> {
        let g = &self.ev();
        let done = g.env.registry().ctor(Builtin::Done).map(|(_, c)| c);
        let env = self.binders_at(checker, input);
        let _op = g.machine.budget.operation(Limits {
            work: steps,
            ..self.options.limits
        });
        let responses = eval(g, &env, &computation.res)?;
        let counted = g.machine.budget.count_number_words(true);
        // Types aren't computed so: they would be erased.
        let as_run = |f: &dyn Fn() -> Result<Value, ResourceError>| {
            let _erasing = erasing.then(|| g.machine.erasure.running());
            f()
        };
        let run = || {
            let mut comp = as_run(&|| force(g, eval(g, &env, &computation.comp)?))?;
            // The types of the responses so far, each response a variable.
            let mut given: Vec<Value> = Vec::new();
            loop {
                let Value::Ctor(_, c, parts) = comp else {
                    return Ok(End::Unknown);
                };
                if Some(c) == done {
                    return Ok(match &parts[..] {
                        [value] => End::Result {
                            value: value.clone(),
                            responses: given,
                        },
                        _ => End::Unknown,
                    });
                }
                let [operation, rest] = &parts[..] else {
                    return Ok(End::Unknown);
                };
                let response = force(g, apply(g, responses.clone(), operation.clone())?)?;
                if matches!(&response, Value::Data(d, _) if g.data(*d).ctors().is_empty()) {
                    return Ok(End::NoResult);
                }
                let level = given.len();
                given.push(response);
                comp = as_run(&|| force(g, apply(g, rest.clone(), Value::var_unmarked(level))?))?;
            }
        };
        let end = run();
        g.machine.budget.count_number_words(counted);
        end
    }

    /// Whether `claim` is false of the result `value` at `input`, run as
    /// the checker is; `None` if that depends on a response in `value`.
    fn fails(
        &self,
        claim: &Claim,
        input: &[Term],
        value: Value,
        steps: u64,
    ) -> Result<Option<bool>, ResourceError> {
        let g = &self.ev();
        let _op = g.machine.budget.operation(Limits {
            work: steps,
            ..self.options.limits
        });
        let _erasing = g.machine.erasure.running();
        let counted = g.machine.budget.count_number_words(true);
        let run = || {
            let mut fails = eval(g, &[], &claim.fails)?;
            for binder in &claim.binders {
                let argument = match binder {
                    Binder::Data(p) => eval(g, &[], &input[*p])?,
                    Binder::Proof => stitchwort_core::erase::erased(),
                };
                fails = apply(g, fails, argument)?;
            }
            force(g, apply(g, fails, value)?)
        };
        let result = run();
        g.machine.budget.count_number_words(counted);
        Ok(match result? {
            Value::Nat(k) => Some(*k != BigUint::from(0u32)),
            Value::Ctor(_, 0, _) => Some(false),
            _ => None,
        })
    }

    /// Whether each of `types`, those of the responses to the operations a
    /// computation performed, surely has a value: one that is made here. A
    /// type that depends on an earlier response is taken to have none.
    fn all_have_values(&self, types: &[Value], steps: u64) -> bool {
        let g = &self.ev();
        let _op = g.machine.budget.operation(Limits {
            work: steps,
            ..self.options.limits
        });
        let mut inputs = Inputs::new(self, g, MAX_INPUTS);
        types.iter().enumerate().all(|(level, ty)| {
            let closed =
                quote_internal(g, level, ty).is_ok_and(|ty| !(0..level).any(|ix| ty.mentions(ix)));
            closed
                && (inputs.plan(ty)).is_some_and(|plan| !inputs.enumerate(&[plan], 1).0.is_empty())
        })
    }

    /// The values of the statement's binders at `input`: the inputs, and
    /// what the checker fixed.
    fn binders_at(&self, checker: &Checker, input: &[Term]) -> Vec<Value> {
        let g = &self.ev();
        let mut env: Vec<Value> = Vec::new();
        for slot in &checker.slots {
            let _op = g.machine.budget.operation(Limits {
                work: CONFIRM_STEPS,
                ..self.options.limits
            });
            let value = match slot {
                Slot::Input(i) => eval(g, &env, &input[*i]),
                Slot::Fixed(term) => eval(g, &env, term),
                Slot::Proof => Ok(stitchwort_core::erase::erased()),
            };
            env.push(value.unwrap_or_else(|_| stitchwort_core::erase::erased()));
        }
        env
    }

    /// The checker's own number for `input` ([`Elaborator::run_reference`]).
    fn run_checker(
        &self,
        checker: &Checker,
        input: &[Term],
        steps: u64,
    ) -> Result<Option<u64>, ()> {
        let g = &self.ev();
        let _op = g.machine.budget.operation(Limits {
            work: steps,
            ..self.options.limits
        });
        let _erasing = g.machine.erasure.running();
        let call = input
            .iter()
            .fold(checker.term.clone(), |f, a| Term::app(f, a.clone()));
        // A step per word of a big number, so that the steps bound the
        // input's time and memory, as on the fast runtime (SW-907).
        let counted = g.machine.budget.count_number_words(true);
        let result = eval(g, &[], &call).and_then(|v| force(g, v));
        g.machine.budget.count_number_words(counted);
        match result {
            Ok(Value::Nat(k)) => Ok(u64::try_from(k.as_ref().clone()).ok()),
            Ok(Value::Ctor(_, 0, _)) => Ok(Some(0)),
            Ok(_) => Ok(None),
            Err(stitchwort_core::ResourceError::Cancelled) => Err(()),
            Err(_) => Ok(None),
        }
    }

    /// Each input as `name = value`. A map is shown as the `Map.fromList`
    /// it was made by, and a `Fin` as its number, rather than as their
    /// values. With them, in the statement's order, the functions and
    /// properties of its instance.
    fn show_inputs(
        &self,
        checker: &Checker,
        inputs: &Inputs,
        plans: &[usize],
        input: &[Term],
    ) -> Vec<String> {
        let g = &self.ev();
        let mut shown: Vec<String> = checker
            .params
            .iter()
            .zip(input)
            .enumerate()
            .map(|(p, ((name, _), term))| {
                // A derived parameter has no plan: its value as it is.
                let plan = (checker.generated.iter().position(|&q| q == p)).map(|k| plans[k]);
                let shown = if let Some(plan) = plan.filter(|plan| inputs.shown_as_term(*plan)) {
                    let term = inputs.shown(plan, term);
                    let short = || {
                        shown::cut(&stitchwort_core::pretty::term_for_message_in(
                            g,
                            self,
                            &[],
                            &term,
                        ))
                    };
                    self.shown_data(&term).unwrap_or_else(short)
                } else {
                    self.show_closed(term)
                };
                format!("{name} = {shown}")
            })
            .collect();
        // From the last, so that the places of those before stay right.
        for (before, name, function) in checker.made.iter().rev() {
            shown.insert(*before, format!("{name} = {}", shown::cut(function)));
        }
        shown
    }

    /// A closed term's value, printed and cut.
    fn show_closed(&self, term: &Term) -> String {
        let g = &self.ev();
        let _op = g.machine.budget.operation(Limits {
            size: shown::SHOWN_NODES,
            work: CONFIRM_STEPS,
            ..self.options.limits
        });
        // In full first, so a `Float` keeps the proof it prints by.
        if let Ok(t) = eval(g, &[], term).and_then(|v| quote_internal(g, 0, &v))
            && is_data(&t)
        {
            let short = || cut(stitchwort_core::pretty::term_in(g, self, &[], &t));
            return self.shown_data(&t).unwrap_or_else(short);
        }
        let _erasing = g.machine.erasure.running();
        self.shown_value(eval(g, &[], term).ok()).0
    }

    /// An input too long to show in full, without the proofs in it: as much of
    /// it, from the start, as [`shown::SHOWN_INPUT`] has room for. `None` for a
    /// number, for one that is short enough, and where messages are in full.
    fn shown_data(&self, term: &Term) -> Option<String> {
        if stitchwort_core::pretty::full_terms() {
            return None;
        }
        let g = &self.ev();
        let full = stitchwort_core::pretty::term_in(g, self, &[], term);
        let long = full.chars().count() > shown::SHOWN && !shown::is_number(&full, false);
        long.then(|| {
            let data = stitchwort_core::pretty::data_in(g, self, term);
            shown::cut_to(&data, shown::SHOWN_INPUT)
        })
    }

    /// A value printed and cut, and its term.
    fn shown_value(&self, value: Option<Value>) -> (String, Option<Term>) {
        let g = &self.ev();
        let Some(value) = value else {
            return ("…".to_string(), None);
        };
        match quote_internal(g, 0, &value) {
            Ok(t) => (
                cut(stitchwort_core::pretty::term_in(g, self, &[], &t)),
                Some(t),
            ),
            Err(_) => ("… (too large to show)".to_string(), None),
        }
    }

    /// The result of `computation` at `input`, printed and cut. `None` if
    /// what an operation answers is part of it.
    fn shown_result(
        &self,
        checker: &Checker,
        computation: &Computation,
        input: &[Term],
    ) -> Option<String> {
        let g = &self.ev();
        // In full first, as a side of an equation is.
        [false, true].into_iter().find_map(|erasing| {
            let end = self.run_computation(checker, computation, input, CONFIRM_STEPS, erasing);
            let Ok(End::Result { value, responses }) = end else {
                return None;
            };
            let _op = g.machine.budget.operation(Limits {
                size: shown::SHOWN_NODES,
                work: CONFIRM_STEPS,
                ..self.options.limits
            });
            let _erasing = erasing.then(|| g.machine.erasure.running());
            let level = responses.len();
            let term = quote_internal(g, level, &value).ok()?;
            let own = !(0..level).any(|ix| term.mentions(ix));
            (own && (erasing || is_data(&term)))
                .then(|| shown::cut(&stitchwort_core::pretty::term_in(g, self, &[], &term)))
        })
    }

    /// The note for a confirmed counterexample (§9.1), and whether it shows
    /// a side that is a list of texts one to a line.
    fn counterexample_text(
        &self,
        checker: &Checker,
        input: &[Term],
        bindings: &[String],
    ) -> (String, bool) {
        let g = &self.ev();
        let mut listed_side = false;
        let mut text = String::from("this statement is false");
        if !checker.type_params.is_empty() {
            let at: Vec<String> = checker
                .type_params
                .iter()
                .map(|(a, ty)| format!("{a} := {ty}"))
                .collect();
            text.push_str(&format!(" (with {})", at.join(", ")));
        }
        if bindings.is_empty() {
            text.push(':');
        } else {
            text.push_str("; a counterexample:");
            for binding in bindings {
                text.push_str(&format!("\n  {binding}"));
            }
        }
        for hypothesis in &checker.shown_hypotheses {
            text.push_str(&format!("\n`{}` holds", shown::cut(hypothesis)));
        }
        text.push_str(&format!(
            "\n`{}` is false",
            shown::cut(&checker.shown_conclusion)
        ));
        // With bindings, what follows are values at that instance, not
        // expressions in the bound variables.
        let at = if bindings.is_empty() {
            ""
        } else {
            " at those values"
        };
        if let (Some(claim), Some(computation)) = (&checker.claim, &checker.result_of)
            && let Some(result) = self.shown_result(checker, computation, input)
        {
            let computation = shown::cut(&claim.computation);
            text.push_str(&format!("{at}: `{computation}` gives {result}"));
        }
        if let Some((left, right)) = &checker.sides {
            // The sides' values at the counterexample, each in its own
            // operation with a small limit on what's shown.
            let env = self.binders_at(checker, input);
            // Each side in full first: its value is data then, unless it
            // calls something that only computes when proofs are erased (a
            // definition by well-founded recursion), and then erased, as a
            // program runs.
            let side = |term: &Term| {
                let limits = Limits {
                    size: shown::SHOWN_NODES,
                    work: CONFIRM_STEPS,
                    ..self.options.limits
                };
                let in_full = {
                    let _op = g.machine.budget.operation(limits);
                    eval(g, &env, term).and_then(|v| quote_internal(g, 0, &v))
                };
                if let Ok(t) = in_full
                    && is_data(&t)
                {
                    let _op = g.machine.budget.operation(limits);
                    return (
                        cut(stitchwort_core::pretty::term_in(g, self, &[], &t)),
                        Some(t),
                    );
                }
                let _op = g.machine.budget.operation(limits);
                let _erasing = g.machine.erasure.running();
                self.shown_value(eval(g, &env, term).ok())
            };
            let (left, left_term) = side(left);
            let (right, right_term) = side(right);
            let (mut left, mut right) = (left, right);
            shown::numbers_apart(&mut [&mut left, &mut right]);
            // A list of texts too long for the line, one text to a line
            // under its side's label.
            let mut listed = |shown: String, term: &Option<Term>| {
                let texts = (term.as_ref()).and_then(|t| shown::texts_listed(g, t, shown::SHOWN));
                match texts {
                    Some(texts) => {
                        listed_side = true;
                        texts.replace("\n  ", "\n      ")
                    }
                    None => shown,
                }
            };
            let (left, right) = (listed(left, &left_term), listed(right, &right_term));
            let difference = match (&left_term, &right_term) {
                (Some(l), Some(r)) => shown::first_difference_in(g, Some(self), l, r),
                _ => None,
            };
            text.push_str(&format!("{at}:"));
            // Two sides cut off before they differ say nothing beside where
            // they do.
            if difference.is_none() || left != right || !left.ends_with('…') {
                text.push_str(&format!("\n  left:  {left}\n  right: {right}"));
            }
            if let Some(difference) = difference {
                text.push_str(&format!("\n  {difference}"));
            }
        }
        (text, listed_side)
    }
}

/// `text`, cut to the length a value is shown at, unless it is a number: that is
/// shortened with the others of its message ([`shown::numbers_apart`]).
fn cut(text: String) -> String {
    match shown::is_number(&text, false) {
        true => text,
        false => shown::cut(&text),
    }
}

/// `Effect.Always`, as the type of the fact that `Effect.bindAlways` takes:
/// of its parameters, the one whose type is an application of a definition.
fn always(g: &stitchwort_core::Ev) -> Option<DefId> {
    let bind = g.env.registry().def(Builtin::BindAlways)?;
    let mut ty = g.def(bind).ty().strip_loc();
    while let Term::Pi(_, _, dom, cod, _) = ty {
        if let (Term::Def(id), [_, ..]) = (dom.spine().0, dom.spine().1.as_slice()) {
            return Some(*id);
        }
        ty = cod.strip_loc();
    }
    None
}

/// The texts that `body`, a definition's, matches against (`| "EUR" => …`, `|
/// "no. " ++ rest => …`), which it does a character at a time. Of texts that
/// begin alike, the longest.
fn matched_texts(g: &stitchwort_core::Ev, body: &Term, found: &mut dyn FnMut(String)) {
    let registry = g.env.registry();
    let is_char = |term: &Term| matches!(term.strip_loc(), Term::Case(_, d, _) if registry.is_data(Builtin::Char, *d));
    // Each part of the case tree still to read, the characters matched on the
    // way there, and whether it is what follows one's constructor.
    let mut pending = vec![(body, String::new(), false)];
    while let Some((term, so_far, in_char)) = pending.pop() {
        match term.strip_loc() {
            Term::Lam(_, _, body, _) => pending.push((body, so_far, false)),
            Term::Case(_, d, branches) => {
                let bodies = || branches.iter().filter_map(|b| b.body.as_deref());
                let goes_on = registry.is_data(Builtin::List, *d) && bodies().any(is_char);
                if is_char(term) || goes_on {
                    pending.extend(bodies().map(|b| match is_char(term) || is_char(b) {
                        true => (b, so_far.clone(), is_char(term)),
                        false => (b, String::new(), false),
                    }));
                } else {
                    if !so_far.is_empty() {
                        found(so_far);
                    }
                    pending.extend(bodies().map(|b| (b, String::new(), false)));
                }
            }
            Term::NumCase(_, arms, default) => {
                pending.push((default, String::new(), false));
                for arm in arms.iter().rev() {
                    let c = (u32::try_from(&*arm.value).ok())
                        .filter(|_| in_char)
                        .and_then(char::from_u32);
                    let so_far = c.map_or_else(String::new, |c| format!("{so_far}{c}"));
                    pending.push((&arm.body, so_far, false));
                }
            }
            _ if !so_far.is_empty() => found(so_far),
            _ => {}
        }
    }
}

/// The most numbers, and the most texts, [`Elaborator::constants`] collects, and
/// the most definitions and types it reads them from: a search is a few thousand
/// inputs, so a handful of numbers, each drawn often, is what it can use.
const MAX_CONSTANTS: usize = 16;
const MAX_CONSTANT_DEFS: usize = 64;

/// The longest text it collects: a longer one is a file's contents or a
/// message, and would make every input with it slow to run.
const MAX_TEXT_CHARS: usize = 40;

/// Adds to `derived` what the hypothesis `prop`, numbered `index` and under
/// `binders`, gives parameters by: each part of a `P ∧ Q` that does, or it
/// whole. If nothing decides it, it holds only by how they are taken, so
/// every part must give some. Returns whether anything was added.
fn derive(
    g: &stitchwort_core::Ev,
    prop: &Term,
    index: usize,
    binders: &[Binder],
    derived: &mut Vec<Derived>,
    decided: bool,
) -> bool {
    let before = derived.len();
    for part in parts(g, Builtin::And, prop) {
        match sources(g, part, binders, derived, decided) {
            Some(sources) => derived.push(Derived {
                decided,
                index,
                binders: binders.to_vec(),
                sources,
            }),
            None if decided => {}
            None => {
                derived.truncate(before);
                break;
            }
        }
    }
    derived.len() > before
}

/// The propositions `prop` joins with `connective`, `∧` or `∨`, left to
/// right.
fn parts<'t>(g: &stitchwort_core::Ev, connective: Builtin, prop: &'t Term) -> Vec<&'t Term> {
    let mut parts = Vec::new();
    let mut pending = vec![prop];
    while let Some(prop) = pending.pop() {
        match prop.strip_loc() {
            Term::Data(d, sides) if g.env.registry().is_data(connective, *d) => {
                pending.extend(sides.iter().rev().map(|side| &**side));
            }
            prop => parts.push(prop),
        }
    }
    parts
}

/// Where `prop` lets parameters be taken from: an equation
/// ([`derivation`]), a membership in a computed list
/// ([`element_derivation`]), or any of several joined by `∨`, which is what
/// `x ∈ [a, ..f xs]` computes to. Each of those must give the same
/// parameters, or be false: a case left out would never be tried.
fn sources(
    g: &stitchwort_core::Ev,
    prop: &Term,
    binders: &[Binder],
    earlier: &[Derived],
    decided: bool,
) -> Option<Sources> {
    let mut found = Sources {
        known: Vec::new(),
        among: None,
    };
    let cases = parts(g, Builtin::Or, prop);
    let several = cases.len() > 1;
    // As for a list ([`element_derivation`]): where nothing is computed, the
    // values made are small enough to be the same, if they can be compared.
    let computed = |t: &Term| t.subterms().any(|(t, _)| matches!(t, Term::Def(_)));
    if several && decided && !cases.iter().any(|case| computed(case)) {
        return None;
    }
    for case in cases {
        if several && refuted(g, case, binders) {
            continue;
        }
        if let Some(source) = derivation(case, binders, earlier, decided, None) {
            found.known.push(source);
        } else if found.among.is_none() {
            found.among = Some(element_derivation(g, case, binders, earlier, decided)?);
        } else {
            return None;
        }
    }
    let sorted = |source: &Source| {
        let mut given = Vec::new();
        source.pattern.parameters(&mut given);
        given.sort_unstable();
        given
    };
    let mut given = found.all().map(sorted);
    let first = given.next()?;
    if given.any(|other| other != first) {
        return None;
    }
    drop(given);
    Some(found)
}

/// Whether `prop` is `Void`, or an equation between two constructors that
/// differ.
fn refuted(g: &stitchwort_core::Ev, prop: &Term, binders: &[Binder]) -> bool {
    match prop.strip_loc() {
        Term::Data(d, _) => g.env.registry().is_data(Builtin::Void, *d),
        Term::Eq(_, left, right) => pattern_of(left, binders, &|_, _| false, true, &mut Vec::new())
            .is_some_and(|pattern| clashes(&pattern, right)),
        _ => false,
    }
}

/// For a hypothesis `prop` under `binders`, if one of its sides is made of
/// constructors and data parameters that the other side doesn't mention:
/// the other side, as a function of the binders, and the pattern of this
/// one. The right side is tried first.
///
/// A parameter that an earlier derivation (`earlier`) gives, or computes
/// with, isn't one this can give. If the hypothesis is `decided`, such a
/// parameter, and any other part of the side, matches anything, as the
/// decision is still run, and the pattern gives at least one parameter;
/// else the pattern must be the whole side. Nor can this give a parameter
/// that `list`, under all the binders but the last, mentions.
fn derivation(
    prop: &Term,
    binders: &[Binder],
    earlier: &[Derived],
    decided: bool,
    list: Option<&Term>,
) -> Option<Source> {
    let Term::Eq(_, left, right) = prop.strip_loc() else {
        return None;
    };
    let depth = binders.len();
    [(left, right), (right, left)]
        .into_iter()
        .find_map(|(computed, side)| {
            let mut bound = Vec::new();
            let free = |p: usize, level: usize| {
                !computed.mentions(depth - 1 - level)
                    && !list.is_some_and(|list| list.mentions(depth - 2 - level))
                    && !earlier
                        .iter()
                        .any(|d| d.sources.parameters().contains(&p) || d.computes_with(level))
            };
            let pattern = pattern_of(side, binders, &free, decided, &mut bound)?;
            // One the two sides' constructors refute (`n + 1 = 0`) holds for
            // no `n`: made and refuted, each `n` tried counts, where taking
            // `n` would leave nothing to try.
            if decided && (bound.is_empty() || clashes(&pattern, computed)) {
                return None;
            }
            Some(Source {
                left: under(depth, computed),
                pattern,
            })
        })
}

/// `term` under `depth` lambdas.
fn under(depth: usize, term: &Term) -> Term {
    (0..depth).fold(term.clone(), |body, _| {
        Term::Lam(
            "_".into(),
            Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        )
    })
}

/// What `x ∈ xs` computes to for a list not known: `List.Any (y => y = x)
/// xs`. By its full name, which is its identity.
const LIST_ANY: &str = "Std.List.Any";

/// [`derivation`] for a hypothesis `List.Any (y => e = C x) xs` (`C x ∈ xs`
/// is `e = y`): `xs` as a function of the binders, and `e = C x` with `e` a
/// function of the binders and an element `y`. A parameter made at
/// random is almost never in a list that a query or a filter gave, where
/// one taken from it always is.
///
/// Only where `xs` is computed. A parameter itself, or a field of one, is a
/// list the search makes, small enough at first for its elements to be made
/// too, and the fast runtime can then run it.
fn element_derivation(
    g: &stitchwort_core::Ev,
    prop: &Term,
    binders: &[Binder],
    earlier: &[Derived],
    decided: bool,
) -> Option<(Term, Source)> {
    let Term::App(any, list, Icit::Explicit) = prop.strip_loc() else {
        return None;
    };
    let Term::App(head, test, Icit::Explicit) = any.strip_loc() else {
        return None;
    };
    let mut head = head.strip_loc();
    while let Term::App(f, _, Icit::Implicit) = head {
        head = f.strip_loc();
    }
    let Term::Def(id) = head else { return None };
    let Term::Lam(_, _, holds, _) = test.strip_loc() else {
        return None;
    };
    let computed = list.subterms().any(|(t, _)| matches!(t, Term::Def(_)));
    if &**g.def(*id).path() != LIST_ANY || !computed {
        return None;
    }
    let mut inside = binders.to_vec();
    // The element: like a proof, no parameter to give.
    inside.push(Binder::Proof);
    let source = derivation(holds, &inside, earlier, decided, Some(list))?;
    Some((under(binders.len(), list), source))
}

/// The elements of `list`, if it computes to a list.
fn elements(g: &stitchwort_core::Ev, list: Value) -> Result<Option<Vec<Value>>, ResourceError> {
    let mut elements = Vec::new();
    let mut rest = list;
    loop {
        match expand_step(g, force(g, rest)?) {
            Value::Ctor(_, 1, parts) if parts.len() == 2 => {
                elements.push(parts[0].clone());
                rest = parts[1].clone();
            }
            Value::Ctor(_, 0, parts) if parts.is_empty() => return Ok(Some(elements)),
            _ => return Ok(None),
        }
    }
}

/// Whether `term`'s own constructors rule out `pattern`.
fn clashes(pattern: &Pattern, term: &Term) -> bool {
    // What each part to come is compared with: `None` inside a part of
    // `term` that isn't a constructor's.
    let mut pending = vec![Some(term)];
    for part in &pattern.0 {
        let against = pending.pop().flatten().map(Term::strip_loc);
        let Part::Ctor(_, c, fields) = part else {
            continue;
        };
        match against {
            Some(Term::Ctor(_, at, arguments)) => {
                if c != at {
                    return true;
                }
                pending.extend((0..*fields).rev().map(|i| arguments.get(i).map(|a| &**a)));
            }
            Some(Term::Nat(n)) if (*c == 0) != (**n == BigUint::from(0u32)) => return true,
            _ => pending.extend((0..*fields).map(|_| None)),
        }
    }
    false
}

impl Derived {
    /// Whether a source, or the list, uses the binder at `level`.
    fn computes_with(&self, level: usize) -> bool {
        let depth = self.binders.len();
        // Whether `f`, a function of the binders and `more` arguments, does.
        let uses = |f: &Term, more: usize| {
            let mut body = f;
            for _ in 0..depth + more {
                let Term::Lam(_, _, inner, _) = body else {
                    return true;
                };
                body = inner;
            }
            level < depth && body.mentions(depth + more - 1 - level)
        };
        let Sources { known, among } = &self.sources;
        known.iter().any(|source| uses(&source.left, 0))
            || (among.iter()).any(|(list, source)| uses(list, 0) || uses(&source.left, 1))
    }
}

/// `term`, under `binders`, as a [`Pattern`]; `bound` gets each parameter
/// in it, one that `free` (given it and its level) allows and that isn't in
/// it twice. Anything else in it is [`Pattern::Any`] if `partial`, else
/// there is no pattern.
fn pattern_of(
    term: &Term,
    binders: &[Binder],
    free: &dyn Fn(usize, usize) -> bool,
    partial: bool,
    bound: &mut Vec<usize>,
) -> Option<Pattern> {
    let mut parts = Vec::new();
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        let other = partial.then_some(Part::Any);
        parts.push(match term.strip_loc() {
            Term::Var(ix) => {
                let level = binders.len().checked_sub(1 + ix)?;
                match binders[level] {
                    Binder::Data(p) if !bound.contains(&p) && free(p, level) => {
                        bound.push(p);
                        Part::Var(p)
                    }
                    _ => other?,
                }
            }
            Term::Ctor(d, c, fields) => {
                pending.extend(fields.iter().rev().map(|field| &**field));
                Part::Ctor(*d, *c, fields.len())
            }
            _ => other?,
        });
    }
    Some(Pattern(parts))
}

/// Matches `value` against `pattern`, putting each parameter's value, read
/// back, in `full`: whether it matches, or `None` if that can't be said
/// (the value isn't a constructor's, or a parameter's isn't data).
fn pattern_match(
    g: &stitchwort_core::Ev,
    pattern: &Pattern,
    value: Value,
    full: &mut [Option<Term>],
) -> Result<Option<bool>, ResourceError> {
    // The values of the parts to come, the next one last.
    let mut pending = vec![value];
    for part in &pattern.0 {
        let value = pending.pop().expect("a value for each part");
        match part {
            Part::Any => {}
            Part::Var(p) => {
                let term = quote_internal(g, 0, &value)?;
                if !is_data(&term) {
                    return Ok(None);
                }
                full[*p] = Some(term);
            }
            Part::Ctor(d, c, fields) => match force(g, value)? {
                Value::Ctor(found, at, arguments) => {
                    if found != *d || (at == *c && arguments.len() != *fields) {
                        return Ok(None);
                    }
                    if at != *c {
                        return Ok(Some(false));
                    }
                    pending.extend(arguments.iter().rev().cloned());
                }
                // A number against `Zero` or `Succ n`.
                Value::Nat(n) => match (*c, *fields, *n == BigUint::from(0u32)) {
                    (0, 0, true) => {}
                    (1, 1, false) => {
                        pending.push(Value::Nat(Rc::new(n.as_ref().clone() - 1u32)));
                    }
                    _ => return Ok(Some(false)),
                },
                _ => return Ok(None),
            },
        }
    }
    Ok(Some(true))
}

/// Whether `term` is a value made of data: constructors, numbers and
/// text, and proofs inside them (a `Float`'s validity proof is part of how
/// it prints), with nothing left to compute.
fn is_data(term: &Term) -> bool {
    term.subterms().all(|(t, _)| {
        matches!(
            t,
            Term::Ctor(..) | Term::Nat(_) | Term::Chars(_) | Term::Refl | Term::Loc(..)
        )
    })
}

/// `yes` or `no`, of type `result`, by what `decision` says of `prop`: each
/// a function of the proof that it gives.
fn by_deciding(
    cx: &Ctx,
    prop: Term,
    result: Term,
    decision: Term,
    yes: Term,
    no: Term,
) -> crate::check::Result<Term> {
    let elim = Term::Def(builtin_def(cx, Builtin::ElimDec)?);
    let head = Term::app_icit(
        Term::app_icit(elim, prop, Icit::Implicit),
        result,
        Icit::Implicit,
    );
    Ok(Term::app(Term::app(Term::app(head, decision), yes), no))
}

/// The checker's term from its steps: the conclusion's decision innermost,
/// each hypothesis's around what follows it, each data parameter a lambda.
fn assemble(
    cx: &Ctx,
    steps: Vec<Step>,
    conclusion: Term,
    decided: Term,
    hypotheses: usize,
) -> crate::check::Result<Term> {
    let nat = builtin_data(cx, Builtin::Nat)?;
    let number = |n: usize| Term::Nat(Rc::new(BigUint::from(n)));
    let constant = |n: usize, after: usize| -> Term {
        // `_ => _ … => n`: a refutation, then the inputs after it.
        (0..=after).fold(number(n), |body, _| {
            Term::Lam(
                "_".into(),
                Icit::Explicit,
                Rc::new(body),
                ProofMark::Unknown,
            )
        })
    };
    let lam =
        |name: Name, body: Term| Term::Lam(name, Icit::Explicit, Rc::new(body), ProofMark::Unknown);
    let nat_ty = Term::Data(nat, Vec::new());
    let mut body = by_deciding(
        cx,
        conclusion,
        nat_ty.clone(),
        decided,
        lam("_".into(), number(hypotheses)),
        lam("_".into(), number(hypotheses + 1)),
    )?;
    // The types of the inputs after the current step, innermost first.
    let mut later: Vec<(Name, Term)> = Vec::new();
    for step in steps.into_iter().rev() {
        match step {
            Step::Data { name, ty } => {
                body = lam(name.clone(), body);
                later.push((name, ty));
            }
            Step::Hypothesis {
                index,
                prop,
                decision,
            } => {
                // What follows takes the inputs after it, so its type is a
                // function type of their (closed) types.
                let result = later.iter().fold(nat_ty.clone(), |cod, (x, dom)| {
                    Term::Pi(
                        x.clone(),
                        Icit::Explicit,
                        Rc::new(dom.clone()),
                        Rc::new(cod),
                        ProofMark::Unknown,
                    )
                });
                body = by_deciding(
                    cx,
                    prop,
                    result,
                    decision,
                    lam("h".into(), body),
                    constant(index, later.len()),
                )?;
            }
            // It holds for the inputs the checker is run on, which were
            // made so; its proof is only ever a proof, which running
            // doesn't look at.
            Step::Assumed { prop } => {
                body = Term::let_("h".into(), prop, Term::Refl, body);
            }
        }
    }
    Ok(body)
}

/// A clock where there is one: none in WebAssembly, where the count of
/// inputs is the only limit.
mod clock {
    #[cfg(not(target_arch = "wasm32"))]
    pub type Instant = std::time::Instant;
    #[cfg(target_arch = "wasm32")]
    #[derive(Clone, Copy)]
    pub struct Instant;

    pub fn now() -> Option<Instant> {
        #[cfg(not(target_arch = "wasm32"))]
        return Some(Instant::now());
        #[cfg(target_arch = "wasm32")]
        return None;
    }

    /// Whether more than `ms` milliseconds have passed since `start`.
    pub fn past(start: Option<Instant>, ms: u64) -> bool {
        elapsed_micros(start).is_some_and(|us| us > ms * 1000)
    }

    pub fn elapsed_micros(start: Option<Instant>) -> Option<u64> {
        #[cfg(not(target_arch = "wasm32"))]
        return start.map(|s| u64::try_from(s.elapsed().as_micros()).unwrap_or(u64::MAX));
        #[cfg(target_arch = "wasm32")]
        return {
            let _ = start;
            None
        };
    }
}

#[cfg(test)]
mod statement_tests {
    use crate::check::Ctx;
    use crate::unify::tests::{HUGE_CALL_WORDS, with_a_huge_call};
    use stitchwort_core::value::Value;
    use stitchwort_syntax::Span;

    /// A failed theorem that states a call computing a huge number gets no
    /// counterexample: reading the statement for the search stops, where it
    /// took all of the machine's memory (SW-7631).
    #[test]
    fn a_statement_is_not_computed_to_a_huge_number() {
        with_a_huge_call(|e, _, call| {
            let nat = e.ev().env.builtins().nat.expect("Nat");
            let nat = Value::Data(nat, Vec::new().into());
            let cx = Ctx::from_parts(
                e,
                vec![Value::var_unmarked(0)],
                vec![nat],
                vec!["e".into()],
                Span::NOWHERE,
            );
            let budget = &e.kernel.machine.budget;
            let read = budget.limited_words(HUGE_CALL_WORDS, || {
                Ok::<_, ()>(super::statement_part(&cx, &call))
            });
            let why = read.unwrap().expect("it computed the number").unwrap_err();
            assert!(why.contains("numbers that are too large"), "{why}");
        });
    }
}
