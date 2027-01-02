//! Printing core terms in surface-like syntax, for error messages and the REPL.
//!
//! The printer recurses over the term. Within an operation, a part nested
//! too deeply to reach with the stack the operation may use is shown as `…`
//! (docs/proposals/stack-safe-evaluation.md).

use crate::ev::Ev;
use crate::term::ProofMark;
use std::cell::{Cell, RefCell};
use std::rc::Rc;

use num_bigint::BigUint;

use crate::budget::{Budget, HasBudget, Limits, Result, within};
use crate::collections::HashMap;
use crate::globals::{CallDefaults, DefaultCall, PlaceholderText};
use crate::registry::Builtin;
use crate::term::{DataId, DefId, Icit, Name, QuotForm, Sort, Term};
use crate::value::{
    Value, quote_as_written_shown, quote_shown_at_most, quote_unfolded_shown, same_term,
};

impl HasBudget for Ev<'_> {
    fn budget(&self) -> &Budget {
        &self.machine.budget
    }

    fn operation_limits(&self) -> Limits {
        Limits::default()
    }
}

/// Runs `f` in an operation when none is running: a public printer can be
/// called after the operation that checked its term has ended, and printing
/// an update helper reaches `Term::shift`.
fn with_operation<T>(g: &Ev, f: impl FnOnce() -> T) -> T {
    let mut g = g;
    // What can't be printed is `…`: whoever asked for it goes on.
    within(&mut g, |g| g.machine.budget.guess_shown(f))
}

/// A declaration a printed name stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Declaration {
    Def(DefId),
    Data(DataId),
}

/// The names in scope where a term is printed, so that a declaration is
/// shown by the shortest name that means it there: `everyAdjacentPair`
/// inside its namespace, `Spec.everyAdjacentPair` beside it.
pub trait NameScope {
    /// Whether `written` names `declaration` here.
    fn names(&self, written: &str, declaration: Declaration) -> bool;

    /// `declaration`'s name written from the root, which means it wherever
    /// it is written: `Std.List.count` for the library's (`List.count`
    /// names it only where `List` is imported), else its name from its
    /// module's root.
    fn full_name(&self, declaration: Declaration) -> String;

    /// Other ways to write the full name `full` here than its trailing
    /// parts: through names imported under another name (`import M (x as
    /// y)` gives `y` for `M.x`, and `import P (Spec as S)` gives `S.total`
    /// for `P.Spec.total`). Each is tried like a trailing part.
    fn aliases(&self, _full: &str) -> Vec<String> {
        Vec::new()
    }

    /// What `a == b` decides an equation `a = b` of type `ty` by here, a
    /// closed term applied to `a` and `b`: `Nat.decEq` for `Nat`,
    /// `List.decEq [Nat] (x y => Nat.decEq x y)` for `List Nat`. `None` if
    /// `ty` mentions a variable, or `==` decides it some other way.
    fn eq_decision(&self, _ty: &Term) -> Option<Term> {
        None
    }

    /// Whether what is printed is reported for sure, so that a better way to
    /// write it may be worked out: elsewhere the steps that takes are those
    /// of a proof that may pass.
    fn reported(&self) -> bool {
        false
    }

    /// Whether `arg`, the `param`th argument of data type `data`, an `auto`
    /// parameter, is the instance that instance search finds for it given
    /// the `earlier` arguments (`Nat.instOrd` for `Set Nat`'s `ord`), so a
    /// printed type can leave it out. False where that can't be told (an
    /// argument that mentions a variable, no search available).
    fn is_default_dictionary(
        &self,
        _data: DataId,
        _param: usize,
        _earlier: &[&Term],
        _arg: &Term,
    ) -> bool {
        false
    }

    /// If `projection` is an interface's own projection of a field
    /// (`Ord.%compare`, taking the dictionary first), the field's method
    /// (`Ord.compare`, taking it as an `auto` argument) and the name that
    /// argument is passed by (`ord`).
    fn method(&self, _projection: DefId) -> Option<(DefId, String)> {
        None
    }

    /// How constructor `c` of `d` is written here when its short name
    /// doesn't mean it (another constructor of the same name is in scope,
    /// or the file's own hides it): `Token.Str`, so that a printed term
    /// checks when pasted back. `None` where the short name does.
    fn ctor_name(&self, _d: DataId, _c: usize) -> Option<String> {
        None
    }

    /// A printer starts using this scope: until the matching
    /// [`Self::end_printing`], its lookups are for writing text only, and
    /// count as no use of the names they reach (an import that only a
    /// printed type names is still unused). Every printer calls the pair
    /// around its whole run, so a lookup any method makes is covered.
    fn begin_printing(&self) {}

    fn end_printing(&self) {}
}

/// How the match compiler names the characters left after a text prefix
/// pattern, `"--" ++ rest` on a `Text`: `%text rest`, the name following
/// the marker. `MkText` of them is shown as `rest`, the arm's own name for
/// that text (the `let` the arm binds it by, as that is shown), and they
/// alone as `rest.toList` (docs/proposals/text-patterns.md §4.5).
pub const TEXT_REST: &str = "%text ";

/// For the variable at level `l`, if the match compiler named it as the
/// characters of a text prefix's rest ([`TEXT_REST`]): the name that text
/// is shown by. That is the first binder after `l` of the rest's name, its
/// `let`, as shown, `rest✝` where something later shadows it.
fn text_rest_name(names: &[Name], l: usize) -> Option<String> {
    let rest = names[l].strip_prefix(TEXT_REST)?;
    let shown = names[l + 1..].iter().find(|n| {
        n.trim_end_matches(|c: char| c == '✝' || ('⁰'..='⁹').contains(&c) || "¹²³".contains(c))
            == rest
    });
    Some(shown.map_or_else(|| rest.to_string(), |n| n.to_string()))
}

/// Prints `term`, whose free variables are named by `names` (outermost first).
pub fn term(g: &Ev, names: &[Name], term: &Term) -> String {
    with_operation(g, || {
        let mut names = names.to_vec();
        Printer::new(g, None).print(&mut names, term, Prec::Arrow)
    })
}

/// The text to print in place of a part of a term, if it has one.
pub type Shown<'a> = dyn Fn(&Term) -> Option<String> + 'a;

/// [`term`], with the parts `shown` gives a text for printed as that text
/// in place of their structure: a value by its own `Show`, or `…` for one
/// that mustn't be opened (a failed comparison's sides).
pub fn term_shown(g: &Ev, names: &[Name], term: &Term, shown: &Shown<'_>) -> String {
    with_operation(g, || {
        let mut names = names.to_vec();
        let printer = Printer::new(g, None);
        *printer.shown.borrow_mut() = Some(shown);
        printer.print(&mut names, term, Prec::Arrow)
    })
}

/// [`term`], shortened to the length a message may have, and only as deep
/// as that: for hovers, whose terms may be as nested as a value is.
pub fn term_shortened(g: &Ev, names: &[Name], term: &Term) -> String {
    term_bounded(g, names, term, MESSAGE_LIMIT)
}

/// [`term`], shortened to `limit` characters and printed only as deep as
/// that: for a hover that shows more than a message, such as a signature,
/// whose term may be as nested as a value is.
pub fn term_bounded(g: &Ev, names: &[Name], term: &Term, limit: usize) -> String {
    with_operation(g, || {
        term_within(g, None, names, term, limit, Prec::Arrow, None)
    })
}

/// [`term_bounded`], with names as `scope` writes them.
pub fn term_bounded_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    term: &Term,
    limit: usize,
) -> String {
    with_operation(g, || {
        term_within_as(
            g,
            Some(scope),
            true,
            names,
            term,
            limit,
            Prec::Arrow,
            None,
            false,
            false,
        )
    })
}

/// [`term`], writing decided equations as `a == b` and `a != b` as a goal
/// does, by what `decider` ([`NameScope::eq_decision`]) says `==` decides
/// them by; names are written in full, as [`term`] does. For a statement
/// shown outside a goal (`stitchwort doc`).
pub fn term_deciding(g: &Ev, decider: &dyn NameScope, names: &[Name], term: &Term) -> String {
    with_operation(g, || {
        let mut names = names.to_vec();
        let printer = Printer::new(g, None);
        printer.equations.set(true);
        decider.begin_printing();
        *printer.decider.borrow_mut() = Some(decider);
        printer.print(&mut names, term, Prec::Arrow)
    })
}

/// Whether `ty`, in a context of `names`, is evidently a proposition from
/// its form alone (an equation, a `Prop` type applied to its arguments, a
/// call of a definition that ends in `Prop`).
pub fn is_evident_proposition(g: &Ev, names: &[Name], ty: &Term) -> bool {
    with_operation(g, || Printer::new(g, None).is_proposition(names, ty))
}

/// Whether `prop` says that a list has an element, and is printed `x ∈ xs`.
pub fn is_list_membership(g: &Ev, prop: &Term) -> bool {
    Printer::new(g, None).membership(prop).is_some()
}

/// [`term`], with names as `scope` writes them.
pub fn term_in(g: &Ev, scope: &dyn NameScope, names: &[Name], term: &Term) -> String {
    with_operation(g, || {
        let mut names = names.to_vec();
        Printer::new(g, Some(scope)).print(&mut names, term, Prec::Arrow)
    })
}

/// [`term_in`] for a value too long to show in full: its data, with one `…` for
/// the proofs in each record or constructor.
pub fn data_in(g: &Ev, scope: &dyn NameScope, value: &Term) -> String {
    with_operation(g, || {
        let printer = Printer::new(g, Some(scope));
        printer.omit_ctor_implicit.set(true);
        printer.omit_proofs.set(true);
        printer.print(&mut Vec::new(), value, Prec::Arrow)
    })
}

/// [`term`], with every call written as a call: `List.append xs ys`, not
/// `xs ++ ys`, and `List.length xs`, not `xs.length`. For telling apart
/// terms that the sugar prints alike.
pub fn term_calls(g: &Ev, names: &[Name], term: &Term) -> String {
    with_operation(g, || {
        let mut names = names.to_vec();
        let printer = Printer::new(g, None);
        printer.calls.set(true);
        printer.print(&mut names, term, Prec::Arrow)
    })
}

/// Prints `term` as the core term it is, with names but no notation: a bind
/// as the call of `Effect.bind`, a wrapped value with its wrapper, a
/// performed operation as `Call`, a handler and a lifted `match` as the calls
/// they are, and case trees with their arms, so that two terms print alike
/// only if they differ in what is left out. That is source locations, and,
/// unless `hidden`, implicit arguments, annotations and the types of a `let`
/// and an equation. For `stitchwort dev term --core` and
/// `STITCHWORT_DUMP_KERNEL_RAW`.
pub fn term_core(g: &Ev, names: &[Name], term: &Term, hidden: bool) -> String {
    with_operation(g, || {
        let mut names = names.to_vec();
        let printer = Printer::new(g, None);
        printer.core.set(true);
        printer.show_hidden.set(hidden);
        printer.print(&mut names, term, Prec::Arrow)
    })
}

/// Prints `term` with ASCII operators (`&&`, `!=`, `->`), for text inside
/// exported JavaScript, where the reader writes `!=` and not `≠` (D1223).
pub fn term_ascii(g: &Ev, names: &[Name], term: &Term) -> String {
    with_operation(g, || {
        let mut names = names.to_vec();
        let printer = Printer::new(g, None);
        printer.ascii.set(true);
        printer.print(&mut names, term, Prec::Arrow)
    })
}

/// Prints `term` with its outermost `p → Void` function type written as
/// that arrow rather than `¬p`: what a hover says a `Not p` unfolds to.
/// Anything inside it keeps the notation.
pub fn term_not_unfolded(g: &Ev, names: &[Name], term: &Term) -> String {
    with_operation(g, || {
        let mut names = names.to_vec();
        let printer = Printer::new(g, None);
        printer.unfold_not.set(true);
        if !full_terms() {
            printer.max_depth.set(Some(MESSAGE_LIMIT));
        }
        let text = printer.print(&mut names, term, Prec::Arrow);
        if full_terms() || text.chars().count() <= MESSAGE_LIMIT {
            return text;
        }
        let mut text: String = text.chars().take(MESSAGE_LIMIT).collect();
        text.push('…');
        text
    })
}

/// [`term_ascii`] for a value.
pub fn value_ascii(g: &Ev, names: &[Name], value: &Value) -> String {
    with_operation(g, || match quote_unfolded_shown(g, names.len(), value) {
        Ok(t) => term_ascii(g, names, &t),
        Err(_) => "…".into(),
    })
}

/// Prints `term` as [`term`] does, but with each case tree's arms shown
/// rather than elided to `case x of …`: `case x of { True => 1 | False => 0 }`.
/// For comparing two elaborations, where the arms are the term.
pub fn term_with_cases(g: &Ev, names: &[Name], term: &Term) -> String {
    with_operation(g, || {
        let mut names = names.to_vec();
        let printer = Printer::new(g, None);
        printer.show_cases.set(true);
        printer.print(&mut names, term, Prec::Arrow)
    })
}

/// Prints all of `term`, or fails if part of it is nested too deeply to
/// print: for showing a result, where `…` would hide part of it.
pub fn term_in_full(g: &Ev, names: &[Name], term: &Term) -> Result<String> {
    // Not a guess: whoever asks is told that it can't be.
    let mut g = g;
    within(&mut g, |g| {
        let mut names = names.to_vec();
        let printer = Printer::new(g, None);
        let text = printer.print(&mut names, term, Prec::Arrow);
        if printer.elided.get() {
            return Err(g.machine.budget.too_deep(PASS));
        }
        Ok(text)
    })
}

/// The name the printer's depth guard reports.
const PASS: &str = "printer";

/// Prints `value`, whose free variables are named by `names` (outermost first).
/// If the value can't be quoted within the resource limits, it's shown as `…`.
pub fn value(g: &Ev, names: &[Name], value: &Value) -> String {
    with_operation(g, || match quote_unfolded_shown(g, names.len(), value) {
        Ok(t) => term(g, names, &t),
        Err(_) => "…".into(),
    })
}

/// Prints `value`, made where `level` variables were in scope, in another
/// context, whose variables are named by `names`: `args` are what stands
/// there for the variables at the levels `scope`, in order. A variable
/// nothing stands for is shown as `…`.
pub fn value_from(
    g: &Ev,
    names: &[Name],
    value: &Value,
    level: usize,
    scope: &[usize],
    args: &[&Term],
) -> String {
    let elided = Term::Meta(crate::value::ELIDED);
    let moved = || -> Result<Term> {
        let mut term = quote_unfolded_shown(g, level, value)?;
        // Its variables are the innermost of a context that begins with
        // `names`, replaced from the last.
        for l in (0..level).rev() {
            let arg = scope.iter().position(|s| *s == l);
            let arg = arg.and_then(|i| args.get(i)).copied().unwrap_or(&elided);
            term = term.instantiate(g, &arg.shift(g, l, 0)?)?;
        }
        Ok(term)
    };
    with_operation(g, || match moved() {
        Ok(t) => term(g, names, &t),
        Err(_) => "…".into(),
    })
}

/// How a definition's name reads in a message: the generated transparent
/// copy `f.%body` (docs/proposals/opaque-definitions.md §6.3) is "the body
/// of `f`", in parentheses so `(body of f) x` still reads as a call. A
/// `decreasing` definition's generated step `f.%step` (docs/core.md,
/// "Definitions by recursion") is "(step of f)", like the body, since a
/// user may have an `f.step` of their own; an ability operation's
/// `%op` is `Ability.op` (SW-4437). A derived instance `T.%instOrd` is
/// "(Ord instance of T)", an ability's generated result declaration
/// `Parse.%res` is "(result of Parse)", its eliminator `Fail.%elim` is
/// "(eliminator of Fail)", and the helper `T.%m1%size` made for a nested
/// type's container is "(helper 1 of T.size)"; the induction helpers
/// `T.%hyp%induct`, `T.%step%induct` and `T.%cases%induct` are "(induction
/// hypothesis of T.induct)", "(step of T.induct)" and "(cases of T.induct)";
/// all in parentheses, like the body, so they read as one name in a call.
/// None of these can be written in source.
fn def_display(name: &str, owner_of: &dyn Fn(&str) -> String) -> String {
    if let Some(owner) = name.strip_suffix(".%body") {
        return format!("(body of {})", owner_of(owner));
    }
    if let Some(owner) = name.strip_suffix(".%step") {
        return format!("(step of {})", owner_of(owner));
    }
    if let Some(owner) = name.strip_suffix(".%hyp%induct") {
        return format!("(induction hypothesis of {}.induct)", owner_of(owner));
    }
    if let Some(owner) = name.strip_suffix(".%step%induct") {
        return format!("(step of {}.induct)", owner_of(owner));
    }
    if let Some(owner) = name.strip_suffix(".%cases%induct") {
        return format!("(cases of {}.induct)", owner_of(owner));
    }
    if let Some(owner) = name.strip_suffix(".%res") {
        return format!("(result of {})", owner_of(owner));
    }
    if let Some(owner) = name.strip_suffix(".%elim") {
        return format!("(eliminator of {})", owner_of(owner));
    }
    if let Some((owner, class)) = name.rsplit_once(".%inst") {
        return format!("({class} instance of {})", owner_of(owner));
    }
    if let Some((owner, rest)) = name.rsplit_once(".%m")
        && let Some((index, what)) = rest.split_once('%')
        && !index.is_empty()
        && index.bytes().all(|b| b.is_ascii_digit())
        && !what.contains('%')
    {
        return format!("(helper {index} of {}.{what})", owner_of(owner));
    }
    name.to_string()
}

/// The longest a term may be in a message before its inner parts are
/// shown as `…`.
const MESSAGE_LIMIT: usize = 240;

static FULL_TERMS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Makes every term in a message print in full, as `STITCHWORT_FULL_TERMS=1`
/// does (the command line's `--full-goals`).
pub fn set_full_terms(on: bool) {
    FULL_TERMS.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// Whether messages show terms in full rather than cutting them with `…`.
pub fn full_terms() -> bool {
    FULL_TERMS.load(std::sync::atomic::Ordering::Relaxed)
        || crate::env_flag::env_flag("STITCHWORT_FULL_TERMS")
}

/// The largest type of an equation whose decision is looked for, to write
/// its test as `a == b`.
const SIDE_TYPE_NODES: u64 = 200;

/// The most nodes a value printed for a message or a goal is read back
/// with ([`shown`]): the read-back size limit's default.
const SHOWN_NODES: u64 = 2_000_000;

/// The most evaluation steps [`shown`] may take to compute what it prints.
/// The node cap alone left 2 million nodes of `(count 2^128).length`,
/// unfolded `Succ` by `Succ`, kept in the value's calls: 440 MB for one
/// type mismatch's message, which prints 240 characters of it (SW-7007).
const SHOWN_STEPS: u64 = 2_000_000;

/// `value` read back for printing, calls shown as written
/// ([`crate::value::quote_shown`]), or, if a call that steps at once computes a value
/// larger than [`SHOWN_NODES`] (`grow 30 (Leaf x)` in a hypothesis) or
/// takes more than [`SHOWN_STEPS`] steps to, every call as written
/// ([`quote_as_written_shown`]): printing a goal never writes out a huge
/// value (SW-4091; it once took 24 GB on one hypothesis).
pub fn shown(g: &Ev, level: usize, value: &Value) -> Result<Term> {
    match within_shown_work(g, || quote_shown_at_most(g, level, value, SHOWN_NODES))? {
        Some(Some(t)) => Ok(t),
        _ => quote_as_written_shown(g, level, value),
    }
}

/// `read` allowed [`SHOWN_STEPS`] steps and [`crate::budget::read_words`]
/// words of big-number work, `None` where it needs more. One step can be
/// one multiplication of numbers of millions of digits, so a message or
/// goal that mentions `tower 6 3 % 7` took a minute to print without the
/// word count (SW-7446). Display only: the fallback writes calls as
/// written.
fn within_shown_work<T>(g: &Ev, read: impl FnOnce() -> Result<T>) -> Result<Option<T>> {
    let mut steps = SHOWN_STEPS;
    let budget = &g.machine.budget;
    let read = budget.limited(&mut steps, || {
        budget.limited_words(crate::budget::read_words(), read)
    })?;
    Ok(read.flatten())
}

/// Prints `value` for an error message: like [`value`], but a result longer
/// than [`MESSAGE_LIMIT`] characters has its inner parts replaced by `…`,
/// keeping the outermost layers. Calls are shown as written
/// (`List.length xs`), not as what they compute to ([`crate::value::quote_shown`];
/// docs/proposals/folded-calls.md, stage 3). Setting
/// `STITCHWORT_FULL_TERMS` shows everything.
pub fn value_for_message(g: &Ev, names: &[Name], value: &Value) -> String {
    with_operation(g, || {
        value_within(g, None, names, value, MESSAGE_LIMIT, Prec::Arrow, None)
    })
}

/// [`value_for_message`], with names as `scope` writes them, and a decided
/// equation or comparison written as it was (`c == 'a'`) where `scope` says
/// what `==` decides it by ([`NameScope::eq_decision`]).
pub fn value_for_message_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    value: &Value,
) -> String {
    with_operation(g, || {
        value_within(
            g,
            Some(scope),
            names,
            value,
            MESSAGE_LIMIT,
            Prec::Arrow,
            Some(&[]),
        )
    })
}

/// [`value_for_message_in`], with `Bool` facts `e = True` written in full
/// rather than as the proposition `e`, so that both sides of a mismatch can
/// show the same form (SW-7179).
pub fn value_for_message_full_bool_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    value: &Value,
) -> String {
    with_operation(g, || {
        value_within_as(
            g,
            Some(scope),
            names,
            value,
            MESSAGE_LIMIT,
            Prec::Arrow,
            Some(&[]),
            true,
        )
    })
}

/// Whether `value` is a `Bool` fact `e = True` at the top level, and if so
/// whether its short form is the bare test `e` (`Some(true)`) or the explicit
/// equation (`Some(false)`); `None` for anything else, comparisons and
/// memberships included (SW-7179).
pub fn bool_true_fact_bare_test_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    value: &Value,
) -> Option<bool> {
    let term = shown(g, names.len(), value).ok()?;
    let Term::Eq(_, a, b) = term.strip_loc() else {
        return None;
    };
    let printer = Printer::new(g, Some(scope));
    if !printer.is_ctor(b, Builtin::True)
        || printer.comparison(a).is_some()
        || printer.keyed_membership(a).is_some()
    {
        return None;
    }
    Some(printer.bare_test(a, b))
}

/// [`value_for_message`], showing the arguments the compiler fills in, for
/// two types that print the same without them.
pub fn value_for_message_hidden(g: &Ev, names: &[Name], value: &Value) -> String {
    with_operation(g, || value_hidden(g, None, names, value))
}

/// [`value_for_message_in`], showing each computation the compiler moved to
/// another order of its row's abilities as `(c as {…})`, for two types that
/// print the same without the moves.
pub fn value_for_message_moves_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    value: &Value,
) -> String {
    with_operation(g, || match shown(g, names.len(), value) {
        Ok(t) => term_showing(g, Some(scope), names, &t, Unprinted::Moves, false),
        Err(_) => "…".into(),
    })
}

/// What a message shows that is left out elsewhere.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unprinted {
    /// The arguments the compiler fills in, `f [x] y`.
    Hidden,
    /// The computations it moved to other rows, `(c as {…})`.
    Moves,
}

/// [`term_for_message_in`], showing what `also` says besides.
pub fn term_for_message_showing_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    term: &Term,
    also: Unprinted,
    full_bool_equations: bool,
) -> String {
    with_operation(g, || {
        term_showing(g, Some(scope), names, term, also, full_bool_equations)
    })
}

fn term_showing(
    g: &Ev,
    scope: Option<&dyn NameScope>,
    names: &[Name],
    term: &Term,
    also: Unprinted,
    full_bool_equations: bool,
) -> String {
    let mut ns = names.to_vec();
    let printer = Printer::new(g, scope);
    match also {
        Unprinted::Hidden => printer.show_hidden.set(true),
        Unprinted::Moves => printer.show_moves.set(true),
    }
    printer.full_bool_equations.set(full_bool_equations);
    // As in `term_within`: a huge term is printed only to a depth, not in
    // full and then cut.
    if !full_terms() && term.subterms().nth(FULL_PRINT_NODES).is_some() {
        printer.max_depth.set(Some(10));
    }
    let text = printer.print(&mut ns, term, Prec::Arrow);
    if full_terms() || text.chars().count() <= MESSAGE_LIMIT * 2 {
        return text;
    }
    let mut text: String = text.chars().take(MESSAGE_LIMIT * 2).collect();
    text.push('…');
    text
}

/// [`value_for_message_hidden_in`], with `Bool` facts in full form
/// ([`value_for_message_full_bool_in`]).
pub fn value_for_message_hidden_full_bool_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    value: &Value,
) -> String {
    with_operation(g, || value_hidden_as(g, Some(scope), names, value, true))
}

/// [`value_for_message_hidden`], with names as `scope` writes them.
pub fn value_for_message_hidden_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    value: &Value,
) -> String {
    with_operation(g, || value_hidden(g, Some(scope), names, value))
}

fn value_hidden(g: &Ev, scope: Option<&dyn NameScope>, names: &[Name], value: &Value) -> String {
    value_hidden_as(g, scope, names, value, false)
}

fn value_hidden_as(
    g: &Ev,
    scope: Option<&dyn NameScope>,
    names: &[Name],
    value: &Value,
    full_bool_equations: bool,
) -> String {
    match shown(g, names.len(), value) {
        Ok(t) => term_showing(g, scope, names, &t, Unprinted::Hidden, full_bool_equations),
        Err(_) => "…".into(),
    }
}

/// Where two terms first differ, printed: the two differing parts (each
/// with the operator or call around it when the parts are as small as a
/// variable or a number), and the nearest call around them, if any.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Difference {
    pub left: String,
    pub right: String,
    pub within: Option<String>,
}

/// The longest each part of a [`Difference`] may be.
const DIFFERENCE_LIMIT: usize = 100;

/// The first place, reading left to right, where `a` and `b` differ outside
/// the arguments the compiler fills in. `None` if that's their outermost
/// layer (which any printing shows), if they differ only in those
/// arguments, or if they're too deeply nested to compare.
pub fn first_difference(g: &Ev, names: &[Name], a: &Term, b: &Term) -> Option<Difference> {
    with_operation(g, || difference(g, None, names, a, b))
}

/// [`first_difference`], with names as `scope` writes them.
pub fn first_difference_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    a: &Term,
    b: &Term,
) -> Option<Difference> {
    with_operation(g, || difference(g, Some(scope), names, a, b))
}

fn difference(
    g: &Ev,
    scope: Option<&dyn NameScope>,
    names: &[Name],
    a: &Term,
    b: &Term,
) -> Option<Difference> {
    let found = match first_mismatch(g, a, b, true, &mut Path::new(names)) {
        Ok(Some(found)) if !found.outermost => found,
        _ => return None,
    };
    let show = |names: &[Name], t: &Term| {
        term_within(g, scope, names, t, DIFFERENCE_LIMIT, Prec::Arrow, None)
    };
    let Mismatch {
        mut left,
        mut right,
        mut names,
        mut calls,
        ..
    } = found;
    // A variable or a constant reads better with the operation it's in.
    if is_small(&left)
        && is_small(&right)
        && let Some(call) = calls.pop()
    {
        (left, right, names) = (call.left, call.right, call.names);
    }
    // The nearest call around it that isn't an operator (`+`, `&&`) or a
    // whole side.
    let printer = Printer::new(g, scope);
    let operator =
        |id: DefId| printer.infix(id).is_some() || g.env.registry().is_def(Builtin::IfThenElse, id);
    let within = calls
        .into_iter()
        .rev()
        .find(|call| {
            !call.outermost && matches!(full_spine(&call.left).0, Term::Def(id) if !operator(*id))
        })
        .map(|call| show(&call.names, &call.left));
    Some(Difference {
        left: show(&names, &left),
        right: show(&names, &right),
        within,
    })
}

/// A computation that two terms hold at the same place, moved to other rows
/// of abilities in different ways ([`moves_apart_in`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MovesApart {
    /// The computation, printed.
    pub call: String,
    /// The rows it is moved to in the first term, in turn, printed; and in
    /// the second.
    pub left: Vec<String>,
    pub right: Vec<String>,
    /// The row it is written for, printed.
    pub written_for: String,
    /// The abilities it has where it is written, and after its moves: the
    /// types of their operations.
    pub from: Vec<DataId>,
    pub to: Vec<DataId>,
    /// Whether something around it is moved too, so that a law that carries a
    /// fact over one move isn't about the whole.
    pub nested: bool,
}

impl MovesApart {
    /// Whether it is a computation that performs nothing, which is its result
    /// wherever it is moved, and nothing around it is moved.
    pub fn is_pure(&self) -> bool {
        self.from.is_empty() && !self.nested
    }
}

/// The first place where `a` and `b` differ, if that is in how the compiler
/// moved one computation between rows of abilities, which isn't printed:
/// `c ()` in `{A, C}` and then `{A, B, C}`, against `{A, B, C}` at once.
/// `None` if they differ in something else there.
pub fn moves_apart_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    a: &Term,
    b: &Term,
) -> Option<MovesApart> {
    with_operation(g, || {
        let Ok(Some(found)) = first_mismatch(g, a, b, true, &mut Path::new(names)) else {
            return None;
        };
        let pair = found.pairs().find(|pair| {
            computation_moved(g, &pair.left).is_some()
                || computation_moved(g, &pair.right).is_some()
        });
        let first = pair.and_then(|pair| moves_of_pair(g, scope, pair));
        first.or_else(|| {
            // One moved call inside another that is moved too, `run (() => c
            // ())`: the innermost that is moved differently.
            let mut path = Path {
                through_moves: true,
                layers: COMPARED,
                ..Path::new(names)
            };
            let found = first_mismatch(g, a, b, true, &mut path).ok()??;
            let nested = MovesApart {
                nested: true,
                ..moves_of_pair(g, scope, found.pairs().last()?)?
            };
            Some(nested)
        })
    })
}

/// [`MovesApart`] for one place, if the two are the same computation there but
/// for the moves.
fn moves_of_pair(g: &Ev, scope: &dyn NameScope, pair: CallPair) -> Option<MovesApart> {
    let printer = Printer::new(g, Some(scope));
    let mut names = pair.names;
    let (left, left_ops) = moves(g, &pair.left);
    let (right, right_ops) = moves(g, &pair.right);
    // The same computation inside the moves, or they aren't the whole
    // difference here.
    if !matches!(
        first_mismatch(g, left, right, true, &mut Path::new(&names)),
        Ok(None)
    ) {
        return None;
    }
    let longer = if left_ops.is_empty() {
        &right_ops
    } else {
        &left_ops
    };
    let ((from, _), (_, to)) = (longer.first()?, longer.last()?);
    let written_for = printer.row(&mut names, from)?;
    let (from, to) = (row_abilities(g, from), row_abilities(g, to));
    let mut rows = |ops: &[(&Term, &Term)]| -> Option<Vec<String>> {
        ops.iter()
            .map(|(_, to)| printer.row(&mut names, to))
            .collect()
    };
    let (left_rows, right_rows) = (rows(&left_ops)?, rows(&right_ops)?);
    if left_rows == right_rows {
        return None;
    }
    Some(MovesApart {
        call: term_within(
            g,
            Some(scope),
            &names,
            left,
            DIFFERENCE_LIMIT,
            Prec::Arrow,
            None,
        ),
        left: left_rows,
        right: right_rows,
        written_for,
        from,
        to,
        nested: false,
    })
}

/// A computation that one of two terms has moved to a row with more
/// abilities, where the other has one of the same form that isn't moved
/// ([`moved_on_one_side_in`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MovedOnOneSide {
    /// The computation, printed.
    pub call: String,
    /// The rows it is moved from and to, printed.
    pub from: String,
    pub to: String,
    /// Whether it is the first term that moves it.
    pub in_first: bool,
    /// A function given by its name, whose own abilities are the reason why
    /// the computation is written for `from`.
    pub function: Option<FunctionByName>,
    /// The definitions called around it in the term that moves it, the
    /// innermost first.
    pub within: Vec<DefId>,
}

/// A function with abilities given to a call by its name, `jobs.forEach note`:
/// the call then has the function's abilities, where a lambda in its place
/// would have those of the program around it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionByName {
    /// `note`, and `job => note job`.
    pub written: String,
    pub lambda: String,
    /// Whether it is given in the computation itself, and not in the body of
    /// the definition that the computation is a call of.
    pub in_call: bool,
}

/// The first place where `a` and `b` differ, if it is in a computation that
/// only one of them moves to a row with more abilities, and the two are of one
/// form but for that: `if b then c () else d ()` as it is, against the same
/// `if` written for `{A}` and moved to `{A, B}`.
pub fn moved_on_one_side_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    a: &Term,
    b: &Term,
) -> Option<MovedOnOneSide> {
    with_operation(g, || {
        // A law's own unknowns (`_rule` against the rule) could be worked out
        // if the program fitted, so they aren't what differs.
        let mut path = Path {
            unknowns_fit: true,
            ..Path::new(names)
        };
        let Ok(Some(found)) = first_mismatch(g, a, b, true, &mut path) else {
            return None;
        };
        let printer = Printer::new(g, Some(scope));
        let pairs: Vec<CallPair> = found.pairs().collect();
        // The innermost first: a computation around it may be the same `if`
        // for another reason.
        pairs.iter().enumerate().rev().find_map(|(at, pair)| {
            let (left, left_moves) = moves(g, &pair.left);
            let (right, right_moves) = moves(g, &pair.right);
            let in_first = !left_moves.is_empty();
            let (call, other, moves) = match (in_first, right_moves.is_empty()) {
                (true, true) => (left, right, left_moves),
                (false, false) => (right, left, right_moves),
                _ => return None,
            };
            let ((from, _), (_, to)) = (moves.first()?, moves.last()?);
            if row_abilities(g, from).len() >= row_abilities(g, to).len()
                || !(same_form(g, call, other) || print_alike(g, scope, &pair.names, call, other))
            {
                return None;
            }
            let around = pairs[..at].iter().rev();
            let within = around.filter_map(|around| {
                let term = if in_first {
                    &around.left
                } else {
                    &around.right
                };
                match bare(full_spine(bare(term)).0) {
                    Term::Def(id) => Some(*id),
                    _ => None,
                }
            });
            let mut names = pair.names.clone();
            Some(MovedOnOneSide {
                within: within.collect(),
                function: function_by_name(g, scope, &names, call, from),
                from: printer.row(&mut names, from)?,
                to: printer.row(&mut names, to)?,
                call: term_within(
                    g,
                    Some(scope),
                    &names,
                    call,
                    DIFFERENCE_LIMIT,
                    Prec::Arrow,
                    None,
                ),
                in_first,
            })
        })
    })
}

/// The function that makes `call` one for the row `from`, if it is given by
/// its name: in `call` itself, or else in the body of what it calls.
fn function_by_name(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    call: &Term,
    from: &Term,
) -> Option<FunctionByName> {
    let row = row_abilities(g, from);
    let given = |names: &[Name], call: &Term, in_call: bool| {
        let (_, args) = full_spine(bare(call));
        (args.iter().filter(|(_, icit)| *icit == Icit::Explicit)).find_map(|(arg, _)| {
            let (head, already) = full_spine(bare(arg));
            let Term::Def(id) = bare(head) else {
                return None;
            };
            let mut ty = bare(g.def(*id).ty());
            let mut left = Vec::new();
            let mut at = 0;
            while let Term::Pi(name, icit, _, cod, _) = ty {
                if at >= already.len() && *icit == Icit::Explicit {
                    left.push(name.to_string());
                }
                at += 1;
                ty = bare(cod);
            }
            let Term::Data(d, fields) = ty else {
                return None;
            };
            if left.is_empty()
                || !is(g, Builtin::Comp, *d)
                || row_abilities(g, fields.first()?) != row
            {
                return None;
            }
            let written = term_within(
                g,
                Some(scope),
                names,
                arg,
                DIFFERENCE_LIMIT,
                Prec::App,
                None,
            );
            // A parameter's name may be one that the function given is
            // written with (`note job`).
            let taken = |name: &str| {
                name.starts_with(['_', '%'])
                    || (written.split(|c: char| !(c.is_alphanumeric() || c == '_')))
                        .any(|word| word == name)
            };
            if left.iter().any(|name| taken(name)) {
                left = (1..=left.len()).map(|i| format!("x{i}")).collect();
            }
            let left = left.join(" ");
            Some(FunctionByName {
                lambda: format!("{left} => {written} {left}"),
                written,
                in_call,
            })
        })
    };
    given(names, call, true).or_else(|| {
        let Term::Def(id) = bare(full_spine(bare(call)).0) else {
            return None;
        };
        let mut body = bare(g.def(*id).body()?);
        let mut names = Vec::new();
        while let Term::Lam(name, _, inner, _) = body {
            names.push(name.clone());
            body = bare(inner);
        }
        given(&names, body, false)
    })
}

/// Whether the computation `moved` is what `other` is: a call of the same
/// function, or one whose body is (`keep asked n`, which is an `if`), or a
/// value of the same constructor. Bodies are only looked at, not computed.
fn same_form(g: &Ev, moved: &Term, other: &Term) -> bool {
    const BODIES: usize = 16;
    let other = bare(full_spine(bare(other)).0);
    let mut moved = moved;
    for _ in 0..BODIES {
        moved = match bare(moved) {
            Term::Lam(_, _, body, _) | Term::Let(_, _, _, body, _, _) => body,
            term => match (bare(full_spine(term).0), other) {
                (Term::Def(x), Term::Def(y)) if x == y => return true,
                (Term::Ctor(d, c, _), Term::Ctor(e, k, _)) => return (d, c) == (e, k),
                (Term::Def(x), _) => match g.def(*x).body() {
                    Some(body) => body,
                    None => return false,
                },
                _ => return false,
            },
        };
    }
    false
}

/// Whether `a` and `b` print the same.
fn print_alike(g: &Ev, scope: &dyn NameScope, names: &[Name], a: &Term, b: &Term) -> bool {
    let show = |t| {
        term_within(
            g,
            Some(scope),
            names,
            t,
            DIFFERENCE_LIMIT,
            Prec::Arrow,
            None,
        )
    };
    let (a, b) = (show(a), show(b));
    a == b && !a.contains('…')
}

/// Where two terms that print the same first differ, each part printed with
/// what is left out elsewhere: the arguments the compiler fills in, or else
/// the moves of computations between rows. The smallest part that says it.
/// `None` where even that prints the same, or past [`COMPARED`] layers.
pub fn unprinted_difference_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    a: &Term,
    b: &Term,
) -> Option<(Difference, Unprinted)> {
    with_operation(g, || {
        let mut path = Path {
            layers: COMPARED,
            unequal: true,
            ..Path::new(names)
        };
        let found = first_mismatch(g, a, b, false, &mut path).ok()??;
        let pairs: Vec<CallPair> = found.pairs().collect();
        pairs.iter().rev().find_map(|pair| {
            [Unprinted::Hidden, Unprinted::Moves]
                .into_iter()
                .find_map(|also| {
                    let show = |t| term_showing(g, Some(scope), &pair.names, t, also, false);
                    let (left, right) = (show(&pair.left), show(&pair.right));
                    // Nor a name of the compiler's own (`%match1`), which
                    // nobody can write.
                    let written = |t: &str| {
                        !t.split('%')
                            .skip(1)
                            .any(|rest| rest.starts_with(|c: char| c.is_alphanumeric()))
                    };
                    let short = |t: &str| t.chars().count() <= 2 * DIFFERENCE_LIMIT && written(t);
                    let within = None;
                    (left != right && short(&left) && short(&right)).then_some((
                        Difference {
                            left,
                            right,
                            within,
                        },
                        also,
                    ))
                })
        })
    })
}

/// `term` as a computation moved between rows by `translate`: the
/// computation, and the operation types of the rows it is moved from and to.
fn computation_moved<'t>(g: &Ev, term: &'t Term) -> Option<(&'t Term, (&'t Term, &'t Term))> {
    let (head, args) = full_spine(bare(term));
    let Term::Def(id) = head else { return None };
    if !g.env.registry().is_def(Builtin::Translate, *id) {
        return None;
    }
    // `[op1] [res1] [op2] [res2] [a] m comp`
    match args[..] {
        [(from, _), _, (to, _), _, _, _, (comp, _)] => Some((comp, (from, to))),
        _ => None,
    }
}

/// The computation inside every move round `term`, and those moves, the
/// first made first.
fn moves<'t>(g: &Ev, term: &'t Term) -> (&'t Term, Vec<(&'t Term, &'t Term)>) {
    let mut term = bare(term);
    let mut moves = Vec::new();
    while let Some((inner, rows)) = computation_moved(g, term) {
        moves.push(rows);
        term = bare(inner);
    }
    moves.reverse();
    (term, moves)
}

/// The types of the operations of the abilities in the row whose operation
/// type is `ops` ([`Printer::row`]).
fn row_abilities(g: &Ev, ops: &Term) -> Vec<DataId> {
    let mut abilities = Vec::new();
    let mut ops = ops.strip_loc();
    while let Term::Data(d, args) = ops
        && is(g, Builtin::Plus, *d)
        && let [ability, rest] = &args[..]
    {
        if let Term::Data(d, _) = ability.strip_loc() {
            abilities.push(*d);
        }
        ops = rest.strip_loc();
    }
    abilities
}

/// Whether `a` and `b` differ, but only in the arguments the compiler fills
/// in: implicit and `auto` arguments.
pub fn differ_only_in_hidden(g: &Ev, a: &Term, b: &Term) -> bool {
    let compare = |explicit_only| first_mismatch(g, a, b, explicit_only, &mut Path::new(&[]));
    matches!(compare(true), Ok(None)) && matches!(compare(false), Ok(Some(_)))
}

/// `a` and `b` with functions written in one form, for printing the two side
/// by side: where one has `x => f x` and the other `f`, or a call of the same
/// function, the first is `f`; with `names`, the binders of `b` take the names
/// of those opposite them in `a`. `None` if that changes nothing, or past
/// [`COMPARED`] layers, or if the two are then the same.
pub fn in_one_form(g: &Ev, a: &Term, b: &Term, names: bool) -> Option<(Term, Term)> {
    with_operation(g, || {
        let mut form = OneForm::new(g, names);
        let (a, b) = form.go(a, b)?;
        // `() => f ()` and `f` aren't equal by computing: where nothing else
        // differs, that is what there is to show.
        (form.changed && !same_term(&a, &b)).then_some((a, b))
    })
}

/// The first `f` that one of `a` and `b` has where the other has
/// `() => f ()`, if that is all that differs between the two, and whether `a`
/// has the lambda. `None` too where that `f` is under a binder of theirs, or
/// past [`COMPARED`] layers.
pub fn thunk_apart(g: &Ev, a: &Term, b: &Term) -> Option<(Term, bool)> {
    with_operation(g, || {
        let mut form = OneForm::new(g, false);
        let (a, b) = form.go(a, b)?;
        form.thunk?.filter(|_| same_term(&a, &b))
    })
}

/// The most layers of two terms that a message compares to say how two sides
/// that print alike differ.
const COMPARED: usize = 50_000;

/// Whether `a` and `b` are calls of one function with as many arguments.
fn same_head(a: &Term, b: &Term) -> bool {
    let ((f, xs), (h, ys)) = (full_spine(a), full_spine(b));
    xs.len() == ys.len() && same_term(bare(f), bare(h))
}

/// The walk of [`in_one_form`].
struct OneForm<'g> {
    g: &'g Ev<'g>,
    names: bool,
    layers: usize,
    changed: bool,
    /// How many binders of the two are around what is compared.
    under: usize,
    /// The first `f` that was `() => f ()` on one side, and whether that was
    /// the first side; `None` inside if it is under a binder.
    thunk: Option<Option<(Term, bool)>>,
}

impl<'g> OneForm<'g> {
    fn new(g: &'g Ev<'g>, names: bool) -> OneForm<'g> {
        OneForm {
            g,
            names,
            layers: COMPARED,
            changed: false,
            under: 0,
            thunk: None,
        }
    }

    /// `None` where there are too many layers.
    fn go(&mut self, a: &Term, b: &Term) -> Option<(Term, Term)> {
        self.layers = self.layers.checked_sub(1)?;
        if self.g.machine.budget.stack_exhausted() {
            return None;
        }
        let (x, y) = (bare(a), bare(b));
        Some(match (x, y) {
            (Term::Lam(n, i, s, p), Term::Lam(m, j, t, q)) if i == j => {
                let (s, t) = self.pair_under(s, t)?;
                let m = self.name(n, m);
                (Term::Lam(n.clone(), *i, s, *p), Term::Lam(m, *j, t, *q))
            }
            (Term::Lam(..), Term::Lam(..)) => (x.clone(), y.clone()),
            (Term::Lam(..), _) => match self.applied(x) {
                Some((f, thunk)) if same_head(&f, y) => {
                    self.found(&f, thunk, true);
                    self.go(&f, y)?
                }
                _ => (x.clone(), y.clone()),
            },
            (_, Term::Lam(..)) => match self.applied(y) {
                Some((f, thunk)) if same_head(x, &f) => {
                    self.found(&f, thunk, false);
                    self.go(x, &f)?
                }
                _ => (x.clone(), y.clone()),
            },
            (Term::App(f, s, i), Term::App(h, t, j)) if i == j && same_head(x, y) => {
                let ((f, h), (s, t)) = (self.pair(f, h)?, self.pair(s, t)?);
                (Term::App(f, s, *i), Term::App(h, t, *j))
            }
            (Term::Pi(n, i, d, c, p), Term::Pi(m, j, e, k, q)) if i == j => {
                let ((d, e), (c, k)) = (self.pair(d, e)?, self.pair_under(c, k)?);
                let m = self.name(n, m);
                (Term::Pi(n.clone(), *i, d, c, *p), Term::Pi(m, *j, e, k, *q))
            }
            (Term::Let(n, d, v, s, o, p), Term::Let(m, e, w, t, r, q)) => {
                let ((d, e), (v, w)) = (self.pair(d, e)?, self.pair(v, w)?);
                let (s, t) = self.pair_under(s, t)?;
                let m = self.name(n, m);
                (
                    Term::Let(n.clone(), d, v, s, *o, *p),
                    Term::Let(m, e, w, t, *r, *q),
                )
            }
            (Term::Eq(ty, l, r), Term::Eq(ty2, l2, r2)) => {
                let ((l, l2), (r, r2)) = (self.pair(l, l2)?, self.pair(r, r2)?);
                (Term::Eq(ty.clone(), l, r), Term::Eq(ty2.clone(), l2, r2))
            }
            (Term::Data(d, xs), Term::Data(e, ys)) if d == e && xs.len() == ys.len() => {
                let (l, r) = self.pairs(xs, ys)?;
                (Term::Data(*d, l), Term::Data(*e, r))
            }
            (Term::Ctor(d, c, xs), Term::Ctor(e, k, ys))
                if d == e && c == k && xs.len() == ys.len() =>
            {
                let (l, r) = self.pairs(xs, ys)?;
                (Term::Ctor(*d, *c, l), Term::Ctor(*e, *k, r))
            }
            (Term::Proj(d, i, s), Term::Proj(e, j, t)) if d == e && i == j => {
                let (s, t) = self.pair(s, t)?;
                (Term::Proj(*d, *i, s), Term::Proj(*e, *j, t))
            }
            _ => (x.clone(), y.clone()),
        })
    }

    fn pair(&mut self, a: &Rc<Term>, b: &Rc<Term>) -> Option<(Rc<Term>, Rc<Term>)> {
        let (a, b) = self.go(a, b)?;
        Some((Rc::new(a), Rc::new(b)))
    }

    /// [`Self::pair`] of what is under a binder of each.
    fn pair_under(&mut self, a: &Rc<Term>, b: &Rc<Term>) -> Option<(Rc<Term>, Rc<Term>)> {
        self.under += 1;
        let pair = self.pair(a, b);
        self.under -= 1;
        pair
    }

    #[allow(clippy::type_complexity)]
    fn pairs(
        &mut self,
        xs: &[Rc<Term>],
        ys: &[Rc<Term>],
    ) -> Option<(Vec<Rc<Term>>, Vec<Rc<Term>>)> {
        let pairs = xs.iter().zip(ys).map(|(x, y)| self.pair(x, y));
        Some(pairs.collect::<Option<Vec<_>>>()?.into_iter().unzip())
    }

    /// The name for the binder `found`, opposite `first`.
    fn name(&mut self, first: &Name, found: &Name) -> Name {
        if !self.names || first == found {
            return found.clone();
        }
        self.changed = true;
        first.clone()
    }

    /// Notes that one side, the `first` or the other, has a lambda for `f`: a
    /// `thunk` if it gives `f` a `()` and not its own parameter, `Some(false)`
    /// if it has other parameters too, and so isn't `() => f ()`.
    fn found(&mut self, f: &Term, thunk: Option<bool>, first: bool) {
        self.changed = true;
        if let Some(alone) = thunk
            && self.thunk.is_none()
        {
            let shown = alone && self.under == 0;
            self.thunk = Some(shown.then(|| (f.clone(), first)));
        }
    }

    /// The `f` of a lambda `x y => f x y`, or of `() => f ()`, and, if it
    /// gives `f` a `()`, whether it has that parameter alone.
    fn applied(&self, lambda: &Term) -> Option<(Term, Option<bool>)> {
        let mut thunk = false;
        let mut binders = Vec::new();
        let mut body = bare(lambda);
        while let Term::Lam(_, icit, inner, _) = body {
            binders.push(*icit);
            body = bare(inner);
        }
        let alone = binders.len() == 1;
        let mut function = body.clone();
        for binder in binders.into_iter().rev() {
            let Term::App(f, arg, icit) = bare(&function) else {
                return None;
            };
            let own = match bare(arg) {
                Term::Var(0) => true,
                Term::Ctor(d, 0, _) if is(self.g, Builtin::UnitType, *d) => {
                    thunk = true;
                    true
                }
                _ => false,
            };
            if !own || binder != *icit || f.mentions(0) {
                return None;
            }
            function = f.unshift(self.g).ok()?;
        }
        Some((function, thunk.then_some(alone)))
    }
}

/// `a` and `b` with the parts they agree on as `…`, for printing the two
/// one above the other so that the difference stands out: matching calls,
/// binders and equations are kept and their parts compared in turn, and a
/// part the same on both sides becomes `…` unless it is small enough to
/// read at a glance (a name, a number, a short call), which keeps the
/// context of the difference. Parts that differ are kept whole, and so are
/// parts nested deeper than the stack lets this walk go.
pub fn elide_agreeing(g: &Ev, a: &Term, b: &Term) -> (Term, Term) {
    // The most nodes an agreeing part may have and still be printed: `x`,
    // `slot.field`, `Parse.digit` stay; `(read values => …)` doesn't.
    const KEPT_NODES: usize = 5;
    // Nodes as printed: arguments the compiler fills in aren't shown.
    fn small(t: &Term) -> bool {
        let mut nodes = 0;
        let mut pending = vec![t];
        while let Some(t) = pending.pop() {
            match bare(t) {
                Term::App(f, _, icit) if *icit != Icit::Explicit => {
                    pending.push(f);
                    continue;
                }
                Term::App(f, a, _) | Term::Pi(_, _, f, a, _) | Term::Eq(_, f, a) => {
                    pending.extend([&**f, &**a]);
                }
                Term::Lam(_, _, b, _) | Term::Proj(_, _, b) => pending.push(b),
                Term::Data(_, xs) | Term::Ctor(_, _, xs) => {
                    pending.extend(xs.iter().map(|x| &**x));
                }
                _ => {}
            }
            nodes += 1;
            if nodes > KEPT_NODES {
                return false;
            }
        }
        true
    }
    /// What each pair of parts came to, by their addresses and `top`: two
    /// terms that share their parts and differ only at the leaves have few
    /// parts, and a great many ways to each.
    type Seen = HashMap<(usize, usize, bool), (Term, Term)>;
    fn elide(g: &Ev, seen: &mut Seen, a: &Term, b: &Term, top: bool) -> (Term, Term) {
        let (x, y) = (bare(a), bare(b));
        if g.machine.budget.stack_exhausted() {
            return (x.clone(), y.clone());
        }
        let at = |t: &Term| std::ptr::from_ref(t) as usize;
        let pair = (at(x), at(y), top);
        if let Some(found) = seen.get(&pair) {
            return found.clone();
        }
        let found = elide_apart(g, seen, x, y, top);
        seen.insert(pair, found.clone());
        found
    }
    fn elide_apart(g: &Ev, seen: &mut Seen, x: &Term, y: &Term, top: bool) -> (Term, Term) {
        if same_term(x, y) {
            return if top || small(x) {
                (x.clone(), y.clone())
            } else {
                (
                    Term::Meta(crate::value::ELIDED),
                    Term::Meta(crate::value::ELIDED),
                )
            };
        }
        let mut pair = |l: &Rc<Term>, r: &Rc<Term>| {
            let (l, r) = elide(g, seen, l, r, false);
            (Rc::new(l), Rc::new(r))
        };
        match (x, y) {
            (Term::App(..), Term::App(..)) => {
                let ((f, xs), (h, ys)) = (full_spine(x), full_spine(y));
                // Arguments are matched from the last, so that two calls of
                // different functions (`Parse.Reads p s` and `Parse.ReadsIn
                // inv p s`) still line up on the arguments they share.
                let paired = xs
                    .iter()
                    .rev()
                    .zip(ys.iter().rev())
                    .take_while(|((_, i), (_, j))| i == j)
                    .count();
                // A call of a lambda or a `match` prints in a form of its
                // own, which a `…` among its arguments would break.
                let named = |t: &Term| matches!(t, Term::Def(_) | Term::Var(_));
                if paired == 0 || !named(f) || !named(h) {
                    return (x.clone(), y.clone());
                }
                let rebuild = |f: &Term, args: Vec<(Term, Icit)>| {
                    args.into_iter().fold(f.clone(), |f, (arg, icit)| {
                        Term::App(Rc::new(f), Rc::new(arg), icit)
                    })
                };
                let (keep_x, keep_y) = (xs.len() - paired, ys.len() - paired);
                let (mut l, mut r): (Vec<_>, Vec<_>) = (
                    xs[..keep_x]
                        .iter()
                        .map(|(t, i)| ((*t).clone(), *i))
                        .collect(),
                    ys[..keep_y]
                        .iter()
                        .map(|(t, i)| ((*t).clone(), *i))
                        .collect(),
                );
                let (f, h) = if keep_x == 0 && keep_y == 0 {
                    elide(g, seen, f, h, true)
                } else {
                    (f.clone(), h.clone())
                };
                for ((p, icit), (q, _)) in xs[keep_x..].iter().zip(&ys[keep_y..]) {
                    let (p, q) = elide(g, seen, p, q, false);
                    l.push((p, *icit));
                    r.push((q, *icit));
                }
                (rebuild(&f, l), rebuild(&h, r))
            }
            (Term::Pi(n, i, d, c, _), Term::Pi(m, j, e, k, _)) if i == j => {
                let ((d, e), (c, k)) = (pair(d, e), pair(c, k));
                (
                    Term::Pi(n.clone(), *i, d, c, ProofMark::Unknown),
                    Term::Pi(m.clone(), *j, e, k, ProofMark::Unknown),
                )
            }
            (Term::Lam(n, i, s, _), Term::Lam(m, j, t, _)) if i == j => {
                let (s, t) = pair(s, t);
                (
                    Term::Lam(n.clone(), *i, s, ProofMark::Unknown),
                    Term::Lam(m.clone(), *j, t, ProofMark::Unknown),
                )
            }
            (Term::Eq(ty, l, r), Term::Eq(ty2, l2, r2)) => {
                let ((l, l2), (r, r2)) = (pair(l, l2), pair(r, r2));
                (Term::Eq(ty.clone(), l, r), Term::Eq(ty2.clone(), l2, r2))
            }
            (Term::Data(d, xs), Term::Data(e, ys)) if d == e && xs.len() == ys.len() => {
                let (l, r): (Vec<_>, Vec<_>) = xs.iter().zip(ys).map(|(p, q)| pair(p, q)).unzip();
                (Term::Data(*d, l), Term::Data(*e, r))
            }
            (Term::Ctor(d, c, xs), Term::Ctor(e, k, ys))
                if d == e && c == k && xs.len() == ys.len() =>
            {
                let (l, r): (Vec<_>, Vec<_>) = xs.iter().zip(ys).map(|(p, q)| pair(p, q)).unzip();
                (Term::Ctor(*d, *c, l), Term::Ctor(*e, *k, r))
            }
            (Term::Proj(d, i, s), Term::Proj(e, j, t)) if d == e && i == j => {
                let (s, t) = pair(s, t);
                (Term::Proj(*d, *i, s), Term::Proj(*e, *j, t))
            }
            _ => (x.clone(), y.clone()),
        }
    }
    with_operation(g, || elide(g, &mut Seen::default(), a, b, true))
}

/// [`value_for_message`], for a term.
pub fn term_for_message(g: &Ev, names: &[Name], term_: &Term) -> String {
    with_operation(g, || {
        term_within(g, None, names, term_, MESSAGE_LIMIT, Prec::Arrow, None)
    })
}

/// [`term_for_message`], with names as `scope` writes them.
pub fn term_for_message_in(g: &Ev, scope: &dyn NameScope, names: &[Name], term_: &Term) -> String {
    with_operation(g, || {
        term_within(
            g,
            Some(scope),
            names,
            term_,
            MESSAGE_LIMIT,
            Prec::Arrow,
            Some(&[]),
        )
    })
}

/// [`term_for_message_in`], for what a term computes to, its calls unfolded:
/// the proofs in a decision are left out.
pub fn computed_for_message_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    term_: &Term,
) -> String {
    with_operation(g, || {
        term_within_as(
            g,
            Some(scope),
            false,
            names,
            term_,
            MESSAGE_LIMIT,
            Prec::Arrow,
            Some(&[]),
            false,
            true,
        )
    })
}

/// Whether the test of a decision that is still a call is in `term`: it may
/// be written `a == b` once that is worked out ([`NameScope::reported`]).
pub fn has_decision_test(g: &Ev, term: &Term) -> bool {
    let Some(decidable) = g.env.registry().data(Builtin::Decidable) else {
        return false;
    };
    term.subterms().any(|(t, _)| {
        matches!(t, Term::Proj(d, 0, decision) if *d == decidable
            && matches!(explicit_spine(decision).0, Term::Def(_)))
    })
}

/// [`term_for_message_in`], with `Bool` facts written in full form
/// ([`value_for_message_full_bool_in`]).
pub fn term_for_message_full_bool_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    term_: &Term,
) -> String {
    with_operation(g, || {
        term_within_as(
            g,
            Some(scope),
            false,
            names,
            term_,
            MESSAGE_LIMIT,
            Prec::Arrow,
            Some(&[]),
            true,
            false,
        )
    })
}

/// The operator (`==`, `!=`, `<` or `<=`) and the sides of `term`, if it is
/// a `Bool` comparison as one elaborates.
pub fn bool_comparison<'t>(g: &Ev, term: &'t Term) -> Option<(&'static str, &'t Term, &'t Term)> {
    let (op, _, left, right) = Printer::new(g, None).operation(term)?;
    matches!(op, "==" | "!=" | "<" | "<=").then_some((op, left, right))
}

/// The longest a term may be in a goal (docs/proposals/lsp-goal-holes.md
/// §3.3): a goal is the one place the whole term matters.
const GOAL_LIMIT: usize = 4000;

/// [`value_for_message_in`], with the larger limit of a goal's types.
///
/// `predicates[level]` says whether the context variable at that level has a
/// type ending in `Prop` ([`predicate_flags`]), so that `(n: Nat) → p n` is
/// written as a `∀`; a level past its end is not one.
///
/// This is a goal's computed form (D3954), so a native over calls that are
/// stuck is run ([`crate::value::quote_shown_computed_at_most`]), where a
/// message keeps it as written (D3964).
pub fn value_for_goal(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    predicates: &[bool],
    value: &Value,
) -> String {
    with_operation(g, || {
        let read = within_shown_work(g, || {
            crate::value::quote_shown_computed_at_most(g, names.len(), value, SHOWN_NODES)
        });
        // Where computing gives no answer, whether the value is too large,
        // costs too much or recurses too deeply, the calls are written as
        // calls, which computes nothing. The read is on a budget of its own,
        // as the one that failed may have ended the running operation.
        let t = match read.map(Option::flatten) {
            Ok(Some(t)) => t,
            // It does compute where a value was made without its calls, or
            // to apply a function to show its body, so its big-number work
            // is bounded too.
            _ => match g.machine.budget.aside(Limits::default(), || {
                (g.machine.budget).limited_words(crate::budget::read_words(), || {
                    quote_as_written_shown(g, names.len(), value)
                })
            }) {
                Ok(Some(t)) => t,
                _ => return "…".into(),
            },
        };
        term_within(
            g,
            Some(scope),
            names,
            &t,
            GOAL_LIMIT,
            Prec::Arrow,
            Some(predicates),
        )
    })
}

/// [`value_for_goal`], but as it was written: every call stays a call, so
/// that `beats Rock Rock = False` isn't printed as `False = False`
/// (D3522). `None` if the value can't be read back.
pub fn value_for_goal_as_written(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    predicates: &[bool],
    value: &Value,
) -> Option<String> {
    with_operation(g, || {
        let read = || quote_as_written_shown(g, names.len(), value);
        let words = crate::budget::read_words();
        let t = g.machine.budget.limited_words(words, read).ok()??;
        Some(term_within(
            g,
            Some(scope),
            names,
            &t,
            GOAL_LIMIT,
            Prec::Arrow,
            Some(predicates),
        ))
    })
}

/// [`value_for_goal`], for a term already read back: a step's statement as
/// written, where the value's normal form has computed a side away and so
/// can't give the written side back (SW-2942).
pub fn term_for_goal_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    predicates: &[bool],
    term_: &Term,
) -> String {
    with_operation(g, || {
        term_within(
            g,
            Some(scope),
            names,
            term_,
            GOAL_LIMIT,
            Prec::Arrow,
            Some(predicates),
        )
    })
}

/// Whether the type `ty` (a value under `level` binders) is
/// `Prop`, or a function type into it: the variable is a predicate, and
/// applied to arguments it is a proposition.
pub fn is_predicate_type(g: &Ev, level: usize, ty: &Value) -> bool {
    let Ok(mut t) = shown(g, level, ty) else {
        return false;
    };
    loop {
        match t.strip_loc() {
            Term::Pi(_, _, _, b, _) => t = (**b).clone(),
            Term::Sort(Sort::Prop) => return true,
            _ => return false,
        }
    }
}

/// [`value_for_message_in`] for one side of an equation shown as `a = b`:
/// in brackets if it's an operation that binds more loosely than `=`
/// (`(n < n) = True`).
pub fn side_for_message_in(g: &Ev, scope: &dyn NameScope, names: &[Name], value: &Value) -> String {
    with_operation(g, || {
        value_within(
            g,
            Some(scope),
            names,
            value,
            MESSAGE_LIMIT,
            Prec::Add,
            Some(&[]),
        )
    })
}

/// [`side_for_message_in`] for a term already read back, at most `limit`
/// characters of it.
pub fn side_term_for_message_in(
    g: &Ev,
    scope: &dyn NameScope,
    names: &[Name],
    term_: &Term,
    limit: usize,
) -> String {
    with_operation(g, || {
        term_within(g, Some(scope), names, term_, limit, Prec::Add, Some(&[]))
    })
}

/// [`term_within`] for a value, with calls shown as written.
fn value_within(
    g: &Ev,
    scope: Option<&dyn NameScope>,
    names: &[Name],
    value: &Value,
    limit: usize,
    prec: Prec,
    goal: Option<&[bool]>,
) -> String {
    value_within_as(g, scope, names, value, limit, prec, goal, false)
}

#[allow(clippy::too_many_arguments)]
fn value_within_as(
    g: &Ev,
    scope: Option<&dyn NameScope>,
    names: &[Name],
    value: &Value,
    limit: usize,
    prec: Prec,
    goal: Option<&[bool]>,
    full_bool_equations: bool,
) -> String {
    let Ok(t) = shown(g, names.len(), value) else {
        return "…".into();
    };
    term_within_as(
        g,
        scope,
        false,
        names,
        &t,
        limit,
        prec,
        goal,
        full_bool_equations,
        false,
    )
}

/// [`term_for_message`] at precedence `prec`, with a result longer than
/// `limit` characters shortened; as a `goal` (with its context's
/// `predicates`), writing decided equations ([`Printer::equations`]).
fn term_within(
    g: &Ev,
    scope: Option<&dyn NameScope>,
    names: &[Name],
    term_: &Term,
    limit: usize,
    prec: Prec,
    goal: Option<&[bool]>,
) -> String {
    term_within_as(
        g, scope, false, names, term_, limit, prec, goal, false, false,
    )
}

/// [`term_within`]; with `plain_fallback`, a name the scope can't write
/// shorter is written as without a scope (`Effect.Effects`), not from the
/// root (`Std.Effect.Effects`); with `computed`, a decision's proofs are left
/// out ([`Printer::computed`]).
#[allow(clippy::too_many_arguments)]
fn term_within_as(
    g: &Ev,
    scope: Option<&dyn NameScope>,
    plain_fallback: bool,
    names: &[Name],
    term_: &Term,
    limit: usize,
    prec: Prec,
    goal: Option<&[bool]>,
    full_bool_equations: bool,
    computed: bool,
) -> String {
    note_failed_mention(g, names.len(), term_);
    let printer = || {
        let printer = Printer::new(g, scope);
        printer.computed.set(computed);
        printer.plain_fallback.set(plain_fallback);
        printer.full_bool_equations.set(full_bool_equations);
        printer.equations.set(goal.is_some());
        printer.omit_ctor_implicit.set(goal.is_some());
        *printer.predicates.borrow_mut() = goal.unwrap_or_default().to_vec();
        printer
    };
    let full_terms = full_terms();
    // Printing a term builds its text from the inside out, so a huge one
    // (a closed list of 130,000 sequences, AoC 2024 day 22) takes minutes
    // and gigabytes; one this big is longer than `limit` anyway.
    let too_big = !full_terms && term_.subterms().nth(FULL_PRINT_NODES).is_some();
    // Every printed level of nesting writes at least a character, so a
    // term nested `limit` levels deep can't fit: the print stops there
    // instead of going as deep as the term does (a stack of a thousand
    // calls, in the playground's small one).
    let full = if too_big {
        None
    } else {
        let mut ns = names.to_vec();
        let printer = printer();
        if !full_terms {
            printer.max_depth.set(Some(limit));
        }
        let text = printer.print(&mut ns, term_, prec);
        Some((text, printer.cut.get()))
    };
    if let Some((full, cut)) = &full
        && !cut
        && (full.chars().count() <= limit || full_terms)
    {
        return full.clone();
    }
    let full = full.map(|(text, _)| text);
    // Reprint with less and less depth until it fits.
    for depth in (1..=10).rev() {
        let mut ns = names.to_vec();
        let printer = printer();
        printer.max_depth.set(Some(depth));
        let text = printer.print(&mut ns, term_, prec);
        if text.chars().count() <= limit {
            return text;
        }
    }
    // Still too wide (a long list, say): cut it off.
    let wide = full.unwrap_or_else(|| {
        let mut ns = names.to_vec();
        let printer = printer();
        printer.max_depth.set(Some(10));
        printer.print(&mut ns, term_, prec)
    });
    let mut text: String = wide.chars().take(limit).collect();
    text.push('…');
    text
}

/// A term of more nodes than this is not printed in full by
/// [`term_within`]: the text would be far longer than any limit.
const FULL_PRINT_NODES: usize = 20_000;

/// How many entries of a `Map` a goal or message shows before `…`; a map's
/// raw tree is no way to read its contents anyway (SW-3432).
const MAP_ENTRIES_SHOWN: usize = 8;

/// What a `Map` value was made from: a list of its entries, or its raw
/// tree.
enum MapSource<'t> {
    List(&'t Term),
    Tree(&'t Term),
}

/// What the quotient `raw`, a `Map`'s one field, was made from. `None` if
/// that is neither a list nor a raw tree.
fn map_source<'t>(g: &Ev, raw: &'t Term) -> Option<MapSource<'t>> {
    let Term::Quot(QuotForm::Mk, quot_args, _, _) = raw.strip_loc() else {
        return None;
    };
    let representative = quot_args.last()?.strip_loc();
    // Built from a list: `Map.Raw.fromListFast xs` (or `fromList`,
    // `fromListChecked`). Its first explicit argument is the list.
    let (head, spine) = full_spine(representative);
    if let Term::Def(id) = head
        && let "Std.Map.Raw.fromListFast" | "Std.Map.Raw.fromList" | "Std.Map.Raw.fromListChecked" =
            &*g.def(*id).path
        && let Some((list, _)) = (spine.iter()).find(|(_, icit)| *icit == Icit::Explicit)
    {
        return Some(MapSource::List(list));
    }
    // Read back as a raw map's record: its tree, in key order.
    let Term::Ctor(raw_data, 0, raw_args) = representative else {
        return None;
    };
    if &*g.data(*raw_data).path != "Std.Map.Raw" {
        return None;
    }
    let tree_at = (g.data(*raw_data).ctors().first()?.fields.iter())
        .position(|(field, _)| &**field == "tree")?;
    Some(MapSource::Tree(raw_args.get(tree_at)?))
}

/// The keys and values of a `Map.Tree`, in key order, into `entries`: `most`
/// of them at most. `None` if `tree` isn't one.
fn map_tree_entries<'t>(
    g: &Ev,
    tree: &'t Term,
    most: usize,
    entries: &mut Vec<(&'t Term, &'t Term)>,
) -> Option<()> {
    if entries.len() >= most {
        return Some(());
    }
    let Term::Ctor(d, c, args) = tree.strip_loc() else {
        return None;
    };
    if &*g.data(*d).path != "Std.Map.Tree" {
        return None;
    }
    let ctors = g.data(*d).ctors();
    match c {
        0 if &*ctors.first()?.name == "Tip" => Some(()),
        1 if &*ctors.get(1)?.name == "Bin" => {
            let fields = &ctors[1].fields;
            let at = |name: &str| fields.iter().position(|(field, _)| &**field == name);
            let (left, key, value, right) = (at("left")?, at("key")?, at("value")?, at("right")?);
            map_tree_entries(g, args.get(left)?, most, entries)?;
            if entries.len() >= most {
                return Some(());
            }
            entries.push((args.get(key)?, args.get(value)?));
            map_tree_entries(g, args.get(right)?, most, entries)
        }
        _ => None,
    }
}

/// The entries of a `Map`, each a key and its value, or the items of a `Set`
/// as its map's keys; and whether it is a set. All of them, where a message
/// shows only the first few. A map made from a list has that list's entries,
/// where a later one replaces one with the same key. `None` for a value whose
/// entries can't be read.
pub fn collection_entries<'t>(g: &Ev, term: &'t Term) -> Option<(bool, Vec<(&'t Term, &'t Term)>)> {
    let field = |term: &'t Term, of: &str| match term.strip_loc() {
        Term::Ctor(d, 0, args) if &*g.data(*d).path == of && args.len() == 1 => Some(&*args[0]),
        _ => None,
    };
    let items = field(term, "Std.Set");
    let raw = field(items.unwrap_or(term), "Std.Map")?;
    let mut entries = Vec::new();
    match map_source(g, raw)? {
        MapSource::List(list) => {
            for entry in list_literal(g, list)? {
                match entry.strip_loc() {
                    Term::Ctor(d, 0, parts) if is(g, Builtin::Pair, *d) && parts.len() == 2 => {
                        entries.push((&*parts[0], &*parts[1]));
                    }
                    _ => return None,
                }
            }
        }
        MapSource::Tree(tree) => map_tree_entries(g, tree, usize::MAX, &mut entries)?,
    }
    Some((items.is_some(), entries))
}

/// `[a, b]`, or `[a, b, …]` where there are `more`.
fn cut_list(shown: &[String], more: bool) -> String {
    format!("[{}{}]", shown.join(", "), if more { ", …" } else { "" })
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    Arrow,
    /// `p ↔ q`: between `->` and `||`, not associative (D1202).
    Iff,
    /// `p || q`, then `p && q`: looser than comparisons, grouping to the right.
    Or,
    And,
    Eq,
    /// `a ..< b`, `a ..= b`: between comparisons and `+` and `++`, not
    /// associative.
    Range,
    /// `a ++ b`: looser than `+`, grouping to the right.
    Append,
    /// `a ∪ b`, then `a ∩ b`: between `++` and `+`, grouping to the left
    /// (D3931).
    Union,
    Intersect,
    Add,
    /// `*`, `/`, `%`: tighter than `+`, looser than composition.
    Mul,
    /// `g ∘ f`: tighter than `*`, looser than a prefix minus, grouping to
    /// the right.
    Compose,
    /// A prefix minus: tighter than `*`, looser than application.
    Neg,
    App,
    Atom,
}

/// A branch of a `Bool` `if`: its parameter, and a body that doesn't use it
/// (`Printer::bool_if`).
type Branch = (Name, Rc<Term>);

/// What [`Printer::dot_call`] made of a call.
enum Dot {
    /// The dot form.
    Call((String, Prec)),
    /// Not a dot call, and the receiver was printed to find that out
    /// (at [`Prec::Atom`], as an argument is): the plain call reuses it.
    Declined(String),
    /// Not a dot call, nothing printed.
    No,
}

/// What fixes the type of the term being printed, as far as a `Vec` or
/// `NonEmptyList` in brackets cares: bare brackets read back as one only
/// where the type they are checked against says so, and as a `List`
/// elsewhere (docs/proposals/vec-literals.md).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Expect {
    /// Nothing does: an argument to a generic parameter, a dot receiver,
    /// the left of `=`. Brackets here carry their type, `([x, ..v]: Vec _ _)`.
    Unknown,
    /// Only the head type, from an annotation with holes: brackets are bare,
    /// their parts are [`Expect::Unknown`].
    Shape,
    /// All of it: the whole term shown, the right of `=`, an argument to a
    /// `Vec` parameter, and the parts of a constructor whose own type is
    /// known.
    Known,
    /// The left of an `=` that will carry the equation's type if brackets
    /// or a `!=` inside it need one ([`Printer::eq_lhs`]).
    Root,
}

impl Expect {
    /// What a constructor's fields, a tuple's parts or a list's items get
    /// from the term they are part of.
    fn inner(self) -> Expect {
        match self {
            Expect::Shape => Expect::Unknown,
            other => other,
        }
    }
}

/// What a parameter of a definition says of the argument it is given
/// ([`Printer::params`]).
enum Param {
    /// It is a `Vec` or a `NonEmptyList`, which fixes the type of brackets.
    Brackets,
    /// It is a field, `.id`, and no argument before it says of what: this is
    /// its type, `FieldOf Guest Nat`.
    Field(Term),
    /// Nothing that how the argument is written needs.
    Open,
}

struct Printer<'g> {
    g: &'g Ev<'g>,
    /// What fixes the type of the next term printed ([`Printer::print_as`]);
    /// `None` is [`Expect::Known`] for a whole term and [`Expect::Unknown`]
    /// for a part of one.
    expect: Cell<Option<Expect>>,
    /// What fixes the type of the term [`Printer::go`] is printing.
    here: Cell<Expect>,
    /// How many terms [`Printer::go`] is inside.
    inside: Cell<usize>,
    /// Whether brackets or a `!=` under an [`Expect::Root`] were printed bare.
    root_used: Cell<bool>,
    /// Whether something was too deeply nested to print, and shown as `…`.
    elided: Cell<bool>,
    /// For messages: parts nested deeper than this are shown as `…`.
    max_depth: Cell<Option<usize>>,
    /// Whether `max_depth` cut something off.
    cut: Cell<bool>,
    depth: Cell<usize>,
    /// Show the arguments the compiler fills in, `f [x] [auto p] y`.
    show_hidden: Cell<bool>,
    /// Show a computation the compiler moved into a row with the same
    /// abilities in another order as `(c as {…})`, the row it was moved to:
    /// for two types that print the same without the moves.
    show_moves: Cell<bool>,
    /// Write the operators in ASCII (`&&`, `!=`, `->`), for text a
    /// JavaScript developer reads (D1223).
    ascii: Cell<bool>,
    /// Write calls as calls: no dot calls, no `++` for the appends.
    calls: Cell<bool>,
    /// Write every node as what it is, with no notation ([`term_core`]).
    core: Cell<bool>,
    /// Write a decided equation as the `a == b` that elaborates to it
    /// ([`Printer::decided_equation`]): in a goal, which is pasted back.
    equations: Cell<bool>,
    /// Leave out a constructor's implicit fields (`VCons x xs`, not
    /// `VCons n x xs`): in a goal only. A message may be about exactly such
    /// a field (a termination argument that grows in it), so it prints them.
    omit_ctor_implicit: Cell<bool>,
    /// Write one `…` for the fields of a constructor that are proofs
    /// ([`data_in`]).
    omit_proofs: Cell<bool>,
    /// Write the next `p → Void` as an arrow instead of `¬p`
    /// ([`term_not_unfolded`]).
    unfold_not: Cell<bool>,
    /// Write a case tree's arms rather than `case x of …`
    /// ([`term_with_cases`]).
    show_cases: Cell<bool>,
    /// The names in scope, to shorten declarations' names by; without it,
    /// names are written from the root.
    scope: Option<&'g dyn NameScope>,
    /// A name the scope can't shorten is written as without a scope.
    plain_fallback: Cell<bool>,
    /// Write a `Bool` fact `e = True` in full rather than as the proposition
    /// `e`, so both sides of a mismatch show the same form (SW-7179).
    full_bool_equations: Cell<bool>,
    /// Write a decision's record with its test alone, `{ holds = t, sound =
    /// …, complete = … }`: in what a term computes to, where the proofs are
    /// the insides of a definition the reader called
    /// ([`computed_for_message_in`]).
    computed: Cell<bool>,
    /// What decides an equation by `==`, where there is no `scope` to say
    /// ([`term_deciding`]).
    decider: RefCell<Option<&'g dyn NameScope>>,
    /// Parts printed as a given text in place of their structure
    /// ([`term_shown`]).
    shown: RefCell<Option<&'g Shown<'g>>>,
    /// By context level, whether the variable's type ends in `Prop`
    /// ([`is_predicate_type`]); empty when the types aren't known.
    predicates: RefCell<Vec<bool>>,
    /// What `scope` said each written name means, by declaration.
    meant: RefCell<HashMap<(Declaration, String), bool>>,
}

impl Drop for Printer<'_> {
    fn drop(&mut self) {
        if let Some(scope) = self.scope {
            scope.end_printing();
        }
        if let Some(decider) = *self.decider.borrow() {
            decider.end_printing();
        }
    }
}

impl<'g> Printer<'g> {
    fn new(g: &'g Ev<'g>, scope: Option<&'g dyn NameScope>) -> Self {
        if let Some(scope) = scope {
            scope.begin_printing();
        }
        Printer {
            g,
            expect: Cell::new(None),
            here: Cell::new(Expect::Known),
            inside: Cell::new(0),
            root_used: Cell::new(false),
            elided: Cell::new(false),
            max_depth: Cell::new(None),
            cut: Cell::new(false),
            depth: Cell::new(0),
            show_hidden: Cell::new(false),
            show_moves: Cell::new(false),
            ascii: Cell::new(false),
            calls: Cell::new(false),
            core: Cell::new(false),
            equations: Cell::new(false),
            omit_ctor_implicit: Cell::new(false),
            omit_proofs: Cell::new(false),
            unfold_not: Cell::new(false),
            show_cases: Cell::new(false),
            scope,
            plain_fallback: Cell::new(false),
            full_bool_equations: Cell::new(false),
            computed: Cell::new(false),
            decider: RefCell::new(None),
            shown: RefCell::new(None),
            predicates: RefCell::new(Vec::new()),
            meant: RefCell::new(HashMap::default()),
        }
    }

    /// The name of `declaration` (`name`, from its module's root) as its
    /// shortest trailing part that means `declaration` in the scope,
    /// skipping a part whose first component is a variable in `names`
    /// (which would mean the variable). Else its whole name as the scope
    /// writes it ([`NameScope::full_name`]: `Std.List.count`, where
    /// `List.count` needs an import); `name` if there is no scope.
    fn short_name(&self, names: &[Name], name: &str, declaration: Declaration) -> String {
        let Some(scope) = self.scope else {
            return name.to_string();
        };
        if name.contains('%') {
            return name.to_string();
        }
        let full = scope.full_name(declaration);
        let parts: Vec<&str> = full.split('.').collect();
        // The trailing parts, shortest first, and the aliases, each after
        // the trailing part with as many components.
        let mut tried: Vec<String> = (1..parts.len())
            .rev()
            .map(|start| parts[start..].join("."))
            .collect();
        for alias in scope.aliases(&full) {
            let n = alias.split('.').count();
            let at = tried
                .iter()
                .position(|t| t.split('.').count() > n)
                .unwrap_or(tried.len());
            tried.insert(at, alias);
        }
        for written in tried {
            let first = written.split('.').next().unwrap_or("");
            if names.iter().any(|x| **x == *first) {
                continue;
            }
            let meant = *self
                .meant
                .borrow_mut()
                .entry((declaration, written.clone()))
                .or_insert_with(|| scope.names(&written, declaration));
            if meant {
                return written;
            }
        }
        if self.plain_fallback.get() {
            return name.to_string();
        }
        full
    }

    /// The owner of the generated definition `of` (`T` of `T.%instOrd`), as
    /// [`Printer::short_name`] writes it; as given if it names no
    /// declaration. Found by its path: a program's type may have the name of
    /// one of the library's.
    fn owner_name(&self, names: &[Name], owner: &str, of: DefId) -> String {
        if self.scope.is_none() {
            return owner.to_string();
        }
        let def = self.g.def(of);
        let generated = def.name.strip_prefix(owner).unwrap_or_default();
        let path = def.path.strip_suffix(generated).unwrap_or(&def.path);
        let env = self.g.env;
        if let Some(d) = env.datas().iter().position(|d| &*d.path == path) {
            return self.short_name(names, owner, Declaration::Data(DataId(d)));
        }
        match env.defs().iter().position(|d| &*d.path == path) {
            Some(i) => self.short_name(names, owner, Declaration::Def(DefId(i))),
            None => owner.to_string(),
        }
    }

    /// Definition `id`'s name, as [`Printer::short_name`] writes it.
    fn def_name(&self, names: &[Name], id: DefId) -> String {
        let name = &self.g.def(id).name;
        if name.contains('%') {
            return def_display(name, &|owner| self.owner_name(names, owner, id));
        }
        self.short_name(names, name, Declaration::Def(id))
    }

    /// Data type `d`'s name, as [`Printer::short_name`] writes it.
    fn data_name(&self, names: &[Name], d: DataId) -> String {
        self.short_name(names, &self.g.data(d).name, Declaration::Data(d))
    }

    /// Constructor `c` of `d`'s name, as the scope writes it.
    fn ctor_text(&self, d: DataId, c: usize) -> String {
        let mut text = (self.scope)
            .and_then(|scope| scope.ctor_name(d, c))
            .unwrap_or_else(|| self.g.data(d).ctors[c].name.to_string());
        // An ability's operation is a constructor named `%op`, which
        // source can't write; it is shown as the operation's own
        // name, `Parse.mark`.
        if let Some(op) = text.strip_prefix('%') {
            text = format!("{}.{op}", self.g.data(d).name);
        } else if let Some((ability, op)) = text.rsplit_once(".%") {
            text = format!("{ability}.{op}");
        }
        text
    }

    /// Whether `head` is an open goal's assumption. A failed declaration's
    /// stand-in isn't: it is shown by its name, as the reader wrote it.
    fn is_assumed(&self, head: &Term) -> bool {
        matches!(head, Term::Def(id) if self.g.def(*id).is_open_goal())
    }

    /// `unicode`, or `ascii` when printing for JavaScript.
    fn sym(&self, unicode: &'static str, ascii: &'static str) -> &'static str {
        if self.ascii.get() { ascii } else { unicode }
    }

    fn print(&self, names: &mut Vec<Name>, term: &Term, prec: Prec) -> String {
        let (text, own) = self.go(names, term);
        if own < prec {
            format!("({text})")
        } else {
            text
        }
    }

    /// `{A args, B | e}`, if `ops` is the operation type of a row: a chain of
    /// `Plus` ending in `NoOp` or `rowOp e`.
    fn row(&self, names: &mut Vec<Name>, ops: &Term) -> Option<String> {
        self.row_with(names, ops, false)
    }

    /// [`Printer::row`], with `Partial` last among the abilities if
    /// `partial` (the row of a `Delay`) or if the row has a partial group's
    /// own requests (`Rec A`), which its definitions say with `Partial`.
    fn row_with(&self, names: &mut Vec<Name>, ops: &Term, mut partial: bool) -> Option<String> {
        let mut labels = Vec::new();
        let mut ops = ops.strip_loc();
        let tail = loop {
            match ops {
                Term::Data(d, args) if is(self.g, Builtin::Plus, *d) && args.len() == 2 => {
                    match args[0].strip_loc() {
                        Term::Data(d, _) if is_loaded(self.g, Builtin::Rec, *d) => partial = true,
                        label => labels.push(self.print(names, label, Prec::Arrow)),
                    }
                    ops = args[1].strip_loc();
                }
                Term::Data(d, _) if is(self.g, Builtin::NoOp, *d) => break None,
                Term::App(f, e, _) if matches!(f.strip_loc(), Term::Def(id) if self.g.env.registry().is_def(Builtin::RowOp, *id)) =>
                {
                    // A row that a variable stands for is part of this one:
                    // `{A, B}`, never `{A | {B}}`.
                    match e.strip_loc() {
                        Term::Ctor(d, c, fields)
                            if self.g.env.registry().ctor(Builtin::RowOps) == Some((*d, *c))
                                && !fields.is_empty() =>
                        {
                            ops = fields[0].strip_loc();
                        }
                        Term::Ctor(d, c, _)
                            if self.g.env.registry().ctor(Builtin::RowEmpty) == Some((*d, *c)) =>
                        {
                            break None;
                        }
                        e => break Some(self.print(names, e, Prec::App)),
                    }
                }
                _ => return None,
            }
        };
        if partial {
            labels.push("Partial".to_string());
        }
        Some(match (labels.is_empty(), tail) {
            (true, Some(t)) => format!("{{{t}}}"),
            (_, Some(t)) => format!("{{{} | {t}}}", labels.join(", ")),
            (_, None) => format!("{{{}}}", labels.join(", ")),
        })
    }

    /// The last element of an open list: `..xs`, or `…` where the tail is
    /// left out, as the rest of a list too long to show.
    fn spread(&self, names: &mut Vec<Name>, tail: &Term) -> String {
        match self.print_part(names, tail, Prec::Arrow) {
            left_out if left_out == "…" => left_out,
            shown => format!("..{shown}"),
        }
    }

    /// The text inside list brackets, from its pieces: `[a, b, ..xs, c]`.
    fn bracket_items(&self, names: &mut Vec<Name>, pieces: &[ListPiece]) -> String {
        let shown: Vec<String> = pieces
            .iter()
            .map(|piece| match piece {
                ListPiece::Item(item) => self.print_part(names, item, Prec::Arrow),
                ListPiece::Spread(list) => self.spread(names, list),
            })
            .collect();
        format!("[{}]", shown.join(", "))
    }

    /// [`Printer::print`], with `expect` saying what fixes `term`'s type.
    fn print_as(&self, names: &mut Vec<Name>, term: &Term, prec: Prec, expect: Expect) -> String {
        self.expect.set(Some(expect));
        self.print(names, term, prec)
    }

    /// [`Printer::print_as`] for a part of the term being printed, which
    /// gets what fixes its type from it ([`Expect::inner`]).
    fn print_part(&self, names: &mut Vec<Name>, term: &Term, prec: Prec) -> String {
        self.print_as(names, term, prec, self.here.get().inner())
    }

    fn go(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        if self.core.get() {
            return self.go_core(names, term);
        }
        if matches!(term, Term::Loc(..) | Term::Ann(..)) {
            return self.go_node(names, term);
        }
        if let Some(shown) = *self.shown.borrow()
            && matches!(term, Term::Ctor(..))
            && let Some(text) = shown(term)
        {
            return (text, Prec::Atom);
        }
        // A field given as a value, as the section that wrote it: its
        // record of a getter, a setter and their proofs says nothing a
        // reader wants, and is cut short wherever it is shown.
        if matches!(term, Term::Ctor(..) | Term::App(..))
            && let Some(names) = field_section(self.g, term)
        {
            self.expect.take();
            return (format!("(.{})", names.join(".")), Prec::Atom);
        }
        let inside = self.inside.get();
        let here = self.expect.take().unwrap_or(if inside == 0 {
            Expect::Known
        } else {
            Expect::Unknown
        });
        let depth = self.depth.get();
        if self.max_depth.get().is_some_and(|m| depth >= m) && !is_atomic(term) {
            self.cut.set(true);
            return ("…".into(), Prec::Atom);
        }
        if matches!(here, Expect::Unknown | Expect::Root) && self.typed_brackets(term).is_some() {
            if here == Expect::Unknown {
                return self.typed_with_holes(names, term);
            }
            self.root_used.set(true);
        }
        // The left of `=` isn't read against a type, so there `a != b` is the
        // proposition, and the `Bool` needs its type written:
        // `(a != b: Bool) = True`.
        if here == Expect::Root && self.tests_unequal(term) {
            self.root_used.set(true);
        }
        let saved = self.here.replace(here);
        self.inside.set(inside + 1);
        self.depth.set(depth + 1);
        let result = self.go_node(names, term);
        self.depth.set(depth);
        self.inside.set(inside);
        self.here.set(saved);
        result
    }

    /// [`Printer::go`] for [`term_core`]: each node as what it is. Every form
    /// is matched here, none passed on to the methods that write notations.
    #[inline(never)]
    fn go_core(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        if self.g.machine.budget.stack_exhausted() {
            self.elided.set(true);
            return ("…".into(), Prec::Atom);
        }
        let hidden = self.show_hidden.get();
        match term {
            Term::Loc(_, t) => self.go(names, t),
            Term::Ann(t, ty) => {
                if !hidden {
                    return self.go(names, t);
                }
                let t = self.print(names, t, Prec::Iff);
                let ty = self.print(names, ty, Prec::Arrow);
                (format!("({t}: {ty})"), Prec::Atom)
            }
            Term::Var(ix) => {
                let name = names
                    .len()
                    .checked_sub(ix + 1)
                    .map_or_else(|| format!("?{ix}"), |l| names[l].to_string());
                (name, Prec::Atom)
            }
            Term::Def(id) => (self.g.def(*id).name.to_string(), Prec::Atom),
            Term::Meta(m) => (format!("?{m}"), Prec::Atom),
            Term::Refl => ("Refl".into(), Prec::Atom),
            Term::Sort(_) | Term::Nat(_) => self.go_leaf(names, term),
            Term::Chars(chars) => (format!("\"{}\"", escape(chars.as_slice(), '"')), Prec::Atom),
            Term::Data(d, args) => {
                let head = self.g.data(*d).name.to_string();
                self.applied(names, head, args.iter().map(|a| &**a))
            }
            Term::Ctor(d, c, args) => {
                let head = self.ctor_text(*d, *c);
                self.applied(names, head, args.iter().map(|a| &**a))
            }
            Term::App(..) => {
                let (head, args) = full_spine(term);
                let mut text = self.print(names, head, Prec::App);
                let mut any = false;
                for (arg, icit) in args {
                    let shown = match icit {
                        Icit::Explicit => self.print(names, arg, Prec::Atom),
                        _ if !hidden => continue,
                        Icit::Implicit => format!("[{}]", self.print(names, arg, Prec::Arrow)),
                        Icit::Auto => format!("[auto {}]", self.print(names, arg, Prec::Arrow)),
                    };
                    text.push(' ');
                    text.push_str(&shown);
                    any = true;
                }
                (text, if any { Prec::App } else { Prec::Atom })
            }
            Term::Pi(x, icit, a, b, _) => {
                let dom = self.print(names, a, Prec::Iff);
                let named = b.mentions(0);
                let x = binder(x, names, b);
                names.push(x.clone());
                let cod = self.print(names, b, Prec::Arrow);
                names.pop();
                let dom = match icit {
                    Icit::Explicit if !named => dom,
                    Icit::Explicit => format!("({x}: {dom})"),
                    Icit::Implicit => format!("[{x}: {dom}]"),
                    Icit::Auto => format!("[auto {x}: {dom}]"),
                };
                (format!("{dom} → {cod}"), Prec::Arrow)
            }
            Term::Lam(..) => {
                let base = names.len();
                let mut params = Vec::new();
                let mut body = term;
                while let Term::Lam(x, icit, inner, _) = body.strip_loc() {
                    let x = lambda_binder(x, names, inner);
                    params.push(lambda_param(&x, *icit));
                    names.push(x);
                    body = inner;
                }
                let body = self.print(names, body, Prec::Arrow);
                names.truncate(base);
                (format!("{} => {body}", params.join(" ")), Prec::Arrow)
            }
            Term::Let(x, ty, v, b, _, _) => {
                let ty = if hidden {
                    format!(": {}", self.print(names, ty, Prec::Arrow))
                } else {
                    String::new()
                };
                // Above `Arrow`, so that a value which is itself a `let` is
                // in brackets.
                let value = self.print(names, v, Prec::Iff);
                let x = binder(x, names, b);
                names.push(x.clone());
                let body = self.print(names, b, Prec::Arrow);
                names.pop();
                (format!("let {x}{ty} := {value}; {body}"), Prec::Arrow)
            }
            Term::Case(ix, d, branches) => {
                let mut arms = Vec::new();
                for (c, branch) in branches.iter().enumerate() {
                    let base = names.len();
                    let mut arm = self.ctor_text(*d, c);
                    for name in &branch.names {
                        let shown = match &branch.body {
                            Some(body) => binder(name, names, body),
                            None => readable(name, names),
                        };
                        arm.push(' ');
                        arm.push_str(&shown);
                        names.push(shown);
                    }
                    arm.push_str(" => ");
                    arm.push_str(&match &branch.body {
                        Some(body) => self.print(names, body, Prec::Arrow),
                        None => "(impossible)".into(),
                    });
                    names.truncate(base);
                    arms.push(arm);
                }
                self.core_case(names, *ix, &arms)
            }
            Term::NumCase(ix, arms, default) => {
                let mut shown = Vec::new();
                for arm in arms.iter() {
                    let body = self.print(names, &arm.body, Prec::Arrow);
                    shown.push(format!("{} => {body}", arm.value));
                }
                shown.push(format!("_ => {}", self.print(names, default, Prec::Arrow)));
                self.core_case(names, *ix, &shown)
            }
            Term::Eq(ty, a, b) => {
                let a = self.print(names, a, Prec::Range);
                let b = self.print(names, b, Prec::Range);
                match ty {
                    Some(ty) if hidden => {
                        let ty = self.print(names, ty, Prec::Arrow);
                        (format!("({a} = {b}: {ty})"), Prec::Atom)
                    }
                    _ => (format!("{a} = {b}"), Prec::Eq),
                }
            }
            Term::J(m, b, p, _) => self.applied(names, "J".into(), [&**m, &**b, &**p].into_iter()),
            Term::Proj(d, i, t) => {
                let t = self.print(names, t, Prec::Atom);
                let field = &self.g.data(*d).ctors[0].fields[*i].0;
                (format!("{t}.{field}"), Prec::Atom)
            }
            Term::Quot(form, args, _, _) => {
                let mut head = form.name().to_string();
                let (implicit, explicit) = args.split_at(form.implicit().min(args.len()));
                if hidden {
                    for arg in implicit {
                        head.push_str(&format!(" [{}]", self.print(names, arg, Prec::Arrow)));
                    }
                }
                let (text, _) = self.applied(names, head, explicit.iter().map(|a| &**a));
                (text, Prec::App)
            }
        }
    }

    /// A case tree on variable `ix` with `arms` as written, for
    /// [`Printer::go_core`].
    fn core_case(&self, names: &mut Vec<Name>, ix: usize, arms: &[String]) -> (String, Prec) {
        let scrutinee = self.print(names, &Term::Var(ix), Prec::Atom);
        (
            format!("case {scrutinee} of {{ {} }}", arms.join(" | ")),
            Prec::Arrow,
        )
    }

    /// A `Vec` or `NonEmptyList` in brackets where nothing fixes its type,
    /// with its type's head and holes for the rest: `([x, ..v]: Vec _ _)`.
    #[inline(never)]
    fn typed_with_holes(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        let data = self
            .typed_brackets(term)
            .expect("only brackets carry a type");
        let shown = self.print_as(names, term, Prec::Arrow, Expect::Shape);
        let holes = if is_loaded(self.g, Builtin::Vec, data) {
            " _ _"
        } else {
            " _"
        };
        let ty = format!("{}{holes}", self.data_name(names, data));
        (format!("({shown}: {ty})"), Prec::Atom)
    }

    #[inline(always)]
    fn go_node(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        if self.g.machine.budget.stack_exhausted() {
            self.elided.set(true);
            return ("…".into(), Prec::Atom);
        }
        // Each kind of term in a method of its own, never inlined, so that
        // a level of a deep term holds the frame of its own kind only, not
        // one sized for every notation: in WebAssembly the engine's own
        // stack, which the guard doesn't see, ran out first in the printer
        // (SW-3128).
        match term {
            Term::Loc(_, t) | Term::Ann(t, _) => self.go(names, t),
            Term::Var(_)
            | Term::Def(_)
            | Term::Sort(_)
            | Term::Refl
            | Term::Nat(_)
            | Term::Chars(_) => self.go_leaf(names, term),
            Term::Data(..) => self.go_data(names, term),
            Term::Ctor(..) => self.go_ctor(names, term),
            Term::Pi(..) => self.go_pi(names, term),
            Term::Lam(..) | Term::Let(..) => self.go_binder(names, term),
            Term::Meta(_) | Term::App(..) => self.go_app(names, term),
            Term::Case(..)
            | Term::NumCase(..)
            | Term::Eq(..)
            | Term::J(..)
            | Term::Proj(..)
            | Term::Quot(..) => self.go_rest(names, term),
        }
    }

    /// [`Printer::go_node`] of variables, definitions, sorts and literals.
    #[inline(never)]
    fn go_leaf(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        match term {
            Term::Var(ix) => {
                let name = names.len().checked_sub(ix + 1).map_or_else(
                    || format!("?{ix}"),
                    |l| match text_rest_name(names, l) {
                        Some(text) => format!("{text}.toList"),
                        None => readable(&names[l], names).to_string(),
                    },
                );
                (name, Prec::Atom)
            }
            // A constant default's helper, outside the call it fills, is
            // shown as its value: `Vec Nat 3`.
            Term::Def(id)
                if is_default_helper(self.g, *id)
                    && self.g.def(*id).arity == 0
                    && let Some(body) = self.g.def(*id).body() =>
            {
                self.go(names, body)
            }
            Term::Def(id) if self.g.def(*id).is_open_goal() => ("?".into(), Prec::Atom),
            Term::Def(id) => (self.def_name(names, *id), Prec::Atom),
            Term::Sort(Sort::Prop) => ("Prop".into(), Prec::Atom),
            Term::Sort(Sort::Type(0)) => ("Type".into(), Prec::Atom),
            Term::Sort(Sort::Type(i)) => (format!("Type {i}"), Prec::App),
            Term::Refl => ("byComputing".into(), Prec::Atom),
            Term::Nat(n) => (n.to_string(), Prec::Atom),
            // A compact list of characters, as the list literal it stands for.
            Term::Chars(chars) => (show_chars(chars.as_slice()), Prec::Atom),
            _ => unreachable!("`go_node` sends only leaf forms here"),
        }
    }

    /// [`Printer::go_node`] of a data type applied to its arguments.
    #[inline(never)]
    fn go_data(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        match term {
            Term::Data(d, _) if is(self.g, Builtin::UnitType, *d) => ("()".into(), Prec::Atom),
            // A computation over a row of abilities: `{State Nat | e} a`.
            Term::Data(d, args) if is(self.g, Builtin::Comp, *d) && args.len() == 3 => {
                // The empty row stays `Comp NoOp NoRes a`: `{} a` reads as `a`.
                match self.row(names, &args[0]).filter(|row| row != "{}") {
                    Some(row) => {
                        let result = self.print(names, &args[2], Prec::App);
                        (format!("{row} {result}"), Prec::App)
                    }
                    None => self.applied(names, "Comp".into(), args.iter().map(|a| &**a)),
                }
            }
            // `And p q` and `Or p q` as the operators that write them, in
            // their Unicode spellings (D1204): `p ∧ q`, `p ∨ q`.
            Term::Data(d, args)
                if args.len() == 2
                    && (is(self.g, Builtin::And, *d) || is(self.g, Builtin::Or, *d)) =>
            {
                let (op, prec, left) = if is(self.g, Builtin::And, *d) {
                    (self.sym("∧", "&&"), Prec::And, Prec::Eq)
                } else {
                    (self.sym("∨", "||"), Prec::Or, Prec::And)
                };
                let lhs = self.print(names, &args[0], left);
                let rhs = self.print(names, &args[1], prec);
                (format!("{lhs} {op} {rhs}"), prec)
            }
            // `Iff p q` as `p ↔ q`: not associative.
            Term::Data(d, args) if args.len() == 2 && is_loaded(self.g, Builtin::Iff, *d) => {
                // A constant `Bool` as a side is `False = True`, which beside
                // `↔` reads as `(a ↔ False) = True`: bracket it.
                let side = |names: &mut Vec<Name>, side: &Term| {
                    let shown = self.print(names, side, Prec::Or);
                    match side.strip_loc() {
                        Term::Eq(_, test, _)
                            if self.is_ctor(test, Builtin::True)
                                || self.is_ctor(test, Builtin::False) =>
                        {
                            format!("({shown})")
                        }
                        _ => shown,
                    }
                };
                let lhs = side(names, &args[0]);
                let rhs = side(names, &args[1]);
                (format!("{lhs} {} {rhs}", self.sym("↔", "<->")), Prec::Iff)
            }
            // `Exists T (x => P)` as `∃ (x: T) => P`, when its predicate is
            // a lambda.
            Term::Data(d, args)
                if args.len() == 2
                    && is_loaded(self.g, Builtin::Exists, *d)
                    && matches!(args[1].strip_loc(), Term::Lam(_, Icit::Explicit, _, _)) =>
            {
                let Term::Lam(x, _, body, _) = args[1].strip_loc() else {
                    unreachable!("just matched")
                };
                // `x ∈ c ∧ P` as the bounded `∃ (x ∈ c) => P` (D3843).
                if let Term::Data(a, conj) = body.strip_loc()
                    && conj.len() == 2
                    && is(self.g, Builtin::And, *a)
                    && let Some(range) = self.bound_range(&conj[0])
                {
                    let x = binder(x, names, body);
                    names.push(x.clone());
                    let range = self.print(names, range, Prec::Range);
                    let rest = self.print(names, &conj[1], Prec::Arrow);
                    names.pop();
                    return (
                        format!(
                            "{} ({x} {} {range}) => {rest}",
                            self.sym("∃", "exists"),
                            self.sym("∈", "in")
                        ),
                        Prec::Arrow,
                    );
                }
                let ty = self.print(names, &args[0], Prec::Arrow);
                let x = binder(x, names, body);
                names.push(x.clone());
                let body = self.print(names, body, Prec::Arrow);
                names.pop();
                (
                    format!("{} ({x}: {ty}) => {body}", self.sym("∃", "exists")),
                    Prec::Arrow,
                )
            }
            // A pair type, as a tuple type: `(Nat, Text)`, nesting to the right.
            Term::Data(d, args) if is(self.g, Builtin::Pair, *d) && args.len() == 2 => {
                let mut items = vec![&*args[0]];
                let mut rest = args[1].strip_loc();
                while let Term::Data(d, args) = rest {
                    if !(is(self.g, Builtin::Pair, *d) && args.len() == 2) {
                        break;
                    }
                    items.push(&args[0]);
                    rest = args[1].strip_loc();
                }
                items.push(rest);
                (self.tuple(names, &items), Prec::Atom)
            }
            Term::Data(d, args) if self.g.data(*d).auto_params.contains(&true) => {
                // An `auto` parameter given by name, `Map Nat Nat [ord := o]`
                // (docs/proposals/interfaces.md §7.5).
                let data = self.g.data(*d);
                let mut text = self.data_name(names, *d);
                for (k, arg) in args.iter().enumerate() {
                    text.push(' ');
                    // A dictionary not yet found (an unknown, as in a goal
                    // `Scaling Int _k`) is the one search will find, so it is
                    // left out too; `show_hidden` shows every one, for two
                    // types that print the same.
                    let default = data.auto_params.get(k) == Some(&true)
                        && !self.show_hidden.get()
                        && (matches!(arg.spine().0, Term::Meta(_))
                            || self.scope.is_some_and(|scope| {
                                let earlier: Vec<&Term> = args[..k].iter().map(|a| &**a).collect();
                                scope.is_default_dictionary(*d, k, &earlier, arg)
                            }));
                    if default {
                        text.pop();
                    } else if data.auto_params.get(k) == Some(&true) {
                        let shown = self.print(names, arg, Prec::Arrow);
                        text.push_str(&format!("[{} := {shown}]", data.params[k].0));
                    } else {
                        text.push_str(&self.print(names, arg, Prec::Atom));
                    }
                }
                (text, Prec::App)
            }
            Term::Data(d, args) => {
                let name = self.data_name(names, *d);
                self.applied(names, name, args.iter().map(|a| &**a))
            }
            _ => unreachable!("`go_node` sends only data forms here"),
        }
    }

    /// [`Printer::go_node`] of a constructor applied to its fields.
    #[inline(never)]
    fn go_ctor(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        match term {
            Term::Ctor(d, 0, _) if is(self.g, Builtin::UnitType, *d) => ("()".into(), Prec::Atom),
            // A double with known valid bits, as its literal: `1.5`, `-0.0`,
            // `Float.nan`. Whatever its witness: every way of building a
            // `Float` with known bits gives `byComputing` (`Float.make`), and a
            // value read back from a runtime has none (SW-1000: a list of
            // them printed as `{ bits = …, valid = ?1 }`).
            Term::Ctor(d, 0, args)
                if Some(*d) == self.g.env.builtins().float.data
                    && let [bits, _witness] = args.as_slice()
                    && let Term::Nat(n) = bits.strip_loc()
                    && let Some(bits) = num_traits::ToPrimitive::to_u64(&**n)
                        .filter(|b| crate::float::is_valid(*b)) =>
            {
                let text = crate::float::source(bits);
                let prec = if text.starts_with('-') {
                    Prec::App
                } else {
                    Prec::Atom
                };
                (text, prec)
            }
            // A `Vec`, in the brackets that write it where one is expected,
            // its lengths hidden: `VCons x v` is `[x, ..v]`
            // (docs/proposals/vec-literals.md).
            Term::Ctor(d, c, args)
                if is_loaded(self.g, Builtin::Vec, *d)
                    && ((*c == 0 && args.is_empty()) || (*c == 1 && args.len() == 3)) =>
            {
                (
                    self.bracket_items(names, &vec_pieces(self.g, term)),
                    Prec::Atom,
                )
            }
            // A `NonEmptyList`, in the brackets that write it where one is
            // expected: `[1, 2]`, `[x, ..xs]` (docs/proposals/non-empty-lists.md §7).
            Term::Ctor(d, 0, args)
                if is_loaded(self.g, Builtin::NonEmptyList, *d) && args.len() == 2 =>
            {
                let mut pieces = vec![ListPiece::Item(&args[0])];
                pieces.extend(
                    list_pieces(self.g, args[1].strip_loc(), true)
                        .expect("a `NonEmptyList`'s head starts the list"),
                );
                (self.bracket_items(names, &pieces), Prec::Atom)
            }
            // A `Map`, as the `Map.fromList` it was built with: its
            // representative is a raw search tree, and printing that out
            // says nothing a reader wants (SW-3432).
            Term::Ctor(d, 0, args) if &*self.g.data(*d).path == "Std.Map" => {
                if let Some(shown) = self.map_from_list(names, args) {
                    return shown;
                }
                self.go_record(names, *d, args)
            }
            // A `Set` whose map is such a value, as the `Set.fromList` of its
            // keys.
            Term::Ctor(d, 0, args)
                if &*self.g.data(*d).path == "Std.Set"
                    && let Some(shown) = self.set_from_list(names, args) =>
            {
                shown
            }
            // A closed `Rat`, as `Rat.toText` shows it (D4005): `0.75`,
            // `1/3`, `5`; the proof fields have nothing to say.
            Term::Ctor(d, 0, args)
                if let Some((negative, num, den)) = closed_rat(self.g, *d, args) =>
            {
                let shown = rat_text(negative, &num, &den);
                let prec = if shown.contains('/') {
                    Prec::Mul
                } else if negative {
                    Prec::Neg
                } else {
                    Prec::Atom
                };
                (shown, prec)
            }
            // Bytes whose every byte is known, as the text they are the
            // UTF-8 of or in hex: before the record `Bytes` is.
            Term::Ctor(d, 0, _)
                if is(self.g, Builtin::Bytes, *d) && bytes_literal(self.g, term).is_some() =>
            {
                let bytes = bytes_literal(self.g, term).unwrap_or_default();
                (show_bytes(&bytes), Prec::Atom)
            }
            // A record, as a literal: `{ name = "A", age = 3 }`.
            // A `new` type's value is its constructor applied, `GuardId 10`,
            // as it's written, so it falls through to the constructors below.
            Term::Ctor(d, 0, args) if self.g.data(*d).record && !self.g.data(*d).new_type() => {
                self.go_record(names, *d, args)
            }
            // A pair, as a tuple: `(1, 2, 3)` is `MkPair 1 (MkPair 2 3)`.
            Term::Ctor(d, 0, args) if is(self.g, Builtin::Pair, *d) && args.len() == 2 => {
                let mut items = vec![&*args[0]];
                let mut rest = args[1].strip_loc();
                while let Term::Ctor(d, 0, args) = rest {
                    if !(is(self.g, Builtin::Pair, *d) && args.len() == 2) {
                        break;
                    }
                    items.push(&args[0]);
                    rest = args[1].strip_loc();
                }
                items.push(rest);
                (self.tuple(names, &items), Prec::Atom)
            }
            Term::Ctor(d, c, args) => {
                // A row on its own, where a type has one as its argument
                // (`Route {Now | e}`): as a row is written, never as the
                // constructors it is made of.
                if self.g.env.registry().ctor(Builtin::RowOps) == Some((*d, *c))
                    && let [op, _] = &args[..]
                    && let Some(row) = self.row(names, op)
                {
                    return (row, Prec::Atom);
                }
                if !self.show_hidden.get()
                    && let Some(shown) = self.performed(names, *d, *c, args)
                {
                    return shown;
                }
                if let Some((negative, n)) = int_literal(self.g, term) {
                    return if negative {
                        (format!("-{n}"), Prec::Neg)
                    } else {
                        (n.to_string(), Prec::Atom)
                    };
                }
                // An `Int` that isn't a literal, in the terms it's written
                // in (SW-937): `OfNat n` is `n.toInt`, and `NegSucc n`,
                // `-(n + 1)`, is `-(n + 1).toInt`, which computes to it.
                if is(self.g, Builtin::Int, *d)
                    && let [n] = &args[..]
                    && (self
                        .g
                        .env
                        .registry()
                        .loaded_def(Builtin::NatToInt)
                        .is_some()
                        || self.g.env.registry().library_installed())
                {
                    if *c == 0 {
                        return (self.to_int(names, n), Prec::Atom);
                    }
                    let n = self.print(names, n, Prec::Add);
                    return (format!("-({n} + 1).toInt"), Prec::Neg);
                }
                if let Some(n) = nat_literal(self.g, term) {
                    return (n.to_string(), Prec::Atom);
                }
                if let Some((n, k)) = past_unnamed(self.g, names, term) {
                    let n = self.print(names, n, Prec::Add);
                    return (format!("{n} + {k}"), Prec::Add);
                }
                if let Some(c) = char_literal(self.g, term) {
                    return (format!("'{}'", escape(&[c], '\'')), Prec::Atom);
                }
                if let Some(chars) = text_literal(self.g, term) {
                    return (format!("\"{}\"", escape(&chars, '"')), Prec::Atom);
                }
                if is(self.g, Builtin::Text, *d)
                    && let [chars] = &args[..]
                {
                    // The text a prefix pattern's `rest` names, and a text
                    // known to start with some characters, as the pattern
                    // `"--" ++ rest` that matched it.
                    if let Term::Var(ix) = chars.strip_loc()
                        && let Some(l) = names.len().checked_sub(ix + 1)
                        && let Some(text) = text_rest_name(names, l)
                    {
                        return (text, Prec::Atom);
                    }
                    if let Some((start, tail)) = char_prefix(self.g, chars) {
                        let rest = Term::Ctor(*d, *c, vec![Rc::new(tail.clone())]);
                        let rest = self.print(names, &rest, Prec::Append);
                        return (
                            format!("\"{}\" ++ {rest}", escape(&start, '"')),
                            Prec::Append,
                        );
                    }
                }
                if let Some(items) = list_literal(self.g, term) {
                    let items: Vec<String> = items
                        .iter()
                        .map(|t| self.print_part(names, t, Prec::Arrow))
                        .collect();
                    return (format!("[{}]", items.join(", ")), Prec::Atom);
                }
                if let Some(chars) = char_list(self.g, term) {
                    return (show_chars(&chars), Prec::Atom);
                }
                // An open chain, `Cons a (Cons b xs)`, as `[a, b, ..xs]`.
                // An `append` after an item is the middle spread that
                // built it: `Cons 0 (append xs (Cons y Nil))` is
                // `[0, ..xs, y]` (docs/proposals/list-spread.md,
                // docs/proposals/goal-printing-gaps.md §2.1).
                if let Some(pieces) = list_pieces(self.g, term, false) {
                    return (self.bracket_items(names, &pieces), Prec::Atom);
                }
                let ctor = &self.g.data(*d).ctors[*c];
                let mut text = self.ctor_text(*d, *c);
                // A constructor declared with its fields in braces is shown
                // by field name, as it can be written. (With implicit fields
                // it is shown positionally, which braces can't say.)
                if ctor.braced && !args.is_empty() && !ctor.implicit.contains(&true) {
                    let left_out = |k: &usize| self.leaves_out(*d, *c, *k);
                    let mut fields: Vec<String> = (ctor.fields.iter().zip(args).enumerate())
                        .filter(|(k, _)| !left_out(k))
                        .map(|(_, ((f, _), a))| {
                            format!("{f} = {}", self.print_part(names, a, Prec::Arrow))
                        })
                        .collect();
                    if fields.len() < args.len() {
                        fields.push("…".into());
                    }
                    return (format!("{text} {{ {} }}", fields.join(", ")), Prec::App);
                }
                // After a constructor declared with brackets, braces are a
                // record argument like any other: `Cons { x = 1 } rest`.
                // Implicit fields are filled in by the compiler, as an
                // application's implicit arguments are, so they are left
                // out of a goal: `VCons x xs`, not `VCons n x xs`.
                let mut shown_any = false;
                let mut left_out = false;
                for (k, arg) in args.iter().enumerate() {
                    if self.leaves_out(*d, *c, k) {
                        left_out = true;
                        continue;
                    }
                    if self.omit_ctor_implicit.get()
                        && !self.show_hidden.get()
                        && ctor.implicit.get(k) == Some(&true)
                    {
                        continue;
                    }
                    shown_any = true;
                    let shown = self.print_part(names, arg, Prec::Atom);
                    text.push(' ');
                    text.push_str(&shown);
                }
                if left_out {
                    text.push_str(" …");
                }
                let prec = match shown_any || left_out {
                    true => Prec::App,
                    false => Prec::Atom,
                };
                (text, prec)
            }
            _ => unreachable!("`go_node` sends only ctor forms here"),
        }
    }

    /// Whether field `k` of constructor `c` of `d` is a proof to leave out
    /// ([`data_in`]).
    fn leaves_out(&self, d: DataId, c: usize, k: usize) -> bool {
        self.omit_proofs.get() && self.g.data(d).ctors[c].field_erased.get(k) == Some(&true)
    }

    /// A record, as a literal: `{ name = "A", age = 3 }`.
    fn go_record(&self, names: &mut Vec<Name>, d: DataId, args: &[Rc<Term>]) -> (String, Prec) {
        if let Some(update) = self.record_update(names, d, args) {
            return (update, Prec::Atom);
        }
        let proofs_left_out =
            self.computed.get() && self.g.env.registry().data(Builtin::Decidable) == Some(d);
        let mut fields: Vec<String> = self.g.data(d).ctors[0]
            .fields
            .iter()
            .zip(args)
            .enumerate()
            .filter(|(i, _)| !self.leaves_out(d, 0, *i))
            .map(|(i, ((f, _), a))| {
                if i > 0 && proofs_left_out {
                    return format!("{f} = …");
                }
                format!("{f} = {}", self.print_part(names, a, Prec::Arrow))
            })
            .collect();
        if fields.len() < args.len() {
            fields.push("…".into());
        }
        if fields.is_empty() {
            return ("{}".into(), Prec::Atom);
        }
        (format!("{{ {} }}", fields.join(", ")), Prec::Atom)
    }

    /// A `Map` value, as the `Map.fromList` it was built with, rather than
    /// the raw search tree its quotient holds (SW-3432). `None` if the value
    /// wasn't built from a list or a raw tree, so the record is shown.
    fn map_from_list(&self, names: &mut Vec<Name>, args: &[Rc<Term>]) -> Option<(String, Prec)> {
        let [raw] = args else { return None };
        let list = match map_source(self.g, raw)? {
            MapSource::List(list) => match list_literal(self.g, list) {
                Some(items) => self.first_items(names, items.into_iter()),
                None => self.print(names, list, Prec::Atom),
            },
            MapSource::Tree(tree) => {
                let mut entries = Vec::new();
                map_tree_entries(self.g, tree, MAP_ENTRIES_SHOWN + 1, &mut entries)?;
                let shown: Vec<String> = (entries.iter().take(MAP_ENTRIES_SHOWN))
                    .map(|(key, value)| {
                        let key = self.print(names, key, Prec::Arrow);
                        format!("({key}, {})", self.print(names, value, Prec::Arrow))
                    })
                    .collect();
                cut_list(&shown, entries.len() > MAP_ENTRIES_SHOWN)
            }
        };
        Some((format!("Map.fromList {list}"), Prec::App))
    }

    /// A `Set` value, as the `Set.fromList` of its items: the keys of the map
    /// it holds, where that is one [`Self::map_from_list`] shows by its
    /// entries. `None` for any other, a `{ items = m }` say.
    fn set_from_list(&self, names: &mut Vec<Name>, args: &[Rc<Term>]) -> Option<(String, Prec)> {
        let [map] = args else { return None };
        let Term::Ctor(d, 0, raw) = map.strip_loc() else {
            return None;
        };
        if &*self.g.data(*d).path != "Std.Map" {
            return None;
        }
        let [raw] = &raw[..] else { return None };
        let mut keys: Vec<&Term> = Vec::new();
        match map_source(self.g, raw)? {
            MapSource::List(list) => {
                for entry in list_literal(self.g, list)? {
                    let Term::Ctor(d, 0, parts) = entry.strip_loc() else {
                        return None;
                    };
                    let [key, _unit] = &parts[..] else {
                        return None;
                    };
                    if !is(self.g, Builtin::Pair, *d) {
                        return None;
                    }
                    keys.push(key);
                }
            }
            MapSource::Tree(tree) => {
                let mut entries = Vec::new();
                map_tree_entries(self.g, tree, MAP_ENTRIES_SHOWN + 1, &mut entries)?;
                keys.extend(entries.iter().map(|(key, _)| *key));
            }
        }
        let list = self.first_items(names, keys.into_iter());
        Some((format!("Set.fromList {list}"), Prec::App))
    }

    /// `items` as a list, with at most [`MAP_ENTRIES_SHOWN`] of them shown.
    fn first_items<'t>(
        &self,
        names: &mut Vec<Name>,
        mut items: impl Iterator<Item = &'t Term>,
    ) -> String {
        let shown: Vec<String> = (items.by_ref().take(MAP_ENTRIES_SHOWN))
            .map(|item| self.print(names, item, Prec::Arrow))
            .collect();
        cut_list(&shown, items.next().is_some())
    }

    /// [`Printer::go_node`] of a function type.
    #[inline(never)]
    fn go_pi(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        let Term::Pi(x, icit, a, b, _) = term else {
            unreachable!("`go_node` sends only pi forms here")
        };
        // Whether the result mentions the binder walks all of it, which
        // for a long chain of arrows is quadratic if asked at every link,
        // so it is asked once.
        let uses = b.mentions(0);
        match term {
            // `p -> Void` is how `Not p` computes; print it the way it's written.
            Term::Pi(_, Icit::Explicit, a, b, _)
                if !self.unfold_not.get()
                    && !uses
                    && matches!(b.strip_loc(), Term::Data(d, _) if is(self.g, Builtin::Void, *d)) =>
            {
                self.not(names, a)
            }
            // A function type whose result is a proposition, binding a
            // variable the result uses (or an implicit one), as the
            // quantifier: `∀ (n: Nat) => n + 0 = n` (D3458).
            Term::Pi(_, icit, _, b, _)
                if (icit.is_implicit() || uses) && self.is_proposition(names, b) =>
            {
                self.forall(names, term)
            }
            Term::Pi(..) => {
                self.unfold_not.set(false);
                let dom = if icit.is_implicit() || uses {
                    self.print(names, a, Prec::Arrow)
                } else {
                    self.print(names, a, Prec::Or)
                };
                let x = binder(x, names, b);
                names.push(x.clone());
                let cod = self.print(names, b, Prec::Arrow);
                names.pop();
                let arrow = self.sym("→", "->");
                if icit.is_implicit() {
                    let auto = if *icit == Icit::Auto { "auto " } else { "" };
                    (format!("[{auto}{x}: {dom}] {arrow} {cod}"), Prec::Arrow)
                } else if uses {
                    (format!("({x}: {dom}) {arrow} {cod}"), Prec::Arrow)
                } else {
                    (format!("{dom} {arrow} {cod}"), Prec::Arrow)
                }
            }
            _ => unreachable!("`go_node` sends only pi forms here"),
        }
    }

    /// [`Printer::go_node`] of a lambda or a `let`.
    #[inline(never)]
    fn go_binder(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        match term {
            // An operator section or a bare operator is shown as written:
            // `(== id)`, `(k +)`, `(&&)`.
            Term::Lam(..) if let Some(section) = self.section(names, term) => (section, Prec::Atom),
            // A function passed by name to one that expects another row.
            Term::Lam(..) if let Some(function) = self.moved_function(term) => {
                self.go(names, &function)
            }
            // Nested lambdas are one run: `x y => body`. A lambda is a whole
            // expression only; everywhere else it gets brackets, since it
            // prints at the loosest precedence (docs/proposals/lambda-syntax.md §8.3).
            // Implicit and auto parameters are written as such (§4.3), with
            // their types left to be worked out, since a lambda doesn't
            // record them: `[a: _] x => x`. A section's hidden parameter,
            // where the lambda isn't shown as the section, gets a readable
            // name; a section inside the run ends it.
            Term::Lam(x, icit, b, _) => {
                let x = lambda_binder(x, names, b);
                let mut params = vec![lambda_param(&x, *icit)];
                names.push(x);
                let mut body = &**b;
                while let Term::Lam(y, icit, inner, _) = body.strip_loc() {
                    if self.section(names, body).is_some() {
                        break;
                    }
                    let y = lambda_binder(y, names, inner);
                    params.push(lambda_param(&y, *icit));
                    names.push(y);
                    body = inner;
                }
                let body = self.print(names, body, Prec::Arrow);
                names.truncate(names.len() - params.len());
                (format!("{} => {body}", params.join(" ")), Prec::Arrow)
            }
            // A `let` an update binds its record or a new value with is
            // shown as the update written, with the value in place.
            Term::Let(x, _, v, b, _, _)
                if is_update_let(x)
                    && let Ok(body) = b.instantiate(self.g, v) =>
            {
                self.go(names, &body)
            }
            // The annotation isn't shown, as for `Ann`.
            Term::Let(x, _, v, b, _, _) => {
                if let Some(nested) = self.nested_call(x, v, b) {
                    return self.go(names, &nested);
                }
                let value = self.let_value(names, v);
                let x = binder(x, names, b);
                names.push(x.clone());
                let body = self.print(names, b, Prec::Arrow);
                names.pop();
                (format!("let {x} := {value}; {body}"), Prec::Arrow)
            }
            _ => unreachable!("`go_node` sends only binder forms here"),
        }
    }

    /// [`Printer::go_node`] of an application or an unknown.
    #[inline(never)]
    fn go_app(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        if let Term::Meta(m) = term {
            self.g.shown.note_meta_shown(*m);
        }
        match term {
            Term::Meta(crate::value::ELIDED) => ("…".into(), Prec::Atom),
            // An open goal's assumption, with the variables it was closed
            // over: the `?` the reader wrote.
            Term::App(..) if self.is_assumed(full_spine(term).0) => ("?".into(), Prec::Atom),
            Term::Meta(_) | Term::App(..) if let Some(shown) = self.placeholder(names, term) => {
                shown
            }
            Term::Meta(_) if let Some(name) = self.label(names, term) => name,
            Term::Meta(m) => (
                self.g
                    .shown
                    .unknown(*m, names, &[])
                    .unwrap_or_else(|| format!("?{m}")),
                Prec::Atom,
            ),
            Term::App(..) if let Some(shown) = self.label(names, term) => shown,
            Term::App(..) if self.is_made_proof(term) => ("…".into(), Prec::Atom),
            // An unknown applied to the variables it may depend on, as
            // its name: those variables are not what the reader cares about.
            Term::App(..)
                if let (Term::Meta(m), args) = term.spine()
                    && let Some(name) = self.g.shown.unknown(*m, names, &args) =>
            {
                // After a case split a context argument is the pattern that
                // replaced its variable (`Succ k`, `0`), so the first
                // `context` arguments go whatever they are; with the
                // context unknown, only the leading variables do.
                let skip = match self.g.shown.unknown_context(*m) {
                    Some(context) => context.min(args.len()),
                    None => args
                        .iter()
                        .take_while(|a| matches!(a.strip_loc(), Term::Var(_)))
                        .count(),
                };
                self.applied(names, name, args.into_iter().skip(skip))
            }
            Term::App(..) if let Some(shown) = self.update(names, term) => (shown, Prec::Atom),
            Term::App(..) if let Some(default) = self.default_shown(names, term) => {
                self.go(names, &default)
            }
            Term::App(..)
                if !self.show_hidden.get()
                    && let Some(shown) = self.transported_argument(names, term) =>
            {
                shown
            }
            Term::App(..)
                if !self.show_hidden.get()
                    && let Some(shown) = self.call_with_defaults(names, term) =>
            {
                shown
            }
            // Asked for the hidden arguments: shown even where the call has a
            // notation of its own, such as the proof in `c % 7` (SW-323).
            Term::App(..) if self.show_hidden.get() && has_hidden_argument(term) => {
                self.applied_with_hidden(names, term)
            }
            Term::App(..) => {
                // Implicit arguments are filled in by the compiler, so they
                // aren't shown.
                let (head, args) = explicit_spine(term);
                if let Term::Def(id) = head
                    && let Some(shown) = self.def_notation(names, term, id, &args)
                {
                    return shown;
                }
                if self.show_hidden.get() {
                    return self.applied_with_hidden(names, term);
                }
                if let Term::Def(id) = head {
                    match self.dot_call(names, *id, &args) {
                        Dot::Call(shown) => return shown,
                        // Printing the receiver again would double the work
                        // at each receiver in a chain of such calls.
                        Dot::Declined(receiver) => {
                            let fixed = self.params(head, term, &args);
                            let head = self.print(names, head, Prec::App);
                            let head = format!("{head} {receiver}");
                            let (text, _) = self.applied_to(
                                names,
                                head,
                                &args[1..],
                                fixed.get(1..).unwrap_or_default(),
                            );
                            return (text, Prec::App);
                        }
                        Dot::No => {}
                    }
                }
                // Last, so the notations that print a library helper (`if`
                // on a decision) are tried first.
                if let Some(shown) = self.lifted_match(names, term) {
                    return (shown, Prec::Atom);
                }
                let fixed = self.params(head, term, &args);
                let head = self.print(names, head, Prec::App);
                self.applied_to(names, head, &args, &fixed)
            }
            _ => unreachable!("`go_node` sends only app forms here"),
        }
    }

    /// The notation an application of definition `id` to the explicit
    /// arguments `args` is written in, if it has one: out of
    /// [`Printer::go_app`], which is on the stack at every level of a deep
    /// application.
    #[inline(never)]
    fn def_notation(
        &self,
        names: &mut Vec<Name>,
        term: &Term,
        id: &DefId,
        args: &[&Term],
    ) -> Option<(String, Prec)> {
        // `Vec.append u v`, the term `[..u, ..v]` builds
        // (docs/proposals/vec-literals.md).
        if self.g.env.registry().is_def(Builtin::VecAppend, *id)
            && !self.show_hidden.get()
            && let [lhs, _] = args
            && let Some(vec) = self.g.env.registry().loaded_data(Builtin::Vec)
            && spreads_left(self.g, vec, lhs)
        {
            let mut pieces = Vec::new();
            vec_pieces_into(self.g, vec, term, &mut pieces);
            return Some((self.bracket_items(names, &pieces), Prec::Atom));
        }
        // At the empty row, a computation is its value: `CompIn
        // Empty a` is `a`, and `doneIn Empty v` is `v`, as a pure
        // callback of an effect-polymorphic function has it.
        if (self.g.env.registry().is_def(Builtin::CompIn, *id)
            || self.g.env.registry().is_def(Builtin::DoneIn, *id))
            && let [row, value] = args
            && let Term::Ctor(d, c, fields) = row.strip_loc()
            && fields.is_empty()
            && self.g.env.registry().ctor(Builtin::RowEmpty) == Some((*d, *c))
        {
            return Some(self.go(names, value));
        }
        // A value made a computation, `doneIn e v` or `doneD d e
        // v`, is the value as written: the wrapper is the
        // compiler's, unless the hidden arguments are asked for.
        if !self.show_hidden.get()
            && let Some(value) = match args {
                [_, value] if self.g.env.registry().is_def(Builtin::DoneIn, *id) => Some(value),
                [_, _, value] if self.g.env.registry().is_def(Builtin::DoneD, *id) => Some(value),
                _ => None,
            }
        {
            return Some(self.go(names, value));
        }
        // A computation the compiler moved into another row, and a handler
        // that has run as far as it can, as the reader wrote them.
        if !self.show_hidden.get() {
            if let Some(inner) = self.moved_between_rows(*id, args) {
                if self.show_moves.get()
                    && let Some(row) = self.moved_to(names, term, *id)
                {
                    let inner = self.print(names, inner, Prec::App);
                    return Some((format!("({inner} as {row})"), Prec::Atom));
                }
                return Some(self.go(names, inner));
            }
            if let Some(shown) = self.handler_run(names, *id, args) {
                return Some(shown);
            }
            let registry = self.g.env.registry();
            let bound = match args {
                [comp, next]
                    if registry.is_def(Builtin::Bind, *id)
                        || registry.is_def(Builtin::BindD, *id) =>
                {
                    Some((comp, next))
                }
                [_, comp, next] if registry.is_def(Builtin::BindIn, *id) => Some((comp, next)),
                [_, _, comp, next] if registry.is_def(Builtin::BindDv, *id) => Some((comp, next)),
                _ => None,
            };
            if let Some((comp, next)) = bound
                && let Some(shown) = self.then_rest(names, comp, next)
            {
                return Some(shown);
            }
        }
        // A computation in a bare row that may be partial
        // (docs/proposals/partial-stage-3.md): `CompD d e a` is
        // `{e} a`, as written; at `Total` it's `CompIn e a`, and
        // at `MayDiverge` `{Partial | e} a`. `doneD Total e v`
        // is `doneIn e v`.
        if (self.g.env.registry().is_def(Builtin::CompD, *id)
            || self.g.env.registry().is_def(Builtin::DoneD, *id))
            && let [div, row, result] = args
        {
            let ctor = match div.strip_loc() {
                Term::Ctor(d, c, fields) if fields.is_empty() => Some((*d, *c)),
                _ => None,
            };
            let empty = matches!(row.strip_loc(), Term::Ctor(d, c, fields)
                if fields.is_empty()
                    && self.g.env.registry().ctor(Builtin::RowEmpty) == Some((*d, *c)));
            let total = ctor.is_some() && ctor == self.g.env.registry().ctor(Builtin::DivTotal);
            let may = ctor.is_some() && ctor == self.g.env.registry().ctor(Builtin::DivMay);
            if self.g.env.registry().is_def(Builtin::DoneD, *id) {
                if total && empty {
                    return Some(self.go(names, result));
                }
            } else {
                if total && empty {
                    return Some(self.go(names, result));
                }
                let shown = self.print(names, result, Prec::App);
                if may && empty {
                    return Some((format!("{{Partial}} {shown}"), Prec::App));
                }
                // A row with abilities, `Ops op res`
                // (docs/proposals/partial-handlers.md §4):
                // `{A | e} a`, or `{A, Partial | e} a`.
                if let Term::Ctor(d, c, fields) = row.strip_loc()
                    && self.g.env.registry().ctor(Builtin::RowOps) == Some((*d, *c))
                    && let [op, _] = &fields[..]
                    && let Some(row) = self.row_with(names, op, may)
                {
                    return Some((format!("{row} {shown}"), Prec::App));
                }
                let row = self.print(names, row, Prec::App);
                if may {
                    return Some((format!("{{Partial | {row}}} {shown}"), Prec::App));
                }
                return Some((format!("{{{row}}} {shown}"), Prec::App));
            }
        }
        // A computation in a row variable's row: `{e} a`.
        if self.g.env.registry().is_def(Builtin::CompIn, *id)
            && let [row, result] = args
        {
            // One a variable stood for prints with its own braces.
            let known = match row.strip_loc() {
                Term::Ctor(d, c, fields)
                    if self.g.env.registry().ctor(Builtin::RowOps) == Some((*d, *c)) =>
                {
                    fields.first().and_then(|op| self.row(names, op))
                }
                _ => None,
            };
            let row = known.unwrap_or_else(|| format!("{{{}}}", self.print(names, row, Prec::App)));
            let result = self.print(names, result, Prec::App);
            return Some((format!("{row} {result}"), Prec::App));
        }
        // A projection, as written: `x.name` or `p.fst`. Not a
        // decision's test, which the operator rules below print
        // as the `==` or `<` it elaborates from where they can.
        if self.g.env.registry().loaded_def(Builtin::Holds) != Some(*id)
            && let Some(field) = self.projection_field(*id)
            && let [arg] = args
            // Brackets before a dot read back as a `List`: as a call's
            // argument, `NonEmptyList.head [x, ..xs]`, the parameter's type
            // fixes them.
            && self.typed_brackets(arg).is_none()
        {
            let arg = self.print(names, arg, Prec::Atom);
            return Some((format!("{arg}.{field}"), Prec::Atom));
        }
        // `-x` and `n.toInt`, as they're written (SW-937).
        if let [arg] = args {
            if self.g.env.registry().loaded_def(Builtin::IntNeg) == Some(*id) {
                return Some(self.negation(names, arg));
            }
            if self.g.env.registry().loaded_def(Builtin::NatToInt) == Some(*id) {
                return Some((self.to_int(names, arg), Prec::Atom));
            }
            // A `Rat` numeral, `Rat.ofNat 3`, as `3`, and `-3` as `Rat.neg`
            // of it.
            if self.g.env.registry().loaded_def(Builtin::RatNeg) == Some(*id) {
                return Some(self.negation(names, arg));
            }
            if self.g.env.registry().loaded_def(Builtin::RatOfNat) == Some(*id)
                && let Some(n) = nat_literal(self.g, arg)
            {
                return Some((n.to_string(), Prec::Atom));
            }
        }
        // The library's `Neg` method, with its dictionary an `auto` argument
        // (`Neg.neg x`), or the dictionary's field, taking it first
        // (`Neg.%neg d x`).
        match (self.g.def(*id).path.strip_prefix("Std."), args) {
            (Some("Neg.neg"), [arg]) | (Some("Neg.%neg"), [_, arg]) => {
                return Some(self.negation(names, arg));
            }
            _ => {}
        }
        if let Some(shown) = self.bool_logic(names, term) {
            return Some(shown);
        }
        // `Function.compose g f` as `g ∘ f`, whichever way it was written
        // (D3848); applied further, `(g ∘ f) x`.
        if self.g.env.registry().is_def(Builtin::Compose, *id)
            && let [g, f, rest @ ..] = args
        {
            let g = self.print(names, g, Prec::Neg);
            let f = self.print(names, f, Prec::Compose);
            let composite = format!("{g} {} {f}", self.sym("∘", "<<"));
            if rest.is_empty() {
                return Some((composite, Prec::Compose));
            }
            return Some(self.applied(names, format!("({composite})"), rest.iter().copied()));
        }
        // `if c then a else b`.
        if self.g.env.registry().is_def(Builtin::IfThenElse, *id)
            && let [cond, then, otherwise] = args
            && let Some(then) = self.unused_branch(names, then)
            && let Some(otherwise) = self.unused_branch(names, otherwise)
        {
            let cond = if matches!(cond.strip_loc(), Term::Lam(..)) {
                self.print(names, cond, Prec::Or)
            } else {
                self.print(names, cond, Prec::Arrow)
            };
            return Some((
                format!("if {cond} then {then} else {otherwise}"),
                Prec::Arrow,
            ));
        }
        // `if c then a else b` on a decided proposition.
        if let Some(shown) = self.decided_if(names, term, *id) {
            return Some(shown);
        }
        // A partial computation: `{IO, Partial} a`.
        if self.g.env.builtins().primitive(*id) == Some(crate::partial::Primitive::Delay)
            && let [ops, _, result] = args
            && let Some(row) = self.row_with(names, ops, true)
        {
            let result = self.print(names, result, Prec::App);
            return Some((format!("{row} {result}"), Prec::App));
        }
        if let Some((op, lhs, rhs)) = self.comparison(term).or_else(|| self.relation(term)) {
            let lhs = self.print(names, lhs, Prec::Range);
            let rhs = self.print(names, rhs, Prec::Range);
            return Some((format!("{lhs} {op} {rhs}"), Prec::Eq));
        }
        // A closed decision's test is the answer it carries:
        // `(Decidable.yes …).holds` is `True`, `(Decidable.no …).holds`
        // `False` (SW-7154).
        if self.g.env.registry().loaded_def(Builtin::Holds) == Some(*id)
            && let [decision] = args[..]
            && let Some(shown) = self.closed_decision_test(decision)
        {
            return Some((shown.into(), Prec::Atom));
        }
        if let Some((op, lhs, rhs)) = self.decided_equation(names.len(), term) {
            let lhs = self.print(names, lhs, Prec::Range);
            let rhs = self.print(names, rhs, Prec::Add);
            return Some((format!("{lhs} {op} {rhs}"), Prec::Eq));
        }
        if let Some((d, c, e)) = self.derived_tag_test(term) {
            let ctor = self.ctor_text(d, c);
            let e = self.print(names, e, Prec::Add);
            return Some((format!("{ctor} == {e}"), Prec::Eq));
        }
        if let Some(range) = self.range(names, *id, args) {
            return Some((range, Prec::Range));
        }
        if let Some((op, prec, lhs, rhs)) = self.arithmetic(*id, args) {
            // `+`, `-`, `*`, `/` and `%` associate left;
            // comparisons don't associate.
            let (left, right) = match prec {
                Prec::Add => (Prec::Add, Prec::Mul),
                Prec::Mul => (Prec::Mul, Prec::Neg),
                Prec::Append => (Prec::Union, Prec::Append),
                Prec::Union => (Prec::Union, Prec::Intersect),
                Prec::Intersect => (Prec::Intersect, Prec::Add),
                _ => (Prec::Add, Prec::Add),
            };
            let lhs = self.print(names, lhs, left);
            // A product needs no brackets on the right of a sum, but a
            // negative does: `a + (-5)`, `a - (-x)`, not `a - -x`.
            let rhs = if prec == Prec::Add {
                let (text, own) = self.go(names, rhs);
                if own < right || own == Prec::Neg {
                    format!("({text})")
                } else {
                    text
                }
            } else {
                self.print(names, rhs, right)
            };
            return Some((format!("{lhs} {op} {rhs}"), prec));
        }
        if self.g.env.registry().is_def(Builtin::Not, *id)
            && let [prop] = args
        {
            return Some(self.not(names, prop));
        }
        // `List.Mem x xs` as `x ∈ xs`.
        if let Some((x, under, xs)) = self.membership(term) {
            let x = self.print_under(names, under, x, Prec::Add);
            let xs = self.print(names, xs, Prec::Range);
            return Some((format!("{x} {} {xs}", self.sym("∈", "in")), Prec::Eq));
        }
        // An interface's own projection of a field, `Ord.%compare
        // d x y`, as the method that computes to it (SW-1000):
        // `Ord.compare x y`, the dictionary given by name unless
        // it's a variable, a dictionary in scope, which the
        // method finds itself (`Ord.compare [ord := Nat.instOrd]
        // x y`).
        // `(DecEq.%decide d a b).holds`, `d` a dictionary in
        // scope, is `a == b` as it elaborates there (SW-1000).
        if self.g.env.registry().loaded_def(Builtin::Holds) == Some(*id)
            && let [decision] = args
            && let Some((lhs, rhs)) = self.decide_in_scope(decision)
        {
            let lhs = self.print(names, lhs, Prec::Add);
            let rhs = self.print(names, rhs, Prec::Add);
            return Some((format!("{lhs} == {rhs}"), Prec::Eq));
        }
        if let Some(scope) = self.scope
            && let Some((method, dict)) = scope.method(*id)
            && let Some((d, rest)) = args.split_first()
        {
            let mut head = self.def_name(names, method);
            if !matches!(d.strip_loc(), Term::Var(_)) {
                let d = self.print(names, d, Prec::Arrow);
                head = format!("{head} [{dict} := {d}]");
            }
            return Some(self.applied(names, head, rest.iter().copied()));
        }
        None
    }

    /// [`Printer::go_node`] of case splits, equations, `J`, projections and quotients.
    #[inline(never)]
    fn go_rest(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        match term {
            Term::Case(ix, d, branches) => {
                let scrutinee = self.print(names, &Term::Var(*ix), Prec::Atom);
                if !self.show_cases.get() {
                    return (format!("case {scrutinee} of …"), Prec::Arrow);
                }
                let arms: Vec<String> = branches
                    .iter()
                    .enumerate()
                    .map(|(c, branch)| {
                        let head = self.ctor_text(*d, c);
                        let Some(body) = &branch.body else {
                            return format!("{head} => (impossible)");
                        };
                        let base = names.len();
                        for name in &branch.names {
                            let shown = binder(name, names, body);
                            names.push(shown);
                        }
                        let fields = names[base..]
                            .iter()
                            .map(|name| &**name)
                            .collect::<Vec<_>>()
                            .join(" ");
                        let body = self.print(names, body, Prec::Arrow);
                        names.truncate(base);
                        if fields.is_empty() {
                            format!("{head} => {body}")
                        } else {
                            format!("{head} {fields} => {body}")
                        }
                    })
                    .collect();
                (
                    format!("case {scrutinee} of {{ {} }}", arms.join(" | ")),
                    Prec::Arrow,
                )
            }
            Term::NumCase(ix, arms, default) => {
                let scrutinee = self.print(names, &Term::Var(*ix), Prec::Atom);
                if !self.show_cases.get() {
                    return (format!("case {scrutinee} of …"), Prec::Arrow);
                }
                let mut shown: Vec<String> = arms
                    .iter()
                    .map(|arm| {
                        let body = self.print(names, &arm.body, Prec::Arrow);
                        format!("{} => {body}", arm.value)
                    })
                    .collect();
                shown.push(format!("_ => {}", self.print(names, default, Prec::Arrow)));
                (
                    format!("case {scrutinee} of {{ {} }}", shown.join(" | ")),
                    Prec::Arrow,
                )
            }
            // `a < b` and `a <= b` as propositions on `Nat`, `Int` and
            // `Float` compute to the `Bool` comparison being `True`.
            Term::Eq(_, a, b)
                if self.is_ctor(b, Builtin::True)
                    && let Some((op, lhs, rhs)) = self.comparison(a) =>
            {
                let op = if op == "<" { op } else { self.sym("≤", "<=") };
                let lhs = self.print(names, lhs, Prec::Add);
                let rhs = self.print(names, rhs, Prec::Add);
                (format!("{lhs} {op} {rhs}"), Prec::Eq)
            }
            // The same comparison being `False`, as in a condition match's
            // false arm: `(a ≤ b) = False`, in the spelling the `True`
            // case uses. The brackets keep it from reading as `a ≤ (b = False)`.
            Term::Eq(_, a, b)
                if self.is_ctor(b, Builtin::False)
                    && let Some((op, lhs, rhs)) = self.comparison(a) =>
            {
                let op = if op == "<" { op } else { self.sym("≤", "<=") };
                let lhs = self.print(names, lhs, Prec::Add);
                let rhs = self.print(names, rhs, Prec::Add);
                (format!("({lhs} {op} {rhs}) = False"), Prec::Eq)
            }
            // A set's or a map's `s.contains x = True` as `x ∈ s`, as it
            // is written (docs/syntax.md, `L-MEMBERSHIP`).
            Term::Eq(_, a, b)
                if !self.show_hidden.get()
                    && self.is_ctor(b, Builtin::True)
                    && let Some((x, container)) = self.keyed_membership(a) =>
            {
                let x = self.print(names, x, Prec::Add);
                let container = self.print(names, container, Prec::Range);
                (format!("{x} {} {container}", self.sym("∈", "in")), Prec::Eq)
            }
            // A test being `True` as the test alone, `c.isDigit`, which reads
            // back to this where a proposition is expected
            // (docs/proposals/bool-as-proposition.md §4.4).
            Term::Eq(_, a, b) if !self.full_bool_equations.get() && self.bare_test(a, b) => {
                self.go(names, a)
            }
            Term::Eq(ty, a, b) => {
                // A side that is a test being `True` keeps its `= True`: a
                // side of `=` isn't read as a proposition.
                let side = |names: &mut Vec<Name>, side: &Term| match side.strip_loc() {
                    Term::Eq(_, test, t) if self.bare_test(test, t) => {
                        let test = self.print(names, test, Prec::Range);
                        format!("({test} = True)")
                    }
                    _ => self.print_as(names, side, Prec::Range, Expect::Known),
                };
                let lhs = match a.strip_loc() {
                    Term::Eq(_, test, t) if self.bare_test(test, t) => side(names, a),
                    _ => self.eq_lhs(names, ty.as_deref(), a),
                };
                // The right side takes its type from the left.
                let rhs = side(names, b);
                (format!("{lhs} = {rhs}"), Prec::Eq)
            }
            Term::J(m, b, p, _) if !self.show_hidden.get() && Term::is_transport_motive(m) => {
                self.transported(names, b, p)
            }
            Term::J(m, b, p, _) => self.applied(names, "J".into(), [&**m, &**b, &**p].into_iter()),
            // A projection, as field access is written: `p.row`.
            Term::Proj(d, i, t) => {
                // A closed decision's test is the answer it carries:
                // `(Decidable.yes …).holds` is `True`, `(Decidable.no
                // …).holds` `False` (SW-7154).
                if *i == 0
                    && self.g.env.registry().data(Builtin::Decidable) == Some(*d)
                    && let Some(shown) = self.closed_decision_test(t)
                {
                    return (shown.into(), Prec::Atom);
                }
                if *i == 0
                    && self.g.env.registry().data(Builtin::Decidable) == Some(*d)
                    && let Some((lhs, rhs)) = self.equation_decided_by(names.len(), t)
                {
                    let lhs = self.print(names, lhs, Prec::Range);
                    let rhs = self.print(names, rhs, Prec::Add);
                    return (format!("{lhs} == {rhs}"), Prec::Eq);
                }
                let t = self.print(names, t, Prec::Atom);
                let field = self
                    .g
                    .env
                    .get_data(crate::term::DataId(d.0))
                    .and_then(|data| data.ctors.first())
                    .and_then(|ctor| ctor.fields.get(*i))
                    .map_or_else(|| i.to_string(), |(name, _)| name.to_string());
                (format!("{t}.{field}"), Prec::Atom)
            }
            // As written: `Quot.mk a`, the implicit arguments hidden unless
            // asked for (`Quot.mk [Bool] [AllTrue] a`).
            Term::Quot(form, args, _, _) => {
                let hidden = form.implicit().min(args.len());
                if self.show_hidden.get() {
                    let mut text = form.name().to_string();
                    for arg in &args[..hidden] {
                        text.push_str(" [");
                        text.push_str(&self.print(names, arg, Prec::Arrow));
                        text.push(']');
                    }
                    let (rest, prec) =
                        self.applied(names, String::new(), args[hidden..].iter().map(|a| &**a));
                    text.push_str(&rest);
                    let prec = if hidden > 0 { Prec::App } else { prec };
                    return (text, prec);
                }
                self.applied(
                    names,
                    form.name().into(),
                    args[hidden..].iter().map(|a| &**a),
                )
            }
            _ => unreachable!("`go_node` sends only rest forms here"),
        }
    }

    /// `∀ (a b: Nat) [c: Nat] => body` for the run of function types at
    /// `term` that [`Printer::go_node`] prints as one: each binder implicit,
    /// or explicit and used by what follows. Neighbouring binders of the same
    /// kind and type share a group, unless the type mentions one before it
    /// in the group. An unused explicit binder, `p → q`, ends the run, so a
    /// hypothesis stays an implication inside the body.
    fn forall(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        if let Some(subset) = self.subset(names, term) {
            return (subset, Prec::Eq);
        }
        // Each group: its kind, its type as printed (for a bounded group,
        // its range), its names, and whether it is bounded.
        let mut groups: Vec<(Icit, String, Vec<Name>, bool)> = Vec::new();
        let mut bound = 0;
        let mut body = term.strip_loc();
        while let Term::Pi(x, icit, a, b, _) = body {
            if !(icit.is_implicit() || b.mentions(0)) {
                break;
            }
            let x = binder(x, names, b);
            // `x` followed by a premise `x ∈ c` nobody uses: `(x ∈ c)`
            // (D3843).
            if *icit == Icit::Explicit
                && let Some((range, rest)) = self.bounded_premise(b)
            {
                names.push(x.clone());
                let range_text = self.print(names, range, Prec::Range);
                names.pop();
                match groups.last_mut() {
                    // The range may not mention a variable of the group:
                    // `(row ∈ grid) (cell ∈ row)` isn't `(row cell ∈ …)`.
                    Some((Icit::Explicit, r, xs, true))
                        if *r == range_text && !(0..xs.len()).any(|i| range.mentions(i + 1)) =>
                    {
                        xs.push(x.clone());
                    }
                    _ => groups.push((Icit::Explicit, range_text, vec![x.clone()], true)),
                }
                names.push(x);
                names.push(Name::from("%unused"));
                bound += 2;
                body = rest.strip_loc();
                continue;
            }
            let dom = self.print(names, a, Prec::Arrow);
            match groups.last_mut() {
                Some((kind, ty, xs, false))
                    if kind == icit && *ty == dom && !(0..xs.len()).any(|i| a.mentions(i)) =>
                {
                    xs.push(x.clone());
                }
                _ => groups.push((*icit, dom, vec![x.clone()], false)),
            }
            names.push(x);
            bound += 1;
            body = b.strip_loc();
        }
        let body = self.print(names, body, Prec::Arrow);
        names.truncate(names.len() - bound);
        let groups: Vec<String> = groups
            .into_iter()
            .map(|(icit, ty, xs, bounded)| {
                let xs: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
                let xs = xs.join(" ");
                if bounded {
                    return format!("({xs} {} {ty})", self.sym("∈", "in"));
                }
                match icit {
                    Icit::Explicit => format!("({xs}: {ty})"),
                    Icit::Implicit => format!("[{xs}: {ty}]"),
                    Icit::Auto => format!("[auto {xs}: {ty}]"),
                }
            })
            .collect();
        let forall = self.sym("∀", "forall");
        (
            format!("{forall} {} => {body}", groups.join(" ")),
            Prec::Arrow,
        )
    }

    /// `a ⊆ b` for `term` when it is `∀ (x ∈ a) => x ∈ b`, with `x` in
    /// neither `a` nor `b` (D3930). The symbol has no ASCII form, so
    /// printing for JavaScript keeps the `forall`.
    fn subset(&self, names: &mut Vec<Name>, term: &Term) -> Option<String> {
        if self.ascii.get() {
            return None;
        }
        let Term::Pi(_, Icit::Explicit, _, after, _) = term.strip_loc() else {
            return None;
        };
        // `rest` is under `x` and the premise's proof, which it doesn't
        // mention.
        let (smaller, rest) = self.bounded_premise(after)?;
        let larger = self.member_of(rest, 1)?;
        if larger.mentions(1) {
            return None;
        }
        let smaller = self.print_under(names, 1, smaller, Prec::Range);
        let larger = self.print_under(names, 2, larger, Prec::Range);
        Some(format!("{smaller} ⊆ {larger}"))
    }

    /// The container `c` of `prop` if it is `x ∈ c` on a list, a set or a
    /// map, `x` being the variable with index `var`.
    fn member_of<'t>(&self, prop: &'t Term, var: usize) -> Option<&'t Term> {
        if let Some((x, under, xs)) = self.membership(prop) {
            return matches!(x.strip_loc(), Term::Var(i) if *i == var + under).then_some(xs);
        }
        let Term::Eq(_, test, t) = prop.strip_loc() else {
            return None;
        };
        if !self.is_ctor(t, Builtin::True) {
            return None;
        }
        let (x, container) = self.keyed_membership(test)?;
        matches!(x.strip_loc(), Term::Var(i) if *i == var).then_some(container)
    }

    /// The range of a bounded binder, from what follows its variable: an
    /// explicit premise `x ∈ c`, `x` being the variable just bound, whose
    /// proof the rest doesn't use, and `c` not mentioning `x`. Also the
    /// rest, under the premise's binder (D3843).
    fn bounded_premise<'t>(&self, after: &'t Term) -> Option<(&'t Term, &'t Term)> {
        let Term::Pi(_, Icit::Explicit, premise, rest, _) = after.strip_loc() else {
            return None;
        };
        if rest.mentions(0) {
            return None;
        }
        Some((self.bound_range(premise)?, rest))
    }

    /// The container of `premise` if it is membership of the variable
    /// bound just outside it, `x ∈ c` with `c` not mentioning `x`. Not
    /// under `show_hidden`, which shows memberships as they are.
    fn bound_range<'t>(&self, premise: &'t Term) -> Option<&'t Term> {
        if self.show_hidden.get() {
            return None;
        }
        if let Some((x, under, xs)) = self.membership(premise) {
            return (matches!(x.strip_loc(), Term::Var(i) if *i == under) && !xs.mentions(0))
                .then_some(xs);
        }
        let Term::Eq(_, test, t) = premise.strip_loc() else {
            return None;
        };
        if !self.is_ctor(t, Builtin::True) {
            return None;
        }
        let (x, container) = self.keyed_membership(test)?;
        (matches!(x.strip_loc(), Term::Var(0)) && !container.mentions(0)).then_some(container)
    }

    /// Whether the type `ty` is evidently a proposition, from its form
    /// alone (the printer has no types for the variables in scope): after
    /// any function types, an equation, or a data type declared in `Prop`
    /// (`And`, `Exists`, `Void`, a user's `type Even (n: Nat): Prop`)
    /// applied to its arguments, or a call of a definition whose declared
    /// type ends in `Prop` (`Nat.lessEq`, `List.Sorted`), or a context
    /// variable known to be a predicate applied to arguments (`p x`, with
    /// `p: Nat → Prop`; see [`value_for_goal`]). A variable not known to be
    /// one isn't evidently a proposition, nor is an unknown.
    fn is_proposition(&self, names: &[Name], ty: &Term) -> bool {
        let mut ty = ty.strip_loc();
        let mut depth = names.len() + 1;
        while let Term::Pi(_, _, _, b, _) = ty {
            ty = b.strip_loc();
            depth += 1;
        }
        match ty {
            Term::Eq(..) => true,
            Term::Data(d, _) => self.g.data(*d).sort == Sort::Prop,
            _ => {
                let (head, _) = full_spine(ty);
                if let Term::Var(i) = head {
                    // The level of a variable bound outside the term; those
                    // bound within it are not known to be predicates.
                    let level = depth.checked_sub(i + 1);
                    return level.is_some_and(|l| {
                        self.predicates.borrow().get(l).copied().unwrap_or(false)
                    });
                }
                let Term::Def(id) = head else {
                    return false;
                };
                let mut result = self.g.def(*id).ty.strip_loc();
                while let Term::Pi(_, _, _, b, _) = result {
                    result = b.strip_loc();
                }
                matches!(result, Term::Sort(Sort::Prop))
            }
        }
    }

    /// `n.toInt`: `Nat.toInt n`, or `OfNat n`, which it computes to. A
    /// number is put in brackets, `(5).toInt`, so the `.` isn't read as
    /// its decimal point.
    fn to_int(&self, names: &mut Vec<Name>, n: &Term) -> String {
        let shown = self.print(names, n, Prec::Atom);
        if shown.starts_with(|c: char| c.is_ascii_digit()) {
            format!("({shown}).toInt")
        } else {
            format!("{shown}.toInt")
        }
    }

    /// `-x`: `Int.neg x`, which `-x` elaborates to on an `Int`, or `Neg.neg
    /// x`, which it is on other types. An operand that starts with a minus
    /// itself is put in brackets, `-(-x)`, as `--` would start a comment.
    fn negation(&self, names: &mut Vec<Name>, x: &Term) -> (String, Prec) {
        let shown = self.print(names, x, Prec::Neg);
        if shown.starts_with('-') {
            (format!("-({shown})"), Prec::Neg)
        } else {
            (format!("-{shown}"), Prec::Neg)
        }
    }

    /// `Not p` as the operators that write it, in their Unicode spellings
    /// (D1204): `a ≠ b`, `x ∉ xs`, or `¬p`.
    fn not(&self, names: &mut Vec<Name>, prop: &Term) -> (String, Prec) {
        if let Term::Eq(ty, a, b) = prop.strip_loc()
            && !self.bare_test(a, b)
        {
            let a = self.eq_lhs(names, ty.as_deref(), a);
            let b = self.print_as(names, b, Prec::Range, Expect::Known);
            return (format!("{a} {} {b}", self.sym("≠", "!=")), Prec::Eq);
        }
        if let Term::Eq(_, test, t) = prop.strip_loc()
            && !self.show_hidden.get()
            && self.is_ctor(t, Builtin::True)
            && let Some((x, container)) = self.keyed_membership(test)
        {
            let x = self.print(names, x, Prec::Add);
            let container = self.print(names, container, Prec::Range);
            return (
                format!("{x} {} {container}", self.sym("∉", "!in")),
                Prec::Eq,
            );
        }
        if !self.show_hidden.get()
            && let Some((x, under, xs)) = self.membership(prop)
        {
            let x = self.print_under(names, under, x, Prec::Add);
            let xs = self.print(names, xs, Prec::Range);
            return (format!("{x} {} {xs}", self.sym("∉", "!in")), Prec::Eq);
        }
        // `!` binds more loosely than application: `¬p x` is `¬(p x)`.
        let p = self.print(names, prop, Prec::App);
        (format!("{}{p}", self.sym("¬", "!")), Prec::Neg)
    }

    /// `List.range a b` as `a ..< b`, and as `a ..= b'` when `b` is one more
    /// than `b'` (`List.range a (b' + 1)`): the same term either way, so the
    /// range reads back as it was written, or as the form that says where it
    /// stops (docs/proposals/ranges.md §6.2). `Int.range` alike.
    fn range(&self, names: &mut Vec<Name>, id: DefId, args: &[&Term]) -> Option<String> {
        let [from, until] = *args else {
            return None;
        };
        let lhs = match &*self.g.def(id).path {
            "Std.List.range" => self.print(names, from, Prec::Add),
            // `Int.range a b`, and `Int.range a (b' + 1)` as `a ..= b'`.
            "Std.Int.range" => {
                let lhs = self.print(names, from, Prec::Add);
                let (head, operands) = explicit_spine(until.strip_loc());
                if let (Term::Def(add), [base, one]) = (head, &operands[..])
                    && self.g.env.registry().is_def(Builtin::IntAdd, *add)
                    && int_literal(self.g, one) == Some((false, BigUint::from(1u32)))
                {
                    let last = self.print(names, base, Prec::Add);
                    return Some(format!("{lhs} ..= {last}"));
                }
                let rhs = self.print(names, until, Prec::Add);
                return Some(format!("{lhs} ..< {rhs}"));
            }
            _ => return None,
        };
        let (k, base) = self.nat_parts(until);
        if let Some(base) = base
            && k == BigUint::from(1u32)
        {
            let last = self.print(names, base, Prec::Add);
            return Some(format!("{lhs} ..= {last}"));
        }
        let rhs = self.print(names, until, Prec::Add);
        Some(format!("{lhs} ..< {rhs}"))
    }

    /// The operator a call of `id` is shown with, and its precedence.
    fn infix(&self, id: DefId) -> Option<(&'static str, Prec)> {
        match self.g.env.registry().def_builtin(id)? {
            Builtin::Add | Builtin::IntAdd | Builtin::FloatAdd => Some(("+", Prec::Add)),
            Builtin::Sub | Builtin::IntSub | Builtin::FloatSub => Some(("-", Prec::Add)),
            Builtin::Mul | Builtin::IntMul | Builtin::FloatMul => Some(("*", Prec::Mul)),
            Builtin::Div | Builtin::IntDiv | Builtin::FloatDiv | Builtin::RatDiv => {
                Some(("/", Prec::Mul))
            }
            Builtin::Mod | Builtin::IntMod | Builtin::FloatRem => Some(("%", Prec::Mul)),
            Builtin::LessEq | Builtin::IntLessEq | Builtin::FloatLessEq => {
                Some((self.sym("≤", "<="), Prec::Eq))
            }
            Builtin::LessThan | Builtin::IntLessThan | Builtin::FloatLessThan => {
                Some(("<", Prec::Eq))
            }
            _ => None,
        }
    }

    /// The operator, its precedence and the operands of a call of `id` on
    /// the explicit arguments `args` shown as an operator: a built-in one
    /// ([`Printer::infix`]), or the library's `Add`, `Sub` or `Mul` method, taking
    /// its dictionary as an `auto` argument (`Add.add x y`), or the
    /// dictionary's field, taking it first (`Add.%add d x y`).
    fn arithmetic<'t>(
        &self,
        id: DefId,
        args: &[&'t Term],
    ) -> Option<(&'static str, Prec, &'t Term, &'t Term)> {
        if let (Some((op, prec)), [lhs, rhs]) = (self.infix(id), args) {
            // `n - n / d * d`, as `Nat.mod` unfolds, is `n % d`.
            if self.g.env.registry().is_def(Builtin::Sub, id)
                && let Term::App(..) = rhs.strip_loc()
                && let (Term::Def(product), factors) = explicit_spine(rhs)
                && self.g.env.registry().is_def(Builtin::Mul, *product)
                && let [quotient, divisor] = factors[..]
                && let Some((n, d)) = self.quotient(quotient)
                && same_term(n, lhs)
                && same_term(d, divisor)
            {
                return Some(("%", Prec::Mul, lhs, d));
            }
            return Some((op, prec, lhs, rhs));
        }
        if let Some((n, d)) = self.quotient_args(id, args) {
            return Some(("/", Prec::Mul, n, d));
        }
        if let [lhs, rhs] = args
            && !self.calls.get()
            && matches!(
                self.g.env.registry().def_builtin(id),
                Some(Builtin::Append | Builtin::TextAppend | Builtin::BytesAppend)
            )
        {
            return Some(("++", Prec::Append, lhs, rhs));
        }
        let path = &self.g.def(id).path;
        // `∪` and `∩` have no ASCII form (D3932): JavaScript keeps the call.
        let sets = !self.ascii.get() && !self.calls.get();
        let (op, prec, field) = match path.strip_prefix("Std.")? {
            "Set.union" | "Union.union" if sets => ("∪", Prec::Union, false),
            "Union.%union" if sets => ("∪", Prec::Union, true),
            "Set.intersect" | "Intersect.intersect" if sets => ("∩", Prec::Intersect, false),
            "Intersect.%intersect" if sets => ("∩", Prec::Intersect, true),
            // `Rat`'s own arithmetic, called by name (`+` and `*` on a
            // `Rat` go through the instances below).
            "Rat.add" => ("+", Prec::Add, false),
            "Rat.sub" => ("-", Prec::Add, false),
            "Rat.mul" => ("*", Prec::Mul, false),
            "Add.add" => ("+", Prec::Add, false),
            "Add.%add" => ("+", Prec::Add, true),
            "Sub.sub" => ("-", Prec::Add, false),
            "Sub.%sub" => ("-", Prec::Add, true),
            "Mul.mul" => ("*", Prec::Mul, false),
            "Mul.%mul" => ("*", Prec::Mul, true),
            _ => return None,
        };
        match (field, args) {
            (true, [_, lhs, rhs]) | (false, [lhs, rhs]) => Some((op, prec, lhs, rhs)),
            _ => None,
        }
    }

    /// `n` and `d` if `term` is `n / d` in the form `Nat.mod` unfolds to:
    /// `Nat.divFuel n n d`, or `Nat.div n d`.
    fn quotient<'t>(&self, term: &'t Term) -> Option<(&'t Term, &'t Term)> {
        let (head, args) = explicit_spine(term);
        let Term::Def(id) = head else {
            return None;
        };
        if self.g.env.registry().is_def(Builtin::Div, *id)
            && let [n, d] = args[..]
        {
            return Some((n, d));
        }
        self.quotient_args(*id, &args)
    }

    /// `n` and `d` if the explicit arguments of a call of `Nat.divFuel` are
    /// `n n d`: the fuel is the number divided. Or if they're those of a
    /// call of `Nat.divStep` that `n / d` computes to: `Nat.divFuel n n d`,
    /// with `n` one more than something, takes one step, to `Nat.divStep
    /// (Nat.leq d n) f n d` with `f + 1 = n`, which is stuck when the
    /// comparison is (`n` has an unknown part). Then it is shown as the `n /
    /// d` it came from, which reads back to the same value
    /// (docs/proposals/division.md).
    fn quotient_args<'t>(&self, id: DefId, args: &[&'t Term]) -> Option<(&'t Term, &'t Term)> {
        match args {
            [fuel, n, d]
                if self.g.env.registry().is_def(Builtin::DivFuel, id) && same_term(fuel, n) =>
            {
                Some((n, d))
            }
            [fits, fuel, n, d]
                if self.g.env.registry().is_def(Builtin::DivStep, id)
                    && self.first_step(fits, fuel, n, d) =>
            {
                Some((n, d))
            }
            _ => None,
        }
    }

    /// Whether `Nat.divStep fits fuel n d` is the first step of `n / d`:
    /// `fuel + 1` is `n`, and `fits` is `Nat.leq d n`, possibly with the same
    /// number of `Succ`s taken off both sides, as `Nat.leq` computes on them
    /// (`Nat.leq 100 (3 + x)` is `Nat.leq 97 x`).
    fn first_step(&self, fits: &Term, fuel: &Term, n: &Term, d: &Term) -> bool {
        let (kn, bn) = self.nat_parts(n);
        let (kf, bf) = self.nat_parts(fuel);
        if kn != kf + 1u32 || !same_base(bn, bf) {
            return false;
        }
        let (head, compared) = explicit_spine(fits);
        let (Term::Def(leq), [a, b]) = (head, &compared[..]) else {
            return false;
        };
        if !self.g.env.registry().is_def(Builtin::Leq, *leq) {
            return false;
        }
        let (kd, bd) = self.nat_parts(d);
        let (ka, ba) = self.nat_parts(a);
        let (kb, bb) = self.nat_parts(b);
        same_base(bd, ba) && same_base(bn, bb) && kd >= ka && kn >= kb && &kd - &ka == &kn - &kb
    }

    /// A number term as `k + base`: the `Succ`s and literal `+`s around its
    /// base (none for a literal), however they are written (`Succ x`, `3 +
    /// x`, `x + 3`, `3`).
    fn nat_parts<'t>(&self, term: &'t Term) -> (BigUint, Option<&'t Term>) {
        let mut k = BigUint::from(0u32);
        let mut term = term.strip_loc();
        loop {
            match term {
                Term::Nat(n) => return (k + &**n, None),
                Term::Ctor(d, 0, _) if is(self.g, Builtin::Nat, *d) => return (k, None),
                Term::Ctor(d, 1, args) if is(self.g, Builtin::Nat, *d) && args.len() == 1 => {
                    k += 1u32;
                    term = args[0].strip_loc();
                }
                _ => {
                    let (head, args) = explicit_spine(term);
                    match (head, &args[..]) {
                        (Term::Def(add), [x, y])
                            if self.g.env.registry().is_def(Builtin::Add, *add) =>
                        {
                            match (x.strip_loc(), y.strip_loc()) {
                                (Term::Nat(n), rest) | (rest, Term::Nat(n)) => {
                                    k += &**n;
                                    term = rest;
                                }
                                _ => return (k, Some(term)),
                            }
                        }
                        _ => return (k, Some(term)),
                    }
                }
            }
        }
    }

    /// The left side of an equation `lhs = …` whose sides have type `ty`, as
    /// [`Printer::print`] at `Range`, except that where a `Vec` or
    /// `NonEmptyList` printed in brackets would read back as a `List`, since
    /// nothing else fixes the equation's type (the right side takes its type
    /// from the left), the side carries `ty`: `([x, ..v]: Vec Nat (Succ n))`,
    /// `(Some [x, ..v]: Option (Vec Nat (Succ n)))`. So does a side with the
    /// `Bool` `a != b`, which would read back as the proposition:
    /// `(a != b: Bool) = True`, `(Some (a != b): Option Bool) = Some True`.
    /// Without `ty`, brackets carry their own type's head, with holes
    /// ([`Expect::Unknown`]).
    fn eq_lhs(&self, names: &mut Vec<Name>, ty: Option<&Term>, lhs: &Term) -> String {
        let Some(ty) = ty else {
            return self.print_as(names, lhs, Prec::Range, Expect::Unknown);
        };
        let outer = self.root_used.replace(false);
        let shown = self.print_as(names, lhs, Prec::Range, Expect::Root);
        if !self.root_used.replace(outer) {
            return shown;
        }
        let shown = self.print_as(names, lhs, Prec::Arrow, Expect::Known);
        let ty = self.print(names, ty, Prec::Arrow);
        format!("({shown}: {ty})")
    }

    /// The type, `Vec` or `NonEmptyList`, of `term` if it prints as brackets
    /// that read back as a `List` unless the type expected there says
    /// otherwise: a `Vec` chain or append, or a `NonEmptyList`.
    fn typed_brackets(&self, term: &Term) -> Option<DataId> {
        let vec = self.g.env.registry().loaded_data(Builtin::Vec);
        match bare(term) {
            Term::Ctor(d, c, args)
                if Some(*d) == vec
                    && ((*c == 0 && args.is_empty()) || (*c == 1 && args.len() == 3)) =>
            {
                Some(*d)
            }
            Term::Ctor(d, 0, args)
                if is_loaded(self.g, Builtin::NonEmptyList, *d) && args.len() == 2 =>
            {
                Some(*d)
            }
            term @ Term::App(..)
                if !self.show_hidden.get()
                    && let Some(vec) = vec
                    && let Some((lhs, _)) = vec_append(self.g, term)
                    && spreads_left(self.g, vec, lhs) =>
            {
                Some(vec)
            }
            _ => None,
        }
    }

    /// Whether `test = rhs` is printed as `test` alone: `rhs` is `True`, and
    /// the text of `test` reads back, where a proposition is expected, as
    /// `test = True` and not as some other proposition
    /// (docs/proposals/bool-as-proposition.md §4.4). So not when `test`'s
    /// printed form starts with an operator that is logical where a
    /// proposition is expected (D3486,
    /// docs/proposals/bool-operators-in-propositions.md §5; the
    /// elaborator's half of that rule is `logic::as_prop` in
    /// `stitchwort_elab`):
    ///
    /// - `a && b` and `a || b`, which would read back as `a = True ∧ b =
    ///   True`;
    /// - `Bool.not a` written as a call rather than `a.not`, which would
    ///   read back as `¬(a = True)`;
    /// - `a != b`, which reads back as the proposition `a ≠ b`.
    ///
    /// An `if` or a `match` is printed bare: where a proposition is expected
    /// a test of that shape is read back whole. The constants keep `= True`
    /// too: `False = True` is the familiar shape of a case that can't happen.
    fn bare_test(&self, test: &Term, rhs: &Term) -> bool {
        if !self.is_ctor(rhs, Builtin::True)
            || self.is_ctor(test, Builtin::True)
            || self.is_ctor(test, Builtin::False)
        {
            return false;
        }
        if let Some((_, then, otherwise)) = self.bool_if(test)
            && (self.is_ctor(&otherwise.1, Builtin::False) || self.is_ctor(&then.1, Builtin::True))
            && self.connective(test).is_some()
        {
            return false;
        }
        let (head, args) = full_spine(test.strip_loc());
        let reg = self.g.env.registry();
        match head.strip_loc() {
            Term::Def(id) if reg.is_def(Builtin::BoolNot, *id) => !self.calls.get(),
            Term::Def(id) if reg.loaded_def(Builtin::Holds) == Some(*id) => !matches!(
                args[..],
                [(prop, Icit::Implicit), _] if self.negated(prop).is_some()
            ),
            _ => true,
        }
    }

    /// Whether `term` is the `Bool` that `a != b` computes, which prints so.
    fn tests_unequal(&self, term: &Term) -> bool {
        let (head, args) = full_spine(term.strip_loc());
        matches!(head.strip_loc(), Term::Def(id)
            if self.g.env.registry().loaded_def(Builtin::Holds) == Some(*id))
            && matches!(args[..], [(prop, Icit::Implicit), _]
                if self.negated(prop).is_some_and(|p| matches!(p.strip_loc(), Term::Eq(..))))
    }

    /// Whether `t` is the constructor `ctor` with no fields.
    fn is_ctor(&self, t: &Term, ctor: Builtin) -> bool {
        matches!(t.strip_loc(), Term::Ctor(d, c, fields)
            if fields.is_empty() && self.g.env.registry().ctor(ctor) == Some((*d, *c)))
    }

    /// `a && b` and `a || b` on `Bool`s, as they elaborate: `if a then b
    /// else False` and `if a then True else b`, each branch a lambda whose
    /// body doesn't use its parameter.
    ///
    /// `if a then True else False` is both `a && True` and `a || False`
    /// (SW-946). As the last operand of a chain it's printed with the
    /// chain's operator (`p && q && True`, `p || q || False`, as a fold of
    /// `List.all` or `List.any` computes), and as the first operand too
    /// (`(p && True) && q`); on its own it stays the `if`, since either
    /// operator reads as a slip for the other ([`Self::connective`]). Each
    /// pastes back to the same term.
    fn bool_logic(&self, names: &mut Vec<Name>, term: &Term) -> Option<(String, Prec)> {
        let op = self.connective(term)?;
        let (cond, then, otherwise) = self.bool_if(term)?;
        // `||` and `&&` group to the right.
        let (prec, left, (x, rhs)) = if op == "&&" {
            (Prec::And, Prec::Eq, then)
        } else {
            (Prec::Or, Prec::And, otherwise)
        };
        let lhs = match self.bool_if(cond) {
            Some((first, then, otherwise))
                if self.both_constants(&then, &otherwise) && self.connective(cond).is_none() =>
            {
                let first = self.print(names, first, left);
                let constant = if op == "&&" { "True" } else { "False" };
                format!("({first} {op} {constant})")
            }
            _ => self.print(names, cond, left),
        };
        names.push(x);
        let rhs = match self.bool_if(&rhs) {
            Some((last, then, otherwise)) if self.both_constants(&then, &otherwise) => {
                let (y, constant) = if op == "&&" { then } else { otherwise };
                let last = self.print(names, last, left);
                names.push(y);
                let constant = self.print(names, &constant, prec);
                names.pop();
                format!("{last} {op} {constant}")
            }
            _ => self.print(names, &rhs, prec),
        };
        names.pop();
        Some((format!("{lhs} {op} {rhs}"), prec))
    }

    /// The operator that `term` is printed with, `&&` or `||`. `if a then
    /// True else False` has none, unless its test is of that shape too: a
    /// nest of `if`s can't be read, so it is `(a && True) && True`.
    fn connective(&self, term: &Term) -> Option<&'static str> {
        let (cond, then, otherwise) = self.bool_if(term)?;
        if self.both_constants(&then, &otherwise) {
            let (_, then, otherwise) = self.bool_if(cond)?;
            self.both_constants(&then, &otherwise).then_some("&&")
        } else if self.is_ctor(&otherwise.1, Builtin::False) {
            Some("&&")
        } else if self.is_ctor(&then.1, Builtin::True) {
            Some("||")
        } else {
            None
        }
    }

    /// `if a then … else …` on `Bool`s: `a`, and each branch's parameter
    /// and body, for a branch whose body doesn't use its parameter.
    fn bool_if<'t>(&self, term: &'t Term) -> Option<(&'t Term, Branch, Branch)> {
        let (head, args) = full_spine(term);
        let Term::Def(id) = head else {
            return None;
        };
        if !self.g.env.registry().is_def(Builtin::IfThenElse, *id) {
            return None;
        }
        let [
            (ty, Icit::Implicit),
            (cond, Icit::Explicit),
            (then, Icit::Explicit),
            (otherwise, Icit::Explicit),
        ] = args[..]
        else {
            return None;
        };
        if !matches!(ty.strip_loc(), Term::Data(d, ps) if ps.is_empty() && is(self.g, Builtin::Bool, *d))
        {
            return None;
        }
        let branch = |t: &Term| match t.strip_loc() {
            Term::Lam(x, Icit::Explicit, body, _) if !body.mentions(0) => {
                Some((x.clone(), body.clone()))
            }
            _ => None,
        };
        Some((cond, branch(then)?, branch(otherwise)?))
    }

    /// Whether the branches are `True` and `False`: `if a then True else
    /// False`.
    fn both_constants(&self, then: &Branch, otherwise: &Branch) -> bool {
        self.is_ctor(&then.1, Builtin::True) && self.is_ctor(&otherwise.1, Builtin::False)
    }

    /// The test a decision of `Decidable.yes` or `Decidable.no` carries:
    /// `Some("True")` or `Some("False")`, for display (SW-7154).
    fn closed_decision_test(&self, decision: &Term) -> Option<&'static str> {
        let (Term::Def(d), _) = explicit_spine(decision.strip_loc()) else {
            return None;
        };
        match &*self.g.def(*d).path {
            "Std.Decidable.yes" => Some("True"),
            "Std.Decidable.no" => Some("False"),
            _ => None,
        }
    }

    /// The operator and operands of a `Bool` comparison, as `<` and `<=`
    /// elaborate: on `Nat`, `Nat.leq (Succ a) b` and `Nat.leq a b`; on `Int`
    /// and `Float`, `Int.less a b`, `Int.leq a b` and `Float`'s alike; and
    /// through an `Ord` dictionary, `Decidable.holds (Ord.decLessThan d a
    /// b)` and `Decidable.holds (Ord.decLessEq d a b)`.
    fn comparison<'t>(&self, term: &'t Term) -> Option<(&'static str, &'t Term, &'t Term)> {
        let (head, args) = explicit_spine(term.strip_loc());
        let Term::Def(id) = head else {
            return None;
        };
        if self.g.env.registry().loaded_def(Builtin::Holds) == Some(*id) {
            let [decision] = args[..] else {
                return None;
            };
            // `Nat`, `Int` and `Float` decide `<` and `<=` by their own
            // instances, not through an `Ord` dictionary:
            // `(n.decLessEq 2).holds` is `n <= 2` (SW-2750, SW-7152).
            let (head, operands) = explicit_spine(decision.strip_loc());
            if let Term::Def(d) = head
                && let [lhs, rhs] = operands[..]
            {
                match &*self.g.def(*d).path {
                    "Std.Nat.decLessThan" | "Std.Int.decLessThan" | "Std.Float.decLessThan" => {
                        return Some(("<", lhs, rhs));
                    }
                    "Std.Nat.decLessEq" | "Std.Int.decLessEq" | "Std.Float.decLessEq" => {
                        return Some(("<=", lhs, rhs));
                    }
                    _ => {}
                }
            }
            return match self.ord_call(decision)? {
                ("decLessThan", lhs, rhs) => Some(("<", lhs, rhs)),
                ("decLessEq", lhs, rhs) => Some(("<=", lhs, rhs)),
                _ => None,
            };
        }
        let [lhs, rhs] = args[..] else {
            return None;
        };
        let op = match self.g.env.registry().def_builtin(*id)? {
            Builtin::Leq => match lhs.strip_loc() {
                Term::Ctor(d, 1, m) if is(self.g, Builtin::Nat, *d) && m.len() == 1 => {
                    return Some(("<", &m[0], rhs));
                }
                _ => "<=",
            },
            Builtin::IntLeq | Builtin::FloatLeq => "<=",
            Builtin::IntLess | Builtin::FloatLess => "<",
            _ => return None,
        };
        // `Float.leq x y` and `Float.less x y` unfolded, comparing the two
        // floats' order keys as `Int`s, are `x <= y` and `x < y` (SW-1000).
        if let (Some(x), Some(y)) = (self.float_key(lhs), self.float_key(rhs)) {
            return Some((op, x, y));
        }
        Some((op, lhs, rhs))
    }

    /// `x`, if `term` is `Float.orderKey x`, or that unfolded one step:
    /// `Float.keyOf x.bits (Nat.leq 9223372036854775808 x.bits)`.
    fn float_key<'t>(&self, term: &'t Term) -> Option<&'t Term> {
        let path = |id: &DefId| &*self.g.def(*id).path;
        match explicit_spine(term) {
            (Term::Def(id), args) if path(id) == "Std.Float.orderKey" => match args[..] {
                [x] => Some(x),
                _ => None,
            },
            (Term::Def(id), args) if path(id) == "Std.Float.keyOf" => {
                let [bits, negative] = args[..] else {
                    return None;
                };
                let of_bits = |t: &'t Term| match explicit_spine(t) {
                    // After record eta, `x.bits` is a `Proj` of `Float`'s one field.
                    (Term::Proj(d, i, x), _)
                        if self.g.data(*d).path.as_ref() == "Std.Float"
                            && self.g.data(*d).ctors[0]
                                .fields
                                .get(*i)
                                .is_some_and(|(f, _)| &**f == "bits") =>
                    {
                        Some(&**x)
                    }
                    (Term::Def(p), xs) if self.projection_field(*p).as_deref() == Some("bits") => {
                        match xs[..] {
                            [x] => Some(x),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let x = of_bits(bits)?;
                let (Term::Def(leq), compared) = explicit_spine(negative) else {
                    return None;
                };
                let sign = BigUint::from(1u64 << 63);
                let is_sign = |t: &Term| matches!(t.strip_loc(), Term::Nat(n) if **n == sign);
                (self.g.env.registry().is_def(Builtin::Leq, *leq)
                    && matches!(compared[..], [k, b] if is_sign(k) && of_bits(b).is_some_and(|y| same_term(x, y))))
                .then_some(x)
            }
            _ => None,
        }
    }

    /// The operator and sides of `Decidable.holds {a = b} d`, to be written
    /// `a == b`, or of `Decidable.holds {¬(a = b)} d`, to be written `a !=
    /// b`: only where that elaborates to this term or one it computes to,
    /// and only in a goal. `a == b` elaborates to `holds {a = b} (f a b)`,
    /// `f` what the scope's `==` decides an equation of the type by
    /// ([`NameScope::eq_decision`]); `a != b` to `holds {¬(a = b)}
    /// (Decidable.not (f a b))`. `d` is that, or something it computes to
    /// with the goal's `level` variables unknown, which `a == b` pasted
    /// back checks as the same.
    fn decided_equation<'t>(
        &self,
        level: usize,
        term: &'t Term,
    ) -> Option<(&'static str, &'t Term, &'t Term)> {
        if !self.equations.get() || self.show_hidden.get() {
            return None;
        }
        let scope = self.scope.or(*self.decider.borrow())?;
        let (head, args) = full_spine(term);
        let Term::Def(id) = head else {
            return None;
        };
        if self.g.env.registry().loaded_def(Builtin::Holds) != Some(*id) {
            return None;
        }
        let [(prop, Icit::Implicit), (decision, Icit::Explicit)] = args[..] else {
            return None;
        };
        let (op, equation, decision) = match self.negated(prop) {
            Some(equation) => {
                let (head, args) = full_spine(decision);
                let Term::Def(not) = head else {
                    return None;
                };
                let [(_, Icit::Implicit), (inner, Icit::Explicit)] = args[..] else {
                    return None;
                };
                if &*self.g.def(*not).path != "Std.Decidable.not" {
                    return None;
                }
                ("!=", equation, inner)
            }
            None => ("==", prop, decision),
        };
        let Term::Eq(Some(ty), a, b) = equation.strip_loc() else {
            return None;
        };
        let f = scope.eq_decision(ty)?;
        (self.decides(level, f, a, b, decision)).then_some((op, &**a, &**b))
    }

    /// The sides of the equation that the call `decision` decides, where its
    /// test, computed so far that it no longer says which equation it is of
    /// (the field `holds` of the decision itself), is what `a == b`
    /// computes to. Only in what is reported ([`NameScope::reported`]). The
    /// type is read off the call's own, and the sides are its last
    /// arguments, as they are of every decision `==` finds.
    fn equation_decided_by<'t>(
        &self,
        level: usize,
        decision: &'t Term,
    ) -> Option<(&'t Term, &'t Term)> {
        if !self.equations.get() || self.show_hidden.get() {
            return None;
        }
        let scope = self.scope.or(*self.decider.borrow())?;
        if !scope.reported() {
            return None;
        }
        if let Some((prop, inner)) = self.decision_passed_on(decision) {
            let Term::Eq(Some(ty), a, b) = prop.strip_loc() else {
                return None;
            };
            let f = scope.eq_decision(ty)?;
            return (self.decides(level, f, a, b, inner)).then_some((&**a, &**b));
        }
        let (head, args) = full_spine(decision);
        let (Term::Def(id), [.., (a, Icit::Explicit), (b, Icit::Explicit)]) = (head, &args[..])
        else {
            return None;
        };
        let env: Vec<Value> = (0..level).map(Value::var).collect();
        let force = |v| crate::value::force(self.g, v).ok();
        let mut ty = crate::value::eval(self.g, &[], self.g.def(*id).ty()).ok()?;
        for (arg, _) in &args {
            let Value::Pi(_, _, _, codomain, _) = force(ty)? else {
                return None;
            };
            let arg = crate::value::eval(self.g, &env, arg).ok()?;
            ty = codomain.apply(self.g, arg).ok()?;
        }
        let Value::Data(_, of) = force(ty)? else {
            return None;
        };
        let [equation] = &of[..] else {
            return None;
        };
        let Value::Eq(ty, _, _) = force(equation.clone())? else {
            return None;
        };
        let ty = crate::value::quote_at_most(self.g, level, &ty, SIDE_TYPE_NODES).ok()??;
        let f = scope.eq_decision(&ty)?;
        self.decides(level, f, a, b, decision).then_some((*a, *b))
    }

    /// `p` and its decision `d`, where `decision` is `if h: p then yes … else
    /// no …`: a decision of something else by `p`, whose test is `d`'s.
    /// Vectors are decided by their lists so.
    fn decision_passed_on<'t>(&self, decision: &'t Term) -> Option<(&'t Term, &'t Term)> {
        let (Term::Def(id), args) = full_spine(decision) else {
            return None;
        };
        if !self.is_whole_elim(*id, args.len()) {
            return None;
        }
        let answers = |arm: &Term, is: Builtin| {
            let Term::Lam(_, _, answer, _) = arm.strip_loc() else {
                return false;
            };
            match answer.strip_loc() {
                Term::Ctor(d, 0, fields) => {
                    self.g.env.registry().data(Builtin::Decidable) == Some(*d)
                        && fields.first().is_some_and(|test| self.is_ctor(test, is))
                }
                _ => false,
            }
        };
        (answers(args[3].0, Builtin::True) && answers(args[4].0, Builtin::False))
            .then_some((args[0].0, args[2].0))
    }

    /// Whether a call of `id` with `args` arguments is a whole
    /// `Decidable.elim`, or one of the helper it computes to.
    fn is_whole_elim(&self, id: DefId, args: usize) -> bool {
        self.g
            .env
            .registry()
            .def(Builtin::ElimDec)
            .is_some_and(|elim| {
                (id == elim && args == 5) || (args == 7 && Some(id) == elim_helper(self.g, elim))
            })
    }

    /// Whether `decision` is `f a b`, or something that computes to.
    fn decides(&self, level: usize, f: Term, a: &Term, b: &Term, decision: &Term) -> bool {
        let written = Term::app(Term::app(f, a.clone()), b.clone());
        if same_term(&written, decision) {
            return true;
        }
        // Computed: compare the two with the goal's variables unknown. A
        // goal with a metavariable in it is left as it is.
        if [decision, a, b]
            .iter()
            .any(|t| t.subterms().any(|(t, _)| matches!(t, Term::Meta(_))))
        {
            return false;
        }
        let env: Vec<Value> = (0..level).map(Value::var).collect();
        let value = |t: &Term| crate::value::eval(self.g, &env, t);
        match (value(&written), value(decision)) {
            (Ok(a), Ok(b)) => crate::value::conv(self.g, level, &a, &b).unwrap_or(false),
            _ => false,
        }
    }

    /// `Nat.equal k (T.%tag e)` with `k` the position of a constructor `C`
    /// that has no fields, where `T.%tag` is the position function a derived
    /// `==` is made from: what `C == e` computes to (`T.%same C e`). The
    /// constructor's data type and number, and `e`. Only in a goal, as
    /// [`Printer::decided_equation`].
    fn derived_tag_test<'t>(&self, term: &'t Term) -> Option<(DataId, usize, &'t Term)> {
        if !self.equations.get() || self.show_hidden.get() || self.scope.is_none() {
            return None;
        }
        let (head, args) = explicit_spine(term);
        let Term::Def(equal) = head else {
            return None;
        };
        let [position, tagged] = args[..] else {
            return None;
        };
        if !self.g.env.registry().is_def(Builtin::EqNat, *equal) {
            return None;
        }
        let Term::Nat(c) = position.strip_loc() else {
            return None;
        };
        let (head, args) = explicit_spine(tagged);
        let (Term::Def(tag), [e]) = (head, &args[..]) else {
            return None;
        };
        if !self.g.def(*tag).path.ends_with(".%tag") {
            return None;
        }
        // The position function is `fun r => case r of C => position`, under
        // the type's parameters.
        let mut body = self.g.def(*tag).body.as_deref()?;
        while let Term::Lam(_, _, inner, _) = body.strip_loc() {
            body = inner;
        }
        let Term::Case(_, d, branches) = body.strip_loc() else {
            return None;
        };
        let c = usize::try_from(&**c).ok()?;
        let ctor = self.g.data(*d).ctors.get(c)?;
        let positions_are_ctors = branches.iter().enumerate().all(|(i, branch)| {
            matches!(branch.body.as_deref().map(Term::strip_loc),
                Some(Term::Nat(n)) if usize::try_from(&**n) == Ok(i))
        });
        (ctor.fields.is_empty() && positions_are_ctors).then_some((*d, c, e))
    }

    /// The operator and operands of `a < b` or `a <= b` as propositions
    /// through an `Ord` dictionary: `Ord.lessThan d a b`, `Ord.lessEq d a b`.
    fn relation<'t>(&self, term: &'t Term) -> Option<(&'static str, &'t Term, &'t Term)> {
        match self.ord_call(term)? {
            ("lessThan", lhs, rhs) => Some(("<", lhs, rhs)),
            ("lessEq", lhs, rhs) => Some((self.sym("≤", "<="), lhs, rhs)),
            _ => None,
        }
    }

    /// A call of a member of the library's `Ord` on two operands: the
    /// member's name and the operands. The member is a method, taking its
    /// dictionary as an `auto` argument (`Ord.lessThan a b`), or the
    /// dictionary's field, taking it first (`Ord.%lessThan d a b`).
    fn ord_call<'t>(&self, term: &'t Term) -> Option<(&'g str, &'t Term, &'t Term)> {
        let (head, args) = explicit_spine(term.strip_loc());
        let Term::Def(id) = head else {
            return None;
        };
        let g: &'g Ev<'g> = self.g;
        let member = g.def(*id).path.strip_prefix("Std.Ord.")?;
        match (member.strip_prefix('%'), &args[..]) {
            (Some(field), [_, lhs, rhs]) => Some((field, *lhs, *rhs)),
            (None, [lhs, rhs]) => Some((member, *lhs, *rhs)),
            _ => None,
        }
    }

    /// A section's lambda as written: `(== id)` for `%section => %section
    /// == id`, `(k +)` for `%section => k + %section`, and `(&&)` for a bare
    /// operator's `%left %right => %left && %right`.
    fn section(&self, names: &mut Vec<Name>, term: &Term) -> Option<String> {
        let Term::Lam(x, Icit::Explicit, body, _) = term.strip_loc() else {
            return None;
        };
        let is_var = |t: &Term, ix: usize| matches!(t.strip_loc(), Term::Var(i) if *i == ix);
        match &**x {
            SECTION => {
                let (op, operand, lhs, rhs) = self.operation(body)?;
                names.push(x.clone());
                // `(- 1)` is the number, so `x - 1` isn't a section.
                let text = if is_var(lhs, 0) && !rhs.mentions(0) && op != "-" {
                    Some(format!("({op} {})", self.print(names, rhs, operand)))
                } else if is_var(rhs, 0) && !lhs.mentions(0) {
                    Some(format!("({} {op})", self.print(names, lhs, operand)))
                } else {
                    None
                };
                names.pop();
                text
            }
            LEFT => {
                let Term::Lam(y, Icit::Explicit, body, _) = body.strip_loc() else {
                    return None;
                };
                if &**y != RIGHT {
                    return None;
                }
                let (op, _, lhs, rhs) = self.operation(body)?;
                (is_var(lhs, 1) && is_var(rhs, 0)).then(|| format!("({op})"))
            }
            _ => None,
        }
    }

    /// The operator, the precedence its operand in a section is printed at,
    /// and the two operands of an operation a section can write. Besides the
    /// operators printed everywhere, these include the `Bool` ones as they
    /// are elaborated: `a == b` is `Decidable.holds {a = b} d`, `a != b`
    /// the same with `Not (a = b)`, `a < b` on `Nat` is `Nat.leq (Succ a)
    /// b`, and `a <= b` is `Nat.leq a b`.
    fn operation<'t>(&self, term: &'t Term) -> Option<(&'static str, Prec, &'t Term, &'t Term)> {
        if let Term::Eq(_, a, b) = term.strip_loc() {
            return Some(("=", Prec::Add, a, b));
        }
        if let Some((op, lhs, rhs)) = self.comparison(term) {
            return Some((op, Prec::Add, lhs, rhs));
        }
        let (head, args) = full_spine(term);
        let Term::Def(id) = head else {
            return None;
        };
        let reg = &self.g.env.registry();
        if reg.loaded_def(Builtin::Holds) == Some(*id) {
            let [(prop, Icit::Implicit), (_, Icit::Explicit)] = args[..] else {
                return None;
            };
            if let Term::Eq(_, a, b) = prop.strip_loc() {
                return Some(("==", Prec::Add, a, b));
            }
            if let Some(Term::Eq(_, a, b)) = self.negated(prop).map(Term::strip_loc) {
                return Some(("!=", Prec::Add, a, b));
            }
            return None;
        }
        let explicit: Vec<&Term> = args
            .iter()
            .filter(|(_, icit)| *icit == Icit::Explicit)
            .map(|(arg, _)| *arg)
            .collect();
        let [lhs, rhs] = explicit[..] else {
            return None;
        };
        // An operand binds one step tighter than the operator.
        if let Some((op, prec)) = self.infix(*id) {
            let operand = match prec {
                Prec::Add => Prec::Mul,
                Prec::Mul => Prec::Neg,
                _ => Prec::Add,
            };
            return Some((op, operand, lhs, rhs));
        }
        let op = match reg.def_builtin(*id)? {
            Builtin::Append | Builtin::TextAppend | Builtin::BytesAppend if !self.calls.get() => {
                "++"
            }
            _ => return None,
        };
        Some((op, Prec::Add, lhs, rhs))
    }

    /// `p`, if `prop` is `Not p` or what it computes to, `p → Void`.
    fn negated<'t>(&self, prop: &'t Term) -> Option<&'t Term> {
        match prop.strip_loc() {
            Term::Pi(_, Icit::Explicit, p, void, _)
                if !void.mentions(0)
                    && matches!(void.strip_loc(), Term::Data(d, _) if is(self.g, Builtin::Void, *d)) =>
            {
                Some(p)
            }
            prop => match explicit_spine(prop) {
                (Term::Def(id), args) if self.g.env.registry().is_def(Builtin::Not, *id) => {
                    match args[..] {
                        [p] => Some(p),
                        _ => None,
                    }
                }
                _ => None,
            },
        }
    }

    /// The sides of `DecEq.%decide d a b` with `d` a variable, a dictionary
    /// in scope: what `a == b` elaborates to there (SW-1000).
    fn decide_in_scope<'t>(&self, term: &'t Term) -> Option<(&'t Term, &'t Term)> {
        let (Term::Def(id), args) = explicit_spine(term) else {
            return None;
        };
        let (method, _) = self.scope?.method(*id)?;
        match args[..] {
            [d, lhs, rhs]
                if &*self.g.def(method).path == "Std.DecEq.decide"
                    && matches!(d.strip_loc(), Term::Var(_)) =>
            {
                Some((lhs, rhs))
            }
            _ => None,
        }
    }

    /// The element and the list of `List.Mem x xs`, or of what it unfolds
    /// to, `List.Any (y => y = x) xs` (SW-1000), with how many binders the
    /// element is under (none, or the lambda's one, which it doesn't
    /// mention).
    fn membership<'t>(&self, term: &'t Term) -> Option<(&'t Term, usize, &'t Term)> {
        let id = self.g.env.registry().loaded_def(Builtin::ListMem)?;
        let (head, args) = explicit_spine(term.strip_loc());
        match (head, &args[..]) {
            (Term::Def(d), [x, xs]) if *d == id => Some((x, 0, xs)),
            (Term::Def(d), [pred, xs]) if &*self.g.def(*d).path == "Std.List.Any" => {
                let Term::Lam(_, Icit::Explicit, body, _) = pred.strip_loc() else {
                    return None;
                };
                let Term::Eq(_, y, x) = body.strip_loc() else {
                    return None;
                };
                (matches!(y.strip_loc(), Term::Var(0)) && !x.mentions(0)).then_some((&**x, 1, *xs))
            }
            _ => None,
        }
    }

    /// The key and the container of `Set.contains s x` or `Map.contains m x`,
    /// the test that `x ∈ s` on a set or a map elaborates to being `True`.
    fn keyed_membership<'t>(&self, test: &'t Term) -> Option<(&'t Term, &'t Term)> {
        let (head, args) = explicit_spine(test.strip_loc());
        let Term::Def(d) = head else {
            return None;
        };
        match (&*self.g.def(*d).path, &args[..]) {
            ("Std.Set.contains" | "Std.Map.contains", [container, x]) => Some((x, container)),
            _ => None,
        }
    }

    /// [`Printer::print`] for a term under `under` binders it doesn't
    /// mention.
    fn print_under(&self, names: &mut Vec<Name>, under: usize, term: &Term, prec: Prec) -> String {
        names.extend((0..under).map(|_| Name::from("%unused")));
        let text = self.print(names, term, prec);
        names.truncate(names.len() - under);
        text
    }

    /// An unfilled placeholder of a queued check, as the source it stands
    /// for (`Shown::placeholder`, D2091), if it is applied to the
    /// variables it was made with: those left out, any further arguments
    /// shown. Applied to anything else (a lambda's parameter replaced by an
    /// argument), the source would name the wrong variables: `None`.
    fn placeholder(&self, names: &mut Vec<Name>, term: &Term) -> Option<(String, Prec)> {
        let mut head = term.strip_loc();
        while let Term::App(f, _, _) = head {
            head = f.strip_loc();
        }
        let Term::Meta(m) = head else {
            return None;
        };
        let (context, text) = self.g.shown.placeholder(*m)?;
        let (_, args) = term.spine();
        let depth = names.len();
        // A written expression names variables of its context, so it shows
        // only where they are still the arguments; a number doesn't care,
        // and after a case split they are patterns (`0`, `Succ k`).
        let same = context.len() <= args.len()
            && (matches!(text, PlaceholderText::Number(_))
                || context.iter().zip(&args).all(|(name, arg)| {
                    matches!(arg.strip_loc(), Term::Var(ix) if *ix < depth && names[depth - 1 - ix] == *name)
                }));
        if !same {
            return None;
        }
        let context = context.len();
        let text = match text {
            PlaceholderText::Number(k) => k.to_string(),
            PlaceholderText::Source(text) if text.contains(' ') && !bracketed(&text) => {
                format!("({text})")
            }
            PlaceholderText::Source(text) => text.to_string(),
        };
        Some(self.applied(names, text, args.into_iter().skip(context)))
    }

    /// A call of a local definition, by its name (`Shown::print_label`).
    fn label(&self, names: &mut Vec<Name>, term: &Term) -> Option<(String, Prec)> {
        if !self.g.shown.has_print_labels() {
            return None;
        }
        let mut args = Vec::new();
        let mut head = term.strip_loc();
        while let Term::App(f, a, icit) = head {
            args.push((a.as_ref(), *icit));
            head = f.strip_loc();
        }
        args.reverse();
        let (name, levels, defaults, method) = self.g.shown.print_label(&mut |l| match (&l.head, head) {
            (Term::Meta(a), Term::Meta(b)) => a == b && args.len() >= l.levels.len(),
            (Term::Def(a), Term::Def(b)) => {
                let depth = names.len();
                args.len() >= l.levels.len()
                    && l.levels.iter().zip(&args).all(|(level, (arg, _))| {
                        matches!(arg.strip_loc(), Term::Var(ix) if *ix < depth && depth - 1 - ix == *level)
                    })
                    && a == b
            }
            _ => false,
        })?;
        let name = name.to_string();
        let params = &args[levels..];
        let rest: Vec<&Term> = params
            .iter()
            .filter(|(_, icit)| *icit == Icit::Explicit)
            .map(|(a, _)| *a)
            .collect();
        if !self.show_hidden.get()
            && let Some(defaults) = defaults
            && let Some(shown) = self.defaulted(names, name.clone(), params, &defaults)
        {
            return Some(shown);
        }
        // A local method's call as the dot call it is written as, where the
        // receiver reads before a dot (as in [`Printer::dot_call`]).
        if method
            && !self.ascii.get()
            && !self.calls.get()
            && let Some((receiver, after)) = rest.split_first()
            && let Some((_, short)) = name.rsplit_once('.')
        {
            let text = self.print_as(names, receiver, Prec::Atom, Expect::Unknown);
            if !(text.contains('✝')
                || text == "…"
                || text.starts_with(|c: char| c.is_ascii_digit()))
            {
                return Some(self.applied(names, format!("{text}.{short}"), after.iter().copied()));
            }
        }
        Some(self.applied(names, name, rest.into_iter()))
    }

    /// What to show for `term`, a call of a default's helper outside the
    /// call it fills: `k` in `def f (n: Nat) (k: Nat := n + 1)` is the
    /// helper `f.k%default` applied to `n`, a name no source has. Where it
    /// computes to a plain value ([`plain_value`]), that value; otherwise
    /// the default as it is declared, with the call's arguments put in
    /// (`m + 1` for the call `f m`). `None` for any other term.
    #[inline(never)]
    fn default_shown(&self, names: &[Name], term: &Term) -> Option<Term> {
        /// The most nodes of a value that is shown in place of the default.
        const PLAIN_NODES: u64 = 64;
        let (head, args) = full_spine(term);
        let Term::Def(id) = head else {
            return None;
        };
        if !is_default_helper(self.g, *id) {
            return None;
        }
        let body = self.g.def(*id).body()?;
        let g = self.g;
        // An argument cut from the term being shown has nothing to compute.
        let whole = !(term.subterms()).any(|(t, _)| matches!(t, Term::Meta(crate::value::ELIDED)));
        let computed = within_shown_work(g, || {
            if !whole {
                return Ok(None);
            }
            let env: Vec<Value> = (0..names.len()).map(Value::var_unmarked).collect();
            let value = crate::value::eval(g, &env, term)?;
            crate::value::quote_at_most(g, names.len(), &value, PLAIN_NODES)
        });
        if let Ok(Some(Some(value))) = computed
            && plain_value(g, &value)
        {
            return Some(value);
        }
        let applied = args.iter().fold((**body).clone(), |f, (arg, icit)| {
            Term::App(Rc::new(f), Rc::new((*arg).clone()), *icit)
        });
        applied.beta_normal(g).ok()
    }

    /// A call of a definition with parameter defaults, as written
    /// ([`Printer::defaulted`]).
    fn call_with_defaults(&self, names: &mut Vec<Name>, term: &Term) -> Option<(String, Prec)> {
        let (head, args) = full_spine(term);
        let Term::Def(id) = head else {
            return None;
        };
        let def = self.g.def(*id);
        let table = self.g.shown.param_defaults(*id)?;
        let mut ty = def.ty.strip_loc();
        let mut params = Vec::with_capacity(table.header);
        for default in table.params.iter().take(table.header) {
            let Term::Pi(x, _, _, cod, _) = ty else {
                return None;
            };
            let call = default.as_ref().map(|d| DefaultCall {
                head: Term::Def(d.helper),
                levels: Vec::new(),
                captures: d.captures.clone(),
            });
            params.push((x.clone(), call));
            ty = cod.strip_loc();
        }
        let defaults = CallDefaults {
            header: table.header,
            params,
        };
        let head = self.def_name(names, *id);
        self.defaulted(names, head, &args, &defaults)
    }

    /// `head` applied to `args`, the parameters of a function with
    /// `defaults`, as the call is written: an argument that is exactly its
    /// default's call is left out, and one given to a defaulted parameter
    /// is named, `(step := 2)`. Arguments past the header follow a call
    /// that left a default out in brackets, `(scaler 5) x`. `None` if no
    /// argument is a defaulted parameter's.
    fn defaulted(
        &self,
        names: &mut Vec<Name>,
        head: String,
        args: &[(&Term, Icit)],
        defaults: &CallDefaults,
    ) -> Option<(String, Prec)> {
        let header = defaults.header.min(args.len());
        let defaulted = |p: usize| defaults.params.get(p).and_then(|(_, d)| d.as_ref());
        if !(0..header).any(|p| defaulted(p).is_some()) {
            return None;
        }
        let left_out: Vec<bool> = (0..header)
            .map(|p| defaulted(p).is_some_and(|d| self.is_default_call(names, d, args[p].0, args)))
            .collect();
        let mut text = head;
        let mut any = false;
        for (p, (arg, icit)) in args[..header].iter().enumerate() {
            if *icit != Icit::Explicit || left_out[p] {
                continue;
            }
            text.push(' ');
            if defaulted(p).is_some() {
                let x = &defaults.params[p].0;
                let shown = self.print(names, arg, Prec::Arrow);
                text.push_str(&format!("({x} := {shown})"));
            } else {
                text.push_str(&self.print(names, arg, Prec::Atom));
            }
            any = true;
        }
        let rest: Vec<&Term> = args[header..]
            .iter()
            .filter(|(_, icit)| *icit == Icit::Explicit)
            .map(|(a, _)| *a)
            .collect();
        if rest.is_empty() {
            return Some((text, if any { Prec::App } else { Prec::Atom }));
        }
        // A positional argument after a call that left a default out
        // applies its result only in brackets.
        if left_out.contains(&true) {
            text = format!("({text})");
        }
        Some(self.applied(names, text, rest.into_iter()))
    }

    /// Whether `arg` is exactly `default`'s call, given `args`, the
    /// parameters of the call it's an argument of.
    fn is_default_call(
        &self,
        names: &[Name],
        default: &DefaultCall,
        arg: &Term,
        args: &[(&Term, Icit)],
    ) -> bool {
        let (head, given) = full_spine(arg);
        let same_head = match (&default.head, head) {
            (Term::Def(a), Term::Def(b)) => a == b,
            (Term::Meta(a), Term::Meta(b)) => a == b,
            _ => false,
        };
        if !same_head || given.len() != default.levels.len() + default.captures.len() {
            return false;
        }
        let depth = names.len();
        let (outer, taken) = given.split_at(default.levels.len());
        let outer_alike = default.levels.iter().zip(outer).all(|(level, (arg, _))| {
            matches!(arg.strip_loc(), Term::Var(ix) if *ix < depth && depth - 1 - ix == *level)
        });
        outer_alike
            && default.captures.iter().zip(taken).all(|(&p, (arg, _))| {
                args.get(p)
                    .is_some_and(|(param, _)| crate::value::same_term(param, arg))
            })
    }

    /// A call of a lifted `match`'s helper (`Shown::match_columns`), as the
    /// `match` with its scrutinees and the alternatives left out:
    /// `(match s₁, s₂ with …)`. Not source: the alternatives aren't shown,
    /// and written out they would make a different helper.
    fn lifted_match(&self, names: &mut Vec<Name>, term: &Term) -> Option<String> {
        let (head, args) = term.spine();
        let Term::Def(id) = head else {
            return None;
        };
        // Only a `match` written in source: a definition's own clauses
        // (`Bool.ifThenElse`, `Nat.leq`) record columns too, and print as
        // the call or notation they have.
        if !self.g.def(*id).name().contains(".%match") {
            return None;
        }
        let cols = self.g.shown.match_columns(*id)?;
        if args.len() != self.g.def(*id).arity() || cols.iter().any(|&c| c >= args.len()) {
            return None;
        }
        let scrutinees: Vec<String> = cols
            .iter()
            .map(|&c| self.print(names, args[c], Prec::Arrow))
            .collect();
        let shown = format!("(match {} with …)", scrutinees.join(", "));
        self.g.shown.note_match_shown(*id, &shown);
        Some(shown)
    }

    /// The computation, operation or reply inside a call of one of the
    /// compiler's own conversions between rows: `liftD d e c`, `translate m
    /// c`, `widenIn … c` and the like are `c` as written, where the program
    /// called a function whose row is narrower than its own; `sigInject m o`
    /// is the operation `o` in the wider row, and `sigReply m o r` its reply
    /// `r`. What is left out is the row and the map between rows, neither of
    /// which the reader wrote.
    fn moved_between_rows<'t>(&self, id: DefId, args: &[&'t Term]) -> Option<&'t Term> {
        let registry = self.g.env.registry();
        let is = |b: Builtin| registry.is_def(b, id);
        match args {
            [comp] if is(Builtin::Lift) => Some(comp),
            [_, inner]
                if is(Builtin::Translate)
                    || is(Builtin::LiftIn)
                    || is(Builtin::LowerIn)
                    || is(Builtin::MapSig)
                    || is(Builtin::SigInject) =>
            {
                Some(inner)
            }
            [_, _, inner] if is(Builtin::LiftD) || is(Builtin::DelayD) || is(Builtin::SigReply) => {
                Some(inner)
            }
            [_, _, _, _, comp] if is(Builtin::TranslateD) || is(Builtin::WidenIn) => Some(comp),
            _ => None,
        }
    }

    /// `f`, where `term` is `x => f x` with the result of the call moved
    /// between rows: what the compiler makes of a function `f` given where a
    /// wider row is expected. The move isn't shown, so without this `ran c`
    /// was shown as `ran (x => c x)`.
    fn moved_function(&self, term: &Term) -> Option<Term> {
        if self.show_hidden.get() || self.show_moves.get() {
            return None;
        }
        let Term::Lam(_, Icit::Explicit, body, _) = term.strip_loc() else {
            return None;
        };
        let mut body = &**body;
        let mut moved = false;
        while let (Term::Def(id), args) = explicit_spine(body)
            && let Some(inner) = self.moved_between_rows(*id, &args)
        {
            body = inner;
            moved = true;
        }
        match body.strip_loc() {
            Term::App(f, x, Icit::Explicit)
                if moved && matches!(x.strip_loc(), Term::Var(0)) && !f.mentions(0) =>
            {
                f.unshift(self.g).ok()
            }
            _ => None,
        }
    }

    /// The row a `translate` or `translateD` call, `term`, moves its
    /// computation to, as `{A, B}`: the two moves that stay round a
    /// computation that can't run yet, where a call moved to another order
    /// of its abilities and back prints as the call itself.
    fn moved_to(&self, names: &mut Vec<Name>, term: &Term, id: DefId) -> Option<String> {
        let registry = self.g.env.registry();
        let (_, args) = full_spine(term);
        if registry.is_def(Builtin::Translate, id) {
            // `[op1] [res1] [op2] [res2] [a] m comp`
            let (to, _) = args.get(2)?;
            self.row(names, to)
        } else if registry.is_def(Builtin::TranslateD, id) {
            // `[a] d from to m comp`
            let (to, _) = args.get(3)?;
            Some(self.print(names, to, Prec::Arrow))
        } else {
            None
        }
    }

    /// A handler unfolded to the fold it compiles to (`foldComp done call
    /// comp`), as `(handle comp with …)`: its clauses are the generated
    /// functions over operations in a row, which can't be shown as the
    /// clauses written. Arguments after the computation (a state handler's
    /// state) follow it.
    fn handler_run(
        &self,
        names: &mut Vec<Name>,
        id: DefId,
        args: &[&Term],
    ) -> Option<(String, Prec)> {
        let registry = self.g.env.registry();
        let fixed = if registry.is_def(Builtin::FoldComp, id) || registry.is_def(Builtin::FoldD, id)
        {
            3
        } else if registry.is_def(Builtin::FoldCompD, id) {
            5
        } else {
            return None;
        };
        if args.len() < fixed {
            return None;
        }
        let comp = self.print(names, args[fixed - 1], Prec::Arrow);
        let head = format!("(handle {comp} with …)");
        if args.len() == fixed {
            return Some((head, Prec::Atom));
        }
        let (text, _) = self.applied_to(names, head, &args[fixed..], &[]);
        Some((text, Prec::App))
    }

    /// A computation's own constructors, as the program that builds them:
    /// `Done x` is `x`; `Call op (r => rest)` is `let r := op; rest`, the
    /// operation performed and the rest run with its reply; and `Call op (r
    /// => Done r)` is the operation alone.
    fn performed(
        &self,
        names: &mut Vec<Name>,
        d: DataId,
        c: usize,
        fields: &[Rc<Term>],
    ) -> Option<(String, Prec)> {
        let registry = self.g.env.registry();
        if registry.ctor(Builtin::Done) == Some((d, c))
            && let [value] = fields
        {
            return Some(self.go(names, value));
        }
        if registry.ctor(Builtin::Call) != Some((d, c)) {
            return None;
        }
        let [op, rest] = fields else {
            return None;
        };
        self.then_rest(names, self.operation_performed(op), rest)
    }

    /// `let r := first; rest`, for the computation `first` followed by the
    /// function `r => rest` of its result, as direct style writes a
    /// computation that carries on; `first` alone where the function only
    /// returns the result; and `first.f a` where the compiler took `first`
    /// out of a call it was written in ([`Printer::nested_call`]).
    /// `None` if the function isn't a lambda.
    fn then_rest(
        &self,
        names: &mut Vec<Name>,
        first: &Term,
        rest: &Term,
    ) -> Option<(String, Prec)> {
        let Term::Lam(x, Icit::Explicit, body, _) = rest.strip_loc() else {
            return None;
        };
        if let Some(nested) = self.nested_call(x, first, body) {
            return Some(self.go(names, &nested));
        }
        let x = lambda_binder(x, names, body);
        names.push(x.clone());
        let body = self.print(names, body, Prec::Arrow);
        names.pop();
        // The rest only returns the result: `Done r`, shown `r`, however the
        // compiler wrapped it.
        if body == *x {
            return Some(self.go(names, first));
        }
        let first = self.let_value(names, first);
        Some((format!("let {x} := {first}; {body}"), Prec::Arrow))
    }

    /// `rest`, under the binder `x` of `first`'s result, with `first` back
    /// in the call it was written in: the compiler runs the argument of
    /// `(find key).map f` first, into a variable of its own making. `None`
    /// for a `let` the program wrote, and where that would say something
    /// else ([`Printer::starts_with_result`]).
    fn nested_call(&self, x: &Name, first: &Term, rest: &Term) -> Option<Term> {
        if self.show_hidden.get() || !x.starts_with('%') || !self.starts_with_result(rest) {
            return None;
        }
        rest.instantiate(self.g, first).ok()
    }

    /// Whether `rest`, under the binder of a computation's result, uses the
    /// result once, as the first argument of the call it starts with: `x.f
    /// a`, `x + 1`, `x.f.g`. The computation can then be shown in its place,
    /// as the program wrote it, and still runs first. Anywhere else it might
    /// not: put in a branch (`if c then x else 0`), it would read as run
    /// only there.
    fn starts_with_result(&self, rest: &Term) -> bool {
        let uses = rest.subterms().filter(|(t, binders)| match t {
            Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => i == binders,
            _ => false,
        });
        if uses.take(2).count() != 1 {
            return false;
        }
        let registry = self.g.env.registry();
        let mut at = rest;
        loop {
            let next = match bare(at) {
                Term::Var(i) => return *i == 0,
                Term::Ctor(_, _, fields) => fields.first().map(|f| &**f),
                Term::Proj(_, _, of) => Some(&**of),
                call @ Term::App(..) => match explicit_spine(call) {
                    (Term::Var(_) | Term::Ctor(..) | Term::Lam(..), args) => args.first().copied(),
                    (Term::Def(id), args) => {
                        if registry.is_def(Builtin::DoneIn, *id)
                            || registry.is_def(Builtin::DoneD, *id)
                        {
                            args.last().copied()
                        } else if self.g.def(*id).name().contains(".%match") {
                            // Its arguments aren't all shown.
                            None
                        } else {
                            (self.moved_between_rows(*id, &args)).or(args.first().copied())
                        }
                    }
                    _ => None,
                },
                _ => None,
            };
            let Some(next) = next else {
                return false;
            };
            at = next;
        }
    }

    /// The value of a `let` as shown. One that is itself a `let` gets
    /// brackets: bare, it would take the outer `let`'s body for its own.
    fn let_value(&self, names: &mut Vec<Name>, value: &Term) -> String {
        match self.print(names, value, Prec::Arrow) {
            inner if inner.starts_with("let ") => format!("({inner})"),
            value => value,
        }
    }

    /// The operation `op` of a `Call`, without its place in the row: the
    /// `L`s and `R`s of `Plus` around it, and the compiler's `sigInject`.
    fn operation_performed<'t>(&self, op: &'t Term) -> &'t Term {
        let mut op = op.strip_loc();
        loop {
            match op {
                Term::Ctor(d, _, fields) if is(self.g, Builtin::Plus, *d) && fields.len() == 1 => {
                    op = fields[0].strip_loc();
                }
                Term::App(..) => {
                    let (head, args) = explicit_spine(op);
                    match (head, &args[..]) {
                        (Term::Def(id), [_, inner])
                            if self.g.env.registry().is_def(Builtin::SigInject, *id) =>
                        {
                            op = inner.strip_loc();
                        }
                        _ => return op,
                    }
                }
                _ => return op,
            }
        }
    }

    /// A call of an update's helper (`Shown::update_shown`), as the update:
    /// `{ x | f = s, g = t }`.
    fn update(&self, names: &mut Vec<Name>, term: &Term) -> Option<String> {
        let (head, args) = term.spine();
        let Term::Def(id) = head else {
            return None;
        };
        let shown = self.g.shown.update_shown(*id)?;
        if args.len() != shown.params {
            return None;
        }
        // A term in the helper's parameters, with the call's arguments in
        // place of them.
        let depth = names.len();
        let filled = |template: &Term| -> Option<Term> {
            let mut term = template.shift(self.g, depth, shown.params).ok()?;
            for (inner, arg) in args.iter().enumerate().rev() {
                term = term
                    .instantiate(self.g, &arg.shift(self.g, inner, 0).ok()?)
                    .ok()?;
            }
            Some(term)
        };
        let base = filled(&shown.base)?;
        let mut fields = Vec::new();
        for (field, value) in &shown.fields {
            fields.push((field.to_string(), filled(value)?));
        }
        let base = self.print(names, &base, Prec::Arrow);
        let fields: Vec<String> = fields
            .iter()
            .map(|(field, value)| format!("{field} = {}", self.print(names, value, Prec::Arrow)))
            .collect();
        Some(format!("{{ {base} | {} }}", fields.join(", ")))
    }

    /// A value of record `d` whose fields `args` are, except some, those
    /// fields of one record `x`, as the update that makes it:
    /// `{ x | f = s }`. An update of a record elaborates to exactly this, and
    /// a literal written so can't be told from it once evaluated. The `x`
    /// most fields are taken from is the one shown; `None` unless at least
    /// one field is taken from it and at least one isn't.
    fn record_update(&self, names: &mut Vec<Name>, d: DataId, args: &[Rc<Term>]) -> Option<String> {
        let fields = &self.g.data(d).ctors[0].fields;
        if fields.len() != args.len() {
            return None;
        }
        // For each field, the record it's taken from, if it's `x.f` for its
        // own `f`, printed to compare.
        let taken_from: Vec<Option<String>> = fields
            .iter()
            .zip(args)
            .enumerate()
            .map(|(index, ((field, _), arg))| {
                // After record eta a field of an unknown record is a `Proj`.
                if let Term::Proj(e, i, record) = arg.strip_loc() {
                    return (*e == d && *i == index)
                        .then(|| self.print(names, record, Prec::Arrow));
                }
                let (head, explicit) = explicit_spine(arg);
                let Term::Def(id) = head else {
                    return None;
                };
                let [record] = &explicit[..] else {
                    return None;
                };
                (self.projection_of(*id) == Some((d, field.to_string())))
                    .then(|| self.print(names, record, Prec::Arrow))
            })
            .collect();
        let base = taken_from
            .iter()
            .flatten()
            .max_by_key(|candidate| {
                taken_from
                    .iter()
                    .filter(|other| other.as_ref() == Some(*candidate))
                    .count()
            })?
            .clone();
        let replaced: Vec<String> = fields
            .iter()
            .zip(args)
            .zip(&taken_from)
            .filter(|(_, from)| from.as_ref() != Some(&base))
            .map(|(((field, _), arg), _)| {
                format!("{field} = {}", self.print(names, arg, Prec::Arrow))
            })
            .collect();
        if replaced.is_empty() {
            return None;
        }
        Some(format!("{{ {base} | {} }}", replaced.join(", ")))
    }

    /// The record type and field of a projection `R.f`, if `id` is one of a
    /// record's.
    fn projection_of(&self, id: DefId) -> Option<(DataId, String)> {
        let field = self.projection_field(id)?;
        let mut ty = self.g.def(id).ty.strip_loc();
        while let Term::Pi(_, Icit::Implicit, _, b, _) = ty {
            ty = b.strip_loc();
        }
        match ty {
            Term::Pi(_, Icit::Explicit, dom, _, _) => match dom.strip_loc() {
                Term::Data(d, _) if self.g.data(*d).record => Some((*d, field)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The field name of a projection `R.f`, if `id` is one: a record's
    /// generated projection, a data type's generated accessor for a shared
    /// field (docs/proposals/variant-fields.md §9.3), such as the prelude's
    /// `Pair.fst` or `Pair.snd`.
    fn projection_field(&self, id: DefId) -> Option<String> {
        match self.g.env.registry().def_builtin(id) {
            Some(Builtin::Fst) => return Some("fst".into()),
            Some(Builtin::Snd) => return Some("snd".into()),
            _ => {}
        }
        let def = self.g.def(id);
        let name = def.name.to_string();
        let (owner, field) = name.rsplit_once('.')?;
        // A projection takes the record as its only explicit argument.
        let mut ty = def.ty.strip_loc();
        while let Term::Pi(_, Icit::Implicit, _, b, _) = ty {
            ty = b.strip_loc();
        }
        let Term::Pi(_, Icit::Explicit, dom, _, _) = ty else {
            return None;
        };
        let Term::Data(ix, _) = dom.strip_loc() else {
            return None;
        };
        // The owner is the argument's type, not the first type of that name:
        // a library type of the same name may be loaded too. An accessor is
        // declared at its type's declaration.
        let data = self.g.data(*ix);
        if &*data.name != owner || !(data.record || data.span == def.span) {
            return None;
        }
        let is_field = !data.ctors.is_empty()
            && data
                .ctors
                .iter()
                .all(|c| c.fields.iter().any(|(f, _)| &**f == field));
        is_field.then(|| field.to_string())
    }

    /// `if p then a else b`, or `if h: p then a else b` where a branch uses
    /// the proof, for `Decidable.elim [p] [r] d (h => a) (h => b)` and for
    /// the call of its helper it computes to (`Decidable.elim.%match1 p r d
    /// (h => a) (h => b) t e`), whose test the decision `d` holds.
    fn decided_if(&self, names: &mut Vec<Name>, term: &Term, id: DefId) -> Option<(String, Prec)> {
        let (_, args) = full_spine(term);
        if !self.is_whole_elim(id, args.len()) {
            return None;
        }
        let (prop, then, otherwise) = (args[0].0, args[3].0, args[4].0);
        let (Term::Lam(x, _, yes, _), Term::Lam(y, _, no, _)) =
            (then.strip_loc(), otherwise.strip_loc())
        else {
            return None;
        };
        // A test already `True` or `False` (a `rewrite` or a `match` put it
        // there) leaves one branch, which is what the call computes to. The
        // proof it is given is one the compiler made from the decision's,
        // left out as `…`: every proof of the proposition is equal to it.
        let decided = match args.get(5) {
            Some((test, _)) => Some(*test),
            None => match args[2].0.strip_loc() {
                Term::Ctor(_, 0, fields) => fields.first().map(|f| &**f),
                _ => None,
            },
        };
        if let Some(test) = decided {
            let taken = if self.is_ctor(test, Builtin::True) {
                Some(yes)
            } else if self.is_ctor(test, Builtin::False) {
                Some(no)
            } else {
                None
            };
            if let Some(body) = taken {
                names.push("…".into());
                let shown = self.go(names, body);
                names.pop();
                return Some(shown);
            }
        }
        let used = yes.mentions(0) || no.mentions(0);
        let name = if yes.mentions(0) || !no.mentions(0) {
            x
        } else {
            y
        };
        let mut branch = |body: &Term| {
            names.push(name.clone());
            let text = if matches!(body.strip_loc(), Term::Lam(..)) {
                self.print(names, body, Prec::Or)
            } else {
                self.print(names, body, Prec::Arrow)
            };
            names.pop();
            text
        };
        let (yes, no) = (branch(yes), branch(no));
        let prop = self.print(names, prop, Prec::Arrow);
        let binder = if used {
            format!("{name}: ")
        } else {
            String::new()
        };
        Some((
            format!("if {binder}{prop} then {yes} else {no}"),
            Prec::Arrow,
        ))
    }

    /// [`made_decision_proof`], unless the hidden arguments are asked for.
    fn is_made_proof(&self, term: &Term) -> bool {
        !self.show_hidden.get() && made_decision_proof(self.g, term)
    }

    /// The body of `t`, if it's a lambda whose body doesn't use its parameter:
    /// one of the branches of `if c then a else b`.
    fn unused_branch(&self, names: &mut Vec<Name>, t: &Term) -> Option<String> {
        let Term::Lam(x, _, body, _) = t.strip_loc() else {
            return None;
        };
        if body.mentions(0) {
            return None;
        }
        names.push(x.clone());
        // A lambda as a branch keeps its brackets, so that it visibly ends
        // before `else`.
        let text = if matches!(body.strip_loc(), Term::Lam(..)) {
            self.print(names, body, Prec::Or)
        } else {
            self.print(names, body, Prec::Arrow)
        };
        names.pop();
        Some(text)
    }

    fn tuple(&self, names: &mut Vec<Name>, items: &[&Term]) -> String {
        let items: Vec<String> = items
            .iter()
            .map(|t| self.print_part(names, t, Prec::Arrow))
            .collect();
        format!("({})", items.join(", "))
    }

    /// A saturated call of `Ns.f` whose first explicit parameter has the
    /// type `Ns`, as the dot call that elaborates to it: `coupon.apply
    /// total`. Not for a partial call (`Coupon.apply coupon` stays a call,
    /// as the dot form would read as a different function), nor in ASCII
    /// text, nor when the receiver can't be written before a dot (an
    /// anonymous `x✝`, a number, an elided part, or a bare global name,
    /// which would read as a path).
    fn dot_call(&self, names: &mut Vec<Name>, id: DefId, args: &[&Term]) -> Dot {
        if self.ascii.get() || self.calls.get() {
            return Dot::No;
        }
        let def = self.g.def(id);
        let Some((namespace, last)) = def.path.rsplit_once('.') else {
            return Dot::No;
        };
        if !last.starts_with(|c: char| c.is_alphabetic() || c == '_')
            || !last
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
        {
            return Dot::No;
        }
        let mut parameters = 0;
        let mut first = None;
        let mut ty = def.ty.strip_loc();
        while let Term::Pi(_, icit, domain, codomain, _) = ty {
            if *icit == Icit::Explicit {
                parameters += 1;
                first.get_or_insert(domain.strip_loc());
            }
            ty = codomain.strip_loc();
        }
        let Some(Term::Data(d, _)) = first else {
            return Dot::No;
        };
        if args.len() < parameters || &*self.g.data(*d).path != namespace {
            return Dot::No;
        }
        let Some((receiver, rest)) = args.split_first() else {
            return Dot::No;
        };
        // A `Vec` or `NonEmptyList` in brackets before a dot reads back as a
        // `List`; as an argument, the parameter's type fixes it. Nothing
        // fixes the type of a receiver.
        if self.typed_brackets(receiver).is_some() {
            return Dot::Declined(self.print_as(names, receiver, Prec::Atom, Expect::Known));
        }
        let text = self.print_as(names, receiver, Prec::Atom, Expect::Unknown);
        // A number reads better as an argument, `Nat.pow 10 k`, than as
        // `(10).pow k`; an elided receiver is no receiver to read.
        if text.contains('✝') || text == "…" || text.starts_with(|c: char| c.is_ascii_digit()) {
            return Dot::Declined(text);
        }
        // `Tip.size` and `Main.shopping.total` read as name paths, and
        // `(Tip).size` looks odd, so a bare global stays a plain call.
        if matches!(
            receiver.strip_loc(),
            Term::Def(_) | Term::Data(..) | Term::Ctor(..)
        ) && !text.contains([' ', '(', '[', '{'])
        {
            return Dot::Declined(text);
        }
        Dot::Call(self.applied(names, format!("{text}.{last}"), rest.iter().copied()))
    }

    /// An application with every argument, those the compiler fills in
    /// (implicit and `auto`) in brackets.
    fn applied_with_hidden(&self, names: &mut Vec<Name>, term: &Term) -> (String, Prec) {
        let mut args = Vec::new();
        let mut head = term.strip_loc();
        while let Term::App(f, a, icit) = head {
            args.push((a.as_ref(), *icit));
            head = f.strip_loc();
        }
        args.reverse();
        let mut text = self.print(names, head, Prec::App);
        for (arg, icit) in args {
            text.push(' ');
            if icit == Icit::Explicit {
                text.push_str(&self.print(names, arg, Prec::Atom));
            } else {
                text.push('[');
                text.push_str(&self.print(names, arg, Prec::Arrow));
                text.push(']');
            }
        }
        (text, Prec::App)
    }

    /// [`Printer::applied`] for `args` passed to the explicit parameters
    /// `params` describes ([`Printer::params`]).
    fn applied_to(
        &self,
        names: &mut Vec<Name>,
        head: String,
        args: &[&Term],
        params: &[Param],
    ) -> (String, Prec) {
        let mut text = head;
        for (i, arg) in args.iter().enumerate() {
            text.push(' ');
            text.push_str(&match params.get(i) {
                Some(Param::Brackets) => self.print_as(names, arg, Prec::Atom, Expect::Known),
                // The section is in brackets of its own.
                Some(Param::Field(ty)) => {
                    let section = self.print(names, arg, Prec::Atom);
                    let ty = self.print(names, ty, Prec::Arrow);
                    format!("({}: {ty})", section.trim_matches(['(', ')']))
                }
                Some(Param::Open) | None => self.print_as(names, arg, Prec::Atom, Expect::Unknown),
            });
        }
        (
            text,
            if args.is_empty() {
                Prec::Atom
            } else {
                Prec::App
            },
        )
    }

    /// What each explicit parameter of the definition `head` says of the
    /// argument `term`, a call of it with the explicit arguments `args`,
    /// passes. Empty for any other head.
    fn params(&self, head: &Term, term: &Term, args: &[&Term]) -> Vec<Param> {
        let Term::Def(id) = head.strip_loc() else {
            return Vec::new();
        };
        let mut params = Vec::new();
        let mut ty = self.g.def(*id).ty.strip_loc();
        while let Term::Pi(_, icit, domain, codomain, _) = ty {
            if *icit == Icit::Explicit {
                params.push(match domain.strip_loc() {
                    Term::Data(d, _)
                        if is_loaded(self.g, Builtin::Vec, *d)
                            || is_loaded(self.g, Builtin::NonEmptyList, *d) =>
                    {
                        Param::Brackets
                    }
                    _ => Param::Open,
                });
            }
            ty = codomain.strip_loc();
        }
        for (i, arg) in args.iter().enumerate().take(params.len()) {
            if field_section(self.g, arg).is_some()
                && let Some(ty) = self.field_type(*id, term, i)
            {
                params[i] = Param::Field(ty);
            }
        }
        params
    }

    /// The type of the field that `term`, a call of `id`, passes for explicit
    /// parameter `at`, if no argument before it says of which record type it
    /// is: `.id` alone may then be a function when read back, or nothing. A
    /// call shown with a dot, `(Sql.is 3).on .id`, isn't asked: what it is in
    /// nearly always says which record type.
    fn field_type(&self, id: DefId, term: &Term, at: usize) -> Option<Term> {
        let (_, args) = full_spine(term.strip_loc());
        let mut before: Vec<(Icit, &Term)> = Vec::new();
        let mut ty = self.g.def(id).ty.strip_loc();
        let mut explicit = 0;
        while let Term::Pi(_, icit, domain, codomain, _) = ty {
            if *icit == Icit::Explicit && explicit == at {
                let Term::Data(field, of) = domain.strip_loc() else {
                    return None;
                };
                // The parameter that a part of the type is.
                let param = |t: &Term| match t.strip_loc() {
                    Term::Var(i) => before.len().checked_sub(i + 1),
                    _ => None,
                };
                let [row, value] = &of[..] else { return None };
                let (row, value) = (param(row)?, param(value)?);
                let said = before[row].0 == Icit::Explicit
                    || (before.iter().enumerate().skip(row + 1))
                        .any(|(i, (icit, ty))| *icit == Icit::Explicit && ty.mentions(i - row - 1));
                let given = |i: usize| args.get(i).map(|(arg, _)| Rc::new((*arg).clone()));
                return match said {
                    true => None,
                    false => Some(Term::Data(*field, vec![given(row)?, given(value)?])),
                };
            }
            explicit += usize::from(*icit == Icit::Explicit);
            before.push((*icit, domain));
            ty = codomain.strip_loc();
        }
        None
    }

    /// A `J` the compiler built ([`Term::transport`]) as what it
    /// transports, `h transported along e`: the reader wrote `h`, never the
    /// `J`. The motive is left out; where two such terms differ only in
    /// it, the hidden form shows them in full.
    fn transported(&self, names: &mut Vec<Name>, base: &Term, proof: &Term) -> (String, Prec) {
        let base = self.print(names, base, Prec::App);
        let proof = self.print(names, proof, Prec::Atom);
        (format!("{base} transported along {proof}"), Prec::Arrow)
    }

    /// A compiler-made `J` whose base is the identity, applied: a term
    /// carried backwards along an equation (the motive `T y → T lhs`), as
    /// [`Printer::transported`] shows that term.
    fn transported_argument(&self, names: &mut Vec<Name>, term: &Term) -> Option<(String, Prec)> {
        let (head, args) = term.spine();
        let Term::J(motive, base, proof, _) = head else {
            return None;
        };
        let Term::Lam(_, _, body, _) = base.strip_loc() else {
            return None;
        };
        if !Term::is_transport_motive(motive) || !matches!(body.strip_loc(), Term::Var(0)) {
            return None;
        }
        let (first, rest) = args.split_first()?;
        let (text, prec) = self.transported(names, first, proof);
        if rest.is_empty() {
            return Some((text, prec));
        }
        Some(self.applied(names, format!("({text})"), rest.iter().copied()))
    }

    fn applied<'t>(
        &self,
        names: &mut Vec<Name>,
        head: String,
        args: impl Iterator<Item = &'t Term>,
    ) -> (String, Prec) {
        let mut text = head;
        let mut any = false;
        for arg in args {
            text.push(' ');
            text.push_str(&self.print(names, arg, Prec::Atom));
            any = true;
        }
        (text, if any { Prec::App } else { Prec::Atom })
    }
}

/// Whether `text` is one bracketed whole, `{ … }`, `( … )` or `[ … ]`: its
/// first bracket closes at its end.
fn bracketed(text: &str) -> bool {
    if !text.starts_with(['{', '(', '[']) {
        return false;
    }
    let mut depth = 0usize;
    for (i, c) in text.char_indices() {
        match c {
            '{' | '(' | '[' => depth += 1,
            '}' | ')' | ']' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return i + c.len_utf8() == text.len();
                }
            }
            _ => {}
        }
    }
    false
}

/// Whether `x` names a `let` a record update binds: its record (`%record`,
/// `%base`) or a field's new value (`%new%f`).
fn is_update_let(x: &str) -> bool {
    x == "%record" || x == "%base" || x.starts_with("%new%")
}

/// The hidden parameter of an operator section, `(== id)`.
const SECTION: &str = "%section";

/// The hidden parameters of a bare operator, `(&&)`.
const LEFT: &str = "%left";
const RIGHT: &str = "%right";

/// A variable `x` as shown: a name the compiler made (starting with `%`)
/// gets a readable one that `names` doesn't use, from the letters after its
/// `%` (`%cond` is `cond`), or `x` if there are none (`%3`). A section's
/// hidden parameters are `x` and `y`.
fn readable(x: &Name, names: &[Name]) -> Name {
    let Some(rest) = x.strip_prefix('%') else {
        return x.clone();
    };
    if let Some(shown) = repeat_readable(rest) {
        return shown.into();
    }
    let letters = &rest[..rest
        .find(|c: char| !c.is_ascii_alphabetic())
        .unwrap_or(rest.len())];
    let base = match &**x {
        SECTION | LEFT => "x",
        RIGHT => "y",
        _ if letters.starts_with(|c: char| c.is_ascii_lowercase()) => letters,
        _ => "x",
    };
    (0..)
        .map(|k| {
            if k == 0 {
                base.to_string()
            } else {
                format!("{base}{k}")
            }
        })
        .find(|candidate| !names.iter().any(|n| **n == **candidate))
        .expect("some name is free")
        .into()
}

/// A repeated pattern name's hidden binder, `%repeat<k>.<x>` (without its
/// `%`), as goals show it: `x✝` for the second occurrence, `x✝¹` for the
/// third (docs/proposals/equality-patterns.md §2.6).
pub fn repeat_readable(rest: &str) -> Option<String> {
    let (k, x) = rest.strip_prefix("repeat")?.split_once('.')?;
    let k: usize = k.parse().ok()?;
    const DIGITS: [char; 10] = ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'];
    let mark: String = match k {
        0 | 1 => String::new(),
        k => (k - 1)
            .to_string()
            .chars()
            .map(|d| DIGITS[d.to_digit(10).unwrap_or(0) as usize])
            .collect(),
    };
    Some(format!("{x}✝{mark}"))
}

/// A binder `x` over `body` as shown, where `names` are the variables in
/// scope: [`readable`], numbered (`y1`) if that name is one of `names` that
/// `body` mentions, which the binder would otherwise capture: `y => y = x`
/// with `x` called `y` is shown `y1 => y1 = y`, not `y => y = y`.
fn binder(x: &Name, names: &[Name], body: &Term) -> Name {
    let x = readable(x, names);
    // Whether `body`, under the binder, mentions a variable of `names`
    // called `candidate`.
    // One walk of `body` for all the variables called `candidate`, not one
    // per variable: a chain of arrows names every binder alike, and a walk
    // each would make printing it cubic (SW-4969).
    let captures = |candidate: &str| {
        names.iter().any(|n| **n == *candidate)
            && body.subterms().any(|(t, binders)| match t {
                Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => {
                    i.checked_sub(binders + 1).is_some_and(|j| {
                        names
                            .len()
                            .checked_sub(j + 1)
                            .is_some_and(|at| *names[at] == *candidate)
                    })
                }
                _ => false,
            })
    };
    if !captures(&x) {
        return x;
    }
    let base = x.trim_end_matches(|c: char| c.is_ascii_digit());
    let base = if base.is_empty() { "x" } else { base };
    (1..)
        .map(|k| format!("{base}{k}"))
        .find(|candidate| !names.iter().any(|n| **n == **candidate))
        .expect("some name is free")
        .into()
}

/// A lambda's binder `x` over `body` as shown: [`binder`], except for the two
/// names that would say something false. A pattern's hidden parameter
/// (`() => e`, `(_, _) => e`) that `body` never mentions is `_`, since the
/// term doesn't record which pattern was written and every one of them
/// ignores the argument; and a parameter written `_` that `body` does
/// mention (the compiler passes it on where it wraps a function) gets a
/// name, since `_` can't be mentioned.
fn lambda_binder(x: &Name, names: &[Name], body: &Term) -> Name {
    if x.starts_with("%arg") && !body.mentions(0) {
        return "_".into();
    }
    if **x == *"_" && body.mentions(0) {
        return binder(&"%x".into(), names, body);
    }
    binder(x, names, body)
}

/// Two corresponding calls around the place being compared, with the names
/// in scope there.
#[derive(Clone)]
struct CallPair {
    left: Term,
    right: Term,
    names: Vec<Name>,
    /// Whether these are the whole terms compared, under their binders.
    outermost: bool,
}

/// Where [`first_mismatch`] is: the names in scope, the calls around it
/// (outermost first), and how many layers in it is, not counting binders.
struct Path {
    names: Vec<Name>,
    calls: Vec<CallPair>,
    depth: usize,
    /// Whether an unknown is taken to be the same as whatever is opposite it.
    unknowns_fit: bool,
    /// Whether moves of computations are looked through, so that what differs
    /// inside them comes before how they were moved.
    through_moves: bool,
    /// Whether parts that differ only as written, and compute to the same, are
    /// passed over.
    unequal: bool,
    /// How many more layers are compared.
    layers: usize,
}

impl Path {
    fn new(names: &[Name]) -> Path {
        Path {
            names: names.to_vec(),
            calls: Vec::new(),
            depth: 0,
            unknowns_fit: false,
            through_moves: false,
            unequal: false,
            layers: usize::MAX,
        }
    }
}

/// Two corresponding parts that differ at their outermost layer.
struct Mismatch {
    left: Term,
    right: Term,
    names: Vec<Name>,
    calls: Vec<CallPair>,
    /// Whether these are the whole terms compared, under their binders.
    outermost: bool,
}

impl Mismatch {
    /// The calls around the place, outermost first, and then the place.
    fn pairs(self) -> impl DoubleEndedIterator<Item = CallPair> {
        let last = CallPair {
            left: self.left,
            right: self.right,
            names: self.names,
            outermost: self.outermost,
        };
        self.calls.into_iter().chain([last])
    }
}

/// Whether `a` and `b`, read back in a context of `level` variables, compute to
/// the same, as far as a small budget of its own tells.
fn compute_alike(g: &Ev, level: usize, a: &Term, b: &Term) -> bool {
    let limits = crate::budget::Limits {
        work: 20_000,
        size: 20_000,
        ..crate::budget::Limits::default()
    };
    g.machine.budget.aside(limits, || {
        let env: Vec<Value> = (0..level).map(Value::var).collect();
        let read = |t: &Term| crate::value::eval(g, &env, t);
        match (read(a), read(b)) {
            (Ok(a), Ok(b)) => crate::value::conv(g, level, &a, &b).unwrap_or(false),
            _ => false,
        }
    })
}

/// Too deeply nested to compare with the stack left, or too large.
struct TooDeep;

type Compared = std::result::Result<Option<Mismatch>, TooDeep>;

/// `term` without the source locations and type annotations around it.
fn bare(term: &Term) -> &Term {
    let mut term = term;
    while let Term::Loc(_, t) | Term::Ann(t, _) = term {
        term = t;
    }
    term
}

/// Whether `a` and `b` are the same `Nat.leq` comparison except that one
/// compares the successor of the other's left operand: `x < y` against
/// `x <= y`, whose terms are `Nat.leq (Succ x) y` and `Nat.leq x y`. The
/// printed comparisons hide the `Succ`, so a difference inside it would
/// point at a subterm the reader can't see; the caller reports the whole
/// comparisons instead. A small left operand reads well either way, so it
/// keeps the existing operation around it.
fn leq_succ_pair(g: &Ev, a: &Term, b: &Term) -> bool {
    let (ah, aa) = explicit_spine(a);
    let (bh, ba) = explicit_spine(b);
    let (Term::Def(x), Term::Def(y)) = (ah, bh) else {
        return false;
    };
    let registry = &g.env.registry();
    if !(registry.is_def(Builtin::Leq, *x) && registry.is_def(Builtin::Leq, *y)) {
        return false;
    }
    let ([al, ar], [bl, br]) = (&aa[..], &ba[..]) else {
        return false;
    };
    if !same_term(ar, br) {
        return false;
    }
    let succ_of = |succ: &Term, plain: &Term| match bare(succ) {
        Term::Ctor(d, 1, fields)
            if is(g, Builtin::Nat, *d) && fields.len() == 1 && !is_small(plain) =>
        {
            same_term(&fields[0], plain)
        }
        _ => false,
    };
    succ_of(al, bl) || succ_of(bl, al)
}

/// The first place, in printing order, where `a` and `b` differ; with
/// `explicit_only`, implicit and `auto` arguments aren't compared. A number
/// and the `Succ` it stands for are alike.
fn first_mismatch(g: &Ev, a: &Term, b: &Term, explicit_only: bool, path: &mut Path) -> Compared {
    path.depth += 1;
    let found = mismatch_within(g, a, b, explicit_only, path);
    path.depth -= 1;
    found
}

/// [`first_mismatch`], one layer in.
fn mismatch_within(g: &Ev, a: &Term, b: &Term, explicit_only: bool, path: &mut Path) -> Compared {
    if g.machine.budget.stack_exhausted() {
        return Err(TooDeep);
    }
    path.layers = path.layers.checked_sub(1).ok_or(TooDeep)?;
    let (a, b) = (bare(a), bare(b));
    let unknown = |t: &Term| matches!(bare(full_spine(t).0), Term::Meta(_));
    if path.unknowns_fit && (unknown(a) || unknown(b)) {
        return Ok(None);
    }
    let here = |path: &mut Path| {
        if path.unequal {
            path.layers = path.layers.saturating_sub(COMPARED / 100);
            if compute_alike(g, path.names.len(), a, b) {
                return Ok(None);
            }
        }
        Ok(Some(Mismatch {
            left: a.clone(),
            right: b.clone(),
            names: path.names.clone(),
            calls: path.calls.clone(),
            outermost: path.depth == 1,
        }))
    };
    if path.through_moves {
        let ((x, left), (y, right)) = (moves(g, a), moves(g, b));
        if !left.is_empty() || !right.is_empty() {
            if let Some(found) = first_mismatch(g, x, y, explicit_only, path)? {
                return Ok(Some(found));
            }
            let alike = left.len() == right.len()
                && (left.iter().zip(&right)).all(|((_, to), (_, other))| same_term(to, other));
            return if alike { Ok(None) } else { here(path) };
        }
    }
    // Each pair in turn, stopping at the first that differs.
    let pairs = |path: &mut Path, pairs: &mut dyn Iterator<Item = (&Term, &Term)>| -> Compared {
        for (x, y) in pairs {
            if let Some(found) = first_mismatch(g, x, y, explicit_only, path)? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    };
    // A body under binders, at the same layer: `x => f x` against `x => g x`
    // differ at their outermost layer, which any printing shows.
    let under = |path: &mut Path, binders: &[Name], x: &Term, y: &Term| -> Compared {
        path.names.extend(binders.iter().cloned());
        path.depth -= 1;
        let found = first_mismatch(g, x, y, explicit_only, path);
        path.depth += 1;
        path.names.truncate(path.names.len() - binders.len());
        found
    };
    let same = match (a, b) {
        (Term::Var(i), Term::Var(j)) => i == j,
        (Term::Def(x), Term::Def(y)) => x == y,
        (Term::Sort(s), Term::Sort(t)) => s == t,
        (Term::Meta(m), Term::Meta(n)) => m == n,
        (Term::Nat(m), Term::Nat(n)) => m == n,
        (Term::Chars(x), Term::Chars(y)) => x.as_slice() == y.as_slice(),
        (Term::Refl, Term::Refl) => true,
        (Term::Nat(n), Term::Ctor(d, c, fields)) | (Term::Ctor(d, c, fields), Term::Nat(n)) => {
            let ctor = Some((*d, *c));
            let registry = &g.env.registry();
            if n.bits() == 0 {
                ctor == registry.loaded_ctor(Builtin::Zero)
            } else if ctor == registry.loaded_ctor(Builtin::Succ)
                && let [field] = &fields[..]
            {
                let pred = Term::Nat(Rc::new(n.as_ref() - 1u32));
                return if matches!(a, Term::Nat(_)) {
                    first_mismatch(g, &pred, field, explicit_only, path)
                } else {
                    first_mismatch(g, field, &pred, explicit_only, path)
                };
            } else {
                false
            }
        }
        (Term::Data(d, xs), Term::Data(e, ys)) if d == e && xs.len() == ys.len() => {
            let args = xs.iter().zip(ys);
            return pairs(path, &mut args.map(|(x, y)| (&**x, &**y)));
        }
        (Term::Ctor(d, c, xs), Term::Ctor(e, k, ys))
            if d == e && c == k && xs.len() == ys.len() =>
        {
            let fields = xs.iter().zip(ys);
            return pairs(path, &mut fields.map(|(x, y)| (&**x, &**y)));
        }
        (Term::App(..), Term::App(..)) => {
            // `<` against `<=` differs in a `Succ` the printed comparison
            // hides: report the whole comparisons, not that subterm.
            if leq_succ_pair(g, a, b) {
                return here(path);
            }
            let ((f, xs), (h, ys)) = (full_spine(a), full_spine(b));
            let shape = xs.len() == ys.len() && xs.iter().zip(&ys).all(|(x, y)| x.1 == y.1);
            if !shape || first_mismatch(g, f, h, explicit_only, path)?.is_some() {
                return here(path);
            }
            path.calls.push(CallPair {
                left: a.clone(),
                right: b.clone(),
                names: path.names.clone(),
                outermost: path.depth == 1,
            });
            let found = pairs(
                path,
                &mut xs
                    .iter()
                    .zip(&ys)
                    .enumerate()
                    .filter(|(_, (x, _))| !(explicit_only && x.1.is_implicit()))
                    .map(|(_, (x, y))| (x.0, y.0)),
            );
            path.calls.pop();
            return found;
        }
        (Term::Lam(x, i, body, _), Term::Lam(_, j, other, _)) if i == j => {
            return under(path, std::slice::from_ref(x), body, other);
        }
        // `x => f x` is `f`.
        (Term::Lam(x, i, body, _), other) | (other, Term::Lam(x, i, body, _)) => {
            let Ok(function) = other.shift(g, 1, 0) else {
                return here(path);
            };
            let applied = Term::app_icit(function, Term::Var(0), *i);
            under(path, std::slice::from_ref(x), body, &applied)?.is_none()
        }
        (Term::Pi(x, i, s, t, _), Term::Pi(_, j, u, v, _)) if i == j => {
            if let Some(found) = first_mismatch(g, s, u, explicit_only, path)? {
                return Ok(Some(found));
            }
            return under(path, std::slice::from_ref(x), t, v);
        }
        (Term::Let(x, _, v, body, _, _), Term::Let(_, _, w, other, _, _)) => {
            if let Some(found) = first_mismatch(g, v, w, explicit_only, path)? {
                return Ok(Some(found));
            }
            return under(path, std::slice::from_ref(x), body, other);
        }
        (Term::Eq(_, x, y), Term::Eq(_, u, v)) => {
            return pairs(path, &mut [(&**x, &**u), (&**y, &**v)].into_iter());
        }
        (Term::J(m, x, p, _), Term::J(n, y, q, _)) => {
            return pairs(
                path,
                &mut [(&**m, &**n), (&**x, &**y), (&**p, &**q)].into_iter(),
            );
        }
        (Term::Proj(d1, i1, x), Term::Proj(d2, i2, y)) if d1 == d2 && i1 == i2 => {
            return pairs(path, &mut [(&**x, &**y)].into_iter());
        }
        (Term::Quot(f, xs, _, _), Term::Quot(h, ys, _, _)) if f == h && xs.len() == ys.len() => {
            let skip = if explicit_only { f.implicit() } else { 0 };
            return pairs(
                path,
                &mut xs.iter().zip(ys).skip(skip).map(|(x, y)| (&**x, &**y)),
            );
        }
        (Term::Case(ix, d, xs), Term::Case(iy, e, ys))
            if ix == iy && d == e && xs.len() == ys.len() =>
        {
            for (x, y) in xs.iter().zip(ys.iter()) {
                match (&x.body, &y.body) {
                    (None, None) => {}
                    (Some(s), Some(t)) if x.names.len() == y.names.len() => {
                        if let Some(found) = under(path, &x.names, s, t)? {
                            return Ok(Some(found));
                        }
                    }
                    _ => return here(path),
                }
            }
            true
        }
        (Term::NumCase(ix, xs, s), Term::NumCase(iy, ys, t))
            if ix == iy
                && xs.len() == ys.len()
                && xs.iter().zip(ys.iter()).all(|(x, y)| x.value == y.value) =>
        {
            let arms = xs.iter().zip(ys.iter()).map(|(x, y)| (&*x.body, &*y.body));
            return pairs(path, &mut arms.chain([(&**s, &**t)]));
        }
        _ => false,
    };
    if same { Ok(None) } else { here(path) }
}

/// A variable, a definition's name, or a few constructors around those, such
/// as `2` or `True`.
fn is_small(term: &Term) -> bool {
    fn within(term: &Term, layers: usize) -> bool {
        match bare(term) {
            Term::Ctor(_, _, fields) => layers > 0 && fields.iter().all(|f| within(f, layers - 1)),
            term => is_atomic(term),
        }
    }
    within(term, 4)
}

fn is_atomic(term: &Term) -> bool {
    matches!(
        term,
        Term::Var(_) | Term::Def(_) | Term::Sort(_) | Term::Refl | Term::Nat(_)
    )
}

/// A lambda's parameter `x` as written: `x`, `[x: _]` or `[auto x: _]`.
fn lambda_param(x: &Name, icit: Icit) -> String {
    match icit {
        Icit::Explicit => x.to_string(),
        Icit::Implicit => format!("[{x}: _]"),
        Icit::Auto => format!("[auto {x}: _]"),
    }
}

/// Whether a call has an implicit or auto argument.
fn has_hidden_argument(term: &Term) -> bool {
    let mut head = term.strip_loc();
    while let Term::App(f, _, icit) = head {
        if *icit != Icit::Explicit {
            return true;
        }
        head = f.strip_loc();
    }
    false
}

/// Whether `term` is a proof read off a decision written out as a record,
/// `{ holds = …, sound = …, complete = … }.sound e`, by the field or by its
/// accessor. The compiler makes one where a `rewrite`, `match` or `cases`
/// replaces an `if`'s test; a program can write one too, and it is treated
/// alike. The printer shows it as `…` where it prints what a term computes
/// to, as a proof left out elsewhere is: which proof it is changes nothing
/// (docs/core.md, "Proof irrelevance").
pub fn made_decision_proof(g: &Ev, term: &Term) -> bool {
    let decidable = g.env.registry().data(Builtin::Decidable);
    let written_out =
        |t: &Term| matches!(t.strip_loc(), Term::Ctor(d, ..) if Some(*d) == decidable);
    let (head, args) = explicit_spine(term);
    match head {
        Term::Proj(d, 1 | 2, record) => {
            !args.is_empty() && Some(*d) == decidable && written_out(record)
        }
        Term::Def(id) => {
            args.len() >= 2
                && written_out(args[0])
                && matches!(
                    &*g.def(*id).path,
                    "Std.Decidable.sound" | "Std.Decidable.complete"
                )
        }
        _ => false,
    }
}

/// A call's head and all its arguments, each with how it's applied.
fn full_spine(term: &Term) -> (&Term, Vec<(&Term, Icit)>) {
    let mut args = Vec::new();
    let mut head = term.strip_loc();
    while let Term::App(f, a, icit) = head {
        args.push((a.as_ref(), *icit));
        head = f.strip_loc();
    }
    args.reverse();
    (head, args)
}

/// The helper `Decidable.elim` (`elim`) computes to: the head of its body.
fn elim_helper(g: &Ev, elim: DefId) -> Option<DefId> {
    let mut body = g.def(elim).body()?.strip_loc();
    while let Term::Lam(_, _, b, _) = body {
        body = b.strip_loc();
    }
    let mut head = body;
    while let Term::App(f, _, _) = head {
        head = f.strip_loc();
    }
    match head {
        Term::Def(id) => Some(*id),
        _ => None,
    }
}

fn explicit_spine(term: &Term) -> (&Term, Vec<&Term>) {
    let mut args = Vec::new();
    let mut head = term.strip_loc();
    while let Term::App(f, a, icit) = head {
        if *icit == Icit::Explicit {
            args.push(a.as_ref());
        }
        head = f.strip_loc();
    }
    args.reverse();
    (head, args)
}

/// Whether `d` is the prelude's `b`, which the printer shows specially. By
/// identity, so a user's own `List` prints as written.
fn is(g: &Ev, b: Builtin, d: DataId) -> bool {
    g.env.registry().is_data(b, d)
}

/// Whether `d` is the library built-in `b`, if its file is loaded.
fn is_loaded(g: &Ev, b: Builtin, d: DataId) -> bool {
    g.env.registry().loaded_data(b) == Some(d)
}

/// Whether two bases of [`Printer::nat_parts`] are the same: both absent (the
/// numbers are literals), or the same term.
fn same_base(a: Option<&Term>, b: Option<&Term>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => same_term(a, b),
        _ => false,
    }
}

/// `Succ (Succ Zero)` as `2`.
fn nat_literal(g: &Ev, term: &Term) -> Option<BigUint> {
    let mut n = 0u64;
    let mut term = term.strip_loc();
    loop {
        match term {
            Term::Nat(k) => return Some(&**k + n),
            Term::Ctor(d, 0, _) if is(g, Builtin::Nat, *d) => return Some(n.into()),
            Term::Ctor(d, 1, args) if is(g, Builtin::Nat, *d) && args.len() == 1 => {
                n += 1;
                term = args[0].strip_loc();
            }
            _ => return None,
        }
    }
}

/// `Succ (Succ n✝)` as `n✝` and 2: two or more `Succ`s on a variable the
/// source can't name, or on a call with one in it (`List.length tail✝`), so
/// the `Succ`s are the compiler's reading of a pattern (`_`, a number) and
/// `n✝ + 2`, which computes to them, is easier to read. On a variable with a
/// name they stay as the pattern that named it has them.
fn past_unnamed<'t>(g: &Ev, names: &[Name], term: &'t Term) -> Option<(&'t Term, usize)> {
    let mut k = 0;
    let mut term = term.strip_loc();
    while let Term::Ctor(d, 1, args) = term
        && is(g, Builtin::Nat, *d)
        && let [n] = &args[..]
    {
        k += 1;
        term = n.strip_loc();
    }
    if k < 2 || !matches!(term, Term::Var(_) | Term::App(..)) {
        return None;
    }
    let unnamed = |(t, binders): (&Term, usize)| match t {
        Term::Var(ix) => (ix.checked_sub(binders))
            .and_then(|ix| names.len().checked_sub(ix + 1))
            .is_some_and(|level| names[level].contains('✝')),
        _ => false,
    };
    term.subterms().any(unnamed).then_some((term, k))
}

/// Whether `term` is a closed `Rat`, which the printer shows as a value
/// (`0.75`) rather than as its record.
pub fn is_closed_rat(g: &Ev, term: &Term) -> bool {
    matches!(term.strip_loc(), Term::Ctor(d, 0, args) if closed_rat(g, *d, args).is_some())
}

/// The closed `Rat` that `d`'s constructor makes of `args`: whether it's
/// negative, its numerator's magnitude and its denominator. `None` for a
/// denominator of 0, which an impossible case can have: its record is shown,
/// since `1/0` would be read back as a division by zero, `Rat.zero`.
fn closed_rat(g: &Ev, d: DataId, args: &[Rc<Term>]) -> Option<(bool, BigUint, BigUint)> {
    if !is_loaded(g, Builtin::Rat, d) || args.len() != 4 {
        return None;
    }
    let (negative, num) = int_literal(g, &args[0])?;
    let den = nat_literal(g, &args[1])?;
    (den != BigUint::from(0u32)).then_some((negative, num, den))
}

/// The text of the rational `±num/den` (`den` positive, in lowest terms), the
/// same as std's `Rat.toText` (D4005): a whole number as itself (`5`), one
/// whose decimal form ends in that decimal, in full (`0.75`, `-0.5`), any
/// other as `1/3`. A test pins the two together. A `den` of 0, which isn't a
/// rational's, gives `1/0`.
pub fn rat_text(negative: bool, num: &BigUint, den: &BigUint) -> String {
    let sign = if negative && *num != BigUint::from(0u32) {
        "-"
    } else {
        ""
    };
    let one = BigUint::from(1u32);
    if *den == one {
        return format!("{sign}{num}");
    }
    // Every number divides 0, so counting its factors wouldn't end.
    if *den == BigUint::from(0u32) {
        return format!("{sign}{num}/{den}");
    }
    // Count the factors 2 and 5 of the denominator; anything left over means
    // the decimal form doesn't end.
    let (mut rest, mut twos, mut fives) = (den.clone(), 0usize, 0usize);
    for (p, count) in [(2u32, &mut twos), (5u32, &mut fives)] {
        let p = BigUint::from(p);
        while (&rest % &p) == BigUint::from(0u32) {
            rest /= &p;
            *count += 1;
        }
    }
    if rest != one {
        return format!("{sign}{num}/{den}");
    }
    let places = twos.max(fives);
    let scale = BigUint::from(10u32).pow(places as u32);
    let scaled = num * &scale / den;
    let whole = &scaled / &scale;
    let fraction = (&scaled % &scale).to_string();
    format!("{sign}{whole}.{fraction:0>places$}")
}

/// `OfNat 5` as `5` and `NegSucc 4` as `-5`: whether it's negative, and the
/// magnitude.
fn int_literal(g: &Ev, term: &Term) -> Option<(bool, BigUint)> {
    match term.strip_loc() {
        Term::Ctor(d, c, args) if is(g, Builtin::Int, *d) && args.len() == 1 => {
            let n = nat_literal(g, &args[0])?;
            match c {
                0 => Some((false, n)),
                _ => Some((true, n + 1u32)),
            }
        }
        _ => None,
    }
}

/// `MkChar 97 _` as `'a'`.
fn char_literal(g: &Ev, term: &Term) -> Option<char> {
    match term.strip_loc() {
        Term::Ctor(d, 0, args) if is(g, Builtin::Char, *d) && args.len() == 2 => {
            let code = u32::try_from(nat_literal(g, &args[0])?).ok()?;
            char::from_u32(code)
        }
        _ => None,
    }
}

/// Whether definition `id` is the helper that holds a default: a
/// parameter's, or a record field's.
fn is_default_helper(g: &Ev, id: DefId) -> bool {
    let def = g.def(id);
    def.param_default || def.name.ends_with("%default")
}

/// Whether `term` is a value a reader takes in as it stands: numbers, texts,
/// constructors of such, and fields given as `.field`.
///
/// Depth: that of `term`, which its caller bounds.
fn plain_value(g: &Ev, term: &Term) -> bool {
    match term.strip_loc() {
        Term::Nat(_) | Term::Chars(_) | Term::Refl => true,
        Term::Ctor(_, _, args) => {
            field_section(g, term).is_some() || args.iter().all(|arg| plain_value(g, arg))
        }
        _ => false,
    }
}

/// `MkText ['h', 'i']` as `"hi"`.
fn text_literal(g: &Ev, term: &Term) -> Option<Vec<char>> {
    match term.strip_loc() {
        Term::Ctor(d, 0, args) if is(g, Builtin::Text, *d) && args.len() == 1 => {
            char_list(g, &args[0])
        }
        _ => None,
    }
}

/// The names of the fields that `term`, a value of the library's `FieldOf`,
/// reads, outermost first: `weight`, `grams` for the section
/// `.weight.grams`. It is the record a section makes, whose `steps` are
/// written out and whose last field is the stamp only a section gets, or
/// `FieldOf.then` of two such, which is what a section of two names is.
/// `None` for any other term, and for a `FieldOf` not known in full (a
/// variable, a call).
fn field_section(g: &Ev, term: &Term) -> Option<Vec<String>> {
    let mut names = Vec::new();
    // What is still to read, the next last: a program can build a longer
    // chain of `then`s than anyone writes, so it isn't walked by recursion.
    let mut rest = vec![term.strip_loc()];
    while let Some(term) = rest.pop() {
        match term {
            Term::Ctor(d, 0, args) => {
                let [steps, _, _, _, _, _, stamp] = &args[..] else {
                    return None;
                };
                if &*g.data(*d).path != "Std.FieldOf" {
                    return None;
                }
                let Term::Ctor(stamped, 0, _) = stamp.strip_loc() else {
                    return None;
                };
                if &*g.data(*stamped).path != "Std.FieldOf.Genuine" {
                    return None;
                }
                for piece in &list_pieces(g, steps, false)? {
                    let ListPiece::Item(step) = piece else {
                        return None;
                    };
                    match step.strip_loc() {
                        Term::Ctor(d, 0, step) if &*g.data(*d).path == "Std.FieldOf.Step" => {
                            let [_, name] = &step[..] else { return None };
                            names.push(text_literal(g, name)?.into_iter().collect());
                        }
                        _ => return None,
                    }
                }
            }
            Term::App(..) => {
                let mut head = term;
                while let Term::App(f, _, _) = head {
                    head = f.strip_loc();
                }
                let Term::Def(id) = head else { return None };
                if &*g.def(*id).path != "Std.FieldOf.then" {
                    return None;
                }
                let (_, args) = term.spine();
                let [.., outer, inner] = args[..] else {
                    return None;
                };
                rest.push(inner.strip_loc());
                rest.push(outer.strip_loc());
            }
            _ => return None,
        }
    }
    Some(names)
}

/// A list of character literals, as cons cells, ending in `Nil` or in a
/// compact list (whose characters are literals).
fn char_list(g: &Ev, term: &Term) -> Option<Vec<char>> {
    let mut chars = Vec::new();
    let mut term = term.strip_loc();
    loop {
        match term {
            Term::Chars(rest) => {
                chars.extend_from_slice(rest.as_slice());
                return Some(chars);
            }
            Term::Ctor(d, 0, _) if is(g, Builtin::List, *d) => return Some(chars),
            Term::Ctor(d, 1, args) if is(g, Builtin::List, *d) && args.len() == 2 => {
                chars.push(char_literal(g, &args[0])?);
                term = args[1].strip_loc();
            }
            _ => return None,
        }
    }
}

/// A list that starts with character literals and goes on with something
/// unknown: those characters and the rest.
fn char_prefix<'t>(g: &Ev, term: &'t Term) -> Option<(Vec<char>, &'t Term)> {
    let (items, tail) = open_list(g, term)?;
    let chars = (items.iter())
        .map(|item| char_literal(g, item))
        .collect::<Option<Vec<char>>>()?;
    Some((chars, tail))
}

/// `['h', 'i']`.
fn show_chars(chars: &[char]) -> String {
    let items: Vec<String> = chars
        .iter()
        .map(|c| format!("'{}'", escape(&[*c], '\'')))
        .collect();
    format!("[{}]", items.join(", "))
}

/// Characters as they'd be written in a literal quoted by `quote`. Control
/// and other invisible characters (combining marks, spaces other than the
/// plain one, characters with no glyph) are written as `\u{…}` escapes, so
/// that `"e\u{301}"` isn't shown as if it were `"é"`; a symbol such as `∧`
/// or `→` is itself.
fn escape(chars: &[char], quote: char) -> String {
    let mut out = String::new();
    for &c in chars {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\\' => out.push_str("\\\\"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if c.is_ascii_graphic() || c == ' ' => out.push(c),
            c if c.is_alphanumeric() => out.push(c),
            // `escape_debug` leaves alone exactly what prints as a mark of
            // its own.
            c if !c.is_whitespace() && c.escape_debug().len() == 1 => out.push(c),
            c => out.push_str(&format!("\\u{{{:X}}}", u32::from(c))),
        }
    }
    out
}

/// The bytes of a `Bytes` whose every byte is a known number.
pub fn bytes_literal(g: &Ev, term: &Term) -> Option<Vec<u8>> {
    let Term::Ctor(d, 0, args) = term.strip_loc() else {
        return None;
    };
    if !(is(g, Builtin::Bytes, *d) && args.len() == 1) {
        return None;
    }
    (list_literal(g, &args[0])?.into_iter())
        .map(|byte| match byte.strip_loc() {
            // A `Byte` is its number and the proof that it is small.
            Term::Ctor(_, 0, fields) => u8::try_from(nat_literal(g, fields.first()?)?).ok(),
            _ => None,
        })
        .collect()
}

/// The text `bytes` are the UTF-8 of, if they read as one: no control
/// characters but line ends and tabs, which a binary value has and a body
/// or a file of text hasn't.
pub fn bytes_as_text(bytes: &[u8]) -> Option<Vec<char>> {
    let text = std::str::from_utf8(bytes).ok()?;
    (text.chars())
        .all(|c| !c.is_control() || matches!(c, '\n' | '\r' | '\t'))
        .then(|| text.chars().collect())
}

/// The most bytes of a `Bytes` that isn't text written out.
const SHOWN_BYTES: usize = 16;

/// A `Bytes`: as the text it is the UTF-8 of, `"{\"a\":1}".utf8`, and
/// otherwise its length and first bytes in hex, `<3 bytes: ff 00 0d>`.
pub fn show_bytes(bytes: &[u8]) -> String {
    match bytes_as_text(bytes) {
        Some(chars) => format!("\"{}\".utf8", escape(&chars, '"')),
        None => format!(
            "<{} byte{}: {}{}>",
            bytes.len(),
            if bytes.len() == 1 { "" } else { "s" },
            hex_bytes(&bytes[..bytes.len().min(SHOWN_BYTES)]),
            if bytes.len() > SHOWN_BYTES {
                " …"
            } else {
                ""
            }
        ),
    }
}

/// Bytes as two hex digits each, with spaces between: `ff 00 0d`.
pub fn hex_bytes(bytes: &[u8]) -> String {
    let digits: Vec<String> = bytes.iter().map(|b| format!("{b:02x}")).collect();
    digits.join(" ")
}

/// `Cons a (Cons b Nil)` as `[a, b]`.
fn list_literal<'t>(g: &Ev, term: &'t Term) -> Option<Vec<&'t Term>> {
    let mut items = Vec::new();
    let mut term = term.strip_loc();
    loop {
        match term {
            Term::Ctor(d, 0, _) if is(g, Builtin::List, *d) => return Some(items),
            Term::Ctor(d, 1, args) if is(g, Builtin::List, *d) && args.len() == 2 => {
                items.push(&args[0]);
                term = args[1].strip_loc();
            }
            _ => return None,
        }
    }
}

/// `Cons a (Cons b xs)` as the items `a`, `b` and the tail `xs`, where the
/// chain ends in something other than `Nil`.
fn open_list<'t>(g: &Ev, term: &'t Term) -> Option<(Vec<&'t Term>, &'t Term)> {
    let mut items = Vec::new();
    let mut term = term.strip_loc();
    loop {
        match term {
            Term::Ctor(d, 1, args) if is(g, Builtin::List, *d) && args.len() == 2 => {
                items.push(&*args[0]);
                term = args[1].strip_loc();
            }
            _ if items.is_empty() => return None,
            Term::Ctor(d, 0, _) if is(g, Builtin::List, *d) => return None,
            _ => return Some((items, term)),
        }
    }
}

/// One piece inside list brackets: an item, or the list a `..` spreads.
enum ListPiece<'t> {
    Item(&'t Term),
    Spread(&'t Term),
}

/// `term` read as the inside of `[...]`: its items, and the lists its
/// spreads add, in order. An `append` is the middle spread that built it,
/// flattened across both of its sides: `Cons 0 (append xs (Cons y Nil))` is
/// `0`, `..xs`, `y`, and `append [a] (append [b] [c])` (how a long literal
/// is chunked, SW-62) is `a`, `b`, `c`. So `[0, ..xs, y]` prints as it was
/// written (docs/proposals/goal-printing-gaps.md §2.1).
///
/// `started` says a piece is already shown, as a `NonEmptyList`'s head is.
/// Without it, an `append` before any item isn't inside these brackets: a
/// term at the top of a goal that is `xs ++ [y]` keeps its `++`, and `None`
/// is returned.
fn list_pieces<'t>(g: &Ev, term: &'t Term, started: bool) -> Option<Vec<ListPiece<'t>>> {
    let mut pieces = Vec::new();
    let mut term = term.strip_loc();
    let mut seen = started;
    // The right sides of the `append`s that `term` is on the left of, the
    // next last: a program can nest them deeper than the stack.
    let mut rest: Vec<&Term> = Vec::new();
    loop {
        match term {
            Term::Ctor(d, 1, args) if is(g, Builtin::List, *d) && args.len() == 2 => {
                pieces.push(ListPiece::Item(&args[0]));
                seen = true;
                term = args[1].strip_loc();
            }
            Term::Ctor(d, 0, _) if is(g, Builtin::List, *d) => {
                if !seen {
                    return None;
                }
                let Some(next) = rest.pop() else {
                    return Some(pieces);
                };
                term = next;
            }
            _ if let Some((lhs, rhs)) = list_append(g, term)
                && seen =>
            {
                rest.push(rhs.strip_loc());
                term = lhs.strip_loc();
            }
            _ if seen => {
                pieces.push(ListPiece::Spread(term));
                let Some(next) = rest.pop() else {
                    return Some(pieces);
                };
                term = next;
            }
            _ => return None,
        }
    }
}

/// `term`, a `VNil` or `VCons` of the library's `Vec`, read as the inside
/// of `[...]`: the items of its `VCons` cells, and what ends the chain if it
/// isn't `VNil`, as a spread.
/// A `Vec.append u v` in the chain is the middle spread that built it,
/// flattened across both sides, as for a list's `append`.
fn vec_pieces<'t>(g: &Ev, term: &'t Term) -> Vec<ListPiece<'t>> {
    let mut pieces = Vec::new();
    let Term::Ctor(vec, _, _) = term.strip_loc() else {
        return pieces;
    };
    vec_pieces_into(g, *vec, term, &mut pieces);
    pieces
}

/// The pieces of the `Vec` chain `term` (of the type `vec`), added to `out`.
fn vec_pieces_into<'t>(g: &Ev, vec: DataId, term: &'t Term, out: &mut Vec<ListPiece<'t>>) {
    let mut term = term.strip_loc();
    loop {
        match term {
            Term::Ctor(d, 1, args) if *d == vec && args.len() == 3 => {
                out.push(ListPiece::Item(&args[1]));
                term = args[2].strip_loc();
            }
            Term::Ctor(d, 0, args) if *d == vec && args.is_empty() => return,
            _ if let Some((lhs, rhs)) = vec_append(g, term)
                && spreads_left(g, vec, lhs) =>
            {
                out.push(ListPiece::Spread(lhs));
                term = rhs.strip_loc();
            }
            _ => {
                out.push(ListPiece::Spread(term));
                return;
            }
        }
    }
}

/// Whether `lhs`, the first argument of a `Vec.append`, is a list that `[..lhs,
/// ..]` spreads as it is: a chain or another append on the left is not, since
/// `[..u, ..v, ..w]` is `Vec.append u (Vec.append v w)`, a different term from
/// `Vec.append (Vec.append u v) w`.
fn spreads_left(g: &Ev, vec: DataId, lhs: &Term) -> bool {
    !matches!(lhs.strip_loc(), Term::Ctor(d, _, _) if *d == vec) && vec_append(g, lhs).is_none()
}

/// `u` and `v` if `term` is the library's `Vec.append u v`.
fn vec_append<'t>(g: &Ev, term: &'t Term) -> Option<(&'t Term, &'t Term)> {
    let (head, args) = explicit_spine(term);
    let Term::Def(id) = head else {
        return None;
    };
    if !g.env.registry().is_def(Builtin::VecAppend, *id) {
        return None;
    }
    match args[..] {
        [lhs, rhs] => Some((lhs, rhs)),
        _ => None,
    }
}

/// `l` and `r` if `term` is the library's `List.append l r`.
fn list_append<'t>(g: &Ev, term: &'t Term) -> Option<(&'t Term, &'t Term)> {
    let (head, args) = explicit_spine(term);
    let Term::Def(id) = head else {
        return None;
    };
    if !g.env.registry().is_def(Builtin::Append, *id) {
        return None;
    }
    match args[..] {
        [lhs, rhs] => Some((lhs, rhs)),
        _ => None,
    }
}

/// Records on `g` that a message showed a term that uses a definition that
/// failed: whatever went wrong then is fallout of that failure (see
/// `Shown::note_failed_mentioned`). Or, failing that, one that is stuck on
/// an open goal's assumption once computed (`Shown::note_stuck_on_goal`):
/// not one that merely calls a definition relying on a goal, which may
/// use the goal only in a proof and compute normally. Looks at the whole
/// term, whatever the message elides; `level` is how many variables it is
/// under.
fn note_failed_mention(g: &Ev, level: usize, term: &Term) {
    if !g.shown.wants_failed_mention() || g.machine.budget.stack_exhausted() {
        return;
    }
    let mut waits = false;
    if let Some(def) = mentions_failed(g, term, &mut waits) {
        g.shown.note_failed_mentioned(def);
    } else if waits && g.shown.wants_stuck_mention() {
        let goals = stuck_on_goal(g, level, term);
        if !goals.is_empty() {
            g.shown.note_stuck_on_goal(&goals);
        }
    }
}

/// The first failed definition `term` uses, if any; `waits` is set if it
/// uses one that may be stuck on an open goal (`Shown::waits_on_goal`).
fn mentions_failed(g: &Ev, term: &Term, waits: &mut bool) -> Option<DefId> {
    // Iteratively: a shown term can be nested far deeper than the stack.
    term.subterms().find_map(|(t, _)| match t {
        Term::Def(d) if g.def(*d).state() == crate::globals::State::Failed => Some(*d),
        Term::Def(d) => {
            *waits = *waits || g.shown.waits_on_goal(*d);
            None
        }
        _ => None,
    })
}

/// The open goals' assumptions `term`, under `level` variables, computed to
/// its normal form, mentions. A part the normal form shares is looked at once.
/// Those met so far if it takes too many steps to look at the whole or can't
/// be computed: with none, the message is then taken at its word.
fn stuck_on_goal(g: &Ev, level: usize, term: &Term) -> Vec<DefId> {
    // A part a depth-limited readback left out (`ELIDED`) is no
    // metavariable the session has, so can't be computed.
    let in_scope = term.subterms().all(|(t, binders)| match t {
        Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => *i < binders + level,
        Term::Meta(m) => *m != crate::value::ELIDED,
        _ => true,
    });
    if !in_scope {
        return Vec::new();
    }
    // On the side, within a budget of its own, some tens of milliseconds: a
    // message mustn't compute deeply (`countDown 100000 []`), nor change how
    // the check it reports on ran out.
    let limits = crate::budget::Limits {
        work: 1_000_000,
        frames: 10_000,
        ..crate::budget::Limits::default()
    };
    g.machine.budget.aside(limits, || {
        let env: Vec<Value> = (0..level).map(Value::var).collect();
        let mut found: Vec<DefId> = Vec::new();
        if let Ok(value) = crate::value::eval(g, &env, term) {
            // Out of steps: what was found stands.
            let _ = crate::value::normal_form_definitions(g, level, &value, &mut |d| {
                if g.def(d).assumption().is_some() && !found.contains(&d) {
                    found.push(d);
                }
            });
        }
        found
    })
}

#[cfg(test)]
mod tests {
    use super::def_display;

    #[test]
    fn pretty_displays_generated_induction_helpers() {
        let owner = |s: &str| s.to_string();
        assert_eq!(
            def_display("Packet.%hyp%induct", &owner),
            "(induction hypothesis of Packet.induct)"
        );
        assert_eq!(
            def_display("Packet.%step%induct", &owner),
            "(step of Packet.induct)"
        );
        assert_eq!(
            def_display("Packet.%cases%induct", &owner),
            "(cases of Packet.induct)"
        );
        assert_eq!(
            def_display("Packet.%m1%induct", &owner),
            "(helper 1 of Packet.induct)"
        );
    }
}
