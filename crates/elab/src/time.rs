//! Derived time functions (docs/proposals/cost-bounds.md §5 option A, stage
//! 2): `f.time` takes `f`'s parameters and returns the number of calls
//! `f` makes on them, in the unit of §6.1 that `reference::count_calls`
//! counts: one for the call of `f` itself, plus the time of each call its
//! body makes on the path taken.
//!
//! **How it's made.** From the kernel's checked body, not the source:
//! `f.time` has `f`'s case tree, and each leaf `e` becomes `1 + T(e)`,
//! where `T` sums the calls `e` makes, arguments included, in a strict
//! evaluation: a `let` adds its value's time once and keeps the `let` so
//! later costs can use it; a constructor, a projection or a cast adds its
//! parts'; a variable, a literal, a type, a proof, an argument for a proof
//! parameter, a constant (computed once by the runtimes, so no use of it
//! pays) or a lambda adds nothing (a closure is charged where it is
//! called). The glue of an `if` or a comparison (`Env::is_if_glue`:
//! `Bool.ifThenElse`, `Decidable.elim`, a decision built without a case)
//! is compiled away by the runtimes, so like a helper it adds only what it
//! calls. A call of `g` with
//! all its arguments adds `g.time` on them (made first, on demand), a
//! kernel native adds 1, a runtime native adds its trusted time (below), and a
//! member of `f`'s own group adds that member's `.time`, so the time
//! functions form the same group, recurse where the originals do, and the
//! kernel's termination check accepts them for the same reason. Each is
//! an ordinary definition the kernel checks: a wrong derivation gives a
//! wrong count, never an unsound logic, and the audit
//! (`crates/driver/tests/proofs/cost_audit.rs`) compares the two.
//!
//! **Function parameters** (stage 3). A function parameter `p` gets a
//! cost parameter `pTime`, after all the original ones, with `p`'s
//! parameters and `Nat` for its result: what one call of `p` costs. A call
//! `p a` adds `pTime a`. A caller passes, for a lambda, a lambda returning
//! its body's cost, and for its own function parameter, that one's cost
//! parameter. A call of a function that is neither (one from data) is
//! refused. So `List.map.time xs f fTime` is `xs.sumBy fTime + xs.length +
//! 1` (std `List.mapTimeIs`).
//!
//! **Dictionary methods** (SW-5596, docs/proposals/aoc-2026-bounds.md
//! §3.3). A method is a projection of its dictionary, so a call
//! `Ord.compare [k] ord x y` costs one call of the method (its `.%`
//! projection, `ord.compare`, none) and then whatever the dictionary's
//! field costs on `x y`. For a dictionary parameter that is a cost
//! parameter, `compareTime: k → k → Nat`, one for each method the
//! definition calls on it or passes it on to a callee that does, after the
//! function parameters' (by parameter, then field: [`Member::methods`],
//! found by walking the body until nothing new turns up, which a group
//! needs). For a known instance (`Nat`'s, a type's derived `Ord`), it is
//! the field itself, found by unfolding the instance to its record
//! ([`Elaborator::known_dictionary`]) without computing the field: a named
//! function's time on the arguments (`Nat.compare.time`), a lambda's
//! body's cost, or another dictionary's method's. A caller passes the
//! same for a callee's method cost parameters. A dictionary that is
//! neither (a superclass taken from a parameter, one from data) is refused.
//! Source names a known instance's cost as `M.cost`, `Ord.compare.cost`
//! (`method_cost.rs`, [`Elaborator::instance_method_cost`]).
//!
//! **Partly applied functions** (SW-5726). `g a` with fewer arguments than
//! `g` has parameters builds a closure and calls nothing, so it costs what
//! `a` does, once, where it is built; the counter counts a call only when a
//! definition has all its arguments. This holds wherever the closure goes,
//! by the argument for a lambda: every call of a function is charged
//! through something that knows what it is (a function parameter's cost
//! parameter, a known dictionary's field), or refused (a function from
//! data or a `let`), so a closure whose call isn't charged is never
//! called in a definition that has a time. It is what lets an instance
//! with parameters have one: `Pair.instOrd [a] [b] [ordA] [ordB]` is a
//! call (counted, as the counter has it) returning a record of partly
//! applied functions, and passing it to `Set.contains` costs that call.
//! When a method is then called on it, the field's function is charged on
//! all its arguments, the stored ones' own calls left out
//! ([`Walk::method_cost`]): they were made when the dictionary was built.
//! Passed as a function it is the same: `xs.map (add (f n))` costs `f n`
//! once, where it is passed ([`Walk::passed_cost`]), and each call the
//! callee makes costs `add`'s time without it. A method given only its
//! dictionary (`Ord.compare [k] ord`, which `Pair.instOrd` passes to
//! `Pair.compareWith`) is the counted call that takes the field out; each
//! call of it then costs what the field does. A definition applied to all
//! its own parameters but not the ones of the function it returns is a
//! call whose result is a closure; that is still refused.
//!
//! **Effect rows.** An effect-polymorphic definition (`List.map`, whose
//! `f: a → {e} b`) is timed in a pure use, as the runtimes specialise it
//! (`crates/rt/src/specialise.rs`): its row parameters are the empty row
//! and its divergence indices `Total`, in the body and in the cost
//! parameters' types, and the row eliminators (`Env::row_glue`: `bindIn
//! row c k` is `k c`, `doneIn row v` is `v`) are no calls, as the counter
//! has them. `f.time` keeps the row parameters, unused, so it is applied
//! as `f` is.
//!
//! **Helpers.** A lifted helper (`f.%match1`, any `.%` name) is part of
//! its caller's call, as the counter has it: its time function has no
//! `1 +`. A `decreasing` definition `f` runs, at run time, as its step
//! `f.%step x (y => f y)` (`reference::counted_body` counts it the same
//! way), so each recursive call is a call of `f`. The kernel's `f` is a
//! wrapper over the fuelled `f.%go`, whose time function is structural on
//! the fuel as `f.%go` is; the `1 +` is on `f.%step.time`, once per step,
//! and `f.time` is `f.%go.time` on the wrapper's arguments without the
//! measure's cost, which nothing pays at run time. `f.%step` takes the
//! recursion as a function parameter, `%rec`, and `f.%go.time` passes its
//! cost.
//!
//! **When.** On demand: before a declaration is checked, the time
//! functions it names (`f.time`, as a name or a field of `f`) are made
//! ([`Elaborator::ensure_named_times`]), then kept in scope under that key.
//! A session that never names one pays nothing. The callees' are made
//! first, so naming `f.time` may make several.
//!
//! **Rows that can only fail** (D3880). A computation in a row whose
//! abilities' operations all return an empty type (`Fail`, `Abort`:
//! [`Elaborator::failing_ops`]) is timed up to its first failure: `Call`
//! in it is where it stops, since no handler can resume it. `bind comp
//! next` there costs `comp`'s calls plus `foldComp (x => cost of next x)
//! (o rest => 0) comp`: `next`'s only if `comp` finished, as
//! `Fail.toOption` would read it. The sequencing itself (`Effect.bind`,
//! `translate`: `Env::is_effect_plumbing`) is charged as free, as the row
//! eliminators are at the empty row, though at this row the runtimes do
//! run it: a bounded amount per call, so the count is right up to a
//! constant factor. An effect-polymorphic definition called at such a row
//! is charged by `f.failTime`, made the same way with its row parameters
//! kept ([`Member::failing`]); at the empty row it equals `f.time`.
//!
//! **A function value** (`def f: A → B := g ∘ h`; L6 of
//! `docs/proposals/aoc-2026-bounds.md`). When a definition's type, past its
//! arity (the lambdas of its body), still has arrows, `f.time` takes those
//! eta parameters, and each leaf is costed as the application `leaf x…`. A
//! constant (arity 0) isn't a call, so it adds no `1 +`: `f.time x` is
//! `Function.compose`'s time (1 plus both calls), which the runtimes count
//! as `g ∘ h` applied. A definition with parameters is a call and keeps its
//! `1 +`. A named function passed as a function argument (`g`, `h`) is
//! charged as the lambda `x => g … x` ([`Walk::named_cost_function`]).
//! A call of such a definition on its own and eta arguments costs its time
//! function on all of them: the runtimes compute a constant's value once,
//! uncounted where it is used, and the call is the closure's on the eta
//! arguments. A call given fewer is refused: it computes the closure once,
//! and each later call of it costs only the closure's calls.
//!
//! **Parameter order.** `f.time` (and `f.failTime`) takes `f`'s own
//! parameters, then the eta parameters, then a cost parameter for each
//! function parameter, then one for each dictionary method. A declared
//! time (below) isn't taken for such a definition.
//!
//! **Declared times** (SW-5607, docs/proposals/aoc-2026-bounds.md §3.4). A
//! definition that lifts a function over a quotient (`Quot.lift f h q`) has
//! no derived time: the runtime holds some representative of `q`. A theorem
//! with `@[time "f"]`, `∀ … => T ≤ g …`, makes `g` its time
//! ([`Elaborator::declare_time_of`]) once its statement is the one made
//! here: `T` is the time derived from the body with the lifted function
//! applied to a representative `r`, under `same: q = Quot.mk r`, for every
//! `r` ([`Elaborator::check_declared`]). So a declared time is a proved
//! bound, and callers' times derived through it are bounds too.
//!
//! **Trusted times** (SW-5892, docs/proposals/array-costs.md stage 1). A
//! definition the runtimes replace with a native (`Array.getOr`, and
//! `Array`'s field `toList`: [`Elaborator::native_owner`]) costs what the
//! native does, which its definition doesn't say. Std declares that cost
//! with `@[nativeTime "f"]` on a definition taking `f`'s parameters
//! ([`Elaborator::declare_native_time`]); a call of `f` is charged it, and
//! its body isn't walked. It is trusted, not proved: the counter charges
//! the same table and the audit checks callers against it. Building an
//! `Array` from its list (its constructor) copies the list, so it costs
//! the list's length plus 1, as the native `FromList` does; that needs
//! the element type, read off a parameter's type, a call's result type
//! or what the list is built from ([`Walk::elem_type`]), and a time is
//! refused where it can't be found.
//!
//! **`Text`** is a buffer too, so building one from its list of characters
//! and taking one apart cost the same as for an `Array` (SW-8642), except
//! a text written out in full, which is made when the program is compiled.
//! Its natives cost what their definitions do, which read and build that
//! list, so never less than what the runtimes do with their arguments and
//! result, and more where a native is O(1) (SW-5566). `Text.isEmpty` and
//! `Text.uncons`, which are O(1) on every backend and whose definitions
//! would be charged the whole text, have trusted times.
//!
//! **`Bytes`** has no trusted times yet, and its natives' costs aren't its
//! definitions' on the list, so code that builds one from a list or takes
//! one apart has no time ([`Walk::not_bytes`]); every `Bytes` operation's
//! definition does one or the other, so nothing that uses `Bytes` has.
//!
//! **Array changes at a last use** (SW-5894, D3949). `set`, `push` and
//! `pop` are declared a copy, `size + 1`; a call that `crate::consume`
//! finds is the array's last use is charged 1 instead, the change in place,
//! and a call passing a shared array to a parameter its callee changes is
//! charged that copy, `size + 1` of what it passes ([`Walk::copy_cost`]).
//! The verdicts are keyed by the innermost source span around the call and
//! the callee ([`Walk::span`]; the tree's root, whose location `peel_lams`
//! drops, by the definition's span), which is how the reference counter
//! finds the same ones.
//!
//! **Not made** (`E-NO-TIME` when named, with the reason): theorems; a
//! definition, or one it calls, whose result is a function taking a
//! function, or a computation in a row with an ability that may resume, or
//! that calls a function it wasn't given as a parameter; one not yet
//! checked. Handled effects are out of scope (§6.3).

use std::cell::RefCell;
use std::rc::Rc;

use num_bigint::BigUint;
use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::{Branch, NumArm, QuotForm};
use stitchwort_core::{DataId, DefId, Icit, Name, ProofMark, Term};
use stitchwort_syntax::ast::{self, Decl};
use stitchwort_syntax::{Diagnostic, Span};

use crate::consume::Step;
use crate::state::TimeSkip;
use crate::{Elaborator, Global, kernel};

/// The suffix of a derived time function's name.
pub(crate) const SUFFIX: &str = "time";

/// The suffix of an effect-polymorphic definition's time at a row whose
/// abilities can only fail ([`Member::failing`]).
pub(crate) const FAIL_SUFFIX: &str = "failTime";

/// The suffix of an interface method's cost at an instance,
/// `Ord.compare.cost` ([`Elaborator::instance_method_cost`]).
pub(crate) const COST_SUFFIX: &str = "cost";

/// Why a time function can't be made, for `E-NO-TIME`.
type Why = String;

/// One definition of the group being derived.
struct Member {
    id: DefId,
    /// Its time function, once declared.
    time: Option<DefId>,
    /// Its parameters: the original's, from its type.
    params: Vec<(Name, Icit, Rc<Term>, ProofMark)>,
    /// The parameters of the function value the body evaluates to, after
    /// the original ones: `def f: A → B := g ∘ h` has none of its own, and
    /// `f.time` takes the `A` ([`Self::eta`]).
    eta: Vec<(Name, Icit, Rc<Term>, ProofMark)>,
    /// The parameters that are functions (a helper's `%rec`), each of
    /// which gets a cost parameter after all the original ones, in order.
    functions: Vec<usize>,
    /// The dictionary methods it calls, its callees' included: each gets
    /// a cost parameter after the functions', in this order (by
    /// parameter, then field). Found by walking the body ([`Discovery`]).
    methods: Vec<Method>,
    /// It is a call in the counter's unit: its time adds 1.
    counted: bool,
    /// A `decreasing` definition's wrapper over its `f.%go`.
    wrapper: bool,
    /// Its time at rows that can only fail, `f.failTime`: its row
    /// parameters are kept (only its divergence indices are `Total`), and
    /// it is used where it is called at such a row.
    failing: bool,
    /// Its time function, when it is declared rather than derived.
    declared: Option<DefId>,
    /// The quotient its body lifts a function over, for a declared time.
    lift: Option<Lift>,
}
impl Member {
    /// The binders a time function's tree is under after the cost
    /// parameters: for a declared time over a quotient, the representative
    /// and the proof that it represents the quotient lifted.
    fn extra(&self) -> usize {
        if self.lift.is_some() { 2 } else { 0 }
    }
}

/// The one `Quot.lift [A] [R] [B] f h q` of a definition with a declared
/// time: `A`, `R` and `q`, in the context of its parameters.
#[derive(Clone)]
struct Lift {
    ty: Term,
    rel: Term,
    quot: Term,
}

/// A method of a dictionary parameter that a time function takes the cost
/// of: the parameter's position, its interface, and the method's field.
pub(crate) type Method = (usize, DataId, usize);

/// What a walk in search of a group's methods ([`Elaborator::fix_methods`])
/// finds: the methods a member needs a cost parameter for, and the
/// definitions whose time functions it reaches but that aren't made yet
/// (through a known instance's method, which no body names).
#[derive(Default)]
struct Discovery {
    wanted: RefCell<Vec<Method>>,
    missing: RefCell<Vec<DefId>>,
}

/// How a call to `id` is charged: by its time function (with the
/// positions of its function parameters and the methods it takes the cost
/// of), or as one native call.
enum Callee {
    Time(DefId, Vec<usize>, Vec<Method>),
    Native,
    Free,
}

/// The path of the definition that `path` would be the time function of,
/// and whether as its `failTime`: `Std.List.map` for `Std.List.map.time`.
/// A copy helper (`f.%copy0_1c0`, [`Elaborator::copy_helpers`]) is made with
/// `f.time`, so it is that time function's product too: `f`, not failing.
pub(crate) fn owner_path(path: &str) -> Option<(&str, bool)> {
    if let Some((owner, _)) = path.rsplit_once(".%copy") {
        return Some((owner, false));
    }
    match path.strip_suffix(FAIL_SUFFIX) {
        Some(owner) => Some((owner.strip_suffix('.')?, true)),
        None => Some((path.strip_suffix(SUFFIX)?.strip_suffix('.')?, false)),
    }
}

impl Elaborator {
    /// The time functions a group of declarations names (`f.time`, written
    /// as a name), made before the group is checked, since checking can't
    /// add definitions. One that can't be made is recorded with why, for
    /// the error where it is named ([`no_time`]).
    pub(crate) fn ensure_named_times(&mut self, members: &[(usize, &Decl, &[Decl])]) {
        let mut owners = Vec::new();
        for (_, decl, equations) in members {
            for (r, _) in crate::module::decl_refs(decl, equations) {
                // `f.time` as one name, or as a field of `f`; a local
                // definition's, `f.go.time`, as the field `go.time` of `f`.
                let written = match r {
                    crate::module::Ref::Name(name) => name.text.clone(),
                    crate::module::Ref::Dot(owner, field, None)
                        if field == SUFFIX
                            || field == FAIL_SUFFIX
                            || owner_path(&field).is_some() =>
                    {
                        format!("{}.{field}", owner.text)
                    }
                    _ => continue,
                };
                let Some((id, failing, made)) = self.named_time_owner(&written) else {
                    continue;
                };
                if made {
                    self.asked_by_a_unit(id, failing);
                } else if !owners.contains(&(id, failing)) {
                    owners.push((id, failing));
                }
            }
        }
        for (id, failing) in owners {
            // A memo keyed by the declaration: a hit reads it, as making
            // its time would.
            crate::reads::note_row(stitchwort_core::globals::HashKey::Def(id));
            if (self.caches.time_skips.borrow()).contains_key(&(id, failing)) {
                continue;
            }
            if let Err(why) = self.time_of(id, failing, &mut Vec::new()) {
                self.note_time_skip(id, failing, why);
            }
        }
    }

    /// Keeps why `id`'s time function couldn't be made, and whether that is
    /// only that the declaration being checked has run out.
    fn note_time_skip(&self, id: DefId, failing: bool, why: Why) {
        let ran_out = self.kernel.machine.budget.exhausted().is_some();
        (self.caches.time_skips.borrow_mut()).insert((id, failing), TimeSkip { why, ran_out });
    }

    /// Makes `f.time` for the definition `owner` names (as source would,
    /// in the current scope), for a caller outside a module: the cost
    /// audit. `E-NO-TIME` if it can't be made.
    pub fn make_time(&mut self, owner: &str) -> std::result::Result<(), Diagnostic> {
        self.make_time_named(&format!("{owner}.{SUFFIX}"))
    }

    /// [`Self::make_time`] for a time function's full name: `f.time`, or
    /// `f.failTime`.
    pub fn make_time_named(&mut self, written: &str) -> std::result::Result<(), Diagnostic> {
        let Some((id, failing, false)) = self.named_time_owner(written) else {
            return Ok(());
        };
        self.time_of(id, failing, &mut Vec::new())
            .map(|_| ())
            .map_err(|why| no_time_error(self, id, failing, Span::NOWHERE, &why))
    }

    /// The time function of the definition `id`, made if it isn't yet:
    /// [`Self::make_time`] for a caller with no scope that names it.
    /// `E-NO-TIME` if it can't be made.
    pub fn time_function(&mut self, id: DefId) -> std::result::Result<DefId, Diagnostic> {
        (self.time_of(id, false, &mut Vec::new()))
            .map_err(|why| no_time_error(self, id, false, Span::NOWHERE, &why))
    }

    /// The definition `written` names the time function of, if it names
    /// one: `f.time` for a function `f` (a constant's `.time` is a dot call
    /// on its value), or `f.failTime` (with `true`); then whether it is made.
    fn named_time_owner(&self, written: &str) -> Option<(DefId, bool, bool)> {
        let (owner, failing) = match written.strip_suffix(FAIL_SUFFIX) {
            Some(owner) => (owner.strip_suffix('.')?, true),
            None => (written.strip_suffix(SUFFIX)?.strip_suffix('.')?, false),
        };
        let crate::scope::Resolved::Found {
            global: Global::Def(id),
            rest,
            ..
        } = self.resolve(owner)
        else {
            return None;
        };
        let made = self.scope.get(&self.time_key(id, failing)).is_some();
        let def = self.kernel.def(id);
        let takes = def.arity() > 0 || is_function(def.ty());
        (rest.is_empty() && takes).then_some((id, failing, made))
    }

    /// Makes the time function of `owner` (its `failTime` with `failing`)
    /// if it can be made and isn't yet: for the check cache, whose entries
    /// depend on time functions that no loaded unit may have made.
    pub(crate) fn make_time_of(&mut self, owner: DefId, failing: bool) {
        if self.kernel.def(owner).state() == stitchwort_core::globals::State::Final {
            let _ = self.time_of(owner, failing, &mut Vec::new());
        }
    }

    /// The interface method `written` names the cost of, with its field:
    /// `Ord.compare` for `Ord.compare.cost`, unless that is a definition's
    /// own name.
    pub(crate) fn named_method_cost(&self, written: &str) -> Option<(DataId, usize)> {
        let owner = written.strip_suffix(COST_SUFFIX)?.strip_suffix('.')?;
        if matches!(
            self.resolve(written),
            crate::scope::Resolved::Found { rest, .. } if rest.is_empty()
        ) {
            return None;
        }
        let crate::scope::Resolved::Found {
            global: Global::Def(id),
            rest,
            ..
        } = self.resolve(owner)
        else {
            return None;
        };
        let (iface, field, method) = self.interface_member(id)?;
        (rest.is_empty() && method).then_some((iface, field))
    }

    /// Makes the time functions a `M.cost` in the declaration being checked
    /// was refused for want of ([`Self::instance_method_cost`]), in the
    /// order they were declared; whether there were any, so that checking
    /// the declaration again gets further: to the cost, or to the reason
    /// one of them can't be made.
    pub(crate) fn make_wanted_cost_times(&mut self) -> bool {
        let mut wanted = std::mem::take(&mut *self.caches.cost_wanted.borrow_mut());
        wanted.sort_by_key(|id| id.0);
        wanted.dedup();
        let mut any = false;
        for id in wanted {
            // The memo's hit is a read of the declaration, as in
            // `ensure_named_times`.
            crate::reads::note_row(stitchwort_core::globals::HashKey::Def(id));
            if self.scope.get(&self.time_key(id, false)).is_some()
                || (self.caches.time_skips.borrow()).contains_key(&(id, false))
            {
                continue;
            }
            any = true;
            let asked = |e: &Self| (e.session.library.as_ref()).map_or(0, |l| l.times_asked.len());
            let before = asked(self);
            if let Err(why) = self.time_of(id, false, &mut Vec::new()) {
                self.note_time_skip(id, false, why);
            }
            // Wanted only where nothing had made it: not what a unit's entry
            // may say. A term that uses it mentions it.
            if let Some(lib) = &mut self.session.library
                && lib.elaborating_from.is_some_and(|from| id.0 < from)
            {
                lib.times_asked.truncate(before);
            }
        }
        any
    }

    /// [`Self::make_wanted_cost_times`] after a body's check failed, before
    /// it is checked again: the failed run's helpers are forgotten first
    /// (`Elaborator::forget_failed_run`), since forgetting them later would
    /// take the time functions made here with them. Unless one of them is
    /// what a time function is wanted for: its time is found by name when
    /// the next run makes it again, so then they stay.
    pub(crate) fn make_cost_times_after_failure(&mut self) -> bool {
        let forgets = {
            let wanted = self.caches.cost_wanted.borrow();
            if wanted.is_empty() {
                return false;
            }
            let kept = self.decl.preadmitted.borrow();
            let from = kept.kept.as_ref().map_or(usize::MAX, |mark| mark.defs());
            wanted.iter().all(|id| id.0 < from)
        };
        if forgets {
            self.forget_failed_run();
        }
        self.make_wanted_cost_times()
    }

    /// The type of `M.cost` for field `field` of the dictionary `dict` of
    /// `iface arg` (terms in one context): the method's, with `Nat` for
    /// its result, and how many arguments it takes.
    pub(crate) fn method_cost_type(
        &self,
        iface: DataId,
        field: usize,
        arg: &Term,
        dict: &Term,
    ) -> std::result::Result<(Term, usize), Why> {
        let (ty, arrows) = self.method_type(iface, field, arg, dict)?;
        Ok((with_codomain_after(&ty, arrows, &self.nat()?), arrows))
    }

    /// What one call of field `field` costs at the known instance `dict`
    /// of `iface` (a term with no unknowns, in any context), without the
    /// call of the method itself: the cost function a time derivation
    /// passes for that method ([`Walk::method_cost`]), a function of the
    /// method's arguments. Refused for a dictionary that is a variable or
    /// isn't known, and where a time function it needs isn't made: those
    /// that could be are left in `Caches::cost_wanted`, since checking
    /// can't add definitions, for the declaration's check to make
    /// ([`Self::make_wanted_cost_times`]) before it tries once more.
    pub(crate) fn instance_method_cost(
        &self,
        iface: DataId,
        field: usize,
        dict: &Term,
    ) -> std::result::Result<Term, Why> {
        // No parameters, so every variable of `dict` is the context's.
        let member = Member {
            id: DefId(usize::MAX),
            time: None,
            params: Vec::new(),
            eta: Vec::new(),
            functions: Vec::new(),
            methods: Vec::new(),
            counted: false,
            wrapper: false,
            failing: false,
            declared: None,
            lift: None,
        };
        let walk = |discovery| Walk {
            e: self,
            m: &member,
            group: &[],
            n: 0,
            c: 0,
            discovery,
            outside: true,
            span: std::cell::Cell::new(None),
            binders: Default::default(),
            untyped: Default::default(),
            lists: Default::default(),
        };
        // First for the time functions it reaches that aren't made.
        let found = Discovery::default();
        walk(Some(&found)).method_cost(iface, field, dict, 0)?;
        let mut missing = found.missing.take();
        missing.sort_by_key(|id| id.0);
        missing.dedup();
        if let Some(&id) = missing.first() {
            let name = self.kernel.def(id).name();
            let skips = self.caches.time_skips.borrow();
            for &id in &missing {
                crate::reads::note_row(stitchwort_core::globals::HashKey::Def(id));
            }
            return Err(
                match missing.iter().find_map(|id| skips.get(&(*id, false))) {
                    Some(skip) => format!("`{name}`'s time isn't made: {}", skip.why),
                    None => {
                        self.caches.cost_wanted.borrow_mut().extend(missing);
                        format!("`{name}`'s time isn't made yet")
                    }
                },
            );
        }
        walk(None).method_cost(iface, field, dict, 0)
    }

    /// The key a definition's time function is in scope under.
    fn time_key(&self, id: DefId, failing: bool) -> String {
        let suffix = if failing { FAIL_SUFFIX } else { SUFFIX };
        format!("{}.{suffix}", self.def_key(id))
    }

    /// The key `f`'s copy helper for its parameter `k` and `path` is in
    /// scope under ([`Self::copy_helpers`]). `k` counts implicit parameters
    /// too, so adding one renames the helpers after it.
    fn copy_key(&self, f: DefId, k: usize, path: &[Step]) -> String {
        let steps: String = (path.iter())
            .map(|s| match s {
                Step::Field(j) => format!("_{j}"),
                Step::Ctor(c, j) => format!("_{c}c{j}"),
                Step::Items => unreachable!("no change relies on a path into an array's items"),
            })
            .collect();
        format!("{}.%copy{k}{steps}", self.def_key(f))
    }

    /// Makes `f`'s copy helpers, for the paths through a constructor that
    /// isn't a record's in its consume summary (`crate::consume`): for
    /// parameter `k` and `path`, `f.%copyK…` takes `f`'s parameters and
    /// returns what copying the array at `path` in parameter `k` costs,
    /// its size plus 1, or 0 when a constructor on the way isn't the
    /// path's (a `None` passed for `Some a`). A caller passing a shared
    /// argument is charged it ([`Walk::copy_cost`]); a `case` can't appear
    /// in a time function's leaf, so the split is a definition of its own.
    fn copy_helpers(&mut self, f: DefId) -> std::result::Result<(), Why> {
        if !self.analysable(f) {
            return Ok(());
        }
        let summary = self.consume_summary(f).map_err(|e| e.to_string())?;
        for (k, path) in summary.consumes() {
            let key = self.copy_key(f, *k, path);
            if !crate::consume::through_ctor(path) || self.scope.get(&key).is_some() {
                continue;
            }
            if self.library_product(&key).is_some() {
                let paused = self.kernel.env.pause_reads();
                let saved = crate::reads::take();
                let made = self.make_copy_helper(f, *k, path, &key);
                if let Some(saved) = saved {
                    crate::reads::resume(saved);
                }
                self.kernel.env.resume_reads(paused);
                made?;
            } else {
                self.make_copy_helper(f, *k, path, &key)?;
            }
        }
        Ok(())
    }

    /// Whether `f`'s copy helper for parameter `k` and `path` can be made:
    /// every type on the path is data without indices, and it ends at an
    /// array. A change relying on a path that can't is a copy in `f`
    /// (`crate::consume`), so no caller's time function is refused for it.
    pub(crate) fn copy_path_splits(&self, f: DefId, k: usize, path: &[Step]) -> bool {
        self.copy_helper_parts(f, k, path).is_ok()
    }

    /// [`Self::copy_helpers`] for one parameter and path, checked by the
    /// kernel before it is in scope. Its parts are made before anything is
    /// declared, so a path that can't be split declares nothing.
    fn make_copy_helper(
        &mut self,
        f: DefId,
        k: usize,
        path: &[Step],
        key: &str,
    ) -> std::result::Result<(), Why> {
        let (helper_ty, body) = self.copy_helper_parts(f, k, path)?;
        let def = self.kernel.def(f);
        let suffix = key.rsplit_once(".%copy").map_or("", |(_, s)| s);
        let name: Name = format!("{}.%copy{suffix}", def.name()).into();
        let full: Name = format!("{}.%copy{suffix}", def.path()).into();
        let span = def.span();
        let id = kernel::declare_def_at(
            &mut self.kernel,
            &self.tables,
            &name,
            &full,
            &helper_ty,
            span,
        )
        .map_err(|d| format!("its copy's type was refused: {}", d.message))?;
        kernel::define_group(&mut self.kernel, &self.tables, &[(id, body)])
            .map_err(|d| format!("the kernel refused its copy's cost: {}", d.message))?;
        if let Some(item) = self.unit.module.item {
            self.unit.module.note_def(id, item);
        }
        self.scope.insert(key, Global::Def(id), span, false);
        self.tables.helper_keys.add(key.to_string());
        Ok(())
    }

    /// A copy helper's type and body ([`Self::copy_helpers`]).
    /// Whether `path` names an array in parameter `k` of `f`, step by step
    /// through its type: each step a field of a constructor the type has,
    /// never past an array. Unlike [`Self::copy_path_splits`] it accepts a
    /// type with indices, which [`Self::copy_cost`] charges another way.
    pub(crate) fn copy_path_fits(&self, f: DefId, k: usize, path: &[Step]) -> bool {
        use stitchwort_core::value::{Value, eval, force};
        let g = &self.ev();
        let registry = self.kernel.env.registry();
        let def = self.kernel.def(f);
        let mut ty = def.ty().strip_loc();
        for _ in 0..k {
            let Term::Pi(_, _, _, cod, _) = ty else {
                return false;
            };
            ty = cod.strip_loc();
        }
        let Term::Pi(_, _, dom, _, _) = ty else {
            return false;
        };
        let env: Vec<Value> = (0..k).map(Value::var_unmarked).collect();
        let Ok(mut ty) = eval(g, &env, dom) else {
            return false;
        };
        let mut level = def.arity();
        for step in path {
            let Ok(Value::Data(data, args)) = force(g, ty) else {
                return false;
            };
            if registry.is_data(Builtin::Array, data) {
                return false;
            }
            let decl = self.kernel.env.data(data);
            let (c, j) = step.ctor_field();
            let Some(ctor) = decl.ctors().get(c) else {
                return false;
            };
            let Some((_, field)) = ctor.fields.get(j) else {
                return false;
            };
            let Some(params) = args.get(..decl.params().len()) else {
                return false;
            };
            let mut env = params.to_vec();
            env.extend((0..j).map(|i| Value::var_unmarked(level + i)));
            level += ctor.fields.len();
            let Ok(next) = eval(g, &env, field) else {
                return false;
            };
            ty = next;
        }
        matches!(force(g, ty), Ok(Value::Data(data, _)) if registry.is_data(Builtin::Array, data))
    }

    fn copy_helper_parts(
        &self,
        f: DefId,
        k: usize,
        path: &[Step],
    ) -> std::result::Result<(Term, Term), Why> {
        use stitchwort_core::value::{Value, eval};
        let def = self.kernel.def(f);
        let arity = def.arity();
        let mut binders = Vec::new();
        let mut ty = def.ty().clone();
        for _ in 0..arity {
            let Term::Pi(x, i, dom, cod, mark) = ty.strip_loc() else {
                return Err("its type has fewer parameters than its body".into());
            };
            binders.push((x.clone(), *i, dom.clone(), *mark));
            let next = (**cod).clone();
            ty = next;
        }
        let nat = self.nat()?;
        let helper_ty = (binders.iter().rev()).fold(nat, |cod, (x, i, dom, mark)| {
            Term::Pi(x.clone(), *i, dom.clone(), Rc::new(cod), *mark)
        });
        let dom = &binders.get(k).ok_or("no such parameter")?.2;
        let env: Vec<Value> = (0..k).map(Value::var_unmarked).collect();
        let param_ty = eval(&self.ev(), &env, dom).map_err(|e| e.to_string())?;
        let tree = self.copy_tree(k, param_ty, path, arity)?;
        let body = (binders.iter().rev()).fold(tree, |b, (x, i, _, mark)| {
            Term::Lam(x.clone(), *i, Rc::new(b), *mark)
        });
        Ok((helper_ty, body))
    }

    /// The case tree of a copy helper below `level` binders: the cost of
    /// copying the array at `path` in the variable at level `var`, of type
    /// `ty`.
    ///
    /// Depth: one frame for each step of `path`, which is as long as the
    /// nesting of patterns the consume analysis followed in one definition.
    fn copy_tree(
        &self,
        var: usize,
        ty: stitchwort_core::value::Value,
        path: &[Step],
        level: usize,
    ) -> std::result::Result<Term, Why> {
        use stitchwort_core::value::{Value, eval, force};
        let g = &self.ev();
        let registry = self.kernel.env.registry();
        let Value::Data(data, args) = force(g, ty).map_err(|e| e.to_string())? else {
            return Err("a copy's path goes through something that isn't data".into());
        };
        let Some((step, rest)) = path.split_first() else {
            if !registry.is_data(Builtin::Array, data) {
                return Err("a copy charged for something that isn't an array".into());
            }
            let elem = args.first().ok_or("an array without its element type")?;
            let elem = crate::check::quote_internal(g, level, elem).map_err(|e| e.to_string())?;
            let length = registry
                .def(Builtin::ListLength)
                .ok_or("no `List.length`")?;
            let add = registry.def(Builtin::Add).ok_or("no `+`")?;
            let list = Term::Proj(data, 0, Rc::new(Term::Var(level - 1 - var)));
            let call = Term::App(
                Rc::new(Term::App(
                    Rc::new(Term::Def(length)),
                    Rc::new(elem),
                    Icit::Implicit,
                )),
                Rc::new(list),
                Icit::Explicit,
            );
            return Ok(Term::App(
                Rc::new(Term::App(
                    Rc::new(Term::Def(add)),
                    Rc::new(call),
                    Icit::Explicit,
                )),
                Rc::new(number(1)),
                Icit::Explicit,
            ));
        };
        // A path the consume analysis followed wrongly would otherwise cost
        // nothing here while the machine copies (SW-7093).
        if registry.is_data(Builtin::Array, data) {
            return Err("a copy's path goes on past an array".into());
        }
        let decl = self.kernel.env.data(data);
        if !decl.indices().is_empty() {
            return Err("a copy's path goes through a type with indices".into());
        }
        let params = args
            .get(..decl.params().len())
            .ok_or("a type missing parameters")?;
        let (c, j) = step.ctor_field();
        if c >= decl.ctors().len() {
            return Err("a copy's path names a constructor its type doesn't have".into());
        }
        let mut branches = Vec::new();
        for (b, ctor) in decl.ctors().iter().enumerate() {
            let names: Vec<Name> = ctor.fields.iter().map(|(x, _)| x.clone()).collect();
            let body = if b != c {
                number(0)
            } else {
                let (_, field) = ctor.fields.get(j).ok_or("no such field")?;
                let mut env = params.to_vec();
                env.extend((0..j).map(|i| Value::var_unmarked(level + i)));
                let field_ty = eval(g, &env, field).map_err(|e| e.to_string())?;
                self.copy_tree(level + j, field_ty, rest, level + names.len())?
            };
            branches.push(Branch {
                names,
                body: Some(Rc::new(body)),
            });
        }
        Ok(Term::Case(level - 1 - var, data, branches.into()))
    }

    /// Whether a library file or a project namespace is being elaborated that
    /// `owner` was there before, asking for its time function itself (not for
    /// another time function made apart). Kept for the unit's entry, which
    /// depends on what it asked for even where none of its terms mentions it:
    /// a session that loads the entry then has the definitions that
    /// elaborating the unit gives.
    fn asked_by_a_unit(&mut self, owner: DefId, failing: bool) -> bool {
        let owners = &self.session.owners;
        let Some(lib) = &mut self.session.library else {
            return false;
        };
        if lib.elaborating_from.is_none_or(|from| owner.0 >= from)
            || owners.is_apart(owners.current())
        {
            return false;
        }
        lib.times_asked.push((owner, failing));
        true
    }

    /// From here on a project namespace is elaborated, its library files
    /// loaded: the definitions there are now are from before it.
    pub(crate) fn times_asked_begin(&mut self) {
        let defs = self.kernel.env.def_count();
        if let Some(lib) = &mut self.session.library {
            lib.elaborating_from = Some(defs);
            lib.times_asked.clear();
        }
    }

    /// The project namespace [`Self::times_asked_begin`] was for has ended.
    pub(crate) fn times_asked_end(&mut self) {
        if let Some(lib) = &mut self.session.library {
            lib.elaborating_from = None;
            lib.times_asked.clear();
        }
    }

    /// How long the list of what was asked for is: a component's own part of
    /// it ([`Self::times_asked`]) starts there.
    pub(crate) fn times_asked_len(&self) -> usize {
        (self.session.library.as_ref()).map_or(0, |lib| lib.times_asked.len())
    }

    /// Notes that a component replayed from its record asked for `times`, as
    /// elaborating it would have.
    pub(crate) fn note_times_asked(&mut self, times: &[DefId]) {
        self.session.paths.borrow_mut().sync(&self.kernel.env);
        let paths = self.session.paths.borrow();
        let owners = times.iter().filter_map(|&t| {
            let (owner, failing) = owner_path(self.kernel.def(t).path())?;
            Some((DefId(paths.unique_def(owner)?), failing))
        });
        if let Some(lib) = &mut self.session.library {
            lib.times_asked.extend(owners);
        }
    }

    /// Each definition made with a time function (`f.time`, `f.failTime`, a
    /// copy helper) to the definition it was made for. The kernel holds it
    /// where its owner is (`declare_time`, `make_copy_helper`), which tells
    /// it from a definition somebody wrote by such a name, at the top or
    /// inside `f`: that one has a place of its own.
    pub fn time_owners(&self) -> HashMap<DefId, DefId> {
        let defs = self.kernel.env.defs();
        let mut made = Vec::new();
        for (i, def) in defs.iter().enumerate() {
            if let Some((owner, _)) = owner_path(def.path()) {
                made.push((DefId(i), owner, def.span()));
            }
        }
        let wanted: HashSet<(&str, Span)> = made.iter().map(|&(_, o, at)| (o, at)).collect();
        let owners: HashMap<(&str, Span), DefId> = (defs.iter().enumerate())
            .map(|(i, def)| ((&**def.path(), def.span()), DefId(i)))
            .filter(|(place, _)| wanted.contains(place))
            .collect();
        (made.into_iter())
            .filter_map(|(id, owner, at)| Some((id, *owners.get(&(owner, at))?)))
            .collect()
    }

    /// The time functions made that the library file or project namespace
    /// being elaborated asked for, of definitions from before it, by path:
    /// which were made already decides the order they were asked for in.
    /// Those of the `from`th asking on ([`Self::times_asked_len`]).
    pub(crate) fn times_asked(&self, from: usize) -> Vec<DefId> {
        let asked = (self.session.library.as_ref())
            .and_then(|lib| lib.times_asked.get(from..))
            .unwrap_or_default();
        let asked: HashSet<(DefId, bool)> = asked.iter().copied().collect();
        let mut times: Vec<DefId> = (asked.iter())
            .filter_map(|&(owner, failing)| {
                match self.scope.stored(&self.time_key(owner, failing))?.0 {
                    Global::Def(t) => Some(t),
                    _ => None,
                }
            })
            .collect();
        times.sort_by(|&a, &b| self.kernel.def(a).path().cmp(self.kernel.def(b).path()));
        times.dedup();
        times
    }

    fn time_of(
        &mut self,
        owner: DefId,
        failing: bool,
        making: &mut Vec<(DefId, bool)>,
    ) -> std::result::Result<DefId, Why> {
        let apart = self.asked_by_a_unit(owner, failing);
        if let Some(Global::Def(t)) =
            (self.scope.get(&self.time_key(owner, failing))).map(|(g, _)| g)
        {
            return Ok(t);
        }
        // Which library file or project namespace asks first depends on what
        // the session loaded, so the time function of a definition from
        // before the unit is no unit's (`Owners::enter_apart`), and the entry
        // of each unit that asks depends on it. What it calls was there before
        // it too, so one such unit apart is enough for all.
        // Depth: one frame more, since nothing in a unit apart is asked by a
        // file or a namespace (`asked_by_a_unit`).
        if apart {
            let outer = self.session.owners.enter_apart(self.ids());
            self.unit_changed();
            let log = self.scope.log.take();
            let made = self.time_of(owner, failing, making);
            self.scope.log = log;
            self.session.owners.leave(self.ids(), outer);
            self.unit_changed();
            return made;
        }
        // Declared in a unit replayed from the check cache: in scope again.
        if !failing && let Some(t) = self.declared_time(owner) {
            let key = self.time_key(owner, false);
            let span = self.kernel.def(owner).span();
            self.scope.insert(&key, Global::Def(t), span, false);
            self.tables.helper_keys.add(key);
            self.copy_helpers(owner)?;
            return Ok(t);
        }
        // A library definition's time function is the library's, whichever
        // component makes it first: what making it reads isn't the
        // component's, and the read lists ask for it as a library product
        // (`cache/shadow.rs`), with the same answer made or not.
        if self
            .library_product(&self.time_key(owner, failing))
            .is_some()
        {
            let paused = self.kernel.env.pause_reads();
            let saved = crate::reads::take();
            let made = self.make_time_of_group(owner, failing, making);
            if let Some(saved) = saved {
                crate::reads::resume(saved);
            }
            self.kernel.env.resume_reads(paused);
            return made;
        }
        self.make_time_of_group(owner, failing, making)
    }

    /// [`Self::time_of`] for a time function not made yet.
    fn make_time_of_group(
        &mut self,
        owner: DefId,
        failing: bool,
        making: &mut Vec<(DefId, bool)>,
    ) -> std::result::Result<DefId, Why> {
        // One level per callee not yet made, down a chain of calls.
        nesting(self)?;
        if making.contains(&(owner, failing)) {
            return Err(format!(
                "`{}` is reached again while its time is being made",
                self.kernel.def(owner).name()
            ));
        }
        let (ids, mut members) = self.prepared(owner, failing, making, None)?;
        for m in &mut members {
            m.time = Some(self.declare_time(m)?);
        }
        let mut bodies = Vec::new();
        for m in &members {
            bodies.push((m.time.unwrap(), self.time_body(m, &members, None)?));
        }
        kernel::define_group(&mut self.kernel, &self.tables, &bodies)
            .map_err(|d| format!("the kernel refused it: {}", d.message))?;
        for m in &members {
            let time = m.time.unwrap();
            if let Some(item) = self.unit.module.item {
                self.unit.module.note_def(time, item);
            }
            let key = self.time_key(m.id, failing);
            let span = self.kernel.def(m.id).span();
            self.scope.insert(&key, Global::Def(time), span, false);
            self.tables.helper_keys.add(key);
        }
        making.retain(|(id, _)| !ids.contains(id));
        Ok(members
            .iter()
            .find(|m| m.id == owner)
            .unwrap()
            .time
            .unwrap())
    }

    /// The members of `owner`'s group, read and walked once their callees'
    /// time functions are made, with the methods each takes the cost of.
    /// `declared` is the time `owner` is being declared to have, for
    /// [`Self::declare_time_of`].
    fn prepared(
        &mut self,
        owner: DefId,
        failing: bool,
        making: &mut Vec<(DefId, bool)>,
        declared: Option<DefId>,
    ) -> std::result::Result<(Vec<DefId>, Vec<Member>), Why> {
        let def = self.kernel.def(owner);
        if def.state() != stitchwort_core::globals::State::Final {
            return Err(format!("`{}` isn't checked yet", def.name()));
        }
        let ids: Vec<DefId> = match def.group() {
            Some(group) => group.to_vec(),
            None => vec![owner],
        };
        making.extend(ids.iter().map(|&id| (id, failing)));
        let mut members = Vec::new();
        for &id in &ids {
            members.push(self.member(id, failing)?);
        }
        if let Some(time) = declared {
            let [m] = &mut members[..] else {
                return Err(format!(
                    "`{}` is in a recursive group, where a time can't be declared",
                    self.kernel.def(owner).name()
                ));
            };
            if !m.eta.is_empty() {
                return Err(format!(
                    "`{}` returns a function: declare its time on a definition that names \
                     the function's parameters",
                    self.kernel.def(owner).name()
                ));
            }
            let body = self.kernel.def(owner).computing_body().expect("final");
            m.lift = find_lift(body.peel_lams(m.params.len()))?;
            m.declared = Some(time);
            m.time = Some(time);
        }
        // The callees outside the group first: their time functions are
        // final before this group's are checked. Each is called at the pure
        // rows, or at one that can only fail; the rows are read after this
        // member's own are put in, as its time function has them.
        let mut callees = Vec::new();
        let mut bare = Vec::new();
        for m in &members {
            let body = self
                .kernel
                .def(m.id)
                .computing_body()
                .cloned()
                .expect("final");
            let tree =
                self.pure_rows(m, body.peel_lams(m.params.len()).clone(), 0, m.params.len())?;
            collect_callees(self, &tree, &mut callees, &mut bare)?;
            if !m.eta.is_empty() {
                collect_leaf_heads(self, &tree, &mut callees)?;
            }
        }
        // What a caller pays to copy an array a member changes, where a
        // `case` finds it: made with the members' time functions, so a
        // caller's callees have theirs once their time functions are made
        // below, and the check cache treats them as those time functions'
        // products (`owner_path`).
        for &id in &ids {
            self.copy_helpers(id).map_err(|why| {
                format!(
                    "what copying an array `{}` changes costs can't be made: {why}",
                    self.kernel.def(id).name()
                )
            })?;
        }
        // A definition named without arguments is charged only if it is
        // passed as a function, so one whose time can't be made is refused
        // only there.
        for id in bare {
            if !ids.contains(&id)
                && self.charged_by_time(id)
                && !callees.iter().any(|(c, _)| *c == id)
                && self.interface_member(id).is_none()
            {
                let _ = self.time_of(id, false, making);
            }
        }
        for (callee, at_failing) in callees {
            if ids.contains(&callee) || !self.charged_by_time(callee) {
                continue;
            }
            // A method returning a function is charged where it is called,
            // by its dictionary's cost ([`Walk::method_call_cost`]), not by
            // a time function over its eta parameters.
            if self.interface_member(callee).is_some()
                && !(self.member(callee, at_failing)).is_ok_and(|m| m.eta.is_empty())
            {
                continue;
            }
            self.time_of(callee, at_failing, making).map_err(|why| {
                format!(
                    "it calls `{}`, whose time{} isn't made: {why}",
                    self.kernel.def(callee).name(),
                    if at_failing {
                        " at a row that can only fail"
                    } else {
                        ""
                    }
                )
            })?;
        }
        // The bodies first with a stand-in for each member's time function,
        // so that a refusal leaves no declared definition without a body;
        // these walks also find the methods each member takes the cost of,
        // and the time functions a known instance's method reaches.
        loop {
            let missing = self.fix_methods(&mut members)?;
            if missing.is_empty() {
                break;
            }
            for callee in missing {
                self.time_of(callee, false, making).map_err(|why| {
                    format!(
                        "it calls `{}` through an instance, whose time isn't made: {why}",
                        self.kernel.def(callee).name()
                    )
                })?;
            }
        }
        for m in &members {
            self.caches
                .time_methods
                .borrow_mut()
                .insert((m.id, m.failing), m.methods.clone());
        }
        Ok((ids, members))
    }

    /// Whether a call of `id` is charged by a time function of its own: a
    /// constant only if its value is a function, applied where it is
    /// called.
    fn charged_by_time(&self, id: DefId) -> bool {
        let def = self.kernel.def(id);
        !def.proof()
            && !def.ty().is_type_former_type()
            && (def.arity() > 0 || is_function(def.ty()))
            && !self.kernel.env.builtins().has_native(id)
            && self.kernel.env.row_glue(id).is_none()
            && !self.kernel.env.is_effect_plumbing(id)
    }

    /// How many parameters the function value `id` returns takes past its
    /// own ([`Member::eta`]): a full call of it supplies them too.
    fn eta_arity(&self, id: DefId) -> usize {
        let def = self.kernel.def(id);
        let mut ty = def.ty().strip_loc();
        for _ in 0..def.arity() {
            let Term::Pi(_, _, _, cod, _) = ty else {
                return 0;
            };
            ty = cod.strip_loc();
        }
        let mut n = 0;
        while let Term::Pi(_, _, _, cod, _) = ty {
            n += 1;
            ty = cod.strip_loc();
        }
        n
    }

    /// Reads `id`'s parameters off its type, refusing what time functions
    /// don't cover. A function parameter `p` gets a cost parameter, `pTime`.
    fn member(&self, id: DefId, failing: bool) -> std::result::Result<Member, Why> {
        let def = self.kernel.def(id);
        let name = def.name().to_string();
        if def.proof() {
            return Err(format!(
                "`{name}` is a proof: a proof is never computed, so it costs nothing"
            ));
        }
        if def.computing_body().is_none() {
            return Err(format!("`{name}` has no body to count"));
        }
        let helper = name.contains(".%");
        let mut params = Vec::new();
        let mut functions = Vec::new();
        let mut ty = def.ty().strip_loc();
        for k in 0..def.arity() {
            let Term::Pi(x, icit, dom, cod, mark) = ty else {
                return Err(format!("`{name}`'s type doesn't show its parameters"));
            };
            if is_function(dom) {
                functions.push(k);
            }
            params.push((x.clone(), *icit, dom.clone(), *mark));
            ty = cod.strip_loc();
        }
        // A function value the body evaluates to (`g ∘ h`): `f.time` is
        // taken on its arguments too, as if its body were `x => (body) x`.
        // A lambda body's own parameters are already in the arity.
        let mut eta = Vec::new();
        while let Term::Pi(x, icit, dom, cod, mark) = ty {
            if helper || is_function(dom) {
                return Err(format!(
                    "`{name}` returns a function, whose cost depends on where it's called"
                ));
            }
            eta.push((x.clone(), *icit, dom.clone(), *mark));
            ty = cod.strip_loc();
        }
        if !eta.is_empty() && matches!(ty, Term::Sort(_)) {
            return Err(format!(
                "`{name}` returns a type former, which is never computed"
            ));
        }
        // A computation that can only fail is timed up to its first
        // failure (D3880); one that may resume depends on its handler.
        let comp = self.kernel.env.registry().data(Builtin::Comp);
        if let Term::Data(d, args) = ty
            && Some(*d) == comp
            && !(args.len() == 3 && self.failing_ops(&args[0], &args[1]))
        {
            return Err(format!(
                "`{name}` performs abilities that may resume: its cost depends on the \
                 handler, and time functions cover pure definitions and ones whose \
                 abilities can only fail (`Fail`, `Abort`)"
            ));
        }
        let wrapper = !helper
            && def
                .own_run_body()
                .is_some_and(|run| runs_step(&name, def.arity(), run, &self.kernel));
        if wrapper && !eta.is_empty() {
            return Err(format!(
                "`{name}` is `decreasing` and returns a function, whose cost depends on \
                 where it's called"
            ));
        }
        let declared = self.declared_time(id).filter(|_| !failing);
        // A declared time's statement (`check_declared`) is over the
        // definition's own parameters only.
        if declared.is_some() && !eta.is_empty() {
            return Err(format!(
                "`{name}` returns a function: declare its time on a definition that names \
                 the function's parameters"
            ));
        }
        let lift = match declared {
            Some(_) => find_lift(
                def.computing_body()
                    .expect("checked")
                    .peel_lams(params.len()),
            )?,
            None => None,
        };
        let m = Member {
            declared,
            lift,
            id,
            time: None,
            params,
            eta,
            functions,
            methods: Vec::new(),
            // A constant (arity 0) isn't a call: its time is its value's,
            // on the eta parameters.
            counted: !wrapper
                && def.arity() > 0
                && (!helper || name.ends_with(".%step"))
                && !self.kernel.env.is_if_glue(id),
            wrapper,
            failing,
        };
        if failing && !self.row_constants(&m).iter().any(|(_, _, row)| *row) {
            return Err(format!(
                "`{name}` has no effect row: its time is `{name}.{SUFFIX}`"
            ));
        }
        Ok(m)
    }

    /// Whether the row with operations `op` and results `res` (a
    /// computation's `Comp op res`) has only abilities whose every
    /// operation returns an empty type, such as `Fail` and `Abort`: no
    /// handler can resume it, so a `Call` in it is where it stops. Read off
    /// the terms the elaborator builds for a row: `Plus` of each ability,
    /// ending in the empty row's `NoOp`.
    fn failing_ops(&self, op: &Term, res: &Term) -> bool {
        // A row nests one `Plus` per ability written, which is unbounded.
        // Out of stack counts as "not only failing", the cautious answer.
        if self.kernel.machine.budget.nesting("elaborator").is_err() {
            return false;
        }
        let registry = self.kernel.env.registry();
        let (op_head, op_args) = spine(op.strip_loc());
        let (res_head, res_args) = spine(res.strip_loc());
        let is_def =
            |t: &Term, b: Builtin| matches!(t, Term::Def(id) if registry.def(b) == Some(*id));
        let empty_row = |args: &[(&Rc<Term>, Icit)]| {
            matches!(args, [(row, _)] if matches!(row.strip_loc(),
                Term::Ctor(d, c, xs) if registry.ctor(Builtin::RowEmpty) == Some((*d, *c)) && xs.is_empty()))
        };
        // The end of a row: no operations.
        let no_op = match op_head {
            Term::Data(d, xs) => registry.data(Builtin::NoOp) == Some(*d) && xs.is_empty(),
            head => is_def(head, Builtin::RowOp) && empty_row(&op_args),
        };
        if no_op {
            return match res_head {
                head if is_def(head, Builtin::NoRes) => res_args.is_empty(),
                head => is_def(head, Builtin::RowRes) && empty_row(&res_args),
            };
        }
        let Term::Data(d, xs) = op_head else {
            return false;
        };
        // `{l, r}`: both sides.
        if registry.data(Builtin::Plus) == Some(*d) {
            return xs.len() == 2
                && is_def(res_head, Builtin::PlusRes)
                && res_args.len() == 4
                && self.failing_ops(&xs[0], res_args[2].0)
                && self.failing_ops(&xs[1], res_args[3].0);
        }
        // One ability, with its parameters: its results are its `%res`, on
        // the same parameters, and each operation's is an empty type.
        let Some(ability) = self.tables.abilities.iter().find(|a| a.op_data == *d) else {
            return false;
        };
        let same_params = res_args.len() == xs.len()
            && (res_args.iter().zip(xs.iter()))
                .all(|((a, _), x)| stitchwort_core::value::same_term(a, x));
        if !op_args.is_empty()
            || !same_params
            || !matches!(res_head, Term::Def(r) if *r == ability.res)
        {
            return false;
        }
        let res_def = self.kernel.def(ability.res);
        let Some(body) = res_def.computing_body() else {
            return false;
        };
        self.all_leaves_empty(body.peel_lams(res_def.arity()))
    }

    /// Whether every leaf of the case tree `tree` is a data type with no
    /// constructors.
    fn all_leaves_empty(&self, tree: &Term) -> bool {
        if self.kernel.machine.budget.nesting("elaborator").is_err() {
            return false;
        }
        match tree.strip_loc() {
            Term::Case(_, _, branches) => (branches.iter()).all(|b| {
                b.body
                    .as_ref()
                    .is_none_or(|body| self.all_leaves_empty(body))
            }),
            Term::Data(d, _) => self.kernel.data(*d).ctors().is_empty(),
            _ => false,
        }
    }

    /// Declares `m`'s time function: `m`'s parameters, then a cost function
    /// for each function parameter, to `Nat`.
    fn declare_time(&mut self, m: &Member) -> std::result::Result<DefId, Why> {
        let nat = self.nat()?;
        let binders = self.time_binders(m)?;
        let ty = binders.iter().rev().fold(nat, |cod, (x, i, dom, mark)| {
            Term::Pi(x.clone(), *i, Rc::new(dom.clone()), Rc::new(cod), *mark)
        });
        let def = self.kernel.def(m.id);
        let suffix = if m.failing { FAIL_SUFFIX } else { SUFFIX };
        let name: Name = format!("{}.{suffix}", def.name()).into();
        let path: Name = format!("{}.{suffix}", def.path()).into();
        let span = def.span();
        kernel::declare_def_at(&mut self.kernel, &self.tables, &name, &path, &ty, span)
            .map_err(|d| format!("its type was refused: {}", d.message))
    }

    /// The parameters of `m`'s time function: `m`'s, then the cost
    /// parameters.
    fn time_binders(
        &self,
        m: &Member,
    ) -> std::result::Result<Vec<(Name, Icit, Term, ProofMark)>, Why> {
        let g = &self.ev();
        let n = m.params.len();
        let nat = self.nat()?;
        let mut binders: Vec<(Name, Icit, Term, ProofMark)> = (m.params.iter().chain(&m.eta))
            .map(|(x, i, t, mark)| (x.clone(), *i, (**t).clone(), *mark))
            .collect();
        for (j, &k) in m.functions.iter().enumerate() {
            let (x, _, dom, _) = &m.params[k];
            // `dom` is in the context of the parameters before `k`; here it
            // is after all `n`, the eta parameters and the `j` cost
            // parameters before it.
            let shifted = dom
                .shift(g, n + m.eta.len() - k + j, 0)
                .map_err(|d| d.to_string())?;
            binders.push((
                format!("{x}Time").into(),
                Icit::Explicit,
                with_codomain(&shifted, &nat),
                ProofMark::NotProof,
            ));
        }
        let names = method_names(self, m);
        for (j, &(k, iface, field)) in m.methods.iter().enumerate() {
            // In the context of the `n` parameters, the eta parameters and
            // the cost parameters before this one: the dictionary is
            // parameter `k`, of type `iface arg`.
            let before = m.eta.len() + m.functions.len() + j;
            let dom = (m.params[k].2)
                .shift(g, n - k + before, 0)
                .map_err(|d| d.to_string())?;
            let Term::Data(_, args) = dom.strip_loc() else {
                return Err("a dictionary parameter's type isn't its interface".into());
            };
            let arg = args.first().ok_or("an interface without a parameter")?;
            let dict = Term::Var(n - 1 - k + before);
            let (ty, arrows) = self.method_type(iface, field, arg, &dict)?;
            binders.push((
                names[j].clone(),
                Icit::Explicit,
                with_codomain_after(&ty, arrows, &nat),
                ProofMark::NotProof,
            ));
        }
        // A pure use: the row parameters' constants in the later types, so
        // a function parameter's `{e} b` is `b` ([`Self::pure_rows`]).
        for (pos, binder) in binders.iter_mut().enumerate() {
            let (at, k_end) = if pos < n { (0, pos) } else { (pos - n, n) };
            binder.2 = self.pure_rows(m, binder.2.clone(), at, k_end)?;
        }
        Ok(binders)
    }

    /// The time `id` was declared to have (`@[time]`, [`Self::declare_time_of`]),
    /// if it has one: its `f.time` isn't derived.
    fn declared_time(&self, id: DefId) -> Option<DefId> {
        self.tables.declared_times.get(&id).copied()
    }

    /// `@[time "f"]` on the theorem `proof`, `∀ … => T ≤ g …`: `g` becomes
    /// `f.time`, a declared time, once [`Self::check_declared`] finds that
    /// the theorem states what it must. So a declared time exists only with
    /// its proof. `E-TIME-BOUND` if it doesn't.
    pub(crate) fn declare_time_of(
        &mut self,
        proof: DefId,
        owner: &str,
        at: Span,
    ) -> std::result::Result<(), Diagnostic> {
        let fail = |why: String| {
            Diagnostic::error(
                "E-TIME-BOUND",
                format!("`{owner}.{SUFFIX}` can't be declared by this theorem"),
            )
            .with_label(at, format!("why: {why}"))
            .with_note(
                "`@[time \"f\"]` on a theorem `∀ … => T ≤ g …` makes `g` the time of `f`, where \
                 `T` is the time derived from `f`'s body; for a body that lifts a function over \
                 a quotient, the function's time on every representative `r` of it \
                 (docs/syntax.md, \"Declared times\")",
            )
        };
        let id = match self.resolve(owner) {
            crate::scope::Resolved::Found {
                global: Global::Def(id),
                rest,
                ..
            } if rest.is_empty() => id,
            _ => return Err(fail(format!("`{owner}` isn't a definition in scope"))),
        };
        if self.scope.get(&self.time_key(id, false)).is_some() || self.declared_time(id).is_some() {
            return Err(fail(format!("`{owner}` has a time already")));
        }
        // So the declared time is in scope wherever `owner` is: a time
        // derived through `owner` never depends on what else was loaded.
        if !self.unit.module.def_items.contains_key(&id) {
            return Err(fail(format!(
                "it must be declared with `{owner}`: in its namespace, or its file in the library"
            )));
        }
        let time = claimed_time(self.kernel.def(proof).ty()).ok_or_else(|| {
            fail("its statement doesn't end in `… ≤ g …`, a call of the declared time".into())
        })?;
        let mut making = Vec::new();
        let (_, members) = self
            .prepared(id, false, &mut making, Some(time))
            .map_err(fail)?;
        self.check_declared(&members[0], proof).map_err(fail)?;
        self.caches
            .time_methods
            .borrow_mut()
            .insert((id, false), members[0].methods.clone());
        if let Some(item) = self.unit.module.item {
            self.unit.module.note_def(time, item);
        }
        self.tables
            .declared_times
            .insert(&self.session.owners, id, time);
        let key = self.time_key(id, false);
        self.scope.insert(&key, Global::Def(time), at, false);
        // Read as one name, `f.time`, as a derived time is.
        self.tables.helper_keys.add(key);
        Ok(())
    }

    /// `@[nativeTime "f"]` on the definition `time`: `time` becomes
    /// `f.time`, trusted rather than proved, for a definition `f` that the
    /// runtimes replace with a native, whose cost isn't its definition's
    /// (`Array.getOr` is O(1) on the machine, O(index) as a list). Only the
    /// standard library may declare one, and only for a definition in
    /// [`registry::RUNTIME_NATIVE_DEFS`](stitchwort_core::registry::RUNTIME_NATIVE_DEFS),
    /// so no program can give its own function a cheap time; `time` takes
    /// `f`'s parameters and returns a `Nat`. The counter charges the same
    /// table (`reference::count_calls_charging`, [`Self::native_times`]),
    /// and the cost audit checks the callers' times against it.
    /// `E-ATTRIBUTE` if it can't be one.
    pub(crate) fn declare_native_time(
        &mut self,
        time: DefId,
        owner: &str,
        at: Span,
    ) -> std::result::Result<(), Diagnostic> {
        let fail = |why: String| {
            Diagnostic::error(
                "E-ATTRIBUTE",
                format!("this can't be `{owner}`'s trusted time"),
            )
            .with_label(at, format!("why: {why}"))
            .with_note(
                "`@[nativeTime \"f\"]` declares a definition the runtimes replace with a native \
                 (an `Array` or `Text` operation) to cost what the native does; a program's own times \
                 are derived, or declared with a proof by `@[time \"f\"]` (docs/syntax.md, \
                 \"Declared times\")",
            )
        };
        if !self.unit.loading_prelude {
            return Err(fail(
                "only the standard library declares trusted times".into(),
            ));
        }
        let id = match self.resolve(owner) {
            crate::scope::Resolved::Found {
                global: Global::Def(id),
                rest,
                ..
            } if rest.is_empty() => id,
            _ => return Err(fail(format!("`{owner}` isn't a definition in scope"))),
        };
        if !self.native_owner(id) {
            return Err(fail(format!(
                "`{owner}` isn't replaced by a native at run time, so its time is its definition's"
            )));
        }
        if self.scope.get(&self.time_key(id, false)).is_some() || self.declared_time(id).is_some() {
            return Err(fail(format!("`{owner}` has a time already")));
        }
        let wanted = with_codomain_after(
            self.kernel.def(id).ty(),
            self.kernel.def(id).arity(),
            &self.nat().map_err(fail)?,
        );
        let g = &self.ev();
        let expected =
            stitchwort_core::value::eval(g, &[], &wanted).map_err(|d| fail(d.to_string()))?;
        let stated = kernel::def_ty(g, time).map_err(|d| fail(d.to_string()))?;
        if !stitchwort_core::value::conv(g, 0, &expected, &stated)
            .map_err(|d| fail(d.to_string()))?
        {
            return Err(fail(format!(
                "its type isn't `{owner}`'s parameters to `Nat`: `{}`",
                stitchwort_core::pretty::term_for_message(g, &[], &wanted)
            )));
        }
        self.tables
            .declared_times
            .insert(&self.session.owners, id, time);
        let key = self.time_key(id, false);
        self.scope.insert(&key, Global::Def(time), at, false);
        self.tables.helper_keys.add(key);
        Ok(())
    }

    /// The trusted times declared (`@[nativeTime]`, [`Self::declare_native_time`]):
    /// each runtime native with its time function, for the counter to
    /// charge (`reference::count_calls_charging`).
    pub fn native_times(&self) -> Vec<(DefId, DefId)> {
        let mut times: Vec<(DefId, DefId)> = (self.tables.declared_times.iter())
            .filter(|(id, _)| self.native_owner(**id))
            .map(|(id, time)| (*id, *time))
            .collect();
        times.sort_by_key(|(id, _)| id.0);
        times
    }

    /// Whether `id` is a definition the runtimes replace with a native, so
    /// that it may have a trusted time: one the registry binds
    /// ([`registry::RUNTIME_NATIVE_DEFS`](stitchwort_core::registry::RUNTIME_NATIVE_DEFS)),
    /// or `Array`'s field `toList`, whose native (`ToList`) copies the list
    /// out. That field is a definition taking the record apart with a
    /// `case`, not a projection, so it is recognised by that shape.
    pub(crate) fn native_owner(&self, id: DefId) -> bool {
        let registry = self.kernel.env.registry();
        if registry.is_runtime_native(id) {
            return true;
        }
        let def = self.kernel.def(id);
        let Some(body) = def.computing_body() else {
            return false;
        };
        let Term::Case(0, data, branches) = body.peel_lams(def.arity()).strip_loc() else {
            return false;
        };
        registry.is_data(Builtin::Array, *data)
            && def.arity() >= 1
            && matches!(&**branches, [b] if b.names.len() == 1
                && b.body.as_deref().is_some_and(|t| matches!(t.strip_loc(), Term::Var(0))))
    }

    /// Holds the declared time of `m` to its proof, the theorem `proof`,
    /// whose statement must be the one made here: for every argument (and,
    /// for a definition that lifts a function over a quotient, every
    /// representative `r` of the quotient lifted, with `same: q = Quot.mk
    /// r`), the time derived from `m`'s body, with the lifted function
    /// applied to `r`, is at most the declared time. So the declared time
    /// bounds the calls `m` makes whichever representative the runtime
    /// holds, and nothing about it is trusted.
    fn check_declared(&self, m: &Member, proof: DefId) -> std::result::Result<(), Why> {
        let g = &self.ev();
        let name = self.kernel.def(m.id).name().to_string();
        let time = m.declared.expect("declared");
        let n = m.params.len();
        let c = m.functions.len() + m.methods.len();
        let mut binders = self.time_binders(m)?;
        let shift = |t: &Term, by: usize| t.shift(g, by, 0).map_err(|d| d.to_string());
        if let Some(lift) = &m.lift {
            binders.push((
                "r".into(),
                Icit::Explicit,
                shift(&lift.ty, c)?,
                ProofMark::NotProof,
            ));
            let (ty, rel) = (shift(&lift.ty, c + 1)?, shift(&lift.rel, c + 1)?);
            let quot = Term::quot(QuotForm::Type, vec![ty.clone(), rel.clone()]);
            let mk = Term::quot(QuotForm::Mk, vec![ty, rel, Term::Var(0)]);
            binders.push((
                "same".into(),
                Icit::Explicit,
                Term::Eq(
                    Some(Rc::new(quot)),
                    Rc::new(shift(&lift.quot, c + 1)?),
                    Rc::new(mk),
                ),
                ProofMark::Proof,
            ));
        }
        let tree = self.time_tree(m, std::slice::from_ref(m), None)?;
        if matches!(tree.strip_loc(), Term::Case(..) | Term::NumCase(..)) {
            return Err(format!(
                "`{name}` has a `match` at its root, which a declared time doesn't cover yet"
            ));
        }
        let total = binders.len();
        let claimed = (binders[..n + c].iter().enumerate()).fold(
            Term::Def(time),
            |f, (p, (_, icit, _, _))| {
                Term::App(Rc::new(f), Rc::new(Term::Var(total - 1 - p)), *icit)
            },
        );
        let registry = self.kernel.env.registry();
        let leq = registry.def(Builtin::Leq).ok_or("no `Nat.leq`")?;
        let (bool_data, true_ix) = registry.ctor(Builtin::True).ok_or("no `True`")?;
        let le = Term::App(
            Rc::new(Term::App(
                Rc::new(Term::Def(leq)),
                Rc::new(tree),
                Icit::Explicit,
            )),
            Rc::new(claimed),
            Icit::Explicit,
        );
        let statement = Term::Eq(
            Some(Rc::new(Term::data(bool_data, Vec::new()))),
            Rc::new(le),
            Rc::new(Term::Ctor(bool_data, true_ix, Vec::new())),
        );
        let statement = binders
            .iter()
            .rev()
            .fold(statement, |cod, (x, i, dom, mark)| {
                Term::Pi(x.clone(), *i, Rc::new(dom.clone()), Rc::new(cod), *mark)
            });
        let shown = || stitchwort_core::pretty::term_for_message(g, &[], &statement);
        let expected =
            stitchwort_core::value::eval(g, &[], &statement).map_err(|d| d.to_string())?;
        let stated = kernel::def_ty(g, proof).map_err(|d| d.to_string())?;
        if !stitchwort_core::value::conv(g, 0, &expected, &stated).map_err(|d| d.to_string())? {
            return Err(format!(
                "it doesn't state that the time bounds `{name}`'s derived time, which is `{}`",
                shown()
            ));
        }
        Ok(())
    }

    fn nat(&self) -> std::result::Result<Term, Why> {
        let nat = (self.kernel.env.registry().data(Builtin::Nat)).ok_or("no `Nat`")?;
        Ok(Term::data(nat, Vec::new()))
    }

    /// `m`'s time function's body: its parameters and cost parameters
    /// bound, then `m`'s case tree with each leaf's cost.
    fn time_body(
        &self,
        m: &Member,
        group: &[Member],
        discovery: Option<&Discovery>,
    ) -> std::result::Result<Term, Why> {
        let tree = self.time_tree(m, group, discovery)?;
        let mut names: Vec<(Name, Icit, ProofMark)> = (m.params.iter().chain(&m.eta))
            .map(|(x, i, _, mark)| (x.clone(), *i, *mark))
            .collect();
        for &k in &m.functions {
            names.push((
                format!("{}Time", m.params[k].0).into(),
                Icit::Explicit,
                ProofMark::NotProof,
            ));
        }
        for x in method_names(self, m) {
            names.push((x, Icit::Explicit, ProofMark::NotProof));
        }
        Ok(names.into_iter().rev().fold(tree, |body, (x, i, mark)| {
            Term::Lam(x, i, Rc::new(body), mark)
        }))
    }

    /// `m`'s case tree with each leaf's cost, under `m`'s parameters, its
    /// cost parameters and [`Member::extra`]'s binders.
    fn time_tree(
        &self,
        m: &Member,
        group: &[Member],
        discovery: Option<&Discovery>,
    ) -> std::result::Result<Term, Why> {
        let def = self.kernel.def(m.id);
        let body = def.computing_body().cloned().expect("final");
        let n = m.params.len();
        let c = m.functions.len() + m.methods.len();
        let x = m.extra();
        let e = m.eta.len();
        let tree = body.peel_lams(n);
        let tree = if c + x + e > 0 {
            tree.shift(&self.ev(), c + x + e, 0)
                .map_err(|d| d.to_string())?
        } else {
            tree.clone()
        };
        let tree = self.pure_rows(m, tree, c + x + e, n)?;
        let walk = Walk {
            e: self,
            m,
            group,
            n,
            c: c + x,
            discovery,
            outside: false,
            // The tree's root has lost its location to `peel_lams`: its
            // calls are keyed by the definition's span, as the counter
            // keys them.
            span: std::cell::Cell::new(Some(def.span())),
            binders: Default::default(),
            untyped: Default::default(),
            lists: Default::default(),
        };
        walk.tree(&tree, 0)
    }

    /// Walks each member's body until the methods every member takes the
    /// cost of are settled: a member's own calls of its dictionaries'
    /// methods, and those of the members and callees it passes the
    /// dictionaries to, which may be found only once another member's are.
    /// Returns the definitions whose time functions the walks reached
    /// unmade (made by the caller, which then walks again).
    fn fix_methods(&self, members: &mut [Member]) -> std::result::Result<Vec<DefId>, Why> {
        for m in members.iter_mut() {
            m.time.get_or_insert(DefId(usize::MAX));
        }
        loop {
            let mut changed = false;
            let mut missing = Vec::new();
            for i in 0..members.len() {
                let found = Discovery::default();
                self.time_body(&members[i], members, Some(&found))?;
                for w in found.wanted.into_inner() {
                    if !members[i].methods.contains(&w) {
                        members[i].methods.push(w);
                        changed = true;
                    }
                }
                members[i].methods.sort_by_key(|&(k, _, field)| (k, field));
                for id in found.missing.into_inner() {
                    if !missing.contains(&id) {
                        missing.push(id);
                    }
                }
            }
            if !changed || !missing.is_empty() {
                return Ok(missing);
            }
        }
    }

    /// The methods `id`'s time function, already made, takes the cost of:
    /// remembered when it was made, or found again the same way.
    fn methods_of(&self, id: DefId, failing: bool) -> std::result::Result<Vec<Method>, Why> {
        if let Some(methods) = self.caches.time_methods.borrow().get(&(id, failing)) {
            // A memo keyed by a declaration: a hit is a read of it.
            crate::reads::note_row(stitchwort_core::globals::HashKey::Def(id));
            return Ok(methods.clone());
        }
        let ids: Vec<DefId> = match self.kernel.def(id).group() {
            Some(group) => group.to_vec(),
            None => vec![id],
        };
        let mut members = Vec::new();
        for &m in &ids {
            members.push(self.member(m, failing)?);
        }
        if !self.fix_methods(&mut members)?.is_empty() {
            return Err(format!(
                "`{}`'s callees' times aren't made",
                self.kernel.def(id).name()
            ));
        }
        let mut cache = self.caches.time_methods.borrow_mut();
        for m in &members {
            cache.insert((m.id, failing), m.methods.clone());
        }
        Ok(cache[&(id, failing)].clone())
    }

    /// If `id` is an interface's method (`Ord.compare`) or its record's own
    /// projection (`Ord.%compare`): the interface, the field, and whether a
    /// call of it is counted (a method is; a `.%` projection isn't).
    fn interface_member(&self, id: DefId) -> Option<(DataId, usize, bool)> {
        self.tables.interfaces_declaring(id).find_map(|(d, info)| {
            if let Some(field) = info.methods.iter().position(|m| *m == id) {
                Some((*d, field, true))
            } else {
                let field = info.projections.iter().position(|p| *p == id)?;
                Some((*d, field, false))
            }
        })
    }

    /// The type of field `field` of the dictionary `dict` of `iface arg`
    /// (both terms in the same context), with the number of arguments a
    /// call of it takes: its field type's arrows, which a cost function
    /// takes the same of.
    fn method_type(
        &self,
        iface: DataId,
        field: usize,
        arg: &Term,
        dict: &Term,
    ) -> std::result::Result<(Term, usize), Why> {
        let g = &self.ev();
        let method = self.tables.interfaces[&iface].methods[field];
        // `[a: Type] → [auto d: I a] → T`.
        let Term::Pi(_, _, _, rest, _) = self.kernel.def(method).ty().strip_loc() else {
            return Err("a method's type".into());
        };
        let Term::Pi(_, _, _, result, _) = rest.strip_loc() else {
            return Err("a method's type".into());
        };
        let dict = dict.shift(g, 1, 0).map_err(|d| d.to_string())?;
        let ty = (result.instantiate(g, &dict))
            .and_then(|t| t.instantiate(g, arg))
            .map_err(|d| d.to_string())?;
        let field_ty = &self.kernel.data(iface).ctors()[0].fields[field].1;
        let mut arrows = 0;
        let mut t = field_ty.strip_loc();
        while let Term::Pi(_, _, _, cod, _) = t {
            arrows += 1;
            t = cod.strip_loc();
        }
        Ok((ty, arrows))
    }

    /// The fields of the dictionary `dict`, if it computes to a record by
    /// unfolding instances and the definitions they are built with
    /// (`Ord.fromCompare`), without computing any field: so a field that
    /// is a named function stays that function, whose time is known.
    fn known_dictionary(&self, dict: &Term) -> Option<Vec<Rc<Term>>> {
        self.kernel.machine.budget.nesting("elaborator").ok()?;
        let g = &self.ev();
        let mut t = dict.clone();
        for _ in 0..64 {
            let (head, args) = spine(t.strip_loc());
            let args: Vec<Rc<Term>> = args.into_iter().map(|(a, _)| a.clone()).collect();
            let next = match head {
                Term::Ctor(_, _, fields) if args.is_empty() => return Some(fields.clone()),
                Term::Def(id) => {
                    let def = self.kernel.def(*id);
                    if def.proof() || args.len() != def.arity() {
                        return None;
                    }
                    let whole = def.computing_body()?;
                    if whole.count_lams() < args.len() {
                        return None;
                    }
                    // A lambda argument is put in with its parameter's
                    // type: in the body it may be applied (`key x` in
                    // `Ord.byKey`), and the kernel can't infer the type of
                    // a bare lambda applied in place, so a cost that keeps
                    // that call wouldn't check.
                    let mut ty = def.ty().clone();
                    let mut args = args;
                    for a in &mut args {
                        let Term::Pi(_, _, dom, cod, _) = ty.strip_loc() else {
                            return None;
                        };
                        let next = cod.instantiate(g, a).ok()?;
                        if matches!(a.strip_loc(), Term::Lam(..)) {
                            *a = Rc::new(Term::Ann(a.clone(), dom.clone()));
                        }
                        ty = next;
                    }
                    // The last parameter first: argument `j` is outside
                    // the `j` parameters before it, still bound.
                    let mut body = whole.peel_lams(args.len()).clone();
                    for (j, a) in args.iter().enumerate().rev() {
                        body = body.instantiate(g, &a.shift(g, j, 0).ok()?).ok()?;
                    }
                    body
                }
                Term::Let(_, _, v, b, _, _) if args.is_empty() => b.instantiate(g, v).ok()?,
                Term::Lam(_, _, b, _) if !args.is_empty() => {
                    let body = b.instantiate(g, &args[0]).ok()?;
                    args[1..].iter().fold(body, |f, a| {
                        Term::App(Rc::new(f), a.clone(), Icit::Explicit)
                    })
                }
                Term::Proj(_, i, r) if args.is_empty() => {
                    Term::clone(self.known_dictionary(r)?.get(*i)?)
                }
                _ => return None,
            };
            t = next;
        }
        None
    }
}

/// The names of `m`'s methods' cost parameters: `compareTime`, or with the
/// dictionary's name first where two dictionaries' methods share a field
/// name (`ordACompareTime`).
fn method_names(e: &Elaborator, m: &Member) -> Vec<Name> {
    let field_name = |&(_, iface, field): &Method| -> String {
        e.kernel.data(iface).ctors()[0].fields[field].0.to_string()
    };
    m.methods
        .iter()
        .map(|method| {
            let f = field_name(method);
            let shared = (m.methods.iter())
                .filter(|other| field_name(other) == f)
                .count()
                > 1;
            let mut chars = f.chars();
            let name = match chars.next() {
                Some(c) if shared => format!(
                    "{}{}{}Time",
                    m.params[method.0].0,
                    c.to_uppercase(),
                    chars.as_str()
                ),
                _ => format!("{f}Time"),
            };
            name.into()
        })
        .collect()
}

impl Elaborator {
    /// The effect-row parameters of `m` (`[e: Effects]`) and its divergence
    /// indices, by position, each with the constant a pure use gives it
    /// (the empty row, and `Total`) and whether it is a row.
    fn row_constants(&self, m: &Member) -> Vec<(usize, Term, bool)> {
        let registry = self.kernel.env.registry();
        let constants = [
            (
                registry.data(Builtin::Row),
                registry.ctor(Builtin::RowEmpty),
            ),
            (
                registry.data(Builtin::Divergence),
                registry.ctor(Builtin::DivTotal),
            ),
        ];
        let mut out = Vec::new();
        for (k, (_, _, ty, _)) in m.params.iter().enumerate() {
            if let Term::Data(d, args) = ty.strip_loc()
                && args.is_empty()
                && let Some(at) = (constants.iter()).position(|(data, _)| *data == Some(*d))
                && let (_, Some((cd, ci))) = constants[at]
            {
                out.push((k, Term::Ctor(cd, ci, Vec::new()), at == 0));
            }
        }
        out
    }

    /// `term`, in a context whose `at` innermost variables follow `m`'s
    /// parameters, with each row parameter its pure constant
    /// ([`Self::row_constants`]): a pure use, as the runtimes specialise it
    /// (`crates/rt/src/specialise.rs`). So the time of an effect-polymorphic
    /// definition is its time with pure callbacks, and its row eliminators
    /// are their pure reducts ([`Walk::row_glue_cost`]): `let x := comp`
    /// is typed because `comp`'s `{e} b` is then `b`. `k_end` is how many of
    /// the parameters are in scope (all of them in the body).
    fn pure_rows(
        &self,
        m: &Member,
        term: Term,
        at: usize,
        k_end: usize,
    ) -> std::result::Result<Term, Why> {
        let mut term = term;
        for (k, value, row) in self.row_constants(m) {
            // `f.failTime` keeps its rows: it is used at rows that can only
            // fail, and is `f.time` at the empty one.
            if k >= k_end || (row && m.failing) {
                continue;
            }
            let ix = at + (k_end - 1 - k);
            term = (term.replace_free(&self.ev(), ix, &value))
                .map_err(|d| d.to_string())?
                .ok_or_else(|| {
                    format!(
                        "it matches on its effect row or divergence index `{}`",
                        m.params[k].0
                    )
                })?;
        }
        Ok(term)
    }
}

impl Elaborator {
    /// [`pure_glue_rows`], for the audit's tests: which of `args` are rows,
    /// or why a call of the eliminator `id` on them isn't free.
    // Depth: none; this calls the free function `pure_glue_rows`, which
    // doesn't call itself (a loop over `args`).
    pub fn pure_glue_rows(
        &self,
        id: DefId,
        args: &[&Term],
    ) -> std::result::Result<Vec<bool>, String> {
        let rows = pure_glue_rows(self, id, args, &|_| false)?;
        Ok(rows.into_iter().map(|r| r != RowArg::Value).collect())
    }
}

/// What an argument of an effect-row eliminator is ([`pure_glue_rows`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RowArg {
    /// Not a row or a divergence index.
    Value,
    /// The empty row, or `Total`.
    Pure,
    /// A row whose abilities can only fail ([`Elaborator::failing_ops`]),
    /// or, in `f.failTime`, `f`'s own row parameter.
    Failing,
}

/// For a call of the effect-row eliminator `id` on `args`, which of them are
/// its rows and divergence indices; an error unless it is applied to
/// exactly its parameters with each divergence index `Total` and each row
/// the empty one or one that can only fail (`own_row` says which variables
/// are rows of that kind). At the empty row an eliminator is free, as the
/// runtimes specialise it; at a failing row (D3880) it does work of its own
/// at run time (`bindIn` is `Effect.bind`), but a bounded amount per call,
/// so it is charged as free there too, which is right up to a constant
/// factor ([`Walk::row_glue_cost`]).
fn pure_glue_rows(
    e: &Elaborator,
    id: DefId,
    args: &[&Term],
    own_row: &dyn Fn(&Term) -> bool,
) -> std::result::Result<Vec<RowArg>, Why> {
    let def = e.kernel.def(id);
    let name = def.name();
    if args.len() != def.arity() {
        return Err(format!(
            "it applies `{name}` to {} arguments where it takes {}",
            args.len(),
            def.arity()
        ));
    }
    let registry = e.kernel.env.registry();
    let pure = [
        (
            registry.data(Builtin::Row),
            registry.ctor(Builtin::RowEmpty),
        ),
        (
            registry.data(Builtin::Divergence),
            registry.ctor(Builtin::DivTotal),
        ),
    ];
    let mut ty = def.ty().strip_loc();
    let mut rows = Vec::new();
    for (k, arg) in args.iter().enumerate() {
        let Term::Pi(_, _, dom, cod, _) = ty else {
            return Err(format!(
                "it applies `{name}` to more arguments than its type has"
            ));
        };
        let expected = match dom.strip_loc() {
            Term::Data(d, _) => pure.iter().find(|(data, _)| *data == Some(*d)),
            _ => None,
        };
        let kind = match expected {
            None => RowArg::Value,
            Some((data, ctor)) => {
                let is_pure = matches!(
                    (arg.strip_loc(), ctor),
                    (Term::Ctor(d, c, xs), Some((cd, ci))) if d == cd && c == ci && xs.is_empty()
                );
                let is_row = *data == registry.data(Builtin::Row);
                let failing = is_row
                    && (own_row(arg)
                        || matches!(arg.strip_loc(), Term::Ctor(d, c, xs)
                            if registry.ctor(Builtin::RowOps) == Some((*d, *c))
                                && xs.len() == 2
                                && e.failing_ops(&xs[0], &xs[1])));
                if is_pure {
                    RowArg::Pure
                } else if failing {
                    RowArg::Failing
                } else {
                    return Err(format!(
                        "it applies `{name}` at an effect row or divergence index that isn't the \
                         pure one or a row that can only fail (argument {}), where it does work \
                         of its own",
                        k + 1
                    ));
                }
            }
        };
        rows.push(kind);
        ty = cod.strip_loc();
    }
    Ok(rows)
}

/// Whether `run`, the run body of `name` (of `arity` parameters), calls its
/// own `name.%step`: `name` is a `decreasing` definition (as
/// `reference::runs_step` tells it).
pub(crate) fn runs_step(name: &str, arity: usize, run: &Term, g: &stitchwort_core::Kernel) -> bool {
    let mut head = run.peel_lams(arity);
    while let Term::App(f, _, _) | Term::Loc(_, f) = head {
        head = f;
    }
    let step = format!("{name}.%step");
    matches!(head, Term::Def(id) if &**g.def(*id).name() == step.as_str())
}

/// Whether a parameter's type is a function's: a `Pi` that ends in data,
/// not a type former (`Type → Type`).
pub(crate) fn is_function(ty: &Term) -> bool {
    let mut t = ty.strip_loc();
    let mut arrows = 0;
    while let Term::Pi(_, _, _, cod, _) = t {
        arrows += 1;
        t = cod.strip_loc();
    }
    arrows > 0 && !matches!(t, Term::Sort(_))
}

/// Which of the first `n` parameters of a definition of type `ty` are
/// proofs.
fn proof_params(ty: &Term, n: usize) -> Vec<bool> {
    let mut out = Vec::with_capacity(n);
    let mut t = ty.strip_loc();
    while out.len() < n {
        match t {
            Term::Pi(_, _, _, cod, mark) => {
                out.push(mark.is_proof());
                t = cod.strip_loc();
            }
            _ => out.push(false),
        }
    }
    out
}

/// `ty`, a `Pi`, with its final codomain replaced by `nat` (closed).
fn with_codomain(ty: &Term, nat: &Term) -> Term {
    let mut binders = Vec::new();
    let mut t = ty.strip_loc();
    while let Term::Pi(x, i, dom, cod, mark) = t {
        binders.push((x, i, dom, mark));
        t = cod.strip_loc();
    }
    binders
        .into_iter()
        .rev()
        .fold(nat.clone(), |cod, (x, i, dom, mark)| {
            Term::Pi(x.clone(), *i, dom.clone(), Rc::new(cod), *mark)
        })
}

/// `ty` with what follows its first `arrows` arrows replaced by `nat`
/// (closed): the type of a cost function for a call with that many
/// arguments.
fn with_codomain_after(ty: &Term, arrows: usize, nat: &Term) -> Term {
    let mut binders = Vec::new();
    let mut t = ty.strip_loc();
    while binders.len() < arrows {
        let Term::Pi(x, i, dom, cod, mark) = t else {
            break;
        };
        binders.push((x, i, dom, mark));
        t = cod.strip_loc();
    }
    binders
        .into_iter()
        .rev()
        .fold(nat.clone(), |cod, (x, i, dom, mark)| {
            Term::Pi(x.clone(), *i, dom.clone(), Rc::new(cod), *mark)
        })
}

/// The head and arguments of an application, locations and annotations
/// peeled off the head.
pub(crate) fn spine(term: &Term) -> (&Term, Vec<(&Rc<Term>, Icit)>) {
    let mut args = Vec::new();
    let mut head = term;
    loop {
        match head {
            Term::Loc(_, t) | Term::Ann(t, _) => head = t,
            Term::App(f, a, icit) => {
                args.push((a, *icit));
                head = f;
            }
            _ => break,
        }
    }
    args.reverse();
    (head, args)
}

/// The head of the application `term` with `n` arguments if it is an
/// annotated lambda of exactly `n` parameters whose type has exactly `n`
/// arrows: its parameters, body and type.
#[allow(clippy::type_complexity)]
fn annotated_lambda(term: &Term, n: usize) -> Option<(Vec<(Name, Icit, ProofMark)>, &Term, &Term)> {
    let mut head = term;
    loop {
        match head {
            Term::Loc(_, t) => head = t,
            Term::App(f, _, _) => head = f,
            _ => break,
        }
    }
    let Term::Ann(lam, ty) = head else {
        return None;
    };
    let mut names = Vec::new();
    let mut body = lam.strip_loc();
    while let Term::Lam(x, i, b, mark) = body {
        names.push((x.clone(), *i, *mark));
        body = b.strip_loc();
    }
    let mut arrows = 0;
    let mut t = ty.strip_loc();
    while let Term::Pi(_, _, _, cod, _) = t {
        arrows += 1;
        t = cod.strip_loc();
    }
    (n > 0 && names.len() == n && arrows == n).then_some((names, body, ty))
}

/// One level of a walk over a term or down a chain of callees: refused
/// once the walk has used the stack it may.
fn nesting(e: &Elaborator) -> std::result::Result<(), Why> {
    (e.kernel.machine.budget)
        .nesting(PASS)
        .map_err(|r| r.to_string())
}

const PASS: &str = "time function derivation";

/// The definitions that are the leaves of `tree` (the function values an
/// eta-expanded definition applies, `bump` in `def f: Nat → Nat := bump`),
/// which [`collect_callees`] records only as `bare` (made if possible, as
/// it may be passed as a function); a leaf is called on the eta
/// parameters, so its time is needed, and the reason if it can't be made.
fn collect_leaf_heads(
    e: &Elaborator,
    tree: &Term,
    out: &mut Vec<(DefId, bool)>,
) -> std::result::Result<(), Why> {
    nesting(e)?;
    match tree {
        Term::Loc(_, t) => collect_leaf_heads(e, t, out),
        Term::Case(_, _, branches) => {
            for b in branches.iter().filter_map(|b| b.body.as_ref()) {
                collect_leaf_heads(e, b, out)?;
            }
            Ok(())
        }
        Term::NumCase(_, arms, default) => {
            for a in arms.iter() {
                collect_leaf_heads(e, &a.body, out)?;
            }
            collect_leaf_heads(e, default, out)
        }
        leaf => {
            if let (Term::Def(id), args) = spine(leaf)
                && e.charged_by_time(*id)
            {
                let key = (*id, at_failing_row(e, *id, &args));
                if !out.contains(&key) {
                    out.push(key);
                }
            }
            Ok(())
        }
    }
}

/// Whether a call of `id` on `args` passes it a row that isn't the empty
/// one: it is then charged by `id.failTime` ([`pure_glue_rows`] and
/// [`Walk::callee`] check the row is one that can only fail).
fn at_failing_row(e: &Elaborator, id: DefId, args: &[(&Rc<Term>, Icit)]) -> bool {
    let registry = e.kernel.env.registry();
    let (row, empty) = (
        registry.data(Builtin::Row),
        registry.ctor(Builtin::RowEmpty),
    );
    let mut ty = e.kernel.def(id).ty().strip_loc();
    for (arg, _) in args {
        let Term::Pi(_, _, dom, cod, _) = ty else {
            return false;
        };
        if matches!(dom.strip_loc(), Term::Data(d, xs) if Some(*d) == row && xs.is_empty())
            && !matches!(arg.strip_loc(), Term::Ctor(d, c, xs) if Some((*d, *c)) == empty && xs.is_empty())
        {
            return true;
        }
        ty = cod.strip_loc();
    }
    false
}

/// The head of `… ≤ g …` at the end of a theorem's statement: `g`.
fn claimed_time(statement: &Term) -> Option<DefId> {
    let mut t = statement.strip_loc();
    while let Term::Pi(_, _, _, cod, _) = t {
        t = cod.strip_loc();
    }
    // `a ≤ b` is a proposition of its own, which unfolds to `Nat.leq a b =
    // True`: either form.
    let le = match t {
        Term::Eq(_, le, _) => le.strip_loc(),
        t => t,
    };
    let (_, args) = spine(le);
    let (rhs, _) = args.last()?;
    match spine(rhs.strip_loc()).0 {
        Term::Def(id) => Some(*id),
        _ => None,
    }
}

/// A term with its locations and type annotations peeled.
fn peel_ann(mut term: &Term) -> &Term {
    while let Term::Loc(_, t) | Term::Ann(t, _) = term {
        term = t;
    }
    term
}

/// The `Quot.lift` a body with a declared time computes with, if any: one
/// at most, outside every binder, so that its quotient is a term in the
/// parameters that the time's proof can name.
fn find_lift(body: &Term) -> std::result::Result<Option<Lift>, Why> {
    let mut found = None;
    for (t, under) in body.subterms() {
        let Term::Quot(QuotForm::Lift, args, erased, mark) = t else {
            continue;
        };
        if *erased || mark.is_proof() {
            continue;
        }
        if under > 0 || found.is_some() {
            return Err(
                "a declared time covers one `Quot.lift`, outside every `match`, `let` and lambda"
                    .into(),
            );
        }
        found = Some(Lift {
            ty: Term::clone(&args[0]),
            rel: Term::clone(&args[1]),
            quot: Term::clone(&args[5]),
        });
    }
    Ok(found)
}

/// Every definition at the head of an application in `term`, with whether
/// it is called at a row that isn't the empty one ([`at_failing_row`]);
/// and in `bare`, every definition named without arguments, which may be
/// passed as a function ([`Walk::named_cost_function`]).
fn collect_callees(
    e: &Elaborator,
    term: &Term,
    out: &mut Vec<(DefId, bool)>,
    bare: &mut Vec<DefId>,
) -> std::result::Result<(), Why> {
    nesting(e)?;
    if let Term::App(..) = term.strip_loc() {
        let (head, args) = spine(term.strip_loc());
        if let Term::Def(id) = head {
            let key = (*id, at_failing_row(e, *id, &args));
            if !out.contains(&key) {
                out.push(key);
            }
        }
        for (a, _) in args {
            collect_callees(e, a, out, bare)?;
        }
        if !matches!(head, Term::Def(_)) {
            collect_callees(e, head, out, bare)?;
        }
        return Ok(());
    }
    match term {
        Term::Loc(_, t) | Term::Ann(t, _) | Term::Lam(_, _, t, _) | Term::Proj(_, _, t) => {
            collect_callees(e, t, out, bare)?
        }
        Term::Ctor(_, _, args) | Term::Quot(_, args, _, _) => {
            for a in args.iter() {
                collect_callees(e, a, out, bare)?;
            }
        }
        Term::Let(_, _, v, b, _, _) => {
            collect_callees(e, v, out, bare)?;
            collect_callees(e, b, out, bare)?;
        }
        Term::J(_, base, _, _) => collect_callees(e, base, out, bare)?,
        Term::Case(_, _, branches) => {
            for b in branches.iter().filter_map(|b| b.body.as_ref()) {
                collect_callees(e, b, out, bare)?;
            }
        }
        Term::NumCase(_, arms, default) => {
            for a in arms.iter() {
                collect_callees(e, &a.body, out, bare)?;
            }
            collect_callees(e, default, out, bare)?;
        }
        Term::Def(id) if !bare.contains(id) => bare.push(*id),
        _ => {}
    }
    Ok(())
}

/// Builds one member's time function's tree. Depth `d` is the binders
/// below the tree's root (fields, `let`s, lambdas); at the root are the
/// `n` original parameters, the eta parameters ([`Member::eta`]), and then
/// the `c` cost parameters (functions', then methods').
struct Walk<'a> {
    e: &'a Elaborator,
    m: &'a Member,
    group: &'a [Member],
    n: usize,
    c: usize,
    /// Set while the group's methods are being found: what the walk needs
    /// is recorded there, and the terms it builds are thrown away.
    discovery: Option<&'a Discovery>,
    /// The walk is of a method's cost named in source (`M.cost`), outside
    /// any definition: its refusals are worded for that.
    outside: bool,
    /// The innermost source span around the term being walked, in the
    /// leaf or the case tree above it: with the callee, the key of a
    /// call's last-use verdict (`crate::consume`), as the counter keys it.
    span: std::cell::Cell<Option<Span>>,
    /// The types of the variables the walk has gone under, outermost
    /// first from the tree's root (binder `k` is at depth `k`): a `let`'s
    /// annotation or a `match` field's type, each in the context just
    /// before its binder. Shorter than the depth where a binder's type
    /// isn't known (a lambda's).
    binders: std::cell::RefCell<Vec<Option<Term>>>,
    /// Set where a copy's charge was refused because a type wasn't known:
    /// [`Self::method_cost`] then works out its parameters' types.
    untyped: std::cell::Cell<bool>,
    /// The depths of the lists that the `match`es above the term being
    /// walked took out of arrays and texts ([`Self::list_read`]), and which.
    lists: std::cell::RefCell<Vec<(usize, DataId)>>,
}

impl Walk<'_> {
    /// Runs `f` under binders at depth `d`, `d + 1`, … with the given
    /// types, which are dropped again after. No more types than binders: one
    /// too many would be read as the type of a binder further in.
    fn under<T>(&self, d: usize, types: Vec<Option<Term>>, f: impl FnOnce() -> T) -> T {
        {
            let mut stack = self.binders.borrow_mut();
            stack.resize(d, None);
            stack.extend(types);
        }
        let result = f();
        self.binders.borrow_mut().truncate(d);
        result
    }

    /// The types of the fields a `match` branch on the variable `ix` at
    /// depth `d` binds, for the branch's constructor `ctor`, each in the
    /// context before its field: the type's parameters, then the fields before
    /// it (no field's type names the scrutinee's indices). `None`s where the
    /// scrutinee's type is not known.
    fn field_types(
        &self,
        ix: usize,
        data: DataId,
        ctor: usize,
        d: usize,
    ) -> std::result::Result<Vec<Option<Term>>, Why> {
        use stitchwort_core::value::{Value, eval, force};
        let decl = self.e.kernel.env.data(data);
        let fields = &decl.ctors()[ctor].fields;
        let none = || Ok(vec![None; fields.len()]);
        let Some(Value::Data(d2, args)) = self.type_value(&Term::Var(ix), d)? else {
            return none();
        };
        if d2 != data {
            return none();
        }
        let Some(params) = args.get(..decl.params().len()) else {
            return none();
        };
        let g = &self.e.ev();
        let level = self.level(d);
        let mut env: Vec<Value> = params.to_vec();
        let mut out = Vec::with_capacity(fields.len());
        for (i, (_, field_ty)) in fields.iter().enumerate() {
            let value = eval(g, &env, field_ty).map_err(|e| e.to_string())?;
            let value = force(g, value).map_err(|e| e.to_string())?;
            out.push(Some(
                crate::check::quote_internal(g, level + i, &value).map_err(|e| e.to_string())?,
            ));
            env.push(Value::var_unmarked(level + i));
        }
        Ok(out)
    }

    /// Whether the runtimes store a `data` as a buffer and its kernel form is
    /// a list, which they make when it is taken apart and read when it is
    /// built: an `Array` or a `Text`. (A `Bytes` is one too:
    /// [`Self::not_bytes`].) Every other built-in type is stored as its
    /// constructors are, or as a number.
    fn buffer(&self, data: DataId) -> bool {
        let registry = self.e.kernel.env.registry();
        registry.is_data(Builtin::Array, data) || registry.is_data(Builtin::Text, data)
    }

    /// Whether a `match` on a variable of `data` makes a list for its branch:
    /// one on an array or a text ([`Self::buffer`]) reads the list out as
    /// `array.toList` does (`lower.rs`, `ToList` and `MatchKind::Text`), if
    /// the branch uses it.
    ///
    /// Taking any other value apart makes nothing, and is free as the reads
    /// of the fields it binds are: a data type's fields are where they are,
    /// a `Nat`, an `Int`, a `Char`, a `Float` or a `Fin` is a number, tested
    /// and lessened by one step, and a function's body has a fixed number of
    /// `match`es on the way to a leaf, whose call is charged 1.
    fn list_read(&self, data: DataId, body: &Term) -> bool {
        self.buffer(data) && body.mentions(0)
    }

    /// What reading out the lists of [`Self::lists`] costs, at depth `d`.
    fn lists_cost(&self, d: usize) -> std::result::Result<Option<Term>, Why> {
        let lists = self.lists.borrow().clone();
        let registry = self.e.kernel.env.registry();
        lists.into_iter().try_fold(None, |cost, (at, data)| {
            let list = Term::Var(d - 1 - at);
            let copy = if registry.is_data(Builtin::Text, data) {
                self.text_copy(&list)?
            } else {
                self.array_copy(&list, &list, d)?
            };
            Ok(self.plus(cost, Some(copy)))
        })
    }

    fn tree(&self, term: &Term, d: usize) -> std::result::Result<Term, Why> {
        nesting(self.e)?;
        match term {
            Term::Loc(s, t) => {
                let outer = self.span.replace(Some(*s));
                let inner = self.tree(t, d);
                self.span.set(outer);
                Ok(Term::Loc(*s, Rc::new(inner?)))
            }
            Term::Case(ix, data, branches) => {
                self.not_bytes(*data)?;
                let branches = (branches.iter())
                    .enumerate()
                    .map(|(c, b)| {
                        Ok(Branch {
                            names: b.names.clone(),
                            body: match &b.body {
                                Some(body) => {
                                    let types = self.field_types(*ix, *data, c, d)?;
                                    let inner = d + b.names.len();
                                    let read = self.list_read(*data, body);
                                    if read {
                                        self.lists.borrow_mut().push((d, *data));
                                    }
                                    let time = self.under(d, types, || self.tree(body, inner));
                                    if read {
                                        self.lists.borrow_mut().pop();
                                    }
                                    Some(Rc::new(time?))
                                }
                                None => None,
                            },
                        })
                    })
                    .collect::<std::result::Result<Vec<_>, Why>>()?;
                Ok(Term::Case(*ix, *data, branches.into()))
            }
            Term::NumCase(ix, arms, default) => {
                let arms = (arms.iter())
                    .map(|a| {
                        Ok(NumArm {
                            value: a.value.clone(),
                            body: Rc::new(self.tree(&a.body, d)?),
                        })
                    })
                    .collect::<std::result::Result<Vec<_>, Why>>()?;
                Ok(Term::NumCase(
                    *ix,
                    arms.into(),
                    Rc::new(self.tree(default, d)?),
                ))
            }
            leaf if self.m.wrapper => {
                let lists = self.lists_cost(d)?;
                Ok(self.plus(lists, Some(self.wrapper_leaf(leaf, d)?)).unwrap())
            }
            leaf => {
                // The eta parameters, applied: the cost of the function
                // value's call on them (`g ∘ h` applied is a call of `∘`).
                let e = self.m.eta.len();
                let applied = (self.m.eta.iter().enumerate()).fold(
                    leaf.clone(),
                    |f, (i, (_, icit, _, _))| {
                        let x = Term::Var(d + self.c + (e - 1 - i));
                        Term::App(Rc::new(f), Rc::new(x), *icit)
                    },
                );
                let cost = self.plus(self.lists_cost(d)?, self.cost(&applied, d)?);
                Ok(if self.m.counted {
                    self.plus(Some(number(1)), cost).unwrap()
                } else {
                    cost.unwrap_or_else(|| number(0))
                })
            }
        }
    }

    /// A `decreasing` wrapper's leaf, `f.%go fuel x… proof`: its fuelled
    /// helper's time on the same arguments. The fuel's measure isn't
    /// charged: at run time `f` runs its step directly.
    fn wrapper_leaf(&self, leaf: &Term, d: usize) -> std::result::Result<Term, Why> {
        let (head, args) = spine(leaf.strip_loc());
        let Term::Def(go) = head else {
            return Err("its `decreasing` body isn't a call of its fuelled helper".into());
        };
        let Callee::Time(time, functions, methods) = self.callee(*go, &args, d)? else {
            return Err("its `decreasing` body isn't a call of its fuelled helper".into());
        };
        if !functions.is_empty() {
            return Err("its fuelled helper takes a function".into());
        }
        let mut call = (args.iter()).fold(Term::Def(time), |f, (a, icit)| {
            Term::App(Rc::new(f), (*a).clone(), *icit)
        });
        for (k, iface, field) in methods {
            let given = self.method_cost(iface, field, args[k].0, d)?;
            call = Term::App(Rc::new(call), Rc::new(given), Icit::Explicit);
        }
        Ok(call)
    }

    /// How a call of `id` on `args` (at depth `d`) is charged.
    fn callee(
        &self,
        id: DefId,
        args: &[(&Rc<Term>, Icit)],
        d: usize,
    ) -> std::result::Result<Callee, Why> {
        let g = &self.e.kernel;
        let def = g.def(id);
        if def.proof() || (def.arity() == 0 && !self.e.charged_by_time(id)) {
            return Ok(Callee::Free);
        }
        if g.env.builtins().has_native(id) {
            // A native `if` glue's work is the test the runtime makes,
            // charged where the test is computed.
            if g.env.is_if_glue(id) {
                return Ok(Callee::Free);
            }
            return Ok(Callee::Native);
        }
        // A runtime native's trusted time: its definition isn't walked.
        if let Some(time) = self.e.declared_time(id)
            && self.e.native_owner(id)
        {
            return Ok(Callee::Time(time, Vec::new(), Vec::new()));
        }
        if let Some(m) = self.group.iter().find(|m| m.id == id) {
            return Ok(Callee::Time(
                m.time.unwrap(),
                m.functions.clone(),
                m.methods.clone(),
            ));
        }
        let failing = at_failing_row(self.e, id, args);
        if failing {
            self.check_call_rows(id, args, d)?;
        }
        match self.e.scope.get(&self.e.time_key(id, failing)) {
            Some((Global::Def(t), _)) => {
                let functions = (self.e.member(id, failing)?).functions;
                Ok(Callee::Time(t, functions, self.e.methods_of(id, failing)?))
            }
            _ => match self.discovery {
                // Reached through a known instance's method, which the
                // definition doesn't name: made before the walk is repeated.
                Some(found) if self.e.charged_by_time(id) => {
                    found.missing.borrow_mut().push(id);
                    Ok(Callee::Free)
                }
                _ => Err(format!("`{}`'s time isn't made", def.name())),
            },
        }
    }

    /// Refuses a call of `id` at a row that may resume or a divergence
    /// index that isn't `Total`: `id.failTime` counts only at rows that can
    /// only fail.
    fn check_call_rows(
        &self,
        id: DefId,
        args: &[(&Rc<Term>, Icit)],
        d: usize,
    ) -> std::result::Result<(), Why> {
        let e = self.e;
        let registry = e.kernel.env.registry();
        let name = e.kernel.def(id).name();
        let mut ty = e.kernel.def(id).ty().strip_loc();
        for (k, (arg, _)) in args.iter().enumerate() {
            let Term::Pi(_, _, dom, cod, _) = ty else {
                break;
            };
            let arg = arg.strip_loc();
            let ok = match dom.strip_loc() {
                Term::Data(t, xs) if xs.is_empty() && Some(*t) == registry.data(Builtin::Row) => {
                    self.own_row(arg, d)
                        || matches!(arg, Term::Ctor(dd, c, xs)
                            if registry.ctor(Builtin::RowEmpty) == Some((*dd, *c)) && xs.is_empty())
                        || matches!(arg, Term::Ctor(dd, c, xs)
                            if registry.ctor(Builtin::RowOps) == Some((*dd, *c))
                                && xs.len() == 2
                                && e.failing_ops(&xs[0], &xs[1]))
                }
                Term::Data(t, xs)
                    if xs.is_empty() && Some(*t) == registry.data(Builtin::Divergence) =>
                {
                    matches!(arg, Term::Ctor(dd, c, xs)
                        if registry.ctor(Builtin::DivTotal) == Some((*dd, *c)) && xs.is_empty())
                }
                _ => true,
            };
            if !ok {
                return Err(format!(
                    "it calls `{name}` at an effect row or divergence index (argument {}) that \
                     isn't the pure one or a row that can only fail",
                    k + 1
                ));
            }
            ty = cod.strip_loc();
        }
        Ok(())
    }

    /// Whether `term` at depth `d` is one of this member's own row
    /// parameters, in `f.failTime` (where they stand for rows that can only
    /// fail).
    fn own_row(&self, term: &Term, d: usize) -> bool {
        let Term::Var(ix) = term.strip_loc() else {
            return false;
        };
        self.m.failing
            && self.param(*ix, d).is_some_and(|k| {
                (self.e.row_constants(self.m).iter()).any(|(at, _, row)| *at == k && *row)
            })
    }

    fn plus(&self, a: Option<Term>, b: Option<Term>) -> Option<Term> {
        match (a, b) {
            (None, b) => b,
            (a, None) => a,
            (Some(a), Some(b)) => {
                let add = self.e.kernel.env.registry().def(Builtin::Add)?;
                Some(Term::App(
                    Rc::new(Term::App(
                        Rc::new(Term::Def(add)),
                        Rc::new(a),
                        Icit::Explicit,
                    )),
                    Rc::new(b),
                    Icit::Explicit,
                ))
            }
        }
    }

    /// Which original parameter variable `ix` at depth `d` is, if it is
    /// one.
    fn param(&self, ix: usize, d: usize) -> Option<usize> {
        let r = (ix.checked_sub(d)?)
            .checked_sub(self.c)?
            .checked_sub(self.m.eta.len())?;
        (r < self.n).then(|| self.n - 1 - r)
    }

    /// The eta parameter ([`Member::eta`]) that variable `ix` is at depth `d`.
    fn eta_param(&self, ix: usize, d: usize) -> Option<usize> {
        let r = ix.checked_sub(d)?.checked_sub(self.c)?;
        self.m.eta.len().checked_sub(r + 1)
    }

    /// The cost parameter of original parameter `k`, at depth `d`.
    fn cost_var(&self, k: usize, d: usize) -> Option<Term> {
        let j = self.m.functions.iter().position(|&f| f == k)?;
        Some(Term::Var(d + self.c - 1 - j))
    }

    /// The cost function of a call of field `field` of the dictionary
    /// `dict`, of interface `iface`, at depth `d`. For a dictionary
    /// parameter, its method's cost parameter (wanted, while discovering).
    /// For a known instance, a lambda over the method's arguments returning
    /// the cost of the field applied to them: its named function's time, a
    /// lambda's body's cost, or another dictionary's method's.
    fn method_cost(
        &self,
        iface: DataId,
        field: usize,
        dict: &Term,
        d: usize,
    ) -> std::result::Result<Term, Why> {
        let method_name = || {
            let name = self
                .e
                .kernel
                .def(self.e.tables.interfaces[&iface].methods[field])
                .name();
            name.to_string()
        };
        let unknown = || match self.outside {
            true => format!(
                "an instance this one is built from is a parameter or isn't known, so what \
                 its `{}` costs isn't known",
                method_name()
            ),
            false => format!(
                "it calls `{}` on a dictionary that isn't its parameter or a known instance",
                method_name()
            ),
        };
        if let Term::Var(ix) = dict.strip_loc() {
            let k = self.param(*ix, d).ok_or_else(unknown)?;
            let method = (k, iface, field);
            return match self.m.methods.iter().position(|w| *w == method) {
                Some(j) => Ok(Term::Var(d + self.c - 1 - (self.m.functions.len() + j))),
                None => match self.discovery {
                    Some(found) => {
                        found.wanted.borrow_mut().push(method);
                        Ok(number(0))
                    }
                    None => Err(format!("`{}`'s cost isn't a parameter", method_name())),
                },
            };
        }
        let fields = self.e.known_dictionary(dict).ok_or_else(unknown)?;
        let value = fields
            .get(field)
            .ok_or("a dictionary without the method's field")?;
        let field_ty = &self.e.kernel.data(iface).ctors()[0].fields[field].1;
        let mut binders = Vec::new();
        let mut t = field_ty.strip_loc();
        while let Term::Pi(x, i, _, cod, mark) = t {
            binders.push((x.clone(), *i, *mark));
            t = cod.strip_loc();
        }
        let m = binders.len();
        let value = value.shift(&self.e.ev(), m, 0).map_err(|d| d.to_string())?;
        // A field that is a function partly applied (`List.compare a ord`
        // in `List`'s instance) computed those arguments once, when the
        // dictionary was built, and they are charged there.
        let stored = match spine(&value) {
            (Term::Def(id), given) if given.len() < self.e.kernel.def(*id).arity() => given.len(),
            _ => 0,
        };
        let applied = (binders.iter().enumerate()).fold(value, |f, (j, (_, icit, _))| {
            Term::App(Rc::new(f), Rc::new(Term::Var(m - 1 - j)), *icit)
        });
        let walk = || {
            if stored > 0 && m > 0 {
                self.app_cost(&applied, d + m, stored)
            } else {
                self.cost(&applied, d + m)
            }
        };
        let outer = self.untyped.replace(false);
        let mut cost = self.under(d, vec![None; m], walk);
        // Few methods change an array, and only the copy's charge reads the
        // parameters' types, so they are worked out when it asks.
        if cost.is_err() && self.untyped.get() {
            let types = self.method_param_types(iface, field, dict, d)?;
            cost = self.under(d, first(types, m), walk);
        }
        self.untyped.set(outer);
        let cost = cost?.unwrap_or_else(|| number(0));
        Ok(binders
            .into_iter()
            .rev()
            .fold(cost, |b, (x, i, mark)| Term::Lam(x, i, Rc::new(b), mark)))
    }

    /// The types of the parameters of field `field` of the dictionary `dict`
    /// of `iface`, at depth `d`, each in the context before it; none where
    /// the dictionary's own type isn't known.
    fn method_param_types(
        &self,
        iface: DataId,
        field: usize,
        dict: &Term,
        d: usize,
    ) -> std::result::Result<Vec<Option<Term>>, Why> {
        use stitchwort_core::value::Value;
        let Some(Value::Data(data, args)) = self.type_value(dict, d)? else {
            return Ok(Vec::new());
        };
        let (true, Some(arg)) = (data == iface, args.first()) else {
            return Ok(Vec::new());
        };
        let arg = crate::check::quote_internal(&self.e.ev(), self.level(d), arg)
            .map_err(|e| e.to_string())?;
        let (ty, arrows) = self.e.method_type(iface, field, &arg, dict)?;
        let mut types = Vec::with_capacity(arrows);
        let mut ty = ty.strip_loc();
        while types.len() < arrows {
            let Term::Pi(_, _, dom, cod, _) = ty else {
                break;
            };
            types.push(Some((**dom).clone()));
            ty = cod.strip_loc();
        }
        Ok(types)
    }

    /// A call of an interface's method or projection on its dictionary and
    /// the method's arguments (`Ord.compare [k] ord x y`): the dictionary's
    /// and the arguments' calls, one for the method if it is counted (its
    /// `.%` projection isn't), and the cost of the field on the arguments.
    fn method_call_cost(
        &self,
        (iface, field, counted): (DataId, usize, bool),
        args: &[(&Rc<Term>, Icit)],
        d: usize,
    ) -> std::result::Result<Option<Term>, Why> {
        let (ty, arrows) = self.e.method_type(iface, field, args[0].0, args[1].0)?;
        let rest = &args[2..];
        if rest.len() != arrows {
            return Err(format!(
                "it applies a dictionary's method to {} arguments where it takes {arrows}",
                rest.len()
            ));
        }
        let given = self.method_cost(iface, field, args[1].0, d)?;
        let given = match given {
            Term::Lam(..) => Term::Ann(
                Rc::new(given),
                Rc::new(with_codomain_after(&ty, arrows, &self.e.nat()?)),
            ),
            other => other,
        };
        let call = rest.iter().fold(given, |f, (a, icit)| {
            Term::App(Rc::new(f), (*a).clone(), *icit)
        });
        let args_cost = self.costs(args[1..].iter().map(|(a, _)| &***a), d)?;
        let own = counted.then(|| number(1));
        Ok(self.plus(args_cost, self.plus(own, Some(call))))
    }

    /// The calls a strict evaluation of `term` makes, at depth `d`: `None`
    /// for none.
    fn cost(&self, term: &Term, d: usize) -> std::result::Result<Option<Term>, Why> {
        nesting(self.e)?;
        let registry = self.e.kernel.env.registry();
        if let Term::Proj(data, ..) | Term::Ctor(data, ..) = term {
            self.not_bytes(*data)?;
        }
        match term {
            // An array's list, read out: the runtimes copy it.
            Term::Proj(data, 0, t) if registry.is_data(Builtin::Array, *data) => {
                let copy = self.array_copy(term, t, d)?;
                Ok(self.plus(self.cost(t, d)?, Some(copy)))
            }
            // An array built from a list: the runtimes copy it in.
            Term::Ctor(data, 0, args)
                if registry.is_data(Builtin::Array, *data) && args.len() == 1 =>
            {
                let copy = self.array_copy(&args[0], &args[0], d)?;
                Ok(self.plus(self.cost(&args[0], d)?, Some(copy)))
            }
            // A text's characters, read out, and a text built from a list:
            // the same, but one written out in full is made when the program
            // is compiled.
            Term::Proj(data, 0, t) if registry.is_data(Builtin::Text, *data) => {
                let copy = self.text_copy(term)?;
                Ok(self.plus(self.cost(t, d)?, Some(copy)))
            }
            Term::Ctor(data, 0, args)
                if registry.is_data(Builtin::Text, *data)
                    && args.len() == 1
                    && args[0].literal_text().is_none() =>
            {
                let copy = self.text_copy(&args[0])?;
                Ok(self.plus(self.cost(&args[0], d)?, Some(copy)))
            }
            Term::Loc(s, t) => {
                let outer = self.span.replace(Some(*s));
                let cost = self.cost(t, d);
                self.span.set(outer);
                cost
            }
            Term::Ann(t, _) | Term::Proj(_, _, t) => self.cost(t, d),
            Term::Var(_)
            | Term::Def(_)
            | Term::Data(..)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Pi(..)
            | Term::Eq(..)
            | Term::Refl
            | Term::Meta(_) => Ok(None),
            Term::Ctor(_, _, args) => self.costs(args.iter().map(|a| &**a), d),
            Term::J(_, base, _, mark) => {
                if mark.is_proof() {
                    Ok(None)
                } else {
                    self.cost(base, d)
                }
            }
            Term::Let(x, ty, v, b, _, mark) => {
                let value = if mark.is_proof() {
                    None
                } else {
                    self.cost(v, d)?
                };
                let rest = self
                    .under(d, vec![Some((**ty).clone())], || self.cost(b, d + 1))?
                    .map(|b| Term::let_(x.clone(), (**ty).clone(), (**v).clone(), b));
                Ok(self.plus(value, rest))
            }
            // Building a closure is free; calling it is charged where it is
            // called, which must be through a function parameter with a cost
            // parameter (else that call is refused): so a lambda stored in
            // data or in a proof costs nothing here and is never lost.
            Term::Lam(..) => Ok(None),
            Term::Quot(_, _, erased, mark) if *erased || mark.is_proof() => Ok(None),
            Term::Quot(QuotForm::Mk, args, _, _) => self.cost(&args[2], d),
            Term::Quot(QuotForm::Lift, args, _, _) if self.m.lift.is_some() && d == 0 => {
                // The lifted function on the representative `r`, bound
                // just outside the tree, under `same`.
                let r = d + 1;
                let applied = match peel_ann(&args[3]) {
                    Term::Lam(_, _, body, _) => body
                        .instantiate_var(&self.e.ev(), r)
                        .map_err(|d| d.to_string())?,
                    f => Term::App(Rc::new(f.clone()), Rc::new(Term::Var(r)), Icit::Explicit),
                };
                let quot = self.cost(&args[5], d)?;
                Ok(self.plus(quot, self.cost(&applied, d)?))
            }
            Term::Quot(QuotForm::Lift, ..) => Err(
                "it computes with a quotient, whose representative the runtime chooses: declare \
                 its time as a bound with its proof (`@[time \"f\"]`, docs/syntax.md, \
                 \"Declared times\")"
                    .into(),
            ),
            Term::Quot(..) => Ok(None),

            Term::Case(..) | Term::NumCase(..) => {
                Err("a `case` below a leaf of its case tree".into())
            }
            Term::App(..) => self.app_cost(term, d, 0),
        }
    }

    /// Refuses a time for code that builds a `Bytes` from its list or takes
    /// one apart. The runtimes store a `Bytes` as a buffer: both are a copy
    /// there, and `Bytes`' operations are natives whose cost isn't their
    /// definitions' on the list (`length` is one step, not one a byte), so
    /// a time derived from the definitions would bound another program.
    /// Until `Bytes` has trusted times as `Array` has, nothing that reaches
    /// its list has a time (every `Bytes` operation's definition does).
    fn not_bytes(&self, data: DataId) -> std::result::Result<(), Why> {
        if self.e.kernel.env.registry().is_data(Builtin::Bytes, data) {
            return Err(
                "it builds a `Bytes` or reads its bytes, and what `Bytes` costs when it runs (a \
                 buffer, with native operations) isn't what its definitions on a list cost: \
                 `Bytes` has no times yet"
                    .into(),
            );
        }
        Ok(())
    }

    /// What copying the list `list` between an array and its list costs,
    /// `list.length + 1`, as the runtimes' `FromList` and `ToList` do
    /// (`crates/rt/src/natives.rs`) and the counter charges. `typed` is
    /// the array or list whose element type `List.length` is taken at. A
    /// list written out whose element type can't be read off (`Array.empty`'s
    /// `[]`) is counted here instead.
    fn array_copy(&self, list: &Term, typed: &Term, d: usize) -> std::result::Result<Term, Why> {
        if let Some(elem) = self.elem_type(typed, d)? {
            return self.list_copy(list, elem);
        }
        match self.written_length(list) {
            Some(n) => Ok(number(n + 1)),
            None => Err(
                "it builds an array, or reads an array's `toList`, whose element type the time \
                 function can't name: the copy's cost \
                 needs it"
                    .into(),
            ),
        }
    }

    /// How many elements `list` has, if all of its cells are written out.
    fn written_length(&self, list: &Term) -> Option<u32> {
        let data = self.e.kernel.env.registry().data(Builtin::List)?;
        let (mut list, mut n) = (list.strip_loc(), 0);
        loop {
            match list {
                Term::Ctor(d, 0, args) if *d == data && args.is_empty() => return Some(n),
                Term::Ctor(d, 1, args) if *d == data && args.len() == 2 => {
                    list = args[1].strip_loc();
                    n += 1;
                }
                _ => return None,
            }
        }
    }

    /// [`Self::array_copy`] for the characters `list` of a text.
    fn text_copy(&self, list: &Term) -> std::result::Result<Term, Why> {
        let char = (self.e.kernel.env.registry().data(Builtin::Char)).ok_or("no `Char`")?;
        self.list_copy(list, Term::data(char, Vec::new()))
    }

    /// `list.length + 1`, for a list of `elem`.
    fn list_copy(&self, list: &Term, elem: Term) -> std::result::Result<Term, Why> {
        let registry = self.e.kernel.env.registry();
        let length = registry
            .def(Builtin::ListLength)
            .ok_or("no `List.length`")?;
        let call = Term::App(
            Rc::new(Term::App(
                Rc::new(Term::Def(length)),
                Rc::new(elem),
                Icit::Implicit,
            )),
            Rc::new(list.clone()),
            Icit::Explicit,
        );
        Ok(self.plus(Some(call), Some(number(1))).unwrap())
    }

    /// The element type of `term`, an array or a list, at depth `d`, if it
    /// can be read off without the types of the tree's own binders: from a
    /// parameter's type, a call's result type, an annotation, or the list
    /// or array it is built from.
    fn elem_type(&self, term: &Term, d: usize) -> std::result::Result<Option<Term>, Why> {
        // One level a step into the term, as far as a list literal's length.
        nesting(self.e)?;
        let registry = self.e.kernel.env.registry();
        let value = match term {
            Term::Loc(_, t) => return self.elem_type(t, d),
            Term::Proj(data, 0, t) if registry.is_data(Builtin::Array, *data) => {
                return self.elem_type(t, d);
            }
            Term::Ctor(data, 0, args)
                if registry.is_data(Builtin::Array, *data) && args.len() == 1 =>
            {
                return self.elem_type(&args[0], d);
            }
            Term::Ctor(data, 1, args)
                if Some(*data) == registry.data(Builtin::List) && args.len() == 2 =>
            {
                return self.elem_type(&args[1], d);
            }
            _ => match self.type_value(term, d)? {
                Some(value) => value,
                None => return Ok(None),
            },
        };
        let g = &self.e.ev();
        let level = self.level(d);
        let stitchwort_core::value::Value::Data(data, args) = &value else {
            return Ok(None);
        };
        if !(registry.is_data(Builtin::Array, *data) || Some(*data) == registry.data(Builtin::List))
        {
            return Ok(None);
        }
        let Some(elem) = args.first() else {
            return Ok(None);
        };
        Ok(Some(
            crate::check::quote_internal(g, level, elem).map_err(|e| e.to_string())?,
        ))
    }

    /// The number of variables in scope at depth `d`: the context types
    /// are read in, each variable standing for itself.
    fn level(&self, d: usize) -> usize {
        d + self.c + self.m.eta.len() + self.n + self.m.extra() + 1
    }

    /// The type of `term` at depth `d`, read in a context of variables
    /// standing for themselves ([`Self::level`]), so a type that computes
    /// (`{e} List b` at the empty row is `List b`) is seen as it is: from a
    /// parameter's type, a call's result type, an annotation, or a record
    /// field's type in the record's.
    fn type_value(
        &self,
        term: &Term,
        d: usize,
    ) -> std::result::Result<Option<stitchwort_core::value::Value>, Why> {
        nesting(self.e)?;
        use stitchwort_core::value::{Value, eval, force};
        let g = &self.e.ev();
        let level = self.level(d);
        let env: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
        let ty = match term {
            Term::Loc(_, t) => return self.type_value(t, d),
            Term::Ann(_, ty) => (**ty).clone(),
            Term::Def(f) => self.e.kernel.def(*f).ty().clone(),
            Term::Var(ix) => match self.param(*ix, d) {
                Some(k) => (self.m.params[k].2)
                    .shift(&self.e.ev(), ix + 1, 0)
                    .map_err(|e| e.to_string())?,
                None if let Some(i) = self.eta_param(*ix, d) => (self.m.eta[i].2)
                    .shift(&self.e.ev(), ix + 1, 0)
                    .map_err(|e| e.to_string())?,
                None => {
                    // A variable bound under the tree's root: by a `match`
                    // field or a `let`, as recorded by `under`.
                    let Some(k) = d.checked_sub(ix + 1) else {
                        return Ok(None);
                    };
                    let Some(Some(ty)) = self.binders.borrow().get(k).cloned() else {
                        return Ok(None);
                    };
                    ty.shift(&self.e.ev(), ix + 1, 0)
                        .map_err(|e| e.to_string())?
                }
            },
            Term::App(..) => {
                let (head, args) = spine(term);
                let Term::Def(f) = head else {
                    return Ok(None);
                };
                let mut ty = self.e.kernel.def(*f).ty().clone();
                for (a, _) in args {
                    let Term::Pi(_, _, _, cod, _) = ty.strip_loc() else {
                        return Ok(None);
                    };
                    ty = cod
                        .instantiate(&self.e.ev(), a)
                        .map_err(|e| e.to_string())?;
                }
                ty
            }
            // A record's field: its type in the context of the record's
            // parameters and its earlier fields, as the kernel types it.
            Term::Proj(data, j, t) => {
                let Some(Value::Data(d2, params)) = self.type_value(t, d)? else {
                    return Ok(None);
                };
                let decl = self.e.kernel.env.data(*data);
                if d2 != *data || decl.ctors().len() != 1 {
                    return Ok(None);
                }
                let mut fields_env: Vec<Value> = params.to_vec();
                fields_env.truncate(decl.params().len());
                for i in 0..*j {
                    let field = Term::Proj(*data, i, t.clone());
                    fields_env.push(eval(g, &env, &field).map_err(|e| e.to_string())?);
                }
                let Some((_, field_ty)) = decl.ctors()[0].fields.get(*j) else {
                    return Ok(None);
                };
                let value = eval(g, &fields_env, field_ty).map_err(|e| e.to_string())?;
                return Ok(Some(force(g, value).map_err(|e| e.to_string())?));
            }
            _ => return Ok(None),
        };
        let value = eval(g, &env, &ty).map_err(|e| e.to_string())?;
        Ok(Some(force(g, value).map_err(|e| e.to_string())?))
    }

    /// The last-use verdicts at the call of `callee` at `site`
    /// (`crate::consume`), for a walk of a definition's body: one at least for
    /// each array `callee` changes. This is where the charge of a copy is
    /// decided. A change with no verdict here is one the analysis said
    /// nothing about (a call it didn't see, one with no place in the source,
    /// an instance's method walked outside its own definition), and `callee`'s
    /// own time counts it as made in place, so it is a copy at this call
    /// (SW-8590). `set`, `push` and `pop` with no verdict have none added:
    /// their own time is a copy's.
    fn verdicts(
        &self,
        site: Option<Span>,
        callee: DefId,
    ) -> std::result::Result<Vec<crate::consume::Verdict>, Why> {
        let mut verdicts = if self.outside || self.m.id.0 >= self.e.kernel.env.def_count() {
            Vec::new()
        } else {
            (self.e.consume_verdicts(self.m.id, site, callee)).map_err(|e| e.to_string())?
        };
        if self.e.consuming_native(callee).is_none() {
            let summary = self.e.consume_summary(callee).map_err(|e| e.to_string())?;
            for (param, path) in summary.consumes() {
                if !(verdicts.iter()).any(|v| v.param == *param && v.path == *path) {
                    verdicts.push(crate::consume::Verdict {
                        owner: self.m.id,
                        site: site.unwrap_or(Span::NOWHERE),
                        callee,
                        param: *param,
                        path: path.clone(),
                        reason: crate::consume::Reason::NotOwned,
                        at: None,
                        quiet: false,
                    });
                }
            }
        }
        Ok(verdicts)
    }

    /// What copying the array at `path` in the argument `callee`'s call
    /// passes for parameter `k` costs, where the path goes through a
    /// constructor that isn't a record's: its copy helper on the call's
    /// arguments ([`Elaborator::copy_helpers`]), its size plus 1 or 0, as
    /// the counter charges it.
    fn copy_helper_cost(
        &self,
        callee: DefId,
        args: &[(&Rc<Term>, Icit)],
        k: usize,
        path: &[Step],
    ) -> std::result::Result<Term, Why> {
        let key = self.e.copy_key(callee, k, path);
        let Some((Global::Def(helper), _)) = self.e.scope.get(&key) else {
            let why = match self.e.copy_helper_parts(callee, k, path) {
                Err(why) => why,
                Ok(_) => "it is made with that definition's time function, which isn't".into(),
            };
            return Err(format!(
                "it passes an array that is used again to `{}`, which changes it inside a \
                 constructor, and what the copy costs couldn't be made: {why}",
                self.e.kernel.def(callee).name()
            ));
        };
        let arity = self.e.kernel.def(callee).arity();
        let args = args.get(..arity).ok_or("a call with too few arguments")?;
        Ok(args.iter().fold(Term::Def(helper), |f, (a, icit)| {
            Term::App(Rc::new(f), (*a).clone(), *icit)
        }))
    }

    /// What copying the array `arg` passes (its field `path`, for a
    /// record) costs: its size plus 1, as the counter charges it.
    fn copy_cost(&self, arg: &Term, path: &[Step], d: usize) -> std::result::Result<Term, Why> {
        use stitchwort_core::value::Value;
        let registry = self.e.kernel.env.registry();
        let mut target = arg.clone();
        for &step in path {
            let Step::Field(j) = step else {
                return Err("a record path through another constructor".into());
            };
            // A record built at the call: its field is the argument there,
            // which has a type of its own (the record's type isn't named).
            if let Term::Ctor(_, _, fields) = target.strip_loc()
                && let Some(field) = fields.get(j)
            {
                target = (**field).clone();
                continue;
            }
            let Some(Value::Data(data, _)) = self.type_value(&target, d)? else {
                self.untyped.set(true);
                return Err(
                    "it passes an array that is used again to a definition that changes it, \
                     inside a value whose type the time function can't name: the copy's cost \
                     needs it"
                        .into(),
                );
            };
            target = Term::Proj(data, j, Rc::new(target));
        }
        let Some(Value::Data(array, _)) = self.type_value(&target, d)? else {
            self.untyped.set(true);
            return Err(
                "it passes an array that is used again to a definition that changes it, and \
                 the time function can't name its type: the copy's cost needs it"
                    .into(),
            );
        };
        if !registry.is_data(Builtin::Array, array) {
            return Err("a copy charged for something that isn't an array".into());
        }
        let list = Term::Proj(array, 0, Rc::new(target.clone()));
        self.array_copy(&list, &target, d)
    }

    fn costs<'t>(
        &self,
        terms: impl Iterator<Item = &'t Term>,
        d: usize,
    ) -> std::result::Result<Option<Term>, Why> {
        let mut total = None;
        for t in terms {
            let c = self.cost(t, d)?;
            total = self.plus(total, c);
        }
        Ok(total)
    }

    /// The calls the application `term` makes. Its first `stored` arguments
    /// were computed earlier, when the head was partly applied to them and
    /// kept (a dictionary's field, [`Self::method_cost`]), so their calls
    /// aren't charged again here.
    fn app_cost(
        &self,
        term: &Term,
        d: usize,
        stored: usize,
    ) -> std::result::Result<Option<Term>, Why> {
        let (head, args) = spine(term);
        let arg_terms = || args.iter().map(|(a, _)| &***a);
        if let Some((names, body, ty)) = annotated_lambda(term, args.len()) {
            let marks: Vec<ProofMark> = names.iter().map(|(_, _, mark)| *mark).collect();
            // `(x => b: (x: A) → B) a`, which `if h: p` elaborates to: the
            // arguments' calls, then the body's with `x` bound to `a`, as
            // `(x => cost of b: (x: A) → Nat) a`.
            let mut types = Vec::with_capacity(names.len());
            let mut arrow = ty.strip_loc();
            while let Term::Pi(_, _, dom, cod, _) = arrow {
                types.push(Some((**dom).clone()));
                arrow = cod.strip_loc();
            }
            let cost = self.in_lambda(term, || {
                self.under(d, first(types, names.len()), || {
                    self.cost(body, d + names.len())
                })
            })?;
            let cost = cost.unwrap_or_else(|| number(0));
            let nat = self.e.nat()?;
            let lam = names
                .into_iter()
                .rev()
                .fold(cost, |b, (x, i, mark)| Term::Lam(x, i, Rc::new(b), mark));
            let call = args.iter().fold(
                Term::Ann(Rc::new(lam), Rc::new(with_codomain(ty, &nat))),
                |f, (a, icit)| Term::App(Rc::new(f), (*a).clone(), *icit),
            );
            // An argument for a proof parameter is erased: never computed.
            let args_cost = self.costs(
                (args.iter().zip(&marks))
                    .filter(|(_, mark)| !mark.is_proof())
                    .map(|((a, _), _)| &***a),
                d,
            )?;
            return Ok(self.plus(args_cost, Some(call)));
        }
        match head {
            Term::Def(id) => {
                let def = self.e.kernel.def(*id);
                if def.proof() || def.ty().is_type_former_type() {
                    return Ok(None);
                }
                if let Some(glue) = self.e.kernel.env.row_glue(*id) {
                    return self.row_glue_cost(glue, *id, &args, d);
                }
                let registry = self.e.kernel.env.registry();
                if registry.def(Builtin::Bind) == Some(*id) {
                    return self.bind_cost(&args, false, d);
                }
                if registry.def(Builtin::BindAlways) == Some(*id) {
                    return self.bind_cost(&args, true, d);
                }
                if registry.def(Builtin::BindAlwaysIn) == Some(*id)
                    || registry.def(Builtin::BindAlwaysDv) == Some(*id)
                {
                    return self.bind_always_in_cost(*id, &args, d);
                }
                // A partial computation has no time; this one is plumbing
                // for the counter only.
                if registry.def(Builtin::BindAlwaysD) == Some(*id) {
                    return Err("it sequences a computation that may not finish".into());
                }
                // Moving a computation between rows (`translate` and the
                // maps it takes) builds data and runs no code of the
                // program's: free, as the counter has it.
                if self.e.kernel.env.is_effect_plumbing(*id) {
                    return self.costs(arg_terms(), d);
                }
                if args.len() > 2
                    && let Some(method) = self.e.interface_member(*id)
                {
                    return self.method_call_cost(method, &args, d);
                }
                // A function value's call takes the value's parameters too
                // ([`Member::eta`]); its time function is on all of them.
                let takes = if self.e.charged_by_time(*id) {
                    def.arity() + self.e.eta_arity(*id)
                } else {
                    def.arity()
                };
                // An argument for a proof parameter is erased: never computed.
                let erased = proof_params(def.ty(), args.len());
                // Fewer arguments than parameters: a closure holding them
                // is built and nothing is called, so only the arguments
                // cost. Calling it later is charged there, where the cost
                // is known (a dictionary's field, a function argument), or
                // refused (a function from data), as for a lambda.
                if args.len() < def.arity() {
                    return self.costs(
                        (args.iter().enumerate())
                            .filter(|(k, _)| !erased[*k])
                            .map(|(_, (a, _))| &***a),
                        d,
                    );
                }
                // A method given only its dictionary (`Ord.compare [k]
                // ord`, kept or passed on as a function) is the call that
                // takes the field out; the field's own calls are charged
                // where it is called.
                if args.len() != takes
                    && args.len() == def.arity()
                    && let Some((_, _, counted)) = self.e.interface_member(*id)
                {
                    let args_cost = self.costs(arg_terms(), d)?;
                    return Ok(self.plus(args_cost, counted.then(|| number(1))));
                }
                if args.len() != takes {
                    return Err(format!(
                        "it applies `{}` to {} arguments where it takes {takes}: a \
                         function it returns has no known cost",
                        def.name(),
                        args.len(),
                    ));
                }
                let computed = |skip: &[usize]| -> Vec<&Term> {
                    (args.iter().enumerate())
                        .filter(|(k, _)| *k >= stored && !erased[*k] && !skip.contains(k))
                        .map(|(_, (a, _))| &***a)
                        .collect()
                };
                let site = self.span.get();
                let callee = self.callee(*id, &args, d)?;
                match callee {
                    Callee::Free => self.costs(computed(&[]).into_iter(), d),
                    Callee::Native => {
                        let args = self.costs(computed(&[]).into_iter(), d)?;
                        Ok(self.plus(args, Some(number(1))))
                    }
                    Callee::Time(time, functions, methods) => {
                        let mut args_cost = self.costs(computed(&functions).into_iter(), d)?;
                        let mut call = args.iter().fold(Term::Def(time), |f, (a, icit)| {
                            Term::App(Rc::new(f), (*a).clone(), *icit)
                        });
                        // An array change at its last use is made in place,
                        // 1; a shared array passed to a parameter its callee
                        // changes is copied, its size plus 1 (`crate::consume`).
                        let verdicts = self.verdicts(site, *id)?;
                        if self.e.consuming_native(*id).is_some() {
                            if !verdicts.is_empty() && verdicts.iter().all(|v| v.reason.in_place())
                            {
                                call = number(1);
                            }
                        } else {
                            for v in verdicts.iter().filter(|v| !v.reason.in_place()) {
                                let (arg, _) = (args.get(v.param))
                                    .ok_or("a call without the array it changes")?;
                                let copy = if crate::consume::through_ctor(&v.path) {
                                    self.copy_helper_cost(*id, &args, v.param, &v.path)?
                                } else {
                                    self.copy_cost(arg, &v.path, d)?
                                };
                                args_cost = self.plus(args_cost, Some(copy));
                            }
                        }
                        for &k in &functions {
                            if k >= stored && !erased[k] {
                                let passed = self.passed_cost(args[k].0, d)?;
                                args_cost = self.plus(args_cost, passed);
                            }
                            let types = self.callback_types(*id, &args[..k])?;
                            let given = self.cost_function(args[k].0, types, d)?;
                            call = Term::App(Rc::new(call), Rc::new(given), Icit::Explicit);
                        }
                        for (k, iface, field) in methods {
                            let given = self.method_cost(iface, field, args[k].0, d)?;
                            call = Term::App(Rc::new(call), Rc::new(given), Icit::Explicit);
                        }
                        Ok(self.plus(args_cost, Some(call)))
                    }
                }
            }
            Term::Var(ix) => {
                let given = self
                    .param(*ix, d)
                    .and_then(|k| self.cost_var(k, d))
                    .ok_or_else(|| {
                        "it calls a function that isn't its parameter (one from data, or a \
                         `let`), so the cost of a call isn't known"
                            .to_string()
                    })?;
                let args_cost = self.costs(arg_terms(), d)?;
                let call = args.iter().fold(given, |f, (a, icit)| {
                    Term::App(Rc::new(f), (*a).clone(), *icit)
                });
                Ok(self.plus(args_cost, Some(call)))
            }
            // A lambda applied in place (`if` on a proof elaborates to one):
            // its body, with arguments that make no calls put in, so no
            // call is counted twice where the body uses one twice.
            Term::Lam(..) => {
                let mut body = head.clone();
                let mut rest = Vec::new();
                for (a, icit) in &args {
                    match body.strip_loc() {
                        Term::Lam(_, _, b, mark) if rest.is_empty() => {
                            if !mark.is_proof() && self.cost(a, d)?.is_some() {
                                return Err("it applies a lambda in place to an argument that \
                                            makes calls"
                                    .into());
                            }
                            body = b.instantiate(&self.e.ev(), a).map_err(|e| e.to_string())?;
                        }
                        _ => rest.push(((*a).clone(), *icit)),
                    }
                }
                let applied = rest
                    .into_iter()
                    .fold(body, |f, (a, icit)| Term::App(Rc::new(f), a, icit));
                self.in_lambda(term, || self.cost(&applied, d))
            }
            _ => Err("it calls something that isn't a named definition".into()),
        }
    }

    /// An effect-row eliminator in a pure use, as the runtimes run it
    /// (`Env::row_glue`): `bindIn row comp (x => body)` is `let x := comp;
    /// body`, and `doneIn row v` and the like are `v`. So the time of an
    /// effect-polymorphic definition is its time in a pure use. Only in one:
    /// the eliminator must be applied to exactly its parameters, with every
    /// row argument the empty row and every divergence index `Total`
    /// ([`Elaborator::pure_rows`] puts them there for the definition's own
    /// row parameters). At a row that can only fail (D3880), `bindIn row
    /// comp next` runs `next` only if `comp` finished
    /// ([`Self::after_cost`]), and the eliminators' own work (`Effect.bind`,
    /// `translate`) is bounded per call, so charged as free: such a count
    /// is right up to a constant factor. At any other row it does work that
    /// depends on the handler, so it is refused.
    fn row_glue_cost(
        &self,
        glue: stitchwort_core::env::RowGlue,
        id: DefId,
        args: &[(&Rc<Term>, Icit)],
        d: usize,
    ) -> std::result::Result<Option<Term>, Why> {
        use stitchwort_core::env::RowGlue;
        let plain: Vec<&Term> = args.iter().map(|(a, _)| &***a).collect();
        let rows = pure_glue_rows(self.e, id, &plain, &|t| self.own_row(t, d))?;
        match glue {
            // Every explicit argument but the rows is computed: the result is
            // the last, and the rest (a `widenIn`'s map) are values.
            RowGlue::Last => self.costs(
                (args.iter().zip(&rows))
                    .filter(|((_, icit), row)| *icit == Icit::Explicit && **row == RowArg::Value)
                    .map(|((a, _), _)| &***a),
                d,
            ),
            RowGlue::Bind => self.glue_bind_cost(args, &rows, false, d),
        }
    }

    /// `bindAlwaysIn row comp holds next`, costed as `bindIn row comp next`
    /// is ([`Self::row_glue_cost`]), its proof erased; `bindAlwaysDv d row
    /// comp holds next` alike, at `d` `Total`. Not a row
    /// eliminator in `Env::row_glue`'s sense, since the runtimes don't
    /// specialise it away; at the empty row it is one call that applies
    /// `next`, charged as free as `Effect.bind` is.
    fn bind_always_in_cost(
        &self,
        id: DefId,
        args: &[(&Rc<Term>, Icit)],
        d: usize,
    ) -> std::result::Result<Option<Term>, Why> {
        let plain: Vec<&Term> = args.iter().map(|(a, _)| &***a).collect();
        let rows = pure_glue_rows(self.e, id, &plain, &|t| self.own_row(t, d))?;
        self.glue_bind_cost(args, &rows, true, d)
    }

    /// The cost of `bindIn`'s or `bindDv`'s call on `args`, or with `fact`,
    /// `bindAlwaysIn`'s, whose `holds` comes before `next`. `rows` says
    /// which arguments are rows ([`pure_glue_rows`]).
    fn glue_bind_cost(
        &self,
        args: &[(&Rc<Term>, Icit)],
        rows: &[RowArg],
        fact: bool,
        d: usize,
    ) -> std::result::Result<Option<Term>, Why> {
        let n = args.len();
        let comp_at = if fact { n - 3 } else { n - 2 };
        let (ty, comp, next) = (args[0].0, args[comp_at].0, args[n - 1].0);
        if rows.contains(&RowArg::Failing) {
            let registry = self.e.kernel.env.registry();
            let row = (args.iter().zip(rows))
                .find(|(_, r)| **r == RowArg::Failing)
                .map(|((a, _), _)| (***a).clone())
                .expect("a failing row");
            let (row_op, row_res, lift) = (
                registry.def(Builtin::RowOp).ok_or("no `Effect.rowOp`")?,
                registry.def(Builtin::RowRes).ok_or("no `Effect.rowRes`")?,
                registry.def(Builtin::LiftIn).ok_or("no `Effect.liftIn`")?,
            );
            let app = |f: DefId, xs: &[(Term, Icit)]| {
                (xs.iter()).fold(Term::Def(f), |f, (x, i)| {
                    Term::App(Rc::new(f), Rc::new(x.clone()), *i)
                })
            };
            let op = app(row_op, &[(row.clone(), Icit::Explicit)]);
            let res = app(row_res, &[(row.clone(), Icit::Explicit)]);
            // `comp` as a `Comp`: at the empty row `Done comp`.
            let tree = app(
                lift,
                &[
                    ((**ty).clone(), Icit::Implicit),
                    (row, Icit::Explicit),
                    ((**comp).clone(), Icit::Explicit),
                ],
            );
            let first = self.cost(comp, d)?;
            let then = self.after_cost(op, res, (**ty).clone(), tree, next, fact, d)?;
            return Ok(self.plus(first, then));
        }
        let applied = match peel_ann(next) {
            Term::Lam(x, _, body, _) if !fact => Term::let_(
                x.clone(),
                (**ty).clone(),
                (**comp).clone(),
                (**body).clone(),
            ),
            // `let x := comp; let fact: property x := holds; body`.
            Term::Lam(x, _, inner, _) if let Term::Lam(h, _, body, _) = peel_ann(inner) => {
                let ev = self.e.ev();
                let property = args[2].0.shift(&ev, 1, 0).map_err(|d| d.to_string())?;
                let holds = args[n - 2].0.shift(&ev, 1, 0).map_err(|d| d.to_string())?;
                let fact_ty = Term::App(Rc::new(property), Rc::new(Term::Var(0)), Icit::Explicit);
                let inner = Term::Let(
                    h.clone(),
                    Rc::new(fact_ty),
                    Rc::new(holds),
                    body.clone(),
                    false,
                    ProofMark::from_bool(true),
                );
                Term::let_(x.clone(), (**ty).clone(), (**comp).clone(), inner)
            }
            _ if fact => Term::App(
                Rc::new(Term::App(next.clone(), comp.clone(), Icit::Explicit)),
                args[n - 2].0.clone(),
                Icit::Explicit,
            ),
            _ => Term::App(next.clone(), comp.clone(), Icit::Explicit),
        };
        self.cost(&applied, d)
    }

    /// `Effect.bind comp next` written directly (`Fail.fail`'s body), in a
    /// row that can only fail: `comp`'s calls, then `next`'s if `comp`
    /// finished. In a row that may resume, `next` runs once per resumption,
    /// as the handler decides, so it is refused.
    /// `Effect.bindAlways comp holds next` is costed alike (`fact`), its
    /// proof erased.
    fn bind_cost(
        &self,
        args: &[(&Rc<Term>, Icit)],
        fact: bool,
        d: usize,
    ) -> std::result::Result<Option<Term>, Why> {
        let (op, res, a, comp, next) = match (fact, args) {
            (false, [op, res, a, _, comp, next]) => (op, res, a, comp, next),
            (true, [op, res, a, _, _, comp, _, next]) => (op, res, a, comp, next),
            _ => {
                let (name, takes) = if fact {
                    ("Effect.bindAlways", 8)
                } else {
                    ("Effect.bind", 6)
                };
                return Err(format!(
                    "it applies `{name}` to {} arguments where it takes {takes}",
                    args.len()
                ));
            }
        };
        if !self.e.failing_ops(op.0, res.0) {
            return Err(
                "it sequences a computation whose abilities may resume, whose cost \
                        depends on the handler"
                    .into(),
            );
        }
        let first = self.cost(comp.0, d)?;
        let then = self.after_cost(
            (**op.0).clone(),
            (**res.0).clone(),
            (**a.0).clone(),
            (**comp.0).clone(),
            next.0,
            fact,
            d,
        )?;
        Ok(self.plus(first, then))
    }

    /// What `next` costs after the computation `tree` (a `Comp op res a`, in
    /// a row that can only fail): `next`'s cost on its result if it
    /// finished, and nothing if it stopped at an operation, which no
    /// handler can resume. As `Fail.toOption` would read it:
    /// `foldComp (x => cost of next x) (o rest => 0) tree`. `None` if
    /// `next` makes no calls. With `fact`, `next` is a `bindAlways`'s, which
    /// takes the proof about the result after it ([`Self::fact_next_cost`]).
    #[allow(clippy::too_many_arguments)]
    fn after_cost(
        &self,
        op: Term,
        res: Term,
        a: Term,
        tree: Term,
        next: &Term,
        fact: bool,
        d: usize,
    ) -> std::result::Result<Option<Term>, Why> {
        let (x, then) = if fact {
            self.fact_next_cost(next, d)?
        } else {
            let mut lam = next;
            while let Term::Loc(_, t) | Term::Ann(t, _) = lam {
                lam = t;
            }
            match lam {
                Term::Lam(x, _, body, _) => (x.clone(), self.cost(body, d + 1)?),
                _ => {
                    let next = next.shift(&self.e.ev(), 1, 0).map_err(|d| d.to_string())?;
                    let applied = Term::App(Rc::new(next), Rc::new(Term::Var(0)), Icit::Explicit);
                    ("x".into(), self.cost(&applied, d + 1)?)
                }
            }
        };
        let Some(then) = then else {
            return Ok(None);
        };
        let fold = (self.e.kernel.env.registry())
            .def(Builtin::FoldComp)
            .ok_or("no `Effect.foldComp`")?;
        let lam =
            |x: Name, body: Term| Term::Lam(x, Icit::Explicit, Rc::new(body), ProofMark::NotProof);
        let done = lam(x, then);
        let stopped = lam("o".into(), lam("rest".into(), number(0)));
        let args = [
            (op, Icit::Implicit),
            (res, Icit::Implicit),
            (a, Icit::Implicit),
            (self.e.nat()?, Icit::Implicit),
            (done, Icit::Explicit),
            (stopped, Icit::Explicit),
            (tree, Icit::Explicit),
        ];
        Ok(Some(args.into_iter().fold(Term::Def(fold), |f, (x, i)| {
            Term::App(Rc::new(f), Rc::new(x), i)
        })))
    }

    /// The cost of `next x fact`, for the `next` of a `bindAlways` (`x fact
    /// => body`), as a term under `x` alone, with `x`'s name. The fact is a
    /// proof, erased at run time, so a cost that still mentions it (in a
    /// type argument, say) is refused rather than guessed.
    fn fact_next_cost(
        &self,
        next: &Term,
        d: usize,
    ) -> std::result::Result<(Name, Option<Term>), Why> {
        let (x, cost) = match peel_ann(next) {
            Term::Lam(x, _, inner, _) if let Term::Lam(_, _, body, _) = peel_ann(inner) => {
                (x.clone(), self.cost(body, d + 2)?)
            }
            _ => {
                let next = next.shift(&self.e.ev(), 2, 0).map_err(|d| d.to_string())?;
                let applied = [Term::Var(1), Term::Var(0)].into_iter().fold(next, |f, a| {
                    Term::App(Rc::new(f), Rc::new(a), Icit::Explicit)
                });
                ("x".into(), self.cost(&applied, d + 2)?)
            }
        };
        let Some(cost) = cost else {
            return Ok((x, None));
        };
        if cost.mentions(0) {
            return Err("its cost depends on the fact a `bindAlways` hands on".into());
        }
        let lowered = cost
            .instantiate_var(&self.e.ev(), 0)
            .map_err(|d| d.to_string())?;
        Ok((x, Some(lowered)))
    }

    /// The cost function for a function argument: a parameter's own cost
    /// parameter, or for a lambda, a lambda over the same parameters
    /// returning its body's cost, `types` being its parameters'
    /// ([`Self::callback_types`]).
    fn cost_function(
        &self,
        arg: &Term,
        types: Vec<Option<Term>>,
        d: usize,
    ) -> std::result::Result<Term, Why> {
        let original = arg;
        let arg = arg.strip_loc();
        if let Term::Var(ix) = arg
            && let Some(cost) = self.param(*ix, d).and_then(|k| self.cost_var(k, d))
        {
            return Ok(cost);
        }
        let mut binders = Vec::new();
        let mut body = arg;
        while let Term::Lam(x, i, b, mark) = body {
            binders.push((x.clone(), *i, *mark));
            body = b.strip_loc();
        }
        if binders.is_empty() {
            return self.named_cost_function(arg, d);
        }
        let cost = self.in_lambda(original, || {
            self.under(d, first(types, binders.len()), || {
                self.cost(body, d + binders.len())
            })
        })?;
        let cost = cost.unwrap_or_else(|| number(0));
        Ok(binders
            .into_iter()
            .rev()
            .fold(cost, |b, (x, i, mark)| Term::Lam(x, i, Rc::new(b), mark)))
    }

    /// The types of the parameters of the function that `callee` takes next
    /// after `before`, each in the context before it, as its type says: a
    /// copy charged in a lambda passed there needs them.
    fn callback_types(
        &self,
        callee: DefId,
        before: &[(&Rc<Term>, Icit)],
    ) -> std::result::Result<Vec<Option<Term>>, Why> {
        let mut ty = self.e.kernel.def(callee).ty().strip_loc().clone();
        for (a, _) in before {
            let Term::Pi(_, _, _, cod, _) = &ty else {
                return Ok(Vec::new());
            };
            let next = (cod.instantiate(&self.e.ev(), a)).map_err(|e| e.to_string())?;
            ty = next.strip_loc().clone();
        }
        let Term::Pi(_, _, dom, _, _) = &ty else {
            return Ok(Vec::new());
        };
        let mut types = Vec::new();
        let mut arrow = dom.strip_loc();
        while let Term::Pi(_, _, dom, cod, _) = arrow {
            types.push(Some((**dom).clone()));
            arrow = cod.strip_loc();
        }
        Ok(types)
    }

    /// Runs `f` on the body of `function`, a lambda or one applied in place: a
    /// call at the body's top is keyed by the innermost location over it, the
    /// lambda's or one inside it, as the analysis and the counter key it.
    fn in_lambda<T>(&self, function: &Term, f: impl FnOnce() -> T) -> T {
        let outer = self.span.get();
        self.span.set(crate::consume::innermost_span(
            crate::consume::applied_function(function),
            outer,
        ));
        let result = f();
        self.span.set(outer);
        result
    }

    /// The calls made where the function argument `arg` is passed, before
    /// any call of it: none for a lambda, a parameter or a definition's
    /// name; for a definition given its first arguments (`xs.map (add
    /// (f n))`), those arguments', computed once whatever the callee then
    /// does; for a method given its dictionary, the call that takes the
    /// field out. [`Self::cost_function`] has what each call of it costs.
    fn passed_cost(&self, arg: &Term, d: usize) -> std::result::Result<Option<Term>, Why> {
        nesting(self.e)?;
        let (head, given) = spine(arg);
        let Term::Def(id) = head else {
            return Ok(None);
        };
        let def = self.e.kernel.def(*id);
        if def.proof() {
            return Ok(None);
        }
        if given.len() == def.arity()
            && let Some((_, _, counted)) = self.e.interface_member(*id)
        {
            let dict = self.costs(given.iter().map(|(a, _)| &***a), d)?;
            return Ok(self.plus(dict, counted.then(|| number(1))));
        }
        let erased = proof_params(def.ty(), given.len());
        let mut total = None;
        let mut ty = def.ty().strip_loc();
        for (k, (a, _)) in given.iter().enumerate() {
            let function = match ty {
                Term::Pi(_, _, dom, cod, _) => {
                    ty = cod.strip_loc();
                    is_function(dom)
                }
                _ => false,
            };
            let cost = if erased[k] {
                None
            } else if function {
                self.passed_cost(a, d)?
            } else {
                self.cost(a, d)?
            };
            total = self.plus(total, cost);
        }
        Ok(total)
    }

    /// The cost function for a named definition passed as a function,
    /// `xs.map Color.fromLetter`, perhaps given its first arguments: the
    /// cost of calling it on the rest, as for the lambda `x => g … x`. The
    /// rest must be explicit; the kernel checks that they are the function
    /// parameter's.
    fn named_cost_function(&self, arg: &Term, d: usize) -> std::result::Result<Term, Why> {
        let refused = || "it passes a function on that isn't a lambda, its own parameter or a named definition";
        let (head, given) = spine(arg);
        let Term::Def(id) = head else {
            return Err(refused().into());
        };
        let def = self.e.kernel.def(*id);
        // A method given its dictionary is the dictionary's field: each
        // call costs what the field does.
        if given.len() == def.arity()
            && given.len() == 2
            && let Some((iface, field, _)) = self.e.interface_member(*id)
        {
            return self.method_cost(iface, field, given[1].0, d);
        }
        let g = &self.e.ev();
        // Its type with the arguments given put in, so the parameters
        // left have their types at depth `d`.
        let mut ty = def.ty().strip_loc().clone();
        for (a, _) in &given {
            let Term::Pi(_, _, _, cod, _) = ty.strip_loc() else {
                return Err(refused().into());
            };
            ty = cod.instantiate(g, a).map_err(|e| e.to_string())?;
        }
        // The function value's parameters too, unless the arguments given
        // already make the call: that is computed once, where it is passed,
        // and each call of the closure it returns costs only that closure's
        // calls.
        let takes = if given.len() < def.arity() || def.arity() == 0 {
            def.arity() + self.e.eta_arity(*id)
        } else {
            def.arity()
        };
        let mut names = Vec::new();
        let mut domains = Vec::new();
        for _ in given.len()..takes {
            let Term::Pi(x, Icit::Explicit, dom, cod, mark) = ty.strip_loc() else {
                return Err(refused().into());
            };
            names.push((x.clone(), *mark));
            domains.push(dom.clone());
            let cod = (**cod).clone();
            ty = cod;
        }
        let k = names.len();
        if k == 0 {
            return Err(refused().into());
        }
        // Read as `x => f x` called here: where this site copies an array
        // `f` changes (`crate::consume`), the copy is charged at that call,
        // which needs the parameters' types.
        let copies = (self.verdicts(self.span.get(), *id)?.iter()).any(|v| !v.reason.in_place());
        let mut call = Term::Def(*id);
        for (a, icit) in &given {
            let a = a.shift(g, k, 0).map_err(|d| d.to_string())?;
            call = Term::App(Rc::new(call), Rc::new(a), *icit);
        }
        for (i, dom) in domains.iter().enumerate() {
            let var = Term::Var(k - 1 - i);
            let var = if copies {
                let dom = dom.shift(g, k - i, 0).map_err(|d| d.to_string())?;
                Term::Ann(Rc::new(var), Rc::new(dom))
            } else {
                var
            };
            call = Term::App(Rc::new(call), Rc::new(var), Icit::Explicit);
        }
        // The arguments given were computed where the function was passed
        // ([`Self::passed_cost`]), not at each call.
        let cost = (self.app_cost(&call, d + k, given.len())?).unwrap_or_else(|| number(0));
        Ok(names.into_iter().rev().fold(cost, |b, (x, mark)| {
            Term::Lam(x, Icit::Explicit, Rc::new(b), mark)
        }))
    }
}

/// The first `n` of `types`, for [`Walk::under`].
fn first(mut types: Vec<Option<Term>>, n: usize) -> Vec<Option<Term>> {
    types.truncate(n);
    types
}

fn number(n: u32) -> Term {
    Term::Nat(Rc::new(BigUint::from(n)))
}

/// `E-NO-TIME` if `name` is `f.time` for a definition it couldn't be made
/// for ([`Elaborator::ensure_named_times`]).
pub(crate) fn no_time(e: &Elaborator, name: &ast::Name) -> Option<Diagnostic> {
    let (owner, failing, false) = e.named_time_owner(&name.text)? else {
        return None;
    };
    crate::reads::note_row(stitchwort_core::globals::HashKey::Def(owner));
    let why = (e.caches.time_skips.borrow())
        .get(&(owner, failing))?
        .why
        .clone();
    Some(no_time_error(e, owner, failing, name.span, &why))
}

fn no_time_error(e: &Elaborator, owner: DefId, failing: bool, span: Span, why: &str) -> Diagnostic {
    let suffix = if failing { FAIL_SUFFIX } else { SUFFIX };
    Diagnostic::error(
        "E-NO-TIME",
        format!("`{}.{suffix}` isn't generated", e.kernel.def(owner).name()),
    )
    .with_label(span, format!("why: {why}"))
    .with_note(
        "`f.time` counts the calls a pure definition makes, or one whose abilities can only \
         fail (up to its first failure), with a cost argument for each function it takes \
         (docs/syntax.md, \"Time functions\"); write a time function by hand for this one",
    )
}

#[cfg(test)]
mod tests {
    use super::owner_path;

    /// A copy helper is its definition's time function's product, so the
    /// check cache makes it, and treats an entry holding it, as it does
    /// `f.time` (SW-7071 review, B2).
    #[test]
    fn a_copy_helpers_owner_is_its_definition() {
        assert_eq!(
            owner_path("Bee.pushInto.%copy0_1c0"),
            Some(("Bee.pushInto", false))
        );
        assert_eq!(
            owner_path("Bee.pushInto.time"),
            Some(("Bee.pushInto", false))
        );
        assert_eq!(
            owner_path("Bee.pushInto.failTime"),
            Some(("Bee.pushInto", true))
        );
        assert_eq!(owner_path("Bee.pushInto"), None);
    }
}
