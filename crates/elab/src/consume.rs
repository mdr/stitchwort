//! Last-use analysis for array changes (D3949 option (d),
//! docs/proposals/array-costs.md §3.4 and stage 3; the analysis of
//! docs/proposals/consume-once.md §4B).
//!
//! `Array.set`, `push` and `pop` change their array in place when nothing
//! else holds it and copy it otherwise. This module finds, for each such
//! call in a definition's checked body, whether the array passed is its
//! last use: a fresh value (a change's or builder's result, a
//! constructor), or a variable the definition owns that nothing uses again
//! afterwards, in strict evaluation order, and no lambda captures. Uses in
//! erased positions (proofs, types, arguments for proof parameters) don't
//! count, so `Numbering.Table.setAt`, which names the old array only in
//! proof fields, passes. Each call gets a [`Verdict`] with its reason;
//! `f.time` charges 1 for one in place and `size + 1`, a copy, for any
//! other (`crate::time`), and the reference counter charges the same at
//! the same calls (`reference::count_calls_charging`, by [`Self::consume_sites`]).
//!
//! **Ownership.** A definition owns its parameters: the caller decides.
//! Each definition gets a [`Summary`]: which parameters (or parts of them,
//! by a [`Step`] path) a change inside relies on being unshared, its
//! "consumes" list. A caller passing something that isn't a last use to
//! such a parameter is charged the copy there, `size + 1` of the array at
//! the path in what it passes, which is what the runtime does (one copy,
//! inside, after which the copy is unshared); nothing when the path goes
//! through a constructor the argument wasn't made with (`None` for `Some
//! a`). A field matched out of an owned value (a record, or any data type
//! without indices) that the leaf doesn't use again is owned too; a `let`
//! is owned when its value is a last use or fresh, or, for a direct call
//! whose result places its sources at fields (`let o := duo l r`) or a
//! record literal or constructor application (`let o := { left = l, right
//! = r }`), part by part ([`Own::Split`]): a use of `o.left` (or of a field matched out
//! of `o`) relies only on the sources placed there. `let p := o` and a
//! `let` inside a lambda stay whole-value or unowned. A variable (or a
//! field of one) passed for a parameter the callee never reads isn't a use
//! of it: the runtime passes nothing there (`surely_unread`).
//!
//! **Callbacks.** A lambda's parameter is owned when the function it is
//! passed to hands that argument over at its last use, every time it calls
//! it: `List.foldLeft` passes its accumulator to `f` and never uses it
//! again. That is the summary's "hands" list, inferred from the
//! higher-order function's body (no annotation), with what it relies on:
//! the caller's argument for one of its parameters being a last use, or
//! the callback's own result being unshared (`foldLeft` hands `f` what `f`
//! returned last time). A named definition passed as the callback, perhaps
//! given its first arguments, is judged as the lambda it stands for. A
//! function whose argument is handed over from
//! anything else, or that stores or captures its function parameter, hands
//! nothing over, and the callback's changes are charged copies.
//!
//! **Results.** A summary also says what a definition's result may share:
//! nothing (it is fresh), only some of its parameters (`Array.modify`
//! returns its array, changed or not) or parts of them (a record rebuilt
//! from its parameter's fields), or anything. Each source says where in the
//! result it sits, so a caller changing the array at a path into the result
//! relies on the part of the argument that path reaches: `(wrap a).items`
//! is `a` itself when `wrap a = { items = a, count = 0 }`, and nothing of
//! `a` at `.count`. An argument for a parameter the callee's result holds
//! nothing of is let go of when the call returns, so it doesn't keep what
//! the result holds shared: `f cells same`, whose result is `same` or new,
//! returns `same` unshared although `same` holds `cells` (a lifted
//! `match`, given both, SW-7142). That holds only where the summary's
//! sources name every parameter the result may hold: a callback's result
//! may hold anything the callee handed it, and a shared part anything, so
//! with either every argument counts as held (SW-7142 review, B1).
//!
//! **Parts nothing names.** A change of an array matched out of a list
//! (`[array, ..rest] => array.set i 9 :: …`) is in place when the list is
//! unshared, but no path names the array to a caller that shares the list, so
//! `f.time` charges it a copy here, always. The warning is told apart from
//! the charge: the verdict is [`Verdict::quiet`], the summary lists the
//! parameter ([`Summary::parts`]), and a caller passing a list it uses again
//! is told of the copy there ([`Elaborator::copies_told`]), charged nothing
//! more. So it is with a callback handed such an array (`List.map`,
//! [`Summary::gives`]).
//!
//! **A value given twice.** `f x x`, where `f` changes an array of its second
//! parameter once it has done with the first, is charged a copy, but a run makes
//! none if `x` is the caller's to give away: it hands both over. The verdict is
//! quiet there too, and a caller that shares `x` is told ([`An::beside`]).
//!
//! **Operations.** A function given to an ability's operation
//! (`State.modify f`) is called by the handler, on a value it holds, which
//! isn't seen here: a copy, charged and quiet, unless this definition read a
//! value from the same ability and still holds it ([`An::operation_kept`]),
//! itself or by a function that captured it, wherever that has gone. What one
//! such change leaves with the handler is new, so the next change of the same
//! part isn't a copy on account of a value read before the first
//! ([`An::state_steps`]), unless a field was moved to another between them
//! ([`An::keep_new`]). It is still charged as one: who calls the function
//! isn't known.
//! A `match` lifted out of the definition, or a function it calls, is analysed
//! again with the values read here that are still held ([`An::look_inside`]):
//! a change in an arm is told of where it is, one in a function, or in one that
//! it calls in turn, at the call. A function that reads the value and hands it
//! back counts as the operation does ([`Summary::hands_back`]).
//! A call that runs such a computation, `State.exec cells (() => …)`, is told
//! of the copy if `cells` is used again ([`An::tell_of_start`]), charged
//! nothing more.
//!
//! **Items.** An array is judged apart from its items ([`Step::Items`]): a
//! new array is unshared whatever was put in it, so changing it is in place,
//! but an array read out of it is shared with any other use of what was put
//! in. Which item a read gives isn't known, so it relies on them all.
//!
//! **Which body.** What a definition runs isn't always what the kernel
//! holds as its body: a lifted `match` is given the `let`s its kernel body
//! makes again. Every question here is asked of one body,
//! [`Elaborator::analysed_body`], the one that runs or, where `f.time`
//! couldn't follow that one's calls, the kernel's as a program of its own.
//!
//! **Not known.** An answer the analysis gives up on is the dear one, and
//! which that is depends on who asks, so there is no one answer for "don't
//! know". A callee's change that has no verdict at a call is a copy, charged
//! to the caller there: `Walk::verdicts` in `crate::time` is the one place
//! that decides it. "Unread" and "read" are asked apart
//! ([`An::surely_unread`], [`An::surely_read`]). An analysis the budget cuts
//! short keeps nothing and gives the error.
//!
//! **Where it stops** (each a copy, never an undercharge): a call whose
//! position has no source span (generated code); a lambda applied where it
//! is written to more than one argument (to one, it is judged as the `let`
//! it runs as); a `case` inside a leaf; a change of a field of a value of an
//! indexed type, or of part of a value reached through a callee's result
//! (owned, so a result holding it is unshared, but no path names it to
//! charge a caller the copy); a part of an argument placed more than
//! three steps deep in a result; a function that isn't a parameter
//! or known callee. A recursive group whose summaries don't settle in a few rounds
//! is analysed as owning nothing.
//!
//! **What a verdict does.** Verdicts only drive the time charges and
//! `W-ARRAY-COPY`. The runtimes copy by reference count, so a wrong verdict
//! understates a cost and never changes a result.
//!
//! **Sites** are keyed by the innermost source span around the call (as
//! the counter sees it while evaluating) and the callee. Summaries and
//! verdicts are worked out on demand from the kernel's bodies, so they
//! need nothing from the check cache.

use std::rc::Rc;

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::registry::Builtin;
use stitchwort_core::{DataId, DefId, ProofMark, ResourceError, Term};
use stitchwort_syntax::Span;

use crate::Elaborator;

/// Why a change of an array is in place or a copy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reason {
    /// In place: a new array (a change's or a builder's result, a
    /// constructor).
    Fresh,
    /// In place: a variable this definition owns, at its last use.
    LastUse,
    /// A copy: the variable is used again afterwards, or an earlier use
    /// that may still hold it is live (`at`, the use).
    UsedLater,
    /// A copy: a lambda captures the variable (`at`, the capture).
    Captured,
    /// A copy: a field of a record that is still used afterwards (`at`).
    LiveRecord,
    /// A copy: a top-level constant, computed once and shared by every use.
    Constant,
    /// A copy: a callback's parameter, where the function calling it isn't
    /// known to hand it over at its last use.
    UnknownCallback,
    /// A copy: a parameter of a function stored in a record (a record of
    /// functions, such as `Graph.Costs`), of one given to an ability's
    /// operation (`State.modify f`), or of a named definition used as a
    /// value where nothing says how it is called. Whether it is shared depends on
    /// how the record's users call the field, which the analysis doesn't
    /// see, so `f.time` charges a copy but nothing warns (consume-once.md
    /// §4 B lets an unknowable site stay silent; SW-6011).
    FieldFunction,
    /// A copy: something this definition doesn't own (a field of a value
    /// that isn't a record, a call whose result may be shared).
    NotOwned,
}

impl Reason {
    /// Whether the change is in place, charged 1.
    pub fn in_place(self) -> bool {
        matches!(self, Reason::Fresh | Reason::LastUse)
    }
}

/// One step of a path into a value, to the array a change relies on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Step {
    /// Field `j` of a record.
    Field(usize),
    /// Field `j` of constructor `c` of a type that isn't a record (`a` in
    /// `Some a`): a value made with another constructor holds no array
    /// there, so the path names nothing in it and nothing is copied.
    Ctor(usize, usize),
    /// Somewhere in an array: the last step of where a part sits, never one
    /// of the path to an array that a change relies on. The array is
    /// unshared whatever its items are, so a change of it doesn't rely on
    /// them, and a value read out of it does (SW-8590).
    Items,
}

impl Step {
    /// The step as the reference counter takes it: (constructor, field),
    /// a record's constructor being 0.
    pub fn ctor_field(self) -> (usize, usize) {
        match self {
            Step::Field(j) => (0, j),
            Step::Ctor(c, j) => (c, j),
            Step::Items => unreachable!("no change relies on a path into an array's items"),
        }
    }
}

/// One call's verdict: at `site`, a call of `callee` whose parameter
/// `param` (the array at `path` in it) it changes. For `set`, `push`
/// and `pop` the change is the call's; for a definition of the program, a
/// copy verdict means the caller is charged the copy of what it passes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verdict {
    /// The definition whose body has the call.
    pub owner: DefId,
    pub site: Span,
    pub callee: DefId,
    pub param: usize,
    pub path: Vec<Step>,
    pub reason: Reason,
    /// The use, capture or record that made it a copy, where known.
    pub at: Option<Span>,
    /// A copy only where a caller shares what it passes ([`Summary::parts`]):
    /// charged here, and warned of there.
    pub quiet: bool,
}

/// Where an owned value comes from, for the summary of a definition that
/// relies on it: a parameter (and the path to the part of it), or what the
/// function parameter `k` returned.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Root {
    /// Parameter `i`, or the part of it at the path. A path through a
    /// constructor that isn't a record's ([`Step::Ctor`]: `a` in `case s of
    /// Some a`) is unshared when the whole argument is, at its last use:
    /// the runtime takes apart a scrutinee nothing uses again. A change of
    /// it charges a caller passing a shared argument the copy of the array
    /// at the path, if the argument's constructors match it (SW-7071).
    Param(usize, Vec<Step>),
    /// Part of parameter `i` at a position no path names: reached through
    /// a callee's result ([`Source::Within`]), `List.headOr`'s element, a
    /// field of a type with indices, or any constructor's field in a group
    /// that settles only without constructor paths.
    /// Unshared when the whole argument is, at its last use, so it may be
    /// returned, but a change of it is a copy.
    Part(usize),
    Result(usize),
    /// An array's items ([`Step::Items`]) that may be shared: with a use of
    /// what was put in, or with each other (`Array.replicate 2 row`).
    Shared,
}

/// What a higher-order function's handing over relies on: the caller's
/// argument for parameter `i` being a last use, or the callback at
/// function parameter `k` returning an unshared value.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Source {
    Param(usize),
    Result(usize),
    /// Only in a result: it holds the part of parameter `i` at the path (a
    /// record field read out of it), so it is unshared when that part of
    /// the argument is at its last use. `W.put`, which rebuilds its record
    /// with the old `n`, returns this, and a fold threading a `W` through
    /// it is in place (SW-6011). A caller following a path into the result
    /// past where the part sits follows the rest of it into the part: a
    /// change of `(bagOf o).items` relies on `o.bag.items` (SW-7073,
    /// SW-7087).
    Part(usize, Vec<Step>),
    /// Only in a result: it holds part of parameter `i` reached through a
    /// constructor that isn't a record's ([`Step::Ctor`], [`Root::Part`]):
    /// `List.headOr`'s element, or `rest` in `Some (rest, x)`. Unshared when the whole
    /// argument is, at its last use; in the caller it is a [`Root::Part`]
    /// of whatever the argument relies on, so no change of it is charged
    /// to a caller (the copy the runtime makes is of the part, not of the
    /// argument).
    Within(usize),
    /// Only in a result: the value here may be shared with anything, so a
    /// caller reaching it is charged a copy; one following a path to
    /// another field isn't. `Store.step`'s trail holds a cell its pruning
    /// also read, but its cells are unshared (SW-7142).
    Shared,
}

/// What a definition's result may share: each source with where in the
/// result it sits ([`Placed::at`]), so that `wrap a = { items = a, .. }`
/// returns `a` at `.items`, not as the whole result (SW-7087).
#[derive(Clone, Debug, PartialEq, Eq)]
enum Res {
    Fresh,
    From(Vec<(Vec<Step>, Source)>),
    Unknown,
}

/// A [`Root`] and where in the value judged it sits: the value at `at` is
/// the root. A part placed deeper than [`MAX_PLACE`] steps sits somewhere
/// at or below `at`, its root a [`Root::Part`], so that a recursive group
/// building a recursive type (`[a, ..build rest]`) still settles. A
/// callback's result ([`Root::Result`]) cut off there stays one, not
/// `exact`: a value holding it inside fresh constructors is unshared when
/// it is, but no path is followed into it, and it is no source whose
/// position a caller follows ([`sources_of`], [`Res::From`]). The flag
/// outlives the cut: `x.a` of a value holding the result cut at `[a, b,
/// c]` holds it at `[b, c]`, short of the cap but still not where it sits.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Placed {
    at: Vec<Step>,
    root: Root,
    exact: bool,
}

/// A call whose result is being judged ([`An::results`]).
struct CallResult {
    /// Its node.
    call: usize,
    /// The parameters its result may hold, or part of.
    held: Vec<usize>,
    /// Those that an array in its result may hold in its items.
    items_held: Vec<usize>,
}

/// The parameters, of `n`, that a result's sources `from` name: those in an
/// array's items if `items`, else the others. A shared part may hold any
/// argument, and so may a callback's result: the callee may hand the callback
/// any of them.
fn named_by(from: &[(Vec<Step>, Source)], n: usize, items: bool) -> Vec<usize> {
    (from.iter())
        .filter(|(at, _)| at.contains(&Step::Items) == items)
        .map(|(_, source)| match *source {
            Source::Param(i) | Source::Part(i, _) | Source::Within(i) => Some(i),
            Source::Result(_) | Source::Shared => None,
        })
        .collect::<Option<Vec<usize>>>()
        .unwrap_or_else(|| (0..n).collect())
}

/// The deepest position a part of a result is placed at exactly.
const MAX_PLACE: usize = 3;

/// The definitions `t` names.
fn named(t: &Term) -> impl Iterator<Item = DefId> + '_ {
    t.subterms().filter_map(|(t, _)| match t {
        Term::Def(d) => Some(*d),
        _ => None,
    })
}

/// What a [`Own::Split`]'s parts rely on to be unshared, all of them, or
/// only those at `step`: the first that fails fails the whole. Every part
/// that can hold an array has an entry, a new one too (relying on nothing),
/// so a `step` with none is one nothing is known of: shared.
fn split_roots(parts: &[(Step, Judged)], step: Option<&Step>) -> Judged {
    if step.is_some_and(|step| !parts.iter().any(|(s, _)| s == step)) {
        return Err((Reason::NotOwned, None));
    }
    parts
        .iter()
        .filter(|(s, _)| step.is_none_or(|step| s == step))
        .try_fold(Vec::new(), |mut all, (_, judged)| {
            all.extend(judged.clone()?);
            Ok(all)
        })
}

/// `placed`, sitting in a larger value at `prefix`: placed `prefix` deeper.
fn place(prefix: &[Step], placed: Vec<Placed>) -> Vec<Placed> {
    placed
        .into_iter()
        .map(|Placed { at, root, exact }| {
            let mut whole = prefix.to_vec();
            whole.extend(at);
            // Which item, and what part of it, isn't told apart.
            let root = match whole.iter().position(|s| *s == Step::Items) {
                Some(i) => {
                    whole.truncate(i + 1);
                    match root {
                        Root::Param(i, _) => Root::Part(i),
                        r => r,
                    }
                }
                None => root,
            };
            if whole.len() <= MAX_PLACE {
                return Placed {
                    at: whole,
                    root,
                    exact,
                };
            }
            whole.truncate(MAX_PLACE);
            let root = match root {
                Root::Param(i, _) => Root::Part(i),
                r => r,
            };
            Placed {
                at: whole,
                root,
                exact: false,
            }
        })
        .collect()
}

/// An array's items, from the judgement of what they are taken from: a
/// failure is theirs, not the array's.
fn items(judged: Judged) -> Vec<Placed> {
    let mut out: Vec<Placed> = Vec::new();
    for p in place(
        &[Step::Items],
        judged.unwrap_or_else(|_| vec![shared_at(&[])]),
    ) {
        if !out.contains(&p) {
            out.push(p);
        }
    }
    out
}

/// Items that may be shared, at `at`.
fn shared_at(at: &[Step]) -> Placed {
    Placed {
        at: at.to_vec(),
        root: Root::Shared,
        exact: true,
    }
}

/// `judged`, of what sits at `below` in the value asked about: where that is
/// in an array's items, a failure is only theirs.
fn below_items(below: &[Step], judged: Judged) -> Judged {
    match judged {
        Err(_) if below.contains(&Step::Items) => Ok(vec![shared_at(&[])]),
        j => j,
    }
}

/// How a path into a value meets a part sitting at `at` in it.
enum Meet<'p> {
    /// The path goes into the part: the rest of it, past `at`.
    Into(&'p [Step]),
    /// The value at the path holds the part, this far below it.
    Holds(&'p [Step]),
    /// The path leads elsewhere: another field, or another constructor.
    Apart,
}

fn meet<'p>(at: &'p [Step], path: &'p [Step]) -> Meet<'p> {
    let common = at.iter().zip(path).take_while(|(a, b)| a == b).count();
    if common == at.len() {
        Meet::Into(&path[common..])
    } else if common == path.len() {
        Meet::Holds(&at[common..])
    } else {
        Meet::Apart
    }
}

/// The roots of the value at `path` in a value whose roots are `placed`.
/// A root the path goes into is followed along the rest of it when
/// `named` (the path names that part to a caller), and is otherwise a
/// [`Root::Part`].
fn follow(placed: Vec<Placed>, path: &[Step], named: bool) -> Judged {
    let mut out = Vec::new();
    // No path names an array's items to a caller, and what a callback
    // returned is one of them or holds one.
    let into_items = path.contains(&Step::Items);
    let named = named && !into_items;
    for Placed { at, root, exact } in placed {
        match meet(&at, path) {
            Meet::Into(rest) => {
                let root = match root {
                    Root::Shared => return Err((Reason::NotOwned, None)),
                    Root::Param(i, _) if into_items => Root::Part(i),
                    Root::Param(i, p) if rest.is_empty() => Root::Param(i, p),
                    Root::Param(i, mut p) if named => {
                        p.extend_from_slice(rest);
                        Root::Param(i, p)
                    }
                    Root::Param(i, _) | Root::Part(i) => Root::Part(i),
                    Root::Result(_) if !rest.is_empty() => return Err((Reason::NotOwned, None)),
                    r @ Root::Result(_) => r,
                };
                out.push(Placed {
                    at: Vec::new(),
                    root,
                    exact: exact && !into_items,
                });
            }
            Meet::Holds(below) => out.push(Placed {
                at: below.to_vec(),
                root,
                exact,
            }),
            Meet::Apart => {}
        }
    }
    Ok(out)
}

/// Some part of a value whose roots are `placed`, it isn't known which:
/// whatever the value relies on, as a part.
fn parts(placed: Vec<Placed>) -> Judged {
    placed
        .into_iter()
        .map(|p| match p.root {
            Root::Param(i, _) | Root::Part(i) => Ok(whole(Root::Part(i))),
            Root::Result(_) | Root::Shared => Err((Reason::NotOwned, None)),
        })
        .collect()
}

/// `root` as the whole value.
fn whole(root: Root) -> Placed {
    Placed {
        at: Vec::new(),
        root,
        exact: true,
    }
}

/// The roots alone, wherever they sit.
fn roots(placed: Vec<Placed>) -> Vec<Root> {
    placed.into_iter().map(|p| p.root).collect()
}

impl Res {
    fn join(self, other: Res) -> Res {
        match (self, other) {
            (Res::Unknown, _) | (_, Res::Unknown) => Res::Unknown,
            (Res::Fresh, r) | (r, Res::Fresh) => r,
            (Res::From(mut a), Res::From(b)) => {
                a.extend(b);
                a.sort_unstable();
                a.dedup();
                Res::From(a)
            }
        }
    }
}

/// A definition's ownership summary (see the module's comment).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Summary {
    /// The parameters (with the path to the array in each) a change relies
    /// on being unshared: a caller passing a shared one pays the copy.
    consumes: Vec<(usize, Vec<Step>)>,
    /// For a parameter in `consumes`, the other parameters the runtime has
    /// dropped before every change that relies on it: each used, if at all,
    /// only in other arms of the `case`s the change is in ([`An::dropped`]).
    /// Kept per root: a change relying on two parameters narrows the
    /// entries of both. A caller may pass a record holding the array,
    /// by name or as a literal, as one of these.
    drops: Vec<(usize, Vec<usize>)>,
    /// As `drops`, but for a parameter that is only read before the change too
    /// (`now.set i (old.getOr i 0)`, [`An::released`]). A run lets go of it
    /// there where the call hands it over ([`An::beside`]). As `parts`, it
    /// decides only warnings.
    releases: Vec<(usize, Vec<usize>)>,
    result: Res,
    /// For function parameter `k` and its argument `j`: handed over at its
    /// last use, relying on these sources, or not (`None`).
    hands: Hands,
    /// The parameters that a change relies on being unshared in a part no path
    /// names to a caller ([`Root::Part`]). The change is charged a copy where
    /// it is, so these decide no charge, only who is warned of it.
    parts: Vec<usize>,
    /// For function parameter `k` and its argument `j`, where `hands` has no
    /// source to name: handed over at its last use, relying on these
    /// parameters being unshared as wholes, or not (`None`). As `parts`, it
    /// decides only warnings.
    gives: Gives,
    /// The abilities it is given (by their operations' types) of which it calls
    /// an operation with a function that changes an array in what it is given:
    /// `State.modify (cells => cells.set i 1)`, here or in a function it names.
    /// The handler of such a computation changes the state it started from, so
    /// a caller that uses that again is told ([`An::tell_of_start`]). As
    /// `parts`, it decides only warnings.
    changes_by: Vec<DataId>,
    /// The abilities it is given of which its result may hold what an operation
    /// answered: `State.get ()`, or a call of another such function. As `parts`,
    /// it decides only warnings.
    hands_back: Vec<DataId>,
}

/// [`Summary::hands`], keyed by (function parameter, its argument).
type Hands = Vec<((usize, usize), Option<Sources>)>;

/// [`Summary::gives`], keyed as [`Hands`].
type Gives = Vec<((usize, usize), Option<Vec<usize>>)>;

/// What a handed-over value relies on: each source with where in the value
/// it sits, so that `f (Some a)` hands `a` at `[Ctor(1, 0)]` and `f { inner
/// = p, .. }` hands `p` at `.inner`. A path the callback follows into its
/// parameter is followed past that position into the caller's argument
/// (SW-7093). Every position is exact and at most [`MAX_PLACE`] deep: a
/// source that would sit deeper, or a callback's result cut off where it
/// was placed ([`Placed`]), makes the handing over fail.
type Sources = Vec<(Vec<Step>, Source)>;

impl Summary {
    /// Knows nothing: relies on nothing, so changes in it are copies.
    fn opaque() -> Summary {
        Summary {
            consumes: Vec::new(),
            drops: Vec::new(),
            releases: Vec::new(),
            result: Res::Unknown,
            hands: Vec::new(),
            parts: Vec::new(),
            gives: Vec::new(),
            changes_by: Vec::new(),
            hands_back: Vec::new(),
        }
    }

    /// Whether `other` says the same of everything a charge rests on.
    fn charges_as(&self, other: &Summary) -> bool {
        self.consumes == other.consumes
            && self.drops == other.drops
            && self.result == other.result
            && self.hands == other.hands
    }

    fn gives(&self, k: usize, j: usize) -> Option<&Vec<usize>> {
        (self.gives.iter())
            .find(|(at, _)| *at == (k, j))
            .and_then(|(_, params)| params.as_ref())
    }

    /// How many arguments function parameter `k` takes: every one has an
    /// entry in `hands`, from the optimistic start on.
    fn callback_arity(&self, k: usize) -> usize {
        self.hands.iter().filter(|((f, _), _)| *f == k).count()
    }

    /// The parameters, with the path to the array in each, a change relies
    /// on being unshared.
    pub(crate) fn consumes(&self) -> &[(usize, Vec<Step>)] {
        &self.consumes
    }

    /// Whether the runtime has dropped parameter `j` before every change
    /// relying on parameter `k` ([`Summary::drops`]).
    fn drops(&self, k: usize, j: usize) -> bool {
        (self.drops.iter()).any(|(c, dropped)| *c == k && dropped.contains(&j))
    }

    /// Whether a run lets go of parameter `j` before every change relying on
    /// parameter `k`, if it is handed over ([`Summary::releases`]).
    fn releases(&self, k: usize, j: usize) -> bool {
        (self.releases.iter()).any(|(c, released)| *c == k && released.contains(&j))
    }

    fn hands(&self, k: usize, j: usize) -> Option<&Sources> {
        (self.hands.iter())
            .find(|(at, _)| *at == (k, j))
            .and_then(|(_, s)| s.as_ref())
    }
}

/// The analysis's results so far: summaries and verdicts by definition.
#[derive(Default)]
pub(crate) struct Table {
    summaries: HashMap<DefId, Rc<Summary>>,
    /// Groups being analysed, whose summaries are provisional.
    busy: HashSet<DefId>,
    /// Definitions whose verdicts are recorded.
    done: HashSet<DefId>,
    /// The verdicts in each definition's body, by call. Kept apart by the
    /// definition whose body it is: a lifted helper's calls have their
    /// owner's places, and one's verdict says nothing about the other's.
    sites: HashMap<DefId, HashMap<(Span, DefId), Vec<Verdict>>>,
    /// [`Elaborator::copies_told`], by definition.
    told: HashMap<DefId, Vec<Verdict>>,
    /// [`Elaborator::copies_inside`], by definition.
    inside: HashMap<DefId, Vec<Verdict>>,
    /// What was found by looking inside a function called, for each set of
    /// values it was asked with ([`An::look_inside`]).
    looked: HashMap<DefId, Vec<(Vec<OperationValue>, Looked)>>,
    /// [`An::only_handed_on`], by definition and parameter: the walk of a
    /// whole body, asked for at every call of it, and so once for each of a
    /// recursive function's own calls. Kept only while some group is `busy`,
    /// when no definition can change.
    handed_on: HashMap<(DefId, usize), HandedOn>,
}

/// The parameters a parameter is only handed on to, or `None` if it's read.
type HandedOn = Option<Rc<[(DefId, usize)]>>;

/// What a call does to what an operation's handler holds, of the values it was
/// asked with.
#[derive(Clone)]
struct Looked {
    /// Whether a change copies because of one of them.
    copies: bool,
    /// [`Analysis::left`].
    left: Option<Vec<Vec<Replaced>>>,
}

/// The most functions looked into for one call written in a definition, and how
/// deep in one another. Past either, a call that changes what a value read
/// before may hold is told of.
const LOOKS: usize = 64;
const LOOKS_DEEP: usize = 8;

/// The functions being looked into for one call ([`An::look_inside`]).
#[derive(Default)]
struct Looks {
    begun: std::cell::Cell<usize>,
    /// Those not finished yet, innermost last, with what each was asked with.
    open: std::cell::RefCell<Vec<(DefId, Vec<OperationValue>)>>,
    /// Whether an answer since the outermost began rests on one that isn't
    /// finished, or on a limit: such an answer isn't kept.
    assumed: std::cell::Cell<bool>,
}

/// A group being analysed. Dropped before it is `finished` (the budget ran
/// out part way, or a panic), it takes the group's provisional summaries with
/// it: they start optimistic, so one left behind would charge a later
/// declaration too little (SW-8590).
struct Unfinished<'a> {
    table: &'a std::cell::RefCell<Table>,
    ids: Vec<DefId>,
    finished: bool,
}

impl Drop for Unfinished<'_> {
    fn drop(&mut self) {
        // Borrowed only if a panic unwinds through a borrow.
        let Ok(mut table) = self.table.try_borrow_mut() else {
            return;
        };
        if !self.finished {
            for id in &self.ids {
                table.busy.remove(id);
                table.summaries.remove(id);
            }
        }
        if table.busy.is_empty() {
            table.handed_on = HashMap::default();
        }
    }
}

/// What the reference counter charges at one call, as `f.time` does
/// (`reference::SiteCharge` in core's test-only evaluator): a change in
/// place costs 1, and a call passing a shared array to a parameter its
/// callee changes pays a copy of each listed one (parameter, path to the
/// array in it).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SiteCharge {
    InPlace,
    Copies(Vec<(usize, Vec<Step>)>),
}

/// A call, by its place in the source and its callee, and what the reference
/// counter charges there.
pub type ChargedSite = ((Span, DefId), SiteCharge);

impl Elaborator {
    /// The verdicts at the call of `callee` at `site`, its definition
    /// analysed first.
    pub(crate) fn consume_verdicts(
        &self,
        owner: DefId,
        site: Option<Span>,
        callee: DefId,
    ) -> Result<Vec<Verdict>, ResourceError> {
        self.consume_group(owner)?;
        let Some(site) = site else {
            return Ok(Vec::new());
        };
        let table = self.caches.consume.borrow();
        Ok((table.sites.get(&owner))
            .and_then(|sites| sites.get(&(site, callee)))
            .cloned()
            .unwrap_or_default())
    }

    /// Every verdict in `id`'s body: for the copy warning (SW-5908) and
    /// tests.
    pub fn consume_verdicts_of(&self, id: DefId) -> Result<Vec<Verdict>, ResourceError> {
        self.consume_group(id)?;
        let mut out: Vec<Verdict> = (self.caches.consume.borrow().sites.get(&id).into_iter())
            .flat_map(|sites| sites.values().flatten())
            .cloned()
            .collect();
        out.sort_by_key(|v| (v.site.start, v.callee.0, v.param));
        Ok(out)
    }

    /// The calls in `id`'s body that pass something shared for a parameter
    /// whose unnamed parts the callee changes ([`Summary::parts`]): each makes
    /// the callee copy, which is charged there and not here.
    pub fn copies_told(&self, id: DefId) -> Result<Vec<Verdict>, ResourceError> {
        self.consume_group(id)?;
        let table = self.caches.consume.borrow();
        Ok(table.told.get(&id).cloned().unwrap_or_default())
    }

    /// The changes given to an operation (`State.modify f`) that copy because
    /// `id` holds what it read before (`State.get`), where `id`'s own verdicts
    /// don't say so: each in a `match` lifted out of `id`, or a call in `id`'s
    /// body of a function that makes one. Charged where the change is, whoever
    /// calls it.
    pub fn copies_inside(&self, id: DefId) -> Result<Vec<Verdict>, ResourceError> {
        self.consume_group(id)?;
        let table = self.caches.consume.borrow();
        Ok(table.inside.get(&id).cloned().unwrap_or_default())
    }

    /// What the reference counter charges at each call, for every
    /// definition: `set`, `push` and `pop` in place where the verdict says
    /// so, and the copies callers pay where they pass a shared array to a
    /// parameter that is changed. Analyses every definition.
    pub fn consume_sites(&self) -> Result<Vec<ChargedSite>, ResourceError> {
        for id in self.kernel.env.def_ids() {
            // Time functions repeat their definition's calls as arguments
            // at the same spans; they are never counted.
            let name = self.kernel.def(id).name().to_string();
            let time = [crate::time::SUFFIX, crate::time::FAIL_SUFFIX]
                .iter()
                .any(|suffix| name.ends_with(&format!(".{suffix}")));
            if self.analysable(id) && !time {
                self.consume_group(id)?;
            }
        }
        let table = self.caches.consume.borrow();
        let mut out = Vec::new();
        type Copies = Vec<(usize, Vec<Step>)>;
        let mut copied: HashMap<(Span, DefId), Copies> = HashMap::default();
        // The counter doesn't know whose body it is in, so a call two bodies
        // have is in place only if it is in both.
        let mut sites: HashMap<(Span, DefId), Vec<&Verdict>> = HashMap::default();
        for (key, verdicts) in table.sites.values().flatten() {
            sites.entry(*key).or_default().extend(verdicts);
        }
        for (key, verdicts) in &sites {
            if self.consuming_native(key.1).is_some() {
                if verdicts.iter().all(|v| v.reason.in_place()) {
                    out.push((*key, SiteCharge::InPlace));
                }
            } else {
                // The counter sees a call of a name as the call behind it.
                for v in verdicts.iter().filter(|v| !v.reason.in_place()) {
                    let (callee, param) = self.behind_names(key.1, v.param);
                    let copies = copied.entry((key.0, callee)).or_default();
                    copies.push((param, v.path.clone()));
                }
            }
        }
        for (key, mut copies) in copied {
            copies.sort();
            copies.dedup();
            out.push((key, SiteCharge::Copies(copies)));
        }
        out.sort_by_key(|((s, c), _)| (s.file.index(), s.start, s.end, c.0));
        Ok(out)
    }

    /// The array parameter of `set`, `push` or `pop`, if `id` is one.
    pub(crate) fn consuming_native(&self, id: DefId) -> Option<usize> {
        let r = self.kernel.env.registry();
        [Builtin::ArraySet, Builtin::ArrayPush, Builtin::ArrayPop]
            .iter()
            .any(|b| r.is_def(*b, id))
            .then(|| self.array_param(id))
            .flatten()
    }

    /// The array parameter of a reading native (`size`, `get`, `getOr`,
    /// `getLt`, the `toList` field): a use that holds nothing afterwards.
    fn reading_native(&self, id: DefId) -> Option<usize> {
        let r = self.kernel.env.registry();
        let reads = [
            Builtin::ArraySize,
            Builtin::ArrayGet,
            Builtin::ArrayGetOr,
            Builtin::ArrayGetLt,
        ]
        .iter()
        .any(|b| r.is_def(*b, id));
        (reads || (!r.is_runtime_native(id) && self.native_owner(id)))
            .then(|| self.array_param(id))
            .flatten()
    }

    /// Whether a saturated call of `id` with `args` has a result whose type
    /// cannot contain an array: no `Array` anywhere in it (through the
    /// fields of the data types it names), no type variable that could stand
    /// for one, no function type (a closure may capture one). Such a result
    /// holds nothing of the arguments, so passing a value to the call is a
    /// read, as `getOr` is: `let r := f game; game.say r` changes `game`'s
    /// array in place when `f` returns a `Nat` (SW-6562). A type parameter
    /// of `id` is read as the type passed for it, so `Set.insert` on a
    /// `Set Nat` holds nothing (SW-6608); a data type's parameters that
    /// aren't types (an `Ord` instance) and its indices hold nothing.
    fn result_holds_nothing(&self, id: DefId, args: &[(&Rc<Term>, stitchwort_core::Icit)]) -> bool {
        self.result_holds_no(Held::Array, id, args)
    }

    /// [`Self::result_holds_nothing`], or the same of a function.
    fn result_holds_no(
        &self,
        held: Held,
        id: DefId,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
    ) -> bool {
        let mut ty = self.kernel.def(id).ty().strip_loc();
        for _ in 0..args.len() {
            let Term::Pi(_, _, _, cod, _) = ty else {
                return false;
            };
            ty = cod.strip_loc();
        }
        self.holds_no(held, ty, args)
    }

    /// Whether `id`'s parameter `k` is of a type that holds no array, as
    /// [`Self::result_holds_nothing`] reads one: a `Nat`, say. A type naming
    /// an earlier parameter (a type variable) may hold one; a parameter
    /// that is itself a type (of a `Sort`) holds nothing, being erased.
    fn param_holds_nothing(&self, id: DefId, k: usize) -> bool {
        let mut ty = self.kernel.def(id).ty().strip_loc();
        for _ in 0..k {
            let Term::Pi(_, _, _, cod, _) = ty else {
                return false;
            };
            ty = cod.strip_loc();
        }
        let Term::Pi(_, _, dom, _, _) = ty else {
            return false;
        };
        self.holds_nothing(dom, &[])
    }

    /// Whether a value of type `ty` holds no array, `ty` under parameters
    /// given `args` ([`Self::result_holds_nothing`]); a variable past them
    /// may stand for any type.
    fn holds_nothing(&self, ty: &Term, args: &[(&Rc<Term>, stitchwort_core::Icit)]) -> bool {
        self.holds_no(Held::Array, ty, args)
    }

    /// [`Self::holds_nothing`], or the same of a function: an `Array Nat`
    /// holds none.
    // Depth: two frames. Only `Held::Given` calls `holds_nothing`, which asks
    // for `Held::Array`.
    fn holds_no(&self, held: Held, ty: &Term, args: &[(&Rc<Term>, stitchwort_core::Icit)]) -> bool {
        /// Where a type is read: `id`'s result type, under its parameters; a
        /// type passed for one, in the caller's context, where a variable is
        /// unknown; or a constructor's field `k`, whose context is the data
        /// type's parameters then the `k` earlier fields.
        #[derive(Clone, Copy)]
        enum At {
            Result,
            Caller,
            Field(usize),
        }
        let n = args.len();
        let registry = self.kernel.env.registry();
        let mut seen: HashSet<DataId> = HashSet::default();
        // In a field, a variable reaching past the fields is a parameter,
        // standing for an argument already checked; one naming an earlier
        // field is unknown (`MkBox (t: Type) (v: t)`: `v` may be an array).
        // No binder is entered (a function type is refused), so an index is
        // read as it stands.
        let mut work: Vec<(&Term, At)> = vec![(ty, At::Result)];
        while let Some((t, at)) = work.pop() {
            match (t.strip_loc(), at) {
                (Term::Sort(_) | Term::Nat(_) | Term::Chars(_), _) => {}
                (Term::Var(ix), At::Field(k)) if *ix >= k => {}
                (Term::Var(ix), At::Result) if *ix < n => {
                    work.push((&**args[n - 1 - ix].0, At::Caller));
                }
                // A quotient's value is a representative (`Map`'s `raw`).
                (Term::Quot(stitchwort_core::QuotForm::Type, quot_args, _, _), _) => {
                    let Some(carrier) = quot_args.first() else {
                        return false;
                    };
                    work.push((&**carrier, at));
                }
                (Term::Data(d, data_args), _) => {
                    if held != Held::Function && registry.is_data(Builtin::Array, *d) {
                        return false;
                    }
                    let data = self.kernel.env.data(*d);
                    // Parameters only, and only those that are types.
                    let types = data.params().iter().map(|(_, p)| p.is_type_former_type());
                    work.extend(
                        data_args
                            .iter()
                            .zip(types)
                            .filter(|(_, ty)| *ty)
                            .map(|(a, _)| (&**a, at)),
                    );
                    if seen.insert(*d) {
                        for ctor in data.ctors() {
                            let kept = ctor.fields.iter().zip(&ctor.field_erased);
                            work.extend(kept.enumerate().filter_map(|(k, ((_, f), erased))| {
                                (!*erased).then_some((f, At::Field(k)))
                            }));
                        }
                    }
                }
                // Who has the function may get at what it answers with, and at
                // what it gives a function it is given. Neither type may
                // depend on anything.
                (Term::Pi(_, _, from, to, _), _)
                    if held == Held::Given
                        && ![from, to]
                            .iter()
                            .any(|t| (t.subterms()).any(|(t, _)| matches!(t, Term::Var(_))))
                        && self.holds_nothing(from, &[]) =>
                {
                    work.push((&**to, At::Caller));
                }
                _ => return false,
            }
        }
        true
    }

    /// Whether `id` builds a new array: `Array.replicate`, or a change.
    fn fresh_native(&self, id: DefId) -> bool {
        let r = self.kernel.env.registry();
        [
            Builtin::ArraySet,
            Builtin::ArrayPush,
            Builtin::ArrayPop,
            Builtin::ArrayReplicate,
        ]
        .iter()
        .any(|b| r.is_def(*b, id))
    }

    /// Whether the type of an array native's items, the type it takes first,
    /// is given in `args` and holds no array.
    fn items_hold_nothing(&self, args: &[(&Rc<Term>, stitchwort_core::Icit)]) -> bool {
        (args.first()).is_some_and(|(ty, _)| self.holds_nothing(ty, &[]))
    }

    /// Whether a saturated call of `id` with `args` returns an array whose
    /// items hold no array ([`Self::result_holds_nothing`]).
    fn result_items_hold_nothing(
        &self,
        id: DefId,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
    ) -> bool {
        let mut ty = self.kernel.def(id).ty().strip_loc();
        for _ in 0..args.len() {
            let Term::Pi(_, _, _, cod, _) = ty else {
                return false;
            };
            ty = cod.strip_loc();
        }
        matches!(ty, Term::Data(d, of)
            if self.kernel.env.registry().is_data(Builtin::Array, *d)
                && of.first().is_some_and(|item| self.holds_nothing(item, args)))
    }

    pub(crate) fn array_param(&self, id: DefId) -> Option<usize> {
        let r = self.kernel.env.registry();
        let mut ty = self.kernel.def(id).ty().strip_loc();
        let mut k = 0;
        while let Term::Pi(_, _, dom, cod, _) = ty {
            if let Term::Data(d, _) = dom.strip_loc()
                && r.is_data(Builtin::Array, *d)
            {
                return Some(k);
            }
            k += 1;
            ty = cod.strip_loc();
        }
        None
    }

    /// Where `id` is only another definition's name, perhaps given its first
    /// arguments (`def alias: Array Nat → Array Nat := setFirst`, `eta i :=
    /// setAt i`): that definition and how many arguments it is given.
    /// `alias x` is the call `setFirst x`, so what `setFirst` changes in the
    /// arguments it still takes is the caller's to be charged for, at `id`'s
    /// positions past its own parameters (SW-8590).
    fn names_another(&self, id: DefId) -> Option<(DefId, usize)> {
        if !self.analysable(id) {
            return None;
        }
        let def = self.kernel.def(id);
        let body = def.computing_body()?;
        if body.count_lams() < def.arity() {
            return None;
        }
        match crate::time::spine(peel(body.peel_lams(def.arity()))) {
            // Given itself (`f (call f)`), its two uses have the same key.
            (Term::Def(g), given)
                if self.analysable(*g)
                    && !given.iter().any(|(a, _)| {
                        (a.subterms()).any(|(t, _)| matches!(t, Term::Def(h) if h == g))
                    }) =>
            {
                Some((*g, given.len()))
            }
            _ => None,
        }
    }

    /// The definition that argument `k` of a call of `id` is a parameter of,
    /// and which: past `id`'s own parameters, one of the definition it is a
    /// name for ([`Self::names_another`]).
    fn behind_names(&self, id: DefId, k: usize) -> (DefId, usize) {
        let mut seen = HashSet::default();
        let (mut at, mut param) = (id, k);
        while seen.insert(at) {
            let Some(past) = param.checked_sub(self.kernel.def(at).arity()) else {
                return (at, param);
            };
            let Some((g, given)) = self.names_another(at) else {
                return (at, param);
            };
            (at, param) = (g, past + given);
        }
        (id, k)
    }

    /// How many arguments make a call of `id`: its parameters, and where it
    /// is another definition's name, those that one still takes.
    fn call_arity(&self, id: DefId) -> usize {
        let mut seen = HashSet::default();
        // `at`'s argument `k` is the call's argument `k + shift`.
        let (mut at, mut shift, mut takes) = (id, 0, 0);
        while seen.insert(at) {
            let arity = self.kernel.def(at).arity() as isize;
            takes = takes.max(arity + shift);
            let Some((g, given)) = self.names_another(at) else {
                break;
            };
            (at, shift) = (g, shift + arity - given as isize);
        }
        takes.unsigned_abs()
    }

    pub(crate) fn analysable(&self, id: DefId) -> bool {
        let def = self.kernel.def(id);
        !def.proof()
            && def.state() == stitchwort_core::globals::State::Final
            && def.computing_body().is_some()
            && !def.ty().is_type_former_type()
            && !self.kernel.env.builtins().has_native(id)
    }

    /// `id`'s summary, its group analysed first if need be. One that isn't
    /// analysable changes no array a caller could be charged for. The error
    /// if the budget ran out before it was known: nothing is kept then.
    pub(crate) fn consume_summary(&self, id: DefId) -> Result<Rc<Summary>, ResourceError> {
        if let Some(s) = self.caches.consume.borrow().summaries.get(&id) {
            // A memo keyed by a declaration: a hit is a read of it.
            crate::reads::note_row(stitchwort_core::globals::HashKey::Def(id));
            return Ok(s.clone());
        }
        if !self.analysable(id) {
            return Ok(Rc::new(Summary::opaque()));
        }
        self.consume_group(id)?;
        Ok((self.caches.consume.borrow().summaries.get(&id))
            .cloned()
            .expect("a finished group has its summaries"))
    }

    /// [`Self::consume_summary`] inside the analysis. Opaque if the budget
    /// has run out, which is no answer: [`Self::consume_group`] sees that it
    /// has and keeps nothing that rests on this.
    fn summary_so_far(&self, id: DefId) -> Rc<Summary> {
        self.consume_summary(id)
            .unwrap_or_else(|_| Rc::new(Summary::opaque()))
    }

    /// Analyses `id`'s recursive group, if it isn't yet: its summaries to a
    /// fixed point from an optimistic start, then its verdicts. Where the
    /// budget runs out part way, nothing about the group is kept, and the
    /// error says so.
    fn consume_group(&self, id: DefId) -> Result<(), ResourceError> {
        {
            let table = self.caches.consume.borrow();
            if table.done.contains(&id) || table.busy.contains(&id) {
                return Ok(());
            }
        }
        if !self.analysable(id) {
            return Ok(());
        }
        let budget = &self.kernel.machine.budget;
        budget.nesting("last-use analysis")?;
        let ids: Vec<DefId> = match self.kernel.def(id).group() {
            Some(group) => group
                .iter()
                .copied()
                .filter(|g| self.analysable(*g))
                .collect(),
            None => vec![id],
        };
        self.caches
            .consume
            .borrow_mut()
            .busy
            .extend(ids.iter().copied());
        let mut unfinished = Unfinished {
            table: &self.caches.consume,
            ids: ids.clone(),
            finished: false,
        };
        // A recursive walk down a recursive type (`pushEach rest` on the
        // tail of `[a, ..rest]`) gives its head a path one step longer each
        // round, which never settles; without constructor paths the head
        // is a [`Root::Part`] and the rest of the group still settles.
        // Placements in results ([`Placed`]) are kept in the retry: they
        // grow by a step a round only up to [`MAX_PLACE`], so they take a
        // few of the rounds (`[a, ..build rest]` settles in about five),
        // and a group they alone kept from settling would be opaque, a
        // loss of precision only.
        let mut settled = false;
        // Whether the last round left `parts` and `gives` as they were too.
        let mut quiet_settled = false;
        let mut ctors = true;
        loop {
            {
                let mut table = self.caches.consume.borrow_mut();
                for &m in &ids {
                    table.summaries.insert(m, Rc::new(self.optimistic(m)));
                }
            }
            for _ in 0..8 {
                let (moved, changed) = self.consume_round(&ids, ctors);
                quiet_settled = !moved;
                if !changed {
                    settled = true;
                    break;
                }
            }
            if settled || !ctors {
                break;
            }
            ctors = false;
        }
        // What only warnings rest on has rounds of its own, so that it can't
        // keep what is charged from settling. Unsettled, each change is told
        // of where it is made.
        for _ in 0..8 {
            if !settled || quiet_settled {
                break;
            }
            quiet_settled = !self.consume_round(&ids, ctors).0;
        }
        let tell = settled && quiet_settled;
        if settled && !tell {
            let mut table = self.caches.consume.borrow_mut();
            for m in &ids {
                let mut s = (**table.summaries.get(m).expect("inserted above")).clone();
                s.parts.clear();
                s.gives.clear();
                s.releases.clear();
                table.summaries.insert(*m, Rc::new(s));
            }
        }
        let mut verdicts = Vec::new();
        let mut told = Vec::new();
        let mut inside = Vec::new();
        for &m in &ids {
            if !settled {
                self.caches
                    .consume
                    .borrow_mut()
                    .summaries
                    .insert(m, Rc::new(Summary::opaque()));
            }
        }
        for &m in &ids {
            let found = self.analyse(m, settled, ctors, tell);
            verdicts.extend(found.verdicts);
            told.push((m, found.told));
            inside.push((m, found.inside));
            verdicts.extend(self.unrun_verdicts(m, ctors));
        }
        // Every walk above stops short once the budget has run out, and it
        // stays run out, so this sees it wherever it happened.
        if let Some(e) = budget.exhausted() {
            return Err(e);
        }
        unfinished.finished = true;
        let mut table = self.caches.consume.borrow_mut();
        for v in verdicts {
            let owned = table.sites.entry(v.owner).or_default();
            let entry = owned.entry((v.site, v.callee)).or_default();
            if !entry.contains(&v) {
                entry.push(v);
            }
        }
        table.told.extend(told);
        table.inside.extend(inside);
        for &m in &ids {
            table.busy.remove(&m);
            table.done.insert(m);
        }
        Ok(())
    }

    /// One round of the fixed point over the group `ids`: whether a summary
    /// moved, and whether in something a charge rests on.
    fn consume_round(&self, ids: &[DefId], ctors: bool) -> (bool, bool) {
        let (mut moved, mut changed) = (false, false);
        for &m in ids {
            let s = self.analyse(m, true, ctors, true).summary;
            let mut table = self.caches.consume.borrow_mut();
            let old = table
                .summaries
                .get(&m)
                .expect("a group starts with its summaries");
            if **old != s {
                moved = true;
                changed |= !old.charges_as(&s);
                table.summaries.insert(m, Rc::new(s));
            }
        }
        (moved, changed)
    }

    /// A summary that hands every callback's arguments over, relies on
    /// nothing and returns something fresh: the start of the fixed point.
    fn optimistic(&self, id: DefId) -> Summary {
        let mut hands = Vec::new();
        for (k, arity) in self.function_params(id) {
            for j in 0..arity {
                hands.push(((k, j), Some(Vec::new())));
            }
        }
        let gives = (hands.iter())
            .map(|(at, _)| (*at, Some(Vec::new())))
            .collect();
        Summary {
            consumes: Vec::new(),
            drops: Vec::new(),
            releases: Vec::new(),
            result: Res::Fresh,
            hands,
            parts: Vec::new(),
            gives,
            changes_by: Vec::new(),
            hands_back: Vec::new(),
        }
    }

    /// `id`'s function parameters, with how many arguments each takes.
    fn function_params(&self, id: DefId) -> Vec<(usize, usize)> {
        let def = self.kernel.def(id);
        let mut out = Vec::new();
        let mut ty = def.ty().strip_loc();
        for k in 0..def.arity() {
            let Term::Pi(_, _, dom, cod, mark) = ty else {
                break;
            };
            if !mark.is_proof() && crate::time::is_function(dom) {
                let mut arity = 0;
                let mut t = dom.strip_loc();
                while let Term::Pi(_, _, _, c, _) = t {
                    arity += 1;
                    t = c.strip_loc();
                }
                out.push((k, arity));
            }
            ty = cod.strip_loc();
        }
        out
    }

    /// Which of `id`'s first `n` parameters are erased: proofs and types.
    fn erased_params(&self, id: DefId, n: usize) -> Vec<bool> {
        let mut out = Vec::with_capacity(n);
        let mut ty = self.kernel.def(id).ty().strip_loc();
        while out.len() < n {
            match ty {
                Term::Pi(_, _, dom, cod, mark) => {
                    out.push(mark.is_proof() || dom.is_type_former_type());
                    ty = cod.strip_loc();
                }
                _ => out.push(false),
            }
        }
        out
    }

    /// The body of `id` the analysis reads, for every question it asks: the
    /// one the runtimes run, so that what it says a call changes, reads and
    /// returns is what happens. That is the run body, where there is one,
    /// with one exception.
    ///
    /// A lifted `match`'s helper given `let`s as parameters is the usual one
    /// (`Elaborator::run_body` in `lift.rs`): it reads a `let` its kernel body
    /// makes anew from the variables it was computed from, so that a change
    /// of the `let` is a change of the caller's value (SW-8590).
    ///
    /// The exception is a run body that calls a definition the kernel body
    /// doesn't: a run twin (`owner.f%run`, `run_lets.rs`) or a built-in's
    /// loop (`RUN_LOOPS`). `f.time` walks kernel bodies, and would find no
    /// verdict for such a call. The kernel body is a program too, one that
    /// makes each `let` the twin is given again at every call, from what it
    /// was made from; its time counts all of those, and the last-use
    /// analysis of it sees that what the `let` was made from is used again.
    /// So it is judged whole, as that program: nothing about it is taken
    /// from the run body.
    fn analysed_body(&self, id: DefId) -> Option<&Term> {
        let def = self.kernel.def(id);
        let kernel = def.computing_body()?;
        let Some(run) = def.own_run_body() else {
            return Some(kernel);
        };
        if crate::time::runs_step(def.name().as_ref(), def.arity(), run, &self.kernel) {
            return Some(run);
        }
        let known: HashSet<DefId> = named(kernel).collect();
        Some(if named(run).all(|d| known.contains(&d)) {
            run
        } else {
            kernel
        })
    }

    /// The verdicts of the calls in `id`'s kernel body, where `f.time` looks
    /// for them, that its [`Self::analysed_body`] doesn't have: those in a
    /// `let` that body is given and the kernel's makes anew. The runtimes
    /// don't make these calls, so each change in them copies nothing.
    fn unrun_verdicts(&self, id: DefId, ctors: bool) -> Vec<Verdict> {
        let def = self.kernel.def(id);
        let (Some(run), Some(kernel)) = (self.analysed_body(id), def.computing_body()) else {
            return Vec::new();
        };
        if std::ptr::eq(run, &**kernel)
            || crate::time::runs_step(def.name().as_ref(), def.arity(), run, &self.kernel)
        {
            return Vec::new();
        }
        let mut places: HashSet<Span> = (run.subterms())
            .filter_map(|(t, _)| match t {
                Term::Loc(at, _) => Some(*at),
                _ => None,
            })
            .collect();
        places.insert(def.span());
        let mut verdicts = self
            .analyse_body(id, kernel, true, ctors, false, Context::default())
            .verdicts;
        verdicts.retain(|v| !places.contains(&v.site));
        for v in &mut verdicts {
            v.reason = Reason::Fresh;
            v.at = None;
            v.quiet = false;
        }
        verdicts
    }

    /// One pass over `id`'s body with the summaries as they stand: its
    /// summary, its verdicts and what it is told of ([`Self::copies_told`]).
    /// With `owning` false nothing is owned; with `tell` false no caller is
    /// told of a change made here, so none is quiet.
    fn analyse(&self, id: DefId, owning: bool, ctors: bool, tell: bool) -> Analysis {
        let body = self.analysed_body(id).expect("analysable");
        self.analyse_body(id, body, owning, ctors, tell, Context::default())
    }

    /// [`Self::analyse`], of `body` as `id`'s.
    fn analyse_body(
        &self,
        id: DefId,
        body: &Term,
        owning: bool,
        ctors: bool,
        tell: bool,
        context: Context,
    ) -> Analysis {
        let def = self.kernel.def(id);
        let n = def.arity();
        let functions = self.function_params(id);
        let erased = self.erased_params(id, n);
        let mut env = Vec::new();
        for (k, &erased_k) in erased.iter().enumerate().take(n) {
            let own = if !owning {
                Own::No(Reason::NotOwned)
            } else if let Some(&(f, _)) = functions.iter().find(|(f, _)| *f == k) {
                Own::Function(f)
            } else if erased_k {
                Own::No(Reason::NotOwned)
            } else if self.param_holds_nothing(id, k) {
                Own::Nothing
            } else {
                Own::Roots(vec![whole(Root::Param(k, Vec::new()))])
            };
            env.push(Slot {
                own,
                lam: 0,
                key: (0, k),
            });
        }
        let start = self.optimistic(id);
        let mut a = An {
            e: self,
            id,
            owning,
            ctors,
            tell,
            consumes: Vec::new(),
            drops: Vec::new(),
            releases: Vec::new(),
            judging: std::cell::Cell::new(None),
            results: std::cell::RefCell::new(Vec::new()),
            let_values: HashMap::default(),
            result: Res::Fresh,
            hands: start.hands,
            parts: Vec::new(),
            gives: start.gives,
            operation_values: context.values,
            changes_by: Vec::new(),
            hands_back: Vec::new(),
            gives_nothing: HashSet::default(),
            operand: None,
            verdicts: Vec::new(),
            told: Vec::new(),
            inside: Vec::new(),
            looks: context.looks,
            placed: 0,
            left: None,
        };
        let mut tree = body.peel_lams(n);
        // A body that is a lambda past the arity (a function value) is a
        // leaf: the lambda isn't a callback of anything known.
        if n == 0 && matches!(tree, Term::Lam(..)) {
            tree = body;
        }
        // The root's location is gone (`peel_lams`): its calls are keyed by
        // the definition's span, as the counter and `f.time` key them.
        a.tree(tree, &mut env, Some(def.span()));
        if owning && let Some((g, given)) = self.names_another(id) {
            a.leave_to_callers(g, given, n);
        }
        let mut consumes = a.consumes;
        consumes.sort();
        consumes.dedup();
        let mut drops = a.drops;
        drops.sort();
        let mut releases = a.releases;
        releases.sort();
        let mut parts = a.parts;
        parts.sort_unstable();
        parts.dedup();
        // One handled here is no caller's: only those its type names.
        let named: HashSet<DataId> = (def.ty().subterms())
            .filter_map(|(t, _)| match t {
                Term::Data(d, _) => Some(*d),
                _ => None,
            })
            .collect();
        let callers = |mut abilities: Vec<DataId>| {
            abilities.retain(|d| named.contains(d));
            abilities.sort_unstable_by_key(|d| d.0);
            abilities.dedup();
            abilities
        };
        Analysis {
            summary: Summary {
                consumes,
                drops,
                releases,
                result: a.result,
                hands: a.hands,
                parts,
                gives: a.gives,
                changes_by: callers(a.changes_by),
                hands_back: callers(a.hands_back),
            },
            verdicts: a.verdicts,
            told: a.told,
            inside: a.inside,
            left: a.left,
        }
    }
}

/// A variable's ownership in the analysis.
#[derive(Clone, Debug)]
enum Own {
    /// Owned: unshared if each of these is (none: fresh), each where it
    /// sits in the value.
    Roots(Vec<Placed>),
    /// Field `j` of constructor `c` in a `case` on the variable with key
    /// `scrutinee`, of data `d` (`scrutinee, c, j, d`).
    Field(Key, usize, usize, DataId),
    /// Field `j` of the variable with key `src`, bound by a `let` that
    /// projects it (`let a := %p.fst`, which is how a tuple pattern in a
    /// lambda's parameters or a `let` binds): `at` is the projection's
    /// variable. The record's other uses, which take other fields, may come
    /// after the `let`; what matters is that its last use is past before the
    /// change that uses this field.
    Proj {
        src: Key,
        src_lam: usize,
        at: usize,
        j: usize,
    },
    /// Function parameter `k` of the definition.
    Function(usize),
    /// A `let` binding a direct call whose result holds sources at fixed
    /// positions, judged apart by the first step of each: one that isn't
    /// unshared (`r` used later in `let o := duo l r`) fails only the uses
    /// that reach its field (`o.right`), not the others (`o.left`), as
    /// the call written in place of the variable would (SW-7095).
    Split(Vec<(Step, Judged)>),
    /// A parameter of a type that holds no array (`Nat`): whatever else
    /// holds it, it shares nothing a change could copy.
    Nothing,
    /// A callback's parameter handed over at its last use, but from a part of
    /// something that no path names: unshared when each of these parameters
    /// of the definition is, as a whole ([`Summary::gives`]). Judged as
    /// [`Reason::UnknownCallback`]; only who is warned of a change differs.
    Given(Vec<usize>),
    No(Reason),
    /// Not unshared, for the reason and at the use a judgement gave.
    Fails(Reason, Option<Span>),
}

/// A binder's identity: the node that binds it and its position there
/// (`(0, k)` for parameter `k`). Levels repeat across sibling scopes;
/// these don't.
type Key = (usize, usize);

/// A callback whose result [`An::lambda_result`] is working out: callback
/// `k` of the callee, what its whole result is assumed to rely on this
/// round, and whether anything handed back to it used that.
struct Busy {
    k: usize,
    result: Vec<Placed>,
    used: std::cell::Cell<bool>,
}

#[derive(Clone, Debug)]
struct Slot {
    own: Own,
    /// How many lambdas deep it is bound, inside the leaf.
    lam: usize,
    key: Key,
}

/// Goes under the binders of one lambda, `match` branch or `let`: a variable
/// for each of `owns`, `lam` lambdas deep, with the keys from `key` on. What
/// they own is judged in the scope outside all of them, so it comes as a list
/// made before the first is bound: a term judged between two of them would
/// have its variables read as their neighbours (SW-8590).
fn bind(env: &mut Vec<Slot>, lam: usize, key: Key, owns: Vec<Own>) {
    env.extend(owns.into_iter().enumerate().map(|(j, own)| Slot {
        own,
        lam,
        key: (key.0, key.1 + j),
    }));
}

/// `n` variables that aren't owned, for [`bind`].
fn unowned(n: usize) -> Vec<Own> {
    (0..n).map(|_| Own::No(Reason::NotOwned)).collect()
}

/// A step in [`Occ::fields`] that isn't a record field.
const UNNAMED: usize = usize::MAX;

/// Whether two field paths into one record diverge at a step both name:
/// then they are different parts, and a use of one holds nothing of the
/// other. One a prefix of the other, or an unnamed step first, is not
/// disjoint.
fn disjoint(a: &[usize], path: &[Step]) -> bool {
    for (x, s) in a.iter().zip(path) {
        match s {
            Step::Field(y) if *x != UNNAMED => {
                if x != y {
                    return true;
                }
            }
            _ => return false,
        }
    }
    false
}

/// Whether the variable `r`, bound to the field path `o` names, holds
/// nothing of the part `path` below that variable's: the record update
/// `{ b.inner | left = b.inner.left.push 1 }` binds `r := b.inner` and reads
/// only `r.right`, so `r` is `b.inner.right` and the change in `b.inner.left`
/// copies nothing. Every use of `r` must be a field apart from the part
/// changed.
///
/// This holds at run time because of two passes in `crates/rt/src/opt.rs`,
/// not because of anything in the kernel: `Simp::let_with`'s one-arm-match
/// let rule moves the body of `let a := match s { C(f..) => e }` into the
/// arm, so `a` becomes the field's own slot; then `Simp::take_apart` takes
/// the record apart before the change (before an `if` condition too,
/// SW-7286). A change to either pass can change what is charged here.
fn alias_holds_nothing(r: Key, o: &Occ, path: &[Step], lf: &Leaf) -> bool {
    let below = path.get(o.fields.len()..).unwrap_or(&[]);
    !below.is_empty()
        && path.len() > o.fields.len()
        && lf
            .occs
            .iter()
            .filter(|u| u.key == r)
            .all(|u| u.lam == o.lam && disjoint(&u.fields, below))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// Read and let go: the array of a reading native. Whether what is read
    /// may be an item that holds an array, and so keeps that one held.
    Borrow(bool),
    /// The array a `set`, `push` or `pop` changes. With a later use of the
    /// array it copies, so the new array isn't this one. Whether its items may
    /// hold arrays, which the two then share.
    Change(bool),
    /// An argument of the call (by its node) of a definition whose result
    /// holds no array (SW-6562): held by the call until it returns, and
    /// nothing after. A change in a later argument, or in the lifted
    /// `match` the call is, still sees it held.
    Read(usize),
    /// A projection of field `j`.
    Field(usize),
    Plain,
}

/// One use of a variable in a leaf, in evaluation order.
#[derive(Clone, Debug)]
struct Occ {
    key: Key,
    ptr: usize,
    idx: usize,
    lam: usize,
    kind: Kind,
    span: Option<Span>,
    /// The `case` arms it is inside, as (the `case`'s node, the arm): two
    /// uses in different arms of one `case` never both happen.
    arms: Vec<(usize, usize)>,
    /// The `let` variable whose record literal this use is a field of, when
    /// the use is the bare variable: the record holds the value until the
    /// runtime drops it (`holder_gone`).
    holder: Option<Key>,
    /// When the use is a bare variable passed to a definition with all its
    /// arguments, itself or as a field of a record literal written as the
    /// argument: the call's node, the callee and the argument's position.
    call: Option<(usize, DefId, usize)>,
    /// Whether that is as a field of a literal (a record's, or another
    /// data type's: `Some a`).
    in_literal: bool,
    /// With `in_literal`, the step to the use from the literal's value.
    step: Option<Step>,
    /// The record fields projected from the variable at this use,
    /// outermost first (`b.inner.left` is `[inner, left]`).
    fields: Vec<usize>,
    /// When the use is the value of a `let` that is a field path
    /// (`let r := b.inner`, as a record update binds its base): the `let`'s
    /// variable, which holds what the use does only as far as it is used
    /// (`alias_holds`).
    alias: Option<Key>,
    /// When the use is a variable passed with no place of its own, as a
    /// lifted `match` is given what it captures: the callee and the
    /// parameter, where the use it stands for is ([`An::place_of`]).
    stands_for: Option<(DefId, usize)>,
    /// How many closures it is inside: lambdas, but not the rest of a
    /// computation after a bind ([`An::bind_parts`]), which runs once.
    closures: usize,
    /// When the use is a field path that is itself only read, or an argument
    /// let go of when its call returns (`old.cells.getOr i 0`): that kind,
    /// where `kind` is the field's.
    read_as: Option<Kind>,
    /// The innermost closure it is inside, by its node, and where its value
    /// goes ([`Leaf::flows`]).
    closure: Option<usize>,
    flow: usize,
}

/// What a value may keep of another once it is made: the arrays in it, or a
/// function that has captured it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Held {
    Array,
    Function,
    /// An array that whoever has the value can get out of it. A `Nat → Nat`
    /// may have captured one, and gives nobody any.
    Given,
}

/// Which of [`Held`] a value may keep, by its type.
#[derive(Clone, Copy)]
struct Holds {
    array: bool,
    function: bool,
    given: bool,
}

impl Holds {
    fn all(may: bool) -> Holds {
        Holds {
            array: may,
            function: may,
            given: may,
        }
    }
}

/// Where the value of a part of a leaf goes: into the value of the term around
/// it, unless something here says otherwise.
struct Flow {
    /// The flow of the term around it.
    outer: usize,
    /// The node evaluated: what goes into it is held until its end at least.
    node: usize,
    holds: Holds,
    to: To,
}

impl Flow {
    fn may_hold(&self, held: Held) -> bool {
        match held {
            Held::Array => self.holds.array,
            Held::Function => self.holds.function,
            Held::Given => self.holds.given,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum To {
    Outer,
    /// The value of this variable.
    Variable(Key),
    /// The data given to an operation of this ability, whose handler may keep it.
    Handler,
}

/// The most terms one [`An::surely_read`] looks at.
const SEARCH: usize = 10_000;

/// What one [`An::surely_read`] has found so far.
#[derive(Default)]
struct Search {
    terms: usize,
    known: HashMap<(DefId, usize), bool>,
}

/// A leaf's uses, in strict evaluation order, and where each node's
/// evaluation ends.
#[derive(Default)]
struct Leaf {
    occs: Vec<Occ>,
    end: HashMap<usize, usize>,
    /// How many lambdas deep each lambda's body is, by the lambda's node.
    lams: HashMap<usize, usize>,
    last: usize,
    /// The arms of the `case`s being ordered ([`Occ::arms`]).
    arms: Vec<(usize, usize)>,
    /// The `let` variable the record literal being ordered is bound to,
    /// taken by that literal ([`Occ::holder`]).
    pending_holder: Option<Key>,
    /// Set for one field of that literal: the key its bare variable is held by.
    field_holder: Option<Key>,
    /// The record projections being descended, innermost last to be read
    /// ([`Occ::fields`], reversed).
    proj: Vec<usize>,
    /// Set for the value of a `let` that is a field path: [`Occ::alias`].
    let_alias: Option<Key>,
    /// Set for one argument of a call: [`Occ::call`].
    arg_call: Option<(usize, DefId, usize)>,
    /// Set for an argument of a call that is a record literal, taken by
    /// that literal for its fields: [`Occ::call`].
    literal_call: Option<(usize, DefId, usize)>,
    /// Set with `arg_call` for a field of that literal: [`Occ::in_literal`].
    in_literal: bool,
    /// Set with `in_literal`: [`Occ::step`].
    lit_step: Option<Step>,
    /// Set for one argument of a call: [`Occ::stands_for`].
    stands_for: Option<(DefId, usize)>,
    /// The closures around the term being ordered: [`Occ::closures`].
    closures: usize,
    /// The same inside each lambda, by its node, and each bind's rest.
    closures_in: HashMap<usize, usize>,
    /// The lambda (its node) that is the rest of the bind being ordered.
    rest: Option<usize>,
    /// Where each lambda begins in the order, by its node.
    starts: HashMap<usize, usize>,
    /// Set for a field path: [`Occ::read_as`].
    read_as: Option<Kind>,
    /// Variables passed bare to a call (its node) as a parameter the
    /// callee never reads. A record passed so isn't passed at run time,
    /// but the caller holds it, and the arrays in it, through the call.
    held: Vec<(Key, usize)>,
    /// Where values go, in a leaf that performs operations; empty in any
    /// other, which has no use for it ([`An::operation_kept`]). The first is
    /// the leaf's own.
    flows: Vec<Flow>,
    /// The one of the term being ordered.
    flow: usize,
    /// Where what an ability's operation answers goes, and what a function that
    /// hands such an answer back does ([`Summary::hands_back`]).
    answers: Vec<(usize, DataId)>,
    /// The innermost closure around the term being ordered, by its node.
    closure: Option<usize>,
    /// The closure around each closure, and where that one's value goes.
    closure_flows: HashMap<usize, (Option<usize>, usize)>,
    /// The closure around each lambda's body: the lambda, or for the rest of a
    /// bind the one that is around the bind. And the one around each call of a
    /// definition.
    closure_of: HashMap<usize, Option<usize>>,
    /// The type of each `let` variable, and the closures it is bound inside.
    lets: HashMap<Key, (Rc<Term>, usize)>,
    /// The variables of `lets` that a run doesn't make, since nothing it does
    /// make uses them.
    unmade: std::cell::OnceCell<HashSet<Key>>,
    /// The `case` arms each lambda, call of a definition and definition named is
    /// inside.
    arms_of: HashMap<usize, Vec<(usize, usize)>>,
}

impl Leaf {
    /// From here on, until [`Self::flow`] is set back to what this answers, the
    /// term ordered is `node`, whose value goes `to`.
    fn goes(&mut self, node: usize, holds: Holds, to: To) -> usize {
        let outer = self.flow;
        if !self.flows.is_empty() {
            self.flow = self.flows.len();
            self.flows.push(Flow {
                outer,
                node,
                holds,
                to,
            });
        }
        outer
    }

    /// How many closures the variable `key` is bound inside.
    fn bound_inside(&self, key: Key) -> Option<usize> {
        (self.lets.get(&key).map(|(_, closures)| *closures))
            .or_else(|| self.closures_in.get(&key.0).copied())
    }

    /// Whether nothing a run makes uses the variable `key`: each use is in the
    /// value of a `let` that nothing uses either.
    fn unread(&self, key: Key) -> bool {
        let unmade = self.unmade.get_or_init(|| {
            let mut unmade = HashSet::default();
            loop {
                let more: Vec<Key> = (self.lets.keys())
                    .filter(|key| !unmade.contains(*key) && self.unread_but_by(**key, &unmade))
                    .copied()
                    .collect();
                if more.is_empty() {
                    return unmade;
                }
                unmade.extend(more);
            }
        });
        self.unread_but_by(key, unmade)
    }

    /// Whether every use of `key` is in the value of one of `unmade`.
    fn unread_but_by(&self, key: Key, unmade: &HashSet<Key>) -> bool {
        self.occs.iter().filter(|o| o.key == key).all(|o| {
            let mut at = o.flow;
            while at != 0 {
                let flow = &self.flows[at];
                if matches!(flow.to, To::Variable(key) if unmade.contains(&key)) {
                    return true;
                }
                at = flow.outer;
            }
            false
        })
    }

    /// The outermost closure that has captured the variable used at `o`, which
    /// is bound inside `closures` closures, and where that closure goes.
    fn captured_by(&self, o: &Occ, closures: usize) -> Option<(usize, usize)> {
        let mut node = o.closure?;
        loop {
            let (outer, flow) = *self.closure_flows.get(&node)?;
            if *self.closures_in.get(&node)? <= closures + 1 {
                return Some((node, flow));
            }
            node = outer?;
        }
    }
}

type Judged = Result<Vec<Placed>, (Reason, Option<Span>)>;

struct An<'a> {
    e: &'a Elaborator,
    id: DefId,
    owning: bool,
    /// Whether a field of a constructor that isn't a record's gets a
    /// path ([`Step::Ctor`]), or is a [`Root::Part`].
    ctors: bool,
    /// Whether callers are told of changes of parts no path names
    /// ([`Summary::parts`]).
    tell: bool,
    consumes: Vec<(usize, Vec<Step>)>,
    /// [`Summary::drops`]: the intersection over the changes seen so far.
    drops: Vec<(usize, Vec<usize>)>,
    /// [`Summary::releases`], in the same way.
    releases: Vec<(usize, Vec<usize>)>,
    /// The call (its node) and the parameter `k` of it whose argument is
    /// being judged against the callee's summary ([`Summary::drops`]).
    judging: std::cell::Cell<Option<(usize, usize)>>,
    /// The calls (their nodes) whose results are being judged through
    /// their callees' summaries ([`Res::From`]), each with the parameters
    /// its result may hold something of. An argument for any other
    /// parameter is let go of when the call returns, so a use of a variable
    /// there holds nothing of the result ([`Self::gone_with_call`]). This
    /// rests on a callee's result holding only what its `Param`, `Part` and
    /// `Within` sources name: a callback's result ([`Source::Result`]) holds
    /// whatever the callee handed the callback, and a [`Source::Shared`]
    /// part anything, so a summary with either names every parameter. A
    /// call given more arguments than its callee takes (`cb.f c`) isn't
    /// judged through the summary at all. A new [`Source`] must be checked
    /// against this.
    results: std::cell::RefCell<Vec<CallResult>>,
    /// The value of each `let` whose judgement failed, whole or in part, by
    /// its key: judged again while a call's result is being judged
    /// ([`Self::rejudged`]).
    let_values: HashMap<Key, Rc<Term>>,
    result: Res,
    hands: Hands,
    parts: Vec<usize>,
    gives: Gives,
    /// The variables bound to what an operation answered, met so far.
    operation_values: Vec<OperationValue>,
    /// [`Summary::changes_by`], in the order met, handled here or not.
    changes_by: Vec<DataId>,
    /// [`Summary::hands_back`], in the order met.
    hands_back: Vec<DataId>,
    /// The uses, by their nodes, in functions given to operations that leave
    /// nothing with the handler but what is new and what it held already
    /// ([`Leaves::holds_no_other`]).
    gives_nothing: HashSet<usize>,
    /// A function (its node) that a computation answers with, and that a bind
    /// then gives to this operation, with its type ([`An::note_operand`]).
    operand: Option<(usize, (DataId, usize), Rc<Term>)>,
    verdicts: Vec<Verdict>,
    told: Vec<Verdict>,
    /// The changes given to operations that copy because of what a caller read
    /// ([`OperationValue::caller`]), and the calls in which one does.
    inside: Vec<Verdict>,
    /// [`Context::looks`].
    looks: Option<Rc<Looks>>,
    /// The term last visited that has a place of its own, not that of a term
    /// around it.
    placed: usize,
    /// For each of [`Context::values`], what has replaced it by the end of the
    /// body, whichever way it went: of each way met so far the same.
    left: Option<Vec<Vec<Replaced>>>,
}

/// What makes a change a copy: the reason, and the use it comes from.
type Why = (Reason, Option<Span>);

/// An operation's answer that may hold an array: what `let cells := State.get
/// ()` binds, or one that a caller read and holds, or passed to this body
/// ([`An::copies_inside`]).
#[derive(Clone)]
struct OperationValue {
    holders: Vec<Holder>,
    /// How many closures the holders are bound inside ([`Occ::closures`]).
    closures: usize,
    /// The ability's data type of operations.
    ability: DataId,
    /// Its type, unless that names the variables of a caller.
    ty: Option<Rc<Term>>,
    /// The closure it is bound in, by its node ([`Occ::closure`]).
    closure: Option<usize>,
    /// The operations since then, in that closure too, that gave the handler a
    /// new value for the one it held.
    replaced: Vec<Replaced>,
    /// Of one that a caller read.
    caller: Option<FromCaller>,
}

impl OperationValue {
    /// Whether a body analysed with `a`, a caller's values, does the same with
    /// `b`: all but where they come from.
    fn asks_same(a: &[OperationValue], b: &[OperationValue]) -> bool {
        a.len() == b.len()
            && a.iter().zip(b).all(|(a, b)| {
                let caller = |v: &OperationValue| {
                    (v.caller.as_ref()).map(|c| (c.kept.is_some(), c.given_back))
                };
                let held = |v: &OperationValue| -> Vec<(Key, Held)> {
                    v.holders.iter().map(|h| (h.key, h.held)).collect()
                };
                a.ability == b.ability
                    && caller(a) == caller(b)
                    && held(a) == held(b)
                    && a.replaced == b.replaced
                    && match (&a.ty, &b.ty) {
                        (Some(a), Some(b)) => stitchwort_core::value::same_term(a, b),
                        (a, b) => a.is_none() && b.is_none(),
                    }
            })
    }
}

/// A variable that holds an operation's answer, or, as [`Held::Function`], a
/// function that captured it.
#[derive(Clone, Copy)]
struct Holder {
    key: Key,
    held: Held,
    /// Why a change copies while this holds it, where its own use doesn't say.
    why: Option<Why>,
}

/// A use, by its node, that puts what an operation answered into a call's
/// arguments ([`An::kept`]).
struct Reached {
    by: usize,
    held: Held,
    why: Why,
}

/// What a function given to an operation leaves with the handler.
enum Leaves {
    /// A new value.
    New,
    /// One of whose fields those are new, and those are what they were.
    Fields { new: Vec<Step>, same: Vec<Step> },
}

impl Leaves {
    /// Whether each field of a value of fields `all` is new or what it was.
    fn holds_no_other(&self, all: Option<&[Step]>) -> bool {
        match (self, all) {
            (Leaves::New, _) => true,
            (Leaves::Fields { new, same }, Some(all)) => {
                all.iter().all(|s| new.contains(s) || same.contains(s))
            }
            (Leaves::Fields { .. }, None) => false,
        }
    }
}

/// The parameter of a function given to an operation, as a [`Root`].
const GIVEN: usize = usize::MAX;

/// What a caller knows of an operation's answer it holds.
#[derive(Clone, Copy)]
struct FromCaller {
    /// Why the caller holds it throughout the call, if it does.
    kept: Option<Why>,
    /// Whether it may have been given back to the handler before the call.
    given_back: bool,
}

/// What a body is analysed with when the question is which changes in it copy
/// what its caller read ([`An::copies_inside`]); empty otherwise.
#[derive(Default)]
struct Context {
    values: Vec<OperationValue>,
    /// Where the body is that of a function called, or part of it, and not a
    /// `match` lifted out of the definition asked about: what is being looked
    /// into.
    looks: Option<Rc<Looks>>,
}

/// What [`Elaborator::analyse_body`] finds.
struct Analysis {
    summary: Summary,
    verdicts: Vec<Verdict>,
    told: Vec<Verdict>,
    /// [`An::inside`].
    inside: Vec<Verdict>,
    /// [`An::left`].
    left: Option<Vec<Vec<Replaced>>>,
}

/// A value an operation replaced: `State.modify (g => { g | cells =
/// g.cells.set 0 1 })` leaves new `cells` in the state, which nothing that was
/// read from it before holds.
#[derive(Clone, PartialEq, Eq)]
struct Replaced {
    /// The `case` arms the operation is inside.
    arms: Vec<(usize, usize)>,
    /// The fields that are new, or with `None` the value as a whole.
    new: Option<Vec<Step>>,
}

impl Replaced {
    /// Whether the value is new, or its part at `step`, wherever the arms
    /// `arms` have been taken.
    fn is_new(&self, step: Option<Step>, arms: &[(usize, usize)]) -> bool {
        self.arms.iter().all(|arm| arms.contains(arm))
            && match (&self.new, step) {
                (None, _) => true,
                (Some(new), Some(step)) => new.contains(&step),
                (Some(_), None) => false,
            }
    }

    /// What `of` has made new by now, none of it in an arm.
    fn parts(of: &[Replaced]) -> Option<Vec<Step>> {
        (of.iter())
            .map(|r| r.new.clone())
            .try_fold(Vec::new(), |mut all, new| {
                all.extend(new?);
                Some(all)
            })
    }

    /// What all of `of` have made new together, as one outside any arm.
    fn all<'r>(of: impl Iterator<Item = &'r Replaced>) -> Vec<Replaced> {
        let mut of: Vec<Replaced> = of.cloned().collect();
        if of.is_empty() {
            return of;
        }
        let new = Replaced::parts(&of).map(|mut steps| {
            steps.sort_unstable();
            steps.dedup();
            steps
        });
        of.clear();
        of.push(Replaced {
            arms: Vec::new(),
            new,
        });
        of
    }

    /// Leaves out what is no longer new after a call that has left the value as
    /// `left` says, this counted.
    fn narrow(&mut self, left: &[Replaced]) {
        match (&mut self.new, Replaced::parts(left)) {
            (Some(new), Some(still)) => new.retain(|s| still.contains(s)),
            (None, Some(still)) => self.new = Some(still),
            (_, None) => {}
        }
    }

    /// Whether all that `before` says is new is so by `after` too.
    fn keeps(before: &[Replaced], after: &[Replaced]) -> bool {
        match (Replaced::parts(before), Replaced::parts(after)) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(before), Some(after)) => before.iter().all(|s| after.contains(s)),
        }
    }

    /// What is new whether `a` or `b` has happened, none in an arm.
    fn either(a: &[Replaced], b: &[Replaced]) -> Vec<Replaced> {
        let new = match (Replaced::parts(a), Replaced::parts(b)) {
            (None, new) | (new, None) => new,
            (Some(a), Some(b)) => Some(a.into_iter().filter(|s| b.contains(s)).collect()),
        };
        vec![Replaced {
            arms: Vec::new(),
            new,
        }]
    }
}

fn ptr(t: &Term) -> usize {
    t as *const Term as usize
}

/// A chain of lambdas (locations between them peeled): their count and
/// body.
fn lambdas(t: &Term) -> Option<(usize, &Term)> {
    let mut t = t;
    while let Term::Loc(_, x) | Term::Ann(x, _) = t {
        t = x;
    }
    let mut n = 0;
    while let Term::Lam(_, _, b, _) = t {
        n += 1;
        t = b.strip_loc();
    }
    (n > 0).then_some((n, t))
}

/// `t` with locations and annotations peeled, if that is a lambda.
fn peel_to_lam(t: &Term) -> Option<&Term> {
    let t = peel(t);
    matches!(t, Term::Lam(..)).then_some(t)
}

/// An `if`: the condition and its two arms, each a one-parameter lambda
/// (node, body) whose parameter is the unit `_`.
struct IfParts<'t> {
    cond: &'t Term,
    arms: [(&'t Term, &'t Term); 2],
}

impl An<'_> {
    fn kernel(&self) -> &stitchwort_core::Kernel {
        &self.e.kernel
    }

    /// `t` as an `if`: `Bool.ifThenElse cond (_ => then) (_ => otherwise)`
    /// for a Bool test, or `Decidable.elim decision (h => then) (r => otherwise)`
    /// for a Prop test (`a.size > 1000`). Exactly one arm runs, once, in
    /// place (`Decidable.elim` matches on the decision and applies
    /// `ifYes` in one branch and `ifNo` in the other, each once), so the
    /// analysis reads it as a `case` rather than as a call with callbacks
    /// (whose lambdas would capture the variables the arms use). The proof
    /// an arm is applied to is erased.
    fn if_parts<'t>(&self, t: &'t Term) -> Option<IfParts<'t>> {
        let (head, args) = crate::time::spine(t);
        let Term::Def(id) = head else { return None };
        let reg = self.kernel().env.registry();
        let (cond, arms) = if reg.is_def(Builtin::IfThenElse, *id) && args.len() == 4 {
            (args[1].0, [args[2].0, args[3].0])
        } else if reg.is_def(Builtin::ElimDec, *id) && args.len() == 5 {
            (args[2].0, [args[3].0, args[4].0])
        } else {
            return None;
        };
        // The body keeps its location: a call in an arm is keyed by the
        // span around it, as the time function keys it.
        let arm = |a: &'t Rc<Term>| match (lambdas(a), peel_to_lam(a)) {
            (Some((1, _)), Some(Term::Lam(_, _, body, _))) => Some((lambda_node(a), &**body)),
            _ => None,
        };
        Some(IfParts {
            cond,
            arms: [arm(arms[0])?, arm(arms[1])?],
        })
    }

    /// One level of a walk over a term: whether the operation has used the
    /// stack it may. The walks then stop short; the budget has marked the
    /// operation too deep, so [`Elaborator::consume_group`] gives that error
    /// and drops the partial analysis.
    fn nesting(&self) -> bool {
        (self.e.kernel.machine.budget)
            .nesting("last-use analysis")
            .is_err()
    }

    /// The field `j` that the definition `id` projects, if it is a record's
    /// field function (`Table.cells`), from its last argument: a record with
    /// type parameters has them first, as `Pair.fst`'s are (SW-6644).
    fn projection_field(&self, id: DefId) -> Option<usize> {
        let g = self.kernel();
        let def = g.def(id);
        if def.arity() == 0 || !self.e.analysable(id) {
            return None;
        }
        // A `case` on the record, its one branch returning a field.
        let Term::Case(0, d, branches) = def.computing_body()?.peel_lams(def.arity()).strip_loc()
        else {
            return None;
        };
        let [branch] = &**branches else { return None };
        let Some(Term::Var(field)) = branch.body.as_ref().map(|b| b.strip_loc()) else {
            return None;
        };
        (record(g, *d)
            && !g.env.registry().is_data(Builtin::Array, *d)
            && *field < branch.names.len())
        .then(|| branch.names.len() - 1 - field)
    }

    /// Where to point for the use `o`, which may hold the part at `path` of
    /// the variable: at the variable, or, for one passed with no place of its
    /// own ([`Occ::stands_for`]), at the use inside the callee.
    fn place_of(&self, o: &Occ, path: &[Step]) -> Option<Span> {
        (o.stands_for)
            .and_then(|(callee, k)| self.use_inside(callee, k, path))
            .or(o.span)
    }

    /// The place in the body `id` runs of a use of its parameter `k`: the
    /// first in the source that may hold the part at `path`, or else (every
    /// use reads another field) the first. A `match` on the parameter has the
    /// whole `match` as its place. A variable handed on with no place of its
    /// own is followed into the callee.
    fn use_inside(&self, id: DefId, k: usize, path: &[Step]) -> Option<Span> {
        let g = self.kernel();
        let mut best: Option<(bool, u32, Span)> = None;
        let mut offer = |fields: &[usize], at: Option<Span>| {
            let Some(at) = at else { return };
            let apart = disjoint(fields, path);
            if best.is_none_or(|(a, start, _)| (apart, at.start) < (a, start)) {
                best = Some((apart, at.start, at));
            }
        };
        let mut work = vec![(id, k)];
        let mut seen: HashSet<(DefId, usize)> = work.iter().copied().collect();
        while let Some((id, k)) = work.pop() {
            let n = g.def(id).arity();
            if k >= n || !self.e.analysable(id) {
                continue;
            }
            let Some(body) = (self.e.analysed_body(id)).filter(|b| b.count_lams() >= n) else {
                continue;
            };
            // Each term with the binders it is under, the location right
            // around it and the record fields read from it, outermost first.
            let mut pending = vec![(body.peel_lams(n), n - 1 - k, None::<Span>, Vec::new())];
            while let Some((t, var, at, fields)) = pending.pop() {
                match t {
                    Term::Loc(s, x) => pending.push((x, var, Some(*s), fields)),
                    Term::Ann(x, _) => pending.push((x, var, at, fields)),
                    Term::Var(ix) => {
                        if *ix == var {
                            offer(&fields, at);
                        }
                    }
                    Term::Proj(d, j, x) => {
                        let mut below = fields;
                        let array = g.env.registry().is_data(Builtin::Array, *d);
                        below.insert(0, if record(g, *d) && !array { *j } else { UNNAMED });
                        pending.push((x, var, at, below));
                    }
                    Term::Case(ix, _, branches) => {
                        if *ix == var {
                            offer(&[], at);
                        }
                        pending.extend(branches.iter().filter_map(|branch| {
                            let body = branch.body.as_ref()?;
                            Some((&**body, var + branch.names.len(), None, Vec::new()))
                        }));
                    }
                    Term::NumCase(ix, arms, default) => {
                        if *ix == var {
                            offer(&[], at);
                        }
                        pending.extend(arms.iter().map(|arm| (&*arm.body, var, None, Vec::new())));
                        pending.push((default, var, None, Vec::new()));
                    }
                    Term::App(..) => {
                        let (head, args) = crate::time::spine(t);
                        let Term::Def(callee) = head else {
                            pending.push((head, var, None, Vec::new()));
                            pending
                                .extend(args.iter().map(|(a, _)| (&***a, var, None, Vec::new())));
                            continue;
                        };
                        let def = g.def(*callee);
                        if def.proof() || def.ty().is_type_former_type() {
                            continue;
                        }
                        let field =
                            (self.projection_field(*callee)).filter(|_| args.len() == def.arity());
                        let erased = self.e.erased_params(*callee, args.len());
                        for (p, (a, _)) in args.iter().enumerate().filter(|(p, _)| !erased[*p]) {
                            if let Some(j) = field {
                                let mut below = fields.clone();
                                below.insert(0, j);
                                pending.push((a, var, at, below));
                            } else if matches!(&***a, Term::Var(ix) if *ix == var) {
                                if seen.insert((*callee, p)) {
                                    work.push((*callee, p));
                                }
                            } else {
                                pending.push((a, var, None, Vec::new()));
                            }
                        }
                    }
                    Term::Let(_, _, v, b, _, mark) => {
                        if !mark.is_proof() {
                            pending.push((v, var, None, Vec::new()));
                        }
                        pending.push((b, var + 1, None, Vec::new()));
                    }
                    Term::Ctor(d, c, args) => {
                        let erased = &g.env.data(*d).ctors()[*c].field_erased;
                        pending.extend((args.iter().enumerate()).filter_map(|(p, a)| {
                            (!erased.get(p).copied().unwrap_or(false)).then_some((
                                &**a,
                                var,
                                None,
                                Vec::new(),
                            ))
                        }));
                    }
                    Term::J(_, base, _, mark) => {
                        if !mark.is_proof() {
                            pending.push((base, var, None, Vec::new()));
                        }
                    }
                    Term::Data(..) | Term::Pi(..) | Term::Sort(_) | Term::Eq(..) => {}
                    _ => t.for_each_child(|child, under| {
                        pending.push((child, var + under, None, Vec::new()));
                    }),
                }
            }
        }
        best.map(|(.., at)| at)
    }

    /// Whether the body `id` runs surely never reads its parameter `k`: a
    /// lifted `match` given a `let` it would otherwise re-create from the
    /// variables the `let` was computed from (`Elaborator::run_body`),
    /// which it still takes, or any function that ignores a parameter
    /// (SW-7124). The runtimes pass nothing for such a parameter when the
    /// argument is a variable (`stitchwort_rt::dead_params`), so passing
    /// one isn't a use of it. A parameter that is only handed on, bare,
    /// to an unread one (of a lifted `match`'s helper, or of the function
    /// itself in a loop) is unread too, as the runtime finds it: the
    /// greatest such set, so a cycle of such calls is unread, however long.
    ///
    /// `false` is "read, or not known": it may stand for a use of the
    /// argument, never for the callee letting go of it. That is
    /// [`Self::surely_read`]'s to say (SW-8590).
    fn surely_unread(&self, id: DefId, k: usize) -> bool {
        let mut work = vec![(id, k)];
        let mut seen: HashSet<(DefId, usize)> = work.iter().copied().collect();
        while let Some((id, k)) = work.pop() {
            let Some(handed) = self.only_handed_on(id, k) else {
                return false;
            };
            work.extend(handed.iter().copied().filter(|p| seen.insert(*p)));
        }
        true
    }

    /// The parameters `id`'s run body hands its parameter `k` on to, bare,
    /// if it does nothing else with it; `None` if it reads it, or has an
    /// occurrence this can't place.
    fn only_handed_on(&self, id: DefId, k: usize) -> HandedOn {
        let table = &self.e.caches.consume;
        if let Some(known) = table.borrow().handed_on.get(&(id, k)) {
            return known.clone();
        }
        let found = self.handed_on_by(id, k).map(|mut handed| {
            handed.sort_unstable_by_key(|(d, at)| (d.0, *at));
            handed.dedup();
            Rc::from(handed)
        });
        let mut table = table.borrow_mut();
        if !table.busy.is_empty() {
            table.handed_on.insert((id, k), found.clone());
        }
        found
    }

    /// [`Self::only_handed_on`], worked out from the whole body, with each
    /// place it hands the parameter on.
    fn handed_on_by(&self, id: DefId, k: usize) -> Option<Vec<(DefId, usize)>> {
        #[cfg(feature = "test-bypass")]
        crate::work_counts::handed_on_walk();
        let def = self.kernel().def(id);
        let n = def.arity();
        // The runtime never drops a native's argument.
        if self.e.consuming_native(id).is_some()
            || self.e.reading_native(id).is_some()
            || self.kernel().env.registry().is_runtime_native(id)
        {
            return None;
        }
        let run = self.e.analysed_body(id)?;
        if k >= n || run.count_lams() < n {
            return None;
        }
        let param = n - 1 - k;
        let body = run.peel_lams(n);
        let mut mentions = 0;
        let mut dead = 0;
        let mut handed = Vec::new();
        // The nodes that are a call's function part: only the whole call
        // is looked at, since the runtime drops an argument of a call with
        // all its arguments only.
        let mut inner = HashSet::default();
        for (t, binders) in body.subterms() {
            match t {
                Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..)
                    if *i == param + binders =>
                {
                    mentions += 1;
                }
                Term::App(f, _, _) if !inner.contains(&(t as *const Term)) => {
                    let mut cur = &**f;
                    loop {
                        inner.insert(cur as *const Term);
                        match cur {
                            Term::Loc(_, x) | Term::Ann(x, _) => cur = x,
                            _ => break,
                        }
                    }
                    let (head, args) = crate::time::spine(t);
                    if let Term::Def(g) = head
                        && args.len() == self.kernel().def(*g).arity()
                    {
                        for (at, (a, _)) in args.iter().enumerate() {
                            if matches!(a.strip_loc(), Term::Var(i) if *i == param + binders) {
                                handed.push((*g, at));
                            }
                        }
                    }
                }
                Term::Let(_, _, v, b, _, _) => {
                    dead += self.unread_fields(v, b, param + binders);
                }
                _ => {}
            }
        }
        // Each hand-over is also counted as a mention, by its variable.
        (mentions <= handed.len() + dead).then_some(handed)
    }

    /// Whether the body `id` runs surely reads its parameter `k`, whatever
    /// the runtime's optimiser leaves out: only then is a value passed for it,
    /// which the callee lets go of in an arm that doesn't use it. `false` is
    /// "unread, or not known", which keeps the value held and so charges a
    /// copy. Not the opposite of [`Self::surely_unread`]: a use in a `let`
    /// that nothing reads is neither.
    fn surely_read(&self, id: DefId, k: usize) -> bool {
        self.param_read(id, k, &mut Search::default())
    }

    /// [`Self::surely_read`], as part of `search`. A parameter met again on
    /// the way isn't read by going round.
    fn param_read(&self, id: DefId, k: usize, search: &mut Search) -> bool {
        if let Some(&known) = search.known.get(&(id, k)) {
            return known;
        }
        search.known.insert((id, k), false);
        let def = self.kernel().def(id);
        let n = def.arity();
        let read = match self.e.analysed_body(id) {
            Some(run) if k < n && run.count_lams() >= n => {
                self.reads(run.peel_lams(n), n - 1 - k, search)
            }
            _ => false,
        };
        search.known.insert((id, k), read);
        read
    }

    /// Whether working out `t`'s value surely reads variable `var`. Past
    /// [`SEARCH`] terms in all it answers "not known".
    fn reads(&self, t: &Term, var: usize, search: &mut Search) -> bool {
        search.terms += 1;
        if search.terms > SEARCH || self.nesting() {
            return false;
        }
        let g = self.kernel();
        match t {
            Term::Loc(_, x) | Term::Ann(x, _) | Term::Proj(_, _, x) => self.reads(x, var, search),
            Term::Var(i) => *i == var,
            Term::Let(_, _, v, b, _, mark) => {
                self.reads(b, var + 1, search)
                    || (!mark.is_proof() && self.reads(v, var, search) && self.reads(b, 0, search))
            }
            Term::Case(i, _, branches) => {
                (*i == var && branches.len() > 1)
                    || branches.iter().any(|branch| {
                        let fields = branch.names.len();
                        branch.body.as_ref().is_some_and(|body| {
                            self.reads(body, var + fields, search)
                                || (*i == var && (0..fields).any(|f| self.reads(body, f, search)))
                        })
                    })
            }
            Term::NumCase(i, arms, default) => {
                *i == var
                    || arms.iter().any(|arm| self.reads(&arm.body, var, search))
                    || self.reads(default, var, search)
            }
            Term::Ctor(d, c, args) => {
                let erased = &g.env.data(*d).ctors()[*c].field_erased;
                (args.iter().zip(erased)).any(|(a, erased)| !*erased && self.reads(a, var, search))
            }
            Term::App(..) => {
                if let Some(parts) = self.if_parts(t) {
                    return self.reads(parts.cond, var, search)
                        || (parts.arms.iter()).any(|(_, arm)| self.reads(arm, var + 1, search));
                }
                match self.glue(t) {
                    Some(Glue::Value(v)) => return self.reads(v, var, search),
                    Some(Glue::Let(v, _, b)) => {
                        return self.reads(b, var + 1, search)
                            || (self.reads(v, var, search) && self.reads(b, 0, search));
                    }
                    Some(Glue::Other) => return false,
                    None => {}
                }
                let (head, args) = crate::time::spine(t);
                match head {
                    Term::Def(id) => {
                        let def = g.def(*id);
                        if def.proof()
                            || def.ty().is_type_former_type()
                            || args.len() != def.arity()
                        {
                            return false;
                        }
                        let native = g.env.builtins().has_native(*id)
                            || g.env.registry().is_runtime_native(*id)
                            || self.projection_field(*id).is_some();
                        let erased = self.e.erased_params(*id, args.len());
                        (args.iter().enumerate()).any(|(k, (a, _))| {
                            !erased[k]
                                && self.reads(a, var, search)
                                && (native || self.param_read(*id, k, search))
                        })
                    }
                    // A function parameter is called; what it does with its
                    // arguments isn't known.
                    Term::Var(i) => *i == var,
                    _ => false,
                }
            }
            // A lambda's captures may be left out, and so may the rest.
            _ => false,
        }
    }

    /// For `let x := value; body`, how many times variable `var` (as `value`
    /// sees it) is a field of a record literal `value` that `body` never
    /// reads: every use of `x` there is a field read of another field.
    /// The runtime's optimiser leaves such a field out of the record it
    /// builds, so the variable isn't read there.
    fn unread_fields(&self, value: &Term, body: &Term, var: usize) -> usize {
        let Term::Ctor(d, _, args) = value.strip_loc() else {
            return 0;
        };
        if !record(self.kernel(), *d) || self.kernel().env.registry().is_data(Builtin::Array, *d) {
            return 0;
        }
        let dead: Vec<usize> = (args.iter().enumerate())
            .filter(|(_, a)| matches!(a.strip_loc(), Term::Var(i) if *i == var))
            .map(|(p, _)| p)
            .collect();
        if dead.is_empty() {
            return 0;
        }
        // `x` is index 0 in `body`.
        let (mut uses, mut projected) = (0, 0);
        for (t, binders) in body.subterms() {
            // A lambda holding `x` captures the whole record, fields and
            // all, so the optimiser keeps every field.
            if let Term::Lam(_, _, b, _) = t
                && b.mentions(binders + 1)
            {
                return 0;
            }
            match t {
                Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) if *i == binders => {
                    uses += 1;
                }
                Term::App(f, a, _) if matches!(a.strip_loc(), Term::Var(i) if *i == binders) => {
                    let (head, fargs) = crate::time::spine(f);
                    if let Term::Def(p) = head
                        && let Some(j) = self.projection_field(*p)
                        && !dead.contains(&j)
                        && fargs.len() + 1 == self.kernel().def(*p).arity()
                    {
                        projected += 1;
                    }
                }
                _ => {}
            }
        }
        if uses == projected { dead.len() } else { 0 }
    }

    /// Whether `t` is a variable, or a field read of one by a record's
    /// projection function.
    fn is_variable_or_field(&self, t: &Term) -> bool {
        let t = t.strip_loc();
        if matches!(t, Term::Var(_)) {
            return true;
        }
        let (head, args) = crate::time::spine(t);
        let Term::Def(id) = head else { return false };
        self.projection_field(*id).is_some()
            && args.len() == self.kernel().def(*id).arity()
            && args
                .last()
                .is_some_and(|(r, _)| matches!(r.strip_loc(), Term::Var(_)))
    }

    /// Whether `t` is a variable's field, or its field's field: a chain of
    /// record projections down to a variable.
    fn is_field_path(&self, t: &Term) -> bool {
        let g = self.kernel();
        let mut t = peel(t);
        let mut steps = 0;
        loop {
            match t {
                Term::Var(_) => return steps > 0,
                Term::Proj(d, _, x)
                    if record(g, *d) && !g.env.registry().is_data(Builtin::Array, *d) =>
                {
                    t = peel(x);
                }
                Term::App(..) => {
                    let (head, args) = crate::time::spine(t);
                    let Term::Def(id) = head else { return false };
                    if self.projection_field(*id).is_none() || args.len() != g.def(*id).arity() {
                        return false;
                    }
                    let Some((r, _)) = args.last() else {
                        return false;
                    };
                    t = peel(r);
                }
                _ => return false,
            }
            steps += 1;
        }
    }

    /// `t`'s parts, if it is a call of a row eliminator.
    fn glue<'t>(&self, t: &'t Term) -> Option<Glue<'t>> {
        let (head, args) = crate::time::spine(t);
        let Term::Def(id) = head else { return None };
        let glue = self.e.kernel.env.row_glue(*id)?;
        Some(glue_parts(glue, &args))
    }

    /// The case tree: owned fields bound, each leaf analysed.
    fn tree(&mut self, t: &Term, env: &mut Vec<Slot>, span: Option<Span>) {
        if self.nesting() {
            return;
        }
        match t {
            Term::Loc(s, x) => self.tree(x, env, Some(*s)),
            Term::Case(ix, d, branches) => {
                let Some(level) = env.len().checked_sub(ix + 1) else {
                    return;
                };
                let scrutinee = env[level].key;
                for (b, branch) in branches.iter().enumerate() {
                    let Some(body) = &branch.body else { continue };
                    let base = env.len();
                    let owns = (0..branch.names.len())
                        .map(|j| Own::Field(scrutinee, b, j, *d))
                        .collect();
                    bind(env, 0, (ptr(t), b << 16), owns);
                    let values = self.operation_values.clone();
                    self.matched_out(scrutinee, (*d, b), (ptr(t), b << 16));
                    self.tree(body, env, span);
                    self.operation_values = values;
                    env.truncate(base);
                }
            }
            Term::NumCase(_, arms, default) => {
                for arm in arms.iter() {
                    self.tree(&arm.body, env, span);
                }
                self.tree(default, env, span);
            }
            leaf => {
                let mut lf = Leaf::default();
                if !self.operation_values.is_empty()
                    // In the type of a bind, where it is a function called that
                    // performs one.
                    || (leaf.subterms()).any(
                        |(t, _)| matches!(t, Term::Ctor(d, ..) | Term::Data(d, _) if self.ability(*d)),
                    )
                {
                    lf.flows.push(Flow {
                        outer: 0,
                        node: ptr(leaf),
                        holds: Holds::all(true),
                        to: To::Outer,
                    });
                }
                let mut keys: Vec<(Key, usize)> = env.iter().map(|s| (s.key, s.lam)).collect();
                self.order(leaf, 0, Kind::Plain, span, &mut keys, &mut lf);
                lf.last += 1;
                let values = self.operation_values.clone();
                self.visit(leaf, env, 0, span, true, &lf);
                let handed_back: Vec<DataId> = (lf.answers.iter())
                    .filter(|(flow, _)| self.reaches_result(*flow, &lf))
                    .map(|(_, ability)| *ability)
                    .collect();
                self.hands_back.extend(handed_back);
                self.leave(values.len(), &lf);
                self.operation_values = values;
            }
        }
    }

    /// Notes what has replaced the first `n` values, a caller's, at the end of
    /// a leaf ([`Self::left`]).
    fn leave(&mut self, n: usize, lf: &Leaf) {
        let here: Vec<Vec<Replaced>> = (self.operation_values.iter().take(n))
            .map(|v| {
                if self.given_back(v.ability, usize::MAX, &[], lf) {
                    return Vec::new();
                }
                (v.replaced.iter())
                    .filter(|r| r.arms.is_empty())
                    .cloned()
                    .collect()
            })
            .collect();
        self.left = Some(match self.left.take() {
            None => here,
            Some(before) => (before.iter().zip(&here))
                .map(|(a, b)| Replaced::either(a, b))
                .collect(),
        });
    }

    /// Notes that the fields of the branch `c` of a `case` on `scrutinee`, of
    /// data `d`, hold what `scrutinee` holds of an operation's answer, those
    /// that may; `first` is the first field's key.
    fn matched_out(&mut self, scrutinee: Key, (d, c): (DataId, usize), first: Key) {
        let e = self.e;
        for value in &mut self.operation_values {
            let from: Vec<Holder> = (value.holders.iter())
                .filter(|h| h.key == scrutinee)
                .copied()
                .collect();
            let fields = &e.kernel.env.data(d).ctors()[c].fields;
            for (j, (_, ty)) in fields.iter().enumerate() {
                let key = (first.0, first.1 + j);
                let may = from.iter().filter(|h| !e.holds_no(h.held, ty, &[]));
                value.holders.extend(may.map(|h| Holder { key, ..*h }));
            }
        }
    }

    /// Phase 1: every use of a variable in `t`, in strict evaluation order
    /// (a function, then its arguments left to right, then the call; a
    /// `let`'s value, then its body), skipping erased positions. A lambda's
    /// body is numbered where the lambda is, one level deeper.
    fn order(
        &self,
        t: &Term,
        lam: usize,
        kind: Kind,
        span: Option<Span>,
        keys: &mut Vec<(Key, usize)>,
        lf: &mut Leaf,
    ) {
        if self.nesting() {
            return;
        }
        let g = self.kernel();
        // The projections being descended belong to the variable at their
        // end, not to anything else under them.
        let accessor = matches!(t, Term::App(..)) && {
            let (head, args) = crate::time::spine(t);
            matches!(head, Term::Def(id)
                if self.projection_field(*id).is_some() && args.len() == g.def(*id).arity())
        };
        let outer = if accessor
            || matches!(
                t,
                Term::Loc(..) | Term::Ann(..) | Term::Var(_) | Term::Proj(..)
            ) {
            None
        } else {
            lf.read_as = None;
            Some(std::mem::take(&mut lf.proj))
        };
        match t {
            Term::Loc(s, x) => self.order(x, lam, kind, Some(*s), keys, lf),
            Term::Ann(x, _) => self.order(x, lam, kind, span, keys, lf),
            Term::Var(ix) => {
                if let Some(level) = keys.len().checked_sub(ix + 1) {
                    lf.occs.push(Occ {
                        key: keys[level].0,
                        ptr: ptr(t),
                        idx: lf.last,
                        lam,
                        kind,
                        span,
                        arms: lf.arms.clone(),
                        holder: lf.field_holder.take(),
                        call: lf.arg_call.take(),
                        in_literal: std::mem::take(&mut lf.in_literal),
                        step: lf.lit_step.take(),
                        fields: lf.proj.iter().rev().copied().collect(),
                        alias: lf.let_alias.take(),
                        stands_for: lf.stands_for.take(),
                        closures: lf.closures,
                        read_as: lf.read_as.take(),
                        closure: lf.closure,
                        flow: lf.flow,
                    });
                }
                lf.field_holder = None;
                lf.arg_call = None;
                lf.in_literal = false;
                lf.lit_step = None;
                lf.stands_for = None;
                lf.last += 1;
            }
            Term::App(..) if self.if_parts(t).is_some() => {
                let parts = self.if_parts(t).expect("checked");
                let outer = lf.goes(ptr(parts.cond), Holds::all(false), To::Outer);
                self.order(parts.cond, lam, Kind::Plain, span, keys, lf);
                lf.flow = outer;
                for (i, (node, body)) in parts.arms.into_iter().enumerate() {
                    keys.push(((ptr(node), 0), lam));
                    lf.arms.push((ptr(t), i));
                    self.order(body, lam, Kind::Plain, span, keys, lf);
                    lf.arms.pop();
                    keys.pop();
                }
                lf.last += 1;
            }
            Term::App(..) => {
                let (head, args) = crate::time::spine(t);
                let glue = match head {
                    Term::Def(id) => g.env.row_glue(*id).map(|glue| glue_parts(glue, &args)),
                    _ => None,
                };
                match (glue, head) {
                    (Some(Glue::Let(comp, x, body)), _) => {
                        lf.closures_in.insert(ptr(x), lf.closures);
                        let outer = lf.goes(ptr(comp), Holds::all(true), To::Variable((ptr(x), 0)));
                        self.order(comp, lam, Kind::Plain, span, keys, lf);
                        lf.flow = outer;
                        keys.push(((ptr(x), 0), lam));
                        self.order(body, lam, Kind::Plain, span, keys, lf);
                        keys.pop();
                    }
                    (Some(Glue::Value(v)), _) => self.order(v, lam, kind, span, keys, lf),
                    (Some(Glue::Other), _) => {
                        for (a, _) in &args {
                            self.order(a, lam, Kind::Plain, span, keys, lf);
                        }
                    }
                    (None, Term::Def(id)) => {
                        let def = g.def(*id);
                        if !(def.proof() || def.ty().is_type_former_type()) {
                            let erased = self.e.erased_params(*id, args.len());
                            // Partly applied, a native holds its arguments.
                            let full = args.len() >= def.arity();
                            let borrow = self.e.reading_native(*id).filter(|_| full);
                            let change = self.e.consuming_native(*id).filter(|_| full);
                            let bind = self.bind_parts(t);
                            let rest = bind.map(|(_, next, _)| ptr(next));
                            let around = kind;
                            let outer = lf.flow;
                            if bind.is_none() && !lf.flows.is_empty() {
                                let may = |held| !self.e.result_holds_no(held, *id, &args);
                                let holds = Holds {
                                    array: may(Held::Array),
                                    function: may(Held::Function),
                                    given: may(Held::Given),
                                };
                                lf.goes(ptr(t), holds, To::Outer);
                                lf.closure_of.insert(ptr(t), lf.closure);
                                lf.arms_of.insert(ptr(t), lf.arms.clone());
                                if full && holds.array && self.e.analysable(*id) {
                                    let of = &self.e.summary_so_far(*id).hands_back;
                                    lf.answers.extend(of.iter().map(|d| (lf.flow, *d)));
                                }
                            }
                            for (k, (a, _)) in args.iter().enumerate() {
                                // A variable, or a field of one, for a
                                // parameter the callee's run body never
                                // reads isn't passed at run time
                                // (`stitchwort_rt::dead_params`; the
                                // runtime takes a record apart before it
                                // reads a field and the whole again, so
                                // the field is a variable by then).
                                if erased[k]
                                    || (args.len() == def.arity()
                                        && self.is_variable_or_field(a)
                                        && self.surely_unread(*id, k))
                                {
                                    if !erased[k]
                                        && let Term::Var(ix) = a.strip_loc()
                                        && let Some(level) = keys.len().checked_sub(ix + 1)
                                    {
                                        lf.held.push((keys[level].0, ptr(t)));
                                    }
                                    continue;
                                }
                                let kind = if Some(k) == borrow {
                                    Kind::Borrow(!self.e.result_holds_nothing(*id, &args))
                                } else if Some(k) == change {
                                    Kind::Change(!self.e.items_hold_nothing(&args))
                                } else if let Some(j) = self.projection_field(*id)
                                    && k + 1 == def.arity()
                                {
                                    Kind::Field(j)
                                } else if self.e.result_holds_nothing(*id, &args) {
                                    Kind::Read(ptr(t))
                                } else {
                                    Kind::Plain
                                };
                                if matches!(&***a, Term::Var(_)) {
                                    lf.stands_for = Some((*id, k));
                                }
                                lf.rest = rest.filter(|_| k + 1 == args.len());
                                if args.len() == def.arity() {
                                    match peel(a) {
                                        Term::Var(_) => lf.arg_call = Some((ptr(t), *id, k)),
                                        Term::Ctor(d, ..)
                                            if !g.env.registry().is_data(Builtin::Array, *d) =>
                                        {
                                            lf.literal_call = Some((ptr(t), *id, k));
                                        }
                                        _ => {}
                                    }
                                }
                                // The accessor of a record's field, with its
                                // argument the record, as a projection.
                                let accessor = args.len() == def.arity()
                                    && self.projection_field(*id).is_some();
                                if accessor {
                                    if matches!(around, Kind::Borrow(_) | Kind::Read(_)) {
                                        lf.read_as = Some(around);
                                    }
                                    lf.proj.push(match kind {
                                        Kind::Field(j) => j,
                                        _ => UNNAMED,
                                    });
                                }
                                let whole = lf.flow;
                                if let Some((comp, next, answer)) = bind
                                    && std::ptr::eq(comp, &***a)
                                {
                                    let holds = self.may_hold(answer, lf);
                                    lf.goes(ptr(comp), holds, To::Variable((ptr(next), 0)));
                                }
                                self.order(a, lam, kind, span, keys, lf);
                                lf.flow = whole;
                                if accessor {
                                    lf.proj.pop();
                                    lf.read_as = None;
                                }
                                lf.arg_call = None;
                                lf.literal_call = None;
                                lf.stands_for = None;
                            }
                            lf.flow = outer;
                        }
                    }
                    (None, _) if applied(t).is_some() => {
                        let run = applied(t).expect("checked");
                        let inside = innermost_span(applied_function(t), span);
                        self.order_bound(
                            (run.value, run.ty),
                            run.key,
                            run.body,
                            run.mark,
                            lam,
                            inside,
                            keys,
                            lf,
                        );
                    }
                    (None, _) => {
                        // A call of a function bound by a `let`, whose type says
                        // what the call answers.
                        let answer = match head {
                            Term::Var(ix) => (keys.len().checked_sub(ix + 1))
                                .and_then(|level| lf.lets.get(&keys[level].0))
                                .and_then(|(ty, _)| answer_type(ty, args.len()))
                                .map(|answer| self.may_hold(answer, lf)),
                            _ => None,
                        };
                        let outer = lf.goes(ptr(t), answer.unwrap_or(Holds::all(true)), To::Outer);
                        self.order(head, lam, Kind::Plain, span, keys, lf);
                        for (a, _) in &args {
                            self.order(a, lam, Kind::Plain, span, keys, lf);
                        }
                        lf.flow = outer;
                    }
                }
                lf.last += 1;
            }
            Term::Lam(..) => {
                let (n, body) = lambdas(t).unwrap();
                lf.lams.insert(ptr(t), lam + 1);
                for j in 0..n {
                    keys.push(((ptr(t), j), lam + 1));
                }
                let around = (lf.closures, lf.closure);
                if lf.rest.take() != Some(ptr(t)) {
                    lf.closures += 1;
                    lf.closure_flows.insert(ptr(t), (lf.closure, lf.flow));
                    lf.closure = Some(ptr(t));
                }
                if !lf.flows.is_empty() {
                    lf.arms_of.insert(ptr(t), lf.arms.clone());
                    lf.closure_of.insert(ptr(t), lf.closure);
                }
                lf.closures_in.insert(ptr(t), lf.closures);
                lf.starts.insert(ptr(t), lf.last);
                self.order(body, lam + 1, Kind::Plain, span, keys, lf);
                (lf.closures, lf.closure) = around;
                keys.truncate(keys.len() - n);
            }
            Term::Let(_, ty, v, b, _, mark) => {
                let v = (v, Some(ty));
                self.order_bound(v, (ptr(t), 0), b, *mark, lam, span, keys, lf);
            }
            Term::Ctor(d, c, args) => {
                let erased = &g.env.data(*d).ctors()[*c].field_erased;
                let holder = lf.pending_holder.take();
                let call = lf.literal_call.take();
                if self.ability(*d) && !lf.flows.is_empty() {
                    lf.answers.push((lf.flow, *d));
                }
                for (k, a) in args.iter().enumerate() {
                    if !erased.get(k).copied().unwrap_or(false) {
                        if matches!(peel(a), Term::Var(_)) {
                            lf.field_holder = holder;
                            lf.arg_call = call;
                            lf.in_literal = call.is_some();
                            lf.lit_step = Some(if record(g, *d) {
                                Step::Field(k)
                            } else {
                                Step::Ctor(*c, k)
                            });
                        }
                        let outer = lf.flow;
                        if self.ability(*d) {
                            // The handler runs a function given to the operation
                            // there and then; it may keep anything else.
                            let field = &g.env.data(*d).ctors()[*c].fields[k].1;
                            let kept = !matches!(field.strip_loc(), Term::Pi(..));
                            lf.goes(ptr(t), Holds::all(kept), To::Handler);
                        }
                        self.order(a, lam, Kind::Plain, span, keys, lf);
                        lf.flow = outer;
                        lf.field_holder = None;
                    }
                }
                lf.last += 1;
            }
            Term::Proj(d, j, x) => {
                let kind = match kind {
                    Kind::Borrow(_) => kind,
                    _ if g.env.registry().is_data(Builtin::Array, *d) => Kind::Borrow(true),
                    _ => Kind::Field(*j),
                };
                let record_field = record(g, *d) && !g.env.registry().is_data(Builtin::Array, *d);
                // A projection that isn't a record's names no field to compare
                // ([`UNNAMED`]).
                lf.proj.push(if record_field { *j } else { UNNAMED });
                let outer = lf.flow;
                if record_field && !lf.flows.is_empty() {
                    let holds = self.may_hold(&g.env.data(*d).ctors()[0].fields[*j].1, lf);
                    lf.goes(ptr(t), holds, To::Outer);
                }
                self.order(x, lam, kind, span, keys, lf);
                lf.flow = outer;
                lf.proj.pop();
                lf.last += 1;
            }
            // Named as a function given to an operation.
            Term::Def(_) if !lf.flows.is_empty() => {
                lf.arms_of.insert(ptr(t), lf.arms.clone());
                lf.closure_of.insert(ptr(t), lf.closure);
            }
            Term::J(_, base, _, mark) => {
                if !mark.is_proof() {
                    self.order(base, lam, Kind::Plain, span, keys, lf);
                }
            }
            Term::Quot(_, args, erased, mark) => {
                if !*erased && !mark.is_proof() {
                    for a in args.iter() {
                        self.order(a, lam, Kind::Plain, span, keys, lf);
                    }
                }
            }
            // A `case` inside a leaf: everything in it a plain use.
            Term::Case(ix, _, branches) => {
                if let Some(level) = keys.len().checked_sub(ix + 1) {
                    lf.occs.push(Occ {
                        key: keys[level].0,
                        ptr: ptr(t),
                        idx: lf.last,
                        lam,
                        kind: Kind::Plain,
                        span,
                        arms: lf.arms.clone(),
                        holder: None,
                        call: None,
                        in_literal: false,
                        step: None,
                        fields: Vec::new(),
                        alias: None,
                        stands_for: None,
                        closures: lf.closures,
                        read_as: None,
                        closure: lf.closure,
                        flow: lf.flow,
                    });
                }
                lf.last += 1;
                for (b, branch) in branches.iter().enumerate() {
                    if let Some(body) = &branch.body {
                        for j in 0..branch.names.len() {
                            keys.push(((ptr(t), b << 16 | j), lam));
                        }
                        lf.arms.push((ptr(t), b));
                        self.order(body, lam, Kind::Plain, span, keys, lf);
                        lf.arms.pop();
                        keys.truncate(keys.len() - branch.names.len());
                    }
                }
            }
            Term::NumCase(ix, arms, default) => {
                if let Some(level) = keys.len().checked_sub(ix + 1) {
                    lf.occs.push(Occ {
                        key: keys[level].0,
                        ptr: ptr(t),
                        idx: lf.last,
                        lam,
                        kind: Kind::Plain,
                        span,
                        arms: lf.arms.clone(),
                        holder: None,
                        call: None,
                        in_literal: false,
                        step: None,
                        fields: Vec::new(),
                        alias: None,
                        stands_for: None,
                        closures: lf.closures,
                        read_as: None,
                        closure: lf.closure,
                        flow: lf.flow,
                    });
                }
                lf.last += 1;
                for (i, arm) in arms.iter().enumerate() {
                    lf.arms.push((ptr(t), i));
                    self.order(&arm.body, lam, Kind::Plain, span, keys, lf);
                    lf.arms.pop();
                }
                lf.arms.push((ptr(t), arms.len()));
                self.order(default, lam, Kind::Plain, span, keys, lf);
                lf.arms.pop();
            }
            _ => {}
        }
        if let Some(outer) = outer {
            lf.proj = outer;
        }
        lf.end.insert(ptr(t), lf.last);
    }

    /// What a value of type `ty` may hold; worked
    /// out only where it is asked for ([`Leaf::flows`]).
    fn may_hold(&self, ty: &Term, lf: &Leaf) -> Holds {
        if lf.flows.is_empty() {
            return Holds::all(true);
        }
        let may = |held| !self.e.holds_no(held, ty, &[]);
        Holds {
            array: may(Held::Array),
            function: may(Held::Function),
            given: may(Held::Given),
        }
    }

    /// Where `t`'s evaluation ends in the leaf's order. A term that wasn't
    /// ordered ends before everything, so every use counts as a later one.
    fn end(&self, t: &Term, lf: &Leaf) -> usize {
        lf.end.get(&ptr(t)).copied().unwrap_or(0)
    }

    /// [`Self::order`] of `v` bound to a variable with key `key`, then of `b`
    /// in its scope: a `let`, or a lambda applied in place ([`applied`]), `v`'s
    /// type `ty` where it is written.
    #[allow(clippy::too_many_arguments)]
    fn order_bound(
        &self,
        (v, ty): (&Rc<Term>, Option<&Rc<Term>>),
        key: Key,
        b: &Term,
        mark: ProofMark,
        lam: usize,
        span: Option<Span>,
        keys: &mut Vec<(Key, usize)>,
        lf: &mut Leaf,
    ) {
        let g = self.kernel();
        if !mark.is_proof() {
            if let Term::Ctor(d, ..) = peel(v)
                && record(g, *d)
                && !g.env.registry().is_data(Builtin::Array, *d)
            {
                lf.pending_holder = Some(key);
            }
            if self.is_field_path(v) {
                lf.let_alias = Some(key);
            }
            let outer = lf.flow;
            if !lf.flows.is_empty()
                && let Some(ty) = ty
            {
                lf.lets.insert(key, (ty.clone(), lf.closures));
                let holds = self.may_hold(ty, lf);
                lf.goes(ptr(v), holds, To::Variable(key));
            }
            self.order(v, lam, Kind::Plain, span, keys, lf);
            lf.flow = outer;
            lf.pending_holder = None;
            lf.let_alias = None;
        }
        keys.push((key, lam));
        self.order(b, lam, Kind::Plain, span, keys, lf);
        keys.pop();
    }

    /// Phase 2: the calls in `t`, each judged, with the ownership of the
    /// `let`s and lambdas it binds. `tail`: `t` is the leaf's result.
    #[allow(clippy::too_many_arguments)]
    fn visit(
        &mut self,
        t: &Term,
        env: &mut Vec<Slot>,
        lam: usize,
        span: Option<Span>,
        tail: bool,
        lf: &Leaf,
    ) {
        if self.nesting() {
            return;
        }
        let g = &self.e.kernel;
        match t {
            Term::Loc(s, x) => {
                self.placed = ptr(peel(x));
                return self.visit(x, env, lam, Some(*s), tail, lf);
            }
            Term::Ann(x, _) => return self.visit(x, env, lam, span, tail, lf),
            Term::Let(_, ty, v, b, _, mark) => {
                let v = (v, Some(ty));
                self.visit_bound(v, (ptr(t), 0), b, *mark, env, lam, (span, span), tail, lf);
                return;
            }
            Term::Var(ix) => {
                if let Some(level) = env.len().checked_sub(ix + 1)
                    && let Own::Function(k) = env[level].own
                {
                    self.kill(k);
                }
            }
            Term::Def(id) => self.function_value(*id, span),
            Term::App(..) => match self.glue(t) {
                Some(Glue::Let(comp, x, body)) => {
                    self.note_operation(t, lf);
                    self.visit(comp, env, lam, span, false, lf);
                    let own = match self.judge(comp, &[], self.end(comp, lf), env, lf) {
                        Ok(roots) => Own::Roots(roots),
                        Err((reason, _)) => Own::No(reason),
                    };
                    bind(env, lam, (ptr(x), 0), vec![own]);
                    self.visit(body, env, lam, span, tail, lf);
                    env.pop();
                    return;
                }
                Some(Glue::Value(v)) => return self.visit(v, env, lam, span, tail, lf),
                Some(Glue::Other) => {
                    for (a, _) in crate::time::spine(t).1 {
                        self.visit(a, env, lam, span, false, lf);
                    }
                }
                None => match self.if_parts(t) {
                    Some(parts) => {
                        self.visit(parts.cond, env, lam, span, false, lf);
                        for (node, body) in parts.arms {
                            bind(env, lam, (ptr(node), 0), unowned(1));
                            self.visit(body, env, lam, span, false, lf);
                            env.pop();
                        }
                    }
                    None => {
                        self.note_operation(t, lf);
                        self.note_operand(t);
                        self.visit_app(t, env, lam, span, lf);
                    }
                },
            },
            // A lambda that isn't a known callee's callback.
            Term::Lam(..) => self.visit_lambda(t, Reason::UnknownCallback, env, lam, span, lf),
            Term::Ctor(d, c, args) => {
                let erased = g.env.data(*d).ctors()[*c].field_erased.clone();
                let fields = record(g, *d);
                for (k, a) in args.iter().enumerate() {
                    if erased.get(k).copied().unwrap_or(false) {
                        continue;
                    }
                    if let Some((_, operation, ty)) =
                        (self.operand.clone()).filter(|(node, ..)| *node == ptr(peel(a)))
                    {
                        self.visit_operand(a, operation, Some(&ty), env, lam, span, lf);
                    } else if self.ability(*d) && self.is_function(a) {
                        self.visit_operand(a, (*d, *c), None, env, lam, span, lf);
                    } else if fields && matches!(peel(a), Term::Lam(..)) {
                        self.visit_lambda(a, Reason::FieldFunction, env, lam, span, lf);
                    } else {
                        self.visit(a, env, lam, span, false, lf);
                    }
                }
            }
            Term::Proj(_, _, x) => self.visit(x, env, lam, span, false, lf),
            Term::J(_, base, _, mark) if !mark.is_proof() => {
                self.visit(base, env, lam, span, false, lf)
            }
            Term::Quot(_, args, erased, mark) if !*erased && !mark.is_proof() => {
                for a in args.iter() {
                    self.visit(a, env, lam, span, false, lf);
                }
            }
            Term::Case(_, _, branches) => {
                for (b, branch) in branches.iter().enumerate() {
                    if let Some(body) = &branch.body {
                        bind(env, lam, (ptr(t), b << 16), unowned(branch.names.len()));
                        self.visit(body, env, lam, span, false, lf);
                        env.truncate(env.len() - branch.names.len());
                    }
                }
            }
            Term::NumCase(_, arms, default) => {
                for arm in arms.iter() {
                    self.visit(&arm.body, env, lam, span, false, lf);
                }
                self.visit(default, env, lam, span, false, lf);
            }
            _ => {}
        }
        if tail && lam == 0 {
            let ty = self.result_type();
            let r = self.tail_result(t, &mut Vec::new(), ty, env, lf);
            let old = std::mem::replace(&mut self.result, Res::Fresh);
            self.result = old.join(r);
        }
    }

    /// The analysed definition's result type, under its parameters.
    fn result_type(&self) -> Option<&Term> {
        let def = self.e.kernel.def(self.id);
        let mut ty = def.ty().strip_loc();
        for _ in 0..def.arity() {
            let Term::Pi(_, _, _, cod, _) = ty else {
                return None;
            };
            ty = cod.strip_loc();
        }
        Some(ty)
    }

    /// What the leaf's result `t` shares at `path`, whose type is `ty` if
    /// known. Where the whole isn't unshared, a record is judged field by
    /// field, down to [`MAX_PLACE`]: a field that isn't is
    /// [`Source::Shared`], so a caller changing another field's array
    /// still relies only on what that field holds.
    fn tail_result(
        &self,
        t: &Term,
        path: &mut Vec<Step>,
        ty: Option<&Term>,
        env: &[Slot],
        lf: &Leaf,
    ) -> Res {
        // Depth: one frame per field step, at most `MAX_PLACE`.
        let shared = |path: &[Step]| {
            if path.is_empty() {
                Res::Unknown
            } else {
                Res::From(vec![(path.to_vec(), Source::Shared)])
            }
        };
        let placed = match self.judge(t, path, lf.last, env, lf) {
            Ok(placed) => placed,
            Err(_) => {
                let g = &self.e.kernel;
                let fields = match ty.map(|ty| ty.strip_loc()) {
                    Some(Term::Data(d, args))
                        if path.len() < MAX_PLACE
                            && record(g, *d)
                            && !g.env.registry().is_data(Builtin::Array, *d) =>
                    {
                        let data = g.env.data(*d);
                        let ctor = &data.ctors()[0];
                        let params = data.params().len();
                        (ctor.fields.iter().zip(&ctor.field_erased).enumerate())
                            .filter(|(_, (_, erased))| !**erased)
                            .map(|(k, ((_, f), _))| {
                                // A field's type naming a data type's parameter
                                // is the argument passed for it. Any other is
                                // read as it stands, though it is in the data
                                // declaration's context: a variable in it is
                                // never a `Data`, so that field can only end
                                // `Shared`, a loss of precision.
                                let f = match f.strip_loc() {
                                    Term::Var(ix) if *ix >= k && ix - k < params => {
                                        args.get(params - 1 - (ix - k)).map(|a| &**a)
                                    }
                                    Term::Var(_) => None,
                                    f => Some(f),
                                };
                                (k, f)
                            })
                            .collect::<Vec<_>>()
                    }
                    _ => return shared(path),
                };
                let mut out = Res::Fresh;
                for (k, f) in fields {
                    path.push(Step::Field(k));
                    out = out.join(self.tail_result(t, path, f, env, lf));
                    path.pop();
                }
                return out;
            }
        };
        let placed = place(path, placed);
        // A callback's result cut off ([`Placed`]) has no position a caller
        // could follow a path past.
        if placed
            .iter()
            .any(|p| !p.exact && matches!(p.root, Root::Result(_)))
        {
            return shared(path);
        }
        let mut from = Vec::new();
        for Placed { at, root, .. } in placed {
            let source = match root {
                Root::Param(i, path) if path.is_empty() => Source::Param(i),
                Root::Param(i, path) if through_ctor(&path) => Source::Within(i),
                Root::Param(i, path) => Source::Part(i, path),
                Root::Part(i) => Source::Within(i),
                Root::Result(k) => Source::Result(k),
                Root::Shared => Source::Shared,
            };
            from.push((at, source));
        }
        if from.is_empty() {
            Res::Fresh
        } else {
            Res::From(from)
        }
    }

    /// `v` as a field of a variable, `x.fst` or `x.cells` on a record, as
    /// [`Own::Proj`].
    fn projection_of_var(&self, v: &Term, env: &[Slot]) -> Option<Own> {
        let g = &self.e.kernel;
        let (j, x) = match peel(v) {
            Term::Proj(d, j, x)
                if !g.env.registry().is_data(Builtin::Array, *d) && record(g, *d) =>
            {
                (*j, x)
            }
            app @ Term::App(..) => {
                let (head, args) = crate::time::spine(app);
                let Term::Def(id) = head else { return None };
                let j = self.projection_field(*id)?;
                let arity = self.e.kernel.def(*id).arity();
                if args.len() != arity {
                    return None;
                }
                (j, args[arity - 1].0)
            }
            _ => return None,
        };
        let var = peel(x);
        let Term::Var(ix) = var else { return None };
        let slot = &env[env.len().checked_sub(ix + 1)?];
        Some(Own::Proj {
            src: slot.key,
            src_lam: slot.lam,
            at: ptr(var),
            j,
        })
    }

    /// [`Self::visit`] of `v` bound to a variable with key `key`, then of `b`
    /// in its scope, as [`Self::order_bound`] numbered them. `spans`: the
    /// places around `v` and around `b`.
    #[allow(clippy::too_many_arguments)]
    fn visit_bound(
        &mut self,
        (v, ty): (&Rc<Term>, Option<&Rc<Term>>),
        key: Key,
        b: &Term,
        mark: ProofMark,
        env: &mut Vec<Slot>,
        lam: usize,
        spans: (Option<Span>, Option<Span>),
        tail: bool,
        lf: &Leaf,
    ) {
        let own = if mark.is_proof() {
            Own::No(Reason::NotOwned)
        } else {
            match self.operand_of(v, b) {
                Some(operation) => {
                    self.visit_operand(v, operation, ty, env, lam, spans.0, lf);
                }
                None => self.visit(v, env, lam, spans.0, false, lf),
            }
            match self.projection_of_var(v, env) {
                Some(own) => own,
                None => match self.judge(v, &[], self.end(v, lf), env, lf) {
                    Ok(roots) => Own::Roots(roots),
                    Err((reason, _)) => {
                        self.let_values.insert(key, v.clone());
                        self.split_result(v, env, lf)
                            .map_or(Own::No(reason), Own::Split)
                    }
                },
            }
        };
        bind(env, lam, key, vec![own]);
        self.visit(b, env, lam, spans.1, tail, lf);
        env.pop();
    }

    /// The lambda `t`, its parameters not owned, for `reason`.
    fn visit_lambda(
        &mut self,
        t: &Term,
        reason: Reason,
        env: &mut Vec<Slot>,
        lam: usize,
        span: Option<Span>,
        lf: &Leaf,
    ) {
        let Some((n, body)) = lambdas(t) else { return };
        let owns = (0..n).map(|_| Own::No(reason)).collect();
        bind(env, lam + 1, (ptr(lambda_node(t)), 0), owns);
        self.visit(body, env, lam + 1, innermost_span(t, span), false, lf);
        env.truncate(env.len() - n);
    }

    /// Whether `d` is an ability's operations (`State.modify f` is a
    /// constructor of one).
    fn ability(&self, d: DataId) -> bool {
        self.e.tables.abilities.iter().any(|a| a.op_data == d)
    }

    /// Whether `t` is a lambda, or a definition named without all its
    /// arguments.
    fn is_function(&self, t: &Term) -> bool {
        let t = peel(t);
        let (head, args) = crate::time::spine(t);
        match head {
            Term::Def(id) => args.len() < self.e.call_arity(*id),
            _ => matches!(t, Term::Lam(..)),
        }
    }

    /// The operation (its ability's data type, and the constructor) that the
    /// function `v`, bound to a variable in `b`, is given to, if that is all it
    /// is used for: `State.modify f` is `(arg => … State.modify arg …) f`.
    fn operand_of(&self, v: &Term, b: &Term) -> Option<(DataId, usize)> {
        (self.is_function(v)).then(|| self.given_to(b)).flatten()
    }

    /// The operation that the variable bound around `b` is given to, if that is
    /// all it is used for.
    fn given_to(&self, b: &Term) -> Option<(DataId, usize)> {
        let (mut uses, mut given, mut operation) = (0, 0, None);
        for (t, binders) in b.subterms() {
            match t {
                Term::Var(ix) if *ix == binders => uses += 1,
                Term::Ctor(d, c, args) if self.ability(*d) => {
                    let here = (args.iter())
                        .filter(|a| matches!(peel(a), Term::Var(ix) if *ix == binders))
                        .count();
                    if here > 0 {
                        given += here;
                        operation = Some((*d, *c));
                    }
                }
                _ => {}
            }
        }
        operation.filter(|_| uses == given)
    }

    /// Where `t` is a bind of a computation that answers with a function for an
    /// operation, notes that function ([`Self::operand`]). `State.modify (setTo
    /// (list.map f).length)` is one: a call among the function's arguments could
    /// perform something, so they are worked out first.
    fn note_operand(&mut self, t: &Term) {
        let Some((comp, next, ty)) = self.bind_parts(t) else {
            return;
        };
        let Term::Lam(_, _, rest, _) = next else {
            return;
        };
        let mut answer = comp;
        loop {
            answer = match peel(answer) {
                Term::Let(_, _, _, body, _, _) => body,
                // The computation that is done. One that performs an operation
                // has the rest as a second argument.
                Term::Ctor(d, _, args) if args.len() == 1 && !self.ability(*d) => {
                    if self.is_function(&args[0])
                        && let Some(operation) = self.given_to(rest)
                    {
                        self.operand = Some((ptr(peel(&args[0])), operation, ty.clone()));
                    }
                    return;
                }
                answer => match (applied(answer), self.bind_parts(answer)) {
                    (Some(run), _) => run.body,
                    (None, Some((_, Term::Lam(_, _, rest, _), _))) => rest,
                    _ => return,
                },
            };
        }
    }

    /// The function `t` given to the operation `op` of `ability`, `t`'s type
    /// `ty` where it is known: the handler calls it on a value of its own, so
    /// what it changes is charged a copy, and warned of only where this
    /// definition holds a value the ability gave it.
    #[allow(clippy::too_many_arguments)]
    fn visit_operand(
        &mut self,
        t: &Term,
        (ability, op): (DataId, usize),
        ty: Option<&Rc<Term>>,
        env: &mut Vec<Slot>,
        lam: usize,
        span: Option<Span>,
        lf: &Leaf,
    ) {
        let before = self.verdicts.len();
        // Why what it changes copies, where a caller's value is the cause.
        let callers = |an: &Self, start| -> Vec<Why> {
            (an.operation_values.iter())
                .filter(|v| v.ability == ability && v.caller.is_some())
                .filter_map(|v| an.operation_kept(v, start, lf))
                .collect()
        };
        let Some((n, body)) = lambdas(t) else {
            self.visit(t, env, lam, span, false, lf);
            // A function named, perhaps given its first arguments, which it holds
            // while it runs.
            let mut replacing = None;
            // Before the end of the call that gives it these, and nothing else.
            let given_any = matches!(peel(t), Term::App(..));
            let start = self.end(t, lf).saturating_sub(usize::from(given_any));
            if let (Term::Def(named), given) = crate::time::spine(peel(t)) {
                replacing = Some(*named).filter(|named| {
                    self.e.analysable(*named) && given.len() + 1 == self.e.call_arity(*named)
                });
                if let (Some(named), Some(ty)) = (replacing, ty) {
                    let left = self.left_by(named, ty);
                    self.note_gives_nothing(t, &left, ty, lf);
                }
                let own = self.operand_own(ability, (ptr(peel(t)), start), ty, lf);
                for v in &mut self.verdicts[before..] {
                    let the_handlers = v.reason == Reason::FieldFunction
                        && v.callee == *named
                        && v.param >= given.len();
                    let why = match &own {
                        Own::Fails(reason, at) => Some((*reason, *at)),
                        // Of a path that names no part, the first that fails.
                        Own::Split(parts) => (parts.iter())
                            .find(|(step, _)| v.path.first().is_none_or(|p| p == step))
                            .and_then(|(_, judged)| judged.clone().err()),
                        _ => None,
                    };
                    if let Some(why) = why.filter(|_| the_handlers) {
                        (v.reason, v.at) = why;
                    }
                }
            }
            self.note_inside(before, &callers(self, start));
            if let (Some(named), Some(ty)) = (replacing, ty) {
                let node = ptr(peel(t));
                let closure = lf.closure_of.get(&node).copied().flatten();
                let left = self.left_by(named, ty);
                self.replaces((ability, op), (node, closure), left, ty, lf);
            } else {
                self.keep_new(ability, |_| false);
            }
            self.note_changes(ability, before);
            return;
        };
        let node = ptr(lambda_node(t));
        let start = lf.starts.get(&node).copied().unwrap_or(0);
        let callers = callers(self, start);
        let own = self.operand_own(ability, (node, start), ty.filter(|_| n == 1), lf);
        bind(env, lam + 1, (node, 0), vec![own; n]);
        self.visit(body, env, lam + 1, innermost_span(t, span), false, lf);
        if n == 1
            && let Some(ty) = ty
        {
            self.note_replaced((ability, op), node, body, ty, env, lf);
        } else {
            self.keep_new(ability, |_| false);
        }
        env.truncate(env.len() - n);
        self.note_inside(before, &callers);
        self.note_changes(ability, before);
    }

    /// Notes the verdicts from the one at `before` on that are copies for one of
    /// the reasons `callers`, which are a caller's ([`Self::inside`]).
    fn note_inside(&mut self, before: usize, callers: &[Why]) {
        self.inside.extend(
            (self.verdicts[before..].iter())
                .filter(|v| !v.quiet && callers.contains(&(v.reason, v.at)))
                .cloned(),
        );
    }

    /// Notes `ability` ([`Summary::changes_by`]) if a function given to its
    /// operation changes an array that isn't its own: a verdict from the one at
    /// `before` on says so.
    fn note_changes(&mut self, ability: DataId, before: usize) {
        if self.verdicts[before..].iter().any(|v| !v.reason.in_place()) {
            self.changes_by.push(ability);
        }
    }

    /// Where a call of `callee` runs a computation that changes arrays by an
    /// ability's operations ([`Summary::changes_by`]), and gives the handler a
    /// value to start from (`State.exec cells (() => …)`): the first change
    /// copies if that is used again, which a caller of this definition is told
    /// of, or this call is. Only where something is seen to hold it.
    ///
    /// Read off `callee`'s type: a parameter whose type is a type parameter
    /// `s` is the start of a computation parameter that performs `State s`.
    /// `ran` has the abilities that each argument's computation changes by.
    fn tell_of_start(
        &mut self,
        (site, callee): (Span, DefId),
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        ran: &[Vec<DataId>],
        cut: usize,
        env: &[Slot],
        lf: &Leaf,
    ) {
        let g = &self.e.kernel;
        let mut starts: Vec<(usize, usize)> = Vec::new();
        let mut state: Vec<usize> = Vec::new();
        let mut ty = g.def(callee).ty().strip_loc();
        for (k, by) in ran.iter().enumerate() {
            let Term::Pi(_, _, dom, cod, _) = ty else {
                break;
            };
            if let Term::Var(ix) = dom.strip_loc()
                && let Some(s) = k.checked_sub(ix + 1)
            {
                starts.push((k, s));
            }
            if !by.is_empty() {
                for (t, binders) in dom.subterms() {
                    let Term::Data(d, of) = t else { continue };
                    if by.contains(d) {
                        state.extend(of.iter().filter_map(|a| match a.strip_loc() {
                            Term::Var(ix) => (k + binders).checked_sub(ix + 1),
                            _ => None,
                        }));
                    }
                }
            }
            ty = cod.strip_loc();
        }
        for (k, _) in starts.iter().filter(|(_, s)| state.contains(s)) {
            let a = args[*k].0;
            let judged = self.judge(a, &[], cut, env, lf);
            let seen = matches!(
                judged,
                Ok(_)
                    | Err((
                        Reason::UsedLater
                            | Reason::Captured
                            | Reason::LiveRecord
                            | Reason::Constant,
                        _
                    ))
            );
            if seen {
                let of = self.given_variable(a, env);
                self.tell(site, callee, *k, judged, of);
            }
        }
    }

    /// The parts of the bind `t` (`Effect.bind comp (x => rest)`, or one of
    /// its kinds): the computation, the lambda of the rest, and the type of
    /// what the computation answers.
    fn bind_parts<'t>(&self, t: &'t Term) -> Option<(&'t Term, &'t Term, &'t Rc<Term>)> {
        use stitchwort_core::env::RowGlue;
        let (head, args) = crate::time::spine(t);
        let Term::Def(id) = head else { return None };
        let env = &self.e.kernel.env;
        if !(env.is_effect_plumbing(*id) || matches!(env.row_glue(*id), Some(RowGlue::Bind))) {
            return None;
        }
        let [.., (comp, _), (next, _)] = &args[..] else {
            return None;
        };
        let next = peel(next);
        if !matches!(next, Term::Lam(..)) {
            return None;
        }
        // `next: a → …`: which argument `a` is.
        let last = args.len() - 1;
        let mut ty = env.def(*id).ty().strip_loc();
        for _ in 0..last {
            let Term::Pi(_, _, _, cod, _) = ty else {
                return None;
            };
            ty = cod.strip_loc();
        }
        let Term::Pi(_, _, dom, _, _) = ty else {
            return None;
        };
        let Term::Pi(_, _, answer, _, _) = dom.strip_loc() else {
            return None;
        };
        let Term::Var(ix) = answer.strip_loc() else {
            return None;
        };
        Some((comp, next, args.get(last.checked_sub(ix + 1)?)?.0))
    }

    /// Notes the variable that `t` binds to what an operation answered, if
    /// `t` is a bind of one and the answer may hold an array.
    fn note_operation(&mut self, t: &Term, lf: &Leaf) {
        let Some((comp, next, ty)) = self.bind_parts(t) else {
            return;
        };
        let Some(&closures) = lf.closures_in.get(&ptr(next)) else {
            return;
        };
        if lf.flows.is_empty() || self.e.holds_nothing(ty, &[]) {
            return;
        }
        let performed = comp.subterms().find_map(|(t, _)| match t {
            Term::Ctor(d, ..) if self.ability(*d) => Some(*d),
            _ => None,
        });
        // Or a function called reads the value and hands it back.
        let mut abilities: Vec<DataId> = performed.into_iter().collect();
        for (t, _) in comp.subterms() {
            if let Term::Def(id) = t
                && self.e.analysable(*id)
            {
                for d in &self.e.summary_so_far(*id).hands_back {
                    if !abilities.contains(d) {
                        abilities.push(*d);
                    }
                }
            }
        }
        for ability in abilities {
            self.operation_values.push(OperationValue {
                holders: vec![Holder {
                    key: (ptr(next), 0),
                    held: Held::Array,
                    why: None,
                }],
                closures,
                ability,
                ty: Some(ty.clone()),
                closure: lf.closure_of.get(&ptr(next)).copied().flatten(),
                replaced: Vec::new(),
                caller: None,
            });
        }
    }

    /// What the parameter of the function at `node`, given to an operation of
    /// `ability`, relies on: it is the handler's, so nothing here says that it
    /// is unshared. Where a value that the ability gave this definition is still
    /// held, it is shared for that reason, but for the parts of it that an
    /// operation in between has replaced ([`Replaced`]): three
    /// `State.modify (cells => cells.set …)` in a row make one copy.
    ///
    /// The function is ordered from `start` on, and has the type `ty` if known.
    fn operand_own(
        &self,
        ability: DataId,
        (node, start): (usize, usize),
        ty: Option<&Rc<Term>>,
        lf: &Leaf,
    ) -> Own {
        let unknown = (Reason::FieldFunction, None);
        let kept: Vec<_> = (self.operation_values.iter())
            .filter(|v| v.ability == ability)
            .filter_map(|v| Some((v, self.operation_kept(v, start, lf)?)))
            .collect();
        let Some((_, first)) = kept.first() else {
            return Own::No(unknown.0);
        };
        let whole = Own::Fails(first.0, first.1);
        if self.given_back(ability, start, &[], lf)
            || kept.iter().all(|(v, _)| v.replaced.is_empty())
        {
            return whole;
        }
        let arms = lf.arms_of.get(&node).map_or(&[][..], |arms| arms);
        let judged = |step: Option<Step>| {
            (kept.iter())
                .find(|(v, _)| !v.replaced.iter().any(|r| r.is_new(step, arms)))
                .map_or(unknown, |(_, why)| *why)
        };
        let whole_is = judged(None);
        if whole_is == unknown {
            return Own::No(unknown.0);
        }
        let Some(steps) = ty.and_then(|ty| self.state_steps(ty)) else {
            return whole;
        };
        let mut parts: Vec<(Step, Judged)> = (steps.into_iter())
            .map(|step| (step, Err(judged(Some(step)))))
            .collect();
        // The first that fails gives the reason for the whole.
        parts.sort_by_key(|(_, judged)| *judged == Err(unknown));
        Own::Split(parts)
    }

    /// Whether a value read before from `ability` may have been given back to
    /// the handler before `start`, so that it is the one the handler holds, but
    /// for the uses `except` (their nodes).
    fn given_back(&self, ability: DataId, start: usize, except: &[Reached], lf: &Leaf) -> bool {
        (self.operation_values.iter())
            .filter(|v| v.ability == ability)
            .any(|v| {
                v.caller.is_some_and(|c| c.given_back)
                    || (v.holders.iter())
                        .filter(|h| h.held == Held::Array)
                        .any(|h| {
                            lf.occs.iter().any(|o| {
                                o.key == h.key
                                    && o.idx < start
                                    && !except.iter().any(|r| r.by == o.ptr)
                                    && !self.gives_nothing.contains(&o.ptr)
                                    && !only_read(o, v.closures, Held::Given, lf)
                            })
                        })
            })
    }

    /// The fields of the record that a function of type `ty` changes, one from
    /// `s` to `s`.
    fn state_steps(&self, ty: &Term) -> Option<Vec<Step>> {
        let g = self.kernel();
        let Term::Pi(_, _, state, _, _) = ty.strip_loc() else {
            return None;
        };
        let Term::Data(d, _) = state.strip_loc() else {
            return None;
        };
        (record(g, *d) && !g.env.registry().is_data(Builtin::Array, *d)).then(|| {
            let fields = g.env.data(*d).ctors()[0].fields.len();
            (0..fields).map(Step::Field).collect()
        })
    }

    /// Notes what the function at `node`, with the body `body` and type `ty`,
    /// makes new of the value that the operation gives it ([`Replaced`]), for
    /// the values read before from the same handler.
    ///
    /// Only for an operation shaped as `State.modify` is: it takes a function
    /// from the ability's parameter to itself and answers `()`, so there is
    /// nothing it could do with the result but keep it. A handler that throws it
    /// away all the same makes the next change copy without a warning, never
    /// without a charge.
    fn note_replaced(
        &mut self,
        operation: (DataId, usize),
        node: usize,
        body: &Term,
        ty: &Term,
        env: &[Slot],
        lf: &Leaf,
    ) {
        let end = self.end(body, lf);
        let is_new = |path: &[Step]| {
            (self.judge(body, path, end, env, lf)).is_ok_and(|relies_on| relies_on.is_empty())
        };
        let left = if is_new(&[]) {
            Leaves::New
        } else {
            // Judged as if it were given its own: what is left where it was.
            let mut env = env.to_vec();
            if let Some(slot) = env.last_mut() {
                slot.own = Own::Roots(vec![whole(Root::Param(GIVEN, Vec::new()))]);
            }
            let is_same = |step: Step| {
                (self.judge(body, &[step], end, &env, lf)).is_ok_and(|placed| {
                    placed.iter().all(|p| {
                        p.at.is_empty()
                            && matches!(&p.root, Root::Param(GIVEN, path)
                                if path.first() == Some(&step))
                    })
                })
            };
            let steps = self.state_steps(ty).unwrap_or_default();
            let (new, others): (Vec<Step>, Vec<Step>) =
                steps.into_iter().partition(|s| is_new(&[*s]));
            let same = others.into_iter().filter(|s| is_same(*s)).collect();
            Leaves::Fields { new, same }
        };
        self.note_gives_nothing(body, &left, ty, lf);
        let closure = lf.closure_flows.get(&node).and_then(|(outer, _)| *outer);
        self.replaces(operation, (node, closure), left, ty, lf);
    }

    /// Notes the uses in `t`, a function of type `ty` given to an operation, if
    /// all that it leaves is `left` ([`An::gives_nothing`]).
    fn note_gives_nothing(&mut self, t: &Term, left: &Leaves, ty: &Term, lf: &Leaf) {
        if left.holds_no_other(self.state_steps(ty).as_deref()) {
            let inside: HashSet<usize> = t.subterms().map(|(t, _)| ptr(t)).collect();
            let uses = lf.occs.iter().map(|o| o.ptr).filter(|p| inside.contains(p));
            self.gives_nothing.extend(uses);
        }
    }

    /// What the definition `named`, a function of type `ty` once given its
    /// first arguments if any, leaves with the handler: by what its result may
    /// share.
    fn left_by(&self, named: DefId, ty: &Term) -> Leaves {
        let of = self.e.call_arity(named) - 1;
        match &self.e.summary_so_far(named).result {
            Res::Fresh => Leaves::New,
            Res::Unknown => Leaves::Fields {
                new: Vec::new(),
                same: Vec::new(),
            },
            Res::From(from) => {
                let holds = |s: &Step| {
                    (from.iter())
                        .filter(|(at, _)| at.first().is_none_or(|a| a == s))
                        .collect::<Vec<_>>()
                };
                let steps = self.state_steps(ty).unwrap_or_default();
                let (new, others): (Vec<Step>, Vec<Step>) =
                    steps.into_iter().partition(|s| holds(s).is_empty());
                let is_same = |s: &Step| {
                    holds(s).iter().all(|(at, source)| match source {
                        Source::Param(i) => *i == of && at.is_empty(),
                        Source::Part(i, path) => {
                            *i == of && !at.is_empty() && at.first() == path.first()
                        }
                        _ => false,
                    })
                };
                let same = others.into_iter().filter(is_same).collect();
                Leaves::Fields { new, same }
            }
        }
    }

    /// Notes that the function at `node`, of type `ty` and in the closure
    /// `closure`, leaves `left` with the handler.
    fn replaces(
        &mut self,
        (ability, op): (DataId, usize),
        (node, closure): (usize, Option<usize>),
        left: Leaves,
        ty: &Term,
        lf: &Leaf,
    ) {
        let Term::Pi(_, _, state, _, _) = ty.strip_loc() else {
            return;
        };
        let new = match left {
            Leaves::New => None,
            Leaves::Fields { new, same } => {
                self.keep_new(ability, |s| new.contains(s) || same.contains(s));
                Some(new)
            }
        };
        let of_this = |v: &OperationValue| {
            v.ability == ability
                && v.closure == closure
                && (v.ty.as_ref()).is_some_and(|ty| stitchwort_core::value::same_term(ty, state))
        };
        if !self.operation_values.iter().any(of_this) || !self.keeps_result(ability, op) {
            return;
        }
        let arms = lf.arms_of.get(&node).cloned().unwrap_or_default();
        for value in self.operation_values.iter_mut().filter(|v| of_this(v)) {
            value.replaced.push(Replaced {
                arms: arms.clone(),
                new: new.clone(),
            });
        }
    }

    /// Notes that of the fields that `ability`'s handler had been given anew,
    /// only those that are `still` new are: another may hold by now what an old
    /// one did (`g => { g | front = g.back, back = g.front }`). Where all of the
    /// value was new, it still is.
    fn keep_new(&mut self, ability: DataId, still: impl Fn(&Step) -> bool) {
        for value in (self.operation_values.iter_mut()).filter(|v| v.ability == ability) {
            for new in value.replaced.iter_mut().filter_map(|r| r.new.as_mut()) {
                new.retain(&still);
            }
        }
    }

    /// Whether the operation `op` of `ability` takes a function from a type
    /// parameter of the ability to itself, and answers `()`.
    fn keeps_result(&self, ability: DataId, op: usize) -> bool {
        let g = self.kernel();
        let data = g.env.data(ability);
        let changes = matches!(&data.ctors()[op].fields[..], [(_, field)]
            if matches!(field.strip_loc(), Term::Pi(_, _, from, to, _)
                if matches!((from.strip_loc(), to.strip_loc()),
                    (Term::Var(a), Term::Var(b)) if *b == a + 1)));
        let params = data.params().len();
        let info = (self.e.tables.abilities.iter()).find(|a| a.op_data == ability);
        changes
            && info
                .and_then(|a| (self.e.operation_answers(a.res, ability, params, op)).ok()?)
                .is_some_and(
                    |answer| matches!(g.env.data(answer).ctors(), [only] if only.fields.is_empty()),
                )
    }

    /// Whether `value`, which an operation answered, is still held when a
    /// function ordered from `start` on, given to an operation of the same
    /// ability, runs, so that a change of it there copies: the use that holds
    /// it. A use in that function holds it, though it comes before the change
    /// (`cells => cells.set i (old.getOr i 0 + 1)`): the function has captured
    /// the value, and keeps it until it returns.
    ///
    /// A use before that is followed to where its value goes ([`Flow`]). A
    /// number read out of it (`old.turn`) holds nothing; a function that has
    /// captured it (`let plus := i => i + old.turn`) holds all of it for as long
    /// as something holds the function: another that has captured it, a record
    /// it was put in, or a call that hasn't returned. One given to an operation
    /// (`State.put old`) is held from then on, by the handler.
    ///
    /// A value that nothing uses isn't held: a run lets go of it at once.
    fn operation_kept(&self, value: &OperationValue, start: usize, lf: &Leaf) -> Option<Why> {
        self.kept(value, start, None, lf).0
    }

    /// [`Self::operation_kept`], and where the value has gone by `start` if that
    /// is the end of the call at the node `call`: into its arguments, which
    /// doesn't count as held.
    fn kept(
        &self,
        value: &OperationValue,
        start: usize,
        call: Option<usize>,
        lf: &Leaf,
    ) -> (Option<Why>, Vec<Reached>) {
        let mut reached = Vec::new();
        let mut kept = value.caller.and_then(|c| c.kept);
        // That it is held says nothing of which arguments are it.
        let answered = |kept: Option<Why>| kept.is_some() && call.is_none();
        if answered(kept) {
            return (kept, reached);
        }
        for holder in value.holders.iter().filter(|h| !lf.unread(h.key)) {
            for o in lf.occs.iter().filter(|o| o.key == holder.key) {
                if answered(kept) {
                    return (kept, reached);
                }
                let why = holder.why.unwrap_or_else(|| {
                    let reason = if o.closures > value.closures {
                        Reason::Captured
                    } else {
                        Reason::UsedLater
                    };
                    (reason, self.place_of(o, &[]))
                });
                if o.idx >= start {
                    kept.get_or_insert(why);
                    continue;
                }
                let Some((flow, held)) = goes_on(o, value.closures, holder.held, lf) else {
                    continue;
                };
                let from = (flow, held, o.ptr);
                if self.held_from(from, start, call, lf, &mut |by, held| {
                    reached.push(Reached { by, held, why });
                }) {
                    kept.get_or_insert(why);
                }
            }
        }
        (kept, reached)
    }

    /// Whether what the use at the node `from.2` put into the flow `from.0` is
    /// still held at `start`, from where a function given to an operation runs.
    /// What goes into the call at the node `call` isn't held for that, and
    /// `reached` is told of the use that put it there.
    fn held_from(
        &self,
        from: (usize, Held, usize),
        start: usize,
        call: Option<usize>,
        lf: &Leaf,
        reached: &mut dyn FnMut(usize, Held),
    ) -> bool {
        let mut seen: HashSet<(usize, Held, usize)> = HashSet::default();
        let mut work = vec![from];
        let mut kept = false;
        while let Some((at, held, by)) = work.pop() {
            if kept && call.is_none() {
                return true;
            }
            if !seen.insert((at, held, by)) {
                continue;
            }
            let flow = &lf.flows[at];
            if at != 0 && Some(flow.node) == call {
                reached(by, held);
                continue;
            }
            if at == 0 || lf.end.get(&flow.node).is_none_or(|end| *end > start) {
                kept = true;
                continue;
            }
            if !flow.may_hold(held) {
                continue;
            }
            match flow.to {
                To::Outer => work.push((flow.outer, held, by)),
                To::Handler => kept = true,
                To::Variable(key) => {
                    let Some(closures) = lf.bound_inside(key) else {
                        kept = true;
                        continue;
                    };
                    for o in lf.occs.iter().filter(|o| o.key == key) {
                        if o.idx >= start {
                            kept = true;
                            continue;
                        }
                        let on = goes_on(o, closures, held, lf);
                        work.extend(on.map(|(flow, held)| (flow, held, o.ptr)));
                    }
                }
            }
        }
        kept
    }

    /// Whether the leaf's result may hold an array of a value that goes into
    /// the flow `from`.
    fn reaches_result(&self, from: usize, lf: &Leaf) -> bool {
        let holds_none = |ty: &Term| self.e.holds_nothing(ty, &[]);
        if self.result_type().is_some_and(holds_none) {
            return false;
        }
        let mut seen: HashSet<(usize, Held)> = HashSet::default();
        let mut work = vec![(from, Held::Array)];
        while let Some((at, held)) = work.pop() {
            if !seen.insert((at, held)) {
                continue;
            }
            if at == 0 {
                return true;
            }
            let flow = &lf.flows[at];
            match flow.to {
                _ if !flow.may_hold(held) => {}
                To::Outer => work.push((flow.outer, held)),
                To::Handler => {}
                To::Variable(key) => {
                    let Some(closures) = lf.bound_inside(key) else {
                        return true;
                    };
                    let uses = lf.occs.iter().filter(|o| o.key == key);
                    work.extend(uses.filter_map(|o| goes_on(o, closures, held, lf)));
                }
            }
        }
        false
    }

    /// Finds the changes that the call `t` of `callee` makes of what an
    /// operation's handler holds, by operations of its own, and that copy
    /// because of a value read before `t`: this definition holds it throughout
    /// the call, or passes it, or a function that captured it, to `callee`,
    /// which holds it when it makes the change. `callee`'s body is analysed
    /// again with these values.
    ///
    /// In a `match` lifted out of this definition each change is told of where
    /// it is written. Of a function called, only that it makes one is, at the
    /// call, itself or in a function that it calls in turn.
    fn look_inside(
        &mut self,
        t: &Term,
        (site, callee): (Span, DefId),
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        changes_by: Option<&[DataId]>,
        lf: &Leaf,
    ) {
        let def = self.e.kernel.def(callee);
        // One that changes no array may still move one from a field to another,
        // or give back to the handler what was read from it.
        let mut moves: Vec<DataId> = (self.operation_values.iter())
            .filter(|v| !v.replaced.is_empty())
            .map(|v| v.ability)
            .collect();
        moves.retain(|a| {
            (def.ty().subterms()).any(|(t, _)| matches!(t, Term::Data(d, _) if d == a))
        });
        let lifted = def.name().contains(".%match");
        let Some(changes_by) = changes_by.filter(|_| self.tell) else {
            for value in &mut self.operation_values {
                if moves.contains(&value.ability) {
                    value.replaced.clear();
                }
            }
            return;
        };
        let cut = self.end(t, lf);
        let arms = lf.arms_of.get(&ptr(t)).map_or(&[][..], |arms| arms);
        let mut values = Vec::new();
        let mut asked = Vec::new();
        let mut first = None;
        for (i, value) in self.operation_values.iter().enumerate() {
            if !changes_by.contains(&value.ability) && !moves.contains(&value.ability) {
                continue;
            }
            let (kept, reached) = self.kept(value, cut, Some(ptr(t)), lf);
            let mut holders = Vec::new();
            for (k, (a, _)) in args.iter().enumerate() {
                for (x, _) in a.subterms() {
                    // Of a value held all through the call, only what the callee
                    // can give back to the handler is still of interest.
                    let passed = (reached.iter())
                        .filter(|r| r.by == ptr(x))
                        .filter(|r| kept.is_none() || r.held != Held::Function);
                    holders.extend(passed.map(|r| Holder {
                        key: (0, k),
                        held: r.held,
                        why: (r.held == Held::Function).then_some(r.why),
                    }));
                }
            }
            if kept.is_none() && holders.is_empty() {
                continue;
            }
            first = first.or(kept).or(reached.first().map(|r| r.why));
            let closed = (value.ty.as_ref())
                .filter(|ty| !(ty.subterms()).any(|(t, n)| matches!(t, Term::Var(ix) if *ix >= n)));
            asked.push(i);
            values.push(OperationValue {
                holders,
                closures: 0,
                ability: value.ability,
                ty: closed.cloned(),
                closure: None,
                replaced: Replaced::all(
                    (value.replaced.iter()).filter(|r| r.arms.iter().all(|arm| arms.contains(arm))),
                ),
                caller: Some(FromCaller {
                    kept,
                    given_back: self.given_back(value.ability, cut, &reached, lf),
                }),
            });
        }
        let (Some((reason, at)), Some(body)) = (first, self.e.analysed_body(callee)) else {
            return;
        };
        let (left, copies) = if lifted {
            let context = Context {
                values,
                looks: self.looks.clone(),
            };
            let found = (self.e).analyse_body(callee, body, self.owning, self.ctors, true, context);
            self.inside.extend(found.inside);
            (found.left, false)
        } else {
            let found = self.look(callee, body, values, changes_by);
            (found.left, found.copies)
        };
        let closure = lf.closure_of.get(&ptr(t)).copied().flatten();
        for (i, left) in asked.into_iter().zip(left.into_iter().flatten()) {
            let value = &mut self.operation_values[i];
            for r in &mut value.replaced {
                r.narrow(&left);
            }
            if value.closure == closure {
                value.replaced.extend(left.into_iter().map(|r| Replaced {
                    arms: arms.to_vec(),
                    ..r
                }));
            }
        }
        if copies {
            self.inside.push(Verdict {
                owner: self.id,
                site,
                callee,
                param: 0,
                path: Vec::new(),
                reason,
                at,
                quiet: false,
            });
        }
    }

    /// What `callee`, whose body is `body`, does by operations of its own to what
    /// their handler holds while its caller holds `values`: its body analysed
    /// again with them, once for each set of values that it is asked with.
    ///
    /// A function met again inside itself with the same values copies nothing
    /// that the first of the two doesn't, and is taken to leave new what was so
    /// before it. If the first turns out not to, nothing is. Past [`LOOKS`] or [`LOOKS_DEEP`] one
    /// that changes an array of theirs (`changes_by`) counts as copying it.
    fn look(
        &self,
        callee: DefId,
        body: &Term,
        values: Vec<OperationValue>,
        changes_by: &[DataId],
    ) -> Looked {
        let looks = self.looks.clone().unwrap_or_default();
        let known = |of: &[(Vec<OperationValue>, Looked)]| {
            (of.iter())
                .find(|(asked, _)| OperationValue::asks_same(asked, &values))
                .map(|(_, looked)| looked.clone())
        };
        let table = &self.e.caches.consume;
        if let Some(looked) = (table.borrow().looked.get(&callee)).and_then(|of| known(of)) {
            return looked;
        }
        let nothing_new = Some(vec![Vec::new(); values.len()]);
        let again = (looks.open.borrow().iter())
            .any(|(d, asked)| *d == callee && OperationValue::asks_same(asked, &values));
        let deep = looks.open.borrow().len() >= LOOKS_DEEP;
        if again || deep || looks.begun.get() >= LOOKS {
            looks.assumed.set(true);
            return match again {
                true => Looked {
                    copies: false,
                    left: Some(values.into_iter().map(|v| v.replaced).collect()),
                },
                false => Looked {
                    copies: values.iter().any(|v| changes_by.contains(&v.ability)),
                    left: nothing_new,
                },
            };
        }
        looks.begun.set(looks.begun.get() + 1);
        looks.open.borrow_mut().push((callee, values.clone()));
        let context = Context {
            values: values.clone(),
            looks: Some(looks.clone()),
        };
        let found = (self.e).analyse_body(callee, body, self.owning, self.ctors, true, context);
        looks.open.borrow_mut().pop();
        let as_assumed = !looks.assumed.get()
            || (found.left.iter().flatten().zip(&values))
                .all(|(left, v)| Replaced::keeps(&v.replaced, left));
        let looked = Looked {
            copies: !found.inside.is_empty(),
            left: if as_assumed { found.left } else { nothing_new },
        };
        let outermost = looks.open.borrow().is_empty();
        let mut table = table.borrow_mut();
        if (outermost || !looks.assumed.get()) && !table.busy.contains(&callee) {
            let of = table.looked.entry(callee).or_default();
            of.push((values, looked.clone()));
        }
        looked
    }

    fn visit_app(
        &mut self,
        t: &Term,
        env: &mut Vec<Slot>,
        lam: usize,
        span: Option<Span>,
        lf: &Leaf,
    ) {
        let placed = self.placed == ptr(t);
        let (head, args) = crate::time::spine(t);
        let cut = self.end(t, lf);
        match head {
            Term::Def(id) => {
                let id = *id;
                let def = self.e.kernel.def(id);
                if def.proof() || def.ty().is_type_former_type() {
                    return;
                }
                let erased = self.e.erased_params(id, args.len());
                let full = args.len() >= def.arity() && self.e.call_arity(id) > 0;
                let summary = (full && self.e.analysable(id)).then(|| self.e.summary_so_far(id));
                let functions = if summary.is_some() {
                    self.e.function_params(id)
                } else {
                    Vec::new()
                };
                // What each argument's computation changes by.
                let mut ran: Vec<Vec<DataId>> = vec![Vec::new(); args.len()];
                let mut met = self.changes_by.len();
                for (k, (a, _)) in args.iter().enumerate() {
                    if k > 0 {
                        ran[k - 1] = self.changes_by[met..].to_vec();
                        met = self.changes_by.len();
                    }
                    if erased[k] {
                        continue;
                    }
                    if let Some(s) = &summary
                        && functions.iter().any(|(f, _)| *f == k)
                    {
                        if let Some((n, body)) = lambdas(a) {
                            let base = env.len();
                            let owns = (0..n)
                                .map(|j| self.callback_param(s, k, j, &args, cut, env, lf))
                                .collect();
                            bind(env, lam + 1, (ptr(lambda_node(a)), 0), owns);
                            self.visit(body, env, lam + 1, innermost_span(a, span), false, lf);
                            env.truncate(base);
                            continue;
                        }
                        if let Term::Var(ix) = a.strip_loc()
                            && let Some(level) = env.len().checked_sub(ix + 1)
                            && let Own::Function(p) = env[level].own
                        {
                            self.pass_on(p, s, k, &args, cut, env, lf);
                            continue;
                        }
                        // A named definition passed as the callback, perhaps
                        // given its first arguments: what it changes in place
                        // must be handed over, as for a lambda's parameters;
                        // where it isn't, the verdict is a copy, charged at
                        // each call of its eta-expansion `x => f x`
                        // (`Walk::named_cost_function`, and the counter's
                        // `eta_at_site`). An argument given is held by the
                        // function value from one call to the next.
                        let (head, given) = crate::time::spine(peel(a));
                        if let Term::Def(g) = head
                            && self.e.analysable(*g)
                            && given.len() < self.e.call_arity(*g)
                            && let Some(site) = span
                        {
                            let callback = self.e.summary_so_far(*g);
                            for (j, path) in callback.consumes.clone() {
                                if let Some(j2) = j.checked_sub(given.len()) {
                                    let judged = self.handed(s, k, j2, &path, &args, cut, env, lf);
                                    let of = self.given(s, k, j2, &args, cut, env, lf);
                                    let around = Around {
                                        of,
                                        ..Around::default()
                                    };
                                    self.record(site, *g, j, path, a, judged, around);
                                } else {
                                    self.unknown_caller(site, *g, j, path);
                                }
                            }
                            for &j in &callback.parts {
                                if let Some(j2) = j.checked_sub(given.len()) {
                                    let judged = self.passed_to(s, k, j2, &args, cut, env, lf, &[]);
                                    let of = self.given(s, k, j2, &args, cut, env, lf);
                                    self.tell(site, *g, j, judged, of);
                                }
                            }
                            let erased = self.e.erased_params(*g, given.len());
                            for ((x, _), _) in given.iter().zip(erased).filter(|(_, e)| !e) {
                                self.visit(x, env, lam, span, false, lf);
                            }
                            continue;
                        }
                    }
                    self.visit(a, env, lam, span, false, lf);
                }
                if let Some(last) = ran.last_mut() {
                    *last = self.changes_by[met..].to_vec();
                }
                if !full {
                    self.function_value(id, span);
                    return;
                }
                if let Some(s) = &summary {
                    self.changes_by.extend(&s.changes_by);
                }
                let Some(site) = span else { return };
                if ran.iter().any(|by| !by.is_empty()) {
                    self.tell_of_start((site, id), &args, &ran, cut, env, lf);
                }
                if !self.operation_values.is_empty() {
                    let changes_by = summary.as_ref().map(|s| &s.changes_by[..]);
                    // A line run for its effects has no place of its own, and
                    // two in a body would be told of as one: that of its
                    // arguments.
                    let at_args = (args.iter())
                        .filter_map(|(a, _)| innermost_span(a, None))
                        .filter(|at| !placed && at.file == site.file)
                        .reduce(Span::to);
                    let site = at_args.unwrap_or(site);
                    self.look_inside(t, (site, id), &args, changes_by, lf);
                }
                if let Some(k) = self.e.consuming_native(id) {
                    if let Some((a, _)) = args.get(k) {
                        let judged = self.judge(a, &[], cut, env, lf);
                        let around = Around {
                            dropped: self.dropped(a, env, lf),
                            released: self.released(a, |_| false, cut, env, lf),
                            of: self.given_variable(a, env),
                            beside: None,
                        };
                        self.record(site, id, k, Vec::new(), a, judged, around);
                    }
                } else if let Some(s) = &summary {
                    for (k, path) in s.consumes.clone() {
                        if let Some((a, _)) = args.get(k) {
                            // The callee's drops apply to this judgement
                            // alone: the argument is its parameter `k`.
                            self.judging.set(Some((ptr(t), k)));
                            let judged = self.judge(a, &path, cut, env, lf);
                            self.judging.set(None);
                            let lets_go = |o: &Occ| {
                                self.argument_of(t, &args, o)
                                    .is_some_and(|j| s.releases(k, j))
                            };
                            let shared =
                                matches!(judged, Err((Reason::UsedLater | Reason::LiveRecord, _)));
                            let around = Around {
                                dropped: self.dropped(a, env, lf),
                                released: self.released(a, lets_go, cut, env, lf),
                                of: self.given_variable(a, env),
                                beside: shared
                                    .then(|| self.beside(a, &path, lets_go, cut, env, lf))
                                    .flatten(),
                            };
                            self.record(site, id, k, path, a, judged, around);
                        } else {
                            self.unknown_caller(site, id, k, path);
                        }
                    }
                    for &k in &s.parts {
                        if let Some((a, _)) = args.get(k) {
                            let judged = self.judge(a, &[], cut, env, lf);
                            let of = self.given_variable(a, env);
                            self.tell(site, id, k, judged, of);
                        }
                    }
                }
            }
            Term::Var(ix) => {
                let function =
                    env.len()
                        .checked_sub(ix + 1)
                        .and_then(|level| match env[level].own {
                            Own::Function(p) => Some(p),
                            _ => None,
                        });
                if let Some(p) = function {
                    // Given only some of its arguments, it is a function
                    // value: nothing says what the others will be.
                    if args.len() < self.hands.iter().filter(|((f, _), _)| *f == p).count() {
                        self.kill(p);
                    }
                    for (j, (a, _)) in args.iter().enumerate() {
                        let judged = self.judge(a, &[], cut, env, lf);
                        let of = self.relied_on(&judged, self.given_variable(a, env));
                        self.and_gives(p, j, of);
                        let sources = sources_of(judged);
                        self.and_hands(p, j, sources);
                    }
                } else {
                    self.visit(head, env, lam, span, false, lf);
                }
                for (a, _) in &args {
                    self.visit(a, env, lam, span, false, lf);
                }
            }
            _ if applied(t).is_some() => {
                let run = applied(t).expect("checked");
                let spans = (span, innermost_span(applied_function(t), span));
                let value = (run.value, run.ty);
                self.visit_bound(
                    value, run.key, run.body, run.mark, env, lam, spans, false, lf,
                );
            }
            // A lambda applied in place to several arguments, or something
            // else that isn't named: its parameters aren't owned.
            _ => {
                for (a, _) in &args {
                    self.visit(a, env, lam, span, false, lf);
                }
                self.visit(head, env, lam, span, false, lf);
            }
        }
    }

    /// The definition `id` used as a function value (named without all its
    /// arguments) where its caller isn't known: each array it changes is
    /// charged a copy, at the calls made of the value.
    fn function_value(&mut self, id: DefId, span: Option<Span>) {
        let (Some(site), true) = (span, self.e.analysable(id)) else {
            return;
        };
        if self.e.call_arity(id) == 0 {
            return;
        }
        (self.changes_by).extend(&self.e.summary_so_far(id).changes_by);
        for (k, path) in self.e.summary_so_far(id).consumes.clone() {
            self.unknown_caller(site, id, k, path);
        }
    }

    /// For a body that is only `callee`'s name, given `given` arguments
    /// ([`Elaborator::names_another`]): what `callee` changes in the ones it
    /// still takes is this definition's to change, past its own `n`
    /// parameters, and each caller's to be charged for. A path through a
    /// constructor that isn't a record's stays a copy here: its charge is a
    /// function on the definition's own parameters
    /// (`Elaborator::copy_helpers`).
    fn leave_to_callers(&mut self, callee: DefId, given: usize, n: usize) {
        for v in &mut self.verdicts {
            if v.callee == callee
                && v.param >= given
                && v.reason == Reason::FieldFunction
                && !through_ctor(&v.path)
            {
                v.reason = Reason::LastUse;
                self.consumes.push((n + v.param - given, v.path.clone()));
            }
        }
        if self.tell {
            let parts = &self.e.summary_so_far(callee).parts;
            (self.parts).extend(parts.iter().filter(|k| **k >= given).map(|k| n + k - given));
        }
    }

    /// A copy, at a call of `callee` whose caller isn't known.
    fn unknown_caller(&mut self, site: Span, callee: DefId, param: usize, path: Vec<Step>) {
        self.verdicts.push(Verdict {
            owner: self.id,
            site,
            callee,
            param,
            path,
            reason: Reason::FieldFunction,
            at: None,
            quiet: false,
        });
    }

    /// The parameters of this definition that a value relies on being
    /// unshared, each as a whole, from its judgement; `of` is what
    /// [`Self::given_variable`] says of it. `None` where it may be shared
    /// whatever a caller does.
    fn relied_on(&self, judged: &Judged, of: Option<Vec<usize>>) -> Option<Vec<usize>> {
        match judged {
            Ok(placed) => (placed.iter())
                .map(|p| match p.root {
                    Root::Param(i, _) | Root::Part(i) => Some(i),
                    Root::Result(_) | Root::Shared => None,
                })
                .collect(),
            Err((Reason::UnknownCallback, _)) => of,
            Err(_) => None,
        }
    }

    /// The parameters that `a`, a callback's parameter handed over from a
    /// part of them ([`Own::Given`]) or a field of one, relies on.
    fn given_variable(&self, a: &Term, env: &[Slot]) -> Option<Vec<usize>> {
        let mut a = peel(a);
        let mut slot = loop {
            a = match a {
                Term::Proj(_, _, x) => peel(x),
                Term::Var(ix) => break &env[env.len().checked_sub(ix + 1)?],
                Term::App(..) => {
                    let (head, args) = crate::time::spine(a);
                    let Term::Def(id) = head else { return None };
                    self.projection_field(*id)?;
                    if args.len() != self.kernel().def(*id).arity() {
                        return None;
                    }
                    peel(args.last()?.0)
                }
                _ => return None,
            }
        };
        // `(array, total) => …` binds each part as a field of the pair, which
        // is bound further out.
        loop {
            slot = match &slot.own {
                Own::Given(of) => return Some(of.clone()),
                Own::Proj { src, .. } => env.iter().find(|s| s.key == *src)?,
                _ => return None,
            };
        }
    }

    /// What argument `j` that the callee (summary `s`, arguments `args`) hands
    /// its function parameter `k` relies on, by [`Summary::gives`].
    #[allow(clippy::too_many_arguments)]
    fn given(
        &self,
        s: &Summary,
        k: usize,
        j: usize,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        cut: usize,
        env: &[Slot],
        lf: &Leaf,
    ) -> Option<Vec<usize>> {
        if !self.tell || !self.owning {
            return None;
        }
        let mut out = Vec::new();
        for i in s.gives(k, j)? {
            let (a, _) = args.get(*i)?;
            let judged = self.judge(a, &[], cut, env, lf);
            out.extend(self.relied_on(&judged, self.given_variable(a, env))?);
        }
        Some(out)
    }

    /// [`Self::and_hands`], for [`Summary::gives`].
    fn and_gives(&mut self, k: usize, j: usize, of: Option<Vec<usize>>) {
        let Some(entry) = self.gives.iter_mut().find(|(at, _)| *at == (k, j)) else {
            return;
        };
        entry.1 = match (entry.1.take(), of) {
            (Some(mut a), Some(b)) => {
                a.extend(b);
                a.sort_unstable();
                a.dedup();
                Some(a)
            }
            _ => None,
        };
    }

    /// A call at `site` of `callee`, which changes unnamed parts of its
    /// parameter `param` ([`Summary::parts`]), given something judged so: a
    /// caller of this definition is told in turn, or this call is.
    fn tell(
        &mut self,
        site: Span,
        callee: DefId,
        param: usize,
        judged: Judged,
        of: Option<Vec<usize>>,
    ) {
        if self.tell
            && let Some(params) = self.relied_on(&judged, of)
        {
            self.parts.extend(params);
            return;
        }
        let (reason, at) = judged.err().unwrap_or((Reason::NotOwned, None));
        self.told.push(Verdict {
            owner: self.id,
            site,
            callee,
            param,
            path: Vec::new(),
            reason,
            at,
            quiet: false,
        });
    }

    /// Records a verdict, and what an in-place one relies on.
    #[allow(clippy::too_many_arguments)]
    fn record(
        &mut self,
        site: Span,
        callee: DefId,
        param: usize,
        path: Vec<Step>,
        arg: &Term,
        judged: Judged,
        around: Around,
    ) {
        // A change of an array doesn't rely on its items. It holds no other
        // part placed below it; one that seems to (a value the analysis
        // followed wrongly) is a copy, never a charge of a path that doesn't
        // name an array.
        let judged = judged.map(|mut placed| {
            placed.retain(|p| p.at.first() != Some(&Step::Items));
            placed
        });
        let judged = match judged {
            Ok(placed) if placed.iter().any(|p| !p.at.is_empty()) => Err((Reason::NotOwned, None)),
            j => j.map(roots),
        };
        // A copy that only a caller sharing what it passes pays for: charged
        // here all the same, since no path names the part to charge it there.
        let callers = match &judged {
            Ok(roots)
                if roots.iter().any(|r| matches!(r, Root::Part(_)))
                    && !(roots.iter()).any(|r| matches!(r, Root::Result(_) | Root::Shared)) =>
            {
                Some(
                    (roots.iter())
                        .filter_map(|r| match r {
                            Root::Param(i, _) | Root::Part(i) => Some(*i),
                            Root::Result(_) | Root::Shared => None,
                        })
                        .collect(),
                )
            }
            Err((Reason::UnknownCallback, _)) => around.of,
            Err(_) => around.beside,
            Ok(_) => None,
        };
        let callers: Option<Vec<usize>> = callers.filter(|_| self.tell);
        let quiet = callers.is_some();
        self.parts.extend(callers.into_iter().flatten());
        let (reason, at) = match judged {
            Ok(roots) if roots.iter().any(|r| matches!(r, Root::Result(_))) => {
                (Reason::UnknownCallback, None)
            }
            // A caller couldn't be charged the copy by a path.
            Ok(roots)
                if roots
                    .iter()
                    .any(|r| matches!(r, Root::Part(_) | Root::Shared)) =>
            {
                (Reason::NotOwned, None)
            }
            // Nor by a path through a constructor that the time function
            // can't split on its way (a record with indices), or one that
            // doesn't name an array in the parameter's type (a path the
            // analysis followed wrongly).
            Ok(roots)
                if roots.iter().any(|r| {
                    matches!(r, Root::Param(i, p)
                        if !p.is_empty() && !self.e.copy_path_fits(self.id, *i, p)
                            || through_ctor(p) && !self.e.copy_path_splits(self.id, *i, p))
                }) =>
            {
                (Reason::NotOwned, None)
            }
            Ok(roots) => {
                let relied: Vec<usize> = (roots.iter())
                    .filter_map(|r| match r {
                        Root::Param(i, _) => Some(*i),
                        _ => None,
                    })
                    .collect();
                let others = |of: Vec<usize>| -> Vec<usize> {
                    of.into_iter().filter(|j| !relied.contains(j)).collect()
                };
                let (dropped, released) = (others(around.dropped), others(around.released));
                for root in roots {
                    if let Root::Param(i, p) = root {
                        for (of, here) in
                            [(&mut self.drops, &dropped), (&mut self.releases, &released)]
                        {
                            match of.iter_mut().find(|(c, _)| *c == i) {
                                Some((_, d)) => d.retain(|j| here.contains(j)),
                                None => of.push((i, here.clone())),
                            }
                        }
                        self.consumes.push((i, p));
                    }
                }
                let var = matches!(peel(arg), Term::Var(_) | Term::Proj(..));
                (if var { Reason::LastUse } else { Reason::Fresh }, None)
            }
            Err(why) => why,
        };
        self.verdicts.push(Verdict {
            owner: self.id,
            site,
            callee,
            param,
            path,
            reason,
            at,
            quiet,
        });
    }

    /// Function parameter `k`'s handing over of argument `j` also relies on
    /// `sources`, or (`None`) fails.
    fn and_hands(&mut self, k: usize, j: usize, sources: Option<Sources>) {
        let Some(entry) = self.hands.iter_mut().find(|(at, _)| *at == (k, j)) else {
            return;
        };
        entry.1 = match (entry.1.take(), sources) {
            (Some(mut a), Some(b)) => {
                a.extend(b);
                a.sort();
                a.dedup();
                Some(a)
            }
            _ => None,
        };
    }

    /// Function parameter `k` is used other than by calling it or passing
    /// it to a known callee: it hands nothing over.
    fn kill(&mut self, k: usize) {
        for entry in self.hands.iter_mut().filter(|((f, _), _)| *f == k) {
            entry.1 = None;
        }
        for entry in self.gives.iter_mut().filter(|((f, _), _)| *f == k) {
            entry.1 = None;
        }
    }

    /// Function parameter `p` is passed as the callee's function parameter
    /// `k`: what the callee hands over, `p` hands over, relying on what the
    /// arguments it relies on rely on.
    #[allow(clippy::too_many_arguments)]
    fn pass_on(
        &mut self,
        p: usize,
        s: &Summary,
        k: usize,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        cut: usize,
        env: &[Slot],
        lf: &Leaf,
    ) {
        let js: Vec<usize> = (self.hands.iter())
            .filter(|((f, _), _)| *f == p)
            .map(|((_, j), _)| *j)
            .collect();
        for j in js {
            let of = self.given(s, k, j, args, cut, env, lf);
            self.and_gives(p, j, of);
            let mapped = match s.hands(k, j) {
                None => None,
                Some(sources) => {
                    let mut out = Some(Vec::new());
                    for (at, source) in sources {
                        let more = match source {
                            // Only an array's items ([`sources_of`]).
                            Source::Within(_) | Source::Part(..) | Source::Shared => at
                                .contains(&Step::Items)
                                .then(|| vec![(at.clone(), Source::Shared)]),
                            Source::Param(i) => match args.get(*i) {
                                Some((a, _)) => sources_of(self.judge(a, &[], cut, env, lf))
                                    .and_then(|s| placed_sources(at, s)),
                                None => None,
                            },
                            Source::Result(k2) => {
                                match args.get(*k2).map(|(a, _)| a.strip_loc()) {
                                    Some(Term::Var(ix)) => (env.len().checked_sub(ix + 1))
                                        .and_then(|level| match env[level].own {
                                            Own::Function(q) => {
                                                Some(vec![(at.clone(), Source::Result(q))])
                                            }
                                            _ => None,
                                        }),
                                    _ => None,
                                }
                            }
                        };
                        out = match (out, more) {
                            (Some(mut a), Some(b)) => {
                                a.extend(b);
                                Some(a)
                            }
                            _ => None,
                        };
                    }
                    out
                }
            };
            self.and_hands(p, j, mapped);
        }
    }

    /// The ownership of parameter `j` of the lambda passed as the callee's
    /// function parameter `k`, for changes made in the lambda: a callback's
    /// parameter whatever went wrong ([`Self::passed_to`]).
    #[allow(clippy::too_many_arguments)]
    fn callback_param(
        &self,
        s: &Summary,
        k: usize,
        j: usize,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        cut: usize,
        env: &[Slot],
        lf: &Leaf,
    ) -> Own {
        if !self.owning {
            return Own::No(Reason::NotOwned);
        }
        match self.passed_to(s, k, j, args, cut, env, lf, &[]) {
            Ok(roots) => Own::Roots(roots),
            Err(_) => match self.given(s, k, j, args, cut, env, lf) {
                Some(of) => Own::Given(of),
                None => Own::No(Reason::UnknownCallback),
            },
        }
    }

    /// What parameter `j` of the lambda passed as the callee's function
    /// parameter `k` relies on to be unshared, or why it isn't. `busy`
    /// lists the callbacks whose results are being worked out further out
    /// ([`Self::lambda_result`]), each with what its whole result is
    /// assumed to rely on in the current round of that fixed point: what
    /// one of them hands back relies on that.
    #[allow(clippy::too_many_arguments)]
    fn passed_to(
        &self,
        s: &Summary,
        k: usize,
        j: usize,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        cut: usize,
        env: &[Slot],
        lf: &Leaf,
        busy: &[&Busy],
    ) -> Judged {
        let unknown = (Reason::UnknownCallback, None);
        let sources = s.hands(k, j).ok_or(unknown)?;
        let mut roots = Vec::new();
        for (at, source) in sources {
            let here = match source {
                // Only an array's items ([`sources_of`]).
                Source::Within(i) if at.contains(&Step::Items) => {
                    let (a, _) = args.get(*i).ok_or(unknown)?;
                    items(self.judge(a, &[], cut, env, lf))
                }
                Source::Shared if at.contains(&Step::Items) => vec![shared_at(&[])],
                Source::Within(_) | Source::Part(..) | Source::Shared => return Err(unknown),
                Source::Param(i) => {
                    let (a, _) = args.get(*i).ok_or(unknown)?;
                    self.judge(a, &[], cut, env, lf)?
                }
                Source::Result(k2) if busy.iter().any(|b| b.k == *k2) => {
                    let b = busy.iter().find(|b| b.k == *k2).expect("checked");
                    b.used.set(true);
                    b.result.clone()
                }
                Source::Result(k2) => {
                    let (a, _) = args.get(*k2).ok_or(unknown)?;
                    match peel(a) {
                        Term::Var(ix) => match env.len().checked_sub(ix + 1).map(|l| &env[l].own) {
                            Some(Own::Function(q)) => vec![whole(Root::Result(*q))],
                            _ => return Err(unknown),
                        },
                        _ => self.lambda_result(a, s, *k2, args, cut, &[], env, lf, busy)?,
                    }
                }
            };
            roots.extend(place(at, here));
        }
        Ok(roots)
    }

    /// Whether the callee (summary `s`) hands argument `j` of its function
    /// parameter `k` over (its field `path`) unshared, given its arguments
    /// `args`: what that relies on, or why not.
    #[allow(clippy::too_many_arguments)]
    fn handed(
        &self,
        s: &Summary,
        k: usize,
        j: usize,
        path: &[Step],
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        cut: usize,
        env: &[Slot],
        lf: &Leaf,
    ) -> Judged {
        let sources = s.hands(k, j).ok_or((Reason::UnknownCallback, None))?;
        let mut roots = Vec::new();
        for (at, source) in sources {
            // The changed array is the argument's at `rest`. A source on
            // another field or constructor isn't changed; one below the
            // array would be a path the analysis followed wrongly: a copy,
            // owned by nothing this analysis knows.
            let rest = match meet(at, path) {
                Meet::Into(rest) => rest,
                Meet::Apart => continue,
                Meet::Holds(below) if below.first() == Some(&Step::Items) => continue,
                Meet::Holds(_) => return Err((Reason::NotOwned, None)),
            };
            let judged = match *source {
                Source::Within(_) | Source::Part(..) | Source::Shared => {
                    return Err((Reason::UnknownCallback, None));
                }
                Source::Param(i) => {
                    let (a, _) = args.get(i).ok_or((Reason::UnknownCallback, None))?;
                    self.judge(a, rest, cut, env, lf)
                }
                Source::Result(k2) => {
                    let (a, _) = args.get(k2).ok_or((Reason::UnknownCallback, None))?;
                    self.callback_result(a, s, k2, args, cut, rest, env, lf)
                }
            };
            roots.extend(judged.map_err(|_| (Reason::UnknownCallback, None))?);
        }
        Ok(roots)
    }

    /// What the callback `arg`, passed as function parameter `k` of the
    /// callee (summary `s`, arguments `args`), returns (its field `path`)
    /// relies on to be unshared: for a lambda, what its result relies on,
    /// its parameters relying on what the callee hands them, and so for a
    /// named definition; what a function parameter returns.
    #[allow(clippy::too_many_arguments)]
    fn callback_result(
        &self,
        arg: &Term,
        s: &Summary,
        k: usize,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        cut: usize,
        path: &[Step],
        env: &[Slot],
        lf: &Leaf,
    ) -> Judged {
        match peel(arg) {
            Term::Var(ix) if path.is_empty() => {
                match env.len().checked_sub(ix + 1).map(|l| &env[l].own) {
                    Some(Own::Function(q)) => Ok(vec![whole(Root::Result(*q))]),
                    _ => Err((Reason::UnknownCallback, None)),
                }
            }
            _ => self.lambda_result(arg, s, k, args, cut, path, env, lf, &[]),
        }
    }

    /// [`Self::lambda_round`] for a named definition passed as the callback,
    /// perhaps given its first arguments: what `x => g … x` returns, from
    /// `g`'s summary. Not an argument given, which the function value holds
    /// from one call to the next. One that a call would leave partly applied
    /// returns a closure, which may hold what it was given.
    #[allow(clippy::too_many_arguments)]
    fn named_round(
        &self,
        t: &Term,
        s: &Summary,
        k: usize,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        cut: usize,
        path: &[Step],
        env: &[Slot],
        lf: &Leaf,
        busy: &[&Busy],
    ) -> Judged {
        let unknown = (Reason::UnknownCallback, None);
        let (head, given) = crate::time::spine(peel(t));
        let Term::Def(g) = head else {
            return Err(unknown);
        };
        if self.kernel().def(*g).arity() != given.len() + s.callback_arity(k) {
            return Err(unknown);
        }
        if self.e.kernel.env.builtins().has_native(*g)
            || self.e.fresh_native(*g) && self.e.items_hold_nothing(&given)
        {
            return Ok(Vec::new());
        }
        if !self.e.analysable(*g) {
            return Err(unknown);
        }
        let callback = self.e.summary_so_far(*g);
        let from = match &callback.result {
            Res::Fresh => return Ok(Vec::new()),
            Res::From(from) => from,
            Res::Unknown => return Err(unknown),
        };
        // What a call hands `g`'s parameter `i`, followed along `path`.
        let handed = |i: usize, path: &[Step]| {
            let j = i.checked_sub(given.len()).ok_or(unknown)?;
            follow(
                self.passed_to(s, k, j, args, cut, env, lf, busy)?,
                path,
                true,
            )
        };
        let mut out = Vec::new();
        for (at, source) in from {
            let (rest, below) = match meet(at, path) {
                Meet::Into(rest) => (rest, &[][..]),
                Meet::Holds(below) => (&[][..], below),
                Meet::Apart => continue,
            };
            let judged = match *source {
                Source::Param(i) => handed(i, rest),
                Source::Part(i, ref p) => handed(i, &[p, rest].concat()),
                Source::Within(i) => handed(i, &[]).and_then(parts),
                Source::Result(_) | Source::Shared => Err(unknown),
            };
            out.extend(place(below, below_items(below, judged)?));
        }
        Ok(out)
    }

    /// What the result (its field `path`) of the lambda, or named definition
    /// ([`Self::named_round`]), `t`, passed as
    /// function parameter `k` of the callee (summary `s`, arguments `args`,
    /// called at `cut`), relies on to be unshared: its body's result, its
    /// `let`s followed, with each parameter relying on what the callee
    /// hands it ([`Self::passed_to`]). A lambda returning its own
    /// parameter (`x => x`) returns what the callee handed it, which may be
    /// the caller's shared argument (SW-7094). `busy` is as for
    /// `passed_to`.
    ///
    /// Where the callee hands the lambda's own result back to it (a fold's
    /// accumulator), the result is a fixed point: each round assumes the
    /// whole result relies on what the last round found, until a round
    /// finds nothing new. It has to be the whole result, not the field
    /// `path`: a body moving fields round (`{ a = t.b, b = t.c, c = t.a }`)
    /// brings to `.a`, after a few calls, what started in `.c`. Roots are
    /// finitely many (placements stop at [`MAX_PLACE`]), so it settles;
    /// past 8 rounds the answer is `UnknownCallback`, a copy.
    #[allow(clippy::too_many_arguments)]
    fn lambda_result(
        &self,
        t: &Term,
        s: &Summary,
        k: usize,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        cut: usize,
        path: &[Step],
        env: &[Slot],
        lf: &Leaf,
        busy: &[&Busy],
    ) -> Judged {
        let mut result: Vec<Placed> = Vec::new();
        for _ in 0..8 {
            let me = Busy {
                k,
                result: result.clone(),
                used: std::cell::Cell::new(false),
            };
            let mut chain = busy.to_vec();
            chain.push(&me);
            let at_path = self.lambda_round(t, s, k, args, cut, path, env, lf, &chain);
            if !me.used.get() {
                return at_path;
            }
            let whole = self
                .lambda_round(t, s, k, args, cut, &[], env, lf, &chain)
                .map_err(|_| (Reason::UnknownCallback, None))?;
            let before = result.len();
            for p in whole {
                if !result.contains(&p) {
                    result.push(p);
                }
            }
            if result.len() == before {
                return at_path;
            }
        }
        Err((Reason::UnknownCallback, None))
    }

    /// One round of [`Self::lambda_result`]: the lambda's result at `path`,
    /// with what `busy` assumes.
    #[allow(clippy::too_many_arguments)]
    fn lambda_round(
        &self,
        t: &Term,
        s: &Summary,
        k: usize,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        cut: usize,
        path: &[Step],
        env: &[Slot],
        lf: &Leaf,
        busy: &[&Busy],
    ) -> Judged {
        // `n` counts nested lambdas too (`x => y => …`), past the
        // callback's arity: the callee hands those nothing (`hands` has no
        // entry), so they fail, and a result relying on one is a copy.
        let Some((n, body)) = lambdas(t) else {
            return self.named_round(t, s, k, args, cut, path, env, lf, busy);
        };
        let node = ptr(lambda_node(t));
        let Some(&lam) = lf.lams.get(&node) else {
            return Err((Reason::UnknownCallback, None));
        };
        // Why a parameter isn't unshared (the caller's argument used later,
        // say) is why the result isn't, if it returns it.
        let owns = (0..n)
            .map(
                |j| match self.passed_to(s, k, j, args, cut, env, lf, busy) {
                    Ok(roots) => Own::Roots(roots),
                    Err((reason, at)) => Own::Fails(reason, at),
                },
            )
            .collect();
        let mut env: Vec<Slot> = env.to_vec();
        bind(&mut env, lam, (node, 0), owns);
        let mut body = body;
        loop {
            match body {
                Term::Loc(_, x) | Term::Ann(x, _) => body = x,
                Term::Let(_, _, v, b, _, mark) => {
                    let own = if mark.is_proof() {
                        Own::No(Reason::NotOwned)
                    } else {
                        match self.judge(v, &[], self.end(v, lf), &env, lf) {
                            Ok(r) => Own::Roots(r),
                            Err((reason, _)) => Own::No(reason),
                        }
                    };
                    bind(&mut env, lam, (ptr(body), 0), vec![own]);
                    body = b;
                }
                _ => break,
            }
        }
        let end = self.end(body, lf);
        self.judge(body, path, end, &env, lf)
    }

    /// Whether `t` (its field `path`) is unshared where the value is taken
    /// at `cut`: what it relies on, or why not.
    fn judge(&self, t: &Term, path: &[Step], cut: usize, env: &[Slot], lf: &Leaf) -> Judged {
        if self.nesting() {
            return Err((Reason::NotOwned, None));
        }
        let g = &self.e.kernel;
        let registry = g.env.registry();
        match t {
            // A constant's own position is where the warning points.
            Term::Loc(at, x) => match self.judge(x, path, cut, env, lf) {
                Err((Reason::Constant, None)) => Err((Reason::Constant, Some(*at))),
                judged => judged,
            },
            Term::Ann(x, _) => self.judge(x, path, cut, env, lf),
            Term::Var(ix) => {
                let level = env
                    .len()
                    .checked_sub(ix + 1)
                    .ok_or((Reason::NotOwned, None))?;
                if matches!(env[level].own, Own::Nothing) {
                    return Ok(Vec::new());
                }
                let owned = self.owned_at(level, path.first(), cut, env, lf);
                let roots = match owned {
                    // A later use is the more direct reason: even a callback
                    // that never keeps the array would copy here.
                    Err((reason @ (Reason::UnknownCallback | Reason::FieldFunction), None)) => {
                        self.last_use(env[level].key, env[level].lam, ptr(t), path, cut, lf)?;
                        return Err((reason, None));
                    }
                    roots => roots?,
                };
                self.last_use(env[level].key, env[level].lam, ptr(t), path, cut, lf)?;
                let mut out = follow(roots, path, true)?;
                out.extend(self.items_held(env[level].key, ptr(t), path, lf)?);
                Ok(out)
            }
            Term::Proj(d, j, x) if !registry.is_data(Builtin::Array, *d) && record(g, *d) => {
                let mut p = vec![Step::Field(*j)];
                p.extend_from_slice(path);
                self.judge(x, &p, cut, env, lf)
            }
            // A new array, whatever its items are.
            Term::Ctor(d, _, args) if registry.is_data(Builtin::Array, *d) => {
                let list = args.first().ok_or((Reason::NotOwned, None))?;
                follow(items(self.judge(list, &[], cut, env, lf)), path, false)
            }
            Term::Ctor(d, c, args) => {
                let erased = &g.env.data(*d).ctors()[*c].field_erased;
                if let Some((&step, rest)) = path.split_first() {
                    let j = match step {
                        Step::Field(j) if record(g, *d) => j,
                        // Another constructor holds no array at the path:
                        // the callee changes nothing of it.
                        Step::Ctor(c2, _) if c2 != *c && !record(g, *d) => {
                            return Ok(Vec::new());
                        }
                        Step::Ctor(_, j) if !record(g, *d) => j,
                        _ => return Err((Reason::NotOwned, None)),
                    };
                    let a = args.get(j).ok_or((Reason::NotOwned, None))?;
                    return self.judge(a, rest, cut, env, lf);
                }
                let mut out = Vec::new();
                for (k, a) in args.iter().enumerate() {
                    if !erased.get(k).copied().unwrap_or(false) {
                        let step = if record(g, *d) {
                            Step::Field(k)
                        } else {
                            Step::Ctor(*c, k)
                        };
                        out.extend(place(&[step], self.judge(a, &[], cut, env, lf)?));
                    }
                }
                Ok(out)
            }
            // Whichever arm runs gives the result, so each must be unshared.
            Term::Case(_, _, branches) => {
                let mut out = Vec::new();
                let mut env: Vec<Slot> = env.to_vec();
                for (b, branch) in branches.iter().enumerate() {
                    let Some(body) = &branch.body else { continue };
                    let base = env.len();
                    bind(&mut env, 0, (ptr(t), b << 16), unowned(branch.names.len()));
                    out.extend(self.judge(body, path, cut, &env, lf)?);
                    env.truncate(base);
                }
                Ok(out)
            }
            Term::NumCase(_, arms, default) => {
                let mut out = Vec::new();
                for arm in arms.iter() {
                    out.extend(self.judge(&arm.body, path, cut, env, lf)?);
                }
                out.extend(self.judge(default, path, cut, env, lf)?);
                Ok(out)
            }
            Term::Nat(_) | Term::Chars(_) => Ok(Vec::new()),
            Term::Def(id) if g.def(*id).arity() == 0 => Err((Reason::Constant, None)),
            Term::App(..) if self.if_parts(t).is_some() => {
                let parts = self.if_parts(t).expect("checked");
                let mut out = Vec::new();
                for (node, body) in parts.arms {
                    let mut env: Vec<Slot> = env.to_vec();
                    bind(&mut env, 0, (ptr(node), 0), unowned(1));
                    out.extend(self.judge(body, path, cut, &env, lf)?);
                }
                Ok(out)
            }
            Term::App(..) => {
                match self.glue(t) {
                    Some(Glue::Value(v)) => return self.judge(v, path, cut, env, lf),
                    Some(_) => return Err((Reason::NotOwned, None)),
                    None => {}
                }
                let (head, args) = crate::time::spine(t);
                match head {
                    Term::Def(id) => {
                        let def = g.def(*id);
                        if args.len() < def.arity() {
                            return Err((Reason::NotOwned, None));
                        }
                        // No array can be in the result (SW-6562).
                        if self.e.result_holds_nothing(*id, &args) {
                            return Ok(Vec::new());
                        }
                        // Given more arguments than it takes (`cb.f c`),
                        // the callee returns a function that is applied:
                        // its summary describes that function, not what
                        // applying it returns, which may hold any of the
                        // arguments or anything the function captured.
                        if args.len() > def.arity() {
                            return Err((Reason::NotOwned, None));
                        }
                        // A field read with a dot, `table.cells`, takes the
                        // field as a projection does: the runtime moves it
                        // out of a record at its last use (SW-6585).
                        if let Some(j) = self.projection_field(*id)
                            && args.len() == def.arity()
                        {
                            let mut p = vec![Step::Field(j)];
                            p.extend_from_slice(path);
                            return self.judge(args[def.arity() - 1].0, &p, cut, env, lf);
                        }
                        if !self.e.analysable(*id) {
                            return Err((Reason::NotOwned, None));
                        }
                        // A native's new array, of items that hold no array.
                        if self.e.fresh_native(*id) && self.e.items_hold_nothing(&args) {
                            return Ok(Vec::new());
                        }
                        let summary = self.e.summary_so_far(*id);
                        match &summary.result {
                            Res::Fresh => Ok(Vec::new()),
                            Res::From(from) => {
                                self.results.borrow_mut().push(CallResult {
                                    call: ptr(t),
                                    held: named_by(from, args.len(), false),
                                    items_held: named_by(from, args.len(), true),
                                });
                                let out =
                                    self.judge_sources(from, &summary, &args, path, cut, env, lf);
                                self.results.borrow_mut().pop();
                                let mut out = out?;
                                if self.e.result_items_hold_nothing(*id, &args) {
                                    out.retain(|p| p.at.first() != Some(&Step::Items));
                                }
                                Ok(out)
                            }
                            Res::Unknown => Err((Reason::NotOwned, None)),
                        }
                    }
                    Term::Var(ix) if path.is_empty() => {
                        match env.len().checked_sub(ix + 1).map(|l| &env[l].own) {
                            Some(Own::Function(k)) => Ok(vec![whole(Root::Result(*k))]),
                            _ => Err((Reason::UnknownCallback, None)),
                        }
                    }
                    _ => Err((Reason::NotOwned, None)),
                }
            }
            _ => Err((Reason::NotOwned, None)),
        }
    }

    /// A call's result at `path`, from its callee's summary's sources
    /// `from` ([`Res::From`]): each source the path reaches, judged in the
    /// argument (of `args`) it names.
    #[allow(clippy::too_many_arguments)]
    fn judge_sources(
        &self,
        from: &[(Vec<Step>, Source)],
        summary: &Summary,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        path: &[Step],
        cut: usize,
        env: &[Slot],
        lf: &Leaf,
    ) -> Judged {
        let mut out = Vec::new();
        for (at, source) in from {
            // The path past where the source sits
            // (`rest`), or where it sits below the
            // value at the path (`below`).
            let (rest, below) = match meet(at, path) {
                Meet::Into(rest) => (rest, &[][..]),
                Meet::Holds(below) => (&[][..], below),
                Meet::Apart => continue,
            };
            let judged = match *source {
                Source::Shared => Err((Reason::NotOwned, None)),
                Source::Param(i) => {
                    let a = args.get(i).ok_or((Reason::NotOwned, None))?;
                    self.judge(a.0, rest, cut, env, lf)
                }
                Source::Part(i, ref p) => {
                    let a = args.get(i).ok_or((Reason::NotOwned, None))?;
                    let mut p = p.clone();
                    p.extend_from_slice(rest);
                    self.judge(a.0, &p, cut, env, lf)
                }
                // Which part of the argument it is
                // isn't known: whatever the argument
                // relies on, as a part.
                Source::Within(i) => {
                    let a = args.get(i).ok_or((Reason::NotOwned, None))?;
                    self.judge(a.0, &[], cut, env, lf).and_then(parts)
                }
                Source::Result(k) => {
                    let a = args.get(k).ok_or((Reason::NotOwned, None))?;
                    self.callback_result(a.0, summary, k, args, cut, rest, env, lf)
                }
            };
            out.extend(place(below, below_items(below, judged)?));
        }
        Ok(out)
    }

    /// A `let`'s value `v`, a direct call whose result places every source
    /// at a field or constructor ([`Res::From`], no source being the whole
    /// result), judged once for each first step of those positions
    /// ([`Own::Split`]). `None` for any other value. Called only after
    /// the judgement of the whole value failed: when it holds, the let is
    /// [`Own::Roots`].
    fn split_result(&self, v: &Term, env: &[Slot], lf: &Leaf) -> Option<Vec<(Step, Judged)>> {
        if let Term::Ctor(d, c, args) = peel(v) {
            return self.split_ctor(v, *d, *c, args.len(), env, lf);
        }
        let (head, args) = crate::time::spine(v.strip_loc());
        let Term::Def(id) = head else { return None };
        if self.glue(v.strip_loc()).is_some()
            || self.if_parts(v.strip_loc()).is_some()
            || args.len() < self.e.kernel.def(*id).arity()
            || !self.e.analysable(*id)
        {
            return None;
        }
        let summary = self.e.summary_so_far(*id);
        let Res::From(from) = &summary.result else {
            return None;
        };
        let mut steps = Vec::new();
        for (at, _) in from {
            let step = *at.first().filter(|s| **s != Step::Items)?;
            if !steps.contains(&step) {
                steps.push(step);
            }
        }
        // The summary lists every place the result holds something at, so
        // its other fields are new.
        let others: Vec<Step> = (self.result_steps(*id).into_iter())
            .filter(|step| !steps.contains(step))
            .collect();
        let cut = self.end(v, lf);
        Some(
            steps
                .into_iter()
                .map(|step| {
                    let judged = self
                        .judge(v, &[step], cut, env, lf)
                        .map(|placed| place(&[step], placed));
                    (step, judged)
                })
                .chain(others.into_iter().map(|step| (step, Ok(Vec::new()))))
                .collect(),
        )
    }

    /// The first steps into a result of `id`: each field of each constructor
    /// of the data type it is declared to return. None for another type.
    fn result_steps(&self, id: DefId) -> Vec<Step> {
        let g = &self.e.kernel;
        let mut ty = g.def(id).ty().strip_loc();
        while let Term::Pi(_, _, _, cod, _) = ty {
            ty = cod.strip_loc();
        }
        let Term::Data(data, _) = ty else {
            return Vec::new();
        };
        if g.env.registry().is_data(Builtin::Array, *data) {
            return Vec::new();
        }
        (g.env.data(*data).ctors().iter().enumerate())
            .flat_map(|(c, ctor)| {
                (0..ctor.fields.len()).map(move |k| {
                    if record(g, *data) {
                        Step::Field(k)
                    } else {
                        Step::Ctor(c, k)
                    }
                })
            })
            .collect()
    }

    /// A `let`'s value `v`, a record literal or constructor application of
    /// `data`'s constructor `c` with `n` fields, judged once for each field
    /// that isn't erased ([`Own::Split`]); the same cases as
    /// [`Self::split_result`], for a value built in place.
    fn split_ctor(
        &self,
        v: &Term,
        data: DataId,
        c: usize,
        n: usize,
        env: &[Slot],
        lf: &Leaf,
    ) -> Option<Vec<(Step, Judged)>> {
        let g = &self.e.kernel;
        if g.env.registry().is_data(Builtin::Array, data) {
            return None;
        }
        let erased = &g.env.data(data).ctors()[c].field_erased;
        let cut = self.end(v, lf);
        Some(
            (0..n)
                .filter(|k| !erased.get(*k).copied().unwrap_or(false))
                .map(|k| {
                    let step = if record(g, data) {
                        Step::Field(k)
                    } else {
                        Step::Ctor(c, k)
                    };
                    let judged = self
                        .judge(v, &[step], cut, env, lf)
                        .map(|placed| place(&[step], placed));
                    (step, judged)
                })
                .collect(),
        )
    }

    /// What the part of the variable at `level` that starts with `step`
    /// relies on to be unshared: for a [`Own::Split`], only the entries
    /// at that step (the whole value with `None`); otherwise as
    /// [`Self::owned`].
    fn owned_at(
        &self,
        level: usize,
        step: Option<&Step>,
        cut: usize,
        env: &[Slot],
        lf: &Leaf,
    ) -> Judged {
        match (&env[level].own, step) {
            (Own::Split(parts), Some(step)) if *step != Step::Items && !self.nesting() => {
                split_roots(parts, Some(step))
                    .or_else(|e| self.rejudged(level, Some(step), env, lf).unwrap_or(Err(e)))
            }
            _ => self.owned(level, cut, env, lf),
        }
    }

    /// The `let` at `level`, whose judgement failed, judged again (its
    /// part at `step`, as [`Own::Split`] judges it) while a call's result is
    /// being judged: a use of a variable it relies on as an argument the
    /// call lets go of ([`Self::gone_with_call`]) doesn't keep it shared in
    /// that result. `None` with no such call, or for another variable.
    fn rejudged(
        &self,
        level: usize,
        step: Option<&Step>,
        env: &[Slot],
        lf: &Leaf,
    ) -> Option<Judged> {
        if self.results.borrow().is_empty() {
            return None;
        }
        let v = self.let_values.get(&env[level].key)?;
        let env = &env[..level];
        let cut = self.end(v, lf);
        Some(match step {
            Some(step) => self
                .judge(v, &[*step], cut, env, lf)
                .map(|placed| place(&[*step], placed)),
            None => self.judge(v, &[], cut, env, lf),
        })
    }

    /// Whether `o` is a variable passed to a call whose result is being
    /// judged ([`An::results`]), for a parameter the callee's result holds
    /// nothing of ([`Res::From`]): the runtime lets go of that argument
    /// when the call returns, before the result is taken. Bare or as a
    /// field of a literal (a record's or another constructor's) written as
    /// the argument, which the callee is given the only reference to.
    fn gone_with_call(&self, o: &Occ) -> bool {
        let Some((node, _, k)) = o.call else {
            return false;
        };
        (self.results.borrow().iter()).any(|r| r.call == node && !r.held.contains(&k))
    }

    /// Whether `o` is a use as in [`Self::gone_with_call`] for a parameter
    /// whose items the callee's result holds: they stay shared, though the
    /// array they were in is let go of.
    fn items_with_call(&self, o: &Occ) -> bool {
        let Some((node, _, k)) = o.call else {
            return false;
        };
        (self.results.borrow().iter()).any(|r| r.call == node && r.items_held.contains(&k))
    }

    /// What the variable at `level` relies on to be unshared, in this leaf.
    fn owned(&self, level: usize, cut: usize, env: &[Slot], lf: &Leaf) -> Judged {
        if self.nesting() {
            return Err((Reason::NotOwned, None));
        }
        match &env[level].own {
            Own::Roots(r) => Ok(r.clone()),
            Own::Nothing => Ok(Vec::new()),
            Own::No(reason) => {
                (self.rejudged(level, None, env, lf)).unwrap_or(Err((*reason, None)))
            }
            Own::Fails(reason, at) => Err((*reason, *at)),
            Own::Given(_) => Err((Reason::UnknownCallback, None)),
            Own::Function(_) => Err((Reason::NotOwned, None)),
            Own::Split(parts) => split_roots(parts, None)
                .or_else(|e| self.rejudged(level, None, env, lf).unwrap_or(Err(e))),
            Own::Proj {
                src,
                src_lam,
                at,
                j,
            } => {
                let at_level = env
                    .iter()
                    .position(|s| s.key == *src)
                    .ok_or((Reason::NotOwned, None))?;
                let step = Step::Field(*j);
                let roots = self.owned_at(at_level, Some(&step), cut, env, lf);
                // As for a variable in `judge`, a later use is the reason
                // before what a callback's caller may do.
                if matches!(roots, Ok(_) | Err((Reason::UnknownCallback, None))) {
                    self.last_use(*src, *src_lam, *at, &[step], cut, lf)?;
                }
                let roots = roots?;
                let mut out = follow(roots, &[step], true)?;
                out.extend(self.items_held(*src, *at, &[step], lf)?);
                Ok(out)
            }
            Own::Field(scrutinee, c, j, d) => {
                let is_record = record(&self.e.kernel, *d);
                let at = env
                    .iter()
                    .position(|s| s.key == *scrutinee)
                    .ok_or((Reason::NotOwned, None))?;
                // Another field read from the record, in the same closure,
                // holds nothing of this one (as in `last_use`: the runtime
                // takes each field out of an unshared record on its own);
                // the same field, the whole value, or a capture still holds
                // it, unless it is only read, by a call that has returned. A
                // value that isn't a record has no fields read apart.
                let read = |o: &Occ| match o.read_as.unwrap_or(o.kind) {
                    Kind::Borrow(false) => o.idx < cut,
                    Kind::Read(call) => lf.end.get(&call).is_some_and(|end| *end < cut),
                    _ => false,
                };
                if let Some(o) = lf.occs.iter().find(|o| {
                    o.key == *scrutinee
                        && !(is_record
                            && (matches!(o.kind, Kind::Field(k) if k != *j) || read(o))
                            && o.lam <= env[at].lam)
                }) {
                    let step = if is_record {
                        Step::Field(*j)
                    } else {
                        Step::Ctor(*c, *j)
                    };
                    return Err((Reason::LiveRecord, self.place_of(o, &[step])));
                }
                let is_array = self.e.kernel.env.registry().is_data(Builtin::Array, *d);
                let step = if is_array {
                    Step::Items
                } else if is_record {
                    Step::Field(*j)
                } else {
                    Step::Ctor(*c, *j)
                };
                let roots = self.owned_at(at, Some(&step), cut, env, lf)?;
                // A path names a field of a constructor that isn't a
                // record's through a type the time function can split on
                // (`Walk::copy_cost`): one without indices, so no
                // constructor is impossible.
                let data = self.e.kernel.env.data(*d);
                let named = is_record || self.ctors && data.indices().is_empty() && !is_array;
                // The runtime takes apart a scrutinee nothing uses again, of
                // any data type (`Instr::Unpack`), so a field of an unshared
                // one is unshared too, and a caller sharing it pays the copy
                // of the array at the path, which the runtime makes here.
                // A field the path can't name to a caller is a part, unless
                // the scrutinee was built with an argument's part exactly
                // there (`match wrap a with Some b`).
                //
                // Only the leaf's uses of the scrutinee are checked: no case
                // tree matches one variable twice on a path. A `match`
                // written again on it is lifted, and its helper is passed the
                // constructor the split put in its place (`Some a`, not `o`),
                // so the alias is a second use of the field in this leaf
                // (`examples/accept/array-copy-match-twice.sw`).
                follow(roots, &[step], named)
            }
        }
    }

    /// Whether the use `at` of the variable `key` (its field `path`) is
    /// its last: no other use after `cut`, no capture, and every use before
    /// one that holds nothing (a read, another field, or a change, which
    /// copies where the array is used again: `(a.push 1, a.push 2)` has one
    /// copy, the first). A read in a later
    /// argument of the same call counts as before: the runtime reads it
    /// before handing the array over (`array.set i (array.getOr i 0 + 1)`
    /// makes no copy).
    fn last_use(
        &self,
        key: Key,
        bound_lam: usize,
        at: usize,
        path: &[Step],
        cut: usize,
        lf: &Leaf,
    ) -> Result<(), (Reason, Option<Span>)> {
        let later = if !matches!(path.first(), Some(Step::Field(_))) {
            Reason::UsedLater
        } else {
            Reason::LiveRecord
        };
        let change = lf.occs.iter().find(|o| o.ptr == at);
        let here = change.map(|o| &o.arms);
        for o in lf.occs.iter().filter(|o| o.key == key) {
            if o.lam > bound_lam {
                return Err((Reason::Captured, self.place_of(o, path)));
            }
            if o.ptr == at || self.gone_with_call(o) {
                continue;
            }
            if here.is_some_and(|a| {
                a.iter()
                    .any(|(c, i)| o.arms.iter().any(|(c2, i2)| c == c2 && i != i2))
            }) {
                continue;
            }
            // Another field of the record, read before or after the change,
            // holds nothing of this one: the runtime takes each field out
            // of an unshared record on its own, so `{ cells = s.cells.set
            // i m, mark = s.mark }` makes no copy. Aliased fields are
            // caught where the record is built, by the caller's summary.
            // The whole path counts: `b.inner.left` and `b.inner.right` are
            // other fields, `b.inner` and `b.inner.left` are not. Nested
            // and `let`-aliased fields rely on `opt.rs`'s one-arm-match let
            // rule (`Simp::let_with`) and `Simp::take_apart`, which also
            // covers an `if` condition (see `alias_holds_nothing`).
            if disjoint(&o.fields, path)
                || change.is_some_and(|c| path.is_empty() && self.second_of_pair(c, o, lf))
                || o.alias.is_some_and(|r| alias_holds_nothing(r, o, path, lf))
                || (o.fields.is_empty()
                    && matches!((o.kind, path.first()), (Kind::Field(j), Some(Step::Field(f))) if *f != j))
            {
                continue;
            }
            // A field that is only read (`g.cells.getOr i 0`) is let go of as a
            // variable that is only read is, the record with it.
            let kind = o.read_as.unwrap_or(o.kind);
            let used = match kind {
                Kind::Read(call) => lf.end.get(&call).copied().unwrap_or(usize::MAX),
                _ => o.idx,
            };
            if used >= cut {
                return Err((later, self.place_of(o, path)));
            }
            match kind {
                Kind::Borrow(_) | Kind::Change(_) | Kind::Read(_) => {}
                // A field of a literal (a record's or another constructor's)
                // passed to the call being judged, as a parameter the callee drops before the change:
                // the literal holds its own reference. The variable passed
                // bare a second time doesn't count: the first isn't its last
                // use, so the callee is given it shared.
                _ if o.in_literal && change.is_some_and(|c| self.dropped_by_call(c, o)) => {}
                _ if o
                    .holder
                    .is_some_and(|h| self.holder_gone(h, o.lam, change, lf)) => {}
                _ => return Err((Reason::UsedLater, self.place_of(o, path))),
            }
        }
        Ok(())
    }

    /// The items of the variable `key` (of its part at `path`) that a use other
    /// than the one at `at` may still hold, though it holds nothing of the array
    /// they are in: an item read out before (`g.getOr 0 row`), or the array that
    /// a change left behind (`g.push row`), or a call's result. A failure where
    /// `path` goes into them.
    fn items_held(&self, key: Key, at: usize, path: &[Step], lf: &Leaf) -> Judged {
        let here = lf.occs.iter().find(|o| o.ptr == at).map(|o| &o.arms);
        let mut out = Vec::new();
        for o in lf.occs.iter().filter(|o| {
            o.key == key
                && o.ptr != at
                && (matches!(
                    o.read_as.unwrap_or(o.kind),
                    Kind::Borrow(true) | Kind::Change(true)
                ) || self.items_with_call(o))
                && !disjoint(&o.fields, path)
                && !here.is_some_and(|here| other_arm(here, &o.arms))
        }) {
            if path.contains(&Step::Items) {
                return Err((Reason::UsedLater, self.place_of(o, path)));
            }
            // An unnamed step is somewhere in the value: its items, for any use
            // but a change of the value itself.
            let below = (o.fields.iter().skip(path.len()))
                .take_while(|j| **j != UNNAMED)
                .map(|j| Step::Field(*j));
            let below: Vec<Step> = below.chain([Step::Items]).collect();
            out.extend(place(&below, vec![shared_at(&[])]));
        }
        Ok(out)
    }

    /// Whether the record (or other literal) bound to `holder`, built with a field the change
    /// at arms `here` is of, is dropped before the change: the runtime drops
    /// a variable a branch doesn't use as the branch starts, so a record
    /// used only in other arms of the `case`s the change is in holds
    /// nothing there. So does passing it, bare, to the call whose argument
    /// `change` is, as a parameter the callee drops before every change of
    /// that argument ([`Summary::drops`]). Any other use of it beside the
    /// change, in a closure, or after the arms join keeps it held, and so
    /// does passing it to a call as a parameter the callee never reads
    /// ([`Leaf::held`]): the caller holds it through that call.
    fn holder_gone(&self, holder: Key, lam: usize, change: Option<&Occ>, lf: &Leaf) -> bool {
        let Some(change) = change else { return false };
        !lf.held.iter().any(|(k, _)| *k == holder)
            && (lf.occs.iter().filter(|u| u.key == holder)).all(|u| {
                u.lam == lam
                    && (other_arm(&change.arms, &u.arms) || self.dropped_by_call(change, u))
            })
    }

    /// Whether the change `change` of an array variable is the later of two
    /// arguments of one call that hold the same array: `u`, at an earlier
    /// parameter, is the other, and the callee changes the array through
    /// both (`both a (Some a)`, which is what a `match` written again on a
    /// variable already matched lifts to, `examples/accept/array-copy-match-twice.sw`).
    /// The callee is given the array with two references and changes it
    /// through each, relying on its parameter at the change, so the change
    /// that runs first copies and the other finds one reference: one copy in
    /// all, whichever runs first. The earlier parameter is charged it, and
    /// this change is not. Exactly two arguments hold the variable: with three
    /// the second change still copies. The runtime hands each change the
    /// parameter's own reference because a change that relies on its
    /// parameter is the parameter's last use (`Summary::consumes`). This is
    /// reference counting, not an `opt.rs` rule: inlined, the helper's `match
    /// Some a with Some b` takes its arm by the known-constructor rule
    /// (`Simp::match_`) and `b` is `a`, so the first change copies and the
    /// second is the last use; not inlined (a body over `INLINE_SIZE`), the
    /// machine counts the same one copy (`copy_model.rs`, `bothPushed`).
    fn second_of_pair(&self, change: &Occ, u: &Occ, lf: &Leaf) -> bool {
        let (Some((n, callee, k)), Some((un, callee2, j))) = (change.call, u.call) else {
            return false;
        };
        let at = |o: &Occ| o.step.into_iter().collect::<Vec<_>>();
        let summary = self.e.summary_so_far(callee);
        let consumed =
            |p: usize, o: &Occ| summary.consumes.iter().any(|(q, s)| *q == p && *s == at(o));
        n == un
            && callee == callee2
            && j < k
            && change.key == u.key
            && change.lam == u.lam
            && consumed(k, change)
            && consumed(j, u)
            // The earlier change is charged only if the drop rule doesn't
            // excuse it against this one (`last_use`, `dropped_by_call`):
            // where the callee drops this parameter before the earlier
            // change (changes in different arms), the earlier is in place on
            // its path and the later one, on its own, copies.
            && !summary.drops(j, k)
            && lf
                .occs
                .iter()
                .filter(|x| x.key == u.key && x.call.is_some_and(|(m, ..)| m == n))
                .count()
                == 2
    }

    /// [`Self::callee_drops`], for the call whose argument `change` is being
    /// judged against its callee's summary ([`An::judging`]) only.
    fn dropped_by_call(&self, change: &Occ, u: &Occ) -> bool {
        matches!((self.judging.get(), change.call), (Some((node, k)), Some((n, _, k1)))
            if node == n && k == k1)
            && self.callee_drops(change, u)
    }

    /// Whether `u` is a variable passed to the same call as the change
    /// `change` (bare, or a field of a record literal written as the
    /// argument), as a parameter the callee drops before every change of the
    /// one `change` is passed as ([`Summary::drops`]). The callee gets the
    /// only reference to a literal, so dropping it lets go of the field.
    fn callee_drops(&self, change: &Occ, u: &Occ) -> bool {
        match (change.call, u.call) {
            (Some((n1, callee, k)), Some((n2, callee2, j))) => {
                n1 == n2 && callee == callee2 && j != k && self.e.summary_so_far(callee).drops(k, j)
            }
            _ => false,
        }
    }

    /// The parameters of the definition analysed that the runtime has
    /// dropped before the change of argument `a`, a variable: each used in
    /// the leaf, if at all, only in other arms of the `case`s the change is
    /// in, outside any lambda, or passed bare to the call that makes the
    /// change as a parameter its callee drops in turn; and nothing bound in
    /// scope taken from it (a field matched out of it, say). The runtime
    /// drops a variable a branch doesn't use as the branch starts, but only
    /// one the body reads somewhere ([`Self::surely_read`]): a parameter it
    /// never reads, or only hands on, is held through the call.
    fn dropped(&self, a: &Term, env: &[Slot], lf: &Leaf) -> Vec<usize> {
        let a = peel(a);
        if !matches!(a, Term::Var(_)) {
            return Vec::new();
        }
        let Some(change) = lf.occs.iter().find(|o| o.ptr == ptr(a)) else {
            return Vec::new();
        };
        if change.lam != 0 {
            return Vec::new();
        }
        self.let_go(change, |u| self.callee_drops(change, u), env, lf)
    }

    /// The parameters that a run lets go of before the change `change`, where
    /// `gone` says so of each use of one but those in other arms.
    fn let_go(
        &self,
        change: &Occ,
        gone: impl Fn(&Occ) -> bool,
        env: &[Slot],
        lf: &Leaf,
    ) -> Vec<usize> {
        let n = self.kernel().def(self.id).arity();
        let from = |own: &Own, key: Key| match own {
            Own::Field(src, ..) | Own::Proj { src, .. } => *src == key,
            Own::Roots(placed) => placed.iter().any(|p| relies_on(&p.root, key)),
            Own::Split(parts) => parts.iter().any(|(_, j)| {
                j.as_ref()
                    .is_ok_and(|placed| placed.iter().any(|p| relies_on(&p.root, key)))
            }),
            Own::Function(_) | Own::Nothing | Own::Given(_) | Own::No(_) | Own::Fails(..) => false,
        };
        (0..n)
            .filter(|&j| {
                let key = (0, j);
                env.get(j).is_some_and(|s| s.key == key)
                    && !lf.held.iter().any(|(k, _)| *k == key)
                    && !env.iter().skip(n).any(|s| from(&s.own, key))
                    && (lf.occs.iter().filter(|u| u.key == key))
                        .all(|u| u.lam == 0 && (other_arm(&change.arms, &u.arms) || gone(u)))
                    && self.surely_read(self.id, j)
            })
            .collect()
    }

    /// The parameters that a run has let go of before the change of argument
    /// `a`, which ends at `cut`, if it was handed them ([`Summary::releases`]):
    /// those of [`Self::dropped`], and those it has only read by then. A field
    /// that holds no array counts as read. `lets_go`: whether the call that
    /// makes the change lets go of a use first.
    fn released(
        &self,
        a: &Term,
        lets_go: impl Fn(&Occ) -> bool,
        cut: usize,
        env: &[Slot],
        lf: &Leaf,
    ) -> Vec<usize> {
        let change =
            (self.variable_path(a)).and_then(|(var, _)| lf.occs.iter().find(|o| o.ptr == ptr(var)));
        let Some(change) = change.filter(|o| o.lam == 0) else {
            return Vec::new();
        };
        let gone = |u: &Occ| {
            lets_go(u) || read_by(u, cut, lf) || u.idx < cut && self.reads_no_array(u.key.1, u)
        };
        self.let_go(change, gone, env, lf)
    }

    /// Whether the use `u` of parameter `j` reads a field that holds no array.
    fn reads_no_array(&self, j: usize, u: &Occ) -> bool {
        let g = self.kernel();
        let mut ty = g.def(self.id).ty().strip_loc();
        for _ in 0..j {
            let Term::Pi(_, _, _, cod, _) = ty else {
                return false;
            };
            ty = cod.strip_loc();
        }
        let Term::Pi(_, _, dom, _, _) = ty else {
            return false;
        };
        let mut ty = dom.strip_loc();
        for field in &u.fields {
            ty = match ty {
                // One with parameters has fields of types that name them.
                Term::Data(d, of) if of.is_empty() && *field != UNNAMED && record(g, *d) => {
                    let Some((_, ty)) = g.env.data(*d).ctors()[0].fields.get(*field) else {
                        return false;
                    };
                    ty.strip_loc()
                }
                _ => return false,
            };
        }
        !u.fields.is_empty() && self.e.holds_nothing(ty, &[])
    }

    /// The variable that `a` is, or is a record's field of, and the fields read,
    /// outermost first.
    fn variable_path<'t>(&self, a: &'t Term) -> Option<(&'t Term, Vec<usize>)> {
        let g = self.kernel();
        let mut fields = Vec::new();
        let mut a = peel(a);
        loop {
            a = match a {
                Term::Var(_) => {
                    fields.reverse();
                    return Some((a, fields));
                }
                Term::Proj(d, j, x) if record(g, *d) => {
                    fields.push(*j);
                    peel(x)
                }
                Term::App(..) => {
                    let (head, args) = crate::time::spine(a);
                    let Term::Def(id) = head else { return None };
                    fields.push(self.projection_field(*id)?);
                    if args.len() != g.def(*id).arity() {
                        return None;
                    }
                    peel(args.last()?.0)
                }
                _ => return None,
            }
        }
    }

    /// Which of the arguments `args` of the call `t` the use `o` is: a variable,
    /// a field of one, or a field of a literal written there.
    fn argument_of(
        &self,
        t: &Term,
        args: &[(&Rc<Term>, stitchwort_core::Icit)],
        o: &Occ,
    ) -> Option<usize> {
        if let Some((_, _, j)) = o.call.filter(|(node, ..)| *node == ptr(t)) {
            return Some(j);
        }
        (args.iter()).position(|(a, _)| {
            self.variable_path(a)
                .is_some_and(|(var, _)| ptr(var) == o.ptr)
        })
    }

    /// The parameters that a change of `path` in the argument `a` relies on
    /// being unshared, where the same call is given the value, or a part of it,
    /// again (`f x x`, `f x.cells x`), and lets go of each of the others before
    /// it makes the change (`lets_go`), as [`Summary::releases`] has it. This
    /// must be the last the caller does with the value: a run then hands the
    /// callee all of them (`given_beside` in `crates/rt/src/borrow.rs`), and the
    /// change is in place. It is charged a copy all the same.
    ///
    /// `None` where it may copy.
    fn beside(
        &self,
        a: &Term,
        path: &[Step],
        lets_go: impl Fn(&Occ) -> bool,
        cut: usize,
        env: &[Slot],
        lf: &Leaf,
    ) -> Option<Vec<usize>> {
        let (var, fields) = self.variable_path(a)?;
        let Term::Var(ix) = var else { return None };
        let level = env.len().checked_sub(ix + 1)?;
        let slot = &env[level];
        let whole: Vec<Step> = (fields.into_iter().map(Step::Field))
            .chain(path.iter().copied())
            .collect();
        let change = lf.occs.iter().find(|o| o.ptr == ptr(var))?;
        if lf.held.iter().any(|(key, _)| *key == slot.key) {
            return None;
        }
        let mut uses = lf.occs.iter().filter(|o| o.key == slot.key);
        let all_gone = uses.all(|o| {
            o.lam == slot.lam
                && (o.ptr == change.ptr
                    || other_arm(&change.arms, &o.arms)
                    || lets_go(o)
                    || read_by(o, cut, lf)
                    || o.idx < cut && disjoint(&o.fields, &whole))
        });
        if !all_gone {
            return None;
        }
        let owned = self.owned_at(level, whole.first(), cut, env, lf).ok()?;
        (follow(owned, &whole, true).ok()?.iter())
            .filter(|p| p.at.first() != Some(&Step::Items))
            .map(|p| match p.root {
                Root::Param(i, _) | Root::Part(i) => Some(i),
                Root::Result(_) | Root::Shared => None,
            })
            .collect()
    }
}

/// What [`An::record`] is told of a change, beside its judgement.
#[derive(Default)]
struct Around {
    /// The parameters the runtime has dropped before it ([`An::dropped`]), and
    /// those it has let go of if it was handed them ([`An::released`]).
    dropped: Vec<usize>,
    released: Vec<usize>,
    /// What the changed value relies on if it is a callback's parameter handed
    /// over from a part ([`An::given`]).
    of: Option<Vec<usize>>,
    /// And if the same call is given it again ([`An::beside`]).
    beside: Option<Vec<usize>>,
}

/// Whether the use `o` of a variable only reads it, and is over by `cut`.
fn read_by(o: &Occ, cut: usize, lf: &Leaf) -> bool {
    match o.read_as.unwrap_or(o.kind) {
        Kind::Borrow(_) => o.idx < cut,
        Kind::Read(call) => lf.end.get(&call).is_some_and(|end| *end < cut),
        _ => false,
    }
}

/// Where the use `o` of a variable, bound inside `closures` closures, puts what
/// it holds: a flow, and what goes there. Nowhere if it only reads the
/// variable. A closure that captures the variable and only reads it goes where
/// functions go; one that may answer with an array of the variable's, where
/// arrays do too.
fn goes_on(o: &Occ, closures: usize, held: Held, lf: &Leaf) -> Option<(usize, Held)> {
    if o.closures > closures {
        let flow = lf.captured_by(o, closures).map_or(0, |(_, flow)| flow);
        let held = if only_read(o, closures, Held::Array, lf) {
            Held::Function
        } else {
            held
        };
        return Some((flow, held));
    }
    let read = matches!(
        o.read_as.unwrap_or(o.kind),
        Kind::Borrow(_) | Kind::Change(_)
    );
    (held == Held::Function || !read).then_some((o.flow, held))
}

/// Whether the use `o` of a variable bound inside `closures` closures takes
/// nothing of it that may hold an array ([`Held::Array`], or [`Held::Given`])
/// out of the closure it is in: it is an argument of a call that answers with a
/// number, say.
fn only_read(o: &Occ, closures: usize, held: Held, lf: &Leaf) -> bool {
    if matches!(
        o.read_as.unwrap_or(o.kind),
        Kind::Borrow(_) | Kind::Change(_) | Kind::Read(_)
    ) {
        return true;
    }
    let out = lf.captured_by(o, closures).map_or(0, |(_, flow)| flow);
    let mut at = o.flow;
    while at != out && at != 0 {
        let flow = &lf.flows[at];
        if !flow.may_hold(held) {
            return true;
        }
        if flow.to != To::Outer {
            return false;
        }
        at = flow.outer;
    }
    false
}

/// What a function of type `ty` answers with once given `n` arguments.
fn answer_type(ty: &Term, n: usize) -> Option<&Term> {
    (0..n).try_fold(ty.strip_loc(), |ty, _| match ty {
        Term::Pi(_, _, _, to, _) => Some(to.strip_loc()),
        _ => None,
    })
}

/// Whether a use in the `case` arms `there` can't happen together with one
/// in `here`: they are in different arms of one `case`.
fn other_arm(here: &[(usize, usize)], there: &[(usize, usize)]) -> bool {
    here.iter()
        .any(|(c, i)| there.iter().any(|(c2, i2)| c == c2 && i != i2))
}

/// Whether `root` is, or may be, part of parameter `key`, `(0, i)`.
fn relies_on(root: &Root, key: Key) -> bool {
    key.0 == 0
        && match root {
            Root::Param(i, _) | Root::Part(i) => *i == key.1,
            Root::Result(_) => false,
            Root::Shared => true,
        }
}

/// The innermost location over the body of the lambda `t`: the last one
/// on the way down through its locations, annotations and lambdas, or
/// `outer`. A call at the body's top is keyed by it, as the counter keys it
/// (a closure keeps the span around the lambda).
pub(crate) fn innermost_span(t: &Term, outer: Option<Span>) -> Option<Span> {
    let mut span = outer;
    let mut t = t;
    loop {
        match t {
            Term::Loc(s, x) => {
                span = Some(*s);
                t = x;
            }
            Term::Ann(x, _) | Term::Lam(_, _, x, _) => t = x,
            _ => return span,
        }
    }
}

/// `t` with locations and annotations peeled.
fn peel(t: &Term) -> &Term {
    let mut t = t;
    while let Term::Loc(_, x) | Term::Ann(x, _) = t {
        t = x;
    }
    t
}

/// The first lambda of a chain, locations peeled: the node its parameters'
/// keys are made from, the same in both phases.
fn lambda_node(t: &Term) -> &Term {
    peel(t)
}

/// Whether `d` is a record: one constructor, with projections.
fn record(g: &stitchwort_core::Kernel, d: DataId) -> bool {
    let data = g.env.data(d);
    data.eta() && data.ctors().len() == 1
}

/// Whether `path` goes through a constructor that isn't a record's.
pub(crate) fn through_ctor(path: &[Step]) -> bool {
    path.iter().any(|s| matches!(s, Step::Ctor(..)))
}

/// What a judgement relies on, as sources a caller can check, each where it
/// sits in the value judged, or `None`. A callback's result cut off where
/// it was placed ([`Placed`]) has no exact position and fails.
fn sources_of(judged: Judged) -> Option<Sources> {
    let roots = judged.ok()?;
    roots
        .into_iter()
        .map(|Placed { at, root, exact }| match root {
            Root::Param(i, p) if p.is_empty() => Some((at, Source::Param(i))),
            Root::Result(k) if exact => Some((at, Source::Result(k))),
            Root::Part(i) if at.contains(&Step::Items) => Some((at, Source::Within(i))),
            Root::Shared => Some((at, Source::Shared)),
            _ => None,
        })
        .collect()
}

/// `sources`, sitting in a larger value at `prefix`: or `None` when one
/// would sit past [`MAX_PLACE`] (see [`Sources`]).
fn placed_sources(prefix: &[Step], sources: Sources) -> Option<Sources> {
    sources
        .into_iter()
        .map(|(at, source)| {
            let mut whole = prefix.to_vec();
            whole.extend(at);
            if prefix.contains(&Step::Items) {
                whole.truncate(prefix.len());
                return Some((whole, Source::Shared));
            }
            (whole.len() <= MAX_PLACE).then_some((whole, source))
        })
        .collect()
}

/// A lambda applied where it is written, to one argument (`(x => body) v`,
/// which `v |> (x => body)` is too): it runs as `let x := v; body`.
struct Applied<'t> {
    value: &'t Rc<Term>,
    /// The value's type, where the lambda is annotated.
    ty: Option<&'t Rc<Term>>,
    key: Key,
    body: &'t Term,
    mark: ProofMark,
}

/// The function of the application `t`, as written: with its locations.
pub(crate) fn applied_function(t: &Term) -> &Term {
    let mut t = t;
    loop {
        t = match peel(t) {
            Term::App(f, _, _) => f,
            _ => return t,
        };
    }
}

fn applied(t: &Term) -> Option<Applied<'_>> {
    let (head, args) = crate::time::spine(t);
    match (head, &args[..]) {
        (Term::Lam(_, _, body, mark), [(value, _)]) => Some(Applied {
            value,
            ty: match applied_function(t).strip_loc() {
                Term::Ann(_, ty) => match ty.strip_loc() {
                    Term::Pi(_, _, from, _, _) => Some(from),
                    _ => None,
                },
                _ => None,
            },
            key: (ptr(head), 0),
            body,
            mark: *mark,
        }),
        _ => None,
    }
}

/// A row eliminator's call, as the runtimes run it at the pure row
/// (`Env::row_glue`): `bindIn row comp (x => body)` is `let x := comp;
/// body`, and `doneIn row v` is `v`.
enum Glue<'t> {
    Let(&'t Term, &'t Term, &'t Term),
    Value(&'t Term),
    Other,
}

fn glue_parts<'t>(
    glue: stitchwort_core::env::RowGlue,
    args: &[(&'t Rc<Term>, stitchwort_core::Icit)],
) -> Glue<'t> {
    use stitchwort_core::env::RowGlue;
    let Some((last, _)) = args.last() else {
        return Glue::Other;
    };
    match glue {
        RowGlue::Last => Glue::Value(last),
        RowGlue::Bind if args.len() >= 2 => {
            let comp = &**args[args.len() - 2].0;
            let next = peel(last);
            match next {
                Term::Lam(_, _, body, _) => Glue::Let(comp, next, body),
                _ => Glue::Other,
            }
        }
        RowGlue::Bind => Glue::Other,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A part of a split value that has no entry is shared; a new one has an
    /// entry, relying on nothing (SW-8590). Nothing builds a split value
    /// without one of its parts, so no program reaches this.
    #[test]
    fn a_part_nothing_was_said_of_is_shared() {
        let parts = [(Step::Field(0), Ok(Vec::new()))];
        assert!(split_roots(&parts, Some(&Step::Field(0))).is_ok());
        assert!(split_roots(&parts, None).is_ok());
        for step in [Step::Field(1), Step::Ctor(0, 0), Step::Items] {
            assert!(
                split_roots(&parts, Some(&step)).is_err(),
                "a use of {step:?} was taken as unshared"
            );
        }
    }
}
