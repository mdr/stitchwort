//! `L-SPLIT-TRANSACTION`: a definition that reads something others may change
//! meanwhile, and then writes it on the strength of what it read, with
//! nothing making the two one step. Two requests that both read "the room is
//! free" then both book it.
//!
//! What is shared is a library's to say, with three marks that name it
//! (`attributes.rs`): `@[shared.read "the database"]` on the functions every
//! read goes through, `@[shared.write "the database"]` on those every write
//! does, and `@[shared.whole "the database"]` on the one that runs a
//! computation as one step. The compiler knows no library function by name.
//!
//! The hint is found in the checked terms, so it sees through helper
//! functions, whatever namespace they are in. Each definition is summed up
//! once ([`Summary`]), by a walk that carries, for every value, what it rests
//! on ([`Rests`]): a read, or the definition's own parameters. A write *rests
//! on* a read when an argument of it was worked out from the read, when it is
//! in a branch the read chose, or when it comes after a computation that may
//! have stopped (`Throw`, `Fail`) because of the read. A write that doesn't
//! rest on the read is left alone: it does the same whatever was read.
//!
//! Inside a whole that reads for itself, nothing is reported: it looked again.
//! So too for a function it was given to run on what it read. A whole that only
//! writes is one write.
//!
//! A helper whose every use in its namespace is inside a whole is left alone
//! too. One that nothing in its namespace runs, and that other namespaces can
//! import, is theirs to run in a whole ([`Verdict::Callers`]): it is kept in a
//! table (`split_handed`), and the hint comes in the namespace that runs it
//! outside a whole, naming it. So for a helper that only such a definition
//! runs. A definition that answers the ability itself, as `main` does, has no
//! caller that could make its write whole, nor has one in a file on its own.
//!
//! A function that answers the reads and writes itself, and can do nothing
//! outside itself (its result performs no ability, such as `IO`, that it could
//! reach a database with), runs what it is given on a model. What is read there
//! is no read of what is shared, so nothing done with its answer is reported,
//! unless the computation was given something a real read found: the answer
//! rests on that ([`Seen::captured`]). The computation it is given is still
//! reported for what it does by itself.
//!
//! What a function marked `@[shared.apart]` is given to run, it runs for
//! others, later and each by itself: a server runs its handler so for every
//! request. A check made before the server starts, which only decides whether
//! it starts, is not a read that the requests' writes rest on: requests come
//! any number of times after it, so no whole could hold the two. A value read
//! before it and used in a handler still is, and a handler's own reads and
//! writes are looked at as anywhere ([`Does::apart`]). The hint for such a
//! value says to read it again where the write is, and is always at the
//! definition itself ([`Apart::Handler`]). So is the hint for a write made once
//! the server has stopped, of what was read before it started ([`Apart::Server`]).
//! The mark is needed
//! because nothing else tells a server from a function that tries a write
//! again until it succeeds, where the check before it does matter.
//!
//! Not seen: what a loop's earlier rounds read; an interface's method; a
//! function kept in a record or a list and called from there; a write that
//! rests on an earlier write's answer; an operation performed without the
//! marked functions; two reads that should agree.

use std::collections::BTreeMap;
use std::rc::Rc;

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::registry::Builtin;
use stitchwort_core::{DataId, DefId, Icit, Term};
use stitchwort_syntax::ast::{Attribute, Decl};
use stitchwort_syntax::{Diagnostic, Span};

use crate::attributes::{SHARED_APART, SHARED_READ, SHARED_WHOLE, SHARED_WRITE};
use crate::lint::{ALLOW, SPLIT_TRANSACTION, allow_unused, by_name};
use crate::project::SourceUnit;
use crate::{Elaborator, Global};

/// How deeply terms and helpers are followed; what is nested deeper counts
/// as doing nothing.
const DEPTH: usize = 600;

/// The functions that run one computation and then another given its answer:
/// their last two explicit arguments.
const THEN: [Builtin; 8] = [
    Builtin::Bind,
    Builtin::BindIn,
    Builtin::BindD,
    Builtin::BindDv,
    Builtin::BindAlways,
    Builtin::BindAlwaysIn,
    Builtin::BindAlwaysD,
    Builtin::BindAlwaysDv,
];

/// A call that reads or writes, where the definition walked makes it.
#[derive(Clone, Copy)]
struct Site {
    callee: DefId,
    span: Option<Span>,
    /// Whether it is in what a function marked `@[shared.apart]` runs.
    served: bool,
    /// How many times such a function has been run before it, one after another.
    after: u32,
}

/// What keeps a read and a write from being one step whoever runs them.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Apart {
    Nothing,
    /// The write is made by what a function marked `@[shared.apart]` runs, and
    /// the read before that.
    Handler,
    /// Such a function runs between the two.
    Server,
}

/// A write that rests on a read, the two not one step.
#[derive(Clone, Copy)]
struct Split {
    read: Site,
    write: Site,
    apart: Apart,
}

impl Split {
    fn new(read: Site, write: Site) -> Split {
        Split {
            read,
            write,
            apart: if write.served && !read.served {
                Apart::Handler
            } else if write.after > read.after {
                Apart::Server
            } else {
                Apart::Nothing
            },
        }
    }
}

/// What a value or a choice was worked out from.
#[derive(Clone, Default)]
struct Rests {
    read: Option<Site>,
    /// The definition's own parameters, by position.
    params: u64,
    /// A parameter of a lambda, which whoever runs the lambda gives it.
    handed: bool,
}

impl Rests {
    fn add(&mut self, other: &Rests) {
        self.handed |= other.handed;
        self.read = self.read.or(other.read);
        self.params |= other.params;
    }

    fn with(&self, other: &Rests) -> Rests {
        let mut both = self.clone();
        both.add(other);
        both
    }
}

/// What running a computation does.
#[derive(Clone, Default)]
struct Does {
    reads: Option<Site>,
    writes: Option<Site>,
    /// What its writes rest on.
    writes_on: Rests,
    /// A write made by what a function marked `@[shared.apart]` runs, and what
    /// it was given: what only decides whether that function is run is not
    /// among it.
    apart: Option<Site>,
    apart_on: Rests,
    /// Whether it runs a function so marked.
    serves: bool,
    /// Whether it may stop: perform an operation nothing resumes.
    stops: bool,
    /// What whether it stops rests on.
    stops_on: Rests,
    /// The parameters it runs, or hands on: what that rests on, and whether
    /// it is always inside a whole.
    runs: BTreeMap<u32, (Rests, bool)>,
    split: Option<Split>,
    /// A call of a definition of another namespace that left it to its
    /// callers to make its write one step with its read, outside a whole.
    handed: Option<Site>,
}

impl Does {
    /// Does `other` too.
    fn add(&mut self, other: &Does) {
        self.reads = self.reads.or(other.reads);
        self.writes = self.writes.or(other.writes);
        self.writes_on.add(&other.writes_on);
        self.apart = self.apart.or(other.apart);
        self.apart_on.add(&other.apart_on);
        self.serves |= other.serves;
        self.stops |= other.stops;
        self.stops_on.add(&other.stops_on);
        for (param, (on, whole)) in &other.runs {
            let entry = self.runs.entry(*param).or_insert((Rests::default(), true));
            entry.0.add(on);
            entry.1 &= whole;
        }
        self.split = self.split.or(other.split);
        self.handed = self.handed.or(other.handed);
    }

    /// It is done only if, or after, something that rests on `on`.
    fn under(&mut self, on: &Rests) {
        if let Some(write) = self.writes {
            self.writes_on.add(on);
            if let Some(read) = on.read {
                self.split = self.split.or(Some(Split::new(read, write)));
            }
        }
        if self.stops {
            self.stops_on.add(on);
        }
        for (rests, _) in self.runs.values_mut() {
            rests.add(on);
        }
    }

    /// [`Does::under`], where its lambdas' parameters may be what `on` rests on.
    fn given(&mut self, on: &Rests) {
        self.under(on);
        if self.apart_on.handed
            && let Some(write) = self.apart
        {
            self.apart_on.add(on);
            if let Some(read) = on.read {
                let apart = Apart::Handler;
                self.split = (self.split).or(Some(Split { read, write, apart }));
            }
        }
    }

    /// It is run for others, later and each time by itself, and what stops it
    /// stops nothing else.
    fn run_apart(&mut self) {
        self.apart = self.apart.or(self.writes.take());
        self.apart_on.add(&std::mem::take(&mut self.writes_on));
        self.stops = false;
        self.stops_on = Rests::default();
    }

    /// It is done as one step.
    fn as_whole(&mut self) {
        self.handed = None;
        if self.reads.is_some() {
            self.writes = None;
            self.writes_on = Rests::default();
            self.apart = None;
            self.apart_on = Rests::default();
            self.split = None;
        }
        for (rests, whole) in self.runs.values_mut() {
            // As for its own writes: what is run on what this whole read is
            // the same step.
            if self.reads.is_some() {
                *rests = Rests::default();
            }
            *whole = true;
        }
    }
}

/// A term as the walk sees it: what its value rests on (a computation's:
/// its answer), and what running it does.
#[derive(Clone, Default)]
struct Seen {
    rests: Rests,
    does: Does,
    /// Where running it reads, and it may be run on a model or has a name:
    /// what `rests` would be if those reads found nothing out. Read with
    /// [`Seen::captured`].
    unread: Rests,
}

impl Seen {
    /// What its value rests on besides what running it reads.
    fn captured(&self) -> &Rests {
        if self.does.reads.is_some() {
            &self.unread
        } else {
            &self.rests
        }
    }

    fn add(&mut self, other: &Seen) {
        self.unread = self.captured().with(other.captured());
        self.rests.add(&other.rests);
        self.does.add(&other.does);
    }
}

/// A definition seen from outside, its parameters standing for themselves.
type Summary = Rc<Seen>;

/// What a definition's type says of a call of it.
#[derive(Clone, Copy)]
struct Kind {
    /// It may perform the shared ability, so its body is walked.
    shares: bool,
    /// It answers that ability for the computation it is given.
    answers: bool,
    /// Its own row names an ability with operations that are resumed.
    acts: bool,
    /// It may stop.
    stops: bool,
    /// Its row has a variable, so it may do what its caller's row says.
    open: bool,
}

struct Walk<'e> {
    e: &'e Elaborator,
    /// What is shared, by the name the marks give it.
    what: String,
    /// The marked definitions, for what is looked for.
    marks: HashMap<DefId, &'static str>,
    /// The definitions marked `@[shared.apart]`.
    apart: HashSet<DefId>,
    /// The operations of the abilities the marked definitions perform, those
    /// that can be resumed.
    shared: HashSet<DataId>,
    /// The operations of every ability that can be resumed, `IO` among them.
    resumed: HashSet<DataId>,
    /// The operations of the abilities that only stop.
    stopping: HashSet<DataId>,
    then: HashSet<DefId>,
    /// What a row with a variable is written with.
    open_rows: HashSet<DefId>,
    kinds: HashMap<DefId, Kind>,
    summaries: HashMap<DefId, Summary>,
    /// The definitions being summed up, the innermost last.
    open: Vec<DefId>,
    /// The helpers being walked where they are called.
    inlined: Vec<DefId>,
    /// Whether the walk is inside a whole.
    whole: bool,
    /// Whether the walk is of what a model runs, for what that captured: a
    /// read in it finds nothing out.
    played: bool,
    /// Whether the walk is of what is given to a model to run.
    modelled: bool,
    /// Whether the walk is of what a function marked `@[shared.apart]` is
    /// given to run. Its lambdas are given what comes later, not what was read
    /// before.
    serving: bool,
    /// How many times such a function has been run before what is walked.
    after: u32,
    /// Each definition's uses, but for a model's: the user, and whether
    /// inside a whole.
    uses: HashMap<DefId, Vec<(DefId, bool)>>,
}

/// Who can make a definition's write one step with the read it rests on.
enum Verdict {
    /// Its namespace always runs it inside a whole. Another that runs these,
    /// itself or what runs it, has to as well.
    Whole(Vec<DefId>),
    /// Those who run these definitions from another namespace, and nobody in
    /// this one.
    Callers(Vec<DefId>),
    /// Nobody but the definition.
    Itself,
}

impl Elaborator {
    /// The `L-SPLIT-TRANSACTION` hints of a module's files, once everything
    /// in them has been checked, and the definitions left to their callers
    /// noted for the namespaces that import this one. A definition with an
    /// error has no body, so an `@[allow]` that allows nothing is reported
    /// only if `all_checked`.
    pub(crate) fn split_transactions(
        &mut self,
        files: &[SourceUnit],
        all_checked: bool,
    ) -> Vec<Diagnostic> {
        // A namespace's own table row is written with the hints off too: it
        // is what a later namespace's hints read.
        let importable = self.unit.module.namespace.is_some();
        if !self.lints_on() && !importable {
            return Vec::new();
        }
        let (found, handed) = self.split_transactions_in(files, all_checked, importable);
        for (id, row) in handed {
            (self.tables.split_handed).insert(&self.session.owners, id, row);
        }
        if self.lints_on() { found } else { Vec::new() }
    }

    /// [`Self::split_transactions`], and the rows for `split_handed`.
    fn split_transactions_in(
        &self,
        files: &[SourceUnit],
        all_checked: bool,
        importable: bool,
    ) -> (Vec<Diagnostic>, BTreeMap<DefId, (String, String)>) {
        let mut whats: Vec<&String> = (self.tables.shared_marks.iter())
            .filter(|(_, (mark, _))| mark != SHARED_APART)
            .map(|(_, (_, what))| what)
            .collect();
        whats.sort();
        whats.dedup();
        let mut declared: Vec<(DefId, Span, &[Attribute])> = Vec::new();
        for decl in files.iter().flat_map(|f| &f.module.decls) {
            if let Decl::Signature {
                name,
                theorem: false,
                instance: false,
                synonym: false,
                syntax_error: None,
                attrs,
                ..
            } = decl
                && let Some((Global::Def(id), _)) = self.named(&name.text)
            {
                declared.push((*id, name.span, attrs));
            }
        }
        let mut found = Vec::new();
        let mut handed: BTreeMap<DefId, (String, String)> = BTreeMap::new();
        let mut fired: HashSet<DefId> = HashSet::default();
        let allows: HashSet<DefId> = (declared.iter())
            .filter(|(_, _, attrs)| allowed(attrs).is_some())
            .map(|(id, ..)| *id)
            .collect();
        for what in whats {
            let mut walk = Walk::new(self, what);
            for (id, ..) in &declared {
                walk.summary(*id);
            }
            for (id, at, attrs) in &declared {
                let Some(does) = walk.summaries.get(id).map(|s| s.does.clone()) else {
                    continue;
                };
                if (does.split.is_none() && does.handed.is_none()) || walk.marks.contains_key(id) {
                    continue;
                }
                let verdict = match does.split {
                    // No caller can put it in a whole either.
                    Some(split) if split.apart != Apart::Nothing => Verdict::Itself,
                    _ => walk.verdict(*id, importable),
                };
                if !matches!(verdict, Verdict::Whole(_)) {
                    fired.insert(*id);
                }
                if allowed(attrs).is_some() {
                    continue;
                }
                match (verdict, does.split, does.handed) {
                    (Verdict::Whole(_), ..) if !importable => {}
                    (Verdict::Whole(runs) | Verdict::Callers(runs), split, by) => {
                        let culprit = match (split, by) {
                            (None, Some(site)) => self.split_culprit(site.callee),
                            _ => self.ev().def(*id).path().to_string(),
                        };
                        for run in runs {
                            if allows.contains(&run) {
                                fired.insert(run);
                            } else {
                                handed
                                    .entry(run)
                                    .or_insert_with(|| (what.clone(), culprit.clone()));
                            }
                        }
                    }
                    (_, Some(split), _) => {
                        found.push(self.split_hint(&walk, what, (*id, *at), split));
                    }
                    (_, None, Some(site)) => {
                        found.push(self.handed_hint(&walk, what, (*id, *at), site));
                    }
                    (_, None, None) => {}
                }
            }
        }
        for (id, _, attrs) in &declared {
            if all_checked
                && let Some((name, at)) = allowed(attrs)
                && !fired.contains(id)
            {
                found.push(allow_unused(name, at));
            }
        }
        (found, handed)
    }

    /// The definition that reads and then writes, of those `id` left to its
    /// callers runs: itself, or one it calls.
    fn split_culprit(&self, id: DefId) -> String {
        (self.tables.split_handed.get(&id)).map_or_else(
            || self.ev().def(id).path().to_string(),
            |(_, culprit)| culprit.clone(),
        )
    }

    /// The hint for `id`, which runs what another namespace left to its
    /// callers, at `site`.
    fn handed_hint(
        &self,
        walk: &Walk,
        what: &str,
        (id, at): (DefId, Span),
        site: Site,
    ) -> Diagnostic {
        let g = self.ev();
        let culprit = self.split_culprit(site.callee);
        let mut d = Diagnostic::warning(
            SPLIT_TRANSACTION,
            format!(
                "`{}` runs `{culprit}`, which changes {what} because of what it read there, and \
                 somebody else may change it in between",
                g.def(id).name()
            ),
        );
        let place = site.span.filter(|s| s.file == at.file).unwrap_or(at);
        let label = if **g.def(site.callee).path() == *culprit {
            "run here".to_string()
        } else {
            format!("`{}` runs it", g.def(site.callee).name())
        };
        d = d.with_label(place, label);
        if let Some(whole) = walk.whole_name() {
            d = d.with_note(format!(
                "run it in a `{whole} (() => …)`, here or where it is written: then nobody comes \
                 between its read and its write"
            ));
            if walk.does_more(site.callee) {
                d = d.with_note(look_again(whole));
            }
        }
        d.with_note(format!(
            "if the write is right whatever others did meanwhile, say why at `{culprit}`: \
             `@[allow \"split-transaction\"] -- why`"
        ))
    }

    fn split_hint(
        &self,
        walk: &Walk,
        what: &str,
        (id, at): (DefId, Span),
        Split { read, write, apart }: Split,
    ) -> Diagnostic {
        let g = self.ev();
        let own = |site: Site| site.span.filter(|s| s.file == at.file && *s != at);
        let mut d = Diagnostic::warning(
            SPLIT_TRANSACTION,
            format!(
                "`{}` changes {what} because of what it read there, and somebody else may change \
                 it in between",
                g.def(id).name()
            ),
        );
        let (reader, writer) = (g.def(read.callee).name(), g.def(write.callee).name());
        d = match own(write) {
            Some(span) => d.with_label(
                span,
                format!("written here (`{writer}`): what `{reader}` found may no longer be so"),
            ),
            None => d.with_label(at, format!("`{reader}` reads, and then `{writer}` writes")),
        };
        if let Some(span) = own(read).filter(|s| Some(*s) != own(write)) {
            d = d.with_label(span, "read here");
        }
        if let Some(whole) = walk.whole_name() {
            d = d.with_note(match apart {
                Apart::Handler => format!(
                    "the handler runs later, any number of times, so no `{whole}` can hold this \
                     read and its write: read it again in the handler, in one `{whole} (() => …)` \
                     with the write, and go by what was found there"
                ),
                Apart::Server => format!(
                    "the server runs between the two, and its requests change {what} meanwhile, so \
                     no `{whole}` can hold both: read it again once the server has stopped, in one \
                     `{whole} (() => …)` with the write, and go by what was found there"
                ),
                Apart::Nothing => format!(
                    "put the read and the write in one `{whole} (() => …)`: then nobody comes \
                     between them. If a caller has one already, one here too does no harm"
                ),
            });
            if apart == Apart::Nothing && walk.does_more(id) {
                d = d.with_note(look_again(whole));
            }
        }
        let right = if apart == Apart::Handler {
            "if what was read can't change while the program runs, or the write is right whatever \
             others did meanwhile, say why: `@[allow \"split-transaction\"] -- why`"
        } else {
            "if the write is right whatever others did meanwhile, say why: \
             `@[allow \"split-transaction\"] -- why`"
        };
        d.with_note(right)
    }

    /// The marked definition that runs a computation as one step by calling
    /// `inner` with its own parameters, all of them and in order, if there
    /// is one: a goal about code without a call of it has no `inner` to
    /// find, and `inner` applied to some arguments is what a program writes
    /// as this one applied to them.
    ///
    /// The mark is what makes that so. Without it such a definition may be
    /// one name of several for a function met under its own: `Random.run`
    /// is `State.run`, and `Int.toRat` is `Rat.ofInt`.
    pub(crate) fn whole_over(&self, inner: DefId) -> Option<DefId> {
        let g = self.ev();
        (self.tables.shared_marks.iter())
            .filter(|(_, (mark, _))| mark == SHARED_WHOLE)
            .map(|(id, _)| *id)
            .find(|id| {
                g.def(*id).computing_body().is_some_and(|body| {
                    let mut term: &Term = body.strip_loc();
                    let mut params = 0;
                    while let Term::Lam(_, _, under, _) = term {
                        term = under.strip_loc();
                        params += 1;
                    }
                    let (head, args) = term.spine();
                    matches!(head, Term::Def(d) if *d == inner)
                        && args.len() == params
                        && (args.iter().enumerate()).all(|(k, arg)| {
                            matches!(arg.strip_loc(), Term::Var(i) if *i == params - 1 - k)
                        })
                })
            })
    }
}

/// What to do where the read and the write can't be in one `whole`.
fn look_again(whole: &str) -> String {
    format!(
        "where something has to come between them that can't be inside `{whole}`, such as a call \
         to another service, read again inside the `{whole}` that writes, and write only if what \
         was found still holds"
    )
}

/// The name and place of an `@[allow "split-transaction"]` among `attrs`.
fn allowed(attrs: &[Attribute]) -> Option<(&str, Span)> {
    (attrs.iter())
        .filter(|a| a.name.text == ALLOW)
        .find_map(|a| {
            let (text, _) = a.arg.as_ref()?;
            by_name(text)
                .is_some_and(|l| l.code == SPLIT_TRANSACTION)
                .then_some((text.as_str(), a.span))
        })
}

impl<'e> Walk<'e> {
    fn new(e: &'e Elaborator, what: &str) -> Walk<'e> {
        let mut marks = HashMap::default();
        let mut apart = HashSet::default();
        for (id, (mark, of)) in e.tables.shared_marks.iter() {
            if mark == SHARED_APART {
                apart.insert(*id);
            } else if of == what {
                let mark = [SHARED_READ, SHARED_WRITE, SHARED_WHOLE]
                    .into_iter()
                    .find(|m| m == mark);
                marks.insert(*id, mark.expect("only these are filed"));
            }
        }
        let g = e.ev();
        let mut resumed = HashSet::default();
        let mut stopping = HashSet::default();
        for ability in e.tables.abilities.iter() {
            if ability.order.resumes {
                resumed.insert(ability.op_data);
            } else {
                stopping.insert(ability.op_data);
            }
        }
        let mut shared = HashSet::default();
        for id in marks.keys() {
            mentioned(g.def(*id).ty(), &resumed, &mut shared);
        }
        let registry = g.env.registry();
        resumed.extend(registry.data(Builtin::Io));
        Walk {
            e,
            what: what.to_string(),
            marks,
            apart,
            shared,
            resumed,
            stopping,
            then: THEN.iter().filter_map(|b| registry.def(*b)).collect(),
            open_rows: [Builtin::RowOp, Builtin::CompIn, Builtin::CompD]
                .iter()
                .filter_map(|b| registry.def(*b))
                .collect(),
            kinds: HashMap::default(),
            summaries: HashMap::default(),
            open: Vec::new(),
            inlined: Vec::new(),
            whole: false,
            played: false,
            modelled: false,
            serving: false,
            after: 0,
            uses: HashMap::default(),
        }
    }

    /// The function that makes a computation one step, by the name to say.
    fn whole_name(&self) -> Option<&str> {
        (self.marks.iter())
            .filter(|(_, mark)| **mark == SHARED_WHOLE)
            .map(|(id, _)| &**self.e.ev().def(*id).name())
            .min()
    }

    /// Whether the result of `id` performs an ability that does something
    /// (not one that only stops) besides using what is shared: a call to
    /// another service, which may have to come between a read and a write.
    fn does_more(&self, id: DefId) -> bool {
        let mut at = self.e.ev().def(id).ty().strip_loc();
        while let Term::Pi(_, _, _, cod, _) = at {
            at = cod.strip_loc();
        }
        at.subterms().any(|(term, _)| {
            matches!(term, Term::Data(d, _) if self.resumed.contains(d) && !self.shared.contains(d))
        })
    }

    /// Who can make the write of `id` one step: found from the uses of it that
    /// are not inside a whole, and of what those are in.
    fn verdict(&mut self, id: DefId, importable: bool) -> Verdict {
        let mut runs = vec![id];
        let mut left = false;
        let mut whole = false;
        let mut next = 0;
        while let Some(&at) = runs.get(next) {
            next += 1;
            // Its caller can't put the ability in a whole: it is answered here.
            if !self.kind(at).shares {
                return Verdict::Itself;
            }
            let uses = self.uses.get(&at).cloned().unwrap_or_default();
            let others = uses.into_iter().filter(|(user, _)| *user != at);
            let mut used = false;
            for (user, inside) in others {
                used = true;
                whole |= inside;
                if !inside && !runs.contains(&user) {
                    runs.push(user);
                }
            }
            left |= !used;
        }
        // Definitions that only run each other are run by nobody here either.
        if whole && !left {
            Verdict::Whole(runs)
        } else if importable {
            Verdict::Callers(runs)
        } else {
            Verdict::Itself
        }
    }

    fn kind(&mut self, id: DefId) -> Kind {
        if let Some(kind) = self.kinds.get(&id) {
            return *kind;
        }
        let g = self.e.ev();
        let mut kind = Kind {
            shares: false,
            answers: false,
            acts: false,
            stops: false,
            open: false,
        };
        let mut given = false;
        let mut ty = g.def(id).ty().clone();
        // A result named by a synonym (`Handler := {Sql Shop} Response`) is
        // looked into, a few deep.
        for _ in 0..8 {
            let mut at = ty.strip_loc();
            while let Term::Pi(_, _, dom, cod, _) = at {
                given |= mentions(dom, &self.shared);
                at = cod.strip_loc();
            }
            kind.shares |= mentions(at, &self.shared);
            kind.acts |= mentions(at, &self.resumed);
            kind.stops |= mentions(at, &self.stopping);
            kind.open |= names(at, &self.open_rows);
            let mut head = at;
            while let Term::App(f, _, _) = head {
                head = f.strip_loc();
            }
            let Term::Def(synonym) = head else { break };
            let Some(body) = g.def(*synonym).computing_body() else {
                break;
            };
            let mut inner = body.strip_loc();
            while let Term::Lam(_, _, b, _) = inner {
                inner = b.strip_loc();
            }
            if kind.shares || !matches!(inner, Term::Pi(..) | Term::App(..) | Term::Data(..)) {
                break;
            }
            let inner = inner.clone();
            ty = inner;
        }
        kind.answers = given && !kind.shares;
        self.kinds.insert(id, kind);
        kind
    }

    /// Whether a call of `id` with `args` answers what is shared on a model: it
    /// can do nothing outside itself, so nor can what it is given to run.
    fn on_model(&self, id: DefId, kind: Kind, args: &[(&Rc<Term>, Icit)]) -> bool {
        if !kind.answers || kind.acts {
            return false;
        }
        if !kind.open {
            return true;
        }
        // Its row has a variable: what this call gives for it says.
        let g = self.e.ev();
        let row = g.env.registry().data(Builtin::Row);
        let mut rows = Vec::new();
        let mut ty = g.def(id).ty().strip_loc();
        for (arg, _) in args {
            let Term::Pi(_, _, dom, cod, _) = ty else {
                break;
            };
            if matches!(dom.strip_loc(), Term::Data(d, _) if Some(*d) == row) {
                rows.push(arg.strip_loc());
            }
            ty = cod.strip_loc();
        }
        !rows.is_empty() && rows.iter().all(|row| self.only_stops(row))
    }

    /// Whether the row `row` is known to have no ability but those that only
    /// stop.
    fn only_stops(&self, row: &Term) -> bool {
        row.subterms().all(|(term, binders)| match term {
            Term::Data(id, _) => !self.resumed.contains(id),
            Term::Var(i) => *i < binders,
            Term::Meta(_) => false,
            _ => true,
        })
    }

    /// Whether `id` is written inside the definition being summed up (a
    /// local `def`), whose hint it then is.
    fn part_of_open(&self, id: DefId) -> bool {
        let g = self.e.ev();
        self.open.last().is_some_and(|top| {
            (g.def(id).path().strip_prefix(&**g.def(*top).path()))
                .is_some_and(|r| r.starts_with('.'))
        })
    }

    fn summary(&mut self, id: DefId) -> Summary {
        if let Some(summary) = self.summaries.get(&id) {
            return summary.clone();
        }
        let Some(body) = self.e.ev().def(id).computing_body().cloned() else {
            return Summary::default();
        };
        if self.open.len() > 64 {
            return Summary::default();
        }
        let whole = std::mem::replace(&mut self.whole, false);
        let played = std::mem::replace(&mut self.played, false);
        let modelled = std::mem::replace(&mut self.modelled, false);
        let serving = std::mem::replace(&mut self.serving, false);
        let after = std::mem::replace(&mut self.after, 0);
        let inlined = std::mem::take(&mut self.inlined);
        self.open.push(id);
        self.summaries.insert(id, Summary::default());
        // A definition that calls itself is walked again with what the last
        // walk found, until that adds nothing.
        for _ in 0..4 {
            let mut env = Vec::new();
            let mut term: &Term = body.strip_loc();
            while let Term::Lam(_, _, inner, _) = term {
                let param = env.len() as u32;
                let mut seen = Seen::default();
                if param < 64 {
                    seen.rests.params = 1 << param;
                    seen.does.runs.insert(param, (Rests::default(), true));
                }
                env.push(seen);
                term = inner.strip_loc();
            }
            let now = Rc::new(self.see(term, &mut env, &Rests::default(), None, 0));
            let before = self.summaries.insert(id, now.clone()).unwrap_or_default();
            if same(&before, &now) {
                break;
            }
        }
        self.open.pop();
        self.inlined = inlined;
        self.whole = whole;
        self.played = played;
        self.modelled = modelled;
        self.serving = serving;
        self.after = after;
        self.summaries[&id].clone()
    }

    /// The variable `i` of `env`, as this walk sees it.
    fn variable(&self, env: &[Seen], i: usize) -> Seen {
        let mut seen = env[env.len() - 1 - i].clone();
        if self.played {
            seen.rests = seen.captured().clone();
        }
        seen
    }

    /// [`Walk::see`] with [`Seen::captured`] known, which takes a second walk
    /// where running `term` reads. That walk makes no third one inside it.
    fn see_captured(
        &mut self,
        term: &Term,
        env: &mut Vec<Seen>,
        on: &Rests,
        at: Option<Span>,
        depth: usize,
    ) -> Seen {
        // Depth: `see`'s.
        let mut seen = self.see(term, env, on, at, depth);
        if self.played {
            seen.unread = seen.rests.clone();
        } else if seen.does.reads.is_some() {
            self.played = true;
            seen.unread = self.see(term, env, on, at, depth).rests;
            self.played = false;
        }
        seen
    }

    /// `term` in `env` (innermost last), run only if or after something that
    /// rests on `on`, at the source place `at`.
    fn see(
        &mut self,
        term: &Term,
        env: &mut Vec<Seen>,
        on: &Rests,
        at: Option<Span>,
        depth: usize,
    ) -> Seen {
        // Depth: cut at `DEPTH`.
        if depth > DEPTH {
            return Seen::default();
        }
        let depth = depth + 1;
        match term {
            Term::Loc(span, inner) => self.see(inner, env, on, Some(*span), depth),
            Term::Var(i) => {
                let mut seen = self.variable(env, *i);
                seen.does.under(on);
                if !self.whole {
                    for (_, whole) in seen.does.runs.values_mut() {
                        *whole = false;
                    }
                }
                seen
            }
            Term::Def(_) | Term::App(..) => {
                let mut args = Vec::new();
                let mut head = term;
                let mut place = at;
                loop {
                    match head {
                        Term::Loc(span, inner) => {
                            place = place.or(Some(*span));
                            head = inner;
                        }
                        Term::App(f, a, icit) => {
                            args.push((a, *icit));
                            head = f;
                        }
                        _ => break,
                    }
                }
                args.reverse();
                self.call(head, &args, None, env, on, place, depth)
            }
            Term::Lam(_, _, body, _) => {
                let mut given = Seen::default();
                given.rests.handed = !self.serving;
                env.push(given);
                let seen = self.see(body, env, on, at, depth);
                env.pop();
                seen
            }
            Term::Let(_, _, value, body, _, _) => {
                let value = self.see_captured(value, env, &Rests::default(), at, depth);
                env.push(value);
                let seen = self.see(body, env, on, at, depth);
                env.pop();
                seen
            }
            Term::Ctor(data, _, fields) => {
                let mut seen = Seen::default();
                if self.stopping.contains(data) {
                    seen.does.stops = true;
                    seen.does.stops_on.add(on);
                }
                for field in fields {
                    seen.add(&self.see(field, env, on, at, depth));
                }
                seen
            }
            Term::Case(i, _, branches) => {
                let scrutinee = self.variable(env, *i);
                let on = on.with(&scrutinee.rests);
                let mut seen = Seen {
                    rests: scrutinee.rests.clone(),
                    ..Seen::default()
                };
                for branch in branches.iter() {
                    let Some(body) = &branch.body else { continue };
                    let outer = env.len();
                    env.extend(branch.names.iter().map(|_| scrutinee.clone()));
                    seen.add(&self.see(body, env, &on, at, depth));
                    env.truncate(outer);
                }
                seen
            }
            Term::NumCase(i, arms, default) => {
                let rests = self.variable(env, *i).rests;
                let on = on.with(&rests);
                let mut seen = self.see(default, env, &on, at, depth);
                for arm in arms.iter() {
                    seen.add(&self.see(&arm.body, env, &on, at, depth));
                }
                seen.rests.add(&rests);
                seen
            }
            Term::Proj(_, _, inner) | Term::Ann(inner, _) | Term::J(_, inner, _, _) => {
                self.see(inner, env, on, at, depth)
            }
            Term::Quot(_, args, _, _) => {
                let mut seen = Seen::default();
                for arg in args {
                    seen.add(&self.see(arg, env, on, at, depth));
                }
                seen
            }
            Term::Data(..)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Pi(..)
            | Term::Eq(..)
            | Term::Refl
            | Term::Meta(_) => Seen::default(),
        }
    }

    /// A call of `head`, with one more argument `extra` after `args` when the
    /// call is of a function given to a "then".
    #[allow(clippy::too_many_arguments)]
    fn call(
        &mut self,
        head: &Term,
        args: &[(&Rc<Term>, Icit)],
        extra: Option<Seen>,
        env: &mut Vec<Seen>,
        on: &Rests,
        at: Option<Span>,
        depth: usize,
    ) -> Seen {
        // Depth: cut at `DEPTH`, which `see` and this share.
        let Term::Def(id) = head else {
            // A function from the context, or a lambda applied.
            let mut seen = Seen::default();
            for (arg, icit) in args {
                if *icit == Icit::Explicit {
                    seen.add(&self.see_captured(arg, env, on, at, depth));
                }
            }
            if let Some(extra) = extra {
                seen.add(&extra);
            }
            if let Term::Lam(_, _, body, _) = head {
                env.push(seen);
                let body = self.see(body, env, on, at, depth);
                env.pop();
                return body;
            }
            let on = on.with(&seen.rests);
            seen.add(&self.see(head, env, &on, at, depth));
            return seen;
        };
        let id = *id;
        if self.then.contains(&id) {
            let explicit: Vec<&Rc<Term>> = (args.iter())
                .filter(|(_, icit)| *icit == Icit::Explicit)
                .map(|(arg, _)| *arg)
                .collect();
            // `bind comp next`, with `comp` before the proof `holds` where
            // there is one: the first explicit argument that does anything
            // is the computation.
            if let [before @ .., next] = explicit.as_slice() {
                let mut first = Seen::default();
                for arg in before {
                    first.add(&self.see(arg, env, on, at, depth));
                }
                let on = on.with(&first.does.stops_on);
                let answer = Seen {
                    rests: first.rests.clone(),
                    ..Seen::default()
                };
                let after = self.after;
                self.after += u32::from(first.does.serves);
                let rest = self.then_call(next, answer, env, &on, at, depth);
                self.after = after;
                first.does.add(&rest.does);
                return Seen {
                    rests: rest.rests,
                    does: first.does,
                    ..Seen::default()
                };
            }
        }
        let g = self.e.ev();
        let mark = self.marks.get(&id).copied();
        let helper = g.def(id).name().contains('%');
        let apart = self.apart.contains(&id);
        let kind = self.kind(id);
        let summary =
            (!helper && mark.is_none() && !apart && kind.shares).then(|| self.summary(id));
        if let Some(user) = self.open.last().filter(|_| !self.modelled) {
            let of = (*user, self.whole);
            self.uses.entry(id).or_default().push(of);
        }
        let on_model = !helper && mark.is_none() && self.on_model(id, kind, args);
        // What is done on a model is no write of what is shared, whatever
        // chose to do it. What a server runs, it runs whenever it is asked.
        let nothing = Rests::default();
        let args_on = if on_model || apart { &nothing } else { on };
        let mut seen_args = Vec::with_capacity(args.len());
        let modelled = self.modelled;
        self.modelled |= on_model;
        let serving = self.serving;
        self.serving |= apart;
        for (i, (arg, icit)) in args.iter().enumerate() {
            if *icit != Icit::Explicit && !helper {
                seen_args.push(Seen::default());
                continue;
            }
            // A parameter the callee only runs inside a whole.
            let wrapped = summary
                .as_ref()
                .is_some_and(|s| (s.does.runs.get(&(i as u32))).is_some_and(|(_, whole)| *whole));
            let inside = mark == Some(SHARED_WHOLE) || wrapped;
            let outer = self.whole;
            self.whole |= inside;
            // What a helper runs is under its own `match`.
            let mut seen = if on_model || helper {
                self.see_captured(arg, env, args_on, at, depth)
            } else {
                self.see(arg, env, args_on, at, depth)
            };
            self.whole = outer;
            if inside {
                seen.does.as_whole();
            }
            if apart {
                seen.does.run_apart();
            }
            seen_args.push(seen);
        }
        self.modelled = modelled;
        self.serving = serving;
        seen_args.extend(extra);
        let site = Site {
            callee: id,
            span: at,
            served: self.serving,
            after: self.after,
        };
        if let Some(summary) = summary {
            let mut seen = self.applied(&summary, &seen_args, on, site);
            // It answers every `Throw` and `Fail` itself: what comes after
            // comes whatever happened in it.
            if !kind.stops && !kind.open {
                seen.does.stops = false;
                seen.does.stops_on = Rests::default();
            }
            return seen;
        }
        let mut all = Seen::default();
        for arg in &seen_args {
            all.add(arg);
        }
        all.does.serves |= apart;
        match mark {
            Some(SHARED_READ) => {
                if !self.played {
                    all.rests.read = Some(site);
                }
                all.does.reads = Some(site);
                return all;
            }
            Some(SHARED_WRITE) => {
                let on = on.with(&all.rests);
                all.does.writes = Some(site);
                all.does.under(&on);
                all.rests = Rests::default();
                return all;
            }
            Some(_) => return all,
            None => {}
        }
        if helper && !self.inlined.contains(&id) {
            let body = g.def(id).computing_body().cloned();
            if let Some(body) = body {
                self.inlined.push(id);
                let mut inner = Vec::new();
                let mut given = seen_args.into_iter();
                let mut term: &Term = body.strip_loc();
                while let Term::Lam(_, _, b, _) = term {
                    inner.push(given.next().unwrap_or_default());
                    term = b.strip_loc();
                }
                let mut seen = self.see(term, &mut inner, on, at, depth);
                for more in given {
                    seen.add(&more);
                }
                self.inlined.pop();
                return seen;
            }
        }
        // A function that knows nothing of what is shared. What it is given
        // to run may be chosen by, or handed, its other arguments, not by
        // the answer of the computation itself.
        let mut given = Rests::default();
        let mut does = Does::default();
        for (i, arg) in seen_args.iter().enumerate() {
            let mut others = Rests::default();
            for (_, other) in (seen_args.iter().enumerate())
                .filter(|(j, other)| *j != i && other.does.reads.is_none())
            {
                others.add(&other.rests);
            }
            let mut run = arg.does.clone();
            if !on_model && !apart {
                run.given(&others);
            }
            does.add(&run);
            does.serves |= apart;
            if on_model {
                given.add(arg.captured());
            } else if arg.does.reads.is_none() {
                given.add(&arg.rests);
            }
        }
        all.does = does;
        if on_model {
            all.rests = given.clone();
        }
        if kind.answers {
            let split = all.does.split;
            // On a model there is nobody else.
            let handed = all.does.handed.filter(|_| !on_model);
            all.does = Does {
                split,
                handed,
                ..Does::default()
            };
        }
        if kind.stops {
            all.does.stops = true;
            all.does.stops_on.add(&on.with(&given));
        }
        all
    }

    /// The function `next` run on `answer`.
    fn then_call(
        &mut self,
        next: &Term,
        answer: Seen,
        env: &mut Vec<Seen>,
        on: &Rests,
        at: Option<Span>,
        depth: usize,
    ) -> Seen {
        let mut place = at;
        let mut args = Vec::new();
        let mut head = next;
        loop {
            match head {
                Term::Loc(span, inner) => {
                    place = Some(*span);
                    head = inner;
                }
                Term::App(f, a, icit) => {
                    args.push((a, *icit));
                    head = f;
                }
                _ => break,
            }
        }
        args.reverse();
        if let (Term::Lam(_, _, body, _), []) = (head, args.as_slice()) {
            env.push(answer);
            let seen = self.see(body, env, on, place, depth);
            env.pop();
            return seen;
        }
        self.call(head, &args, Some(answer), env, on, place, depth)
    }

    /// Whether `id` is another namespace's definition that reads and then
    /// writes what is looked for, or runs one that does, and leaves it to its
    /// callers to make that one step.
    fn left_to_callers(&self, id: DefId) -> bool {
        (self.e.tables.split_handed.get(&id)).is_some_and(|(what, _)| *what == self.what)
    }

    /// The definition `summary` is of, called at `site` with `args`.
    fn applied(&self, summary: &Seen, args: &[Seen], on: &Rests, site: Site) -> Seen {
        let here = |rests: &Rests| {
            let mut out = Rests {
                read: rests.read.filter(|_| !self.played).map(|_| site),
                params: 0,
                handed: false,
            };
            for (i, arg) in args.iter().enumerate().take(64) {
                if rests.params & (1 << i) != 0 {
                    out.add(&arg.rests);
                }
            }
            out
        };
        let part = self.part_of_open(site.callee);
        let its = &summary.does;
        let mut does = Does {
            reads: its.reads.map(|_| site),
            writes: its.writes.map(|_| site),
            apart: its.apart.map(|_| site),
            serves: its.serves,
            stops: its.stops,
            split: its.split.filter(|_| part),
            handed: (its.handed.filter(|_| part))
                .or_else(|| self.left_to_callers(site.callee).then_some(site)),
            ..Does::default()
        };
        // What its own writes rest on is its own to report; here, only what
        // it was given.
        let given = |rests: &Rests| {
            let mut on = here(rests);
            if rests.read.is_some() && on.read.is_some_and(|r| r.callee == site.callee) {
                on.read = (args.iter().enumerate().take(64))
                    .filter(|(i, _)| rests.params & (1 << i) != 0)
                    .find_map(|(_, a)| a.rests.read);
            }
            on
        };
        let writes_on = given(&its.writes_on);
        does.apart_on = given(&its.apart_on);
        if let (Some(write), Some(read)) = (does.apart, does.apart_on.read) {
            let apart = Apart::Handler;
            does.split = does.split.or(Some(Split { read, write, apart }));
        }
        if does.writes.is_some() {
            let mut own = Does {
                writes: does.writes,
                ..Does::default()
            };
            own.under(&writes_on);
            does.add(&own);
        }
        does.stops_on = here(&its.stops_on);
        does.under(on);
        for (param, (rests, _)) in &its.runs {
            if let Some(arg) = args.get(*param as usize) {
                let mut run = arg.does.clone();
                run.given(&here(rests));
                does.add(&run);
            }
        }
        Seen {
            rests: here(&summary.rests),
            does,
            ..Seen::default()
        }
    }
}

/// Whether two summaries say the same but for where.
fn same(a: &Seen, b: &Seen) -> bool {
    let rests = |r: &Rests| (r.read.is_some(), r.params, r.handed);
    let shape = |s: &Seen| {
        (
            rests(&s.rests),
            s.does.reads.is_some(),
            s.does.writes.is_some(),
            rests(&s.does.writes_on),
            s.does.apart.is_some(),
            rests(&s.does.apart_on),
            s.does.stops,
            rests(&s.does.stops_on),
            s.does.split.map(|split| split.apart as u8),
            s.does.serves,
            s.does.handed.is_some(),
            (s.does.runs.iter())
                .map(|(p, (r, w))| (*p, rests(r), *w))
                .collect::<Vec<_>>(),
        )
    };
    shape(a) == shape(b)
}

/// Whether type `ty` names one of the definitions `of`.
fn names(ty: &Term, of: &HashSet<DefId>) -> bool {
    let mut stack = vec![ty];
    while let Some(term) = stack.pop() {
        match term {
            Term::Def(id) if of.contains(id) => return true,
            Term::Data(_, args) => stack.extend(args.iter().map(|a| &**a)),
            Term::Pi(_, _, a, b, _) | Term::App(a, b, _) | Term::Ann(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Term::Lam(_, _, b, _) | Term::Loc(_, b) => stack.push(b),
            _ => {}
        }
    }
    false
}

/// Whether type `ty` names one of the data types `of`.
fn mentions(ty: &Term, of: &HashSet<DataId>) -> bool {
    let mut found = HashSet::default();
    mentioned(ty, of, &mut found);
    !found.is_empty()
}

/// Adds the data types of `of` that type `ty` names to `found`.
fn mentioned(ty: &Term, of: &HashSet<DataId>, found: &mut HashSet<DataId>) {
    let mut stack = vec![ty];
    while let Some(term) = stack.pop() {
        match term {
            Term::Data(id, args) => {
                if of.contains(id) {
                    found.insert(*id);
                }
                stack.extend(args.iter().map(|a| &**a));
            }
            Term::Pi(_, _, a, b, _) | Term::App(a, b, _) | Term::Ann(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            // A row with a variable holds its abilities so (`Effects.Ops`).
            Term::Ctor(_, _, fields) => stack.extend(fields.iter().map(|f| &**f)),
            Term::Lam(_, _, b, _) | Term::Loc(_, b) => stack.push(b),
            _ => {}
        }
    }
}
