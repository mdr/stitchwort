//! Whole-module scope (docs/proposals/mutual-recursion.md §8.1): every
//! top-level name is visible throughout its module, whatever the order of
//! the declarations.
//!
//! [`Elaborator::elaborate_module`] works in three steps:
//!
//! 1. **Names.** Every top-level name (definitions, data types and their
//!    constructors, abilities and their operations) is entered in the name
//!    table first, as [`Global::Unchecked`], reporting duplicates. Names
//!    without a qualifier first, then the library's imports, then qualified
//!    names (whose qualifier may need the others), then imports of the
//!    module's own namespaces (docs/proposals/namespaces.md §5).
//! 2. **Dependencies.** For each declaration, the module declarations it
//!    refers to: its *free* names, so a pattern variable, a lambda or `let`
//!    binder or an implicit parameter called `f` doesn't make a dependency on
//!    a top-level `f`. A constructor depends on its data type, an operation
//!    on its ability. An `auto` argument is no reference (the procedure that
//!    proves it isn't known yet); a procedure passed explicitly is.
//! 3. **Order.** The declarations are split into strongly connected
//!    components, and checked in dependency order, earliest in the source
//!    first among those whose dependencies are checked. So a module with no
//!    forward references is checked in source order, as before. A component
//!    of several definitions (or one that calls itself) is a group of
//!    definitions that call each other: all their signatures are checked,
//!    then all their bodies, and the kernel admits them together
//!    (`define_group`). A component of several data types is a group of data
//!    types whose constructors mention each other: all their headers are
//!    checked, then all their constructors, and the kernel admits them
//!    together (`define_data_group`). A cycle mixing data types (or
//!    abilities) with definitions, or including an ability, is refused.
//!
//! Instances (docs/proposals/interfaces.md §5.6) are found by type, not by
//! name, so no reference says what uses one. Every other definition and
//! test of the module is checked after every instance of it that doesn't
//! itself depend on that declaration ([`Elaborator::instance_edges`]); and
//! an instance after another one of the module whose interface it mentions
//! or has as a superclass.
//!
//! Untrusted: the kernel refuses a group that refers to an unfinished
//! declaration outside it, so a mistake here can't split a cycle.

use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::rc::Rc;

use crate::kernel;
use stitchwort_core::budget::{COUNTDOWN_OVER, NO_ANSWER};
use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::globals::State;
use stitchwort_core::registry::Builtin;
use stitchwort_core::{DataId, DefId, Icit, Term};
use stitchwort_syntax::ast::{self, BinOp, Clause, Decl, Expr, FailedImport, Module, Pattern};
use stitchwort_syntax::{Diagnostic, FileId, Kind as ErrorKind, Limit, Severity, Span};

use crate::construct_needs::{self, Construct};
use crate::derive_mark::Placeholder;
use crate::project::SourceUnit;
use crate::{BrokenTest, Elaborator, Global, error, goals, interfaces};

/// The public codes the report's filters and de-dups key on (SW-1975).
pub(crate) const FAILED_DEPENDENCY: &str = "E-FAILED-DEPENDENCY";
pub(crate) const USES_FAILED: &str = "E-USES-FAILED";
const AMBIGUOUS: &str = "E-AMBIGUOUS";
const DUPLICATE: &str = "E-DUPLICATE";
const PARSE: &str = "E-PARSE";

thread_local! {
    /// The declaration (or the names of a mutually recursive group) this
    /// thread is checking: still set when a panic unwinds out of it.
    static CHECKING_DECL: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// The declaration this thread was checking when it last panicked (or is
/// checking now), for reporting the panic; `None` if its last check ended
/// normally. The name is as written in its namespace, not qualified.
pub fn declaration_being_checked() -> Option<String> {
    CHECKING_DECL.with(|c| c.borrow().clone())
}

/// Marks a component as being checked until it ends normally.
struct CheckingDecl;

impl CheckingDecl {
    fn enter(name: String) -> CheckingDecl {
        CHECKING_DECL.with(|c| *c.borrow_mut() = Some(name));
        CheckingDecl
    }
}

impl Drop for CheckingDecl {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            CHECKING_DECL.with(|c| *c.borrow_mut() = None);
        }
    }
}

/// What a declaration of the module is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    Data,
    Ability,
    Def,
    Test,
}

/// Where a declaration is in being checked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Status {
    /// Not checked yet.
    Waiting,
    Checked,
    Failed,
    /// Failed without an error: it has an open goal (`?`), or uses
    /// something that has (docs/proposals/lsp-goal-holes.md, D636). To the
    /// kernel it's failed like any other.
    Unfinished,
}

impl Status {
    /// Failed, with errors or unfinished: not checked by the kernel.
    pub(crate) fn failed(self) -> bool {
        matches!(self, Status::Failed | Status::Unfinished)
    }
}

/// What part of a declaration is being elaborated, which decides what a
/// reference to an unchecked declaration of the same component means.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) enum Phase {
    /// A data type's parameters and universe.
    Header,
    /// A data type's constructors.
    Fields,
    /// A definition's signature.
    Signature,
    /// A definition's equations, a test, or anything else.
    #[default]
    Body,
}

/// A reference from one declaration to another.
#[derive(Clone, Debug)]
pub(crate) struct Dep {
    pub item: usize,
    /// Where the name is used.
    pub span: Span,
    /// In a definition's signature, or a data type's parameters or universe.
    pub in_header: bool,
    /// For dot notation, which may not mean this declaration: why it might.
    pub speculative: Option<String>,
}

/// A declaration of the module being elaborated.
#[derive(Clone)]
pub(crate) struct ItemInfo {
    /// Its name, for messages (a test's is its label).
    pub name: String,
    /// Where it's declared: the name.
    pub span: Span,
    /// The index of its first declaration in the module.
    pub position: usize,
    /// Which of the module's files it's in (an index into
    /// [`ModuleState::files`]).
    pub file: usize,
    pub kind: Kind,
    /// `type Name = …`, which may not be recursive (`E-SYNONYM-CYCLE`).
    pub synonym: bool,
    pub deps: Vec<Dep>,
    /// Its strongly connected component.
    pub component: usize,
    pub status: Status,
    /// A definition whose type ends in `Decidable …`: something `auto`
    /// might have used.
    pub decides: bool,
    /// A definition whose written type is a function type, which `W-LAMBDA-SHADOW`
    /// needs to know before the definition is checked.
    pub function: bool,
    /// Declared with `theorem`.
    pub theorem: bool,
    /// Declared with `instance`.
    pub instance: bool,
    /// For an instance: what the head of its type names, as far as names
    /// tell before anything is checked (its interface).
    pub interface: Option<Global>,
    /// For an instance: what the head of the type it's for names (`Item` in
    /// `DecEq Item`), the same way.
    pub head: Option<Global>,
    /// It failed by running out of resources, or by using a declaration
    /// that did.
    pub ran_out: bool,
    /// For a `@[reading]` theorem: its test's function and polarity as
    /// written ([`crate::reading::written_reading`]), known before anything
    /// is checked: uses of the test are ordered after it
    /// (`reading_edges`), and one that can't be says why.
    pub reading: Option<(crate::reading::WrittenHead, bool)>,
}

/// One file of the module being elaborated.
#[derive(Clone)]
pub(crate) struct FileInfo {
    pub id: Option<FileId>,
    /// Its display name, for messages.
    pub name: String,
    /// Its `import`s that didn't parse.
    pub unparsed_imports: Vec<FailedImport>,
}

impl FileInfo {
    /// Whether this is file `at`; a module with no file ids has one file.
    fn is(&self, at: FileId) -> bool {
        self.id.is_none_or(|id| id == at)
    }
}

/// The module being elaborated, and what's being checked in it.
#[derive(Clone, Default)]
pub(crate) struct ModuleState {
    pub items: Vec<ItemInfo>,
    /// The module's files, sorted by display name.
    pub files: Vec<FileInfo>,
    /// The file whose imports name lookup uses while no item is being
    /// elaborated (registering names, the dependency pre-pass).
    pub file: Option<usize>,
    /// The module's namespace, if it has one.
    pub namespace: Option<String>,
    /// In a project: the namespaces this one depends on, in canonical order.
    /// `None` in file mode.
    pub closure: Option<Vec<String>>,
    /// The library files this module's references need, with the files
    /// those need, worked out from the references alone, never from what
    /// happens to be loaded: the files whose decision procedures `auto`
    /// tries (`auto::earlier_candidates`). `None` without a library.
    pub library_reach: Option<std::rc::Rc<std::collections::BTreeSet<usize>>>,
    /// The library definitions (by key) whose generated equations, made on
    /// demand, a check of this module makes whatever else the run checked:
    /// those its references name, and those its `library_reach`'s files and
    /// the namespaces it depends on name: the others' equations aren't
    /// ones it sees (`auto::visible`). `None` without a library.
    pub equation_reach: Option<std::rc::Rc<std::collections::BTreeSet<String>>>,
    /// The first definition and test the module declares.
    pub first_def: usize,
    pub first_test: usize,
    /// The items of the component being checked.
    pub current: Vec<usize>,
    /// The item being elaborated.
    pub item: Option<usize>,
    pub phase: Phase,
    /// The item that declared each definition of this module
    /// ([`ModuleState::note_def`]).
    pub def_items: HashMap<DefId, usize>,
    /// The definitions each item declared: [`Self::def_items`] the other
    /// way round.
    pub item_defs: HashMap<usize, Vec<DefId>>,
    /// The key of every name the module declares.
    pub names: HashSet<String>,
    /// The key of every name the module's declarations write, qualified as
    /// far as they resolve (`Std.Option.None` for `Option.None`): what
    /// `W-CTOR-HIDES` asks about a hidden constructor.
    pub referenced: HashSet<String>,
    /// The open goals' assumptions each unfinished item waits for: it
    /// wasn't checked, because something it computes with is stuck on
    /// them, or it uses what waits for them.
    pub waiting: HashMap<usize, Rc<[DefId]>>,
    /// For each item that failed with errors: the declaration the errors
    /// come from (itself, or what it uses, maybe in another namespace), by
    /// name, and where the first one is reported
    /// ([`Elaborator::note_error_source`]).
    pub error_sources: HashMap<usize, (String, Option<Span>)>,
    /// The key each item declares under, by item.
    pub item_keys: HashMap<usize, String>,
    /// The names of the module's declarations that didn't parse
    /// (`Module::failed`), by key: the name, and where its syntax error is.
    pub parse_failed: HashMap<String, (String, Option<Span>)>,
    /// The items that weren't checked because they use a declaration of
    /// another namespace that failed, directly or through an item that
    /// waits for one: that declaration's key (`E-USES-FAILED`).
    pub waits_elsewhere: HashMap<usize, String>,
    /// Data types (by item) whose `Ord` is derived once their module's own
    /// `DecEq` instance is checked.
    pub ord_after_dec_eq: HashMap<usize, DataId>,
    /// Derivations dropped for running out of resources, to be reported
    /// once the declaration that made them has its status
    /// ([`Elaborator::derived`]).
    pub derive_resource: Vec<Diagnostic>,
    /// For navigation: the names written in the library's tests, which
    /// aren't elaborated (they run under the library test target), with
    /// their files; noted as references once the module is checked.
    pub test_names: Vec<(usize, ast::Name)>,
    /// For navigation: every name written in the module that no variable
    /// around it binds, with its file. Once the module is checked, the ones
    /// that nothing noted are ([`Elaborator::note_untried_names`]).
    pub written_names: Vec<(usize, ast::Name)>,
    /// For navigation: the import items that name the module's own
    /// declarations, each with the key it names; noted as references once
    /// the module is checked ([`Elaborator::note_own_imports`]).
    pub own_imports: Vec<(Span, String)>,
    /// For proof records' keys (`cache::proof_record`): a running hash of
    /// the namespace's imports and of everything checked so far, in check
    /// order, but the proofs of theorems that may have records
    /// ([`Elaborator::note_checked_component`]).
    pub proof_prefix: blake3::Hasher,
    /// The file and position of each component's first item, in check
    /// order: which are written above a theorem is part of its record's key.
    pub checked_at: Vec<(usize, usize)>,
    /// The component being checked, if its proofs may come from a record
    /// or go to one.
    pub proof_pending: Option<Rc<crate::cache::ProofPending>>,
    /// The hash of the component's read list (`cache::shadow`), if one
    /// was found for it and every answer on it held: its proof record is
    /// filed under it.
    pub shadow_hit: Option<crate::cache::Key>,
    /// The items that stand for the instances marks ask for (`@[json]`),
    /// each a placeholder made from the type's attributes (`marks::read`,
    /// `derive_mark.rs`).
    pub marked: HashMap<usize, MarkedItem>,
    /// The items that make a marked type of words a map's key, each with the
    /// type's name.
    pub marked_keys: HashMap<usize, String>,
    /// The types whose mark is refused, each at its mark.
    pub refused_marks: Vec<ast::Name>,
    /// Where a program's declarations write a name that nothing around it
    /// binds, as their syntax tells: such a name means what the file has in
    /// scope, whichever way the declaration is checked
    /// ([`Elaborator::means_nothing_anywhere`]).
    pub unbound: Rc<HashSet<Span>>,
    /// How the component being checked is split (`guessed_links.rs`).
    pub parts: crate::guessed_links::Parts,
}

/// What an instance may need of its module's other instances
/// ([`Elaborator::instance_edges`]).
#[derive(Default)]
struct MayUse {
    /// What is named.
    names: Vec<Global>,
    /// The interfaces named, and those that what is named finds an instance
    /// of (`[auto _: Json.Codec a]`).
    interfaces: Vec<Global>,
}

/// A placeholder for the instance a mark asks for.
#[derive(Clone)]
pub(crate) struct MarkedItem {
    pub marked: Rc<crate::marks::Marked>,
    /// The item that declares the marked type.
    pub ty: usize,
}

impl ModuleState {
    /// The name a message gives item `i`: its own, or for the instance a
    /// mark asks for, the marked type's, which is what the user wrote.
    pub fn shown_name(&self, i: usize) -> String {
        match self.marked.get(&i) {
            Some(item) => item.marked.name().text.clone(),
            None => {
                (self.marked_keys.get(&i)).map_or_else(|| self.items[i].name.clone(), String::clone)
            }
        }
    }

    /// Notes that `item` declared definition `id`.
    pub fn note_def(&mut self, id: DefId, item: usize) {
        if let Some(old) = self.def_items.insert(id, item) {
            if old == item {
                return;
            }
            if let Some(defs) = self.item_defs.get_mut(&old) {
                defs.retain(|d| *d != id);
            }
        }
        self.item_defs.entry(item).or_default().push(id);
    }

    /// Forgets the definitions from `from` up to `to`, which the kernel
    /// just forgot (`Elaborator::rewind_globals`): a later pass over an
    /// item's definitions would otherwise index past the environment's end,
    /// or, once the id is taken again, read another item's definition.
    pub fn forget_defs(&mut self, from: usize, to: usize) {
        for id in from..to {
            if let Some(item) = self.def_items.remove(&DefId(id))
                && let Some(defs) = self.item_defs.get_mut(&item)
            {
                defs.retain(|d| d.0 < from);
            }
        }
    }

    /// Whether `item` is in the component being checked.
    pub fn in_current(&self, item: usize) -> bool {
        self.current.contains(&item)
    }
}

/// A declaration, with its equations if it's a signature.
pub(crate) struct Item<'m> {
    pub(crate) decl: &'m Decl,
    pub(crate) equations: &'m [Decl],
    position: usize,
}

/// A module about to be checked: what [`Elaborator::next_component`] needs of
/// it, on the heap, since every check stands on the frame that holds it.
struct Planned<'m> {
    items: Vec<Item<'m>>,
    /// Each declaration's span, by position.
    decl_spans: Vec<Span>,
    needs: crate::library::Needs,
    /// The components, in the order they are checked.
    order: Vec<Vec<usize>>,
    /// The theorems that `check --only` leaves out.
    skipped_theorems: Option<std::collections::BTreeSet<String>>,
}

/// What [`Elaborator::component_begins`] keeps for
/// [`Elaborator::component_ends`].
struct Begun {
    saved: Box<stitchwort_core::budget::Saved>,
    progress: Option<crate::progress::Before>,
    /// How many diagnostics, definitions and data types there were.
    before: usize,
    defs_before: usize,
    datas_before: usize,
    frame: Option<crate::timings::DeclFrame>,
    /// The declaration that was named as being checked, if this one is.
    previous: Option<Option<String>>,
    shadow: Option<crate::cache::shadow::ShadowPending>,
    def_record: Option<crate::cache::def_record::DefPending>,
}

/// "unfolding `f`", for definition `name`; a function the compiler made is
/// named by the definition it was made for. `None` for one made for
/// something without a name of its own.
pub(crate) fn unfolding(name: &str) -> Option<String> {
    let shown = crate::scope::display(name);
    Some(match shown.split_once(".%") {
        None if !shown.contains('%') => format!("unfolding `{shown}`"),
        Some((owner, _)) if !owner.contains('%') => format!(
            "unfolding a function the compiler made for `{owner}`, such as an inner `match`"
        ),
        _ => return None,
    })
}

/// Where `component` is written, its proof included, if it is one theorem.
fn theorem_extent(items: &[Item], component: &[usize]) -> Option<Span> {
    let [item] = component else { return None };
    let item = &items[*item];
    let Decl::Signature { theorem: true, .. } = item.decl else {
        return None;
    };
    let start = item.decl.span();
    Some(
        (item.equations.iter().map(Decl::span))
            .filter(|span| span.file == start.file)
            .fold(start, |at, span| at.to(span)),
    )
}

/// Whether `kind` is running out of evaluation steps or of recursion depth.
fn is_steps_or_depth(kind: ErrorKind) -> bool {
    matches!(
        kind,
        ErrorKind::Resource(Limit::Work) | ErrorKind::Resource(Limit::Depth)
    )
}

/// Keeps the first `E-AMBIGUOUS` for each name in each file, and drops the
/// rest: they were errors while checking, so the file fails, but one message
/// is enough (SW-3685). The first says how many uses it stands for.
///
/// The name is in the message (`\`value\` could mean …`), and every use of
/// one name in a file gives the same message: the same namespaces, written
/// the same way. A constructor pattern's message also has the type it
/// matches, so there is one error for each type, with the spelling for it.
fn report_each_ambiguity_once(diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
    let mut counts: HashMap<(FileId, String), usize> = HashMap::default();
    for key in diagnostics.iter().filter_map(one_for_the_file) {
        *counts.entry(key).or_default() += 1;
    }
    let mut seen: HashSet<(FileId, String)> = HashSet::default();
    let mut out = Vec::with_capacity(diagnostics.len());
    for mut d in diagnostics {
        if let Some(key) = one_for_the_file(&d) {
            if !seen.insert(key.clone()) {
                continue;
            }
            if let Some(&count) = counts.get(&key)
                && count > 1
            {
                let more = count - 1;
                d = d.with_note(format!(
                    "and {more} more {} in this file",
                    if more == 1 { "use" } else { "uses" }
                ));
            }
        }
        out.push(d);
    }
    out
}

/// What the errors have in common of which [`report_each_ambiguity_once`]
/// keeps one, if `d` is one of them.
fn one_for_the_file(d: &Diagnostic) -> Option<(FileId, String)> {
    let span = d.primary_span().filter(|_| d.code == AMBIGUOUS)?;
    Some((span.file, d.message.clone()))
}

/// The advice where a value was too large to write out, as the warning
/// `W-REWRITE-UNCONFIRMED` gives it.
const LARGE_ARGUMENT: &str = "to keep it small, make the large argument a variable: state a lemma \
                              for any value of it, and use the lemma here";

/// What a module does with the imports in scope when it begins.
#[derive(Clone, Copy, PartialEq, Eq)]
enum EarlierImports {
    /// They are another module's: its files have their own.
    Forget,
    /// They are the session's that its declarations are typed into.
    Keep,
}

impl Elaborator {
    /// Elaborates and checks every declaration of one file, continuing past
    /// errors. Declarations may refer to each other in any order.
    pub fn elaborate_module(&mut self, module: &Module) -> Vec<Diagnostic> {
        let namespace = match &module.namespace {
            Some(decl) if !self.unit.loading_prelude => {
                if let Err(d) = self.check_namespace_name(decl) {
                    return vec![d];
                }
                Some(decl.path.text.as_str())
            }
            _ => None,
        };
        if let Some(ns) = namespace {
            self.session.project.add_namespace(ns);
        }
        let unit = SourceUnit {
            file: None,
            name: "",
            module,
        };
        self.elaborate_namespace(namespace, &[unit], None)
    }

    /// Elaborates declarations typed into a session (the REPL), which see what
    /// an expression typed there sees: the session's imports
    /// ([`Self::add_session_imports`]), which stay for what is typed next.
    pub fn elaborate_typed(&mut self, module: &Module) -> Vec<Diagnostic> {
        self.session.owners.begin(self.ids());
        self.unit_changed();
        let unit = SourceUnit {
            file: None,
            name: "",
            module,
        };
        self.elaborate_unit(None, &[unit], None, EarlierImports::Keep)
    }

    /// Elaborates the files of namespace `namespace` as one module
    /// (docs/proposals/multi-file.md §4.4). `files` must be sorted by
    /// display name and all have `namespace` as their namespace line.
    /// `closure` is `None` in file mode; in a project, the namespaces this
    /// one depends on, in canonical order.
    pub fn elaborate_namespace(
        &mut self,
        namespace: Option<&str>,
        files: &[SourceUnit],
        closure: Option<&[String]>,
    ) -> Vec<Diagnostic> {
        // Its declarations' rows in the tables are its own to write.
        self.session.owners.begin(self.ids());
        self.unit_changed();
        // A project namespace may come from the check cache (`cache`).
        let cached = self.namespace_cache_key(namespace, closure, false);
        if cached.is_none()
            && let Some(ns) = namespace
        {
            // Checked without the cache: what it now holds has no digest.
            self.forget_namespace_digest(ns);
        }
        let check = |e: &mut Self| match (&cached, namespace, closure) {
            (Some(cache_key), Some(ns), Some(closure)) => {
                e.elaborate_namespace_cached(ns, files, closure, cache_key)
            }
            // Its components may still read and write records and read lists
            // (`cache`), which hold what a component wrote as the journal
            // logged it: so the journal is open here too, whatever else the
            // session has open.
            (None, Some(_), Some(_)) if e.options.check_cache.is_some() => {
                let logged = e.with_journal(|journal, logs| journal.begin(logs));
                let found = e.elaborate_namespace_untimed(namespace, files, closure);
                e.with_journal(|journal, logs| journal.commit(logged, logs));
                (found, false)
            }
            _ => (
                e.elaborate_namespace_untimed(namespace, files, closure),
                false,
            ),
        };
        let run = |e: &mut Self| {
            let found = check(e);
            if closure.is_some() {
                e.times_asked_end();
            }
            found
        };
        if !crate::timings::enabled() {
            return run(self).0;
        }
        let frame = crate::timings::begin(&self.ev());
        let (diagnostics, hit) = run(self);
        let label = namespace
            .map(str::to_string)
            .or_else(|| files.first().map(|f| f.name.to_string()))
            .filter(|l| !l.is_empty())
            .unwrap_or_else(|| {
                if self.unit.loading_prelude {
                    "core"
                } else {
                    "(file)"
                }
                .to_string()
            });
        let label = if hit {
            format!("{label} (cached)")
        } else if namespace.is_some_and(|ns| self.interface_pass_of(ns)) {
            format!("{label} (interface)")
        } else {
            label
        };
        crate::timings::end(frame, &self.ev(), label);
        diagnostics
    }

    pub(crate) fn elaborate_namespace_untimed(
        &mut self,
        namespace: Option<&str>,
        files: &[SourceUnit],
        closure: Option<&[String]>,
    ) -> Vec<Diagnostic> {
        self.elaborate_unit(namespace, files, closure, EarlierImports::Forget)
    }

    fn elaborate_unit(
        &mut self,
        namespace: Option<&str>,
        files: &[SourceUnit],
        closure: Option<&[String]>,
        earlier: EarlierImports,
    ) -> Vec<Diagnostic> {
        if let Some(d) = self.module_begins(namespace, files, closure, earlier) {
            return vec![d];
        }
        let marks: Vec<crate::marks::Reading> =
            files.iter().map(|f| crate::marks::read(f.module)).collect();
        let mut diagnostics: Vec<(usize, Diagnostic)> = Vec::new();
        let mut planned = self.module_items(namespace, files, &marks, &mut diagnostics);
        if let Err(errors) = self.load_reached(&planned.needs) {
            return self.check_without_lost_files(namespace, &mut planned, errors, diagnostics);
        }
        let first_test = self.module_order(namespace, &mut planned);
        // An `import`'s error, say, which is found before any declaration is
        // checked.
        self.note_new_errors(namespace, &diagnostics, 0);
        for component in &planned.order {
            self.next_component(namespace, &planned, component, &mut diagnostics);
        }
        self.module_ends(namespace, files, closure, first_test, diagnostics)
    }

    /// [`Self::elaborate_namespace_untimed`]'s start: the state a module
    /// begins with. An error if the core isn't complete yet.
    #[inline(never)]
    fn module_begins(
        &mut self,
        namespace: Option<&str>,
        files: &[SourceUnit],
        closure: Option<&[String]>,
        earlier: EarlierImports,
    ) -> Option<Diagnostic> {
        // A namespace has its own scope, so its own congruence lemmas.
        self.caches.cong_candidates.borrow_mut().clear();
        // User code is elaborated only once every built-in is bound
        // (docs/proposals/namespaces.md §4.7).
        if !self.unit.loading_prelude
            && let Err(d) = stitchwort_core::registry::check_complete_core(&self.ev())
        {
            return Some(d);
        }
        match namespace {
            Some(ns) if !self.unit.loading_prelude => {
                self.unit.namespace_root = format!("{ns}.");
                self.unit.module_path = "".into();
            }
            _ => {
                self.unit.namespace_root = String::new();
                self.unit.module_path = if self.unit.loading_prelude {
                    "Std"
                } else {
                    "Main"
                }
                .into();
            }
        }
        for f in files {
            self.probe_declaration(f.module);
        }
        self.unit.module = ModuleState {
            files: files
                .iter()
                .map(|f| FileInfo {
                    id: f.file,
                    name: f.name.to_string(),
                    unparsed_imports: f.module.failed_imports.clone(),
                })
                .collect(),
            namespace: namespace.map(str::to_string),
            closure: closure.map(<[String]>::to_vec),
            first_def: self.kernel.env.def_count(),
            first_test: self.tables.tests.len(),
            ..ModuleState::default()
        };
        // Proof records' keys cover the files' imports, with where they are
        // (a record keeps which import items its proof used).
        if self.records_possible() {
            let prefix = &mut self.unit.module.proof_prefix;
            for f in files {
                prefix.update(f.name.as_bytes());
                prefix.update(&[0]);
                prefix.update(format!("{:?}", f.module.imports).as_bytes());
                prefix.update(&[0]);
            }
        }
        // Until set below, after the loads: not the last module's.
        self.unit.omega_for_auto = Default::default();
        if earlier == EarlierImports::Forget {
            self.scope.clear_imports();
        }
        if !std::mem::take(&mut self.unit.skip_navigation_walk) {
            let modules: Vec<_> = files.iter().map(|f| f.module).collect();
            self.unit.module.written_names = self.walk_for_navigation(&modules, true);
        }
        // What the attributes on each file's types ask for. The placeholders
        // are items of the module that no file declares, so they are kept
        // here for as long as the items are.
        if files.iter().any(|f| !f.module.attributed.is_empty()) {
            self.declare_marks();
        }
        None
    }

    /// The module's items, and the library files they need.
    #[inline(never)]
    fn module_items<'m>(
        &mut self,
        namespace: Option<&str>,
        files: &[SourceUnit<'m>],
        marks: &'m [crate::marks::Reading],
        diagnostics: &mut Vec<(usize, Diagnostic)>,
    ) -> Box<Planned<'m>> {
        let (items, decl_spans) = self.collect(files, marks, diagnostics);
        self.note_marked(files, marks, &items);
        // Claimed again by now, if this follows a failed replay. Not by a
        // library file the replay loaded (`elaborate_namespace(None, ..)`):
        // the namespace whose replay failed hasn't claimed its names yet.
        if namespace.is_some() {
            self.session.replayed_names.clear();
        }
        let needs = self.dependencies(&items);
        self.set_library_reach(&needs);
        // For the check cache: the names collected, before the library
        // files load (`cache`).
        self.capture_before_needs(&needs);
        Box::new(Planned {
            items,
            decl_spans,
            needs,
            order: Vec::new(),
            skipped_theorems: None,
        })
    }

    /// Loads the library files a module needs. They stand on this frame, so
    /// it does nothing else.
    #[inline(never)]
    fn load_reached(&mut self, needs: &crate::library::Needs) -> Result<(), Vec<Diagnostic>> {
        // Library files this module uses load first, so what it names is
        // checked before it is (docs/proposals/std-library.md §4.3).
        // The core's equations a library file names (`equations.rs`).
        // (Failing here, a name is unknown where it's used.)
        if !self.library_stack_is_empty() {
            let _ = self.ensure_equations(&needs.equations);
        }
        if !needs.files.is_empty() || !needs.dots.is_empty() || !needs.equations.is_empty() {
            if self.library_stack_is_empty() {
                self.load_reach(needs)?;
            } else {
                // A library file's own files load before it does, so this
                // is a cycle, or a reference the analysis missed. (Its dot
                // calls' files are among its edges, worked out when the
                // index was built; one missed is reported where it's used.)
                let errors = self.unloaded_needs(&needs.files);
                if !errors.is_empty() {
                    return Err(errors);
                }
            }
            // Not the definitions and tests the files made.
            self.unit.module.first_def = self.kernel.env.def_count();
            self.unit.module.first_test = self.tables.tests.len();
        }
        Ok(())
    }

    /// The order a module's components are checked in, put in `planned`, once
    /// the library files are loaded. Gives the number of its first test.
    #[inline(never)]
    fn module_order(&mut self, namespace: Option<&str>, planned: &mut Planned) -> usize {
        self.capture_after_needs();
        if self.unit.module.closure.is_some() {
            self.times_asked_begin();
        }
        // After the loads: each library file loaded sets its own.
        self.unit.omega_for_auto = self.arithmetic_reached(&planned.needs);
        // Readings order the library too, so a library use of a test is
        // checked after the test's reading wherever it is written.
        self.reading_edges();
        self.spec_edges();
        // The core and the library are written in an order that works,
        // instances after what the rest of them uses: their uses of syntax
        // (`if`, `<=`) refer to declarations no name does.
        if !self.unit.loading_prelude {
            self.reresolve_loaded_instance_names(&planned.items);
            self.instance_edges(&planned.items);
        }
        planned.order = self.components();

        // A library file loaded for the program has no namespace either, as a
        // program's file may not: only the program's theorems are left out.
        planned.skipped_theorems = (!self.unit.loading_prelude && self.library_stack_is_empty())
            .then(|| self.options.skip_theorems.get(namespace.unwrap_or("")))
            .flatten()
            .cloned();
        self.unit.module.first_test
    }

    /// Checks one component of a module, or replays its record. Every check
    /// stands on this frame, so what comes before and after is out of line.
    #[inline(never)]
    fn next_component(
        &mut self,
        namespace: Option<&str>,
        planned: &Planned,
        component: &[usize],
        diagnostics: &mut Vec<(usize, Diagnostic)>,
    ) {
        // Each component ends by emptying the store (below), and a
        // namespace starts with it empty, as `Elaborator::mark` asserts.
        invariant!(
            self.attempt.store.metas.borrow().is_empty(),
            "a component starts with no metavariables"
        );
        // A theorem nothing being checked needs (`check --only`).
        if let Some(skip) = &planned.skipped_theorems
            && component.iter().all(|&i| {
                matches!(
                    planned.items[i].decl,
                    Decl::Signature { name, theorem: true, .. } if skip.contains(&name.text)
                )
            })
        {
            return;
        }
        // Each component is one operation, with its own resource limits. Its
        // stack is measured from here, so this frame is the one it starts on.
        let saved = Box::new(self.kernel.machine.budget.start(self.options.limits));
        let (begun, replayed) =
            self.component_begins(&planned.items, component, diagnostics, saved);
        // The recorders stop even if the component panics: a worker
        // goes on with this session after catching the panic.
        let unwound = match replayed {
            true => Ok(()),
            false => std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                self.glued(|e| {
                    e.check_component(&planned.items, component, diagnostics);
                    e.show_calls(diagnostics[begun.before..].iter_mut().map(|(_, d)| d));
                })
            })),
        };
        self.component_ends(namespace, planned, component, diagnostics, begun, unwound);
    }

    /// What is done before a component is checked, and whether its record was
    /// found and replayed instead.
    #[inline(never)]
    fn component_begins(
        &mut self,
        items: &[Item],
        component: &[usize],
        diagnostics: &mut Vec<(usize, Diagnostic)>,
        saved: Box<stitchwort_core::budget::Saved>,
    ) -> (Box<Begun>, bool) {
        let progress = crate::progress::begin(
            &self.kernel.machine.budget,
            self.kernel.env.defs(),
            || self.component_label(items, component),
            self.options.limits.work,
            self.options.progress_after,
            theorem_extent(items, component),
        );
        self.unit.module.current = component.to_vec();
        self.unit.module.proof_pending = None;
        self.unit.module.shadow_hit = None;
        crate::retries::begin_declaration();
        let before = diagnostics.len();
        let (defs_before, datas_before) =
            (self.kernel.env.def_count(), self.kernel.env.data_count());
        // Goals from before (an expression typed in) aren't this
        // component's.
        self.clear_goals();
        self.decl.failed_mentioned.set(false);
        self.decl.stuck_on_goal.take();
        goals::take_used_unfinished();
        take_failed_used();
        let timed = crate::timings::enabled();
        // Computed before the check, so `STITCHWORT_BIG_READBACK` can
        // report which declaration a read-back was in.
        let current = (stitchwort_core::budget::report_big_readbacks()
            || crate::trace::wanted()
            || stitchwort_syntax::stack::probe::enabled())
        .then(|| self.component_label(items, component));
        let frame = timed.then(|| crate::timings::decl_begin(&self.ev()));
        let previous = current
            .as_ref()
            .map(|name| stitchwort_core::budget::set_current_declaration(Some(name.clone())));
        // With a check cache, each component starts a new journal
        // generation (a segment of the same unit): the logs then hold
        // every key it writes, its own names (entered when the
        // namespace's names were collected) included, whatever the
        // components before it wrote or rolled back. A record's write
        // set and a read list's fingerprint are cut from them, so they
        // depend on the component alone (`cache::def_record`,
        // `cache::shadow`).
        if self.options.check_cache.is_some() && self.session.journal.is_open() {
            self.unit_changed();
        }
        // A component `collect` already failed (a name taken) is only
        // reported, never checked: nothing to look up or record, and a
        // record replayed would admit what a fresh check doesn't.
        let failed_already = (component.iter()).any(|&i| self.unit.module.items[i].status.failed());
        let (shadow, def_record) = if failed_already {
            (None, None)
        } else {
            let started = stitchwort_core::budget::Instant::now();
            let members: Vec<(usize, &Decl, &[Decl])> = (component.iter())
                .map(|&i| (i, items[i].decl, items[i].equations))
                .collect();
            let shadow = self.shadow_start(&members);
            self.session.cache_stats.shadow_micros += started.elapsed().as_micros() as u64;
            // Its definition record, found by the list just asked
            // (`cache::def_record`).
            let positions: Vec<usize> = component.iter().map(|&i| items[i].position).collect();
            let text = shadow.as_ref().map(|s| s.text_key());
            (shadow, self.def_record_start(&members, &positions, text))
        };
        let (def_record, found) = match def_record {
            Some((pending, found)) => (Some(pending), found),
            None => (None, None),
        };
        let replayed = found.is_some();
        diagnostics.extend(found.into_iter().flatten());
        let begun = Begun {
            saved,
            progress,
            before,
            defs_before,
            datas_before,
            frame,
            previous,
            shadow,
            def_record,
        };
        (Box::new(begun), replayed)
    }

    /// What is done once a component is checked, or its record replayed;
    /// `unwound` is the panic that stopped it, if one did.
    #[inline(never)]
    fn component_ends(
        &mut self,
        namespace: Option<&str>,
        planned: &Planned,
        component: &[usize],
        diagnostics: &mut Vec<(usize, Diagnostic)>,
        begun: Box<Begun>,
        unwound: std::thread::Result<()>,
    ) {
        let Begun {
            saved,
            progress,
            before,
            defs_before,
            datas_before,
            frame,
            previous,
            shadow,
            def_record,
        } = *begun;
        let items = &planned.items;
        let gathered = self.shadow_stop(&shadow);
        if let Err(panic) = unwound {
            std::panic::resume_unwind(panic);
        }
        if let Some(previous) = previous {
            stitchwort_core::budget::set_current_declaration(previous);
        }
        let shown = crate::progress::end(&self.kernel.machine.budget, progress);
        crate::retries::end_declaration(|| self.component_label(items, component));
        self.kernel.machine.budget.restore(*saved);
        if let Some(frame) = frame {
            let label = self.component_names(items, component, self.timings_prefix());
            crate::timings::decl_end(frame, &self.ev(), label);
        }
        self.finish_component(
            (items, &planned.decl_spans),
            component,
            diagnostics,
            (before, defs_before, datas_before),
            (shadow, gathered, def_record),
        );
        self.note_new_errors(namespace, diagnostics, before);
        let failed = (diagnostics.iter().skip(before)).any(|(_, d)| d.severity == Severity::Error)
            || (component.iter()).any(|&i| self.unit.module.items[i].status.failed());
        if !failed {
            shown.accepted();
        }
        // A component that checked leaves the metavariables of its last
        // pass over its own bodies, already zonked out of what it
        // admitted: no later component's terms mention them.
        self.clear_metas();
        // What the parts of its end that elaborate noted, such as the search
        // for a counterexample.
        self.decl.reset();
    }

    /// Notes the errors of `diagnostics` from `before` on, for a check that is
    /// stopped or goes on for long ([`crate::progress`]): not those that
    /// [`Self::module_ends`] leaves out for what else there is, such as a use
    /// of a name that a failed import, reported itself, would have brought
    /// (SW-8435), and of an ambiguous name one use.
    fn note_new_errors(
        &self,
        namespace: Option<&str>,
        diagnostics: &[(usize, Diagnostic)],
        before: usize,
    ) {
        if namespace.is_some_and(|ns| self.interface_pass_of(ns)) {
            return;
        }
        // The cause may be such a use, for which the import's error stands.
        let has_cause = || tells_a_cause(diagnostics.iter().map(|(_, d)| d));
        // Of a kind of which one is kept for a file, the first found, as which
        // is the first written isn't known yet.
        let told = |i: usize, d: &Diagnostic| {
            one_for_the_file(d).is_some_and(|key| {
                (diagnostics[..i].iter()).any(|(_, d)| one_for_the_file(d).as_ref() == Some(&key))
            })
        };
        let new = (diagnostics.iter().enumerate().skip(before))
            .filter(|(i, (_, d))| !told(*i, d))
            .map(|(_, (_, d))| d)
            .filter(|d| !self.lost_to_a_failed_import(d))
            .filter(|d| !(only_follows(d) && has_cause()));
        crate::progress::note_errors(new, |d| self.is_reported(d));
    }

    /// [`Self::elaborate_namespace_untimed`]'s end, once every component is
    /// checked: the module's diagnostics, in the order they are reported.
    #[inline(never)]
    fn module_ends(
        &mut self,
        namespace: Option<&str>,
        files: &[SourceUnit],
        closure: Option<&[String]>,
        first_test: usize,
        mut diagnostics: Vec<(usize, Diagnostic)>,
    ) -> Vec<Diagnostic> {
        self.clear_metas();
        self.unit.module.current.clear();
        self.unit.module.item = None;
        self.unit.module.phase = Phase::Body;
        if let (Some(ns), Some(_)) = (namespace, closure) {
            self.tables.namespace_defs.insert(
                ns.to_string(),
                self.unit.module.first_def..self.kernel.env.def_count(),
            );
        }
        // Names that were never checked now just name failures.
        self.fail_unchecked_names();
        self.note_failed_sources(files);
        diagnostics.extend(self.uses_failed(files));
        // The names in the library's tests are references too, so that an
        // editor can navigate there; they are noted from the written names
        // alone (a dot call on a local needs its receiver's type, and
        // isn't). A lookup also counts as a use of the import it goes
        // through, so `L-UNUSED-IMPORT` doesn't call an import unused that
        // only a test uses.
        let lints = self.lints_on();
        for (file, name) in std::mem::take(&mut self.unit.module.test_names) {
            self.unit.module.file = Some(file);
            if lints {
                let _ = self.resolve(&name.text);
            }
            self.note_name(&name);
        }
        self.note_untried_names();
        self.note_own_imports();
        self.unit.module.file = None;
        // Tests run by file, then in source order, whatever order they were
        // checked in.
        let ranks: HashMap<FileId, usize> = self
            .unit
            .module
            .files
            .iter()
            .enumerate()
            .filter_map(|(i, f)| f.id.map(|id| (id, i)))
            .collect();
        self.tables.tests.sort_since_by_key(first_test, |t| {
            (ranks.get(&t.span.file).copied().unwrap_or(0), t.span.start)
        });
        // Reported in source order, whatever order things were checked in:
        // by declaration, and within one by where the first label points (a
        // `match`'s arms are checked in the order of its decision tree, not
        // the order they are written in). The sort is stable, so
        // diagnostics at one place, or without a label, keep the order they
        // were found in; the latter go last in their declaration.
        diagnostics.sort_by_key(|(position, d)| {
            let at = d.labels.first().map_or((usize::MAX, u32::MAX), |l| {
                (l.span.file.index(), l.span.start)
            });
            (*position, at)
        });
        let mut diagnostics: Vec<Diagnostic> = diagnostics.into_iter().map(|(_, d)| d).collect();
        // The names of an import that failed (and was reported) aren't
        // reported again where they're used.
        crate::trace::retain(&mut diagnostics, |d| !self.lost_to_a_failed_import(d));
        // First what may be behind the rest: a library file that lost a name
        // used here to a syntax error.
        let library = self.unparsed_library_errors(files, &diagnostics);
        diagnostics.splice(0..0, library);
        // Nor are those an `import` that didn't parse may have brought. An
        // unknown name that is told all the same, a function of something
        // in scope, may still be an extension from that import.
        for d in &mut diagnostics {
            if d.kind != ErrorKind::UnknownName {
                continue;
            }
            let Some(at) = d.primary_span() else { continue };
            let open = (self.unparsed_imports_at(at.file)).find(|import| import.brings.is_none());
            if let Some(import) = open {
                d.add_note(format!(
                    "the `import` on line {} didn't parse; this name may come from it",
                    import.line
                ));
            }
        }
        // Failing because something used failed goes without saying when
        // that failure is reported too.
        if tells_a_cause(&diagnostics) {
            crate::trace::retain(&mut diagnostics, |d| !only_follows(d));
        }
        // An ambiguous name is one error per file, not one for each use
        // (SW-3685). Every use was still an error while checking, so the file
        // fails; only the first is printed, and it says how many others it
        // stands for.
        let mut diagnostics = report_each_ambiguity_once(diagnostics);
        // Doc links last, once everything the files declare is checked
        // (documentation.md §7); not in a namespace with errors, whose
        // names may be missing for another reason.
        if !diagnostics.iter().any(|d| d.severity == Severity::Error) {
            diagnostics.extend(self.doc_link_warnings(files));
            // After the doc links, which are read through the imports too.
            // Not beside an open goal, whose filling may be what an import
            // is for, nor in an interface pass, which skips the proofs.
            if !diagnostics.iter().any(|d| d.severity == Severity::Goal)
                && !namespace.is_some_and(|ns| self.interface_pass_of(ns))
            {
                diagnostics.extend(self.unused_imports(files));
                diagnostics.extend(self.import_shadows(files));
                diagnostics.extend(self.arbitrary_fuel(files));
                self.drop_spec_only_hints(files, &mut diagnostics);
                diagnostics.extend(self.redundant_brackets(files));
            }
        }
        // Beside errors too: a theorem that fails because a transaction is
        // missing is when this is wanted most. In an interface pass, which
        // reports nothing, for the table that importing namespaces read.
        let whole =
            !(diagnostics.iter()).any(|d| matches!(d.severity, Severity::Error | Severity::Goal));
        let split = self.split_transactions(files, whole);
        if !namespace.is_some_and(|ns| self.interface_pass_of(ns)) {
            diagnostics.extend(split);
        }
        // A body that didn't parse is reported by the parser, not here; it
        // stays until the two are merged, so that a counterexample found for
        // its statement reaches that error (`with_syntax_errors`).
        diagnostics
    }

    /// Whether `d` is an error of the declaration's own, not one that
    /// reports something else's failure (what it uses, or a name a failed
    /// import lost).
    fn is_own_error(&self, d: &Diagnostic) -> bool {
        d.severity == Severity::Error
            && !matches!(d.code, FAILED_DEPENDENCY | USES_FAILED)
            && !self.lost_to_a_failed_import(d)
    }

    /// Whether the namespace's diagnostics have `d`, an error of a component
    /// just finished, whatever its other declarations give: nothing that is
    /// done with them at the end ([`Self::elaborate_namespace`],
    /// [`with_syntax_errors`]) leaves it out. Never one of a kind of which
    /// one is kept for a file, since which one isn't known yet, nor one in
    /// a library file, which the program's own error may stand for.
    fn is_reported(&self, d: &Diagnostic) -> bool {
        self.is_own_error(d)
            && !left_to_the_parser(d)
            && one_for_the_file(d).is_none()
            && self.library_stack_is_empty()
    }

    /// Whether `d`, which the declaration being checked met, is shown while
    /// the declaration is tried in other ways (`progress.rs`): not in the
    /// library, whose declarations a program's author didn't write, nor one
    /// that only says something else failed or isn't finished.
    pub(crate) fn is_shown_while_held(&self, d: &Diagnostic) -> bool {
        self.library_stack_is_empty()
            && !self.unit.loading_prelude
            && self.is_own_error(d)
            && !left_to_the_parser(d)
            && !d.kind.is_unfinished()
            && d.code != goals::UNFINISHED
    }

    /// Whether `d` is for a name nothing has (`E-UNKNOWN-NAME`, or an
    /// ability in a row or an operation in a clause) that an import that failed (and was reported
    /// there) would have brought: a named item, or one of a failed `(..)`
    /// import written in a file that has one. What
    /// reports it is the import, so the declaration that uses it has no
    /// error of its own; it waits.
    fn lost_to_a_failed_import(&self, d: &Diagnostic) -> bool {
        self.lost_to_a_failed_item(d).is_some()
            || self.lost_to_a_failed_wildcard(d).is_some()
            || self.lost_to_an_unparsed_import(d).is_some()
    }

    /// The name that `d` says is unknown, or what it is a name of (`Sqll` in
    /// `Sqll.table`), if its file's imports list it and couldn't bring it,
    /// with where they do.
    fn lost_to_a_failed_item(&self, d: &Diagnostic) -> Option<(&str, Span)> {
        let name = d.unknown_name_data()?;
        let at = d.primary_span().map(|span| span.file);
        let here = |file: usize| match (at, self.unit.module.files.get(file)) {
            (Some(at), Some(f)) => f.id.is_none_or(|id| id == at),
            _ => true,
        };
        let first = name.split('.').next().unwrap_or(name);
        (self.scope.import_failed.iter())
            .find(|((file, failed), _)| {
                here(*file)
                    && (failed == name
                        || failed == first && at.is_none_or(|at| !self.file_has(at, first)))
            })
            .map(|((_, failed), span)| (failed.as_str(), *span))
    }

    /// Whether `first` is declared in the module, or a namespace or a type
    /// that file `at` imports.
    fn file_has(&self, at: FileId, first: &str) -> bool {
        let module = &self.unit.module;
        module.items.iter().any(|item| item.name == first)
            || (module.files.iter().enumerate())
                .any(|(i, f)| f.is(at) && self.scope.imports_qualifier(i, first))
    }

    /// The `import` that didn't parse which may be what brings the name
    /// that `d` says is unknown: not one whose brackets show that it brings
    /// other names, nor for a function of something the file already has,
    /// `Sql.tabel` beside `import Std (Sql)`.
    fn lost_to_an_unparsed_import(&self, d: &Diagnostic) -> Option<&FailedImport> {
        let name = d.unknown_name_data()?;
        let at = d.primary_span()?.file;
        let first = name.split('.').next()?;
        let import = (self.unparsed_imports_at(at)).find(|import| import.may_bring(first))?;
        let has = first != name && self.file_has(at, first);
        (!has).then_some(import)
    }

    /// The `import`s of file `at` that didn't parse.
    fn unparsed_imports_at(&self, at: FileId) -> impl Iterator<Item = &FailedImport> {
        (self.unit.module.files.iter())
            .filter(move |f| f.is(at))
            .flat_map(|f| &f.unparsed_imports)
    }

    /// The failed `(..)` import (the namespace it names, and where) that an
    /// `E-UNKNOWN-NAME` in a file that has one is put down to: it
    /// may be a name that import would have brought, or a real typo; the
    /// import is the error reported. Not for a function of something the file
    /// already has, or the library: `List.lenth`.
    fn lost_to_a_failed_wildcard(&self, d: &Diagnostic) -> Option<(String, Span)> {
        let name = d.unknown_name_data()?;
        let at = d.labels.first()?.span.file;
        if let Some((first, _)) = name.split_once('.')
            && (self.file_has(at, first) || self.scope.is_namespace(&format!("Std.{first}")))
        {
            return None;
        }
        self.scope
            .wildcard_failed
            .iter()
            .filter_map(|(i, import)| Some((self.unit.module.files.get(*i)?.id, import)))
            .find(|(file, _)| file.is_none_or(|id| id == at))
            .map(|(_, import)| import.clone())
    }

    /// Stand-ins (docs/proposals/tests-with-errors.md §3.3, D3527) for the
    /// definitions and theorems of `component`, which failed with `found`:
    /// each whose statement the kernel declared is named by an assumption
    /// of that statement from now on, so what uses it is checked against
    /// the statement and relies on it. Not for a component whose only
    /// errors are what it uses failing (it waits, and so do its users), nor
    /// for a member of a group with no error of its own, nor for a type, synonym, instance, opaque or `decreasing` definition, or
    /// one with parameter defaults: those keep failing their users, which
    /// would otherwise be refused for what a stand-in lacks (an instance's
    /// registration, an `unfolding` body, a default's helper).
    fn stand_in_for_failed(
        &mut self,
        items: &[Item],
        component: &[usize],
        found: &[(usize, Diagnostic)],
    ) {
        let own: Vec<&(usize, Diagnostic)> =
            found.iter().filter(|(_, d)| self.is_own_error(d)).collect();
        // The positions of the declarations with an error of their own.
        let own_at: Vec<usize> = own.iter().map(|(p, _)| *p).collect();
        if own_at.is_empty() {
            return;
        }
        for &i in component {
            // A group fails together, and a member whose own body checked
            // is not trusted alone: it waits for the member with the error.
            if component.len() > 1 && !own_at.contains(&items[i].position) {
                continue;
            }
            let Decl::Signature {
                name,
                synonym: false,
                instance: false,
                opaque: false,
                decreasing: None,
                defaults,
                ..
            } = items[i].decl
            else {
                continue;
            };
            if defaults.iter().any(Option::is_some) {
                continue;
            }
            let Ok(key) = self.declaration_key(name) else {
                continue;
            };
            let Some(&(Global::Def(failed), _)) = self.scope.stored(&key) else {
                continue;
            };
            let at = (own.iter().find(|(p, _)| *p == items[i].position))
                .or_else(|| own.first())
                .and_then(|(_, d)| d.primary_span())
                .unwrap_or(name.span);
            let saved = self.kernel.machine.budget.start(self.options.limits);
            let made = self.stand_in(failed, at);
            self.kernel.machine.budget.restore(saved);
            if let Some(id) = made {
                self.scope
                    .set_global(&key, |global| *global = Global::Def(id));
                // A reading with an error is filed as its stand-in, so a fact
                // read through it relies on it, as any other use does,
                // instead of reading its test as what it unfolds to.
                if let Ok(attributes) = self.definition_attributes(items[i].decl) {
                    if let Some(at) = attributes.reading {
                        let _ = self.register_reading(id, at);
                    }
                    // A walk lemma too, so a walk through its function
                    // relies on it rather than stopping for want of one.
                    if let Some((tag, at)) = attributes.walk {
                        let _ = self.register_walk(id, tag, at);
                    }
                }
            }
        }
    }

    /// Whether `diagnostics` blame a declaration of `component`'s that
    /// failed by running out of resources, and nothing else.
    fn blamed_on_ran_out(&self, component: &[usize], diagnostics: &[(usize, Diagnostic)]) -> bool {
        let errors = || {
            diagnostics
                .iter()
                .filter(|(_, d)| d.severity == Severity::Error)
        };
        errors().next().is_some()
            && errors().all(|(_, d)| d.code == FAILED_DEPENDENCY)
            && component
                .iter()
                .flat_map(|i| &self.unit.module.items[*i].deps)
                .filter(|d| d.speculative.is_none() && !component.contains(&d.item))
                .any(|d| {
                    let used = &self.unit.module.items[d.item];
                    used.status.failed() && used.ran_out
                })
    }

    /// After the single declaration `item` failed, with `diagnostics`: if
    /// it's a theorem whose statement checked, a note on its first error
    /// (or the goal of a proof that's wholly `?`) with a counterexample to
    /// the statement, if the search finds one (`counterexample.rs`).
    fn note_counterexample(&mut self, item: &Item, diagnostics: &mut [(usize, Diagnostic)]) {
        let Decl::Signature {
            theorem: true,
            span,
            ..
        } = item.decl
        else {
            return;
        };
        // An error, or else the goal of a proof that is wholly `?` (a `?`
        // inside a proof is a later stage).
        let wanted = if diagnostics
            .iter()
            .any(|(_, d)| d.severity == Severity::Error)
        {
            Severity::Error
        } else if !item.equations.is_empty()
            && item.equations.iter().all(|eq| {
                // `:= ?`, under the lambdas a header's parameters make.
                let Decl::Equation { rhs: Some(rhs), .. } = eq else {
                    return false;
                };
                let mut rhs = rhs;
                while let Expr::Lam(_, body, _) | Expr::TypedLam(_, _, _, body, _) = rhs {
                    rhs = &**body;
                }
                matches!(rhs, Expr::Goal(_))
            })
        {
            Severity::Goal
        } else {
            return;
        };
        // The theorem's own definition, declared once its statement checked.
        let Some(def) = (self.kernel.env.def_ids_from(self.unit.module.first_def))
            .rev()
            .find(|id| {
                let def = self.kernel.def(*id);
                def.theorem() && def.span() == *span
            })
        else {
            return;
        };
        if !diagnostics.iter().any(|(_, d)| d.severity == wanted) {
            return;
        }
        // Called after its component's operation ends, but the search hashes
        // the statement (`type_hash`), which reaches a stack guard.
        let found = stitchwort_core::budget::within(self, |elab| elab.counterexample_note(def));
        let Some((note, log)) = found else {
            return;
        };
        // The note as data, for the index: the search's log has its bindings.
        let data = log.found.as_ref().map(|found| {
            Box::new(stitchwort_syntax::Counterexample {
                verdict: "false",
                types: log.found_types.clone(),
                bindings: (found.iter())
                    .filter_map(|b| b.split_once(" = "))
                    .map(|(name, value)| (name.to_string(), value.to_string()))
                    .collect(),
            })
        });
        if let Some((_, d)) = diagnostics.iter_mut().find(|(_, d)| d.severity == wanted) {
            // Splitting a case won't prove a false statement.
            d.notes.retain(|n| !crate::check::is_stuck_side_note(n));
            // The sides' lists of texts are in the note added here.
            if log.listed_side && d.kind == stitchwort_syntax::Kind::FalseGoal {
                let listed = std::mem::take(&mut d.detail_mut().listed_sides);
                d.notes.retain(|n| !listed.contains(n));
            }
            // First: that the statement is false outranks the notes on how the
            // proof failed (docs/proposals/helpful-errors.md §3.2, item 6).
            d.add_note_at(0, note);
            d.detail_mut().counterexample = data.map(|b| *b);
        }
    }

    /// The notes saying where checking `component` ran out of resources,
    /// of `kind`: the declarations, and what was being computed.
    /// `too_large` is the call a value too large to write out was of, and
    /// `ran_out_in` the definition last unfolded.
    fn ran_out_notes(
        &self,
        component: &[usize],
        kind: ErrorKind,
        too_large: Option<usize>,
        ran_out_in: Option<usize>,
    ) -> Vec<String> {
        let mut notes = vec![self.while_checking_note(component)];
        let size = kind == ErrorKind::Resource(Limit::Size);
        if size {
            notes.extend(self.too_large_notes(component, too_large));
            notes.push(LARGE_ARGUMENT.to_string());
        }
        // A value too large to write out was being computed by the
        // definition last unfolded: worth naming unless the note above
        // names it, or it is the standard library's (an `if` unfolds
        // `Decidable.holds`), which says nothing about the cause.
        let unfolding = ran_out_in.filter(|&id| {
            is_steps_or_depth(kind)
                || (size
                    && ran_out_in != too_large
                    && (self.kernel.env.defs().get(id))
                        .is_some_and(|d| !d.path().starts_with("Std.")))
        });
        notes.extend(self.ran_out_note(unfolding));
        notes
    }

    /// Names the definition being unfolded when checking ran out ([`unfolding`]).
    fn ran_out_note(&self, definition: Option<usize>) -> Option<String> {
        let name = self.kernel.env.defs().get(definition?)?.name();
        Some(format!("it ran out while {}", unfolding(name)?))
    }

    /// Whether `definition` is the sum or the product of `Nat`s.
    fn adds_or_multiplies(&self, definition: DefId) -> bool {
        use stitchwort_core::native::Native;
        let native = self.kernel.env.builtins().native(definition);
        matches!(native, Some(Native::Add | Native::Mul))
    }

    /// Names the declaration(s) of `component`, so a check that ran out of
    /// resources says where, whatever it ran out of (SW-843).
    fn while_checking_note(&self, component: &[usize]) -> String {
        format!("{}{}", crate::retries::WHERE, self.names_of(component))
    }

    /// The declarations of `component`, for a message.
    fn names_of(&self, component: &[usize]) -> String {
        let names: Vec<String> = component
            .iter()
            .map(|i| format!("`{}`", self.unit.module.items[*i].name))
            .collect();
        names.join(", ")
    }

    /// Notes for "a value was too large to write out" while checking
    /// `component`: the definition the value was a call of (`head`, an
    /// index recorded where the reading-back gave up), and the opaque
    /// definitions the declaration unfolds, whose bodies were computed with.
    fn too_large_notes(&self, component: &[usize], head: Option<usize>) -> Vec<String> {
        let g = &self.ev();
        let mut notes = Vec::new();
        if let Some(head) = head.filter(|h| *h < g.env.def_count()) {
            let name = g.def(DefId(head)).name();
            if !name.contains('%') {
                notes.push(format!(
                    "the value being written out was a call of `{name}`, computed far enough to \
                     be very large"
                ));
            }
        }
        let mut unfolded: Vec<String> = Vec::new();
        for i in component {
            if let Some((Global::Def(id), _)) = self.named(&self.unit.module.items[*i].name) {
                for u in g.def(*id).unfolding().iter() {
                    let name = g.def(*u).name();
                    if !name.contains('%') && !unfolded.contains(&format!("`{name}`")) {
                        unfolded.push(format!("`{name}`"));
                    }
                }
            }
        }
        if !unfolded.is_empty() {
            let (bodies, were) = if unfolded.len() == 1 {
                ("its opaque body was", "it")
            } else {
                ("their opaque bodies were", "they")
            };
            notes.push(format!(
                "it unfolds {}, so {bodies} computed here, and {were} may produce the large \
                 value; a statement about a smaller part of the result, or a lemma proved \
                 once and rewritten with, avoids computing the whole value",
                unfolded.join(", ")
            ));
        }
        notes
    }

    /// Notes the declarations of `component`, unfinished, as such for the
    /// kernel's refusals of what uses them (`goals::unfinished_dependency`):
    /// those its items declared, and the ones made while checking it (from
    /// definition `defs` and data type `datas` on) that aren't final: failed,
    /// or pending until the component is abandoned.
    ///
    /// `blocked` are the assumptions of the open goals it is stuck on, if
    /// that is why (`Elaborator::blocked_on`).
    fn mark_unfinished(
        &mut self,
        component: &[usize],
        defs: usize,
        datas: usize,
        blocked: &Rc<[DefId]>,
    ) {
        let g = &self.ev();
        let mut def_ids: Vec<DefId> = (component.iter())
            .flat_map(|i| self.unit.module.item_defs.get(i).into_iter().flatten())
            .filter(|id| g.def(**id).state() != State::Final)
            .copied()
            .collect();
        def_ids.extend(
            (defs..g.env.def_count())
                .filter(|&id| g.env.defs()[id].state() != State::Final)
                .map(DefId),
        );
        let data_ids: Vec<DataId> = (datas..g.env.data_count())
            .filter(|&d| g.env.datas()[d].state() != State::Final)
            .map(DataId)
            .collect();
        let owners = &self.session.owners;
        for id in def_ids {
            self.tables.unfinished_defs.insert(owners, id, ());
            self.session
                .blocked
                .borrow_mut()
                .insert(id, blocked.clone());
        }
        for d in data_ids {
            self.tables.unfinished_datas.insert(owners, d, ());
        }
    }

    /// When a message of this component showed a term that uses a failed
    /// definition (`Decl::failed_mentioned`, decided from the terms, not
    /// the text: messages elide), its errors are fallout of that failure (a
    /// failed definition is stuck, so a proof about it won't check): they
    /// become one saying the failed declaration has errors, which goes
    /// without saying when that failure is reported too. When one showed a
    /// term stuck on an open goal's assumption (`Decl::stuck_on_goal`), from
    /// this module or another, they can't be decided until the goal is
    /// filled, so they are unfinished. Unknown names stay, and so does
    /// everything when no message showed either.
    fn blame_failed_dependency(
        &self,
        component: &[usize],
        before: usize,
        diagnostics: &mut [(usize, Diagnostic)],
    ) {
        let failed: Vec<(&Dep, &str)> = component
            .iter()
            .flat_map(|i| &self.unit.module.items[*i].deps)
            .filter(|d| {
                d.speculative.is_none()
                    && !component.contains(&d.item)
                    && self.unit.module.items[d.item].status.failed()
            })
            .map(|d| (d, self.unit.module.items[d.item].name.as_str()))
            .collect();
        let blamed = !failed.is_empty() && self.decl.failed_mentioned.get();
        // Fallout of another namespace's failure: what's shown uses a
        // declaration of its that failed, and nothing here did.
        let elsewhere = (failed.is_empty() && self.decl.failed_mentioned.get())
            .then(|| {
                let used = FAILED_USED.with(|u| u.borrow().clone());
                used.into_iter()
                    .find(|k| !self.unit.module.names.contains(k))
            })
            .flatten();
        if let Some(key) = elsewhere {
            let text = key.rsplit('.').next().unwrap_or(&key).to_string();
            for (_, d) in &mut diagnostics[before..] {
                if d.severity == Severity::Error && d.kind != ErrorKind::UnknownName {
                    *d = match d.primary_span() {
                        Some(span) => failed_name(&ast::Name {
                            text: text.clone(),
                            span,
                        }),
                        None => {
                            Diagnostic::error(FAILED_DEPENDENCY, format!("`{text}` has errors"))
                        }
                    };
                }
            }
            return;
        }
        // Or of a failure in this module that nothing here surely uses, as a
        // dot call's meaning is a guess until its receiver's type is known.
        if failed.is_empty()
            && self.decl.failed_mentioned.get()
            && let Some(item) = self.mentioned_failure(component)
        {
            let used = &self.unit.module.items[item];
            for (_, d) in &mut diagnostics[before..] {
                if !may_be_fallout(d) {
                    continue;
                }
                *d = match (used.status, d.primary_span()) {
                    (Status::Unfinished, span) => {
                        // The definitions, not what they wait for, so that it
                        // can be said which of them this waits for.
                        match self.unit.module.item_defs.get(&item) {
                            Some(defs) => {
                                defs.iter().copied().for_each(goals::note_used_unfinished)
                            }
                            None => self.note_waits_for(item),
                        }
                        goals::uses_unfinished(span)
                    }
                    (_, Some(span)) => failed_name(&ast::Name {
                        text: used.name.clone(),
                        span,
                    }),
                    (_, None) => {
                        Diagnostic::error(FAILED_DEPENDENCY, format!("`{}` has errors", used.name))
                    }
                };
            }
            return;
        }
        if !blamed && self.decl.stuck_on_goal.borrow().is_empty() {
            return;
        }
        // Blamed on a declaration with errors if there is one; if they're
        // all unfinished, or it is stuck on a goal, so is this (D636).
        let errored = (failed.iter())
            .position(|(d, _)| self.unit.module.items[d.item].status == Status::Failed)
            .filter(|_| blamed);
        for (_, d) in &mut diagnostics[before..] {
            if !may_be_fallout(d) {
                continue;
            }
            let Some(errored) = errored else {
                for (dep, _) in &failed {
                    self.note_waits_for(dep.item);
                }
                *d = goals::uses_unfinished(d.primary_span());
                continue;
            };
            let (dep, name) = failed[errored];
            let name = ast::Name {
                text: name.to_string(),
                span: dep.span,
            };
            *d = failed_name(&name);
        }
    }

    /// Whether `error`, of the body being checked, is only to say that the body
    /// uses a declaration of this module that has an error
    /// ([`Self::blame_failed_dependency`]): a message showed a term with that
    /// one in it, which is stuck. The body isn't checked in another way then:
    /// that would take as long as a search for a proof takes to give up, and
    /// say the same (SW-9308). It may be checked again where a stand-in has the
    /// declaration's place ([`Self::stand_in_for_failed`]), since what uses that
    /// can check.
    pub(crate) fn only_waits(&self, error: &Diagnostic) -> bool {
        self.decl.failed_mentioned.get() && may_be_fallout(error) && self.uses_failed_declaration()
    }

    /// Whether the declaration being checked surely uses one of this module that
    /// has an error and no stand-in.
    pub(crate) fn uses_failed_declaration(&self) -> bool {
        let module = &self.unit.module;
        let stands_in = |item: usize| {
            let named = (module.item_keys.get(&item)).and_then(|key| self.scope.stored(key));
            matches!(named, Some((Global::Def(id), _)) if self.is_error_stand_in(*id))
        };
        let used = module.item.and_then(|item| module.items.get(item));
        used.is_some_and(|item| {
            (item.deps.iter()).any(|d| {
                d.speculative.is_none()
                    && module.items[d.item].status.failed()
                    && !stands_in(d.item)
            })
        })
    }

    /// The declaration of this module, outside `component`, that wasn't
    /// checked and that a term in one of the component's messages uses.
    fn mentioned_failure(&self, component: &[usize]) -> Option<usize> {
        let module = &self.unit.module;
        FAILED_USED.with(|used| {
            used.borrow().iter().find_map(|used| {
                (module.item_keys.iter())
                    .filter(|(i, key)| *key == used && !component.contains(i))
                    .map(|(i, _)| *i)
                    .find(|i| module.items[*i].status.failed())
            })
        })
    }

    /// Notes where the errors of this module's failed declarations are, for
    /// the namespaces that use them (`Session::failed_sources`).
    fn note_failed_sources(&mut self, files: &[SourceUnit]) {
        let parse_failed: Vec<(String, (String, Option<Span>), ast::FailedKind)> = (files.iter())
            .flat_map(|unit| &unit.module.failed)
            .filter(|failed| failed.kind != ast::FailedKind::Test)
            .filter_map(|failed| {
                let key = self.declaration_key(&failed.name).ok()?;
                Some((
                    key,
                    (failed.name.text.clone(), failed.error_at),
                    failed.kind,
                ))
            })
            .collect();
        let broken_tests: Vec<&ast::FailedName> = (files.iter())
            .flat_map(|unit| &unit.module.failed)
            .filter(|failed| failed.kind == ast::FailedKind::Test)
            .collect();
        let module = &self.unit.module;
        let sources = &mut self.session.failed_sources;
        sources.retain(|key, _| !module.names.contains(key));
        let namespace = module.namespace.clone().unwrap_or_default();
        // A test that didn't parse has no definition to wait on, but still a
        // result: failed, with its syntax error (SW-2971).
        for failed in broken_tests {
            let name = format!("test \"{}\"", failed.name.text);
            let log = &mut self.session.failed_decls;
            log.retain(|f| (&f.namespace, &f.name) != (&namespace, &name));
            log.push(crate::FailedDecl {
                namespace: namespace.clone(),
                name: name.clone(),
                theorem: false,
                test: true,
                root: name,
                error_at: failed.error_at,
                held_back: None,
                own: true,
                library: self.unit.loading_prelude,
                hidden: false,
                instance_of: None,
                shown: None,
            });
            (self.session.broken_tests)
                .retain(|t| (&t.namespace, &t.name) != (&namespace, &failed.name.text));
            self.session.broken_tests.push(BrokenTest {
                name: failed.name.text.clone(),
                namespace: namespace.clone(),
                span: failed.name.span,
                uses: failed.name.text.clone(),
                broken: failed.name.text.clone(),
                error_at: failed.error_at,
                own: true,
            });
        }
        for (key, source, kind) in parse_failed {
            if module.names.contains(&key) {
                let log = &mut self.session.failed_decls;
                log.retain(|f| (&f.namespace, &f.name) != (&namespace, &source.0));
                log.push(crate::FailedDecl {
                    namespace: namespace.clone(),
                    name: source.0.clone(),
                    theorem: kind == ast::FailedKind::Theorem,
                    test: false,
                    root: source.0.clone(),
                    error_at: source.1,
                    held_back: None,
                    own: true,
                    library: self.unit.loading_prelude,
                    hidden: false,
                    instance_of: None,
                    shown: None,
                });
                sources.insert(key, source);
            }
        }
        for (item, source) in &module.error_sources {
            if let Some(key) = module.item_keys.get(item) {
                sources.insert(key.clone(), source.clone());
            }
        }
    }

    /// `E-USES-FAILED`: for each declaration of another namespace that
    /// failed and each file whose declarations wait for it, one error,
    /// on the file's import of it if it has one, listing what waits. The
    /// waiting declarations report nothing themselves, so a broken name
    /// costs a file one error however often it is used.
    fn uses_failed(&self, files: &[SourceUnit]) -> Vec<(usize, Diagnostic)> {
        let module = &self.unit.module;
        let short = |key: &str| key.rsplit('.').next().unwrap_or(key).to_string();
        // The declaration with the error, which may be behind the one used.
        let source = |key: &str| {
            self.failed_source(key)
                .unwrap_or_else(|| (short(key), None))
        };
        let mut waiting: Vec<(&str, usize, usize)> = (module.waits_elsewhere.iter())
            .map(|(item, key)| (key.as_str(), module.items[*item].file, *item))
            .collect();
        waiting.sort_by_key(|(key, file, item)| (*file, module.items[*item].position, *key));
        // By the declaration with the error and the file.
        type Group<'k> = ((String, Option<Span>), usize, Vec<&'k str>, Vec<usize>);
        let mut groups: Vec<Group> = Vec::new();
        for (key, file, item) in waiting {
            let root = source(key);
            match (groups.iter_mut()).find(|(r, f, _, _)| *r == root && *f == file) {
                Some((_, _, keys, items)) => {
                    if !keys.contains(&key) {
                        keys.push(key);
                    }
                    items.push(item);
                }
                None => groups.push((root, file, vec![key], vec![item])),
            }
        }
        let mut out = Vec::new();
        for ((broken, error_at), file, keys, items) in groups {
            let shown = |i: &usize| {
                let item = &module.items[*i];
                match item.kind {
                    // Its name is `test "…"` already.
                    Kind::Test => item.name.clone(),
                    _ => format!("`{}`", item.name),
                }
            };
            let message = match items.as_slice() {
                [one] => format!(
                    "`{broken}` has an error, so {} can't be checked until it's fixed",
                    shown(one)
                ),
                _ => format!(
                    "`{broken}` has an error, so {} declarations here can't be checked until \
                     it's fixed",
                    items.len()
                ),
            };
            // On the file's import of what it uses, if it names it.
            let imported = (files.get(file)).and_then(|unit| {
                (keys.iter()).find_map(|k| Some((*k, import_of(&unit.module.imports, k)?)))
            });
            let label = |key: &str| match short(key) {
                used if used == broken || self.failed_as(key).is_some_and(|f| f.own) => {
                    format!("`{broken}` has an error")
                }
                used => match self.failed_as(key).and_then(|f| f.held_itself()) {
                    Some(held) if held.with == broken => {
                        format!("`{used}` is checked together with `{broken}`, which has an error")
                    }
                    Some(held) => format!(
                        "`{used}` is checked together with `{}`, which depends on `{broken}`, \
                         which has an error",
                        held.with
                    ),
                    None => format!("`{used}` depends on `{broken}`, which has an error"),
                },
            };
            let (at, label) = match imported {
                Some((key, at)) => (at, label(key)),
                None => (module.items[items[0]].span, label(keys[0])),
            };
            let mut d = Diagnostic::error(USES_FAILED, message).with_label(at, label);
            if let Some(error_at) = error_at {
                d = d.with_label(error_at, "the error is here");
            }
            if items.len() > 1 {
                let names: Vec<String> = items.iter().map(shown).collect();
                d = d.with_note(format!("waiting for it: {}", names.join(", ")));
            }
            out.push((module.items[items[0]].position, d));
        }
        out
    }

    /// The notes [`Self::note_hidden_imports`] adds, for `component`: a
    /// use, in it or in what it depends on, of a declaration that hides
    /// an import. A failing test carries them too (SW-6387).
    pub(crate) fn hidden_import_notes(&mut self, component: &[usize]) -> Vec<String> {
        let module = &self.unit.module;
        // Breadth first, so the nearest uses are noted first.
        let mut queue: Vec<usize> = component.to_vec();
        // (the user, what it uses).
        let mut uses: Vec<(usize, usize)> = Vec::new();
        let mut next = 0;
        while let Some(&user) = queue.get(next) {
            next += 1;
            for dep in &module.items[user].deps {
                if dep.speculative.is_some() {
                    continue;
                }
                if !uses.contains(&(user, dep.item)) {
                    uses.push((user, dep.item));
                }
                if !queue.contains(&dep.item) {
                    queue.push(dep.item);
                }
            }
        }
        let saved = self.unit.module.file;
        let mut notes: Vec<String> = Vec::new();
        for (user, used) in uses {
            let info = &self.unit.module.items[used];
            if info.kind == Kind::Test {
                continue;
            }
            let written = info.name.clone();
            let user_name = self.unit.module.items[user].name.clone();
            self.unit.module.file = Some(self.unit.module.items[user].file);
            let Some(hidden) = self.hidden_by(&written) else {
                continue;
            };
            let note = if component.contains(&user) {
                hidden
            } else {
                format!("`{user_name}` uses `{written}`: {hidden}")
            };
            if !notes.contains(&note) {
                notes.push(note);
            }
        }
        self.unit.module.file = saved;
        // The nearest first, a few at most.
        notes.truncate(3);
        notes
    }

    /// Adds to the errors of `component` a note for each use, in it or in
    /// the module's declarations it depends on, of a declaration of the
    /// module that hides an import (D3671: the module's own names win over
    /// a `(..)` import with no warning, so an error says which hid which).
    /// A definition appended anywhere in the namespace can change what an
    /// unchanged one above it calls, and a theorem about that one then
    /// fails far from the cause (SW-6327).
    fn note_hidden_imports(&mut self, component: &[usize], found: &mut [(usize, Diagnostic)]) {
        const NOT_ABOUT_MEANING: &[&str] =
            &[FAILED_DEPENDENCY, USES_FAILED, PARSE, DUPLICATE, AMBIGUOUS];
        let about_meaning = |d: &Diagnostic| {
            d.severity == Severity::Error
                && d.kind != ErrorKind::UnknownName
                && !NOT_ABOUT_MEANING.contains(&d.code)
                && !d.code.starts_with("E-IMPORT")
        };
        if !found.iter().any(|(_, d)| about_meaning(d)) {
            return;
        }
        let notes = self.hidden_import_notes(component);
        for (_, d) in found.iter_mut().filter(|(_, d)| about_meaning(d)) {
            for note in &notes {
                if !d.notes.contains(note) {
                    d.add_note(note.clone());
                }
            }
        }
    }

    /// The names `component`, which failed with `found`, writes that nothing
    /// in scope has, besides those `found` reports: a check stops at the
    /// first (SW-7919). Only for a declaration one of whose errors is such a
    /// name. Read from the names as written, so nothing here follows from
    /// how the elaboration went; each name once, where it is first written.
    /// Not a name whose loss is reported on an import, nor a dotted name
    /// whose first part means something (what follows it may be a field), nor
    /// one the header may be generalised over.
    fn other_unknown_names(
        &mut self,
        items: &[Item],
        component: &[usize],
        found: &[(usize, Diagnostic)],
    ) -> Vec<(usize, Diagnostic)> {
        let unknown = |d: &Diagnostic| d.kind == ErrorKind::UnknownName;
        let mut others = Vec::new();
        let file = self.unit.module.file;
        for &i in component {
            let position = items[i].position;
            let reported: Vec<&Diagnostic> = (found.iter())
                .filter(|(at, d)| *at == position && unknown(d) && self.is_own_error(d))
                .map(|(_, d)| d)
                .collect();
            let mut said: HashSet<String> = (reported.iter())
                .filter_map(|d| Some(d.unknown_name_data()?.to_string()))
                .collect();
            // One error may be about several names, each of which it points to.
            let pointed_to =
                |span| (reported.iter()).any(|d| d.labels.iter().any(|l| l.span == span));
            // After `by` come another language's tactics.
            if reported.is_empty() || said.contains("by") {
                continue;
            }
            said.extend(
                (bound_unseen(items[i].decl, items[i].equations).into_iter())
                    .chain(crate::RESERVED.iter().copied())
                    .map(String::from),
            );
            let refs = decl_refs(items[i].decl, items[i].equations);
            said.extend((refs.iter()).filter_map(|(r, _)| match r {
                Ref::Name(name) if pointed_to(name.span) => Some(name.text.clone()),
                _ => None,
            }));
            self.unit.module.file = Some(self.unit.module.items[i].file);
            for (r, in_header) in refs {
                // Not the names the compiler adds for syntax (`∈`,
                // literals), or makes from what is written.
                let Ref::Name(name) = r else { continue };
                if name.span.start == name.span.end
                    || name.text.starts_with('%')
                    || said.contains(&name.text)
                {
                    continue;
                }
                let generalised = name.text.starts_with(|c: char| c.is_lowercase());
                if in_header && generalised {
                    said.insert(name.text.clone());
                    continue;
                }
                if !matches!(self.resolve(&name.text), crate::scope::Resolved::Missing) {
                    continue;
                }
                said.insert(name.text.clone());
                let d = self.not_found_with(name, &[], Default::default());
                if unknown(&d) && !self.lost_to_a_failed_import(&d) {
                    others.push((position, d));
                }
            }
        }
        self.unit.module.file = file;
        others
    }

    /// The declaration that failed whose key is `key`.
    fn failed_as(&self, key: &str) -> Option<&crate::FailedDecl> {
        self.session.failed_decls.iter().find(|f| f.key() == key)
    }

    /// The declaration of another namespace whose error the one at `key` waits
    /// for, itself or one it uses, and where that is.
    fn failed_source(&self, key: &str) -> Option<(String, Option<Span>)> {
        let sources = &self.session.failed_sources;
        if let Some(source) = sources.get(key) {
            return Some(source.clone());
        }
        // One that would compute through what stands in for a declaration with
        // an error (D3527) isn't among the failed: it is blocked.
        let Some(&(Global::Def(id), _)) = self.scope.stored(key) else {
            return None;
        };
        let blocked = self.blocked_on(id);
        let stands_in = (blocked.into_iter()).find(|goal| self.is_error_stand_in(*goal))?;
        sources.get(&self.assumption_owner(stands_in)?).cloned()
    }

    /// Those of `with_error`, members of `component`, that `item` is or uses.
    fn failures_reached(
        &self,
        item: usize,
        component: &[usize],
        outcome: &crate::guessed_links::Outcome,
        with_error: &[usize],
    ) -> Vec<usize> {
        if with_error.contains(&item) {
            return vec![item];
        }
        let mut reached = self.really_reached(item, component, outcome);
        reached.retain(|j| with_error.contains(j));
        reached
    }

    fn held_with(&self, item: usize, with: usize) -> crate::HeldBack {
        crate::HeldBack {
            name: self.unit.module.shown_name(item),
            with: self.unit.module.shown_name(with),
        }
    }

    /// Notes which of `component`, whose members `waiting` had to stop at an
    /// open goal or at one with an error that stands in for its statement,
    /// wait though nothing they use does ([`Elaborator::held_waiting`]): one
    /// checked together with those, or, of a component that is one
    /// declaration, one that uses such a one and nothing else that waits.
    /// `used` are the definitions it was refused for using.
    fn note_held_waiting(
        &mut self,
        component: &[usize],
        outcome: &crate::guessed_links::Outcome,
        waiting: &[usize],
        used: &[DefId],
    ) {
        let namespace = self.unit.module.namespace.clone().unwrap_or_default();
        for &i in component {
            let defs = self.unit.module.item_defs.get(&i);
            let defs = defs.cloned().unwrap_or_default();
            let mut paths: Vec<String> = (defs.iter())
                .map(|id| self.kernel.def(*id).path().to_string())
                .collect();
            if paths.is_empty() {
                paths.extend(self.unit.module.item_keys.get(&i).cloned());
            }
            (self.session.held_waiting).retain(|(_, path, _)| !paths.contains(path));
            if outcome.finished.contains(&i) {
                continue;
            }
            let held = if component.len() > 1 {
                (self.failures_reached(i, component, outcome, waiting))
                    .is_empty()
                    .then(|| waiting.first().map(|with| self.held_with(i, *with)))
                    .flatten()
            } else {
                self.held_by_what_it_uses(i, used)
            };
            for path in paths {
                if let Some(held) = &held {
                    let entry = (namespace.clone(), path, held.clone());
                    self.session.held_waiting.push(entry);
                }
            }
        }
    }

    /// Why what `item` uses waits, if nothing that uses does, for each that
    /// it names and each of `used`.
    fn held_by_what_it_uses(&self, item: usize, used: &[DefId]) -> Option<crate::HeldBack> {
        let module = &self.unit.module;
        let named = (module.items[item].deps.iter())
            .filter(|dep| dep.speculative.is_none())
            .filter(|dep| module.items[dep.item].status == Status::Unfinished)
            .filter_map(|dep| module.item_defs.get(&dep.item))
            .flatten()
            .copied();
        let mut found = None;
        for id in named.chain(used.iter().copied()) {
            // An assumption stands for what has the goal or the error.
            if self.kernel.def(id).assumption().is_some() {
                return None;
            }
            if self.blocked_on(id).is_empty() {
                continue;
            }
            let held = self.held_waiting(self.kernel.def(id).path())?;
            found.get_or_insert(held);
        }
        found.cloned()
    }

    /// Records where the errors of `component`, which failed with `found`,
    /// come from, and, if it is a test that only failed because of what it
    /// uses, that it is a broken test (D3523). `used_failed` are the keys
    /// of the failed declarations it was refused for using, as noted where
    /// it was refused: if nothing else is wrong with it and one is another
    /// namespace's, it waits for that one. `outcome` says which of a group's
    /// members were finished, and what the others really use.
    fn note_error_source(
        &mut self,
        items: &[Item],
        component: &[usize],
        found: &[(usize, Diagnostic)],
        used_failed: &[String],
        outcome: &crate::guessed_links::Outcome,
    ) {
        let errors: Vec<&Diagnostic> = found
            .iter()
            .map(|(_, d)| d)
            .filter(|d| d.severity == Severity::Error)
            .collect();
        let Some(first) = errors.first() else {
            return;
        };
        // Its only errors are what it uses failing, or a name a failed
        // import lost, which is reported on the import.
        let lost = (errors.iter()).find(|d| self.lost_to_a_failed_import(d));
        let only_dependencies = errors
            .iter()
            .all(|d| d.code == FAILED_DEPENDENCY || self.lost_to_a_failed_import(d));
        let module = &self.unit.module;
        // What it uses that failed: (its name, the source of its error,
        // and the key of the other namespace's declaration it waits for).
        type Used = (String, (String, Option<Span>), Option<String>);
        let mut held = None;
        let used: Option<Used> = if !only_dependencies {
            None
        } else if let Some(key) = (used_failed.iter()).find(|k| !module.names.contains(*k)) {
            let short = key.rsplit('.').next().unwrap_or(key).to_string();
            let source = (self.failed_source(key)).unwrap_or_else(|| (short.clone(), None));
            held = self.failed_as(key).and_then(|f| f.held_back.clone());
            Some((short, source, Some(key.clone())))
        } else {
            // What it names, or else what the refusal found (a dot call is
            // only a speculative dependency).
            let noted = used_failed.iter().filter_map(|k| {
                (module.item_keys.iter())
                    .find(|(_, key)| *key == k)
                    .map(|(i, _)| *i)
            });
            (component.iter())
                .flat_map(|i| &module.items[*i].deps)
                .filter(|d| d.speculative.is_none() && !component.contains(&d.item))
                .map(|d| d.item)
                .chain(noted)
                .find(|i| {
                    !component.contains(i)
                        && module.items[*i].status == Status::Failed
                        && module.error_sources.contains_key(i)
                })
                .and_then(|i| {
                    let source = module.error_sources.get(&i)?.clone();
                    let waits = module.waits_elsewhere.get(&i).cloned();
                    held = (module.item_keys.get(&i))
                        .and_then(|key| self.failed_as(key)?.held_back.clone());
                    Some((module.shown_name(i), source, waits))
                })
                // A declaration of this module's that didn't parse.
                .or_else(|| {
                    let source = used_failed
                        .iter()
                        .find_map(|k| module.parse_failed.get(k))?;
                    Some((source.0.clone(), source.clone(), None))
                })
        };
        // Waiting for a name lost to a failed import, which is all there is
        // to name.
        let used = used.or_else(|| {
            let d = lost.filter(|_| only_dependencies)?;
            // Where the error is printed: the import that lists the name.
            if let Some((name, at)) = self.lost_to_a_failed_item(d) {
                return Some((name.to_string(), (name.to_string(), Some(at)), None));
            }
            // A name a failed `(..)` import may have brought is waiting for
            // that import, which is where the error is printed.
            if let Some((namespace, at)) = self.lost_to_a_failed_wildcard(d) {
                let import = format!("import {namespace} (..)");
                return Some((import.clone(), (import, Some(at)), None));
            }
            if let Some(import) = self.lost_to_an_unparsed_import(d) {
                let at = import.span;
                let import = match &import.path {
                    Some(path) => format!("import {path}"),
                    None => "import".to_string(),
                };
                return Some((import.clone(), (import, Some(at)), None));
            }
            let name = d.unknown_name_data()?;
            Some((name.to_string(), (name.to_string(), d.primary_span()), None))
        });
        // The member of a group whose error it is, not just the first.
        let own_first = found.iter().find(|(_, d)| self.is_own_error(d));
        let owner = (component.iter().copied())
            .find(|i| own_first.is_some_and(|(position, _)| items[*i].position == *position))
            .unwrap_or(component[0]);
        let source = match &used {
            Some((_, source, _)) => source.clone(),
            None => (
                module.shown_name(owner),
                own_first.map_or(*first, |(_, d)| d).primary_span(),
            ),
        };
        let own = !only_dependencies || used.is_none();
        let namespace = self.unit.module.namespace.clone().unwrap_or_default();
        // One that only follows from another's isn't what the group waits for,
        // if it has one that doesn't.
        let with_error: Vec<usize> = (component.iter().copied())
            .filter(|i| {
                (found.iter()).any(|(at, d)| {
                    *at == items[*i].position
                        && d.severity == Severity::Error
                        && (own_first.is_none() || self.is_own_error(d))
                })
            })
            .collect();
        for &i in component {
            if outcome.finished.contains(&i) {
                continue;
            }
            let failed_itself = (found.iter())
                .any(|(at, d)| *at == items[i].position && d.severity == Severity::Error);
            // The members with an error that it uses.
            let reached = self.failures_reached(i, component, outcome, &with_error);
            let with = match reached.is_empty() && !failed_itself {
                true => with_error.first().copied(),
                false => None,
            };
            // In a group, a member with an error of its own is what its
            // users wait for, at that error.
            let own_here = found
                .iter()
                .find(|(position, d)| *position == items[i].position && self.is_own_error(d));
            let source = match (&used, own_here) {
                (None, Some((_, d))) if component.len() > 1 => {
                    (self.unit.module.shown_name(i), d.primary_span())
                }
                // The first of the group's errors, if it uses that one.
                (None, None) if !reached.is_empty() && !reached.contains(&owner) => {
                    let at = items[reached[0]].position;
                    let error = found.iter().find(|(p, d)| *p == at && self.is_own_error(d));
                    let name = self.unit.module.shown_name(reached[0]);
                    (name, error.and_then(|(_, d)| d.primary_span()))
                }
                _ => source.clone(),
            };
            let held_back = match with {
                Some(with) => Some(self.held_with(i, with)),
                None => held.clone(),
            };
            self.unit.module.error_sources.insert(i, source.clone());
            if let Some((_, _, Some(key))) = &used {
                self.unit.module.waits_elsewhere.insert(i, key.clone());
            }
            let info = &self.unit.module.items[i];
            let failed = crate::FailedDecl {
                namespace: namespace.clone(),
                name: info.name.clone(),
                theorem: matches!(items[i].decl, Decl::Signature { theorem: true, .. }),
                test: info.kind == Kind::Test,
                root: source.0.clone(),
                error_at: source.1,
                held_back,
                // A member of a group with no error of its own isn't one:
                // it waits for the member that has.
                own: own && (component.len() == 1 || own_here.is_some() || own_first.is_none()),
                library: self.unit.loading_prelude,
                hidden: false,
                instance_of: match items[i].decl {
                    Decl::Signature {
                        instance: true, ty, ..
                    } => signature_head(ty),
                    _ => None,
                },
                shown: (self.unit.module.marked.contains_key(&i)
                    || self.unit.module.marked_keys.contains_key(&i))
                .then(|| self.unit.module.shown_name(i)),
            };
            let log = &mut self.session.failed_decls;
            log.retain(|f| (&f.namespace, &f.name) != (&failed.namespace, &failed.name));
            log.push(failed);
        }
        let [i] = component else {
            return;
        };
        let Decl::Test { name, span, .. } = items[*i].decl else {
            return;
        };
        let uses = match used {
            Some((uses, _, _)) => uses,
            None => name.to_string(),
        };
        let broken = BrokenTest {
            name: name.to_string(),
            namespace,
            span: *span,
            uses,
            broken: source.0,
            error_at: source.1,
            own,
        };
        self.session.broken_tests.push(broken);
    }

    /// Step 1: the module's declarations, with every name they declare
    /// entered as unchecked. A declaration whose own name is taken is
    /// reported and left out; one with a constructor or operation whose name
    /// is taken is reported and fails.
    fn collect<'m>(
        &mut self,
        files: &[SourceUnit<'m>],
        marks: &'m [crate::marks::Reading],
        diagnostics: &mut Vec<(usize, Diagnostic)>,
    ) -> (Vec<Item<'m>>, Vec<Span>) {
        let mut items = Vec::new();
        let mut decl_spans: Vec<Span> = Vec::new();
        // The position of each file's first declaration.
        let mut file_starts = Vec::new();
        let mut test_names: HashMap<&str, Span> = HashMap::default();
        for (file, unit) in files.iter().enumerate() {
            let decls: &'m [Decl] = &unit.module.decls;
            let base = decl_spans.len();
            file_starts.push(base);
            // A placeholder's position is the one after its type's, as if
            // it were written there. `shift[i]` is how many come before
            // declaration `i`.
            let placeholders = &marks[file].placeholders;
            let mut shift = Vec::with_capacity(decls.len());
            for (local, decl) in decls.iter().enumerate() {
                shift.push(decl_spans.len() - base - local);
                decl_spans.push(decl.span());
                decl_spans.extend(
                    (placeholders.iter().filter(|p| p.ty == local)).map(|p| p.signature.span()),
                );
            }
            diagnostics.extend(
                (marks[file].errors.iter())
                    .map(|(local, d)| (base + local + shift[*local], d.clone())),
            );
            let mut i = 0;
            while i < decls.len() {
                let equations_for = |name: &str, from: usize| {
                    let mut j = from;
                    while let Some(Decl::Equation { name: n, .. }) = decls.get(j)
                        && n.text == name
                    {
                        j += 1;
                    }
                    j
                };
                let local = i;
                let position = base + local + shift[local];
                let (decl, equations) = match &decls[i] {
                    Decl::Signature { name, .. } => {
                        let end = equations_for(&name.text, i + 1);
                        i = end;
                        (&decls[local], &decls[local + 1..end])
                    }
                    // A `def` header always carries its type, so the parser
                    // never produces an arm without its signature in front.
                    Decl::Equation { .. } => unreachable!("an equation without a signature"),
                    decl => {
                        i += 1;
                        (decl, &decls[..0])
                    }
                };
                // The core's and the library files' tests run under the
                // library test target (`library_tests`), and are skipped
                // otherwise, except in the files `check --std` names, whose
                // tests it checks (`check_library_targets_with_tests`).
                if self.unit.loading_prelude
                    && !self.options.library_tests
                    && !self.loading_with_tests()
                    && matches!(decl, Decl::Test { .. })
                {
                    if self.present.nav.is_some() || self.lints_on() {
                        self.unit.module.test_names.extend(
                            decl_refs(decl, &[])
                                .into_iter()
                                .filter_map(|(r, _)| match r {
                                    // Not the names the compiler adds for
                                    // syntax (`∈`, literals), which are
                                    // written nowhere.
                                    Ref::Name(n) if n.span.start != n.span.end => {
                                        Some((file, n.clone()))
                                    }
                                    _ => None,
                                }),
                        );
                    }
                    continue;
                }
                if let Decl::Test { name, span, .. } = decl {
                    if let Some(earlier) = test_names.get(name.as_str()) {
                        diagnostics.push((
                            position,
                            error(
                                DUPLICATE,
                                *span,
                                format!("there's already a test called \"{name}\""),
                            )
                            .with_label(*earlier, "first defined here"),
                        ));
                        continue;
                    }
                    test_names.insert(name, *span);
                }
                let status = Status::Waiting;
                let instance = matches!(decl, Decl::Signature { instance: true, .. });
                let (kind, name, span, synonym) = match decl {
                    Decl::Data { name, .. } => (Kind::Data, name.text.clone(), name.span, false),
                    Decl::Ability { name, .. } => {
                        (Kind::Ability, name.text.clone(), name.span, false)
                    }
                    Decl::Signature { name, synonym, .. } => {
                        (Kind::Def, name.text.clone(), name.span, *synonym)
                    }
                    Decl::Rules { name, .. } => (Kind::Def, name.text.clone(), name.span, false),
                    Decl::Test { name, span, .. } => {
                        (Kind::Test, format!("test \"{name}\""), *span, false)
                    }
                    Decl::Equation { .. } => unreachable!("equations go with signatures"),
                };
                // Worked out once the names are registered.
                let decides = false;
                self.unit.module.items.push(ItemInfo {
                    name,
                    span,
                    position,
                    file,
                    kind,
                    synonym,
                    deps: Vec::new(),
                    component: 0,
                    status,
                    decides,
                    function: false,
                    theorem: matches!(decl, Decl::Signature { theorem: true, .. }),
                    instance,
                    interface: None,
                    head: None,
                    ran_out: false,
                    reading: crate::reading::written_reading(decl),
                });
                items.push(Item {
                    decl,
                    equations,
                    position,
                });
                for (n, placeholder) in (placeholders.iter().filter(|p| p.ty == local)).enumerate()
                {
                    let decl = &placeholder.signature;
                    let Decl::Signature { name, .. } = decl else {
                        unreachable!("a placeholder is a signature")
                    };
                    self.unit.module.items.push(ItemInfo {
                        name: name.text.clone(),
                        span: name.span,
                        position: position + 1 + n,
                        file,
                        kind: Kind::Def,
                        synonym: false,
                        deps: Vec::new(),
                        component: 0,
                        status: Status::Waiting,
                        decides: false,
                        function: false,
                        theorem: false,
                        instance: true,
                        interface: None,
                        head: None,
                        ran_out: false,
                        reading: crate::reading::written_reading(decl),
                    });
                    items.push(Item {
                        decl,
                        equations: &placeholder.equations,
                        position: position + 1 + n,
                    });
                }
            }
        }
        // Names without a qualifier, then each file's imports of the library's,
        // then qualified names, then each file's imports of the module's own
        // namespaces. Imports are per file (docs/proposals/multi-file.md
        // §4.4); an import error is reported at its file's first declaration.
        let mut import_errors: Vec<(usize, Diagnostic)> = Vec::new();
        let mut left_out = HashSet::default();
        for qualified in [false, true] {
            if qualified {
                self.add_file_imports(files, &file_starts, false, &mut import_errors);
            }
            for (index, item) in items.iter().enumerate() {
                let main = declared_names(item.decl).0;
                self.unit.module.file = Some(self.unit.module.items[index].file);
                if main.as_ref().is_some_and(|m| m.text.contains('.')) == qualified
                    && let Err(d) = self.register(index, item.decl)
                {
                    let (d, fatal) = *d;
                    // Two marked types of one name: the types' error says so.
                    if fatal
                        && (marks[self.unit.module.items[index].file]
                            .placeholders
                            .iter())
                        .any(|p| std::ptr::eq(&p.signature, item.decl))
                    {
                        left_out.insert(index);
                        continue;
                    }
                    let duplicate = d.code == DUPLICATE && fatal;
                    let error_at = d.primary_span();
                    diagnostics.push((item.position, d));
                    if fatal {
                        left_out.insert(index);
                        // A name declared twice means one thing or the
                        // other to each use, and which isn't known: the
                        // first declaration is taken as failed, so a use
                        // of either isn't reported as a type error of its
                        // own, only the duplicate is.
                        if duplicate
                            && let Some(main) = declared_names(item.decl).0
                            && let Ok(key) = self.declaration_key(&main)
                            && let Some((Global::Unchecked(first), _)) = self.scope.stored(&key)
                            && !left_out.contains(first)
                        {
                            self.unit.module.items[*first].status = Status::Failed;
                            // The duplicate is its error, which what
                            // uses it waits for: the summary counts it,
                            // not them.
                            let name = self.unit.module.items[*first].name.clone();
                            self.unit
                                .module
                                .error_sources
                                .insert(*first, (name.clone(), error_at));
                            let namespace = self.unit.module.namespace.clone().unwrap_or_default();
                            let log = &mut self.session.failed_decls;
                            log.retain(|f| (&f.namespace, &f.name) != (&namespace, &name));
                            log.push(crate::FailedDecl {
                                namespace,
                                name: name.clone(),
                                theorem: matches!(
                                    items[*first].decl,
                                    Decl::Signature { theorem: true, .. }
                                ),
                                test: false,
                                root: name,
                                error_at,
                                held_back: None,
                                own: true,
                                library: self.unit.loading_prelude,
                                hidden: false,
                                instance_of: None,
                                shown: None,
                            });
                        }
                    } else {
                        self.unit.module.items[index].status = Status::Failed;
                    }
                }
            }
        }
        self.add_file_imports(files, &file_starts, true, &mut import_errors);
        // Functions for other namespaces' types, found now that the imports
        // that name the types are in place. Each was registered under the
        // key it has as an extension (`P.Spec.Grid.probe`).
        for (index, item) in items.iter().enumerate() {
            if left_out.contains(&index) {
                continue;
            }
            let Some(main) = declared_names(item.decl).0 else {
                continue;
            };
            self.unit.module.file = Some(self.unit.module.items[index].file);
            let Some(target) = self.extension_target(&main) else {
                continue;
            };
            match self.check_extension(item.decl, &main, &target) {
                Ok(()) => match self.declaration_key(&main) {
                    Ok(key) => {
                        let ns = self.current_namespace().unwrap_or_default().to_string();
                        self.scope.add_extension(&key, &target, &ns)
                    }
                    Err(d) => {
                        diagnostics.push((item.position, d));
                        self.unit.module.items[index].status = Status::Failed;
                    }
                },
                Err(d) => {
                    diagnostics.push((item.position, d));
                    self.unit.module.items[index].status = Status::Failed;
                }
            }
        }
        // Whether a signature's result is the library's `Decidable`, by what
        // its head means here, not how it's spelt.
        let decidable = self.kernel.env.registry().data(Builtin::Decidable);
        for (index, item) in items.iter().enumerate() {
            self.unit.module.file = Some(self.unit.module.items[index].file);
            if let Decl::Signature {
                ty, instance: true, ..
            } = item.decl
                && let Some(head) = result_head(ty)
            {
                self.unit.module.items[index].decides = decidable.is_some()
                    && matches!(self.named(&head.text), Some((Global::Data(d), _)) if Some(*d) == decidable);
            }
        }
        for (index, item) in items.iter().enumerate() {
            if let Decl::Signature { ty, .. } = item.decl {
                self.unit.module.items[index].function = is_function_type(ty);
            }
        }
        for (index, item) in items.iter().enumerate() {
            if let Decl::Signature {
                ty, instance: true, ..
            } = item.decl
                && let Some(head) = result_head(ty)
            {
                self.unit.module.file = Some(self.unit.module.items[index].file);
                self.unit.module.items[index].interface = self.named(&head.text).map(|(g, _)| *g);
                self.unit.module.items[index].head = instance_head(ty)
                    .and_then(|n| self.named_type_first(&n.text))
                    .map(|(g, _)| g);
            }
        }
        self.unit.module.file = None;
        // A type of words with an instance of its own as a map's key keeps
        // that one.
        for (index, item) in items.iter().enumerate() {
            let info = &self.unit.module.items[index];
            let is_key = info.instance
                && (marks[info.file].placeholders.iter())
                    .any(|p| p.is_key() && std::ptr::eq(&p.signature, item.decl));
            let written = |(other, own): (usize, &ItemInfo)| {
                other != index
                    && own.instance
                    && own.interface == info.interface
                    && own.head == info.head
            };
            if is_key
                && info.head.is_some()
                && !left_out.contains(&index)
                && self.unit.module.items.iter().enumerate().any(written)
            {
                if let Some(name) = declared_names(item.decl).0
                    && let Ok(key) = self.declaration_key(&name)
                {
                    self.scope.forget(&key);
                    self.unit.module.names.remove(&key);
                }
                left_out.insert(index);
            }
        }
        self.declare_parse_failed(files);
        diagnostics.extend(import_errors);
        // A declaration whose own name is taken is left out.
        if !left_out.is_empty() {
            let mut kept = Vec::new();
            let mut infos = Vec::new();
            let old = std::mem::take(&mut self.unit.module.items);
            let mut renumber = HashMap::default();
            for (index, (item, info)) in items.into_iter().zip(old).enumerate() {
                if !left_out.contains(&index) {
                    renumber.insert(index, kept.len());
                    kept.push(item);
                    infos.push(info);
                }
            }
            // The interface and head of an instance were looked up before
            // the declarations were left out, so they name the old indices.
            for info in &mut infos {
                for global in [&mut info.interface, &mut info.head] {
                    if let Some(Global::Unchecked(i)) = global {
                        // Looked up by name, so it's the declaration that
                        // kept the name, never one left out.
                        if let Some(&new) = renumber.get(i) {
                            *i = new;
                        } else {
                            *global = None;
                        }
                    }
                }
            }
            self.unit.module.items = infos;
            for key in &self.unit.module.names {
                if let Some((Global::Unchecked(i), _)) = self.scope.stored(key)
                    && let Some(&new) = renumber.get(i)
                {
                    self.scope.set_global(key, |g| *g = Global::Unchecked(new));
                }
            }
            return (kept, decl_spans);
        }
        (items, decl_spans)
    }

    /// The names of declarations that failed to parse are declared as
    /// failed (unless something else already declared them), so a use of
    /// one is `E-FAILED-DEPENDENCY` (which goes without saying, the syntax
    /// error having been reported) rather than `E-UNKNOWN-NAME`.
    fn declare_parse_failed(&mut self, files: &[SourceUnit]) {
        for unit in files {
            for failed in &unit.module.failed {
                if failed.kind == ast::FailedKind::Test {
                    continue;
                }
                let name = &failed.name;
                let Ok(key) = self.declaration_key(name) else {
                    continue;
                };
                if self.scope.has(&key) {
                    continue;
                }
                self.scope.insert(&key, Global::Failed, name.span, false);
                if let Some(target) = self.extension_target(name) {
                    let ns = self.current_namespace().unwrap_or_default().to_string();
                    self.scope.add_extension(&key, &target, &ns);
                }
                (self.unit.module.parse_failed)
                    .insert(key.clone(), (name.text.clone(), failed.error_at));
                self.unit.module.names.insert(key);
            }
        }
    }

    /// Adds each file's imports to its own table (`own` as in
    /// [`Elaborator::add_imports`]); errors are positioned at the file's
    /// first declaration.
    pub(crate) fn add_file_imports(
        &mut self,
        files: &[SourceUnit],
        file_starts: &[usize],
        own: bool,
        errors: &mut Vec<(usize, Diagnostic)>,
    ) {
        for (file, unit) in files.iter().enumerate() {
            self.unit.module.file = Some(file);
            let mut found = Vec::new();
            self.add_imports(&unit.module.imports, own, &mut found);
            errors.extend(found.into_iter().map(|d| (file_starts[file], d)));
        }
        self.unit.module.file = None;
    }

    /// The file whose imports name lookup uses: the one the item being
    /// elaborated is in, or the one being registered; file 0 when nothing is
    /// (so `eval`, the REPL and `main` see a single file's imports).
    pub(crate) fn current_file(&self) -> usize {
        self.unit
            .module
            .file
            .or_else(|| {
                self.unit
                    .module
                    .item
                    .map(|i| self.unit.module.items[i].file)
            })
            .unwrap_or(0)
    }

    /// Enters the names declaration `index` declares as unchecked. The error
    /// is fatal (the declaration is left out) when its own name can't be
    /// registered.
    fn register(&mut self, index: usize, decl: &Decl) -> Result<(), Box<(Diagnostic, bool)>> {
        let (main, members) = declared_names(decl);
        let Some(main) = main else {
            return Ok(());
        };
        let key = self
            .declaration_key(&main)
            .map_err(|d| Box::new((d, true)))?;
        self.new_module_name(&key, &main)
            .map_err(|d| Box::new((d, true)))?;
        if !main.text.contains('.') && self.unit.module.items[index].kind == Kind::Def {
            self.clashes_with_follower(&main)
                .map_err(|d| Box::new((d, true)))?;
        }
        self.scope
            .insert(&key, Global::Unchecked(index), main.span, false);
        self.unit.module.names.insert(key.clone());
        self.unit.module.item_keys.insert(index, key.clone());
        let mut result = Ok(());
        for (k, (member, follower)) in members.iter().enumerate() {
            let within = members[..k].iter().find(|(o, _)| o.text == member.text);
            let member_key = Self::member_key(&key, &member.text);
            let checked = match within {
                Some((earlier, _)) => Err(error(
                    DUPLICATE,
                    member.span,
                    format!("`{}` is already defined", member.text),
                )
                .with_label(earlier.span, "first defined here")),
                None => self
                    .new_module_name(&member_key, member)
                    .and_then(|()| match follower {
                        true => self.clashes_with_def(&key, member),
                        false => Ok(()),
                    }),
            };
            match checked {
                Ok(()) => {
                    self.scope.insert(
                        &member_key,
                        Global::Unchecked(index),
                        member.span,
                        *follower,
                    );
                    self.unit.module.names.insert(member_key);
                }
                Err(d) => {
                    if result.is_ok() {
                        result = Err(Box::new((d, false)));
                    }
                }
            }
        }
        result
    }

    /// A definition at the namespace's root named like a constructor or
    /// operation already registered at its root: both would be the short
    /// name's meaning, so each use would be `E-AMBIGUOUS`. The clash is
    /// reported once, at the later of the two.
    fn clashes_with_follower(&self, main: &ast::Name) -> crate::Result<()> {
        if self.unit.loading_prelude {
            return Ok(());
        }
        let root = self.root();
        for follower in self.followers_named(&main.text) {
            let owner = crate::scope::parent(follower).unwrap_or("");
            if owner.strip_prefix(root).is_some_and(|p| !p.contains('.'))
                && self.unit.module.names.contains(follower.as_str())
                && let Some((_, previous)) = self.scope.get(follower)
            {
                return Err(error(
                    DUPLICATE,
                    main.span,
                    format!(
                        "`{}` is already a constructor of `{}`",
                        main.text,
                        crate::scope::display(owner)
                    ),
                )
                .with_label(previous, "first defined here")
                .with_note(format!(
                    "a short name can't mean both a definition and a constructor: rename \
                     one, or write the constructor as `{}`",
                    crate::scope::display(follower)
                )));
            }
        }
        Ok(())
    }

    /// A constructor or operation `member` of the declaration at `owner`,
    /// named like a definition already registered at the namespace's root
    /// ([`Self::clashes_with_follower`], the other way round).
    fn clashes_with_def(&self, owner: &str, member: &ast::Name) -> crate::Result<()> {
        if self.unit.loading_prelude {
            return Ok(());
        }
        let key = format!("{}{}", self.root(), member.text);
        let at_root = owner
            .strip_prefix(self.root())
            .is_some_and(|p| !p.contains('.'));
        if at_root
            && self.is_root_def(&key)
            && let Some((_, previous)) = self.scope.get(&key)
            && self.unit.module.names.contains(&key)
        {
            return Err(error(
                DUPLICATE,
                member.span,
                format!("`{}` is already defined", member.text),
            )
            .with_label(previous, "first defined here")
            .with_note(format!(
                "a short name can't mean both a definition and a constructor: rename one, \
                 or write the constructor as `{}`",
                crate::scope::display(&Self::member_key(owner, &member.text))
            )));
        }
        Ok(())
    }

    /// Whether `key` is a definition (not a type or ability) of this
    /// module, at its root.
    fn is_root_def(&self, key: &str) -> bool {
        matches!(
            self.scope.get(key),
            Some((Global::Unchecked(j), _)) if self.unit.module.items[j].kind == Kind::Def
        )
    }

    /// A name a module declaration claims: not built in, and not already
    /// taken (by an earlier module or earlier in this one).
    fn new_module_name(&self, key: &str, n: &ast::Name) -> crate::Result<()> {
        if self.is_reserved(&n.text) {
            return Err(error(
                DUPLICATE,
                n.span,
                format!("`{}` is built in and can't be redefined", n.text),
            ));
        }
        if let Some(previous) = self.taken(key) {
            return Err(error(
                DUPLICATE,
                n.span,
                format!("`{}` is already defined", n.text),
            )
            .with_label(previous, "first defined here"));
        }
        Ok(())
    }

    /// Where `key` is declared already, if it is. Not a name a cache replay
    /// that failed part way declared for this namespace (as a failure),
    /// which elaborating the namespace claims again in the same place
    /// (`cache`).
    fn taken(&self, key: &str) -> Option<Span> {
        let (global, span) = self.scope.get(key)?;
        if matches!(global, Global::Failed) && self.session.replayed_names.contains(key) {
            return None;
        }
        Some(span)
    }

    /// Step 2: what each declaration refers to. Also the library files the
    /// module uses (`library.rs`).
    fn dependencies(&mut self, items: &[Item]) -> crate::library::Needs {
        let mut needs = crate::library::Needs::default();
        let own = self.scope.loading;
        let library = self.library_index();
        // `D.All` for a data type `D` of this module that doesn't declare it:
        // generated with the nested types that hold `D` (`derive_induct.rs`).
        let mut alls: Vec<(usize, usize, Span)> = Vec::new();
        let mut referenced: HashSet<String> = HashSet::default();
        let mut has_test = false;
        let mut mentions_abort = false;
        let mut unbound: HashSet<Span> = HashSet::default();
        for (index, item) in items.iter().enumerate() {
            has_test |= matches!(item.decl, Decl::Test { .. });
            self.unit.module.file = Some(self.unit.module.items[index].file);
            let mut deps = Vec::new();
            let names = &self.unit.module.names;
            let mut add = |r: Ref<'_>, in_header: bool| {
                let mut namespace = None;
                // `f.unfold`, with `f` a declaration that has a member
                // `unfold` (its equation, say): exactly that member, not
                // every `.unfold` of the module.
                if let Ref::Dot(n, field, Some(Receiver::Call(owner, 0))) = &r
                    && let Some(global) = self.member_of_name(&owner.text, field)
                {
                    if let Global::Unchecked(j) = global {
                        deps.push(Dep {
                            item: j,
                            span: n.span,
                            in_header,
                            speculative: None,
                        });
                    }
                    return;
                }
                let (n, mut fields) = match r {
                    Ref::Name(n) => (n, Vec::new()),
                    Ref::Dot(n, field, receiver) => {
                        namespace = receiver
                            .and_then(|r| self.receiver_head(r, index, items))
                            .and_then(|head| self.dot_namespace(head));
                        (n, vec![field])
                    }
                };
                if fields.is_empty()
                    && let crate::scope::Resolved::Found {
                        global, rest, key, ..
                    } = self.resolve(&n.text)
                {
                    referenced.insert(match rest.is_empty() {
                        true => key.to_string(),
                        false => format!("{key}.{}", rest.join(".")),
                    });
                    if let Global::Unchecked(j) = global {
                        deps.push(Dep {
                            item: j,
                            span: n.span,
                            in_header,
                            speculative: None,
                        });
                        if rest.len() == 1 && rest[0] == "All" {
                            alls.push((index, j, n.span));
                        }
                    }
                    fields = rest;
                } else if fields.is_empty()
                    && let crate::scope::Resolved::Ambiguous(keys, _) = self.resolve(&n.text)
                {
                    // A type declared further on whose name a constructor
                    // has too: where a type is written the name means it, so
                    // it is checked first.
                    if let Some(key) = self.only_unchecked_type(&keys)
                        && let Some((Global::Unchecked(j), _)) = self.scope.get(key)
                        && j != index
                    {
                        deps.push(Dep {
                            item: j,
                            span: n.span,
                            in_header,
                            speculative: None,
                        });
                    }
                }
                // Dot notation: its target isn't known until the receiver's
                // type is, so every declaration of this module that it
                // could mean (§5).
                for field in fields {
                    let suffix = format!(".{field}");
                    // A receiver of a written data type `T` means a method of
                    // `T`, which may be declared in any namespace (`Path.extend`
                    // in a proofs namespace beside `Path`'s): a key ending in
                    // `T.field`, with `T` the type's simple name.
                    let method = namespace
                        .as_ref()
                        .map(|ns| format!("{}{suffix}", ns.rsplit('.').next().unwrap_or(ns)));
                    for key in names.iter().filter(|k| match &method {
                        Some(method) => *k == method || k.ends_with(&format!(".{method}")),
                        None => k.ends_with(&suffix),
                    }) {
                        if let Some((Global::Unchecked(j), _)) = self.scope.get(key) {
                            // A rule set has no fields or methods: `p.words`
                            // is never the set `words`.
                            if matches!(items[j].decl, Decl::Rules { .. }) {
                                continue;
                            }
                            deps.push(Dep {
                                item: j,
                                span: n.span,
                                in_header,
                                // Not a guess when the receiver's type is known.
                                speculative: namespace.is_none().then(|| {
                                    format!(
                                        "`.{field}` might mean `{}`",
                                        crate::scope::display(key)
                                    )
                                }),
                            });
                        }
                    }
                }
            };
            // The codecs a mark's attributes name: its instance waits for them.
            let marked = self.unit.module.marked.get(&index);
            let marked = marked.map(|item| item.marked.clone());
            let values = marked.iter().flat_map(|marked| marked.values());
            let written = decl_refs(item.decl, item.equations);
            if own.is_none() {
                let bound = bound_unseen(item.decl, item.equations);
                unbound.extend((written.iter()).filter_map(|(r, in_header)| match r {
                    // A header may be generalised over a small letter's name.
                    Ref::Name(n)
                        if n.span.start < n.span.end
                            && !bound.contains(&n.text.as_str())
                            && !bound.contains(&head_variable(&n.text))
                            && !(*in_header && n.text.starts_with(char::is_lowercase)) =>
                    {
                        Some(n.span)
                    }
                    _ => None,
                }));
            }
            let refs = (written.into_iter()).chain(values.map(|name| (Ref::Name(name), false)));
            for (r, in_header) in refs {
                mentions_abort |= match &r {
                    Ref::Name(n) => n.text.rsplit('.').next() == Some("Abort"),
                    Ref::Dot(_, field, _) => field.starts_with("orAbort"),
                };
                if matches!(r, Ref::Name(n) if std::ptr::eq(n, &*WALK_MARKER)) {
                    continue;
                }
                if !self.note_reference(library.as_deref(), &r, &mut needs) {
                    continue;
                }
                add(r, in_header);
            }
            self.unit.module.items[index].deps = deps;
        }
        self.unit.module.unbound = Rc::new(unbound);
        // A test that performs `Abort` is checked through
        // `Std.Fail.testOutcome` (`load_test_outcome`), whose file no source
        // names and which would load part way through the namespace, so
        // that the check cache couldn't record it (the recorders refuse a
        // unit whose library files changed while it ran). It is known only
        // by elaborating a test whether it performs abilities, so load the
        // file up front where the namespace has a test and mentions
        // `Abort`. A guess that misses (the ability comes in through a call
        // that names nothing, `xs.head.orAbort`) only leaves the namespace
        // uncached, as it was. A library file's own tests don't: its file
        // is one the library's others are built on, and this could cycle.
        if own.is_none()
            && has_test
            && mentions_abort
            && let Some(index) = &library
            && let Some(f) = index.owner(crate::TEST_OUTCOME)
        {
            needs.files.insert(f);
        }
        for (index, d, span) in alls {
            if self.unit.module.items[d].kind != Kind::Data {
                continue;
            }
            let holders: Vec<usize> = (0..self.unit.module.items.len())
                .filter(|&x| {
                    x != d
                        && x != index
                        && self.unit.module.items[x].kind == Kind::Data
                        && self.unit.module.items[x]
                            .deps
                            .iter()
                            .any(|dep| dep.item == d)
                })
                .collect();
            let name = self.unit.module.items[d].name.clone();
            for x in holders {
                self.unit.module.items[index].deps.push(Dep {
                    item: x,
                    span,
                    in_header: false,
                    speculative: Some(format!(
                        "`{name}.All` is generated with a type that holds `{name}`"
                    )),
                });
            }
        }
        // A program that writes a range and reaches `arithmetic`'s library
        // (`auto` uses it where reached) gets the `Int` range's lemmas, with which `arithmetic` reads
        // `x ∈ a ..< b` as its bounds; the range alone needs only
        // `Int/Range.sw`, kept light since every range loads it.
        if own.is_none()
            && let Some(index) = &library
            && let (Some(range), Some(omega), Some(lemmas)) = (
                index.owner(&RANGE[1].text),
                index.owner(crate::omega::LIBRARY[0]),
                index.owner(construct_needs::also(Construct::Range)),
            )
            && needs.files.contains(&range)
            && index.closure(&needs.files, &|_| false).contains(&omega)
        {
            needs.files.insert(lemmas);
        }
        // An enumeration's derived `T.after` and `T.before` (`derive_index.rs`)
        // are proved with the cycle lemmas, which no source reference names.
        if own.is_none()
            && let Some(index) = &library
            && let Some(cycle) = index.owner(construct_needs::also(Construct::Enumeration)).filter(|&f| f != 0)
            && items.iter().any(|item| {
                matches!(item.decl, Decl::Data { params, indices, ctors, record: false, interface: false, new_type: None, .. }
                    if params.is_empty() && indices.is_empty()
                        && !ctors.is_empty() && ctors.iter().all(|c| c.fields.is_empty()))
            })
        {
            needs.files.insert(cycle);
        }
        self.unit.module.referenced = referenced;
        self.unit.module.file = None;
        if let Some(f) = own {
            needs.files.remove(&f);
        }
        needs
    }

    /// Notes in `needs` what the reference `r` of one of the module's items
    /// needs of the `library`. Whether `r` is one as written, and not a mark
    /// for what the item's tactics may apply.
    fn note_reference(
        &self,
        library: Option<&crate::library::LibraryIndex>,
        r: &Ref<'_>,
        needs: &mut crate::library::Needs,
    ) -> bool {
        let own = self.scope.loading;
        let is = |name: &ast::Name| matches!(r, Ref::Name(n) if std::ptr::eq(*n, name));
        // A library file's ranges read on `Int` only where its index
        // entry needs `Int/Range.sw` (`LibraryIndex`'s edges): that
        // file is built on the list files' own ranges.
        if let (Some(f), Some(index)) = (own, library)
            && is(&RANGE[1])
            && index
                .owner(&RANGE[1].text)
                .is_none_or(|range| !index.files[f].edges.contains(&range))
        {
            return false;
        }
        // A library file's list literals may be a `List`'s, and
        // `NonEmptyList`'s file is built on the list files: a library
        // file that builds a `NonEmptyList` this way names
        // `prependList` (or `appendList`) itself.
        if own.is_some() && (is(&PREPEND_LIST) || is(&APPEND_LIST)) {
            return false;
        }
        if is(&HANDLER_MARKER) {
            let file = library
                .filter(|_| own.is_none())
                .and_then(|index| index.moved_pure());
            needs.files.extend(file.map(|(_, file)| *file));
            return false;
        }
        let applied: Option<&[ast::Name]> = if is(&RING_MARKER) {
            Some(&*crate::ring::GENERIC_NAMES)
        } else if is(&AND_SIDES_MARKER) {
            Some(&*crate::auto::AND_SIDES_LEMMAS)
        } else if is(&REWRITE_MARKER) {
            Some(&*crate::omega::LIBRARY_NAMES)
        } else {
            None
        };
        if let Some(names) = applied {
            if let Some(index) = library
                && own.is_none()
            {
                for name in names {
                    self.note_library_use(index, &Ref::Name(name), needs);
                }
            }
            return false;
        }
        if let Some(index) = library {
            self.note_library_use(index, r, needs);
        }
        true
    }

    /// Checks what of the module needs nothing of the library files that
    /// didn't load, for its own mistakes to be told beside `lost`, the
    /// library's errors (SW-8447). The rest is left out: its errors would only
    /// follow from those.
    #[cold]
    fn check_without_lost_files(
        &mut self,
        namespace: Option<&str>,
        planned: &mut Planned,
        mut lost: Vec<Diagnostic>,
        mut diagnostics: Vec<(usize, Diagnostic)>,
    ) -> Vec<Diagnostic> {
        let whole = self.library_stack_is_empty() && !lost.iter().any(crate::undo::fatal);
        if whole && self.load_unbroken_reach() {
            let index = self.library_index().expect("a file of it didn't load");
            let mut left_out = Vec::with_capacity(planned.items.len());
            for (i, item) in planned.items.iter().enumerate() {
                self.unit.module.file = Some(self.unit.module.items[i].file);
                let mut needs = crate::library::Needs::default();
                for (r, _) in decl_refs(item.decl, item.equations) {
                    self.note_reference(Some(&index), &r, &mut needs);
                }
                left_out.push(self.needs_broken_file(&needs));
            }
            self.unit.module.file = None;
            loop {
                let more: Vec<usize> = (0..left_out.len())
                    .filter(|&i| {
                        let deps = &self.unit.module.items[i].deps;
                        !left_out[i] && deps.iter().any(|dep| left_out[dep.item])
                    })
                    .collect();
                if more.is_empty() {
                    break;
                }
                more.into_iter().for_each(|i| left_out[i] = true);
            }
            self.module_order(namespace, planned);
            for component in &planned.order {
                if !component.iter().any(|&i| left_out[i]) {
                    self.next_component(namespace, planned, component, &mut diagnostics);
                }
            }
            self.clear_metas();
            self.unit.module.current.clear();
        }
        self.fail_unchecked_names();
        diagnostics.retain(|(_, d)| d.severity != Severity::Warning);
        diagnostics.sort_by_key(|(position, _)| *position);
        lost.extend(diagnostics.into_iter().map(|(_, d)| d));
        lost
    }

    /// The name at the head of the type of a dot call's receiver, where the
    /// declarations written say what it is. A variable a constructor
    /// pattern binds has the type its field is written with (less the
    /// parameters its explicit arguments pass), when the
    /// constructor is one of a data type of this module, in the same file as
    /// the declaration `index` (so a name means the same in both), and the
    /// type's head is a name no parameter or field of the constructor can
    /// stand for. Anything less certain is `None`: the dot call is then
    /// linked to every method of that name.
    fn receiver_head<'i>(
        &self,
        receiver: Receiver<'i>,
        index: usize,
        items: &[Item<'i>],
    ) -> Option<&'i ast::Name> {
        let (ctor, slot, applied) = match receiver {
            Receiver::Type(head) => return Some(head),
            Receiver::Field(ctor, slot, applied) => (ctor, slot, applied),
            Receiver::Dot(inner, field, applied) => {
                return self.dot_result_head(*inner, field, applied, index, items);
            }
            Receiver::Call(name, applied) => {
                return self.call_result_head(name, applied, index, items);
            }
            // A library type: the library pre-pass reads it
            // (`Elaborator::receiver_namespace`).
            Receiver::List | Receiver::Tail => return None,
        };
        let crate::scope::Resolved::Found {
            global: Global::Unchecked(j),
            rest,
            key,
            ..
        } = self.resolve(&ctor.text)
        else {
            return None;
        };
        let modules = &self.unit.module.items;
        if !rest.is_empty()
            || modules[j].kind != Kind::Data
            || modules[j].file != modules[index].file
        {
            return None;
        }
        let Decl::Data {
            name,
            params,
            indices,
            ctors,
            interface: false,
            ..
        } = items[j].decl
        else {
            return None;
        };
        let data_key = self.declaration_key(name).ok()?;
        // A constructor named like its type is found by the type's name.
        let decl = ctors.iter().find(|c| {
            Self::member_key(&data_key, &c.name.text) == key
                || key == data_key && c.name.text == name.text
        })?;
        field_head(params, indices, decl, slot, applied, true)
    }

    /// The name at the head of the type of `inner.field` applied to
    /// `applied` explicit arguments, where the declarations say what it is:
    /// `inner`'s type is a data type of this module, `field` can only mean
    /// its method or field `T.field` (no other declaration of the module
    /// has a key ending in `T.field`), declared in the same file as the
    /// declaration `index`, and its written type gives the result's head
    /// once the receiver and the arguments are passed, as a name none of
    /// the parameters passed stands for. A method with parameter defaults
    /// is left out, since a default fills a parameter no argument is
    /// written for.
    fn dot_result_head<'i>(
        &self,
        inner: Receiver<'i>,
        field: &str,
        applied: usize,
        index: usize,
        items: &[Item<'i>],
    ) -> Option<&'i ast::Name> {
        let namespace = self.dot_namespace(self.receiver_head(inner, index, items)?)?;
        let short = namespace.rsplit('.').next().unwrap_or(&namespace);
        let method = format!("{short}.{field}");
        let key = format!("{namespace}.{field}");
        let modules = &self.unit.module.items;
        // The data type, which a field of its one constructor belongs to.
        let Some((Global::Unchecked(data), _)) = self.scope.get(&namespace) else {
            return None;
        };
        let Decl::Data {
            params,
            indices,
            ctors,
            interface: false,
            ..
        } = items[data].decl
        else {
            return None;
        };
        let field_decl = match ctors.as_slice() {
            [ctor] => ctor
                .fields
                .iter()
                .any(|b| b.name.text == field)
                .then_some(ctor),
            _ => None,
        };
        let mut candidates = self
            .unit
            .module
            .names
            .iter()
            .filter(|k| **k == method || k.ends_with(&format!(".{method}")));
        match (candidates.next(), candidates.next(), field_decl) {
            // A field, and no method of that name.
            (None, _, Some(ctor)) if modules[data].file == modules[index].file => field_head(
                params,
                indices,
                ctor,
                CtorSlot::Named(field),
                applied,
                false,
            ),
            // The type's own method, and nothing else of that name.
            (Some(only), None, None) if *only == key => {
                let Some((Global::Unchecked(j), _)) = self.scope.get(&key) else {
                    return None;
                };
                if modules[j].file != modules[index].file {
                    return None;
                }
                signature_result_head(items[j].decl, 1 + applied)
            }
            _ => None,
        }
    }

    /// The name at the head of the type of `name` applied to `applied`
    /// explicit arguments, where `name` is a definition of this module
    /// declared in the same file as the declaration `index`, without
    /// parameter defaults, whose written type gives that head as a name
    /// none of the parameters passed stands for.
    fn call_result_head<'i>(
        &self,
        name: &ast::Name,
        applied: usize,
        index: usize,
        items: &[Item<'i>],
    ) -> Option<&'i ast::Name> {
        let crate::scope::Resolved::Found {
            global: Global::Unchecked(j),
            rest,
            ..
        } = self.resolve(&name.text)
        else {
            return None;
        };
        let modules = &self.unit.module.items;
        if !rest.is_empty() || modules[j].file != modules[index].file {
            return None;
        }
        signature_result_head(items[j].decl, applied)
    }

    /// What `owner.field` names, where `owner` is written as a name that
    /// isn't local and `field` is a member declared under it (`f.unfold`,
    /// an equation the module declares for `f`): that member, which the
    /// elaborator reads the field as. `None` where `owner` doesn't resolve
    /// to one declaration or has no such member, so the field may be a dot
    /// call on its value.
    fn member_of_name(&self, owner: &str, field: &str) -> Option<Global> {
        let crate::scope::Resolved::Found { key, rest, .. } = self.resolve(owner) else {
            return None;
        };
        let member = match rest.is_empty() {
            true => format!("{key}.{field}"),
            false => format!("{key}.{}.{field}", rest.join(".")),
        };
        self.scope.entry(&member).map(|(_, global, _)| global)
    }

    /// The key of the data type `head` names, if it is one (of this module
    /// or the library): the namespace a dot call on a value of that type
    /// looks in. `None` for anything else (a synonym, say), which dot calls
    /// may unfold.
    fn dot_namespace(&self, head: &ast::Name) -> Option<String> {
        match self.resolve(&head.text) {
            crate::scope::Resolved::Found {
                global: Global::Unchecked(j),
                rest,
                key,
                ..
            } if rest.is_empty() => {
                let item = &self.unit.module.items[j];
                (item.kind == Kind::Data && !item.synonym).then(|| key.to_string())
            }
            _ => self.data_namespace(head),
        }
    }

    /// An instance's interface and head are looked up when the module's
    /// declarations are collected, before the library files it needs are
    /// loaded, so one in such a file is still `Pending` then. Looked up
    /// again once loaded: `instance_edges` reads an interface's
    /// superclasses from its checked declaration, and a `Pending` one has
    /// none, which left `VectorSpace Point Rat` unordered against `Neg
    /// Point` (SW-6303).
    fn reresolve_loaded_instance_names(&mut self, items: &[Item]) {
        for (index, item) in items.iter().enumerate() {
            let Decl::Signature {
                ty, instance: true, ..
            } = item.decl
            else {
                continue;
            };
            let info = &self.unit.module.items[index];
            let pending = |g: Option<Global>| matches!(g, Some(Global::Pending(..)));
            if !pending(info.interface) && !pending(info.head) {
                continue;
            }
            self.unit.module.file = Some(info.file);
            if pending(self.unit.module.items[index].interface)
                && let Some(head) = result_head(ty)
            {
                self.unit.module.items[index].interface = self.named(&head.text).map(|(g, _)| *g);
            }
            if pending(self.unit.module.items[index].head) {
                self.unit.module.items[index].head = instance_head(ty)
                    .and_then(|n| self.named_type_first(&n.text))
                    .map(|(g, _)| g);
            }
        }
        self.unit.module.file = None;
    }

    /// Notes which of `items` are placeholders for the instances marks ask
    /// for, each with its type's item, and the types whose mark is refused.
    fn note_marked(
        &mut self,
        files: &[SourceUnit],
        marks: &[crate::marks::Reading],
        items: &[Item],
    ) {
        self.unit.module.refused_marks = (marks.iter())
            .flat_map(|reading| reading.refused.iter().cloned())
            .collect();
        for (i, item) in items.iter().enumerate() {
            let file = self.unit.module.items[i].file;
            let Some(placeholder) =
                (marks[file].placeholders.iter()).find(|p| std::ptr::eq(&p.signature, item.decl))
            else {
                continue;
            };
            if placeholder.is_key() {
                let ty = placeholder.marked.name().text.clone();
                self.unit.module.marked_keys.insert(i, ty);
                continue;
            }
            let declares = &files[file].module.decls[placeholder.ty];
            if let Some(ty) = items
                .iter()
                .position(|other| std::ptr::eq(other.decl, declares))
            {
                let marked = placeholder.marked.clone();
                (self.unit.module.marked).insert(i, MarkedItem { marked, ty });
            }
        }
    }

    /// Instances are found by type, so nothing names them where they're
    /// used: every definition and test is made to depend on every instance
    /// of the module that doesn't depend on it (so it's checked after
    /// them), and an instance on another one whose interface it mentions,
    /// or whose interface its own contains as a superclass (as far as the
    /// names say). An edge that would close a cycle is left out, so this
    /// never makes a cycle; an instance needed where it isn't checked yet is
    /// an error that says so (`interfaces.rs`). The instances are taken in
    /// source order.
    fn instance_edges(&mut self, items: &[Item]) {
        // Decision procedures keep their own rule (D9): only those checked
        // and above the use.
        let decidable = self
            .kernel
            .env
            .registry()
            .data(Builtin::Decidable)
            .map(Global::Data);
        let instances: Vec<usize> = (0..self.unit.module.items.len())
            .filter(|i| {
                let item = &self.unit.module.items[*i];
                item.instance
                    && item.interface != decidable
                    && match item.interface {
                        Some(Global::Unchecked(j)) => matches!(
                            items[j].decl,
                            Decl::Data {
                                interface: true,
                                ..
                            }
                        ),
                        _ => true,
                    }
            })
            .collect();
        if instances.is_empty() {
            return;
        }
        // Every library file the module names is loaded by now, and
        // `reresolve_loaded_instance_names` looked the names up again, so
        // nothing below sees a `Pending` interface or head as having no
        // superclasses (SW-6303, SW-6309).
        debug_assert!(
            instances.iter().all(|&i| {
                let item = &self.unit.module.items[i];
                !matches!(item.interface, Some(Global::Pending(..)))
                    && !matches!(item.head, Some(Global::Pending(..)))
            }),
            "an instance's interface or head is still unloaded in `instance_edges`"
        );
        let add = |this: &mut Self, reached: &HashSet<usize>, from: usize, to: usize| {
            if from == to || reached.contains(&from) {
                return;
            }
            let span = this.unit.module.items[to].span;
            this.unit.module.items[from].deps.push(Dep {
                item: to,
                span,
                in_header: false,
                speculative: Some("it may use instances".to_string()),
            });
        };
        // A data type's own `DecEq` instance, without an own `Ord` one: its
        // `Ord` is derived once the instance is checked.
        let dec_eq = interfaces::dec_eq(self).map(Global::Data);
        let ord = interfaces::ord(self).map(Global::Data);
        let derives_ord: Vec<usize> = instances
            .iter()
            .copied()
            .filter(|&y| {
                let item = &self.unit.module.items[y];
                dec_eq.is_some()
                    && item.interface == dec_eq
                    && matches!(item.head, Some(Global::Unchecked(_)))
                    && !self.unit.module.items.iter().any(|other| {
                        other.instance && other.interface == ord && other.head == item.head
                    })
            })
            .collect();
        // Between instances: by the interfaces their declarations mention,
        // and their interfaces' superclasses.
        for &y in &instances {
            let Some(wanted) = self.unit.module.items[y].interface else {
                continue;
            };
            let reached = self.reachable(y);
            for &x in &instances {
                if x == y || self.unit.module.items[x].interface == Some(wanted) {
                    continue;
                }
                let mentions = self.mentions_global(x, &items[x], wanted)
                    || self.is_super_of(self.unit.module.items[x].interface, wanted, items)
                    || derives_ord.contains(&y)
                        && ord.is_some_and(|ord| self.mentions_global(x, &items[x], ord));
                if mentions {
                    add(self, &reached, x, y);
                }
            }
        }
        // And by what their declarations may need: `{ send = Json.encodeText }`
        // for a `Crate` needs its `Json.Codec`, though it names neither the
        // interface nor the instance. Only where the declaration, or a
        // definition or type of the module it uses, names the type too. After the
        // edges above, so that these never displace one of them.
        let mut read = HashMap::default();
        let may_use: Vec<(usize, MayUse)> = (instances.iter())
            .map(|&x| (x, self.may_use(x, items, &mut read, false)))
            .collect();
        for &y in &instances {
            let (Some(wanted), Some(head)) = (
                self.unit.module.items[y].interface,
                self.unit.module.items[y].head,
            ) else {
                continue;
            };
            let reached = self.reachable(y);
            for (x, may_use) in &may_use {
                if may_use.interfaces.contains(&wanted) && may_use.names.contains(&head) {
                    add(self, &reached, *x, y);
                }
            }
        }
        // The instance a mark asks for is made from the marked type, so
        // it waits as a definition would whose body is that type's
        // declaration. Of the instances of its own interface, written or
        // asked for by a mark, it waits for those of the types its type
        // names: waiting for every one above it would put it before one
        // below it that it holds. An instance of any other interface it
        // waits for whether named or not (a proof field may be decided by
        // one), unless that instance may need this one: then an edge above
        // has it wait for this one. Nor does it wait for one that waits for
        // a definition that may need this one (`send = crate => crate.asText`,
        // where `Crate.asText` converts a `Crate`): the definition would
        // then be checked before both, with nothing to convert by. These
        // edges come before the definitions': otherwise a definition
        // between the marked type and such an instance would wait for the
        // mark's instance, and the edge that matters would close a cycle
        // and be left out.
        let mut marked: Vec<(usize, usize)> = (self.unit.module.marked.iter())
            .map(|(x, item)| (*x, item.ty))
            .collect();
        marked.sort_unstable();
        for &y in &instances {
            let reached = self.reachable(y);
            let mut by_dots = None;
            for &(x, ty) in &marked {
                let mark = &self.unit.module.items[x];
                let (wanted, of) = (mark.interface, mark.head);
                if self.unit.module.items[y].interface == wanted {
                    let Some(head) = self.unit.module.items[y].head else {
                        continue;
                    };
                    if !self.mentions_global(ty, &items[ty], head) {
                        continue;
                    }
                } else if let (Some(wanted), Some(of)) = (wanted, of) {
                    let may_use =
                        by_dots.get_or_insert_with(|| self.may_use(y, items, &mut read, true));
                    if may_use.interfaces.contains(&wanted) && may_use.names.contains(&of) {
                        continue;
                    }
                }
                add(self, &reached, x, y);
            }
        }
        self.join_marks(items, &marked);
        // Everything else that may use one. First what may need a mark's
        // instance, by what it names and waits for: an edge below is only
        // a guess, and one of those made first (from a helper of the
        // codec above to an instance whose method converts) would close
        // the cycle that leaves this one out.
        if !marked.is_empty() {
            let others: Vec<usize> = (0..self.unit.module.items.len())
                .filter(|&x| {
                    let item = &self.unit.module.items[x];
                    !item.instance && matches!(item.kind, Kind::Def | Kind::Test)
                })
                .collect();
            let others: Vec<(usize, MayUse)> = (others.into_iter())
                .map(|x| (x, self.may_use(x, items, &mut read, true)))
                .collect();
            for &(y, _) in &marked {
                let mark = &self.unit.module.items[y];
                let (Some(wanted), Some(of)) = (mark.interface, mark.head) else {
                    continue;
                };
                let reached = self.reachable(y);
                for (x, may_use) in &others {
                    if may_use.interfaces.contains(&wanted) && may_use.names.contains(&of) {
                        add(self, &reached, *x, y);
                    }
                }
            }
        }
        for &y in &instances {
            let reached = self.reachable(y);
            for x in 0..self.unit.module.items.len() {
                let kind = self.unit.module.items[x].kind;
                if self.unit.module.items[x].instance || !matches!(kind, Kind::Def | Kind::Test) {
                    continue;
                }
                add(self, &reached, x, y);
            }
        }
    }

    /// Puts the placeholders of marked types that hold each other in one
    /// component, by the edges between them that would each have closed a
    /// cycle: their instances are made together (`derive_mark.rs`). `marked`
    /// is the placeholders, each with its type's item. Types name each other
    /// more often than they hold each other, which only the checked types
    /// tell, so what is made together there may be less than a component.
    ///
    /// A cycle that goes by way of anything but such a placeholder (an
    /// instance written by hand that uses the mark's) stays broken where it
    /// was.
    fn join_marks(&mut self, items: &[Item], marked: &[(usize, usize)]) {
        for &(x, ty) in marked {
            for &(y, _) in marked {
                let to = &self.unit.module.items[y];
                if x == y
                    || self.unit.module.items[x].interface != to.interface
                    || self.unit.module.items[x].deps.iter().any(|d| d.item == y)
                {
                    continue;
                }
                let (Some(head), span) = (to.head, to.span) else {
                    continue;
                };
                if !self.mentions_global(ty, &items[ty], head) {
                    continue;
                }
                let between = (self.reachable(y).into_iter())
                    .filter(|&i| self.reachable(i).contains(&x))
                    .all(|i| marked.iter().any(|(m, _)| *m == i));
                if between {
                    self.unit.module.items[x].deps.push(Dep {
                        item: y,
                        span,
                        in_header: false,
                        speculative: Some("it may use instances".to_string()),
                    });
                }
            }
        }
    }

    /// Ordering edges for readings (D3537): every declaration that mentions
    /// a test function with a `@[reading]` in this module is checked after
    /// the reading, so which uses see a reading is decided by dependencies,
    /// not by where things are written. Except the reading's own
    /// dependencies (a lemma its proof uses), which can't wait for it: they
    /// read the test as what it unfolds to, as the reading's own proof does.
    /// An edge into the reading never closes a cycle, since what the reading
    /// reaches is left out. The library is written in an order that works.
    fn reading_edges(&mut self) {
        let readings: Vec<(usize, crate::reading::WrittenHead)> = (self.unit.module.items.iter())
            .enumerate()
            .filter_map(|(r, info)| Some((r, info.reading.as_ref()?.0.clone())))
            .collect();
        for (r, head) in readings {
            let tests = self.reading_tests(r, &head);
            if tests.is_empty() {
                continue;
            }
            let reached = self.reachable(r);
            let span = self.unit.module.items[r].span;
            for x in 0..self.unit.module.items.len() {
                let item = &self.unit.module.items[x];
                if reached.contains(&x)
                    || !matches!(item.kind, Kind::Def | Kind::Test)
                    || !item.deps.iter().any(|d| tests.contains(&d.item))
                {
                    continue;
                }
                self.unit.module.items[x].deps.push(Dep {
                    item: r,
                    span,
                    in_header: false,
                    speculative: Some("it may read a test through its reading".to_string()),
                });
            }
        }
    }

    /// Ordering edges for specs (`let_facts.rs`): a `let` running a call of
    /// `f` looks up the theorem `fSpec` by name, though nothing in the
    /// source names it. So every definition and test that names `f` is
    /// checked after this module's `fSpec`, and which calls get the fact is
    /// decided by dependencies, not by where things are written. Except
    /// what the spec itself reaches (`f`, a lemma its proof uses), which
    /// can't wait for it and never sees it; an edge into the spec never
    /// closes a cycle, since that is left out. Specs are taken by key, so
    /// the edges don't depend on the order of the declarations.
    fn spec_edges(&mut self) {
        let mut specs: Vec<(&String, usize, usize)> = (self.unit.module.names.iter())
            .filter_map(|key| {
                let f = key.strip_suffix("Spec")?;
                match (self.scope.get(f), self.scope.get(key)) {
                    (Some((Global::Unchecked(f), _)), Some((Global::Unchecked(s), _)))
                        if self.unit.module.items[f].kind == Kind::Def && f != s =>
                    {
                        Some((key, f, s))
                    }
                    _ => None,
                }
            })
            .collect();
        specs.sort_unstable();
        let specs: Vec<(usize, usize)> = specs.into_iter().map(|(_, f, s)| (f, s)).collect();
        for (f, s) in specs {
            let reached = self.reachable(s);
            let span = self.unit.module.items[s].span;
            for x in 0..self.unit.module.items.len() {
                let item = &self.unit.module.items[x];
                if reached.contains(&x)
                    || !matches!(item.kind, Kind::Def | Kind::Test)
                    || !item.deps.iter().any(|d| d.item == f)
                {
                    continue;
                }
                self.unit.module.items[x].deps.push(Dep {
                    item: s,
                    span,
                    in_header: false,
                    speculative: Some("a call of its function may use the spec".to_string()),
                });
            }
        }
    }

    /// The module's functions the `@[reading]` item `r` may be the reading
    /// of, from how its statement names its test.
    fn reading_tests(&mut self, r: usize, head: &crate::reading::WrittenHead) -> Vec<usize> {
        let defs = |this: &Self, keep: &dyn Fn(&str) -> bool| -> Vec<usize> {
            (this.unit.module.items.iter())
                .enumerate()
                .filter(|(i, info)| *i != r && info.kind == Kind::Def && keep(&info.name))
                .map(|(i, _)| i)
                .collect()
        };
        match head {
            crate::reading::WrittenHead::Method(m, receiver_type) => {
                // The receiver's written type names the function (`T.m`).
                // Only a checked statement says it otherwise (a receiver
                // that is not a parameter, a nickname's namespace), and
                // that is after the order is fixed, so those keep every
                // function with the last name: extra edges only order a
                // few more declarations after the reading.
                if let Some(t) = receiver_type {
                    let found = self.reading_function(r, &format!("{t}.{m}"));
                    if !found.is_empty() {
                        return found;
                    }
                }
                defs(self, &|name: &str| {
                    name.rsplit('.').next() == Some(m.as_str())
                })
            }
            crate::reading::WrittenHead::Name(text) => self.reading_function(r, text),
        }
    }

    /// The module's function that `text`, written in reading `r`'s file,
    /// names, if it is one.
    fn reading_function(&mut self, r: usize, text: &str) -> Vec<usize> {
        self.unit.module.file = Some(self.unit.module.items[r].file);
        let found = match self.resolve(text) {
            crate::scope::Resolved::Found {
                global: Global::Unchecked(j),
                rest,
                ..
            } if rest.is_empty() => vec![j],
            _ => Vec::new(),
        };
        self.unit.module.file = None;
        found
    }

    /// The items item `from` depends on, directly or not, itself included.
    /// (Adding edges into `from` never changes it, unless they close a
    /// cycle, which `instance_edges` doesn't do.)
    fn reachable(&self, from: usize) -> HashSet<usize> {
        let mut seen = HashSet::default();
        let mut pending = vec![from];
        while let Some(i) = pending.pop() {
            if !seen.insert(i) {
                continue;
            }
            pending.extend(self.unit.module.items[i].deps.iter().map(|d| d.item));
        }
        seen
    }

    /// What instance `from` may need of the module's other instances: what
    /// its declaration names, and those of the module it uses: a definition,
    /// whose own needs are met when it is checked, or a type, whose fields it
    /// may take (`Json.encodeText order.line`). `read` keeps what each
    /// declaration names.
    ///
    /// With `by_dots`, also those of every declaration it waits for that
    /// isn't an instance, which takes in the methods a dot may mean
    /// (`crate.asText`): more than it uses, where a dot's receiver has no
    /// written type.
    fn may_use(
        &mut self,
        from: usize,
        items: &[Item],
        read: &mut HashMap<usize, MayUse>,
        by_dots: bool,
    ) -> MayUse {
        let mut found = MayUse::default();
        let mut seen = HashSet::default();
        let mut pending = vec![from];
        while let Some(i) = pending.pop() {
            if !seen.insert(i) {
                continue;
            }
            let named = (read.entry(i)).or_insert_with(|| self.instance_needs(i, items));
            found.names.extend(named.names.iter().copied());
            found.interfaces.extend(named.interfaces.iter().copied());
            pending.extend(named.names.iter().filter_map(|global| match global {
                Global::Unchecked(j) => (!self.unit.module.items[*j].instance).then_some(*j),
                _ => None,
            }));
            if by_dots {
                let deps = self.unit.module.items[i].deps.iter().map(|dep| dep.item);
                pending.extend(deps.filter(|&j| !self.unit.module.items[j].instance));
            }
        }
        found
    }

    /// What item `i`'s declaration names, and the interfaces it names or
    /// that a function it names finds an instance of.
    fn instance_needs(&mut self, i: usize, items: &[Item]) -> MayUse {
        let mut found = MayUse::default();
        for (r, _) in decl_refs(items[i].decl, items[i].equations) {
            let (Ref::Name(n) | Ref::Dot(n, ..)) = r;
            self.unit.module.file = Some(self.unit.module.items[i].file);
            let Some((global, _)) = self.named_type_first(&n.text) else {
                continue;
            };
            found.names.push(global);
            found.interfaces.push(global);
            match global {
                Global::Def(id) => {
                    let mut ty = self.kernel.def(id).ty().strip_loc();
                    while let Term::Pi(_, icit, dom, cod, _) = ty {
                        if *icit == Icit::Auto
                            && let Term::Data(d, _) = dom.strip_loc()
                        {
                            found.interfaces.push(Global::Data(*d));
                        }
                        ty = cod.strip_loc();
                    }
                }
                Global::Unchecked(j) => {
                    let Decl::Signature { ty, .. } = items[j].decl else {
                        continue;
                    };
                    self.unit.module.file = Some(self.unit.module.items[j].file);
                    let mut ty = ty;
                    while let Expr::Pi { cod, .. } | Expr::Arrow(_, cod) = ty {
                        if let Expr::Pi {
                            auto: true, dom, ..
                        } = ty
                            && let Some(interface) = type_head(dom)
                            && let Some((global, _)) = self.named_type_first(&interface.text)
                        {
                            found.interfaces.push(global);
                        }
                        ty = cod;
                    }
                }
                _ => {}
            }
        }
        self.unit.module.file = None;
        found
    }

    /// What `name` names here, and its key: of a type and constructors of
    /// the same name (a new type's own, or another type's), the type.
    fn named_type_first(&self, name: &str) -> Option<(Global, String)> {
        match self.resolve(name) {
            crate::scope::Resolved::Found { global, key, .. } => Some((global, key.to_string())),
            crate::scope::Resolved::Ambiguous(keys, _) => {
                let key = (self.only_type(&keys)).or_else(|| self.only_unchecked_type(&keys))?;
                let (global, _) = self.scope.stored(key)?;
                Some((*global, key.to_string()))
            }
            _ => None,
        }
    }

    /// The one type of this module among `keys` whose turn hasn't come, if
    /// every other is a member of a type: [`Self::only_type`] before
    /// anything is checked, when a type and its constructors are the same
    /// item.
    fn only_unchecked_type<'a>(&self, keys: &'a [String]) -> Option<&'a str> {
        let is_type = |key: &str| {
            matches!(self.scope.get(key), Some((Global::Unchecked(j), _))
                if self.unit.module.items[j].kind == Kind::Data
                    && self.unit.module.item_keys.get(&j).is_some_and(|own| own == key))
        };
        let mut types = keys.iter().filter(|k| is_type(k));
        let (Some(key), None) = (types.next(), types.next()) else {
            return None;
        };
        (keys.iter())
            .all(|k| k == key || crate::scope::parent(k).is_some())
            .then_some(key)
    }

    /// Whether `item`'s declaration names `wanted` (or something in its
    /// namespace).
    fn mentions_global(&mut self, index: usize, item: &Item, wanted: Global) -> bool {
        self.unit.module.file = Some(self.unit.module.items[index].file);
        // A checked interface's methods are definitions in its namespace.
        let members = match wanted {
            Global::Data(d) => Some(format!("{}.", self.data_key(d))),
            _ => None,
        };
        let mut found = false;
        for (r, _) in decl_refs(item.decl, item.equations) {
            let n = match r {
                Ref::Name(n) | Ref::Dot(n, _, _) => n,
            };
            if let Some((global, key)) = self.named_type_first(&n.text)
                && (global == wanted || members.as_ref().is_some_and(|m| key.starts_with(m)))
            {
                found = true;
                break;
            }
        }
        self.unit.module.file = None;
        found
    }

    /// Whether interface `parent` (a module item or a checked interface) is
    /// a superclass of interface `of`, directly or not, as far as the names
    /// in the module's interface declarations say.
    fn is_super_of(&self, of: Option<Global>, parent: Global, items: &[Item]) -> bool {
        let mut pending: Vec<Global> = of.into_iter().collect();
        let mut seen = Vec::new();
        while let Some(i) = pending.pop() {
            if seen.contains(&i) {
                continue;
            }
            // Only called from `instance_edges`, after the library files
            // the module names are loaded: an unloaded interface here
            // would be taken to have no superclasses.
            debug_assert!(
                !matches!(i, Global::Pending(..)),
                "`is_super_of` reached an unloaded interface"
            );
            seen.push(i);
            let parents: Vec<Global> = match i {
                Global::Data(d) => match self.tables.interfaces.get(&d) {
                    Some(info) => info.supers.iter().map(|(_, p)| Global::Data(*p)).collect(),
                    None => Vec::new(),
                },
                Global::Unchecked(j) => match items.get(j).map(|it| it.decl) {
                    Some(Decl::Data {
                        interface: true,
                        ctors,
                        ..
                    }) => ctors
                        .iter()
                        .flat_map(|c| &c.fields)
                        .filter_map(|b| crate::module::type_head(&b.ty))
                        .filter_map(|n| self.named(&n.text).map(|(g, _)| *g))
                        .collect(),
                    _ => Vec::new(),
                },
                _ => Vec::new(),
            };
            if parents.contains(&parent) {
                return true;
            }
            pending.extend(parents);
        }
        false
    }

    /// Names that were declared but never checked now just name failures:
    /// the module's own. Those waiting for open goals are noted as such
    /// (`Session::waiting_names`).
    fn fail_unchecked_names(&mut self) {
        let module = &self.unit.module;
        // A type or an ability names a failure already (`fail_data_names`).
        let failed: HashMap<String, usize> = (module.waiting.keys())
            .filter(|i| matches!(module.items[**i].kind, Kind::Data | Kind::Ability))
            .filter_map(|&i| {
                let ItemInfo { name, span, .. } = &module.items[i];
                let (text, span) = (name.clone(), *span);
                let key = self.declaration_key(&ast::Name { text, span }).ok()?;
                Some((key, i))
            })
            .collect();
        let mut waiting = self.session.waiting_names.borrow_mut();
        for key in &module.names {
            let item = match self.scope.stored(key) {
                Some((Global::Unchecked(item), _)) => Some(*item),
                Some((Global::Failed, _)) => failed.get(key).copied(),
                _ => None,
            };
            if let Some(item) = &item {
                match module.waiting.get(item) {
                    Some(goals) if module.items[*item].status == Status::Unfinished => {
                        let theorem = module.items[*item].theorem;
                        let goals = goals.clone();
                        waiting.insert(key.clone(), crate::assume::Waits { goals, theorem });
                    }
                    _ => {
                        waiting.remove(key);
                    }
                }
                self.scope
                    .set_global(key, |global| *global = Global::Failed);
            } else {
                waiting.remove(key);
            }
        }
    }

    /// Step 3: the strongly connected components, in the order to check
    /// them: each after everything it depends on, and of those ready, the
    /// one starting earliest *in its file* first, ties by name. (Not by
    /// position in the module, which would follow the files' names and so
    /// let them decide what `auto` can use: docs/proposals/multi-file.md
    /// §4.9.5. With one file, this is source order.)
    fn components(&mut self) -> Vec<Vec<usize>> {
        let edges: Vec<Vec<usize>> = self
            .unit
            .module
            .items
            .iter()
            .map(|item| {
                let mut targets: Vec<usize> = item.deps.iter().map(|d| d.item).collect();
                targets.sort_unstable();
                targets.dedup();
                targets
            })
            .collect();
        // Where each file's declarations start.
        let mut file_start = vec![usize::MAX; self.unit.module.files.len()];
        for item in &self.unit.module.items {
            file_start[item.file] = file_start[item.file].min(item.position);
        }
        let components = tarjan(&edges);
        for (c, members) in components.iter().enumerate() {
            for &i in members {
                self.unit.module.items[i].component = c;
            }
        }
        // Kahn's algorithm over the components.
        let mut waiting_on = vec![0usize; components.len()];
        let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); components.len()];
        for (i, targets) in edges.iter().enumerate() {
            let c = self.unit.module.items[i].component;
            for &j in targets {
                let d = self.unit.module.items[j].component;
                if d != c {
                    waiting_on[c] += 1;
                    dependents[d].push(c);
                }
            }
        }
        let start = |c: usize| {
            components[c]
                .iter()
                .map(|i| {
                    let item = &self.unit.module.items[*i];
                    (item.position - file_start[item.file], item.name.clone())
                })
                .min()
                .unwrap_or_default()
        };
        let mut ready: BinaryHeap<Reverse<((usize, String), usize)>> = (0..components.len())
            .filter(|c| waiting_on[*c] == 0)
            .map(|c| Reverse((start(c), c)))
            .collect();
        let mut order = Vec::new();
        while let Some(Reverse((_, c))) = ready.pop() {
            let mut members = components[c].clone();
            members.sort_by_key(|i| self.unit.module.items[*i].position);
            order.push(members);
            for &d in &dependents[c] {
                waiting_on[d] -= 1;
                if waiting_on[d] == 0 {
                    ready.push(Reverse((start(d), d)));
                }
            }
        }
        order
    }

    /// Checks one component, adding its errors (by source position).
    /// Whether the namespace being checked may read or write proof records
    /// (`cache::proof_record`): a project namespace with a check cache. The
    /// record's own conditions are checked where it is made.
    fn records_possible(&self) -> bool {
        self.unit.module.closure.is_some()
            && self.options.check_cache.is_some()
            && !self.unit.loading_prelude
            && self.present.nav.is_none()
    }

    /// Adds `component`, just checked, to the prefix digest of proof
    /// records' keys: each item's status and source without positions, and
    /// the interface hashes of what it declared. Of a component of plain
    /// theorems (whose proofs nothing else reads, Lemma B′), only the
    /// statements and the theorems themselves, so an edited proof leaves
    /// the other records' keys alone.
    fn note_checked_component(&mut self, items: &[Item], component: &[usize]) {
        if !self.records_possible() {
            return;
        }
        let plain = component
            .iter()
            .all(|&i| crate::cache::may_defer(items[i].decl));
        let mut prefix = std::mem::take(&mut self.unit.module.proof_prefix);
        self.add_to_prefix(&mut prefix, items, component, plain);
        let first = &self.unit.module.items[component[0]];
        let at = (first.file, first.position);
        self.unit.module.proof_prefix = prefix;
        self.unit.module.checked_at.push(at);
    }

    /// [`Self::note_checked_component`]'s additions to the prefix digest.
    fn add_to_prefix(
        &self,
        prefix: &mut blake3::Hasher,
        items: &[Item],
        component: &[usize],
        plain: bool,
    ) {
        let g = &self.ev();
        let _op = g.machine.budget.operation(self.options.limits);
        for &i in component {
            let info = &self.unit.module.items[i];
            prefix.update(&[info.status as u8]);
            prefix.update(stitchwort_syntax::equivalence::value_shape(items[i].decl).as_bytes());
            if !plain {
                prefix.update(
                    stitchwort_syntax::equivalence::value_shape(items[i].equations).as_bytes(),
                );
            }
            let own = self.unit.module.item_keys.get(&i);
            for &id in self.unit.module.item_defs.get(&i).into_iter().flatten() {
                let def = g.def(id);
                if plain && own.is_none_or(|key| **def.path() != **key) {
                    continue;
                }
                prefix.update(def.path().as_bytes());
                match stitchwort_core::hash::interface_hash(g, id) {
                    Ok(Some(h)) => prefix.update(&h.0),
                    _ => prefix.update(b"none"),
                };
            }
        }
    }

    /// What follows the check of one component of a namespace: its
    /// diagnostics gathered and judged, its status and records set, and its
    /// failures explained. Out of line from the loop over components, so
    /// that the loop's frame, which every check runs on top of, doesn't
    /// hold what this needs (SW-6781).
    #[inline(never)]
    fn finish_component(
        &mut self,
        (items, decl_spans): (&[Item], &[Span]),
        component: &[usize],
        diagnostics: &mut Vec<(usize, Diagnostic)>,
        (before, defs_before, datas_before): (usize, usize, usize),
        (shadow, gathered, def_record): (
            Option<crate::cache::shadow::ShadowPending>,
            Option<(stitchwort_core::env::Reads, crate::reads::Reads)>,
            Option<crate::cache::def_record::DefPending>,
        ),
    ) {
        let ran_out = diagnostics[before..]
            .iter()
            .any(|(_, d)| crate::undo::fatal(d) && !d.is_certain());
        self.blame_failed_dependency(component, before, diagnostics.as_mut_slice());
        let ran_out = ran_out || self.blamed_on_ran_out(component, &diagnostics[before..]);
        for &i in component {
            self.unit.module.items[i].ran_out = ran_out;
        }
        // The open goals, printed while their metavariables are solved.
        // Printing reaches stack guards, and the component's operation
        // has ended.
        let goals = stitchwort_core::budget::within(self, |elab| elab.take_goals());
        let errors: Vec<&str> = diagnostics[before..]
            .iter()
            .filter(|(_, d)| d.severity == Severity::Error)
            .map(|(_, d)| d.code)
            .collect();
        let failed = !errors.is_empty()
            || component
                .iter()
                .any(|i| self.unit.module.items[*i].status.failed());
        // Unfinished, not wrong: the only errors stand for open goals
        // (`goals::UNFINISHED`), which aren't reported as errors (D636).
        let unfinished = !errors.is_empty() && errors.iter().all(|c| *c == goals::UNFINISHED);
        // Checked by the kernel assuming its goals, or those of what it
        // uses, hold: still not finished (`assume.rs`).
        let relying = !failed && self.mark_relying(component, defs_before, datas_before);
        // Those of a component that failed which were finished all the same,
        // apart from the ones that did (`guessed_links.rs`).
        let mut outcome = std::mem::take(&mut self.unit.module.parts.outcome);
        let has_error = |i: usize| {
            (diagnostics[before..].iter())
                .any(|(at, d)| *at == items[i].position && d.severity == Severity::Error)
        };
        outcome.finished.retain(|i| !has_error(*i));
        if !failed {
            outcome.finished.clear();
        }
        let with_error: Vec<usize> = component
            .iter()
            .copied()
            .filter(|i| has_error(*i))
            .collect();
        let finished_relying = !outcome.finished.is_empty()
            && self.mark_relying(&outcome.finished, defs_before, datas_before);
        for &i in component {
            let failed = failed && !outcome.finished.contains(&i);
            let relying = relying || finished_relying;
            self.unit.module.items[i].status = match (failed, unfinished) {
                (false, _) if relying => Status::Unfinished,
                (false, _) => Status::Checked,
                (true, true) => Status::Unfinished,
                (true, false) => Status::Failed,
            };
        }
        // Its proof record, written as soon as it is checked, whatever
        // the rest of the namespace does (D4022).
        // The read list first: the record is filed under its hash.
        let replayed = self.proofs_replayed() || def_record.as_ref().is_some_and(|p| p.replayed());
        if !self.unit.loading_prelude {
            crate::timings::component(replayed);
        }
        let started = stitchwort_core::budget::Instant::now();
        let list = self.shadow_finish(
            shadow,
            gathered,
            component,
            &diagnostics[before..],
            (!failed && !relying, replayed),
        );
        self.session.cache_stats.shadow_micros += started.elapsed().as_micros() as u64;
        if let Some(d) = self.finish_proof_record(!failed && !relying, list) {
            diagnostics.push((items[component[0]].position, d));
        }
        if let Some(d) = self.finish_def_record(
            def_record,
            !failed && !relying,
            list,
            &diagnostics[before..],
        ) {
            diagnostics.push((items[component[0]].position, d));
        }
        self.note_checked_component(items, component);
        let rest = diagnostics.split_off(before);
        diagnostics.extend(
            rest.into_iter()
                .filter(|(_, d)| d.code != goals::UNFINISHED),
        );
        let used_failed = take_failed_used();
        if failed && !unfinished {
            let found = &diagnostics[before..];
            self.note_error_source(items, component, found, &used_failed, &outcome);
            self.note_hidden_imports(component, &mut diagnostics[before..]);
            let others = self.other_unknown_names(items, component, &diagnostics[before..]);
            diagnostics.extend(others);
            // Waiting for another namespace's error, which is reported
            // there, and once per file here (`E-USES-FAILED`).
            if (component.iter())
                .filter(|i| !outcome.finished.contains(i))
                .all(|i| self.unit.module.waits_elsewhere.contains_key(i))
            {
                let rest = diagnostics.split_off(before);
                diagnostics.extend(
                    rest.into_iter()
                        .filter(|(_, d)| d.severity != Severity::Error),
                );
            }
        }
        let position = items[component[0]].position;
        diagnostics.extend(goals.into_iter().map(|d| (position, d)));
        let used_unfinished = goals::take_used_unfinished();
        if unfinished {
            // Stuck on a goal, or using what waits for one: waiting
            // for the same goals, so a chain of uses names the goal at
            // its end.
            self.note_held_waiting(component, &outcome, &with_error, &used_unfinished);
            let waiting: Vec<usize> = (component.iter().copied())
                .filter(|i| !outcome.finished.contains(i))
                .collect();
            let mut blocked = self.decl.stuck_on_goal.borrow().clone();
            for id in used_unfinished {
                if self.kernel.def(id).assumption().is_some() {
                    blocked.push(id);
                } else {
                    blocked.extend(self.blocked_on(id));
                }
            }
            blocked.sort_by_key(|id| id.0);
            blocked.dedup();
            // Waiting for another namespace's declaration with an error,
            // reported there: said once per file here (`E-USES-FAILED`),
            // as for one with no stand-in.
            // (A stand-in made before this module is another
            // namespace's, whose path is its key.)
            let elsewhere = (blocked.iter())
                .find(|id| id.0 < self.unit.module.first_def && self.is_error_stand_in(**id))
                .map(|id| self.kernel.def(*id).path().to_string());
            if let Some(key) = elsewhere {
                for &i in &waiting {
                    self.unit.module.waits_elsewhere.insert(i, key.clone());
                }
            }
            let blocked: Rc<[DefId]> = blocked.into();
            if !blocked.is_empty() {
                for &i in &waiting {
                    self.unit.module.waiting.insert(i, blocked.clone());
                }
            }
            self.mark_unfinished(&waiting, defs_before, datas_before, &blocked);
        }
        let numbers_apart = self.attempt.numbers_apart.take();
        // A component that failed leaves nothing behind for the next,
        // and anything it left declared is failed, so later uses fail
        // too.
        if failed {
            self.clear_metas();
            kernel::abandon_pending(&mut self.kernel);
            // Running out of resources is reported where it happened
            // only as precisely as the declaration.
            let too_large = self.kernel.machine.budget.take_too_large();
            let ran_out_in = self.kernel.machine.budget.take_ran_out_in();
            let checking = self.names_of(component);
            for (position, d) in &mut diagnostics[before..] {
                let mut advice = 0;
                if crate::undo::fatal(d) && !d.is_certain() {
                    let mut notes = self.ran_out_notes(component, d.kind, too_large, ran_out_in);
                    if is_steps_or_depth(d.kind)
                        && let Some(apart) = &numbers_apart
                    {
                        notes.extend(crate::unrolled_literal::numbers_apart_note(apart, |i| {
                            Some(self.kernel.env.defs().get(i)?.name().to_string())
                        }));
                    }
                    if is_steps_or_depth(d.kind)
                        && let Some(theorem) = theorem_extent(items, component)
                    {
                        let countdown = self.kernel.machine.budget.countdown();
                        notes.extend(crate::unrolled_literal::note(&countdown, theorem, |i| {
                            Some(self.kernel.env.defs().get(i)?.name().to_string())
                        }));
                        if d.kind == ErrorKind::Resource(Limit::Depth) {
                            // Elsewhere (in what `arithmetic` proves of the
                            // sum), only a number that alone is too deep: the
                            // checker takes three frames for each one added.
                            let adds =
                                ran_out_in.is_some_and(|i| self.adds_or_multiplies(DefId(i)));
                            let over = match adds {
                                true => COUNTDOWN_OVER,
                                false => self.options.limits.frames as u64 / 3,
                            };
                            let note = crate::unrolled_literal::sum_multiplied_note(theorem, over);
                            notes.extend(note);
                        }
                    }
                    // Where, before any advice the error came with.
                    let at = usize::from(d.notes.first().is_some_and(|n| n == NO_ANSWER));
                    d.notes.splice(at..at, notes);
                    // After the first of those, which says where.
                    advice = at + 1;
                }
                crate::retries::report_first(d, &checking, advice);
                d.mark_argument();
                d.mark_performer();
                if d.labels.is_empty() {
                    let span = decl_spans[*position];
                    *d = d.clone().with_label(span, "while checking this");
                }
            }
            // A theorem whose statement checked but whose proof didn't
            // (or is wholly `?`): is the statement false? Said as a note
            // on its first error, or on its goal (D1154, D1158).
            // Not one that ran out of resources, or used what did:
            // nothing found on a spent budget says anything about its
            // statement, and the reader needs the resource error, not a
            // search (SW-1730).
            if component.len() == 1 && !ran_out {
                self.note_counterexample(&items[component[0]], &mut diagnostics[before..]);
            }
            for (_, d) in &mut diagnostics[before..] {
                crate::shown::error_numbers_apart(d);
            }
            if !unfinished {
                self.stand_in_for_failed(items, component, &diagnostics[before..]);
            }
        } else if relying && component.len() == 1 && !ran_out {
            // A proof that is wholly `?`, checked assuming its goal.
            self.note_counterexample(&items[component[0]], &mut diagnostics[before..]);
            for (_, d) in &mut diagnostics[before..] {
                crate::shown::error_numbers_apart(d);
            }
        }
        // A refusal of a whole group is held by each member (so each
        // is blamed for it), and reported once.
        if component.len() > 1 {
            let mut kept: Vec<(usize, Diagnostic)> = Vec::new();
            for (p, d) in diagnostics.split_off(before) {
                let once =
                    d.severity == Severity::Error && kept.iter().any(|(q, k)| *q != p && *k == d);
                if !once {
                    kept.push((p, d));
                }
            }
            diagnostics.extend(kept);
        }
        // A data type's `Ord`, waiting for its module's own `DecEq`
        // instance, once that instance is checked.
        if !self.unit.module.ord_after_dec_eq.is_empty() {
            let saved = self.kernel.machine.budget.start(self.options.limits);
            if let Err(d) = self.glued(|e| e.derive_pending_ord(component)) {
                diagnostics.push((position, d));
            }
            self.kernel.machine.budget.restore(saved);
            self.clear_metas();
        }
        // Derivations of this component's types that ran out of resources:
        // reported here, after the status is set, so the type stays checked.
        for d in self.take_derive_resource_errors() {
            diagnostics.push((
                position,
                d.with_label(decl_spans[position], "while checking this"),
            ));
        }
    }

    /// While the core loads, a declaration that uses a built-in the core
    /// hasn't bound yet fails with "this needs the prelude's `X`", which
    /// doesn't say which declaration is in the wrong file. Names it, and
    /// says what to do.
    fn name_misplaced_core_item(&self, item: &Item, d: Diagnostic) -> Diagnostic {
        if !self.unit.loading_prelude || !d.is_needs_prelude() {
            return d;
        }
        let Some(name) = declared_names(item.decl).0 else {
            return d;
        };
        let what = if crate::reading::written_reading(item.decl).is_some() {
            "reading"
        } else {
            "declaration"
        };
        d.with_note(format!(
            "the {what} `{}` is loaded before the built-in it needs: move it after the core file that declares that (the order is std/core/order.txt)",
            name.text
        ))
    }

    /// The errors for the signatures of `component` that mention one of its
    /// other definitions, or their own: a signature may only mention what's
    /// finished before it. Each with the item it's about.
    pub(crate) fn signature_uses(
        &self,
        items: &[Item],
        component: &[usize],
    ) -> Vec<(usize, Diagnostic)> {
        let mut found = Vec::new();
        for &i in component {
            let mut reported = Vec::new();
            for dep in &self.unit.module.items[i].deps {
                // Once for each sibling, at its first use.
                if !dep.in_header
                    || dep.speculative.is_some()
                    || !component.contains(&dep.item)
                    || reported.contains(&dep.item)
                {
                    continue;
                }
                reported.push(dep.item);
                let d = if in_default(items[i].decl, dep.span) {
                    let names = &self.unit.module.items;
                    default_uses(&names[i].name, &names[dep.item].name, dep.span)
                } else {
                    let d = self.mutual_signature(i, dep.item, dep.span);
                    match items[i].decl {
                        Decl::Signature { ty, .. } => match crate::autobind::auto_bound(self, ty) {
                            Ok(auto) => self.explain_shadowing(&auto.shadowing, d),
                            Err(_) => d,
                        },
                        _ => d,
                    }
                };
                found.push((i, d));
            }
        }
        found
    }

    /// The errors for the headers (parameters or universe) of the data types
    /// `component` that mention one of them: a header may only mention what's
    /// finished before the group. Each with the item it's about.
    pub(crate) fn header_uses(&self, component: &[usize]) -> Vec<(usize, Diagnostic)> {
        let mut found = Vec::new();
        for &i in component {
            let mut reported = Vec::new();
            for dep in &self.unit.module.items[i].deps {
                if dep.in_header
                    && dep.speculative.is_none()
                    && component.contains(&dep.item)
                    && !reported.contains(&dep.item)
                {
                    reported.push(dep.item);
                    found.push((i, self.mutual_header(i, dep.item, dep.span)));
                }
            }
        }
        found
    }

    fn check_component(
        &mut self,
        items: &[Item],
        component: &[usize],
        diagnostics: &mut Vec<(usize, Diagnostic)>,
    ) {
        let _checking = CheckingDecl::enter(
            component
                .iter()
                .map(|i| self.unit.module.items[*i].name.as_str())
                .collect::<Vec<_>>()
                .join(", "),
        );
        #[cfg(feature = "test-bypass")]
        if std::env::var("STITCHWORT_TEST_PANIC_IN_DECL").is_ok_and(|n| {
            component
                .iter()
                .any(|i| self.unit.module.items[*i].name == n)
        }) {
            panic!("test panic while checking a declaration");
        }
        // What was noted for lints while checking another component (one
        // that failed, or a declaration that isn't linted) is not about this
        // one.
        self.forget_lint_facts();
        let first = &items[component[0]];
        if component
            .iter()
            .any(|i| self.unit.module.items[*i].status.failed())
        {
            // Already reported (a constructor or operation name taken).
            return;
        }
        let recursive = component.len() > 1
            || self.unit.module.items[component[0]]
                .deps
                .iter()
                .any(|d| d.item == component[0]);
        let kinds: Vec<Kind> = component
            .iter()
            .map(|i| self.unit.module.items[*i].kind)
            .collect();
        if recursive && component.iter().all(|i| self.unit.module.items[*i].synonym) {
            diagnostics.push((first.position, self.synonym_cycle(component)));
            return;
        }
        let all_data = kinds.iter().all(|k| *k == Kind::Data);
        if (component.iter()).all(|i| self.unit.module.marked.contains_key(i)) {
            let placeholders: Vec<Placeholder> = (component.iter())
                .map(|i| Placeholder {
                    index: *i,
                    decl: items[*i].decl,
                    marked: self.unit.module.marked[i].marked.clone(),
                })
                .collect();
            let found = self.marked_instances(&placeholders);
            diagnostics.extend(found.into_iter().map(|(i, d)| {
                let d = self.explain_lifted(d);
                (
                    items[i].position,
                    self.name_misplaced_core_item(&items[i], d),
                )
            }));
            return;
        }
        if component.len() > 1 && kinds.iter().any(|k| *k != Kind::Def) && !all_data {
            let found = self.mixed_group(items, component);
            diagnostics.extend(found.into_iter().map(|(i, d)| {
                let d = self.explain_lifted(d);
                (
                    items[i].position,
                    self.name_misplaced_core_item(&items[i], d),
                )
            }));
            return;
        }
        if component.len() > 1 && all_data {
            let refused = self.header_uses(component);
            if !refused.is_empty() {
                diagnostics.extend((refused.into_iter()).map(|(i, d)| (items[i].position, d)));
                return;
            }
            let members: Vec<(Option<usize>, &Decl)> = component
                .iter()
                .map(|i| (Some(*i), items[*i].decl))
                .collect();
            let found = self.data_group(&members);
            diagnostics.extend(
                found
                    .into_iter()
                    .map(|(i, d)| (items[i.unwrap_or(component[0])].position, d)),
            );
            return;
        }
        if kinds[0] == Kind::Def
            && recursive
            && component
                .iter()
                .any(|i| matches!(items[*i].decl, Decl::Rules { .. }))
        {
            // A rule set's rules are worked out where it is declared, so a
            // cycle through one has no rules to start from.
            diagnostics.push((first.position, self.rule_set_cycle(items, component)));
            return;
        }
        if kinds[0] == Kind::Def && recursive {
            let found = self.recursive_group(items, component);
            diagnostics.extend(found.into_iter().map(|(i, d)| {
                let d = self.explain_lifted(d);
                (
                    items[i].position,
                    self.name_misplaced_core_item(&items[i], d),
                )
            }));
            return;
        }
        let index = component[0];
        let item = &items[index];
        self.unit.module.item = Some(index);
        self.ensure_named_times(&[(index, item.decl, item.equations)]);
        let result = match item.decl {
            decl @ Decl::Data { .. } => self.data(decl),
            decl @ Decl::Ability { .. } => self.ability(decl),
            Decl::Test { name, expr, span } => {
                self.caches.cost_wanted.borrow_mut().clear();
                let mut result = self.test(name, expr, *span);
                // A `M.cost` in it that needs time functions not made yet:
                // nothing of the test is kept, so they are made and it is
                // checked once more (`time.rs`,
                // `make_cost_times_after_failure`).
                while matches!(&result, Err(d) if !crate::undo::fatal(d))
                    && self.make_cost_times_after_failure()
                {
                    result = self.test(name, expr, *span);
                }
                // Not a library file's test checked by `check --std`: the
                // library's tests are checked, not linted, as under the
                // library test target (which shows no lints).
                if result.is_ok() && !self.loading_with_tests() {
                    let site = crate::lint::Site {
                        test: true,
                        ..Default::default()
                    };
                    let mut lints = self.lints_at(&site, &[expr]);
                    if self.lints_on() {
                        let mut patterns = self.shadowing_expr(expr);
                        self.add_unused_patterns(&mut patterns, self.unused_patterns_expr(expr));
                        lints.extend(patterns);
                        lints.extend(self.guard_repeats_expr(expr));
                    }
                    diagnostics.extend(lints.into_iter().map(|d| (item.position, d)));
                }
                result
            }
            decl @ Decl::Rules { .. } => self.rule_set(decl),
            decl @ Decl::Signature { .. } => {
                // Nothing of a mark's instance is in the file.
                let key = self.unit.module.marked_keys.contains_key(&index);
                if key {
                    self.flush_navigation();
                }
                let nav = if key { self.present.nav.take() } else { None };
                let found = self.group(&[(index, decl, item.equations)], false);
                if key {
                    self.present.nav = nav;
                }
                diagnostics.extend(found.into_iter().map(|(i, d)| {
                    let d = self.explain_lifted(d);
                    let d = self.explain_not_read_back(items[i].decl, d);
                    let d = self.explain_main_ability(items[i].decl, items[i].equations, d);
                    let d = self.name_handler(items[i].decl, d);
                    (
                        items[i].position,
                        self.name_misplaced_core_item(&items[i], d),
                    )
                }));
                return;
            }
            Decl::Equation { .. } => unreachable!("equations go with signatures"),
        };
        diagnostics.extend(self.unit.warnings.drain(..).map(|w| (item.position, w)));
        diagnostics.extend(
            self.attempt
                .lambda_warnings
                .take()
                .into_iter()
                .map(|w| (item.position, w)),
        );
        if let Err(d) = result {
            let d = self.explain_lifted(d);
            let d = self.name_misplaced_core_item(item, d);
            diagnostics.push((item.position, d));
        }
    }

    /// The full names of a component's declarations, for traces and notes.
    fn component_label(&self, items: &[Item], component: &[usize]) -> String {
        let prefix = if self.unit.namespace_root.is_empty() {
            format!("{}.", self.unit.module_path)
        } else {
            self.unit.namespace_root.clone()
        };
        self.component_names(items, component, &prefix)
    }

    /// What `--timings` puts before a declaration's name: its namespace, or
    /// nothing in a file without one, so that a name can be given to
    /// `check --only` as it is printed.
    pub(crate) fn timings_prefix(&self) -> &str {
        if self.unit.loading_prelude {
            "Std."
        } else {
            &self.unit.namespace_root
        }
    }

    /// The names of a component's declarations, each after `prefix`.
    fn component_names(&self, items: &[Item], component: &[usize], prefix: &str) -> String {
        let names: Vec<String> = component
            .iter()
            .map(|&i| match items[i].decl {
                Decl::Test { name, .. } => format!("{prefix}test {name:?}"),
                decl => match declared_names(decl).0 {
                    Some(n) => format!("{prefix}{}", n.text),
                    None => format!("{prefix}?"),
                },
            })
            .collect();
        names.join(", ")
    }

    /// A path of references from `from` to `to`, through `component`: the
    /// items along it, starting with `from` and ending with `to`.
    fn path_within(&self, component: &[usize], from: usize, to: usize) -> Vec<usize> {
        let mut parent: HashMap<usize, usize> = HashMap::default();
        let mut queue = std::collections::VecDeque::from([from]);
        while let Some(i) = queue.pop_front() {
            for dep in &self.unit.module.items[i].deps {
                let j = dep.item;
                if !component.contains(&j) || parent.contains_key(&j) || j == from {
                    continue;
                }
                parent.insert(j, i);
                if j == to {
                    let mut path = vec![to];
                    let mut at = to;
                    while let Some(&p) = parent.get(&at) {
                        path.push(p);
                        at = p;
                        if p == from {
                            break;
                        }
                    }
                    path.reverse();
                    return path;
                }
                queue.push_back(j);
            }
        }
        vec![from, to]
    }

    /// "`a` uses `b`, which uses `c`".
    fn describe_path(&self, path: &[usize]) -> String {
        let quoted = |i: &usize| format!("`{}`", self.unit.module.items[*i].name);
        let mut out = quoted(&path[0]);
        for (k, i) in path[1..].iter().enumerate() {
            out.push_str(if k == 0 { " uses " } else { ", which uses " });
            out.push_str(&quoted(i));
        }
        out
    }

    /// The error for a cycle among type synonyms: they stand for each other,
    /// so none of them has a type to stand for.
    fn synonym_cycle(&self, component: &[usize]) -> Diagnostic {
        let items = &self.unit.module.items;
        let first = component[0];
        let back = items[first]
            .deps
            .iter()
            .map(|d| d.item)
            .find(|&j| j != first && self.unit.module.in_current(j));
        let cycle = match back {
            Some(back) => {
                let mut cycle = vec![first];
                cycle.extend(self.path_within(component, back, first));
                cycle
            }
            None => vec![first, first],
        };
        let what = match component {
            [only] => format!(
                "the type synonym `{}` is defined in terms of itself, so it has no meaning",
                items[*only].name
            ),
            [a, b] => format!(
                "the type synonyms `{}` and `{}` are defined in terms of each other, so neither \
                 has a meaning",
                items[*a].name, items[*b].name
            ),
            _ => format!(
                "the type synonyms {} are defined in terms of each other, so none has a meaning",
                listed(component.iter().map(|i| &items[*i].name))
            ),
        };
        let trail: Vec<&str> = cycle.iter().map(|&i| items[i].name.as_str()).collect();
        Diagnostic::error("E-SYNONYM-CYCLE", what)
            .with_label(
                items[first].span,
                format!("`{}` is defined here", items[first].name),
            )
            .with_note(format!("the cycle is `{}`", trail.join(" -> ")))
            .with_generic_note(
                "a type synonym stands for its definition, so a cycle never reaches a type; \
                 break the cycle by defining at least one of them as a data type with \
                 constructors",
            )
    }

    /// The error for a cycle through a rule set: its rules are worked out
    /// where it is declared, so a set that needs itself (or another set that
    /// needs it) has no rules to start from.
    fn rule_set_cycle(&self, items: &[Item], component: &[usize]) -> Diagnostic {
        let infos = &self.unit.module.items;
        let first = component[0];
        let back = infos[first]
            .deps
            .iter()
            .map(|d| d.item)
            .find(|&j| j != first && self.unit.module.in_current(j));
        let cycle = match back {
            Some(back) => {
                let mut cycle = vec![first];
                cycle.extend(self.path_within(component, back, first));
                cycle
            }
            None => vec![first, first],
        };
        let all_rules = component
            .iter()
            .all(|i| matches!(items[*i].decl, Decl::Rules { .. }));
        let what = if all_rules {
            match component {
                [only] => format!(
                    "the rule set `{}` is defined in terms of itself, so it has no rules",
                    infos[*only].name
                ),
                [a, b] => format!(
                    "the rule sets `{}` and `{}` are defined in terms of each other, so neither \
                     has rules",
                    infos[*a].name, infos[*b].name
                ),
                _ => format!(
                    "the rule sets {} are defined in terms of each other, so none has rules",
                    listed(component.iter().map(|i| &infos[*i].name))
                ),
            }
        } else {
            format!(
                "the declarations {} are defined in terms of each other, and a rule set among \
                 them has no rules",
                listed(component.iter().map(|i| &infos[*i].name))
            )
        };
        let trail: Vec<&str> = cycle.iter().map(|&i| infos[i].name.as_str()).collect();
        let mut d = Diagnostic::error("E-RULE-SET", what);
        for &i in component {
            d = d.with_label(
                infos[i].span,
                format!("`{}` is defined here", infos[i].name),
            );
        }
        d.with_note(format!("the cycle is `{}`", trail.join(" -> ")))
            .with_note(
                "a set's rules are fixed where it is declared, as a `rewrite repeatedly` checks \
                 its rules; break the cycle by listing a rule directly instead of through the set",
            )
    }

    /// The error for a cycle that mixes data types and definitions, or
    /// includes an ability; `real` if no guess is needed to make it.
    pub(crate) fn mixed_cycle(&self, component: &[usize], real: bool) -> Diagnostic {
        let items = &self.unit.module.items;
        let first = component[0];
        let back = items[first]
            .deps
            .iter()
            .find(|d| d.item != first && component.contains(&d.item))
            .map_or(first, |d| d.item);
        let mut cycle = vec![first];
        cycle.extend(self.path_within(component, back, first));
        let names = listed(component.iter().map(|i| &items[*i].name));
        let ability = component.iter().any(|i| items[*i].kind == Kind::Ability);
        let mut d = if ability {
            Diagnostic::error(
                "E-MUTUAL-KIND",
                format!(
                    "{names} refer to each other, but an ability can't be defined together with \
                     what it uses"
                ),
            )
        } else {
            Diagnostic::error(
                "E-MUTUAL-KIND",
                format!(
                    "{names} refer to each other, but data types and definitions can't be defined \
                     together"
                ),
            )
        };
        for &i in component {
            d = d.with_label(
                items[i].span,
                format!("`{}` is defined here", items[i].name),
            );
        }
        d = d.with_note(self.describe_path(&cycle));
        if !real && let Some(note) = self.speculative_note(component) {
            return d.with_note(note).with_note(
                "the dependency may be artificial: dot notation can only be resolved once types \
                 are known, so this program may not really be defining a type and a function \
                 together",
            );
        }
        if ability {
            d.with_note(
                "an ability's operations can't mention a type or definition that uses the ability: \
                 a stored computation could then call itself forever (Landin's knot)",
            )
        } else {
            d.with_note(
                "a data type's constructors can't use a definition that's being defined with \
                 it, and a definition can't use a data type before its constructors are finished",
            )
        }
    }

    /// Why a component may exist only because of dot notation: the first
    /// speculative reference between its members, as a note.
    pub(crate) fn speculative_note(&self, component: &[usize]) -> Option<String> {
        let items = &self.unit.module.items;
        component.iter().find_map(|&i| {
            items[i].deps.iter().find_map(|d| {
                let why = d.speculative.as_ref()?;
                component.contains(&d.item).then(|| {
                    format!(
                        "in `{}`, {why}, so `{}` and `{}` are checked together; write the full \
                         name, as in `T.f x`, or write the receiver's type, to say which function \
                         is meant",
                        items[i].name, items[i].name, items[d.item].name
                    )
                })
            })
        })
    }

    /// The error for a data type's header (of `item`) that mentions
    /// `other`, in the same group, at `span`.
    fn mutual_header(&self, item: usize, other: usize, span: Span) -> Diagnostic {
        let items = &self.unit.module.items;
        let (name, other_name) = (&items[item].name, &items[other].name);
        let path = self.path_within(&self.unit.module.current, other, item);
        let mut d = Diagnostic::error(
            "E-MUTUAL-SIGNATURE",
            format!(
                "`{name}`'s parameters or universe mention `{other_name}`, which is defined \
                 together with it"
            ),
        )
        .with_label(
            span,
            format!("`{other_name}` is used here, in `{name}`'s header"),
        );
        if item != other {
            d = d
                .with_label(items[other].span, format!("`{other_name}` is defined here"))
                .with_note(format!(
                    "they're checked together because {}",
                    self.describe_path(&path)
                ));
        }
        d.with_note(
            "a data type's parameters can only use declarations that are finished before it, and \
             data types that refer to each other are finished together",
        )
    }

    /// The error for a signature (of `item`) that mentions `other`, in the
    /// same group, at `span`.
    fn mutual_signature(&self, item: usize, other: usize, span: Span) -> Diagnostic {
        let items = &self.unit.module.items;
        let (name, other_name) = (&items[item].name, &items[other].name);
        if item == other {
            return Diagnostic::error(
                "E-MUTUAL-SIGNATURE",
                format!("`{name}`'s type mentions `{name}` itself"),
            )
            .with_label(span, format!("`{name}` is used here, in its own type"))
            .with_note("a definition's type can only mention definitions that are finished");
        }
        let path = self.path_within(&self.unit.module.current, other, item);
        Diagnostic::error(
            "E-MUTUAL-SIGNATURE",
            format!("`{name}`'s type mentions `{other_name}`, which is defined together with it"),
        )
        .with_label(
            span,
            format!("`{other_name}` is used here, in `{name}`'s type"),
        )
        .with_label(items[other].span, format!("`{other_name}` is defined here"))
        .with_note(format!(
            "they're checked together because {}",
            self.describe_path(&path)
        ))
        .with_note(
            "a definition's type can only mention definitions that are finished before it, and \
             definitions that call each other are finished together; move what the type needs \
             out of the cycle",
        )
    }

    /// Notes that the declaration being checked uses `item` of this
    /// module, so waits for the goals it waits for, if any.
    fn note_waits_for(&self, item: usize) {
        for id in self
            .unit
            .module
            .waiting
            .get(&item)
            .into_iter()
            .flat_map(|g| g.iter())
        {
            goals::note_used_unfinished(*id);
        }
    }

    /// The key of instance `id`, which is found by type rather than named,
    /// for noting that what searched for it waits for it
    /// (`note_failed_used`). Another namespace's path is its key; this
    /// module's paths have the module's prefix (`Main.` for a single file),
    /// so its own are looked up by item.
    pub(crate) fn instance_key(&self, id: DefId) -> Option<String> {
        let module = &self.unit.module;
        if id.0 < module.first_def {
            return Some(self.kernel.def(id).path().to_string());
        }
        let item = module.def_items.get(&id)?;
        module.item_keys.get(item).cloned()
    }

    /// The error for using `name`, which names a failed declaration: one
    /// that is waiting for open goals (`Session::waiting_names`) is
    /// unfinished, and its user waits for the same goals.
    pub(crate) fn failed_global(&self, name: &ast::Name) -> Diagnostic {
        let waits = match self.resolve(&name.text) {
            crate::scope::Resolved::Found { key, .. } => {
                if !self.unit.module.names.contains(key)
                    || self.unit.module.parse_failed.contains_key(key)
                {
                    note_failed_used(key);
                }
                self.session.waiting_names.borrow().get(key).cloned()
            }
            _ => None,
        };
        let Some(waits) = waits else {
            return failed_name(name);
        };
        for id in waits.goals.iter() {
            goals::note_used_unfinished(*id);
        }
        goals::uses_unfinished(Some(name.span))
    }

    /// The error for using `name`, which declaration `item` of this module
    /// declares, before it's checked.
    pub(crate) fn unchecked(&self, name: &ast::Name, item: usize) -> Diagnostic {
        let info = &self.unit.module.items[item];
        if info.status == Status::Failed {
            return failed_name(name);
        }
        if info.status == Status::Unfinished {
            self.note_waits_for(item);
            return goals::uses_unfinished(Some(name.span));
        }
        if self.unit.module.in_current(item) {
            if self.unit.module.parts.checking {
                self.unit.module.parts.asked.borrow_mut().push(item);
            }
            let current = self.unit.module.item.unwrap_or(item);
            let owner = &self.unit.module.items[current].name;
            return match self.unit.module.phase {
                Phase::Signature => self.mutual_signature(current, item, name.span),
                Phase::Header => Diagnostic::error(
                    "E-MUTUAL-SIGNATURE",
                    format!("`{}` can't be used in `{owner}`'s parameters", name.text),
                )
                .with_label(name.span, "used here")
                .with_note("a data type's parameters can only use declarations that are finished"),
                Phase::Fields if let Some(note) = self.constructor_hides_type_note(&name.text) => {
                    Diagnostic::error(
                        "E-MUTUAL-CONSTRUCTOR",
                        format!(
                            "`{}` is a constructor here, so it can't be used as a type in \
                             the constructors of `{owner}`",
                            name.text
                        ),
                    )
                    .with_label(name.span, "used here")
                    .with_note(note)
                }
                Phase::Fields if item == current => Diagnostic::error(
                    "E-MUTUAL-CONSTRUCTOR",
                    format!(
                        "`{}` can't be used in the constructors of `{owner}`, which declares it",
                        name.text
                    ),
                )
                .with_label(name.span, "used here")
                .with_note(
                    "a data type's fields can mention the type itself, but not its constructors: \
                     they don't exist until the fields are finished",
                ),
                Phase::Fields => Diagnostic::error(
                    "E-MUTUAL-CONSTRUCTOR",
                    format!(
                        "`{}` can't be used in the constructors of `{owner}`, which is defined \
                         together with `{}`",
                        name.text, info.name
                    ),
                )
                .with_label(name.span, "used here")
                .with_label(info.span, format!("`{}` is defined here", info.name))
                .with_note(format!(
                    "the fields of data types defined together can mention the types, like \
                     `{}`, but not their constructors: those don't exist until all the fields \
                     are finished",
                    info.name
                )),
                Phase::Body if item == current && info.kind == Kind::Ability => {
                    Diagnostic::ability(format!(
                        "`{}` can't be used in the types of `{owner}`'s operations",
                        name.text
                    ))
                    .with_label(name.span, "used here")
                    .with_note(
                        "an ability's operations don't exist until all of their types are \
                         finished",
                    )
                }
                Phase::Body => internal_order(name),
            };
        }
        internal_order(name)
    }

    /// Notes for `E-AUTO-NONE`: decision procedures in this module that
    /// `auto` couldn't use where it's being elaborated, and why.
    pub(crate) fn auto_hints(&self) -> Vec<String> {
        let Some(current) = self.unit.module.item else {
            return Vec::new();
        };
        let items = &self.unit.module.items;
        let here = &items[current];
        let mut hints = Vec::new();
        for (j, item) in items.iter().enumerate() {
            if !item.decides {
                continue;
            }
            let name = &item.name;
            if self.unit.module.in_current(j) {
                hints.push(format!(
                    "`{name}` is checked together with `{}` (they refer to each other), so it \
                     can't run while they're being checked: move the proof out of the cycle",
                    here.name
                ));
            } else if item.status == Status::Failed {
                hints.push(format!("`{name}` has errors, so `auto` can't use it"));
            } else if item.status == Status::Unfinished {
                hints.push(format!(
                    "`{name}` isn't finished (it has an open goal, `?`), so `auto` can't use it"
                ));
            } else if item.file != here.file {
                let namespace = self.current_namespace().unwrap_or("this namespace");
                hints.push(format!(
                    "`{name}` is in another file of `{namespace}` (`{}`): `auto` only uses \
                     decision procedures from the same file, above the use, so pass it explicitly",
                    self.unit.module.files[item.file].name
                ));
            } else if item.position > here.position {
                hints.push(format!(
                    "`auto` only uses decision procedures defined above where it's used, and \
                     `{name}` is below: move it above `{}`, or pass it explicitly",
                    here.name
                ));
            } else if item.status == Status::Waiting {
                hints.push(format!(
                    "`{name}` is above `{}`, but isn't checked yet: {}. Pass it explicitly, so \
                     it's checked first",
                    here.name,
                    self.why_waiting(j)
                ));
            }
        }
        hints
    }

    /// Why `item`, which isn't checked, isn't: the chain of declarations it
    /// waits for.
    fn why_waiting(&self, item: usize) -> String {
        let items = &self.unit.module.items;
        let mut parent: HashMap<usize, usize> = HashMap::default();
        let mut queue = std::collections::VecDeque::from([item]);
        let mut end = None;
        while let Some(i) = queue.pop_front() {
            let waiting: Vec<usize> = items[i]
                .deps
                .iter()
                .map(|d| d.item)
                .filter(|j| *j != i && items[*j].status == Status::Waiting)
                .collect();
            if i != item && (waiting.is_empty() || self.unit.module.in_current(i)) {
                end = Some(i);
                break;
            }
            for j in waiting {
                if j != item && !parent.contains_key(&j) {
                    parent.insert(j, i);
                    queue.push_back(j);
                }
            }
        }
        let Some(end) = end else {
            return format!("`{}` waits for other declarations", items[item].name);
        };
        let mut path = vec![end];
        let mut at = end;
        while let Some(&p) = parent.get(&at) {
            path.push(p);
            at = p;
        }
        path.reverse();
        let current = self
            .unit
            .module
            .item
            .map(|c| items[c].name.clone())
            .unwrap_or_default();
        if self.unit.module.in_current(end) {
            format!(
                "{}, so it's checked after `{current}`",
                self.describe_path(&path)
            )
        } else {
            format!(
                "{}, which is checked after `{current}`",
                self.describe_path(&path)
            )
        }
    }

    /// Whether `auto` may use definition `id` where item `current` is
    /// being elaborated: it's final, and (if it's from this module)
    /// declared above.
    pub(crate) fn auto_eligible_from(&self, id: DefId, current: Option<usize>) -> bool {
        if !self.kernel.def(id).defined() {
            return false; // not finished checking (e.g. one being defined)
        }
        match (self.unit.module.def_items.get(&id), current) {
            (Some(item), Some(current)) => {
                let (item, current) = (
                    &self.unit.module.items[*item],
                    &self.unit.module.items[current],
                );
                item.file == current.file && item.position < current.position
            }
            _ => true,
        }
    }
}

/// "`a`, `b` and `c`".
fn listed<'a>(names: impl Iterator<Item = &'a String>) -> String {
    let names: Vec<String> = names.map(|n| format!("`{n}`")).collect();
    match names.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => names.join(""),
    }
}

thread_local! {
    /// The keys of the failed declarations the component being checked was
    /// refused for using, as found where the refusal is made: by name
    /// lookup ([`Elaborator::failed_global`]), or by the kernel, whose
    /// refusals are reworded where only the environment is at hand
    /// ([`note_failed_in`]). The module empties it at the start of each
    /// component and reads it at the end, keeping those another namespace
    /// declares: the component waits for them (`E-USES-FAILED`).
    static FAILED_USED: std::cell::RefCell<Vec<String>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// The code of the error that fails a definition whose body didn't parse
/// (`Decl::Signature`'s `syntax_error`): its own error, so it gets a stand-in
/// and is the declaration its users' messages name, but never reported,
/// since the parser reported the syntax error at the same place. The caller
/// that holds the parser's errors merges what was found about the statement
/// into that one (`with_syntax_errors`).
pub const UNPARSED_BODY: &str = "E-UNPARSED-BODY";

/// Whether `d` may be only fallout of a failure in something its
/// declaration uses: an error, but not an unknown name, which is wrong
/// whatever else is, nor one that says already what failed.
fn may_be_fallout(d: &Diagnostic) -> bool {
    let stays = d.kind == ErrorKind::UnknownName || d.code == FAILED_DEPENDENCY;
    d.severity == Severity::Error && !stays
}

/// What a load that had syntax errors reports: those, then what checking
/// the declarations that did parse found, in file order. Uses of
/// declarations that failed to parse (`E-FAILED-DEPENDENCY`) go without
/// saying: the syntax error is the cause.
pub fn with_syntax_errors(
    parse_errors: Vec<Diagnostic>,
    checked: Vec<Diagnostic>,
) -> Vec<Diagnostic> {
    let mut all = parse_errors;
    let mut recovered = Vec::new();
    for d in checked {
        if d.code == FAILED_DEPENDENCY {
            continue;
        }
        // A body that didn't parse fails with its own error, which isn't
        // reported: the parser's error at the same place is. What the check
        // found about its statement, a counterexample, belongs on that one.
        if left_to_the_parser(&d) {
            if let Some(at) = d.primary_span()
                && let Some(error) = all.iter_mut().find(|e| e.primary_span() == Some(at))
            {
                let counterexample = d.counterexample_data().cloned();
                error.notes.extend(d.into_data().notes);
                if let Some(counterexample) = counterexample {
                    error.detail_mut().counterexample = Some(counterexample);
                }
            }
            continue;
        }
        recovered.push(d);
    }
    all.extend(recovered);
    all.sort_by_key(|d| {
        d.labels.first().map_or((usize::MAX, u32::MAX), |l| {
            (l.span.file.index(), l.span.start)
        })
    });
    all
}

/// Whether `d` only says that something its declaration uses failed.
fn only_follows(d: &Diagnostic) -> bool {
    d.code == FAILED_DEPENDENCY
}

/// Whether an error among `diagnostics` says more than that
/// ([`only_follows`]).
fn tells_a_cause<'d>(diagnostics: impl IntoIterator<Item = &'d Diagnostic>) -> bool {
    (diagnostics.into_iter()).any(|d| d.severity == Severity::Error && !only_follows(d))
}

/// Whether [`with_syntax_errors`] leaves out `d` for the parser's error.
fn left_to_the_parser(d: &Diagnostic) -> bool {
    d.code == UNPARSED_BODY
}

/// The error failing a definition whose body has a syntax error at `at`
/// (`UNPARSED_BODY`).
pub(crate) fn unparsed_body(at: Span) -> Diagnostic {
    Diagnostic::error(UNPARSED_BODY, "this body didn't parse")
        .with_label(at, "the syntax error is here")
}

/// The name an instance's written type starts with, past its parameters
/// (`Ord` for `[auto Eq a] → Ord (List a)`), without its namespace.
fn signature_head(ty: &Expr) -> Option<String> {
    let mut ty = ty;
    loop {
        match ty {
            Expr::App(function, _) => ty = function,
            Expr::Arrow(_, codomain) | Expr::Pi { cod: codomain, .. } => ty = codomain,
            Expr::Var(name) => return name.text.rsplit('.').next().map(str::to_string),
            _ => return None,
        }
    }
}

/// Notes that the declaration being checked was refused for using failed
/// declaration `key` (`FAILED_USED`).
pub(crate) fn note_failed_used(key: &str) {
    FAILED_USED.with(|u| u.borrow_mut().push(key.to_string()));
}

/// The failed declarations noted since the last call, emptying the list.
fn take_failed_used() -> Vec<String> {
    FAILED_USED.with(|u| std::mem::take(&mut *u.borrow_mut()))
}

/// Notes the failed definitions and data types `terms` refer to, other
/// than `own` (`FAILED_USED`): the kernel refused them for it. Each by its
/// name from the root, which is its key in the scope (its path has the
/// module's prefix, `Main.` for a single file, which no key has).
pub(crate) fn note_failed_in(
    g: &stitchwort_core::Ev,
    terms: &[&stitchwort_core::Term],
    own: &[stitchwort_core::globals::HashKey],
) {
    use stitchwort_core::Term;
    use stitchwort_core::globals::HashKey;
    for term in terms {
        for (t, _) in term.subterms() {
            let (key, state, path) = match t {
                Term::Def(id) if id.0 < g.env.def_count() => {
                    let def = g.def(*id);
                    (HashKey::Def(*id), def.state(), def.name().to_string())
                }
                Term::Data(d, _) | Term::Ctor(d, _, _) | Term::Case(_, d, _)
                    if d.0 < g.env.data_count() =>
                {
                    let data = g.data(*d);
                    (HashKey::Data(*d), data.state(), data.name().to_string())
                }
                _ => continue,
            };
            if state == State::Failed && !own.contains(&key) {
                note_failed_used(&path);
            }
        }
    }
}

/// Where `imports` import the declaration `key` by name, if they do: the
/// name in the import.
fn import_of(imports: &[ast::Import], key: &str) -> Option<Span> {
    imports.iter().find_map(|import| {
        let path = import.path.text.as_str();
        import.items.iter().find_map(|item| {
            let ns = key
                .strip_suffix(item.name.text.as_str())?
                .strip_suffix('.')?;
            (ns == path || ns.ends_with(&format!(".{path}"))).then_some(item.name.span)
        })
    })
}

/// The error for using a declaration that failed.
pub(crate) fn failed_name(name: &ast::Name) -> Diagnostic {
    Diagnostic::error(FAILED_DEPENDENCY, format!("`{}` has errors", name.text))
        .with_label(name.span, format!("`{}` has errors", name.text))
        .with_note(format!(
            "this can't be accepted until the errors in `{}` are fixed",
            name.text
        ))
}

fn internal_order(name: &ast::Name) -> Diagnostic {
    Diagnostic::error(
        "E-INTERNAL",
        format!(
            "internal error: `{}` is used before it's checked",
            name.text
        ),
    )
    .with_label(name.span, "here")
    .with_note("this is a bug in the compiler, not in your program")
}

/// The names a declaration declares: its own (none for a test), and those
/// of its constructors or operations (and what an ability generates).
/// Each other name is in the declaration's namespace, and is a constructor
/// or operation (visible wherever the type or ability is) or not.
pub(crate) fn declared_names(decl: &Decl) -> (Option<ast::Name>, Vec<(ast::Name, bool)>) {
    match decl {
        // An interface's methods are named in its namespace from the start,
        // so they can be imported (docs/proposals/interfaces.md §5.1).
        Decl::Data {
            name,
            ctors,
            interface: true,
            ..
        } => (
            Some(name.clone()),
            ctors
                .iter()
                .map(|c| (c.name.clone(), true))
                .chain(
                    ctors
                        .iter()
                        .flat_map(|c| &c.fields)
                        .map(|b| (b.name.clone(), false)),
                )
                .collect(),
        ),
        Decl::Data { name, ctors, .. } => (
            Some(name.clone()),
            ctors.iter().map(|c| (c.name.clone(), true)).collect(),
        ),
        Decl::Ability {
            name, ops, span, ..
        } => {
            let generated = |text: String| (ast::Name { text, span: *span }, false);
            let mut others: Vec<(ast::Name, bool)> =
                ops.iter().map(|(op, _)| (op.clone(), true)).collect();
            others.extend(ops.iter().map(|(op, _)| generated(format!("%{}", op.text))));
            others.push(generated("%res".into()));
            others.push(generated("%elim".into()));
            (Some(name.clone()), others)
        }
        // A definition with `decreasing` has its equation, `f.unfold`
        // (docs/proposals/well-founded-recursion.md §6.2).
        Decl::Signature {
            name,
            decreasing: Some(measure),
            theorem: false,
            ..
        } => (
            Some(name.clone()),
            vec![(
                ast::Name {
                    text: "unfold".into(),
                    span: measure.span(),
                },
                false,
            )],
        ),
        // So has an opaque definition without an `unfolding` clause
        // (docs/proposals/opaque-definitions.md §6.3); one with a clause has
        // none (`E-NO-UNFOLD-EQUATION`, `opaque.rs`).
        Decl::Signature {
            name,
            opaque: true,
            theorem: false,
            unfolding,
            ..
        } if unfolding.is_empty() => (
            Some(name.clone()),
            vec![(
                ast::Name {
                    text: "unfold".into(),
                    span: name.span,
                },
                false,
            )],
        ),
        Decl::Signature { name, .. } | Decl::Rules { name, .. } => (Some(name.clone()), Vec::new()),
        Decl::Test { .. } | Decl::Equation { .. } => (None, Vec::new()),
    }
}

/// The name at the head of a signature's result, after its parameters.
/// Whether a written type is a function type with an explicit argument a
/// lambda could take (after any implicit parameters): `def entry(): T`
/// takes none, so `W-LAMBDA-SHADOW` doesn't ask about it.
pub(crate) fn is_function_type(ty: &Expr) -> bool {
    let mut ty = ty;
    loop {
        match ty {
            Expr::Arrow(dom, _)
            | Expr::Pi {
                dom,
                implicit: false,
                ..
            } => {
                return !matches!(**dom, Expr::Unit(_));
            }
            Expr::Pi { cod, .. } => ty = cod,
            _ => return false,
        }
    }
}

/// Whether a written type is a function whose first explicit argument is
/// itself a function, so an unbracketed lambda could have been meant for it:
/// `span: (t -> Bool) -> …` yes, `read: Path -> …` no (SW-3453).
pub(crate) fn takes_function_argument(ty: &Expr) -> bool {
    let mut ty = ty;
    loop {
        match ty {
            Expr::Arrow(dom, _)
            | Expr::Pi {
                dom,
                implicit: false,
                ..
            } => return matches!(**dom, Expr::Arrow(..) | Expr::Pi { .. }),
            Expr::Pi { cod, .. } => ty = cod,
            _ => return false,
        }
    }
}

impl Elaborator {
    /// Whether the module's item `item`, not checked yet, is declared with a
    /// function type.
    pub(crate) fn item_is_function(&self, item: usize) -> bool {
        self.unit.module.items[item].function
    }
}

/// For an instance's type, the name at the head of the type it's for:
/// `List` in `[a: Type] -> DecEq (List a)`.
pub(crate) fn instance_head(ty: &Expr) -> Option<&ast::Name> {
    let mut ty = ty;
    while let Expr::Pi { cod, .. } | Expr::Arrow(_, cod) = ty {
        ty = cod;
    }
    match ty {
        Expr::App(_, arg) => type_head(arg),
        _ => None,
    }
}

/// The name at the head of a type expression: `Ord` in `Ord a`.
pub(crate) fn type_head(ty: &Expr) -> Option<&ast::Name> {
    let mut ty = ty;
    while let Expr::App(f, _) = ty {
        ty = f;
    }
    match ty {
        Expr::Var(n) => Some(n),
        _ => None,
    }
}

pub(crate) fn result_head(ty: &Expr) -> Option<&ast::Name> {
    let mut ty = ty;
    while let Expr::Pi { cod, .. } | Expr::Arrow(_, cod) = ty {
        ty = cod;
    }
    while let Expr::App(f, _) = ty {
        ty = f;
    }
    match ty {
        Expr::Var(n) => Some(n),
        _ => None,
    }
}

/// The names a definition's equations can use for its implicit parameters,
/// as the elaborator binds them: every implicit parameter along the
/// signature, until the explicit ones the equations' patterns match have
/// been passed.
fn body_binders<'a>(ty: &'a Expr, equations: &[Decl]) -> Vec<&'a str> {
    let arity = match equations.first() {
        Some(Decl::Equation { patterns, .. }) => patterns.len(),
        _ => 0,
    };
    let mut names = Vec::new();
    let mut explicit = 0;
    let mut ty = ty;
    loop {
        match ty {
            Expr::Pi {
                name,
                implicit: true,
                cod,
                ..
            } => {
                names.push(name.text.as_str());
                ty = cod;
            }
            Expr::Pi { cod, .. } if explicit < arity => {
                explicit += 1;
                ty = cod;
            }
            Expr::Arrow(_, cod) if explicit < arity => {
                explicit += 1;
                ty = cod;
            }
            _ => break,
        }
    }
    names
}

/// The types as written of a signature's explicit parameters that its
/// equations' patterns stand for, in order: `None` where a type has one of
/// the signature's own binders at its head, since an equation may name that
/// binder differently.
fn explicit_param_types<'a>(ty: &'a Expr, equations: &[Decl]) -> Vec<Option<&'a Expr>> {
    let arity = match equations.first() {
        Some(Decl::Equation { patterns, .. }) => patterns.len(),
        _ => 0,
    };
    let mut binders: Vec<&str> = Vec::new();
    let mut types = Vec::new();
    let known = |dom: &'a Expr, binders: &[&str]| {
        type_head(dom)
            .filter(|head| !binders.contains(&head_variable(&head.text)))
            .map(|_| dom)
    };
    let mut ty = ty;
    loop {
        match ty {
            Expr::Pi {
                name,
                implicit: true,
                cod,
                ..
            } => {
                binders.push(name.text.as_str());
                ty = cod;
            }
            Expr::Pi { name, dom, cod, .. } if types.len() < arity => {
                types.push(known(dom, &binders));
                binders.push(name.text.as_str());
                ty = cod;
            }
            Expr::Arrow(dom, cod) if types.len() < arity => {
                types.push(known(dom, &binders));
                ty = cod;
            }
            _ => break,
        }
    }
    types
}

/// Every parameter that the signature `ty` names, implicit or explicit, as
/// walk steps: those of [`explicit_param_types`] with their types.
fn parameters<'a>(ty: &'a Expr, equations: &[Decl]) -> Vec<Work<'a>> {
    let mut types = explicit_param_types(ty, equations).into_iter();
    let mut out = Vec::new();
    let mut ty = ty;
    loop {
        ty = match ty {
            Expr::Pi {
                name,
                implicit,
                cod,
                ..
            } => {
                let written = match implicit {
                    true => None,
                    false => types.next().flatten(),
                };
                out.push(match written {
                    Some(ty) => Work::BindTyped(&name.text, ty),
                    None => Work::Bind(&name.text),
                });
                cod
            }
            Expr::Arrow(_, cod) => {
                types.next();
                cod
            }
            _ => return out,
        };
    }
}

/// An equation's patterns as walk steps: a variable in the place of a
/// parameter whose type is written is bound with that type.
fn equation_patterns<'a>(patterns: &'a [Pattern], types: &[Option<&'a Expr>]) -> Vec<Work<'a>> {
    patterns
        .iter()
        .enumerate()
        .map(
            |(k, pattern)| match (pattern, types.get(k).copied().flatten()) {
                (Pattern::Var(x), Some(ty)) => Work::BindTyped(&x.text, ty),
                _ => Work::Pattern(pattern),
            },
        )
        .collect()
}

/// The variable a name starts with: `p` in `p.name`.
fn head_variable(name: &str) -> &str {
    name.split_once('.').map_or(name, |(first, _)| first)
}

/// The error for a default of `name`'s that uses `other`: itself, or one
/// defined together with it.
pub(crate) fn default_uses(name: &str, other: &str, span: Span) -> Diagnostic {
    Diagnostic::error(
        "E-MUTUAL-SIGNATURE",
        format!("`{name}`'s default uses `{other}`"),
    )
    .with_label(span, format!("`{other}` is used here"))
    .with_note(
        "a parameter's default is checked from the header, before the body, so it can't use \
         the definition, or one defined together with it",
    )
}

/// Whether `span` is inside one of signature `decl`'s default values.
fn in_default(decl: &Decl, span: Span) -> bool {
    let Decl::Signature { defaults, .. } = decl else {
        return false;
    };
    defaults.iter().flatten().any(|d| {
        let at = d.span();
        at.file == span.file && at.start <= span.start && span.end <= at.end
    })
}

/// The walk of a header's default values, each with the parameters before
/// it bound.
fn defaults_work<'a>(ty: &'a Expr, defaults: &'a [Option<Expr>]) -> Vec<Work<'a>> {
    let mut names: Vec<&str> = Vec::new();
    let mut ty = ty;
    while names.len() < defaults.len() {
        match ty {
            Expr::Pi { name, cod, .. } => {
                names.push(name.text.as_str());
                ty = cod;
            }
            Expr::Arrow(_, cod) => {
                names.push("_");
                ty = cod;
            }
            _ => break,
        }
    }
    let mut work = Vec::new();
    for (k, default) in defaults.iter().enumerate() {
        let Some(default) = default else { continue };
        let before = &names[..k.min(names.len())];
        work.extend(before.iter().map(|x| Work::Bind(x)));
        work.push(Work::Expr(default));
        work.extend(before.iter().rev().map(|x| Work::Unbind(x)));
    }
    work
}

/// One step of the walk in [`free_names`].
#[derive(Clone)]
enum Work<'a> {
    Expr(&'a Expr),
    /// A pattern: its constructors are references, its variables binders
    /// (for the rest of the walk).
    Pattern(&'a Pattern),
    Bind(&'a str),
    /// A variable bound with its type as written.
    BindTyped(&'a str, &'a Expr),
    /// A variable bound as an argument of a constructor pattern.
    BindField(&'a str, &'a ast::Name, CtorSlot<'a>),
    /// A variable bound as the tail of a list pattern, `[x, ..zs]`.
    BindTail(&'a str),
    Unbind(&'a str),
    /// A name that's a reference.
    Name(&'a ast::Name),
}

/// The free names of a declaration, in order, each with whether it's in the
/// declaration's header (a signature, or a data type's parameters and
/// universe). The dependency pre-pass and project analysis both read a
/// declaration through this, so they see the names checking resolves.
pub(crate) fn decl_refs<'a>(decl: &'a Decl, equations: &'a [Decl]) -> Vec<(Ref<'a>, bool)> {
    let mut out: Vec<(Ref<'a>, bool)> = Vec::new();
    let mut add = |refs: Vec<Ref<'a>>, in_header: bool| {
        out.extend(refs.into_iter().map(|r| (r, in_header)));
    };
    match decl {
        Decl::Signature {
            name,
            ty,
            unfolding,
            defaults,
            decreasing,
            ..
        } => {
            add(free_names(vec![Work::Expr(ty)]), true);
            // Defaults are checked before the body, from the header alone
            // (docs/proposals/signature-defaults.md §5.2).
            add(free_names(defaults_work(ty, defaults)), true);
            // What it unfolds is used by its body
            // (docs/proposals/opaque-definitions.md §6.11, rule 2).
            add(
                free_names(unfolding.iter().map(Work::Name).collect()),
                false,
            );
            let binders = body_binders(ty, equations);
            // The measure is checked with the header's parameters in scope,
            // before the body.
            if let Some(measure) = decreasing {
                let mut work = parameters(ty, equations);
                work.push(Work::Expr(measure));
                add(free_names(work), false);
            }
            let param_types = explicit_param_types(ty, equations);
            let mut body = Vec::new();
            for eq in equations {
                let Decl::Equation {
                    patterns,
                    guard,
                    rhs,
                    ..
                } = eq
                else {
                    continue;
                };
                let mut work: Vec<Work> = binders.iter().map(|x| Work::Bind(x)).collect();
                work.extend(equation_patterns(patterns, &param_types));
                if let Some(guard) = guard {
                    work.push(Work::Expr(&guard.cond));
                    work.extend(GUARD_LEMMAS.names().into_iter().map(Work::Name));
                    if let Some(h) = &guard.binder {
                        work.push(Work::Bind(&h.text));
                    }
                }
                work.extend(rhs.iter().map(Work::Expr));
                if let Some(h) = guard.as_ref().and_then(|g| g.binder.as_ref()) {
                    work.push(Work::Unbind(&h.text));
                }
                body.extend(names_and_proofs(work));
            }
            // A recursive call with no `[decreasing := …]` is proved by
            // `auto`, which tries `arithmetic` when nothing else proves it.
            if decreasing.is_some() && unproved_recursive_call(name, &body) {
                body.push(Ref::Name(&REWRITE_MARKER));
            }
            body.retain(|r| !is_decreasing_proof(r));
            add(body, false);
        }
        Decl::Data {
            params,
            indices,
            sort,
            ctors,
            ..
        } => {
            let mut header = Vec::new();
            let mut bind_params = Vec::new();
            for binder in params {
                header.push(Work::Expr(&binder.ty));
                let n = &binder.name;
                header.push(Work::Bind(&n.text));
                bind_params.push(Work::Bind(&n.text));
            }
            add(free_names(header), true);
            // The index telescope (`type T: Q -> Type`) is a header too. A
            // named index is bound in the later ones.
            let mut index_work = bind_params.clone();
            for (name, ty) in indices {
                index_work.push(Work::Expr(ty));
                if let Some(n) = name {
                    index_work.push(Work::Bind(&n.text));
                }
            }
            add(free_names(index_work), true);
            if let Some(sort) = sort {
                add(free_names(vec![Work::Expr(sort)]), true);
            }
            for ctor in ctors {
                let mut work = bind_params.clone();
                for (k, binder) in ctor.fields.iter().enumerate() {
                    work.push(Work::Expr(&binder.ty));
                    // A default sees the earlier fields
                    // (docs/proposals/named-arguments.md §5.1).
                    if let Some(Some(default)) = ctor.defaults.get(k) {
                        work.push(Work::Expr(default));
                    }
                    work.push(Work::Bind(&binder.name.text));
                }
                // The result type (`: Box a (Succ n)`) sees the fields.
                work.extend(ctor.result.iter().map(Work::Expr));
                add(free_names(work), false);
            }
        }
        Decl::Ability { params, ops, .. } => {
            let mut bind_params = Vec::new();
            let mut header = Vec::new();
            for binder in params {
                header.push(Work::Expr(&binder.ty));
                let n = &binder.name;
                header.push(Work::Bind(&n.text));
                bind_params.push(Work::Bind(&n.text));
            }
            add(free_names(header), true);
            for (_, ty) in ops {
                let mut work = bind_params.clone();
                work.push(Work::Expr(ty));
                add(free_names(work), false);
            }
        }
        Decl::Test { expr, .. } => add(free_names(vec![Work::Expr(expr)]), false),
        Decl::Rules { rules, .. } => add(
            free_names(rules.iter().map(|r| Work::Expr(&r.proof)).collect()),
            false,
        ),
        Decl::Equation { .. } => {}
    }
    out
}

/// Names [`decl_refs`] gives for signature `decl` though they are bound
/// where they are written: those of `match`es' equations
/// (`match e: x with`), and its parameters, which its measure can use.
fn bound_unseen<'a>(decl: &'a Decl, equations: &'a [Decl]) -> Vec<&'a str> {
    let mut names = Vec::new();
    let mut work = Vec::new();
    match decl {
        Decl::Signature { ty, defaults, .. } => {
            work.push(Work::Expr(ty));
            work.extend(defaults.iter().flatten().map(Work::Expr));
            let mut ty = ty;
            loop {
                ty = match ty {
                    Expr::Pi { name, cod, .. } => {
                        names.push(name.text.as_str());
                        cod
                    }
                    Expr::Arrow(_, cod) => cod,
                    _ => break,
                };
            }
        }
        Decl::Test { expr, .. } => work.push(Work::Expr(expr)),
        _ => {}
    }
    for equation in equations {
        if let Decl::Equation { guard, rhs, .. } = equation {
            work.extend(guard.iter().map(|g| Work::Expr(&g.cond)));
            work.extend(rhs.iter().map(Work::Expr));
        }
    }
    names_watching(work, None, &mut names);
    names
}

/// The references an expression makes (for `eval` and the REPL).
pub(crate) fn expr_refs(expr: &Expr) -> Vec<Ref<'_>> {
    free_names(vec![Work::Expr(expr)])
}

/// The names a header's default values use, other than its parameters.
pub(crate) fn default_refs<'a>(ty: &'a Expr, defaults: &'a [Option<Expr>]) -> Vec<Ref<'a>> {
    free_names(defaults_work(ty, defaults))
}

/// The library's `Float`, which a decimal literal refers to.
pub(crate) static FLOAT_TYPE: std::sync::LazyLock<ast::Name> =
    std::sync::LazyLock::new(|| ast::Name {
        text: "Std.Float".to_string(),
        span: stitchwort_syntax::Span::NOWHERE,
    });

/// The library's `Rat`, which a decimal literal refers to too.
pub(crate) static RAT_TYPE: std::sync::LazyLock<ast::Name> =
    std::sync::LazyLock::new(|| ast::Name {
        text: "Std.Rat".to_string(),
        span: stitchwort_syntax::Span::NOWHERE,
    });

/// A reference the pre-pass finds: a name, or dot notation's `.field`
/// (with where it's written, and the name at the head of the receiver's
/// type where that is known: `List` for `xs.length` with `(xs: List a)`).
pub(crate) enum Ref<'a> {
    Name(&'a ast::Name),
    Dot(&'a ast::Name, String, Option<Receiver<'a>>),
}

/// What the pre-pass knows of a dot call's receiver before anything is
/// elaborated.
#[derive(Clone)]
pub(crate) enum Receiver<'a> {
    /// The name at the head of its written type.
    Type(&'a ast::Name),
    /// A variable a pattern binds as a constructor's argument, applied to
    /// this many explicit arguments; its type is the field's, if that is
    /// written ([`Elaborator::receiver_head`]).
    Field(&'a ast::Name, CtorSlot<'a>, usize),
    /// A dot call `r.field` itself, applied to this many explicit arguments:
    /// its type is the result type of the method or field it means
    /// ([`Elaborator::dot_result_head`]).
    Dot(Box<Receiver<'a>>, &'a str, usize),
    /// A name that isn't local, applied to this many explicit arguments:
    /// for a definition of this module, its type is its written result
    /// type ([`Elaborator::call_result_head`]).
    Call(&'a ast::Name, usize),
    /// A list literal, `[x, ..acc]`: inferred, it is a `List`.
    List,
    /// The tail `zs` of a list pattern `[x, ..zs]`: the pattern matches a
    /// `List` and a `Vec` alike, so it is one of the two
    /// ([`crate::library::TAIL_NAMESPACES`]).
    Tail,
}

/// Which argument of a constructor pattern.
#[derive(Clone, Copy)]
pub(crate) enum CtorSlot<'a> {
    /// The `k`th explicit field, in `Jmp offset`.
    Position(usize),
    /// A named field, in `Jmp { offset = o }`.
    Named(&'a str),
}

/// A reference no declaration can have: a `rewrite` is here, or another
/// proof that may be `arithmetic`'s (a `cases`, or a recursive call of a
/// definition with `decreasing` that gives no proof). A program's module
/// loads `arithmetic`'s library for it ([`Elaborator::dependencies`]);
/// a library file doesn't, since `arithmetic`'s library is built on files that
/// use `rewrite` (an edge back would be a cycle), so there a premise is
/// proved by `arithmetic` only where the file loads it anyway.
pub(crate) static REWRITE_MARKER: std::sync::LazyLock<ast::Name> =
    std::sync::LazyLock::new(|| ast::Name {
        text: "%rewrite".to_string(),
        span: Span::NOWHERE,
    });

/// A reference no declaration can have: an `auto` parameter is here, which
/// fills it from the sides of a `&&` hypothesis by `Bool.andLeft` and
/// `andRight` ([`crate::auto::AndSides`]) whether or not the source names
/// them. A program's module loads them for it ([`Elaborator::dependencies`]);
/// a library file doesn't, since the files they are built on have `auto`
/// parameters of their own.
pub(crate) static AND_SIDES_MARKER: std::sync::LazyLock<ast::Name> =
    std::sync::LazyLock::new(|| ast::Name {
        text: "%and-sides".to_string(),
        span: Span::NOWHERE,
    });

/// A reference no declaration can have: `algebra` is here. A program's
/// module loads the library for `algebra` at any commutative ring
/// (`ring::GENERIC_NAMES`); a library file's edge to it is made by the
/// library index (`ring::INSTANCE_NAMES`), only where the file is built on
/// an instance's file, since `CommutativeRing`'s instances are built on files
/// that use `algebra`.
pub(crate) static RING_MARKER: std::sync::LazyLock<ast::Name> =
    std::sync::LazyLock::new(|| ast::Name {
        text: "%ring".to_string(),
        span: Span::NOWHERE,
    });

/// A reference no declaration can have: a handler with a clause for an operation
/// is here. A program's module loads the library's equation of a program that
/// performs nothing ([`crate::moved_pure`]), with which `byComputing` proves the
/// handler's laws, there and in the modules that use it. A library file names it.
pub(crate) static HANDLER_MARKER: std::sync::LazyLock<ast::Name> =
    std::sync::LazyLock::new(|| ast::Name {
        text: "%handler".to_string(),
        span: Span::NOWHERE,
    });

/// A reference no declaration can have: a walk (`byWalking`) is here. It
/// uses the `@[walk]` lemmas in sight without writing their names, so
/// `check --only` keeps them ([`crate::project::plan_theorems`]).
pub(crate) static WALK_MARKER: std::sync::LazyLock<ast::Name> =
    std::sync::LazyLock::new(|| ast::Name {
        text: "%walk".to_string(),
        span: Span::NOWHERE,
    });

/// What a guarded arm's generated equations refer to, written nowhere: a
/// guard on a decided proposition tested by its `Bool` is stated as the
/// proposition, and its proofs go between the two with these
/// (`equations.rs`, `BranchLib`); so does a conjunction of them (decided by
/// `Decidable.and`).
pub(crate) struct GuardLemmas {
    pub(crate) holds_false: ast::Name,
    pub(crate) refute: ast::Name,
    pub(crate) dec_true: ast::Name,
    pub(crate) not_not_of: ast::Name,
    pub(crate) not: ast::Name,
}

impl GuardLemmas {
    pub(crate) fn names(&self) -> [&ast::Name; 5] {
        [
            &self.holds_false,
            &self.refute,
            &self.dec_true,
            &self.not_not_of,
            &self.not,
        ]
    }
}

pub(crate) static GUARD_LEMMAS: std::sync::LazyLock<GuardLemmas> =
    std::sync::LazyLock::new(|| GuardLemmas {
        holds_false: guard_lemma("Std.Decidable.holdsFalse"),
        refute: guard_lemma("Std.Decidable.refute"),
        dec_true: guard_lemma("Std.Bool.decTrue"),
        not_not_of: guard_lemma("Std.Decidable.notNotOf"),
        not: guard_lemma("Std.Decidable.not"),
    });

fn guard_lemma(text: &str) -> ast::Name {
    ast::Name {
        text: text.to_string(),
        span: Span::NOWHERE,
    }
}

/// The names in [`GUARD_LEMMAS`], for the test that each resolves.
#[doc(hidden)]
pub fn guard_lemma_names() -> Vec<&'static str> {
    GUARD_LEMMAS
        .names()
        .into_iter()
        .map(|name| name.text.as_str())
        .collect()
}

/// What `x in c` refers to, written nowhere: the proposition on lists and
/// its decision, and `contains` (on sets and maps) as a dot call.
pub(crate) static MEMBERSHIP: std::sync::LazyLock<[ast::Name; 2]> =
    std::sync::LazyLock::new(|| construct_needs::names(Construct::Membership));

/// What `a ∪ b` and `a ∩ b` refer to, written nowhere: their interfaces,
/// whose library file holds `Set`'s instances too.
pub(crate) static SET_OPERATORS: std::sync::LazyLock<[ast::Name; 2]> =
    std::sync::LazyLock::new(|| {
        let [union] = construct_needs::names(Construct::Union);
        let [intersect] = construct_needs::names(Construct::Intersect);
        [union, intersect]
    });

/// What `a ..< b` and `a ..= b` refer to, written nowhere: the range on
/// `Nat` and on `Int`, since which it is depends on the ends' type.
pub(crate) static RANGE: std::sync::LazyLock<[ast::Name; 2]> =
    std::sync::LazyLock::new(|| construct_needs::names(Construct::Range));

/// What a `NonEmptyList` literal with a spread before its first plain item
/// refers to, written nowhere (`non_empty_literal`).
pub(crate) static PREPEND_LIST: std::sync::LazyLock<ast::Name> = std::sync::LazyLock::new(|| {
    let [name] = construct_needs::names(Construct::PrependList);
    name
});

/// What a `NonEmptyList` literal of only spreads, one of them a
/// `NonEmptyList` with spreads after it, refers to, written nowhere
/// (`spreads_around_non_empty`).
pub(crate) static APPEND_LIST: std::sync::LazyLock<ast::Name> = std::sync::LazyLock::new(|| {
    let [name] = construct_needs::names(Construct::AppendList);
    name
});

/// What a comprehension's generators refer to, written nowhere: the
/// library's `List` functions they call (`ast::generator_method`). The
/// `toList` a `NonEmptyList` source is read through needs nothing more: it
/// is in the file that defines the type.
pub(crate) static GENERATOR: std::sync::LazyLock<[ast::Name; 3]> =
    std::sync::LazyLock::new(|| construct_needs::names(Construct::Generator));

/// The variables a pattern binds.
fn pattern_binders<'a>(pattern: &'a Pattern, out: &mut Vec<&'a str>) {
    match pattern {
        Pattern::Var(x) | Pattern::TextRest(x) => out.push(&x.text),
        Pattern::Prefix { rest, .. } => pattern_binders(rest, out),
        Pattern::Ctor(_, args, _) => args.iter().for_each(|p| pattern_binders(p, out)),
        Pattern::Tuple(a, b, _) => {
            pattern_binders(a, out);
            pattern_binders(b, out);
        }
        Pattern::Cons(a, b, _) => {
            pattern_binders(a, out);
            pattern_binders(b, out);
        }
        Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
            fields.iter().for_each(|(_, p)| pattern_binders(p, out))
        }
        Pattern::Named(_, p, _) => pattern_binders(p, out),
        Pattern::Or(alternatives, _) => alternatives.iter().for_each(|p| pattern_binders(p, out)),
        Pattern::Wildcard(_)
        | Pattern::Absurd(_)
        | Pattern::Num(..)
        | Pattern::NegNum(..)
        | Pattern::Char(..)
        | Pattern::Text(..)
        | Pattern::Nil(_) => {}
    }
}

/// `Std.Empty`, which an `if` line's reading is tried against, and whose
/// `absurd` a check's branch may be wrapped in (`if_line.rs`).
pub(crate) static EMPTY_TYPE: std::sync::LazyLock<ast::Name> =
    std::sync::LazyLock::new(|| ast::Name {
        text: "Std.Empty".to_string(),
        span: Span::NOWHERE,
    });

/// A reference no declaration can have: a `[decreasing := …]` argument is
/// here. Only [`names_and_proofs`] gives it.
static DECREASING_PROOF: std::sync::LazyLock<ast::Name> = std::sync::LazyLock::new(|| ast::Name {
    text: "%decreasing".to_string(),
    span: Span::NOWHERE,
});

fn is_decreasing_proof(r: &Ref<'_>) -> bool {
    matches!(r, Ref::Name(n) if std::ptr::eq(*n, &*DECREASING_PROOF))
}

/// Whether a body whose references, with its `[decreasing := …]`
/// arguments, are `refs` names `name` more often than it gives such a proof.
fn unproved_recursive_call(name: &ast::Name, refs: &[Ref<'_>]) -> bool {
    let short = name.text.rsplit('.').next().unwrap_or(&name.text);
    let calls = refs
        .iter()
        .filter(|r| match r {
            Ref::Name(n) => n.text == name.text || n.text == short,
            Ref::Dot(_, field, _) => field == short,
        })
        .count();
    let proofs = refs.iter().filter(|r| is_decreasing_proof(r)).count();
    calls > proofs
}

/// The name at the head of the type of the field `slot` of the constructor
/// `ctor` (of a data type with `params` and `indices`), applied to
/// `applied` explicit arguments, if no parameter or field can stand for it:
/// for a variable a pattern binds, or (`pattern` false) for a projection.
fn field_head<'i>(
    params: &'i [ast::Binder],
    indices: &'i [(Option<ast::Name>, Expr)],
    decl: &'i ast::CtorDecl,
    slot: CtorSlot<'_>,
    applied: usize,
    pattern: bool,
) -> Option<&'i ast::Name> {
    // Braces after a constructor declared with brackets are a record
    // pattern, not its fields.
    if pattern && matches!(slot, CtorSlot::Named(_)) && !decl.braced {
        return None;
    }
    // The explicit fields, one per name.
    let explicit: Vec<(&ast::Name, &Expr)> = decl
        .fields
        .iter()
        .enumerate()
        .filter(|(i, _)| !decl.implicit.get(*i).copied().unwrap_or(false))
        .map(|(_, b)| (&b.name, &b.ty))
        .collect();
    let (_, ty) = match slot {
        CtorSlot::Position(k) => *explicit.get(k)?,
        CtorSlot::Named(field) => *explicit.iter().find(|(n, _)| n.text == field)?,
    };
    let (result, passed) = applied_type(ty, applied)?;
    let head = type_head(result)?;
    let variable = head_variable(&head.text);
    let bound_in_decl = passed.contains(&variable)
        || params
            .iter()
            .chain(decl.fields.iter())
            .map(|b| &b.name)
            .chain(indices.iter().filter_map(|(n, _)| n.as_ref()))
            .any(|n| n.text == variable);
    (!bound_in_decl).then_some(head)
}

/// The name at the head of the type of the definition `decl` applied to
/// `applied` explicit arguments, if its written type gives it as a name
/// none of the parameters passed stands for. Not for one with parameter
/// defaults, since a default fills a parameter no argument is written for,
/// nor for a synonym, which is a type.
pub(crate) fn signature_result_head(decl: &Decl, applied: usize) -> Option<&ast::Name> {
    let Decl::Signature {
        ty,
        synonym: false,
        defaults,
        ..
    } = decl
    else {
        return None;
    };
    if !defaults.is_empty() {
        return None;
    }
    let (result, passed) = applied_type(ty, applied)?;
    type_head(result).filter(|head| !passed.contains(&head_variable(&head.text)))
}

/// What the walk in [`names_and_proofs`] knows of a bound variable's type.
#[derive(Clone, Copy)]
enum Binding<'a> {
    /// Its type as written.
    Typed(&'a Expr),
    /// It is a constructor pattern's argument (so its type is the field's).
    Field(&'a ast::Name, CtorSlot<'a>),
    /// It is the tail of a list pattern.
    Tail,
}

/// Each variable's bindings in scope, innermost last: `None` for one whose
/// type isn't written.
type Bound<'a> = HashMap<&'a str, Vec<Option<Binding<'a>>>>;

/// The name at the head of the written type `ty`, unless it is a local
/// variable.
fn written_head<'a>(bound: &Bound<'a>, ty: &'a Expr) -> Option<&'a ast::Name> {
    type_head(ty).filter(|head| {
        !bound
            .get(head_variable(&head.text))
            .is_some_and(|bindings| !bindings.is_empty())
    })
}

/// The type a function of written type `ty` gives once applied to
/// `explicit` explicit arguments, with the names of the parameters passed
/// (implicit ones included, which the application fills in), which the
/// result may mention. `None` where that isn't evident from what's written:
/// fewer written parameters than arguments.
fn applied_type(ty: &Expr, explicit: usize) -> Option<(&Expr, Vec<&str>)> {
    let (mut ty, mut left, mut passed) = (ty, explicit, Vec::new());
    while left > 0 {
        ty = match ty {
            Expr::Pi {
                name,
                implicit,
                cod,
                ..
            } => {
                passed.push(name.text.as_str());
                if !implicit {
                    left -= 1;
                }
                cod
            }
            Expr::Arrow(_, cod) => {
                left -= 1;
                cod
            }
            _ => return None,
        };
    }
    Some((ty, passed))
}

/// What is known of the type of `x` applied to `explicit` explicit
/// arguments, `x` a variable bound in `bound`.
fn variable_receiver<'a>(bound: &Bound<'a>, x: &str, explicit: usize) -> Option<Receiver<'a>> {
    match bound.get(x)?.last().copied()?? {
        Binding::Typed(ty) => {
            let (result, passed) = applied_type(ty, explicit)?;
            written_head(bound, result)
                .filter(|head| !passed.contains(&head_variable(&head.text)))
                .map(Receiver::Type)
        }
        Binding::Field(ctor, slot) => Some(Receiver::Field(ctor, slot, explicit)),
        // Applied, it is some other type.
        Binding::Tail => (explicit == 0).then_some(Receiver::Tail),
    }
}

/// `f.a.b` written as fields of a name: `f`, and the path `a.b` after it.
fn field_path(mut e: &Expr) -> Option<(&ast::Name, String)> {
    let mut fields = Vec::new();
    loop {
        match e {
            Expr::Field(inner, field, _) => {
                fields.push(field.text.as_str());
                e = inner;
            }
            Expr::Var(owner) => {
                fields.reverse();
                return Some((owner, fields.join(".")));
            }
            _ => return None,
        }
    }
}

/// What is known, before anything is elaborated, of the type of the dot
/// call receiver `e`: a local variable with a written type, or one a
/// constructor pattern binds, applied to some explicit arguments
/// (`(rest ()).map f`), or `(e: T)`. Anything else is `None`.
fn expr_receiver<'a>(bound: &Bound<'a>, e: &'a Expr) -> Option<Receiver<'a>> {
    receiver_within(bound, e, MAX_RECEIVER_FIELDS)
}

/// How many `.field`s of a receiver are followed. A chain is read in a loop,
/// so its length is not bounded by the parser's nesting limit, and a longer
/// one is as unknown as any form not understood.
const MAX_RECEIVER_FIELDS: usize = 64;

/// [`expr_receiver`], following at most `room` more fields.
fn receiver_within<'a>(bound: &Bound<'a>, e: &'a Expr, room: usize) -> Option<Receiver<'a>> {
    let (mut head, mut explicit) = (e, 0);
    loop {
        head = match head {
            Expr::Bracketed(inner, _) => inner,
            // `[x := e]` fills an implicit parameter, so it passes no
            // explicit one. `(x := e)` passes an explicit one, though not
            // always the next: when some are left out, what is left is a
            // function type, which has no head, whichever were passed.
            Expr::App(f, arg) if matches!(**arg, Expr::NamedArg(.., ast::Bracket::Square)) => f,
            Expr::App(f, _) => {
                explicit += 1;
                f
            }
            _ => break,
        };
    }
    match head {
        Expr::Var(n) => match n.text.split_once('.') {
            // `p.a.b`, with `p` local: dot calls.
            Some((first, fields)) if bound.get(first).is_some_and(|b| !b.is_empty()) => {
                let mut fields: Vec<&str> = fields.split('.').collect();
                let last = fields.pop()?;
                let mut receiver = variable_receiver(bound, first, 0)?;
                for field in fields {
                    receiver = Receiver::Dot(Box::new(receiver), field, 0);
                }
                Some(Receiver::Dot(Box::new(receiver), last, explicit))
            }
            _ if bound.get(n.text.as_str()).is_some_and(|b| !b.is_empty()) => {
                variable_receiver(bound, &n.text, explicit)
            }
            // A name that isn't local, as `(make n).value`.
            _ => Some(Receiver::Call(n, explicit)),
        },
        // Depth: `room` falls by one for each field, so at most
        // `MAX_RECEIVER_FIELDS` levels.
        Expr::Field(inner, field, _) => Some(Receiver::Dot(
            Box::new(receiver_within(bound, inner, room.checked_sub(1)?)?),
            &field.text,
            explicit,
        )),
        Expr::Ann(_, ty, _) if explicit == 0 => written_head(bound, ty).map(Receiver::Type),
        // Inferred with no expected type, a list literal is a `List`.
        Expr::List(..) if explicit == 0 => Some(Receiver::List),
        // `a ++ b` has the type of `a`, which `b` is then checked against.
        Expr::Binary(BinOp::Append, a, _, _) if explicit == 0 => {
            receiver_within(bound, a, room.checked_sub(1)?)
        }
        _ => None,
    }
}

/// The free names in `work`, in order: names used that aren't bound by a
/// binder around them.
fn free_names(work: Vec<Work<'_>>) -> Vec<Ref<'_>> {
    let mut out = names_and_proofs(work);
    out.retain(|r| !is_decreasing_proof(r));
    out
}

/// The free names of the expression `e`, in order.
pub(crate) fn free_names_of(e: &Expr) -> Vec<Ref<'_>> {
    free_names(vec![Work::Expr(e)])
}

/// [`free_names`], with [`DECREASING_PROOF`] where a `[decreasing := …]`
/// argument is. A work list rather than recursion, since expressions can
/// nest more deeply than recursion could follow.
fn names_and_proofs(work: Vec<Work<'_>>) -> Vec<Ref<'_>> {
    names_watching(work, None, &mut Vec::new()).0
}

/// The free uses of the name `from` in `e` (as the name or the head of a
/// dotted one), if writing `to` in their place would capture none of them:
/// `None` where a use sits under a binder of `to`.
pub(crate) fn uses_renamable<'a>(e: &'a Expr, from: &str, to: &str) -> Option<Vec<&'a ast::Name>> {
    let (refs, captured) = names_watching(vec![Work::Expr(e)], Some((from, to)), &mut Vec::new());
    if captured {
        return None;
    }
    Some(
        refs.into_iter()
            .filter_map(|r| match r {
                Ref::Name(n) if n.text.split('.').next() == Some(from) => Some(n),
                _ => None,
            })
            .collect(),
    )
}

/// [`names_and_proofs`], and with `watch = Some((from, to))` whether a free
/// use of `from` sits under a binder of `to`. The names of the `match`es'
/// equations, which it doesn't bind, are added to `equations`.
fn names_watching<'a>(
    work: Vec<Work<'a>>,
    watch: Option<(&str, &str)>,
    equations: &mut Vec<&'a str>,
) -> (Vec<Ref<'a>>, bool) {
    let mut captured = false;
    let mut stack: Vec<Work> = work;
    stack.reverse();
    // Each variable's bindings in scope, innermost last, with what is
    // written of its type.
    let mut bound: Bound<'_> = HashMap::default();
    let mut out = Vec::new();
    // Pushes steps to run in the order given.
    fn then<'a>(stack: &mut Vec<Work<'a>>, steps: Vec<Work<'a>>) {
        stack.extend(steps.into_iter().rev());
    }
    while let Some(step) = stack.pop() {
        let expr = match step {
            Work::Bind(x) => {
                bound.entry(x).or_default().push(None);
                continue;
            }
            Work::BindTyped(x, ty) => {
                bound.entry(x).or_default().push(Some(Binding::Typed(ty)));
                continue;
            }
            Work::BindField(x, ctor, slot) => {
                bound
                    .entry(x)
                    .or_default()
                    .push(Some(Binding::Field(ctor, slot)));
                continue;
            }
            Work::BindTail(x) => {
                bound.entry(x).or_default().push(Some(Binding::Tail));
                continue;
            }
            Work::Unbind(x) => {
                if let Some(bindings) = bound.get_mut(x) {
                    bindings.pop();
                }
                continue;
            }
            Work::Name(n) => {
                let binding = |x: &str| bound.get(x).and_then(|bindings| bindings.last().copied());
                if binding(&n.text).is_some() {
                    continue;
                }
                if let Some((from, to)) = watch
                    && n.text.split('.').next() == Some(from)
                    && bound.get(to).is_some_and(|bindings| !bindings.is_empty())
                {
                    captured = true;
                }
                // `p.name`, with `p` local: dot notation. Only the first
                // field's receiver has a written type.
                match n.text.split_once('.').and_then(|(first, rest)| {
                    Some((
                        binding(first)?.map(|_| variable_receiver(&bound, first, 0)),
                        rest,
                    ))
                }) {
                    Some((head, rest)) => {
                        // Each field's receiver is the dot call before it.
                        let mut receiver = head.flatten();
                        for f in rest.split('.') {
                            out.push(Ref::Dot(n, f.to_string(), receiver.clone()));
                            receiver = receiver.map(|r| Receiver::Dot(Box::new(r), f, 0));
                        }
                    }
                    None => out.push(Ref::Name(n)),
                }
                continue;
            }
            Work::Pattern(p) => {
                match p {
                    Pattern::Var(x) | Pattern::TextRest(x) => {
                        bound.entry(&x.text).or_default().push(None)
                    }
                    Pattern::Prefix { rest, .. } => then(&mut stack, vec![Work::Pattern(rest)]),
                    Pattern::Ctor(n, args, _) => {
                        out.push(Ref::Name(n));
                        then(
                            &mut stack,
                            args.iter()
                                .scan(0, |k, arg| {
                                    // `[n := p]` names an implicit field; it
                                    // takes no position.
                                    if matches!(arg, Pattern::Named(..)) {
                                        return Some(Work::Pattern(arg));
                                    }
                                    *k += 1;
                                    Some(match arg {
                                        Pattern::Var(x) => {
                                            Work::BindField(&x.text, n, CtorSlot::Position(*k - 1))
                                        }
                                        _ => Work::Pattern(arg),
                                    })
                                })
                                .collect(),
                        );
                    }
                    Pattern::Tuple(a, b, _) => {
                        then(&mut stack, vec![Work::Pattern(a), Work::Pattern(b)]);
                    }
                    Pattern::Cons(a, b, _) => {
                        let tail = match &**b {
                            Pattern::Var(x) => Work::BindTail(&x.text),
                            _ => Work::Pattern(b),
                        };
                        then(&mut stack, vec![Work::Pattern(a), tail]);
                    }
                    Pattern::Named(_, p, _) => then(&mut stack, vec![Work::Pattern(p)]),
                    Pattern::Or(alternatives, _) => {
                        then(&mut stack, alternatives.iter().map(Work::Pattern).collect());
                    }
                    Pattern::CtorFields { ctor, fields, .. } => {
                        out.push(Ref::Name(ctor));
                        then(
                            &mut stack,
                            fields
                                .iter()
                                .map(|(field, p)| match p {
                                    Pattern::Var(x) => {
                                        Work::BindField(&x.text, ctor, CtorSlot::Named(&field.text))
                                    }
                                    _ => Work::Pattern(p),
                                })
                                .collect(),
                        );
                    }
                    Pattern::Record { fields, .. } => {
                        then(
                            &mut stack,
                            fields.iter().map(|(_, p)| Work::Pattern(p)).collect(),
                        );
                    }
                    Pattern::Wildcard(_)
                    | Pattern::Absurd(_)
                    | Pattern::Nil(_)
                    | Pattern::Num(..)
                    | Pattern::NegNum(..)
                    | Pattern::Char(..)
                    | Pattern::Text(..) => {}
                }
                continue;
            }
            Work::Expr(e) => e,
        };
        match expr {
            Expr::Var(n) => stack.push(Work::Name(n)),
            // A decimal literal is a `Rat` or a `Float`, which only
            // elaboration decides: it needs both of the library's.
            Expr::Float(..) => {
                out.push(Ref::Name(&FLOAT_TYPE));
                out.push(Ref::Name(&RAT_TYPE));
            }
            Expr::Num(..)
            | Expr::Str(..)
            | Expr::Include(..)
            | Expr::Char(..)
            | Expr::Type(..)
            | Expr::Prop(_)
            | Expr::Hole(_)
            | Expr::Goal(_)
            | Expr::Missing(_)
            | Expr::Unit(_) => {}
            Expr::Binary(op @ (BinOp::In | BinOp::Subset), a, b, _) => {
                out.extend(MEMBERSHIP.iter().map(Ref::Name));
                out.push(Ref::Dot(&MEMBERSHIP[0], "contains".to_string(), None));
                if *op == BinOp::Subset {
                    // The tests it is where a `Bool` is expected. Its
                    // decisions aren't named: `Set.decSubset` is in
                    // `isSubset`'s library file, which this dot call
                    // loads when `Set` is, and `List.decSubset` in
                    // `List.decMem`'s. Naming `Set.decSubset` would make
                    // every library file that writes `⊆` need `Set`'s.
                    out.push(Ref::Dot(&MEMBERSHIP[0], "isSubset".to_string(), None));
                    out.push(Ref::Dot(&MEMBERSHIP[0], "all".to_string(), None));
                }
                then(&mut stack, vec![Work::Expr(a), Work::Expr(b)]);
            }
            Expr::Binary(op @ (BinOp::Union | BinOp::Intersect), a, b, _) => {
                let i = usize::from(*op == BinOp::Intersect);
                out.push(Ref::Name(&SET_OPERATORS[i]));
                then(&mut stack, vec![Work::Expr(a), Work::Expr(b)]);
            }
            Expr::Binary(BinOp::Range | BinOp::RangeThrough, a, b, _) => {
                out.extend(RANGE.iter().map(Ref::Name));
                then(&mut stack, vec![Work::Expr(a), Work::Expr(b)]);
            }
            Expr::App(a, b)
            | Expr::Arrow(a, b)
            | Expr::Binary(_, a, b, _)
            | Expr::Pipe(a, b)
            | Expr::Seq(a, b) => {
                then(&mut stack, vec![Work::Expr(a), Work::Expr(b)]);
            }
            Expr::Neg(a, _, _) | Expr::Bracketed(a, _) | Expr::Interpolated(a, _) => {
                stack.push(Work::Expr(a))
            }
            Expr::Lam(names, body, _) => {
                let (bind, unbind) = binds(names);
                let mut steps = bind;
                steps.push(Work::Expr(body));
                steps.extend(unbind);
                then(&mut stack, steps);
            }
            Expr::TypedLam(name, mode, ty, body, _) => {
                if *mode == ast::Mode::Auto {
                    out.push(Ref::Name(&AND_SIDES_MARKER));
                }
                let (bind, unbind) = typed_binds(std::slice::from_ref(name), ty);
                let mut steps = vec![Work::Expr(ty)];
                steps.extend(bind);
                steps.push(Work::Expr(body));
                steps.extend(unbind);
                then(&mut stack, steps);
            }
            Expr::Pi {
                name,
                dom,
                cod,
                auto,
                ..
            } => {
                if *auto {
                    out.push(Ref::Name(&AND_SIDES_MARKER));
                }
                let (bind, unbind) = typed_binds(std::slice::from_ref(name), dom);
                let mut steps = vec![Work::Expr(dom)];
                steps.extend(bind);
                steps.push(Work::Expr(cod));
                steps.extend(unbind);
                then(&mut stack, steps);
            }
            Expr::NamedArg(name, value, _, _) => {
                if name.text == "decreasing" {
                    out.push(Ref::Name(&DECREASING_PROOF));
                }
                stack.push(Work::Expr(value));
            }
            Expr::If {
                binder,
                cond,
                then: yes,
                otherwise,
                ..
            } => {
                let mut steps = vec![Work::Expr(cond)];
                steps.extend(binder.iter().map(|b| Work::Bind(&b.text)));
                steps.extend([Work::Expr(yes), Work::Expr(otherwise)]);
                steps.extend(binder.iter().map(|b| Work::Unbind(&b.text)));
                then(&mut stack, steps);
            }
            // As the `if` it is a check of, whichever its reading, and
            // `Empty`, which the reading is tried against.
            Expr::IfLine {
                binder,
                cond,
                then: yes,
                rest,
                ..
            } => {
                out.push(Ref::Name(&EMPTY_TYPE));
                let mut steps = vec![Work::Expr(cond)];
                steps.extend(binder.iter().map(|b| Work::Bind(&b.text)));
                steps.extend([Work::Expr(yes), Work::Expr(rest)]);
                steps.extend(binder.iter().map(|b| Work::Unbind(&b.text)));
                then(&mut stack, steps);
            }
            // A decimal written straight at `Rat` is a `Rat` and never
            // looks at `Float`, so it needs only `Rat`'s file (which keeps
            // `Rat.sw` and `Float.sw` free to use decimals).
            Expr::Ann(e, t, _)
                if (matches!(&**e, Expr::Float(..))
                    || matches!(&**e, Expr::Neg(x, _, _) if matches!(&**x, Expr::Float(..))))
                    && matches!(&**t, Expr::Var(n) if n.text == "Rat" || n.text == "Std.Rat") =>
            {
                out.push(Ref::Name(&RAT_TYPE));
                then(&mut stack, vec![Work::Expr(t)]);
            }
            Expr::Ann(e, t, _) | Expr::Tuple(e, t, _) => {
                then(&mut stack, vec![Work::Expr(e), Work::Expr(t)]);
            }
            Expr::List(items, _) => {
                // Against a `NonEmptyList`, a spread (or guarded item) before
                // the first plain item, or before the first `NonEmptyList`
                // spread, is put in front with `prependList`, and in a literal
                // of only spreads, those after that spread are added with
                // `appendList` (`non_empty_literal`); the expected type and
                // the spreads' types aren't known here.
                let is_spread = |i: &Expr| matches!(i, Expr::Spread(..));
                let all_spreads = items.iter().all(is_spread);
                if items.first().is_some_and(is_spread) && (!all_spreads || items.len() > 1) {
                    out.push(Ref::Name(&PREPEND_LIST));
                }
                if all_spreads && items.len() > 1 {
                    out.push(Ref::Name(&APPEND_LIST));
                }
                then(&mut stack, items.iter().map(Work::Expr).collect())
            }
            Expr::Spread(e, _) => then(&mut stack, vec![Work::Expr(e)]),
            Expr::Record { base, fields, .. } => {
                let mut steps: Vec<Work> = base.iter().map(|b| Work::Expr(b)).collect();
                steps.extend(fields.iter().map(|(_, e)| Work::Expr(e)));
                then(&mut stack, steps);
            }
            Expr::CtorFields {
                ctor, base, fields, ..
            } => {
                stack.push(Work::Name(ctor));
                then(
                    &mut stack,
                    base.iter()
                        .map(|b| Work::Expr(b))
                        .chain(fields.iter().map(|(_, e)| Work::Expr(e)))
                        .collect(),
                );
            }
            Expr::Field(e, field, _) if ast::generator_method(&field.text).is_some() => {
                let name = GENERATOR.iter().find(|n| {
                    Some(n.text.rsplit('.').next().unwrap_or(""))
                        == ast::generator_method(&field.text)
                });
                out.extend(name.map(Ref::Name));
                stack.push(Work::Expr(e));
            }
            Expr::Field(e, field, _) => {
                let receiver = expr_receiver(&bound, e);
                // `let p <- e` calls `flatMap` or `map` (`arrow_bind.rs`).
                let text = match crate::arrow_bind::is_bind(field) {
                    true => crate::arrow_bind::shown_method(field).to_string(),
                    false => field.text.clone(),
                };
                out.push(Ref::Dot(field, text, receiver));
                // `f.eq2`, read as a field of `f`: the equations of `f`, which
                // the library and the core make on demand (`equations.rs`).
                // `f.time` too, which is made on demand (`time.rs`).
                if let Expr::Var(owner) = &**e
                    && (field.text == "induct"
                        || field.text == crate::time::SUFFIX
                        || field.text == crate::time::FAIL_SUFFIX
                        || crate::equations::is_equation_name(&format!("f.{}", field.text)))
                {
                    out.push(Ref::Dot(owner, field.text.clone(), None));
                }
                // A local definition's time, `f.go.time`: the field is the
                // path from `f`, which `Elaborator::ensure_named_times` reads
                // as one name.
                if (field.text == crate::time::SUFFIX || field.text == crate::time::FAIL_SUFFIX)
                    && let Expr::Field(..) = &**e
                    && let Some((owner, path)) = field_path(e)
                {
                    out.push(Ref::Dot(owner, format!("{path}.{}", field.text), None));
                }
                stack.push(Work::Expr(e));
            }
            // What the proof `arithmetic` writes refers to (crates/elab/src/omega/).
            Expr::Omega { facts, .. } => {
                out.extend(crate::omega::LIBRARY_NAMES.iter().map(Ref::Name));
                then(&mut stack, facts.iter().map(Work::Expr).collect());
            }
            // `cases` closes cases by `arithmetic` (crates/elab/src/cases.rs): as
            // for `rewrite`, a program's `cases` loads its library.
            Expr::Cases { body, .. } => {
                out.push(Ref::Name(&REWRITE_MARKER));
                then(&mut stack, body.iter().map(|b| Work::Expr(b)).collect());
            }
            // A walk closes leaves by `arithmetic` and `cases`' closers
            // (crates/elab/src/walk.rs).
            Expr::Walk(w) => {
                out.extend(crate::omega::LIBRARY_NAMES.iter().map(Ref::Name));
                out.push(Ref::Name(&REWRITE_MARKER));
                out.push(Ref::Name(&WALK_MARKER));
                then(
                    &mut stack,
                    w.items.iter().chain(&w.body).map(Work::Expr).collect(),
                );
            }
            // `byFacts` closes parts by `arithmetic` and `cases`' closers,
            // and opens `∃` facts with `Exists.elim` (crates/elab/src/facts.rs).
            Expr::Facts(f) => {
                out.extend(crate::omega::LIBRARY_NAMES.iter().map(Ref::Name));
                out.push(Ref::Name(&REWRITE_MARKER));
                then(
                    &mut stack,
                    f.items.iter().chain(&f.body).map(Work::Expr).collect(),
                );
            }
            // And `algebra` (crates/elab/src/ring.rs).
            Expr::Ring { facts, .. } => {
                out.extend(crate::ring::LIBRARY_NAMES.iter().map(Ref::Name));
                out.push(Ref::Name(&RING_MARKER));
                then(&mut stack, facts.iter().map(Work::Expr).collect());
            }
            Expr::Calc { first, steps, .. } => {
                let mut steps_work = vec![Work::Expr(first)];
                for step in steps {
                    steps_work.push(Work::Expr(&step.rhs));
                    steps_work.extend(step.proof.iter().map(Work::Expr));
                }
                then(&mut stack, steps_work);
            }
            Expr::Rewrite {
                rules,
                target,
                body,
                ..
            } => {
                // `rewrite` proves a rule's premises by `arithmetic` (rewrite.rs,
                // `discharge`): a program's `rewrite` loads its library
                // ([`REWRITE_MARKER`]).
                out.push(Ref::Name(&REWRITE_MARKER));
                let mut steps_work: Vec<Work> =
                    rules.iter().map(|r| Work::Expr(&r.proof)).collect();
                steps_work.extend(target.iter().map(|t| Work::Expr(t)));
                steps_work.extend(body.iter().map(|b| Work::Expr(b)));
                then(&mut stack, steps_work);
            }
            Expr::Effect(row, ty) => {
                let mut steps: Vec<Work> = row.abilities.iter().map(Work::Expr).collect();
                steps.extend(row.tail.iter().filter(|_| !row.open_tail()).map(Work::Name));
                steps.push(Work::Expr(ty));
                then(&mut stack, steps);
            }
            Expr::Let {
                name,
                ty,
                value,
                body,
                ..
            } => {
                let mut steps: Vec<Work> = ty.iter().map(|t| Work::Expr(t)).collect();
                steps.extend([
                    Work::Expr(value),
                    match ty {
                        Some(ty) => Work::BindTyped(&name.text, ty),
                        None => Work::Bind(&name.text),
                    },
                    Work::Expr(body),
                    Work::Unbind(&name.text),
                ]);
                then(&mut stack, steps);
            }
            Expr::Match {
                scrutinees, alts, ..
            } => {
                equations.extend(
                    (scrutinees.iter()).filter_map(|s| Some(s.name.as_ref()?.text.as_str())),
                );
                let mut steps: Vec<Work> = scrutinees.iter().map(|s| Work::Expr(&s.expr)).collect();
                for alt in alts {
                    // The patterns' constructors are references; their
                    // variables are bound in the body only.
                    let mut vars = Vec::new();
                    for p in &alt.patterns {
                        pattern_binders(p, &mut vars);
                        steps.push(Work::Pattern(p));
                    }
                    if let Some(guard) = &alt.guard {
                        steps.push(Work::Expr(&guard.cond));
                        steps.extend(GUARD_LEMMAS.names().into_iter().map(Work::Name));
                        if let Some(h) = &guard.binder {
                            steps.push(Work::Bind(&h.text));
                            vars.push(&h.text);
                        }
                    }
                    steps.extend(alt.body.as_ref().map(Work::Expr));
                    steps.extend(vars.into_iter().map(Work::Unbind));
                }
                then(&mut stack, steps);
            }
            // The definitions' names are bound in all of them and the rest
            // of the block.
            Expr::LocalDefs { defs, body, .. } => {
                let names: Vec<&str> = defs.iter().filter_map(local_name).collect();
                let mut steps: Vec<Work> = names.iter().map(|x| Work::Bind(x)).collect();
                for def in defs {
                    steps.extend(local_def_work(def));
                }
                steps.push(Work::Expr(body));
                steps.extend(names.iter().map(|x| Work::Unbind(x)));
                then(&mut stack, steps);
            }
            Expr::Induct { call, alts, .. } => {
                // `match induct (f x)` uses `f.induct`, which the library
                // makes on demand, as it does when the file writes
                // `f.induct` out.
                let mut head = &**call;
                loop {
                    match head {
                        Expr::App(f, _) | Expr::Bracketed(f, _) => head = f,
                        Expr::Var(owner) => {
                            out.push(Ref::Dot(owner, "induct".to_string(), None));
                            break;
                        }
                        _ => break,
                    }
                }
                let mut steps = vec![Work::Expr(call)];
                for alt in alts {
                    steps.extend(alt.binders.iter().map(|b| Work::Bind(&b.text)));
                    steps.push(Work::Expr(&alt.body));
                    steps.extend(alt.binders.iter().map(|b| Work::Unbind(&b.text)));
                }
                then(&mut stack, steps);
            }
            Expr::Handle { body, clauses, .. }
            | Expr::Reify {
                thunk: body,
                clauses,
                ..
            } => {
                if matches!(expr, Expr::Handle { .. })
                    && clauses.iter().any(|c| matches!(c, Clause::Op { .. }))
                {
                    out.push(Ref::Name(&HANDLER_MARKER));
                }
                let mut steps = vec![Work::Expr(body)];
                for clause in clauses {
                    match clause {
                        Clause::Return { var, body } => steps.extend([
                            Work::Bind(&var.text),
                            Work::Expr(body),
                            Work::Unbind(&var.text),
                        ]),
                        Clause::Op { op, arg, k, body } => {
                            steps.push(Work::Name(op));
                            let arg_var = match arg {
                                Pattern::Var(x) => Some(x.text.as_str()),
                                _ => None,
                            };
                            let mut arg_vars = Vec::new();
                            if arg_var.is_none() {
                                pattern_binders(arg, &mut arg_vars);
                                steps.push(Work::Pattern(arg));
                            }
                            steps.extend(arg_var.map(Work::Bind));
                            steps.extend([
                                Work::Bind(&k.text),
                                Work::Expr(body),
                                Work::Unbind(&k.text),
                            ]);
                            steps.extend(arg_var.map(Work::Unbind));
                            steps.extend(arg_vars.into_iter().map(Work::Unbind));
                        }
                    }
                }
                then(&mut stack, steps);
            }
        }
    }
    (out, captured)
}

/// A local definition's name.
fn local_name(def: &ast::LocalDef) -> Option<&str> {
    match &def.signature {
        Decl::Signature { name, .. } => Some(&name.text),
        _ => None,
    }
}

/// The walk of a local definition: its type, then each equation with its
/// variables bound.
fn local_def_work(def: &ast::LocalDef) -> Vec<Work<'_>> {
    let Decl::Signature { ty, defaults, .. } = &def.signature else {
        return Vec::new();
    };
    let mut work = vec![Work::Expr(ty)];
    work.extend(defaults_work(ty, defaults));
    let binders = body_binders(ty, &def.equations);
    let param_types = explicit_param_types(ty, &def.equations);
    for eq in &def.equations {
        let Decl::Equation {
            patterns,
            guard,
            rhs,
            ..
        } = eq
        else {
            continue;
        };
        let mut vars = Vec::new();
        for p in patterns {
            pattern_binders(p, &mut vars);
        }
        work.extend(binders.iter().map(|x| Work::Bind(x)));
        work.extend(equation_patterns(patterns, &param_types));
        if let Some(guard) = guard {
            work.push(Work::Expr(&guard.cond));
            work.extend(GUARD_LEMMAS.names().into_iter().map(Work::Name));
            if let Some(h) = &guard.binder {
                work.push(Work::Bind(&h.text));
            }
        }
        work.extend(rhs.iter().map(Work::Expr));
        if let Some(h) = guard.as_ref().and_then(|g| g.binder.as_ref()) {
            work.push(Work::Unbind(&h.text));
        }
        work.extend(vars.into_iter().map(Work::Unbind));
        work.extend(binders.iter().map(|x| Work::Unbind(x)));
    }
    work
}

/// The names a local definition refers to (and doesn't bind itself), with
/// each dot call's field as `.f`: it may call a local method `T.f`
/// (`local::refers`).
pub(crate) fn local_refs(def: &ast::LocalDef) -> Vec<String> {
    free_names(local_def_work(def))
        .into_iter()
        .map(|r| match r {
            Ref::Name(n) => n.text.clone(),
            Ref::Dot(_, field, _) => format!(".{field}"),
        })
        .collect()
}

/// Binding `names`, all of type `ty` as written, around a part of an
/// expression: the steps before it and after it.
fn typed_binds<'a>(names: &'a [ast::Name], ty: &'a Expr) -> (Vec<Work<'a>>, Vec<Work<'a>>) {
    (
        names.iter().map(|n| Work::BindTyped(&n.text, ty)).collect(),
        names.iter().map(|n| Work::Unbind(&n.text)).collect(),
    )
}

/// Binding `names` around a part of an expression: the steps before it and
/// after it.
fn binds(names: &[ast::Name]) -> (Vec<Work<'_>>, Vec<Work<'_>>) {
    (
        names.iter().map(|n| Work::Bind(&n.text)).collect(),
        names.iter().map(|n| Work::Unbind(&n.text)).collect(),
    )
}

/// Tarjan's strongly connected components of a graph given by adjacency
/// lists, without recursion. Each component's members, each component after
/// every component it has an edge into (reverse topological order).
pub(crate) fn tarjan(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = edges.len();
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut components = Vec::new();
    let mut next = 0;
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        // (node, how many of its edges have been followed)
        let mut calls = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut e)) = calls.last_mut() {
            if let Some(&w) = edges[v].get(*e) {
                *e += 1;
                if index[w] == usize::MAX {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    calls.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            calls.pop();
            if let Some(&(parent, _)) = calls.last() {
                low[parent] = low[parent].min(low[v]);
            }
            if low[v] == index[v] {
                let mut component = Vec::new();
                loop {
                    let w = stack.pop().expect("v is on the stack");
                    on_stack[w] = false;
                    component.push(w);
                    if w == v {
                        break;
                    }
                }
                components.push(component);
            }
        }
    }
    components
}

#[cfg(test)]
mod tests {
    use super::tarjan;

    #[test]
    fn finds_components() {
        // 0 → 1 → 2 → 0, 2 → 3, 3 → 3, 4 alone.
        let edges = vec![vec![1], vec![2], vec![0, 3], vec![3], vec![]];
        let mut found: Vec<Vec<usize>> = tarjan(&edges)
            .into_iter()
            .map(|mut c| {
                c.sort();
                c
            })
            .collect();
        found.sort();
        assert_eq!(found, vec![vec![0, 1, 2], vec![3], vec![4]]);
    }
}
