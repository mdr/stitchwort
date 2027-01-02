//! The code navigation index as JSON (docs/proposals/code-navigation.md),
//! for the command line and the playground; and as data ([`Index`]), for
//! the language server.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Mutex};

use stitchwort_core::collections::HashMap;
use stitchwort_elab::{NavIndex, NavRef, NavTarget, method_part};
use stitchwort_syntax::{
    Counterexample, Diagnostic, FileId, GoalData, MissingCases, Severity, SourceMap, Span,
    SuggestedImport, Tok,
};

use stitchwort_syntax::ast::Import;
use stitchwort_syntax::docs::{Doc, DocLink};

use crate::driver::Session;
use crate::fixes::{Fix, fixes_of};

/// The version of the format.
pub const VERSION: u32 = 4;

/// Where the library's files are in the repository, relative to its root.
const STD_DIR: &str = "crates/elab/src/std/";

/// The text of an embedded library file, by its path under `std/`
/// (`core/Int.sw` is a file of the core), as a file's `std` marker names it.
///
/// (Looked up inside the elaborator's crate: the texts are constants, and a
/// constant used from another crate is copied into it, which in WebAssembly
/// doubles the library's size.)
pub use stitchwort_elab::{std_source, use_std_bundle};

/// `[startLine, startCharacter, endLine, endCharacter]`, from 0, characters
/// in UTF-16 code units, the end exclusive (as LSP counts).
pub type Range = [u32; 4];

/// The navigation index of a session as plain data, which can cross
/// threads: what [`index_json`] prints.
#[derive(Clone, Debug, Default)]
pub struct Index {
    pub files: Vec<IndexFile>,
    pub symbols: Vec<Symbol>,
    /// Sorted by file, then position.
    pub refs: Vec<Ref>,
    /// The function each operation (`a % b`) is a call of, as a reference
    /// whose range is the whole operation. Not among `refs`: nothing is
    /// written at that range that a rename or a search for uses could
    /// edit.
    pub operators: Vec<Ref>,
    /// The type of each expression of the program's files, if the session
    /// recorded them (`Elaborator::enable_expression_types`): file (of
    /// `files`), range, and the type as printed. The last is the type with
    /// an outermost `Not` written as `p → Void`, when it has one.
    pub exprs: Vec<(usize, Range, String, Option<String>)>,
    /// The comprehension sources of the program's files that aren't lists
    /// and were read through their type's `ToList` instance: file and range,
    /// and again with the parentheses around it.
    pub read_as_lists: Vec<(usize, Range)>,
    pub diagnostics: Vec<IndexDiagnostic>,
    /// With [`index_data_within`]'s `within`: the program's files outside
    /// it whose answers a reference in it adds to (a use of a generated
    /// declaration, such as a record's `ext`, makes it a symbol at its
    /// declaration), by path less the root. Empty without `within`.
    pub outside: Vec<String>,
}

/// A file of the index.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IndexFile {
    /// A program's file: its name, less the root. A library file: where it
    /// is in the repository.
    pub path: String,
    /// A library file's path under `std/` (`List/Toolkit.sw`; `core/Data.sw`
    /// is a file of the core).
    pub std: Option<String>,
}

#[derive(Clone, Debug)]
pub struct Symbol {
    /// Its name as the file writes it (`NavSymbol::written`), for hover.
    pub written: Option<String>,
    pub name: String,
    pub kind: &'static str,
    /// Into [`Index::files`].
    pub file: usize,
    /// Its name.
    pub range: Range,
    /// The whole declaration, for the program's declarations.
    pub full_range: Option<Range>,
    /// Whether its body didn't parse, so `full_range` stops at its header
    /// (SW-3199).
    pub body_error: bool,
    /// The symbol it is declared in, by index.
    pub container: Option<usize>,
    pub ty: Option<String>,
    /// A function's parameters with their names (the elaborator's
    /// `NavSymbol::signature`).
    pub signature: Option<String>,
    /// A function's name as the file writes it and its header as its declaration writes it
    /// (`NavSymbol::header`).
    pub header: Option<String>,
    /// Its type with an outermost `Not`, if it has one, written as
    /// `p → Void` (`NavSymbol::unfolded`), for hover.
    pub unfolded: Option<String>,
    /// Its doc, read from the comments above it (docs/proposals/documentation.md
    /// §4), with the first sentence of it and its marker (always `--|`).
    pub doc: Option<SymbolDoc>,
    /// A definition's generated equations, as hover shows them (markdown):
    /// the count and the first few; none if it has none made.
    pub equations: Option<String>,
}

/// A symbol's doc, as [`stitchwort_syntax::docs::Doc`] without the span.
#[derive(Clone, Debug)]
pub struct SymbolDoc {
    pub text: String,
    pub summary: String,
    pub marker: &'static str,
    /// Its links (documentation.md §7), in the order they are written;
    /// none for a doc of `--` lines.
    pub links: Vec<SymbolLink>,
}

/// A doc link, and what it names, found as `doc` finds it: without the
/// imports of the file (`check` warns by those).
#[derive(Clone, Debug)]
pub struct SymbolLink {
    /// The name written between the backticks.
    pub text: String,
    /// The full name of the declaration or namespace; `None` if the link
    /// names nothing.
    pub target: Option<String>,
}

#[derive(Clone, Debug)]
pub struct Ref {
    pub file: usize,
    pub range: Range,
    pub target: RefTarget,
    pub ty: Option<String>,
    /// Of a local variable: how many cases a split of it has
    /// (`NavRef::cases`).
    pub cases: Option<u32>,
    /// The type with an outermost `Not`, if it has one, written as
    /// `p → Void` (`NavRef::unfolded`), for hover.
    pub unfolded: Option<String>,
    /// For the head of a call that left defaulted parameters out: the
    /// defaults it used.
    pub defaults: Option<String>,
    /// What a rename of the target edits: the last component of the written
    /// name (`map` in `List.map`; `range` covers the whole name).
    pub name_range: Range,
    /// The text written here is not the target's name (a use of an import's
    /// alias, `import List (map as each)`, or an operator's symbol): a
    /// rename of the target must leave it.
    pub alias: bool,
    /// A punned record field, `{ name }`: this and another reference (the
    /// field, the variable) have one range. A rename edits one of them to
    /// `{ label = name }` or `{ name = who }`.
    pub pun: bool,
    /// A local variable's binding: see `NavRef::binding`.
    pub binding: bool,
}

#[derive(Clone, Debug)]
pub enum RefTarget {
    /// Into [`Index::symbols`].
    Symbol(usize),
    /// A local variable, by its binder.
    Binder {
        name: String,
        file: usize,
        range: Range,
    },
}

#[derive(Clone, Debug)]
pub struct IndexDiagnostic {
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    /// Where it is (its first label), if anywhere.
    pub at: Option<(usize, Range)>,
    /// Every label, the first included: file, range, message.
    pub labels: Vec<(usize, Range, String)>,
    pub notes: Vec<String>,
    /// A goal's hypotheses and target, each printed alone, and its lemma.
    pub goal: Option<GoalData>,
    /// The counterexample a note shows, as data.
    pub counterexample: Option<Counterexample>,
    /// Every case a `match` leaves out, as patterns.
    pub missing: Option<MissingCases>,
    /// The import that would bring in the unknown name.
    pub import: Option<SuggestedImport>,
    /// The name probably meant, for the diagnostic's span.
    pub replacement: Option<String>,
    /// The fixes the compiler knows, as edits of the diagnostic's own file
    /// ([`crate::fixes`]); only for the user's files.
    pub fixes: Vec<Fix>,
}

/// What was parsed from a library file's text, by file and text. The
/// library's files don't change while a process runs but are indexed at
/// every request (and at every comparison in the rewind tests), and
/// parsing their docs and imports is most of an index's cost.
type ParseCache<T> = Mutex<BTreeMap<(usize, u64), Arc<T>>>;

static DOCS: ParseCache<BTreeMap<u32, Doc>> = Mutex::new(BTreeMap::new());
static IMPORTS: ParseCache<Vec<Import>> = Mutex::new(BTreeMap::new());
static LINKS: ParseCache<Vec<DocLink>> = Mutex::new(BTreeMap::new());

/// `parse` of `text`, shared with earlier calls on the same text unless the
/// file is the user's (which is parsed afresh: it changes with every edit).
fn file_parse<T>(
    cache: &ParseCache<T>,
    file: FileId,
    text: &str,
    user: bool,
    parse: impl FnOnce() -> T,
) -> Arc<T> {
    if user {
        return Arc::new(parse());
    }
    let mut hasher = std::hash::DefaultHasher::new();
    text.hash(&mut hasher);
    let key = (file.index(), hasher.finish());
    if let Some(found) = cache.lock().unwrap().get(&key) {
        return found.clone();
    }
    let parsed = Arc::new(parse());
    cache.lock().unwrap().insert(key, parsed.clone());
    parsed
}

/// The index of everything `session` has loaded, with `enable_navigation`
/// on before it loaded. `errors` is whether checking found errors; `ok`
/// adds an `"ok"` member (the playground's). `root` is a prefix of the
/// source files' names to strip, so paths are relative to the project's
/// root (`""` for none).
/// `diagnostics` is everything checking reported.
pub fn index_json(
    session: &Session,
    errors: bool,
    ok: Option<bool>,
    root: &str,
    diagnostics: &[Diagnostic],
) -> String {
    let index = index_data(session, root, diagnostics);
    let mut symbols = String::new();
    for (i, symbol) in index.symbols.iter().enumerate() {
        if i > 0 {
            symbols.push(',');
        }
        let _ = write!(
            symbols,
            r#"{{"name":{},"kind":"{}","file":{},"range":{}"#,
            string(&symbol.name),
            symbol.kind,
            symbol.file,
            json_range(symbol.range),
        );
        if let Some(full) = symbol.full_range {
            let _ = write!(symbols, r#","fullRange":{}"#, json_range(full));
        }
        match symbol.container {
            Some(container) => {
                let _ = write!(symbols, r#","container":{container}"#);
            }
            None => symbols.push_str(r#","container":null"#),
        }
        if let Some(ty) = &symbol.ty {
            let _ = write!(symbols, r#","type":{}"#, string(ty));
        }
        if let Some(header) = &symbol.header {
            let _ = write!(symbols, r#","header":{}"#, string(header));
        }
        if let Some(doc) = &symbol.doc {
            let _ = write!(
                symbols,
                r#","doc":{},"summary":{},"docMarker":"{}","links":["#,
                string(&doc.text),
                string(&doc.summary),
                stitchwort_syntax::docs::DOC_MARKER
            );
            for (i, link) in doc.links.iter().enumerate() {
                if i > 0 {
                    symbols.push(',');
                }
                let target = link.target.as_deref().map_or("null".to_string(), string);
                let _ = write!(
                    symbols,
                    r#"{{"text":{},"target":{target}}}"#,
                    string(&link.text)
                );
            }
            symbols.push(']');
        }
        symbols.push('}');
    }

    let mut refs = String::new();
    for (i, r) in index.refs.iter().enumerate() {
        if i > 0 {
            refs.push(',');
        }
        let _ = write!(
            refs,
            r#"{{"file":{},"range":{}"#,
            r.file,
            json_range(r.range)
        );
        match &r.target {
            RefTarget::Symbol(s) => {
                let _ = write!(refs, r#","symbol":{s}"#);
            }
            RefTarget::Binder { name, file, range } => {
                let _ = write!(
                    refs,
                    r#","binder":{{"name":{},"file":{file},"range":{}}}"#,
                    string(name),
                    json_range(*range)
                );
            }
        }
        if let Some(ty) = &r.ty {
            let _ = write!(refs, r#","type":{}"#, string(ty));
        }
        refs.push('}');
    }

    let mut diags = String::new();
    for (i, d) in index.diagnostics.iter().enumerate() {
        if i > 0 {
            diags.push(',');
        }
        let severity = match d.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Goal => "goal",
            Severity::Hint => "hint",
        };
        let _ = write!(
            diags,
            r#"{{"severity":"{severity}","code":{},"message":{}"#,
            string(d.code),
            string(&d.message)
        );
        // The first label is where the diagnostic is; the others are
        // secondary and come in `labels` with it.
        if let Some((file, range)) = d.at {
            let _ = write!(diags, r#","file":{file},"range":{}"#, json_range(range));
        }
        diags.push_str(r#","labels":["#);
        for (j, (file, range, message)) in d.labels.iter().enumerate() {
            if j > 0 {
                diags.push(',');
            }
            let _ = write!(
                diags,
                r#"{{"file":{file},"range":{},"message":{}}}"#,
                json_range(*range),
                string(message)
            );
        }
        diags.push_str(r#"],"notes":["#);
        for (j, note) in d.notes.iter().enumerate() {
            if j > 0 {
                diags.push(',');
            }
            diags.push_str(&string(note));
        }
        diags.push(']');
        if let Some(goal) = &d.goal {
            diags.push_str(r#","goal":"#);
            goal_json(&mut diags, goal);
        }
        if let Some(found) = &d.counterexample {
            diags.push_str(r#","counterexample":"#);
            counterexample_json(&mut diags, found);
        }
        if let Some(missing) = &d.missing {
            diags.push_str(r#","missing":"#);
            missing_json(&mut diags, missing);
        }
        diags.push_str(r#","fixes":["#);
        for (j, fix) in d.fixes.iter().enumerate() {
            if j > 0 {
                diags.push(',');
            }
            fix_json(&mut diags, fix);
        }
        diags.push(']');
        diags.push('}');
    }

    let mut out = format!(r#"{{"version":{VERSION},"errors":{errors}"#);
    if let Some(ok) = ok {
        let _ = write!(out, r#","ok":{ok}"#);
    }
    out.push_str(r#","files":["#);
    for (i, file) in index.files.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        match &file.std {
            None => {
                let _ = write!(out, r#"{{"path":{}}}"#, string(&file.path));
            }
            Some(std) => {
                let _ = write!(
                    out,
                    r#"{{"path":{},"std":{}}}"#,
                    string(&file.path),
                    string(std)
                );
            }
        }
    }
    let _ = write!(
        out,
        r#"],"symbols":[{symbols}],"refs":[{refs}],"diagnostics":[{diags}]"#
    );
    // Only when the session recorded them: `[file, range, type]` each, with
    // the parentheses already put back (see `index_data_of`).
    if !index.exprs.is_empty() {
        out.push_str(r#","exprs":["#);
        for (i, (file, range, ty, _)) in index.exprs.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "[{file},{},{}]", json_range(*range), string(ty));
        }
        out.push(']');
    }
    out.push('}');
    out
}

/// What [`index_json`] prints, as data (less `errors` and `ok`).
pub fn index_data(session: &Session, root: &str, diagnostics: &[Diagnostic]) -> Index {
    index_data_of(session, root, diagnostics, true)
}

/// [`index_data`]; without `library`, leaving out the references in the
/// core's and the library's files (which a language server, whose library
/// never changes, needs only once).
pub fn index_data_of(
    session: &Session,
    root: &str,
    diagnostics: &[Diagnostic],
    library: bool,
) -> Index {
    index_data_within(session, root, diagnostics, library, None)
}

/// [`index_data_of`], with `within`, for the answers of the files it says
/// alone: the references, local variables and expressions only of those,
/// and of the other files' declarations only what those refer to (their
/// types, docs and equations), so that the cost follows the files wanted,
/// not the session (SW-1382). Every declaration is still there, as a
/// target.
pub fn index_data_within(
    session: &Session,
    root: &str,
    diagnostics: &[Diagnostic],
    library: bool,
    within: Option<&dyn Fn(FileId) -> bool>,
) -> Index {
    let std_files = session.elab.std_file_count();
    let user = |file: FileId| file.index() >= std_files;
    let sources = &session.sources;
    let in_within = |file: FileId| within.is_none_or(|within| within(file));
    let wanted = |file: FileId| (library || user(file)) && in_within(file);
    let began = stitchwort_core::budget::Instant::now();
    let index = index_of_files(session, &wanted, &wanted, within.map(|_| &in_within as _));
    crate::live::phases::add("answers: navigation index", began.elapsed());
    // The declarations whose details are worked out: with `within`, those
    // of its files and those their references name.
    let mut needed: Vec<bool> = (index.symbols.iter())
        .map(|s| in_within(s.span.file))
        .collect();
    let mut outside: BTreeSet<String> = BTreeSet::new();
    for r in index.refs.iter().chain(&index.operators) {
        if let NavTarget::Symbol(s) = r.target {
            needed[s] = true;
            let symbol = &index.symbols[s];
            if symbol.range.is_none() && user(symbol.span.file) && !in_within(symbol.span.file) {
                let name = &sources.get(symbol.span.file).name;
                outside.insert(name.strip_prefix(root).unwrap_or(name).to_string());
            }
        }
    }
    let mut lines = Lines::default();
    // A file of the index: a source file, or for the core, one of the files
    // it is made of (the second member; 0 for any other file).
    let mut files: Vec<(FileId, usize)> = Vec::new();
    let mut file_index: HashMap<(FileId, usize), usize> = HashMap::default();
    let mut file_of = |span: Span, files: &mut Vec<(FileId, usize)>| {
        let key = (span.file, core_part(sources, span).map_or(0, |(i, _)| i));
        *file_index.entry(key).or_insert_with(|| {
            files.push(key);
            files.len() - 1
        })
    };
    let mut parens: HashMap<FileId, Parens> = HashMap::default();
    // Each file's docs, read once from the text the session checked.
    let mut docs: HashMap<FileId, Arc<BTreeMap<u32, Doc>>> = HashMap::default();
    // Each file's namespace, which a doc link in it may name things in: a
    // library file's by its first top-level declaration, a program's by its
    // `namespace` line, or without one, by what its declarations are all under
    // (the first may be `Pt.sum`).
    let mut namespaces: HashMap<FileId, String> = HashMap::default();
    // Each file's `import` lines, which a doc link in it may use (SW-1045).
    let mut imports: HashMap<FileId, Arc<Vec<Import>>> = HashMap::default();
    for symbol in &index.symbols {
        if symbol.container.is_none()
            && symbol.kind != "test"
            && let Some((namespace, _)) = symbol.name.rsplit_once('.')
        {
            let known = namespaces
                .entry(symbol.span.file)
                .or_insert_with(|| namespace.to_string());
            if user(symbol.span.file) && namespace.len() < known.len() {
                *known = namespace.to_string();
            }
        }
    }
    for (&file, namespace) in &mut namespaces {
        if user(file) && in_within(file) {
            let text = &sources.get(file).text;
            let stack = session.elab.options.limits.stack;
            let line = stitchwort_syntax::docs::file_doc_namespace(file, text, None, stack);
            if let Some(written) = line {
                *namespace = written;
            }
        }
    }
    // The equations generated so far, by definition (function-equations §3.4).
    let generated = crate::doc::generated_equations(&session.elab.ev());
    // And the time bounds proved about it (`f.time ∈ O(…)`), a line each.
    let bounds = crate::cost_bounds::time_bounds(&session.elab);
    let equations_text = |name: &str| -> Option<String> {
        let equations = generated.get(name).and_then(|ids| {
            Some(crate::doc::equations_hover(
                &session.elab.ev(),
                &session
                    .elab
                    .eq_decider(session.elab.ev().def(ids.first()?.1).span()),
                ids,
            ))
        });
        let bounds = bounds.get(name).map(|lines| lines.join("\n\n"));
        match (equations, bounds) {
            (Some(e), Some(b)) => Some(format!("{b}\n\n{e}")),
            (e, b) => b.or(e),
        }
    };
    let mut symbols = Vec::with_capacity(index.symbols.len());
    for (i, symbol) in index.symbols.iter().enumerate() {
        let file = file_of(symbol.span, &mut files);
        let at = range(&mut lines, sources, symbol.span, last_component(symbol));
        if !needed[i] {
            symbols.push(Symbol {
                name: symbol.name.clone(),
                kind: symbol.kind,
                file,
                range: at,
                full_range: None,
                body_error: symbol.body_error,
                container: symbol.container,
                written: None,
                ty: None,
                signature: None,
                header: None,
                unfolded: None,
                doc: None,
                equations: None,
            });
            continue;
        }
        // The declaration's end can be a `)` the parser dropped, as an
        // expression's can.
        let full_range = symbol.range.map(|full| {
            let full = if user(full.file) {
                parens
                    .entry(full.file)
                    .or_insert_with(|| Parens::of(full.file, &sources.get(full.file).text))
                    .around(full, false)
            } else {
                full
            };
            range(&mut lines, sources, full, None)
        });
        let doc = docs
            .entry(symbol.span.file)
            .or_insert_with(|| {
                let text = &sources.get(symbol.span.file).text;
                file_parse(
                    &DOCS,
                    symbol.span.file,
                    text,
                    user(symbol.span.file),
                    || {
                        stitchwort_syntax::docs::docs(
                            symbol.span.file,
                            text,
                            session.elab.options.limits.stack,
                        )
                    },
                )
            })
            .get(&symbol.span.start)
            .map(|doc| SymbolDoc {
                text: doc.text.clone(),
                summary: doc.summary.clone(),
                marker: stitchwort_syntax::docs::DOC_MARKER,
                links: doc
                    .links
                    .iter()
                    .map(|link| SymbolLink {
                        text: link.name.clone(),
                        target: session.elab.doc_link_target(
                            &link.name,
                            namespaces.get(&symbol.span.file).map(String::as_str),
                            imports.entry(symbol.span.file).or_insert_with(|| {
                                let text = &sources.get(symbol.span.file).text;
                                file_parse(
                                    &IMPORTS,
                                    symbol.span.file,
                                    text,
                                    user(symbol.span.file),
                                    || {
                                        stitchwort_syntax::docs::file_imports(
                                            symbol.span.file,
                                            text,
                                            session.elab.options.limits.stack,
                                        )
                                    },
                                )
                            }),
                        ),
                    })
                    .collect(),
            });
        symbols.push(Symbol {
            written: symbol.written.clone(),
            name: symbol.name.clone(),
            kind: symbol.kind,
            file,
            range: at,
            full_range,
            body_error: symbol.body_error,
            container: symbol.container,
            ty: symbol.ty.clone(),
            signature: symbol.signature.clone(),
            header: symbol.header.clone(),
            unfolded: symbol.unfolded.clone(),
            doc,
            equations: equations_text(&symbol.name),
        });
    }
    // Sorted by the file's place in `files` (which is not the order of the
    // source map: the project's files are first), then by position.
    let mut ordered: Vec<(usize, &stitchwort_elab::NavRef, bool)> = Vec::new();
    for (list, operation) in [(&index.refs, false), (&index.operators, true)] {
        for r in list {
            ordered.push((file_of(r.span, &mut files), r, operation));
        }
    }
    ordered.sort_by_key(|(file, r, _)| (*file, r.span.start, r.span.end));
    let mut refs = Vec::with_capacity(ordered.len());
    let mut operators = Vec::new();
    for (file, r, operation) in ordered {
        let at = range(&mut lines, sources, r.span, r.dot.as_deref());
        let target = match &r.target {
            NavTarget::Symbol(s) => RefTarget::Symbol(*s),
            NavTarget::Binder { name, span } => {
                let file = file_of(*span, &mut files);
                RefTarget::Binder {
                    name: name.clone(),
                    file,
                    range: range(&mut lines, sources, *span, method_part(name).as_deref()),
                }
            }
        };
        let (name_range, alias) = match &r.target {
            NavTarget::Symbol(s) => {
                let target = &index.symbols[*s].name;
                written_name(&mut lines, sources, r.span, at, target)
            }
            NavTarget::Binder { .. } => (at, false),
        };
        let found = Ref {
            file,
            range: at,
            target,
            ty: r.ty.clone(),
            cases: r.cases,
            unfolded: r.unfolded.clone(),
            defaults: r.defaults.clone(),
            name_range,
            alias,
            pun: r.pun,
            binding: r.binding,
        };
        if operation {
            operators.push(found);
        } else {
            refs.push(found);
        }
    }
    // A link in a doc is a reference to the declaration it names. Every link
    // of a file is, whatever its comment is above: each is checked
    // (`W-DOC-LINK`), so a rename must find each.
    let by_name: HashMap<&str, usize> = symbols
        .iter()
        .enumerate()
        .rev()
        .map(|(i, s): (usize, &Symbol)| (s.name.as_str(), i))
        .collect();
    let mut linked = false;
    let mut read: stitchwort_core::collections::HashSet<FileId> = Default::default();
    for symbol in &index.symbols {
        let source = symbol.span.file;
        if !wanted(source) || !read.insert(source) {
            continue;
        }
        let text = &sources.get(source).text;
        let links = file_parse(&LINKS, source, text, user(source), || {
            stitchwort_syntax::docs::links(source, text)
        });
        if links.is_empty() {
            continue;
        }
        let imports = imports.entry(source).or_insert_with(|| {
            let stack = session.elab.options.limits.stack;
            file_parse(&IMPORTS, source, text, user(source), || {
                stitchwort_syntax::docs::file_imports(source, text, stack)
            })
        });
        let namespace = namespaces.get(&source).map(String::as_str);
        for link in links.iter() {
            let Some(target) = (session.elab).doc_link_target(&link.name, namespace, imports)
            else {
                continue;
            };
            // What no symbol is, as a generated equation (`f.eq1`) or a local
            // definition (`f.go`), is written after the name of one that is.
            let (mut target, mut written) = (target.as_str(), link.name.as_str());
            let mut found: Vec<(RefTarget, Option<String>, &str, &str)> = Vec::new();
            loop {
                if let Some(&s) = by_name.get(target) {
                    let ty = symbols[s].ty.clone();
                    found.push((RefTarget::Symbol(s), ty, target, written));
                    break;
                }
                if let Some((name, binder)) = local_definition(session, &index.refs, target) {
                    let file = file_of(binder, &mut files);
                    let range = range(&mut lines, sources, binder, method_part(&name).as_deref());
                    let target_of = RefTarget::Binder { name, file, range };
                    found.push((target_of, None, target, written));
                }
                match (target.rsplit_once('.'), written.rsplit_once('.')) {
                    (Some((owner, _)), Some((before, _))) => (target, written) = (owner, before),
                    _ => break,
                }
            }
            for (target, ty, full, written) in found {
                let tail = written.rsplit('.').next().unwrap_or(written);
                let last = full.rsplit('.').next().unwrap_or(full);
                // Inside the brackets and backticks.
                let start = link.span.start + 2;
                let end = start + written.len() as u32;
                let name = Span::new(source, end - tail.len() as u32, end);
                let file = file_of(link.span, &mut files);
                linked = true;
                refs.push(Ref {
                    file,
                    range: range(&mut lines, sources, Span::new(source, start, end), None),
                    unfolded: match target {
                        RefTarget::Symbol(s) => symbols[s].unfolded.clone(),
                        RefTarget::Binder { .. } => None,
                    },
                    target,
                    ty,
                    cases: None,
                    defaults: None,
                    name_range: range(&mut lines, sources, name, None),
                    alias: last != tail,
                    pun: false,
                    binding: false,
                });
            }
        }
    }
    if linked {
        refs.sort_by_key(|r| (r.file, r.range));
    }
    let mut exprs = Vec::new();
    for (span, ty, unfolded) in &index.exprs {
        if user(span.file) {
            let file = file_of(*span, &mut files);
            let parens = parens
                .entry(span.file)
                .or_insert_with(|| Parens::of(span.file, &sources.get(span.file).text));
            // The expression, and again with the parentheses around it.
            let inner = parens.around(*span, false);
            let outer = parens.around(*span, true);
            exprs.push((
                file,
                range(&mut lines, sources, inner, None),
                ty.clone(),
                unfolded.clone(),
            ));
            if outer != inner {
                exprs.push((
                    file,
                    range(&mut lines, sources, outer, None),
                    ty.clone(),
                    unfolded.clone(),
                ));
            }
        }
    }
    let mut read_as_lists = Vec::new();
    for span in &index.read_as_lists {
        if user(span.file) {
            let file = file_of(*span, &mut files);
            let parens = parens
                .entry(span.file)
                .or_insert_with(|| Parens::of(span.file, &sources.get(span.file).text));
            let inner = parens.around(*span, false);
            let outer = parens.around(*span, true);
            read_as_lists.push((file, range(&mut lines, sources, inner, None)));
            if outer != inner {
                read_as_lists.push((file, range(&mut lines, sources, outer, None)));
            }
        }
    }
    // Each `${…}`: the parser builds it from pieces that don't cover it.
    let mut with_text: Vec<FileId> = Vec::new();
    for (span, _, _) in &index.exprs {
        if user(span.file) && !with_text.contains(&span.file) {
            with_text.push(span.file);
        }
    }
    for f in with_text {
        let in_file: Vec<(Span, &String)> = index
            .exprs
            .iter()
            .filter(|(span, _, _)| span.file == f)
            .map(|(span, ty, _)| (*span, ty))
            .collect();
        for (span, ty) in parens[&f].interpolations(f, &in_file) {
            let file = file_of(span, &mut files);
            exprs.push((file, range(&mut lines, sources, span, None), ty, None));
        }
    }
    let mut diags = Vec::with_capacity(diagnostics.len());
    for d in diagnostics {
        let d = &*crate::nested_arm::explained(sources, d);
        let at = d.labels.first().map(|first| {
            let file = file_of(first.span, &mut files);
            (file, range(&mut lines, sources, first.span, None))
        });
        let mut labels = Vec::with_capacity(d.labels.len());
        for label in &d.labels {
            let file = file_of(label.span, &mut files);
            labels.push((
                file,
                range(&mut lines, sources, label.span, None),
                label.message.clone(),
            ));
        }
        let fixes = match d.labels.first() {
            // "Allow `lint` on …" is the editor's alone.
            Some(first) if user(first.span.file) => fixes_of(sources, d)
                .into_iter()
                .filter(|f| f.kind != crate::fixes::FixKind::Allow)
                .collect(),
            _ => Vec::new(),
        };
        // Readers tell goals by this severity; `check: open-goals: warn`
        // softens the report's goals to warnings, but the index keeps them.
        let severity = if d.code == "GOAL" {
            Severity::Goal
        } else {
            d.severity
        };
        diags.push(IndexDiagnostic {
            severity,
            code: d.code,
            message: d.message.clone(),
            at,
            labels,
            notes: d.notes.clone(),
            goal: d.goal_data().cloned(),
            counterexample: d.counterexample_data().cloned(),
            missing: d.missing_data().cloned(),
            import: d.import_data().cloned(),
            replacement: (d.replacement_data().map(str::to_string))
                .or_else(|| stitchwort_elab::lint::fix_data(d)),
            fixes,
        });
    }

    let files = files
        .iter()
        .map(|(file, part)| {
            let name = &sources.get(*file).name;
            if user(*file) {
                IndexFile {
                    path: name.strip_prefix(root).unwrap_or(name).to_string(),
                    std: None,
                }
            } else {
                let std = match name.strip_prefix("std/") {
                    Some(std) => std,
                    None => stitchwort_elab::core_layout()
                        .get(*part)
                        .map_or("core", |(p, _)| p),
                };
                IndexFile {
                    path: format!("{STD_DIR}{std}"),
                    std: Some(std.to_string()),
                }
            }
        })
        .collect();
    Index {
        files,
        symbols,
        refs,
        operators,
        exprs,
        read_as_lists,
        diagnostics: diags,
        outside: outside.into_iter().collect(),
    }
}

/// The parentheses of a file, matched, to put back around an expression:
/// the parser drops them, so the span of `(a).f x` starts at `a` and the
/// span of `f (x + 1)` ends at `1`.
struct Parens {
    /// Every token's span, as (start, end), in order.
    spans: Vec<(u32, u32)>,
    /// For each `(` or `)` token, the index of its partner.
    partner: HashMap<usize, usize>,
    /// Each `${…}` of a text literal: the offsets of its `$` and of the end
    /// of its `}`.
    interpolations: Vec<(u32, u32)>,
}

impl Parens {
    fn of(file: FileId, text: &str) -> Parens {
        let mut spans = Vec::new();
        let mut partner = HashMap::default();
        let mut open = Vec::new();
        let mut interpolations = Vec::new();
        // The `${`s not yet closed (texts nest in `${…}`).
        let mut dollars: Vec<u32> = Vec::new();
        for (i, token) in stitchwort_syntax::lex_recovering(file, text)
            .tokens
            .iter()
            .enumerate()
        {
            spans.push((token.span.start, token.span.end));
            match &token.tok {
                Tok::LParen => open.push(i),
                Tok::RParen => {
                    if let Some(o) = open.pop() {
                        partner.insert(o, i);
                        partner.insert(i, o);
                    }
                }
                Tok::InterpOpen => dollars.push(token.span.start),
                Tok::InterpClose => {
                    if let Some(dollar) = dollars.pop() {
                        interpolations.push((dollar, token.span.end));
                    }
                }
                _ => {}
            }
        }
        Parens {
            spans,
            partner,
            interpolations,
        }
    }

    /// More expressions, given those of the file as (span, type): each
    /// `${e}` (a `Std.Show.toText e`, which the parser spans to the end of
    /// `e`).
    fn interpolations(&self, file: FileId, exprs: &[(Span, &String)]) -> Vec<(Span, String)> {
        // The widest expression starting at `start` and ending by `end`.
        let widest = |start: u32, end: u32| {
            exprs
                .iter()
                .filter(|(s, _)| s.start == start && s.end <= end)
                .max_by_key(|(s, _)| s.end)
        };
        let mut out = Vec::new();
        for &(dollar, close) in &self.interpolations {
            if let Some((_, ty)) = widest(dollar, close) {
                out.push((Span::new(file, dollar, close), (*ty).clone()));
            }
        }
        out
    }

    /// `span`, widened over each `(` before it whose `)` is inside it, and
    /// each `)` after it whose `(` is inside it; with `wrap`, also over a
    /// pair around the whole of it.
    fn around(&self, span: Span, wrap: bool) -> Span {
        let (mut start, mut end) = (span.start, span.end);
        loop {
            // The last token ending by `start`, and the first starting at
            // or after `end`.
            let before = self
                .spans
                .partition_point(|&(_, e)| e <= start)
                .checked_sub(1);
            let after = self.spans.partition_point(|&(s, _)| s < end);
            let after = (after < self.spans.len()).then_some(after);
            if let Some(b) = before
                && let Some(&c) = self.partner.get(&b)
                && c > b
                && ((wrap && Some(c) == after) || self.spans[c].1 <= end)
            {
                start = self.spans[b].0;
                if wrap && Some(c) == after {
                    end = self.spans[c].1;
                }
            } else if let Some(a) = after
                && let Some(&o) = self.partner.get(&a)
                && o < a
                && ((wrap && Some(o) == before) || self.spans[o].0 >= start)
            {
                end = self.spans[a].1;
                if wrap && Some(o) == before {
                    start = self.spans[o].0;
                }
            } else {
                return Span::new(span.file, start, end);
            }
        }
    }
}

/// A fix: `title`, `applicability` (`certain` or `check`) and `edits`, each
/// a `range` of the diagnostic's file and the `replacement` for it.
fn fix_json(out: &mut String, fix: &Fix) {
    let _ = write!(
        out,
        r#"{{"title":{},"applicability":"{}","edits":["#,
        string(&fix.title),
        fix.applicability.name()
    );
    for (i, edit) in fix.edits.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            r#"{{"range":{},"replacement":{}}}"#,
            json_range(edit.range),
            string(&edit.new_text)
        );
    }
    out.push_str("]}");
}

fn json_range([l1, c1, l2, c2]: Range) -> String {
    format!("[{l1},{c1},{l2},{c2}]")
}

/// The start of each line of each file, found when first needed.
#[derive(Default)]
struct Lines(HashMap<FileId, Vec<usize>>, Option<Found>);

/// The last position worked out: the next one is usually later on the same
/// line, and counts columns from here, not from the line's start (a
/// 100,000-element list literal on one line would otherwise be quadratic).
#[derive(Clone, Copy)]
struct Found {
    file: FileId,
    line: usize,
    offset: usize,
    column: usize,
}

impl Lines {
    /// `(line, UTF-16 column)`, both from 0, of `offset` in `file`.
    fn position(&mut self, sources: &SourceMap, file: FileId, offset: usize) -> (usize, usize) {
        let text = &sources.get(file).text;
        let starts = self.0.entry(file).or_insert_with(|| {
            std::iter::once(0)
                .chain(text.match_indices('\n').map(|(i, _)| i + 1))
                .collect()
        });
        let line = starts.partition_point(|&s| s <= offset) - 1;
        let offset = offset.min(text.len());
        let (from, before) = match self.1 {
            Some(f) if f.file == file && f.line == line && f.offset <= offset => {
                (f.offset, f.column)
            }
            _ => (starts[line], 0),
        };
        let column = before + text[from..offset].encode_utf16().count();
        self.1 = Some(Found {
            file,
            line,
            offset,
            column,
        });
        (line, column)
    }
}

/// The component of a symbol's name that its span covers alone: the last, in
/// `def List.length`. (A test's name is its description.)
fn last_component(symbol: &stitchwort_elab::NavSymbol) -> Option<&str> {
    (symbol.kind != "test").then(|| symbol.name.rsplit('.').next().unwrap_or_default())
}

/// The local definition whose full name is `key` (`f.go`): its name where it is
/// bound, and where that is, as the references to it say.
fn local_definition(session: &Session, refs: &[NavRef], key: &str) -> Option<(String, Span)> {
    let whole = session.elab.local_definition_span(key)?;
    let last = key.rsplit('.').next().unwrap_or(key);
    let bound = refs.iter().filter_map(|r| match &r.target {
        NavTarget::Binder { name, span } => Some((name, *span)),
        NavTarget::Symbol(_) => None,
    });
    bound
        .filter(|(name, at)| {
            name.rsplit('.').next() == Some(last)
                && at.file == whole.file
                && whole.start <= at.start
                && at.end <= whole.end
        })
        .min_by_key(|(_, at)| at.start)
        .map(|(name, at)| (name.clone(), at))
}

/// The range of the last component of the name written at `span` (`range`
/// is its range), and whether that component isn't `target`'s name.
fn written_name(
    lines: &mut Lines,
    sources: &SourceMap,
    span: Span,
    full: Range,
    target: &str,
) -> (Range, bool) {
    let text = &sources.get(span.file).text;
    let Some(written) = text.get(span.start as usize..span.end as usize) else {
        return (full, false);
    };
    let tail = written.rsplit('.').next().unwrap_or(written);
    let last = target.rsplit('.').next().unwrap_or(target);
    let alias = last.trim_start_matches('%') != tail;
    if tail.len() == written.len() {
        return (full, alias);
    }
    let start = span.end - tail.len() as u32;
    let name = range(lines, sources, Span::new(span.file, start, span.end), None);
    (name, alias)
}

/// With `last`, the span covers a dotted name whose last component is
/// `last`: only that.
fn range(lines: &mut Lines, sources: &SourceMap, span: Span, last: Option<&str>) -> Range {
    let text = &sources.get(span.file).text;
    let (mut start, end) = (span.start as usize, span.end as usize);
    if let Some(last) = last
        && let Some(written) = text.get(start..end)
        && written.len() > last.len()
        && written.ends_with(last)
    {
        start = end - last.len();
    }
    let (mut l1, c1) = lines.position(sources, span.file, start);
    let (mut l2, c2) = lines.position(sources, span.file, end);
    // In a file of the core, lines count from that file's start (each file
    // of the core starts at a line start).
    if let Some((_, base)) = core_part(sources, span) {
        let (before, _) = lines.position(sources, span.file, base);
        l1 -= before;
        l2 -= before;
    }
    [l1 as u32, c1 as u32, l2 as u32, c2 as u32]
}

/// If `span` is in the core's text, the core file it is in, and where that
/// file starts in the core: the core is one source file here, and the index
/// shows it as the files it is made of.
fn core_part(sources: &SourceMap, span: Span) -> Option<(usize, usize)> {
    let file = sources.get(span.file);
    if file.name != "<prelude>" || file.text.len() != stitchwort_elab::prelude().len() {
        return None;
    }
    let (_, start, part) = stitchwort_elab::core_file_at(span.start as usize);
    Some((part, start))
}

/// What the index holds for the files of `session` that are the program's
/// (not the core's or the library's).
pub fn index_of(session: &Session) -> NavIndex {
    index_of_files(session, &|_| true, &|_| true, None)
}

/// The places in `file` that name a local variable.
pub(crate) fn locals_of(session: &Session, file: FileId) -> Vec<crate::at::LocalUse> {
    let here = |f: FileId| f == file;
    let index = index_of_files(session, &here, &here, Some(&here));
    (index.refs.into_iter())
        .filter_map(|r| match r.target {
            NavTarget::Binder { span, .. } if span.file == file => Some(crate::at::LocalUse {
                binder: span.range(),
                at: r.span.range(),
                pun: r.pun,
            }),
            _ => None,
        })
        .collect()
}

/// The operators whose span is a reference to the declaration they stand
/// for, in both spellings: `let x <- e`'s arrow is the `flatMap` or `map`
/// it calls.
const LOGIC_OPERATORS: &[&str] = &["∈", "∉", "<->", "↔", "∃", "<-", "←"];

/// [`index_of`], with only the references in the files `wanted` says.
fn index_of_files(
    session: &Session,
    wanted: &dyn Fn(FileId) -> bool,
    files_in: &dyn Fn(FileId) -> bool,
    only: Option<&dyn Fn(FileId) -> bool>,
) -> NavIndex {
    let sources = &session.sources;
    // Derived code is elaborated with the spans of the declaration it comes
    // from: only what's written as a name is a reference, or an operator
    // that stands for a declaration (`x ∈ xs` for `List.Mem`, `p <-> q` for
    // `Iff`, D1201-D1203).
    let written = |span: Span, last: Option<&str>| {
        wanted(span.file)
            && sources
                .get(span.file)
                .text
                .get(span.range())
                .is_some_and(|t| {
                    let t = last.map_or(t, |l| t.strip_suffix(l).map_or(t, |_| l));
                    LOGIC_OPERATORS.contains(&t)
                        || (!t.is_empty()
                            && t.chars().all(|c| {
                                c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '!' | '?')
                            }))
                })
    };
    session
        .elab
        .navigation_index_within(&written, files_in, only)
}

/// `text` as a JSON string.
/// A goal's `goal` member: `{"hypotheses":[{"name","type","typeComputed"?,"value"?}],
/// "facts"?:["m ≠ 5"], "target","targetComputed"?,"lemma"?}`, each part as the goal's label prints it.
fn goal_json(out: &mut String, goal: &GoalData) {
    out.push_str(r#"{"hypotheses":["#);
    for (i, h) in goal.hypotheses.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            r#"{{"name":{},"type":{}"#,
            string(&h.name),
            string(&h.ty)
        );
        if let Some(computed) = &h.computed {
            let _ = write!(out, r#","typeComputed":{}"#, string(computed));
        }
        if let Some(value) = &h.value {
            let _ = write!(out, r#","value":{}"#, string(value));
        }
        out.push('}');
    }
    out.push(']');
    // Only a goal with facts has the member.
    if !goal.facts.is_empty() {
        out.push_str(r#","facts":["#);
        for (i, fact) in goal.facts.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&string(fact));
        }
        out.push(']');
    }
    // The goal as written; what it computes to only when it prints
    // differently (D3522).
    let _ = write!(out, r#","target":{}"#, string(goal.shown()));
    if let Some(computed) = goal.computed() {
        let _ = write!(out, r#","targetComputed":{}"#, string(computed));
    }
    if let Some(lemma) = &goal.lemma {
        let _ = write!(out, r#","lemma":{}"#, string(lemma));
    }
    out.push('}');
}

/// A diagnostic's `missing` member: `{"patterns":["Square _","Tri _ _"],
/// "more":0}`: the cases no arm of a `match` matches, each as the patterns of
/// an arm that would cover it (a row, comma-separated, for several
/// scrutinees), the first 20 and how many more there are.
fn missing_json(out: &mut String, missing: &MissingCases) {
    out.push_str(r#"{"patterns":["#);
    for (i, pattern) in missing.shown().iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&string(pattern));
    }
    let _ = write!(out, r#"],"more":{}}}"#, missing.more());
}

/// A diagnostic's `counterexample` member: `{"verdict":"false",
/// "types":[{"name","type"}],"bindings":[{"name","value"}]}`.
fn counterexample_json(out: &mut String, found: &Counterexample) {
    let _ = write!(out, r#"{{"verdict":{},"types":["#, string(found.verdict));
    for (i, (name, ty)) in found.types.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, r#"{{"name":{},"type":{}}}"#, string(name), string(ty));
    }
    out.push_str(r#"],"bindings":["#);
    for (i, (name, value)) in found.bindings.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            r#"{{"name":{},"value":{}}}"#,
            string(name),
            string(value)
        );
    }
    out.push_str("]}");
}

pub fn string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
