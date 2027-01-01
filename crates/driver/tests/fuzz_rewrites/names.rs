//! Every name of a program, known and renamed (SW-2631,
//! docs/proposals/refactoring.md §3.3).
//!
//! **Known** ([`every_written_name_is_known`]): each name written in an
//! accepted program is in the index of names, as a declaration, a variable or a
//! use of one. One that isn't is missed by rename, hover and go to definition.
//! Left out are what names nothing that a program declares ([`Unnamed`]).
//!
//! **Renamed** ([`a_renamed_program_is_the_same_program`]): a declaration or
//! a variable is renamed by what `stitchwort rename` and the editor use
//! ([`LiveProject::rename_plan`]), at every [`Kind`] in turn. The program must
//! be accepted, with no new warning and each declaration's content hash as it
//! was, the hashed names (a type's, its constructors', its fields') put
//! back, which allows a derived `Show` the new names it prints; its tests must
//! end as they did; and renamed back, its text is the same.
//!
//! Both read the accepted examples and the projects of `examples/projects`.
//! Each program has a session of its own, which loads the library files it
//! uses. `task fuzz:names` takes the settings of `task fuzz:rewrites`: `KIND`
//! is a [`Kind`]'s name, and `CASES` how many renames and, apart from them, how
//! many programs to read the names of.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::{Duration, Instant};

use stitchwort_core::budget::Budget;
use stitchwort_driver::driver::{Cache, Session, par_map_with_at_most};
use stitchwort_driver::live::{
    Answers, LiveProject, LiveRef, Loc, Place, Progress, Promise, TrialOutcome,
};
use stitchwort_driver::rename::{Caveat, RenamePlan, Target};
use stitchwort_syntax::tree::{Element, Node, NodeKind};
use stitchwort_syntax::{SourceMap, Tok, Token, parse_module_and_tree};

use crate::{
    DEFAULT_LIMIT, DEFAULT_SEED, MEMORY, Rng, STACK, TRIES, WORKERS, ended, heap_cap, number,
    setting,
};

const DEFAULT_RENAMES: u64 = 17;
const DEFAULT_READ: usize = 12;

/// What is renamed. Those of one declaration kind come in turn, however many
/// of each the programs have.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Def,
    Theorem,
    Instance,
    Type,
    /// `type Row = List Nat`.
    Synonym,
    Rules,
    Ability,
    Interface,
    Constructor,
    Field,
    Operation,
    /// A parameter that some call or pattern names.
    Named,
    TypeVariable,
    RowVariable,
    Variable,
    /// A variable or a hypothesis of a theorem.
    OfTheorem,
    Namespace,
}

impl Kind {
    const ALL: [(Kind, &'static str); 17] = [
        (Kind::Def, "def"),
        (Kind::Theorem, "theorem"),
        (Kind::Instance, "instance"),
        (Kind::Type, "type"),
        (Kind::Synonym, "synonym"),
        (Kind::Rules, "rules"),
        (Kind::Ability, "ability"),
        (Kind::Interface, "interface"),
        (Kind::Constructor, "constructor"),
        (Kind::Field, "field"),
        (Kind::Operation, "operation"),
        (Kind::Named, "named"),
        (Kind::TypeVariable, "type-variable"),
        (Kind::RowVariable, "row-variable"),
        (Kind::Variable, "variable"),
        (Kind::OfTheorem, "of-theorem"),
        (Kind::Namespace, "namespace"),
    ];

    /// Of a declaration, by the index's word for it. A test has no name to
    /// refer to it by.
    fn of(word: &str) -> Option<Kind> {
        Some(match word {
            "def" => Kind::Def,
            "theorem" => Kind::Theorem,
            "instance" => Kind::Instance,
            "data" | "record" => Kind::Type,
            "type" => Kind::Synonym,
            "rules" => Kind::Rules,
            "ability" => Kind::Ability,
            "interface" => Kind::Interface,
            "ctor" => Kind::Constructor,
            "field" => Kind::Field,
            "op" => Kind::Operation,
            _ => return None,
        })
    }
}

struct Source {
    name: String,
    config: Option<String>,
    files: BTreeMap<String, String>,
}

/// The `.sw` files under `folder`, by their path from `root`.
fn read_folder(root: &Path, folder: &Path, files: &mut BTreeMap<String, String>) {
    let mut entries: Vec<_> = (std::fs::read_dir(folder).unwrap())
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    // Depth: the folders of an example project.
    for path in entries {
        if path.is_dir() {
            read_folder(root, &path, files);
        } else if path.extension().is_some_and(|e| e == "sw") {
            let name = path.strip_prefix(root).unwrap().to_string_lossy();
            files.insert(name.into_owned(), std::fs::read_to_string(&path).unwrap());
        }
    }
}

/// The accepted examples, each as a project of one file, and the projects.
fn sources() -> Vec<Source> {
    let mut out: Vec<Source> = (crate::examples().into_iter())
        .map(|example| {
            // A project's file says its namespace, which a loose one needn't.
            let declares = (example.text.lines()).any(|l| l.starts_with("namespace "));
            let text = match declares {
                true => example.text,
                false => format!("namespace Loose\n\n{}", example.text),
            };
            Source {
                files: BTreeMap::from([(format!("src/{}", example.name), text)]),
                name: example.name,
                config: Some("sources: [src]\n".to_string()),
            }
        })
        .collect();
    let asked = setting("FILES").unwrap_or_default();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    if !asked.is_empty() && root.join(&asked).is_dir() {
        return out;
    }
    let mut projects: Vec<_> = (std::fs::read_dir(root.join("examples/projects/accept")).unwrap())
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    projects.sort();
    for folder in projects {
        let name = folder.file_name().unwrap().to_string_lossy().into_owned();
        if !name.contains(&asked) {
            continue;
        }
        let mut files = BTreeMap::new();
        read_folder(&folder, &folder, &mut files);
        out.push(Source {
            name,
            config: std::fs::read_to_string(folder.join("stitchwort.yaml")).ok(),
            files,
        });
    }
    out
}

/// A program checked and accepted.
struct Checked {
    live: LiveProject,
    answers: Answers,
}

/// Runs `check` under the time and the memory a check may take; `None` if it
/// was stopped.
fn within<T>(limit: Duration, check: impl FnOnce() -> T) -> Option<T> {
    heap_cap::start(MEMORY, Some(Instant::now() + limit));
    let out = check();
    let stopped = heap_cap::tripped() != heap_cap::Tripped::No;
    heap_cap::start(i64::MAX, None);
    (!stopped).then_some(out)
}

/// Or why not: the program isn't accepted alone, such as one that says
/// `include`. Under no limit, since it may check library files that no cache
/// has yet, and one that is stopped there would be stopped every time.
fn load(source: &Source) -> Result<Checked, String> {
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    let config = source.config.clone();
    let mut live =
        LiveProject::new_loading_on_demand(session, "names", config, source.files.clone());
    live.skip_library_answers();
    heap_cap::start(i64::MAX, None);
    while let Ok(Progress::Checked { .. }) = live.step() {}
    if let Some(fatal) = live.fatal().first() {
        return Err(format!("[{}] {}", fatal.code, fatal.message));
    }
    if let Some(error) = live.errors().first() {
        return Err(format!("[{}] {}", error.code, error.message));
    }
    if live.pending() {
        return Err("not checked to its end".to_string());
    }
    let answers = live.answers();
    Ok(Checked { live, answers })
}

fn program_file(place: &Place) -> Option<&str> {
    match place {
        Place::Program(path) => Some(path),
        Place::Library(_) => None,
    }
}

/// `[line, column]` of a byte of `text`, as the index counts them.
fn position(text: &str, at: usize) -> (u32, u32) {
    let before = &text[..at];
    let from = before.rfind('\n').map_or(0, |i| i + 1);
    let line = before.matches('\n').count() as u32;
    (line, before[from..].encode_utf16().count() as u32)
}

// ---- known ----------------------------------------------------------------

/// Words that the parser reads as its own in some place and the lexer gives
/// as names: a variable may be called so elsewhere.
const WORDS: &[&str] = &[
    // An equation's branches, `pick.eq.ifFalse.ifTrue`.
    "ifFalse",
    "ifTrue",
    "abstract",
    "as",
    "at",
    "auto",
    "byComputing",
    // `Ord.compare.cost`, and `h.read` and `T.x.update.y` below: the
    // compiler's words after a dot.
    "cost",
    "costs",
    "induct",
    "literals",
    "matches",
    "new",
    "read",
    "reify",
    "repeatedly",
    "return",
    "rules",
    "some",
    "tailrec",
    "update",
];

/// The parts of a declaration whose names a program doesn't declare.
fn unnamed(node: Node<'_>, tokens: &[Token], out: &mut BTreeSet<usize>) {
    let mut whole = || out.extend(node.token_range());
    match node.kind() {
        // Renamed by their text, not by references (`namespace_target`).
        NodeKind::Namespace | NodeKind::AttributeName => return whole(),
        _ => {}
    }
    let first = node.token_range().start;
    match node.kind() {
        // `inline`, `json.as`: the compiler's words, before any value.
        NodeKind::Attribute => {
            out.insert(first);
        }
        // `| eq2 x ih | eqStops _ =>`: which equations, by the names they
        // were made with.
        NodeKind::InductArm => {
            out.insert(first);
            let head = node.token_range();
            let head = head.take_while(|&i| tokens[i].tok != Tok::FatArrow);
            out.extend(head.filter(|&i| tokens[i].tok == Tok::Pipe).map(|i| i + 1));
        }
        // `| Some a, (Left a | Right a) =>`: an `a` that says again what an
        // earlier one is, in an alternative, is linked to neither.
        NodeKind::PatternOr => {
            let earlier: Vec<_> = (tokens[..first].iter().rev())
                .take_while(|t| t.tok != Tok::FatArrow)
                .filter(|t| matches!(t.tok, Tok::Lower(_)))
                .map(|t| &t.tok)
                .collect();
            out.extend((node.token_range()).filter(|&i| earlier.contains(&&tokens[i].tok)));
        }
        _ => {}
    }
    // Depth: the nesting the parser allows.
    for child in node.children() {
        if let Element::Node(child) = child {
            unnamed(child, tokens, out);
        }
    }
}

/// The names of the program's local methods, `def Shape.fits` inside another
/// definition. `shape.fits` finds one by the type of `shape`, which the walk
/// over the text that links local names doesn't know, and the lookup doesn't
/// keep where the method is defined: the use isn't linked.
fn local_methods(checked: &Checked) -> BTreeSet<&str> {
    (checked.answers.iter())
        .filter(|(place, _)| program_file(place).is_some())
        .flat_map(|(_, file)| &file.refs)
        .filter(|r| r.kind == "local" && r.name.contains('.'))
        .map(|r| last(&r.name))
        .collect()
}

/// What of the names in a tactic the index may miss.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tried {
    No,
    /// What comes after a dot.
    Methods,
    All,
}

/// The names written in the program that no reference and no declaration
/// covers, each with its place.
fn unknown(checked: &Checked) -> Vec<String> {
    let mut out = Vec::new();
    // Every declaration is in an outline, which is read from the text alone.
    let declared: BTreeSet<&str> = (checked.answers.values())
        .flat_map(|file| &file.outline)
        .map(|item| last(&item.name))
        .collect();
    let methods = local_methods(checked);
    for (place, file) in &checked.answers {
        let Some(path) = program_file(place) else {
            continue;
        };
        let Some(text) = checked.live.text(path) else {
            continue;
        };
        let id = SourceMap::new().add(path, text);
        let (_, _, tree) = parse_module_and_tree(id, text, STACK);
        let mut left_out = BTreeSet::new();
        for decl in tree.decls() {
            unnamed(decl, tree.tokens(), &mut left_out);
        }
        // Where each name is, exactly, and the whole of each qualified one.
        let exact: BTreeSet<_> = (file.refs.iter().map(|r| r.name_range))
            .chain(file.refs.iter().map(|r| r.range))
            .chain(file.outline.iter().map(|i| i.range))
            .collect();
        let wholes: Vec<_> = (file.refs.iter().map(|r| (r.range, &r.name)))
            .chain(file.outline.iter().map(|i| (i.range, &i.name)))
            .collect();
        let starts: BTreeSet<usize> = tree.decls().map(|d| d.token_range().start).collect();
        let after_dot = |i: usize| i > 0 && tree.tokens()[i - 1].tok == Tok::Dot;
        let (mut tried, mut then) = (Tried::No, false);
        let mut importing = false;
        for (i, token) in tree.tokens().iter().enumerate() {
            match token.tok {
                Tok::KwImport => importing = true,
                // The path is before the brackets, and the items in them.
                _ if token.line_start || token.tok == Tok::LParen => importing = false,
                _ => {}
            }
            if starts.contains(&i) {
                (tried, then) = (Tried::No, false);
            }
            match &token.tok {
                Tok::KwByWalking => tried = Tried::All,
                // A local definition's measure is tried on each of its calls.
                Tok::KwCases | Tok::KwRewrite | Tok::KwDecreasing if tried == Tried::No => {
                    tried = Tried::Methods;
                }
                Tok::KwThen => then = true,
                _ => {}
            }
            if importing
                || left_out.contains(&i)
                || !matches!(token.tok, Tok::Lower(_) | Tok::Upper(_))
            {
                continue;
            }
            let word = &text[token.span.range()];
            let (line, start) = position(text, token.span.start as usize);
            let end = start + word.encode_utf16().count() as u32;
            let mut from = start;
            for part in word.split('.') {
                let to = from + part.encode_utf16().count() as u32;
                let at = [line, from, line, to];
                // `Shape` of `Shape.Circle`: the rest of the word, from it on,
                // ends the full name.
                let rest = &word[word.len() - (end - from) as usize..];
                // What is after it may be a reference of its own, in
                // `Green.back`.
                let within_one = || {
                    wholes.iter().any(|(r, name)| {
                        (r[0], r[2]) == (line, line)
                            && r[1] <= from
                            && to <= r[3]
                            && r[3] <= end
                            && (rest.get(..rest.len() - (end - r[3]) as usize))
                                .is_some_and(|rest| name.ends_with(rest))
                    })
                };
                let before = &word[..word.len() - rest.len()];
                // A type or a constructor of the library, as in an import.
                let of_library = part.starts_with(char::is_uppercase) && !declared.contains(part);
                // The `Own` of `def Own.length`, which needn't be a
                // declaration. That a type's is renamed is for the renames.
                let own_prefix =
                    (file.outline.iter()).any(|i| i.range[2..] == [line, end] && from < i.range[1]);
                // `f.eq2.cons`: how the compiler names an equation's branch.
                let of_equation = (before.split('.').chain([part])).skip(1).any(|p| {
                    (p.strip_prefix("eq")).is_some_and(|n| n.chars().all(|c| c.is_ascii_digit()))
                });
                // `Elector (value := 3)`: a `new` type's field isn't written.
                let of_new = part == "value"
                    && (tree.tokens().get(i + 1)).is_some_and(|t| t.tok == Tok::ColonEq);
                // A tactic tries what it is given on goals that it may then
                // close another way, or not at all. Its references are taken
                // back with the attempt, and only a plain name's is kept: what
                // comes after a dot depends on a type that the attempt made.
                let given_up = match tried {
                    Tried::No => false,
                    Tried::Methods => from > start || after_dot(i),
                    Tried::All => true,
                };
                // `cases b then other b` with no case left for `other`, which
                // needn't be anything.
                let of_no_case = tried != Tried::No && !declared.contains(part);
                let known = part == "_"
                    || WORDS.contains(&part)
                    || methods.contains(part)
                    || of_library
                    || own_prefix
                    || of_equation
                    || of_new
                    || given_up
                    || (of_no_case && then)
                    || exact.contains(&at)
                    || within_one();
                if !known {
                    let (line, column) = (line + 1, from + 1);
                    let shown = text.lines().nth(line as usize - 1).unwrap_or_default();
                    out.push(format!(
                        "{path}:{line}:{column}: `{part}` in {}",
                        shown.trim()
                    ));
                }
                from = to + 1;
            }
        }
    }
    out
}

#[test]
fn every_written_name_is_known() {
    let sources = sources();
    let seed = number("SEED").unwrap_or(DEFAULT_SEED);
    let count = number("CASES").map_or(DEFAULT_READ, |n| n as usize);
    // In an order of their own, so that a new example takes one place.
    let mut order: Vec<&Source> = sources.iter().collect();
    order.sort_by_key(|s| crate::mixed(&s.name, seed));
    order.truncate(count);
    let start = Instant::now();
    Budget::set_cancel_hook(heap_cap::over_cap);
    let found = par_map_with_at_most(
        STACK,
        WORKERS,
        &order,
        || (),
        |(), source| {
            Budget::set_cancel_hook(heap_cap::over_cap);
            let checked = (load(source))
                .inspect_err(|why| eprintln!("{} not read: {why}", source.name))
                .ok()?;
            Some((&source.name, unknown(&checked)))
        },
    );
    let read: Vec<_> = found.iter().flatten().collect();
    let unknown: Vec<String> = (read.iter())
        .flat_map(|(name, all)| all.iter().map(move |one| format!("{name}: {one}")))
        .collect();
    eprintln!(
        "the names of {} programs read, {} not accepted alone, in {:.1} s: {} unknown",
        read.len(),
        found.len() - read.len(),
        start.elapsed().as_secs_f64(),
        unknown.len()
    );
    assert!(!read.is_empty(), "no program was read");
    assert!(
        unknown.is_empty(),
        "names that the index doesn't know:\n{}",
        unknown.join("\n")
    );
}

// ---- renamed --------------------------------------------------------------

/// A name to rename: what it is, and where to find it.
#[derive(Clone, Debug)]
struct Name {
    old: String,
    target: Target,
    shown: String,
}

fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// The names of `kind` that the program declares, in the order of the source.
fn names(checked: &Checked, kind: Kind) -> Vec<Name> {
    let mut out: BTreeMap<(String, [u32; 4]), Name> = BTreeMap::new();
    if kind == Kind::Namespace {
        let spaces: BTreeSet<&str> = (checked.live.paths())
            .filter_map(|p| checked.live.namespace_of(p))
            .collect();
        return (spaces.into_iter())
            .map(|full| Name {
                old: last(full).to_string(),
                target: Target::Name(full.to_string()),
                shown: format!("namespace {full}"),
            })
            .collect();
    }
    for (place, file) in &checked.answers {
        let Some(path) = program_file(place) else {
            continue;
        };
        for item in &file.outline {
            if Kind::of(item.kind) == Some(kind) {
                let name = Name {
                    old: last(&item.name).to_string(),
                    target: Target::Name(item.name.clone()),
                    shown: format!("{} {}", item.kind, item.name),
                };
                out.insert((path.to_string(), item.range), name);
            }
        }
        for r in &file.refs {
            let Some(at) = program_file(&r.target.place) else {
                continue;
            };
            if r.kind == "local" && variable(checked, r) == Some(kind) {
                out.insert((at.to_string(), r.target.range), of_variable(r, at));
            }
        }
    }
    out.into_values().collect()
}

fn of_variable(r: &LiveRef, path: &str) -> Name {
    let [line, column, ..] = r.target.range;
    Name {
        old: r.name.clone(),
        target: Target::At {
            path: path.to_string(),
            line,
            column,
        },
        shown: format!("variable {} at {path}:{}:{}", r.name, line + 1, column + 1),
    }
}

/// The kind of the variable that `r` refers to. The first of these that
/// fits: each is a different place for the index to miss.
fn variable(checked: &Checked, r: &LiveRef) -> Option<Kind> {
    let declaration = |loc: &Loc| {
        let at = (loc.range[0], loc.range[1]);
        (checked.answers.get(&loc.place)?.outline.iter())
            .filter(|i| i.parent.is_none())
            .find(|i| {
                (i.full_range[0], i.full_range[1]) <= at && at < (i.full_range[2], i.full_range[3])
            })
    };
    let ty = r.ty.as_deref().unwrap_or_default();
    let of = declaration(&r.target)?;
    Some(if ty.ends_with("Effects") {
        Kind::RowVariable
    } else if ty.starts_with("Type") {
        Kind::TypeVariable
    } else if checked.answers.values().any(|file| {
        (file.refs.iter()).any(|other| other.target == r.target && named_argument(checked, other))
    }) {
        Kind::Named
    } else if of.kind == "theorem" {
        Kind::OfTheorem
    } else {
        Kind::Variable
    })
}

/// Whether `r` is the name in `(name := …)`.
fn named_argument(checked: &Checked, r: &LiveRef) -> bool {
    let here = |path: &str| {
        let line = checked.live.text(path)?.lines().nth(r.range[2] as usize)?;
        let after: Vec<u16> = line.encode_utf16().skip(r.range[3] as usize).collect();
        Some(
            String::from_utf16_lossy(&after)
                .trim_start()
                .starts_with(":="),
        )
    };
    r.target.range != r.range
        && (checked.answers.iter())
            .filter(|(_, file)| file.refs.iter().any(|one| std::ptr::eq(one, r)))
            .filter_map(|(place, _)| here(program_file(place)?))
            .any(|named| named)
}

/// Whether a rename of `name` changes the program, or can't be made, by
/// design:
///
/// - the `value` of a `new` type, which isn't written where it is declared;
/// - a local method, `def Shape.fits` in a definition ([`local_methods`]);
/// - what is written outside the program, a constructor or a field of a type
///   in one with `@[json]`, `@[sql]` or an `Sql.table` (whose columns are named
///   after the fields): the rename says how to keep the key. So is the name
///   of a type with `@[json]`, in a service's OpenAPI document;
/// - an argument that several constructors of a type have, `shape.id` for
///   each of them: one of the names alone can't change;
/// - a parameter of a type defined together with another, which must have the
///   same ones.
///
/// And one that a rename refuses for want of a name map: a function or a type
/// in a program with a recursion that has `Partial`, `def down (n: Nat):
/// {Partial} Nat := down n`. The compiler makes declarations after it,
/// `down.Request` and the like, which the kernel holds without their
/// namespace, where the map has full names.
fn left_out(checked: &Checked, name: &Name) -> bool {
    let slice = |path: &str, r: [u32; 4]| -> Option<String> {
        let text = checked.live.text(path)?;
        let lines = text.split('\n').enumerate().skip(r[0] as usize);
        let parts = lines
            .take((r[2] - r[0] + 1) as usize)
            .map(|(i, line)| {
                let units: Vec<u16> = line.encode_utf16().collect();
                let from = if i as u32 == r[0] { r[1] as usize } else { 0 };
                let to = match i as u32 == r[2] {
                    true => r[3] as usize,
                    false => units.len(),
                };
                String::from_utf16_lossy(units.get(from..to).unwrap_or_default())
            })
            .collect::<Vec<_>>();
        Some(parts.join("\n"))
    };
    let (path, at) = match &name.target {
        Target::At { path, line, column } => (path.clone(), (*line, *column)),
        Target::Name(full) => {
            let found = checked.answers.iter().find_map(|(place, file)| {
                let item = file.outline.iter().find(|i| i.name == *full)?;
                Some((program_file(place)?.to_string(), item.range))
            });
            let Some((path, range)) = found else {
                return false;
            };
            if !slice(&path, range).is_some_and(|text| text.ends_with(&name.old)) {
                return true;
            }
            (path, (range[0], range[1]))
        }
    };
    if matches!(name.target, Target::At { .. }) && name.old.contains('.') {
        return true;
    }
    let partial = (checked.live.text(&path)).is_some_and(|text| text.contains("Partial"));
    if partial && matches!(name.target, Target::Name(_)) {
        return true;
    }
    let Some(file) = (checked.answers.iter())
        .find(|(place, _)| program_file(place) == Some(&path))
        .map(|(_, file)| file)
    else {
        return false;
    };
    // The text of each type, with the one the name is in first.
    let types: Vec<_> = (file.outline.iter())
        .filter(|i| matches!(i.kind, "data" | "record") && i.parent.is_none())
        .filter_map(|i| Some((i, slice(&path, i.full_range)?)))
        .collect();
    let within = types.iter().find(|(i, _)| {
        (i.full_range[0], i.full_range[1]) <= at && at < (i.full_range[2], i.full_range[3])
    });
    let Some((item, text)) = within else {
        return false;
    };
    let says = |text: &str, word: &str| {
        text.split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|w| w == word)
    };
    let whole = checked.live.text(&path).unwrap_or_default();
    let marked = ["@[json", "@[sql", "Sql.table"]
        .iter()
        .any(|says| whole.contains(says))
        && (item.range[0], item.range[1]) < at
        // The type's own name too, with that mark.
        || whole.contains("@[json") && (item.range[0], item.range[1]) == at;
    let several = text.matches(&format!("({}:", name.old)).count() > 1;
    let together = types.iter().any(|(other, also)| {
        other.name != item.name && says(also, last(&item.name)) && says(text, last(&other.name))
    });
    let variable = matches!(name.target, Target::At { .. });
    marked || (variable && (several || together))
}

/// `text` with each `{ x = x }` written `{ x }`: a field and a variable of
/// one name, which renaming either takes apart, and renaming it back leaves
/// so.
fn punned(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(" = ") {
        let (before, after) = (&rest[..at], &rest[at + 3..]);
        let word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
        let field = &before[before.trim_end_matches(word).len()..];
        out.push_str(before);
        let same = !field.is_empty()
            && (after.strip_prefix(field)).is_some_and(|more| !more.starts_with(word));
        if same {
            rest = &after[field.len()..];
        } else {
            out.push_str(" = ");
            rest = after;
        }
    }
    out + rest
}

enum End {
    Same,
    Nowhere,
    Stopped(String),
    Differs(String),
}

fn tests(live: &LiveProject) -> Vec<(String, &'static str)> {
    let mut all: Vec<_> = (live.session.run_tests_fast(&Cache::disabled()).into_iter())
        .map(|t| (t.name, ended(&t.outcome)))
        .collect();
    all.sort();
    all
}

/// The plan of a rename that has nothing against it.
fn planned(live: &mut LiveProject, target: &Target, new: &str) -> Result<RenamePlan, String> {
    let plan = (live.rename_plan(target, new)).map_err(|e| format!("refused: {}", e.describe()))?;
    if !plan.caveats.is_empty() {
        let all: Vec<String> = plan.caveats.iter().map(Caveat::describe).collect();
        return Err(format!("left: {}", all.join("\n")));
    }
    Ok(plan)
}

/// Renames `name` and back: what isn't as it should be, if anything.
fn renamed_and_back(checked: &mut Checked, name: &Name, limit: Duration) -> Result<(), String> {
    let live = &mut checked.live;
    let before: BTreeMap<String, String> = (live.paths().map(str::to_string))
        .map(|path| {
            (
                path.clone(),
                live.text(&path).unwrap_or_default().to_string(),
            )
        })
        .collect();
    // A row lists its abilities by name, and a function with abilities takes
    // their handlers in that order: a name that sorts elsewhere makes another
    // function, so the new one begins as the old.
    let mut new = match name.old.starts_with(char::is_uppercase) {
        true => format!("{}Renamed", name.old),
        false => "renamed".to_string(),
    };
    while before.values().any(|text| text.contains(&new)) {
        new.push('1');
    }
    let tests_before = tests(live);
    let plan = planned(live, &name.target, &new)?;
    let trial = match within(limit, || live.trial(&plan.edits, &plan.promise)) {
        None | Some(Err(_)) => return Err("stopped".to_string()),
        Some(Ok(TrialOutcome::Refused(why))) => return Err(format!("refused: {why:?}")),
        Some(Ok(TrialOutcome::Checked(trial))) => trial,
    };
    if !trial.problems.is_empty() {
        let names = match &plan.promise {
            Promise::SameMeaningRenamed { names, .. } => Some(names),
            _ => None,
        };
        let problems = trial.problems.describe_renamed("the rename", names);
        return Err(format!("changed: {}", problems.join("\n")));
    }
    live.keep(trial);
    let tests_after = tests(live);
    // A derived `Show` prints a constructor's or a field's new name, where a
    // test may want the old.
    let printed = (name.shown.starts_with("ctor ") || name.shown.starts_with("field "))
        && (before.values().flat_map(|text| text.lines())).any(|line| {
            (line.split('"').skip(1).step_by(2)).any(|quoted| quoted.contains(&name.old))
        });
    if tests_before != tests_after && !printed {
        return Err(format!("tests: {tests_before:?} became {tests_after:?}"));
    }
    let back = match &name.target {
        Target::Name(full) => {
            Target::Name(format!("{}{new}", &full[..full.len() - name.old.len()]))
        }
        // An edit before it on its line may have moved it.
        Target::At { .. } => {
            let answers = live.answers();
            let at = (answers.values().flat_map(|file| &file.refs))
                .find(|r| r.name == new && r.kind == "local")
                .ok_or("back: the new name isn't known")?;
            let path = program_file(&at.target.place).unwrap_or_default();
            of_variable(at, path).target
        }
    };
    let plan = planned(live, &back, &name.old).map_err(|why| format!("back: {why}"))?;
    let texts = (live.edited_files(&plan.edits)).map_err(|why| format!("back: {why:?}"))?;
    for (path, was) in &before {
        let now = (texts.get(path).map(String::as_str)).or(live.text(path));
        if now.map(punned) != Some(punned(was)) {
            let line = (now.unwrap_or_default().lines().zip(was.lines()))
                .find(|(a, b)| a != b)
                .map_or(String::new(), |(a, b)| format!("`{b}` came back as `{a}`"));
            return Err(format!("back: {path} has another text: {line}"));
        }
    }
    Ok(())
}

fn case(sources: &[Source], seed: u64, case: u64, kinds: &[(Kind, &str)], limit: Duration) -> End {
    let mut rng = Rng::of(seed, case);
    let (kind, word) = kinds[(case % kinds.len() as u64) as usize];
    for _ in 0..TRIES {
        let draw = rng.next();
        let Some(source) = sources.iter().min_by_key(|s| crate::mixed(&s.name, draw)) else {
            break;
        };
        // Said of the text, before a check is spent on it.
        if !may_have(source, kind) {
            continue;
        }
        let Ok(mut checked) = load(source) else {
            continue;
        };
        let mut names = names(&checked, kind);
        names.retain(|name| !left_out(&checked, name));
        if names.is_empty() {
            continue;
        }
        let name = &names[rng.below(names.len())];
        eprintln!("case {case}: {word}, {} of {}", name.shown, source.name);
        return match renamed_and_back(&mut checked, name, limit) {
            Ok(()) => End::Same,
            Err(why) if why == "stopped" => End::Stopped(format!("case {case}: {}", source.name)),
            Err(why) => {
                let report = format!(
                    "case {case} of seed {seed}, {} of {}: {why}",
                    name.shown, source.name
                );
                eprintln!("{report}");
                End::Differs(report)
            }
        };
    }
    End::Nowhere
}

/// Whether the text has what a rename of `kind` needs, for the kinds that few
/// programs have.
fn may_have(source: &Source, kind: Kind) -> bool {
    let word = match kind {
        Kind::Ability | Kind::Operation => "ability ",
        Kind::Interface => "interface ",
        Kind::Instance => "instance ",
        Kind::Theorem | Kind::OfTheorem => "theorem ",
        Kind::Named => ":= ",
        Kind::Rules => "rules ",
        Kind::RowVariable => "| ",
        Kind::Type | Kind::Constructor | Kind::Field => "type ",
        _ => return true,
    };
    source.files.values().any(|text| text.contains(word))
}

#[test]
fn a_renamed_program_is_the_same_program() {
    let sources = sources();
    let seed = number("SEED").unwrap_or(DEFAULT_SEED);
    let limit = Duration::from_secs(number("LIMIT").unwrap_or(DEFAULT_LIMIT));
    let named = setting("KIND");
    let kinds: Vec<_> = (Kind::ALL.into_iter())
        .filter(|(_, word)| named.as_ref().is_none_or(|n| n == word))
        .collect();
    assert!(!kinds.is_empty(), "no kind of name is called so");
    let cases: Vec<u64> = match number("ONLY") {
        Some(case) => vec![case],
        None => (0..number("CASES").unwrap_or(DEFAULT_RENAMES)).collect(),
    };
    let start = Instant::now();
    let ends = par_map_with_at_most(
        STACK,
        WORKERS,
        &cases,
        || Budget::set_cancel_hook(heap_cap::over_cap),
        |(), &n| (n, case(&sources, seed, n, &kinds, limit)),
    );
    let mut table: BTreeMap<Kind, [usize; 4]> = BTreeMap::new();
    let mut failures = Vec::new();
    for (n, end) in &ends {
        let row = table
            .entry(kinds[(n % kinds.len() as u64) as usize].0)
            .or_default();
        match end {
            End::Same => row[0] += 1,
            End::Differs(report) => {
                row[1] += 1;
                failures.push(report.as_str());
            }
            End::Stopped(what) => {
                eprintln!("over its time or memory: {what}");
                row[2] += 1;
            }
            End::Nowhere => row[3] += 1,
        }
    }
    eprintln!(
        "{} renames of seed {seed} in {:.1} s",
        cases.len(),
        start.elapsed().as_secs_f64()
    );
    for (kind, word) in &kinds {
        if let Some([same, differs, stopped, nowhere]) = table.get(kind) {
            eprintln!(
                "  {word:<13} {same} the same, {differs} differ, {stopped} stopped, \
                 {nowhere} found no name"
            );
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
