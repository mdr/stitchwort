//! The edits of a rename (docs/proposals/refactoring.md §1.2, §3.1): given
//! what a checked project's navigation answers say, a target and a new name,
//! the text edits that rename it everywhere and the [`Promise`] to check them
//! against. [`LiveProject::trial`] then says what the edits would break.
//!
//! Covers locals, hypotheses, functions and theorems (R3), and data types,
//! records, interfaces, abilities, constructors, fields, methods,
//! operations and namespaces (R7, SW-5349). Data types' names, and their
//! constructors' and fields', are hashed, so their promise carries a name
//! map ([`NameMap`]) that the trial hashes the renamed project through. A
//! namespace's rename also moves the files named after it
//! ([`RenamePlan::moves`]). Tests aren't renamed.
//!
//! The new name may be written in either case (SW-5345): what a name's case
//! means is up to the parser, so rename adds no convention of its own. It
//! refuses a new name that is not one identifier ([`RenameError::BadName`]),
//! and records as a [`Caveat`] what it can still write but knows won't work
//! (a local named like a constructor) or can't find (a site it can't
//! locate). Callers with a force mode (`--anyway`, "Rename anyway") write
//! the edits regardless and list the caveats.

use std::collections::{BTreeMap, BTreeSet};

use stitchwort_syntax::tree::{Element, NodeKind};
use stitchwort_syntax::{Severity, SourceMap, Tok, keywords, lex, lex_recovering};

use crate::live::{
    Answers, Edit, FileAnswers, LiveProject, Loc, MemberRename, NameMap, Place, Progress, Promise,
    Scope, equation_segment_renamed, lsp_range, outline_of_library_text,
};
use crate::nav::Range;
use crate::rewind::Cancelled;

/// What to rename.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    /// A declaration's full name (`Shop.step`).
    Name(String),
    /// What is written at a position of a project file: a declaration's
    /// name, a use of one, a local's binder or a use of it. Lines and
    /// columns count from 0, as LSP's do.
    At {
        path: String,
        line: u32,
        column: u32,
    },
}

/// A rename, ready to be checked.
#[derive(Clone, Debug)]
pub struct RenamePlan {
    /// The name as written, without its qualifier.
    pub old: String,
    pub new: String,
    /// The declaration's full name, or the local's name.
    pub name: String,
    /// `def`, `theorem` or `local`.
    pub kind: &'static str,
    /// Sorted by file, then position.
    pub edits: Vec<Edit>,
    pub promise: Promise,
    /// Where the declaration (or binder) is.
    pub place: Place,
    /// What is wrong with the rename as planned, short of making it
    /// impossible to write: refused unless forced, and listed afterwards.
    pub caveats: Vec<Caveat>,
    /// What the rename changes besides names, which the trial allows: a
    /// derived `Show` prints constructors' and fields' names.
    pub notes: Vec<String>,
    /// Files to move once the edits are written (project paths, from and
    /// to): a renamed namespace's files whose paths follow it.
    pub moves: Vec<(String, String)>,
}

/// Something a forced rename leaves for the user: a refusal that the edits
/// can still be written despite.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Caveat {
    /// A place not renamed, if the caveat is about one (lines and columns
    /// from 0).
    pub at: Option<(String, Range)>,
    pub message: String,
}

impl Caveat {
    pub fn describe(&self) -> String {
        match &self.at {
            Some((path, range)) => {
                format!("{path}:{}:{}: {}", range[0] + 1, range[1] + 1, self.message)
            }
            None => self.message.clone(),
        }
    }
}

/// Why there is no rename to check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RenameError {
    /// No declaration has this full name.
    NoSuchName(String),
    /// Nothing renamable is written at the position (or the file is not one
    /// of the project's).
    NothingAt {
        path: String,
        line: u32,
        column: u32,
    },
    /// The target is in the standard library, which is never changed here.
    Library(String),
    /// A kind of name not renamed yet (R7).
    Unsupported { name: String, kind: &'static str },
    /// Not an identifier a function, theorem or local can have.
    BadName { name: String, why: &'static str },
    /// The new name is the old one.
    SameName(String),
}

impl RenameError {
    pub fn describe(&self) -> String {
        match self {
            RenameError::NoSuchName(name) => {
                format!(
                    "there's no declaration `{name}` in the project; give its full name, or a position as `file:line:column`"
                )
            }
            RenameError::NothingAt { path, line, column } => format!(
                "there's no name to rename at {path}:{}:{}",
                line + 1,
                column + 1
            ),
            RenameError::Library(name) => {
                format!("`{name}` is in the standard library and can't be renamed here")
            }
            RenameError::Unsupported { name, kind } => format!(
                "can't rename `{name}` yet: renaming a {} is not supported (only locals, hypotheses, functions, theorems, types, constructors, fields and ability operations)",
                kind_word(kind)
            ),
            RenameError::BadName { name, why } => format!("`{name}` isn't a name for this: {why}"),
            RenameError::SameName(name) => format!("the new name is the old one, `{name}`"),
        }
    }
}

fn kind_word(kind: &str) -> &str {
    match kind {
        "record" | "data" => "type",
        "ctor" => "constructor",
        "field" => "field",
        "op" => "ability operation",
        other => other,
    }
}

/// Whether `name` can be written as the name of a local, function or
/// theorem: one identifier (of either case) that isn't a keyword. Says
/// whether it starts with an uppercase letter, which a definition or theorem
/// may but a local may not (it would be read as a constructor).
pub fn check_new_name(name: &str) -> Result<bool, RenameError> {
    let bad = |why| {
        Err(RenameError::BadName {
            name: name.to_string(),
            why,
        })
    };
    if keywords().contains(&name) {
        return bad("it is a keyword");
    }
    if name.contains('.') {
        return bad("it has a dot: give the last component only");
    }
    let mut sources = SourceMap::new();
    let file = sources.add("name", name);
    match lex(file, name).as_deref() {
        Ok([one]) if matches!(&one.tok, Tok::Lower(w) if w == name) => Ok(false),
        Ok([one]) if matches!(&one.tok, Tok::Upper(w) if w == name) => Ok(true),
        _ => bad("it is not a single identifier"),
    }
}

impl LiveProject {
    /// Checks the part of the project a rename of `target` can change, and
    /// plans the rename ([`LiveProject::rename_plan`]), for a project not
    /// checked yet (the command line's `rename`, which would otherwise check
    /// every namespace twice, before and after the edits).
    ///
    /// The part checked is the namespace declaring the target, every
    /// namespace that uses it, directly or not, and what those use
    /// ([`Scope`]). Every place the name is written is in one of them: a
    /// namespace that writes a name resolving into another uses it. So are
    /// the edits, and so is every namespace that uses an edited one, whose
    /// declarations the trial compares. The others use nothing that
    /// changes, so they keep their diagnostics and declarations, and the
    /// trial would find nothing new in them.
    ///
    /// Which namespace declares the target is first guessed from the target
    /// itself: the namespaces its full name could be in whose files declare
    /// a name it could be, or the file's for a position; if that finds no
    /// such name, every namespace its full name could be in. A position on
    /// a use of a declaration from elsewhere widens the scope to the
    /// declaring namespace's once it is resolved,
    /// and a file outside it with a doc link that may name the target
    /// (which needs no import) widens it to that file's namespace.
    ///
    /// A name the scope doesn't find is in no other namespace either: a
    /// declaration's full name starts with its namespace's, so only the
    /// namespaces the scope starts from can declare it, and what is written
    /// at a position is answered by its file's namespace and what that
    /// uses. So a target not found is refused at once, as the library's if
    /// the library's index has the name.
    pub fn rename_plan_scoped(
        &mut self,
        target: &Target,
        new: &str,
    ) -> Result<Result<RenamePlan, RenameError>, Cancelled> {
        let planned = self.rename_plan_within(target, new, true)?;
        match &planned {
            // The narrow scope's guess at the declaring namespace missed:
            // every namespace the name could be in.
            Err(RenameError::NoSuchName(_)) if matches!(target, Target::Name(_)) => {
                self.rename_plan_within(target, new, false)
            }
            _ => Ok(planned),
        }
    }

    /// [`LiveProject::rename_plan_scoped`] from a first scope that is, when
    /// `narrow`, only the namespaces whose syntax says they may declare the
    /// name: `Aoc.Common.Proofs.clamp` could be `clamp` of
    /// `Aoc.Common.Proofs` or `Proofs.clamp` of `Aoc.Common`, and the
    /// second, used by most of a project, is left out unless it declares
    /// something `Proofs…` (SW-5417).
    fn rename_plan_within(
        &mut self,
        target: &Target,
        new: &str,
        narrow: bool,
    ) -> Result<Result<RenamePlan, RenameError>, Cancelled> {
        let mut scope = Scope::default();
        match target {
            Target::Name(name) => {
                let mut prefix = String::new();
                for part in name
                    .split('.')
                    .collect::<Vec<_>>()
                    .split_last()
                    .map_or(&[][..], |(_, init)| init)
                {
                    if !prefix.is_empty() {
                        prefix.push('.');
                    }
                    prefix.push_str(part);
                    if !narrow || self.may_declare(&prefix, &name[prefix.len() + 1..]) {
                        scope.namespaces.insert(prefix.clone());
                    }
                }
                // The name may be a namespace's, which with those under it
                // is renamed.
                scope.namespaces.insert(name.clone());
                let under = format!("{name}.");
                let files: Vec<String> = (self.paths())
                    .filter(|p| {
                        self.namespace_of(p)
                            .is_some_and(|n| n == name || n.starts_with(&under))
                    })
                    .map(str::to_string)
                    .collect();
                scope.files.extend(files);
            }
            Target::At { path, .. } => {
                scope.files.insert(path.clone());
            }
        }
        self.skip_library_answers();
        self.set_scope(Some(scope.clone()));
        self.check_all()?;
        let mut plan = self.rename_plan(target, new);
        if let Err(RenameError::NoSuchName(name)) = &plan
            && self.session.elab.library_declares(name)
        {
            return Ok(Err(RenameError::Library(name.clone())));
        }
        loop {
            let Ok(found) = &plan else {
                return Ok(plan);
            };
            let checked: Vec<String> = self.order();
            let unchecked = |path: &str| {
                self.namespace_of(path)
                    .is_none_or(|n| !checked.iter().any(|c| c == n))
            };
            let mut wider: Vec<String> = Vec::new();
            // Declared in a namespace the scope didn't start from: what
            // uses that one may write the name too.
            if let Place::Program(path) = &found.place
                && let Some(declaring) = self.namespace_of(path)
                && !scope.namespaces.contains(declaring)
                && !(scope.files.iter()).any(|f| self.namespace_of(f) == Some(declaring))
            {
                wider.push(path.clone());
            }
            // A doc link may name a declaration of a namespace its file
            // doesn't use (`[`Shop.step`]`), or what is under it
            // (`[`Shop.step.eq1`]`), so no import leads to it: every file
            // outside the scope with a link that could be one.
            let linked = |text: &str| {
                text.contains(&found.old)
                    && (text.lines().flat_map(stitchwort_syntax::docs::link_ranges))
                        .any(|(_, _, name)| name.split('.').any(|part| part == found.old))
            };
            wider.extend(
                (self.paths())
                    .filter(|p| unchecked(p) && self.text(p).is_some_and(linked))
                    .map(str::to_string),
            );
            // A namespace's files, and those of the namespaces under it.
            if found.kind == "namespace" {
                let under = format!("{}.", found.name);
                wider.extend(
                    (self.paths())
                        .filter(|p| {
                            unchecked(p)
                                && self
                                    .namespace_of(p)
                                    .is_some_and(|n| n == found.name || n.starts_with(&under))
                        })
                        .map(str::to_string),
                );
            }
            // Each round adds a file, so this ends.
            wider.retain(|p| !scope.files.contains(p));
            if wider.is_empty() {
                return Ok(plan);
            }
            scope.files.extend(wider);
            self.set_scope(Some(scope.clone()));
            self.check_all()?;
            plan = self.rename_plan(target, new);
        }
    }

    fn check_all(&mut self) -> Result<(), Cancelled> {
        while let Progress::Checked { .. } = self.step()? {}
        Ok(())
    }

    /// The rename of `target` to `new`, from the answers of the project as
    /// checked now (which the caller has finished checking).
    pub fn rename_plan(&mut self, target: &Target, new: &str) -> Result<RenamePlan, RenameError> {
        let answers = self.answers();
        plan_rename(
            &answers,
            &|path| self.text(path).map(str::to_string),
            target,
            new,
        )
    }
}

/// `answers` with each file known by the path that `path_of` gives, as a file
/// of the program: what `stitchwort dev rename-library` plans with, for which
/// the library's files are to be edited like any other. (To a project they are
/// never its own, and [`plan_rename`] refuses a rename there.)
pub fn as_program_files(answers: Answers, path_of: &dyn Fn(&Place) -> String) -> Answers {
    let place = |at: &Place| Place::Program(path_of(at));
    (answers.into_iter())
        .map(|(at, mut file)| {
            for r in file.refs.iter_mut().chain(&mut file.operators) {
                r.target.place = place(&r.target.place);
            }
            (place(&at), file)
        })
        .collect()
}

/// Gives the library's files in `answers` ([`as_program_files`]) the outlines
/// that a program's answers leave out for them, read from their `texts`. A
/// reference says what a declaration is called; the text alone doesn't always
/// (a constructor's type is in its name).
pub fn outline_library(answers: &mut Answers, texts: &BTreeMap<String, String>, stack: usize) {
    let named: BTreeMap<(Place, Range), (String, &'static str)> = (answers.values())
        .flat_map(|file| file.refs.iter().chain(&file.operators))
        .filter(|r| matches!(&r.target.place, Place::Program(path) if texts.contains_key(path)))
        .map(|r| {
            let at = (r.target.place.clone(), r.target.range);
            (at, (r.name.clone(), r.kind))
        })
        .collect();
    for (path, text) in texts {
        let place = Place::Program(path.clone());
        let mut outline = outline_of_library_text(text, stack);
        for item in &mut outline {
            if let Some((name, kind)) = named.get(&(place.clone(), item.range)) {
                item.name.clone_from(name);
                item.kind = kind;
            }
        }
        answers.entry(place).or_default().outline = outline;
    }
}

/// The edits renaming `target` to `new`. `text` gives a project file's text,
/// which the answers' ranges are from.
pub fn plan_rename(
    answers: &Answers,
    text: &dyn Fn(&str) -> Option<String>,
    target: &Target,
    new: &str,
) -> Result<RenamePlan, RenameError> {
    let upper = check_new_name(new)?;
    // A position in a `namespace` or `import` line's path names the
    // namespace; a full name does when no declaration has it.
    let at_header = matches!(target, Target::At { .. })
        .then(|| namespace_target(answers, text, target))
        .flatten();
    let resolved = match at_header {
        Some(ns) => return plan_namespace(answers, text, &ns, new, upper),
        None => resolve(answers, target),
    };
    let (loc, name, kind) = match resolved {
        Err(RenameError::NoSuchName(name)) => match namespace_target(answers, text, target) {
            Some(ns) => return plan_namespace(answers, text, &ns, new, upper),
            None => return Err(RenameError::NoSuchName(name)),
        },
        other => other?,
    };
    if matches!(loc.place, Place::Library(_)) {
        return Err(RenameError::Library(name));
    }
    let Some(class) = Class::of(kind) else {
        return Err(RenameError::Unsupported { name, kind });
    };
    let old = name.rsplit('.').next().unwrap_or(&name).to_string();
    if old == new {
        return Err(RenameError::SameName(old));
    }
    // The data type a member is declared in, by full name.
    let owner = name.rsplit_once('.').map_or("", |(owner, _)| owner);

    // What else the rename renames: a `new` type's constructor, named as
    // the type (`GuardId.GuardId`). One that is written out, `type Box =
    // | Box (n: Nat)`, has a name of its own, which stays.
    let ctor_name = format!("{name}.{old}");
    let written_out = (answers.values().flat_map(|f| &f.outline))
        .any(|i| i.kind == "ctor" && i.name == ctor_name);
    let new_type_ctor = (class == Class::Type && !written_out)
        .then(|| {
            (answers.values().flat_map(|f| &f.refs))
                .find(|r| r.name == ctor_name && r.kind == "ctor")
                .map(|r| r.target.clone())
        })
        .flatten();

    // Where the old name is written: every reference to the declaration
    // (matched by where it is declared) that writes the name itself, not an
    // alias, at its trailing component; and the declaration's own name.
    // A punned field `{ name }` becomes `{ name = who }` for a local, and
    // `{ label = name }` for the field.
    let mut sites: BTreeMap<(Place, Range), String> = BTreeMap::new();
    let mut caveats = Vec::new();
    if let Some(case) = class.case_caveat(kind, upper, new) {
        caveats.push(Caveat {
            at: None,
            message: case,
        });
    }
    let pun = if class == Class::Field {
        format!("{new} = {old}")
    } else {
        format!("{old} = {new}")
    };
    let generated_prefix = format!("{name}.");
    let mut texts: BTreeMap<String, Option<String>> = BTreeMap::new();
    let mut line_of = |path: &str, line: u32| -> Option<String> {
        let text = texts
            .entry(path.to_string())
            .or_insert_with(|| text(path))
            .as_deref()?;
        text.split('\n').nth(line as usize).map(str::to_string)
    };
    // Declarations under the target's name, written after it (`f.eq1`,
    // `f.induct`, a type's `Pt.sum`, `Shape.Circle`): where each is
    // written, by its full name.
    let mut under: Vec<(String, String, Range)> = Vec::new();
    // A constructor's generated equations, named after it in lower case
    // (`unlink.eq.planned`), where they are written.
    let segment = (class == Class::Ctor).then(|| (decapitalized(&old), decapitalized(new)));
    let mut equations: Vec<(String, String, Range)> = Vec::new();
    for (place, file) in answers {
        let Place::Program(path) = place else {
            continue;
        };
        for r in &file.refs {
            if r.alias {
                continue;
            }
            let targeted =
                r.target == loc || new_type_ctor.as_ref().is_some_and(|ctor| r.target == *ctor);
            if targeted {
                let text = if r.pun { &pun } else { new };
                let mut range = r.name_range;
                // A field given the local of the new name, `{ f = g }`
                // renamed to `g`, is written as a pun, `{ g }`: the reverse
                // of expanding one, so renaming back restores the text.
                if class == Class::Field
                    && !r.pun
                    && range[0] == range[2]
                    && let Some(line) = line_of(path, range[0])
                    && let Some(after) = utf16_slice(&line, range[3], utf16_len(&line))
                    && let Some(value) = pun_value(after, new)
                {
                    range[3] += value;
                }
                // And so is `{ f = g }` where the variable `g` is renamed to
                // `f`.
                if class != Class::Field
                    && !r.pun
                    && r.range == range
                    && range[0] == range[2]
                    && let Some(line) = line_of(path, range[0])
                    && let Some(field) = punned_field(&line, range, new)
                    && (file.refs.iter()).any(|other| {
                        other.kind == "field"
                            && other.name_range
                                == [range[0], field, range[0], field + utf16_len(new)]
                    })
                {
                    range[1] = field;
                }
                sites.insert((place.clone(), range), text.to_string());
            } else if class != Class::Local
                && r.kind != "local"
                && r.name.starts_with(&generated_prefix)
            {
                under.push((path.clone(), r.name.clone(), r.range));
            } else if let Some((old_seg, new_seg)) = &segment
                && r.kind != "local"
                && equation_segment_renamed(&r.name, old_seg, new_seg).is_some()
            {
                equations.push((path.clone(), r.name.clone(), r.range));
            }
        }
        if class == Class::Type {
            for item in &file.outline {
                // A test's name is a text, which may begin as the type's does.
                if item.parent.is_none()
                    && item.kind != "test"
                    && item.name.starts_with(&generated_prefix)
                {
                    under.push((path.clone(), item.name.clone(), item.range));
                }
            }
        }
    }
    // `import Pretty (pretty)`, the names under a type of the file's own or
    // of another's.
    if class == Class::Type {
        for place in answers.keys() {
            let Place::Program(path) = place else {
                continue;
            };
            let Some(source) = text(path) else {
                continue;
            };
            let own = namespace_line(&source).map(|(_, _, ns)| format!("{ns}."));
            for (i, line) in source.split('\n').enumerate() {
                if line.starts_with("import ")
                    && let Some((start, imported)) = header_path(line)
                    && (imported == name
                        || name.strip_prefix(own.as_deref().unwrap_or("Main.")) == Some(imported))
                {
                    let line = i as u32;
                    let end = start + utf16_len(imported);
                    let range = [line, end - utf16_len(&old), line, end];
                    sites.insert((place.clone(), range), new.to_string());
                }
            }
        }
    }
    for (path, full, range) in under {
        // An interface's methods take the instance as a parameter named
        // after the interface in lower case, which a call may name:
        // `Area.area [area := linear]`.
        if kind == "interface"
            && let Some(line) = line_of(&path, range[2])
            && let Some(after) = utf16_slice(&line, range[3], utf16_len(&line))
            && let Some(offset) = named_instance(after, &decapitalized(&old))
        {
            let column = range[3] + offset;
            let edit = [
                range[2],
                column,
                range[2],
                column + utf16_len(&decapitalized(&old)),
            ];
            sites.insert((Place::Program(path.clone()), edit), decapitalized(new));
        }
        // The owner's component is edited where the name is written after
        // it: the qualified name that ends where the reference does. A
        // type's members are often written without it (`p.sum`, `Circle`),
        // and then there is nothing to edit.
        let rest = &full[generated_prefix.len()..];
        let written = format!("{old}.{rest}");
        let chain = line_of(&path, range[2])
            .and_then(|line| utf16_slice(&line, 0, range[3]).map(written_chain));
        let at = chain
            .as_ref()
            .and_then(|chain| ends_with_name(chain, &written).map(|at| (chain, at)));
        if let Some((chain, at)) = at {
            let start = range[3] - utf16_len(&chain[at..]);
            let edit = [range[2], start, range[2], start + utf16_len(&old)];
            sites.insert((Place::Program(path), edit), new.to_string());
        } else if class != Class::Type || chain.is_none_or(|c| ends_with_name(&c, rest).is_none()) {
            caveats.push(Caveat {
                at: Some((path.clone(), range)),
                message: format!(
                    "`{full}` is written here in a way rename can't edit, so `{old}` is left in it"
                ),
            });
        }
    }
    if let Some((old_seg, new_seg)) = &segment {
        for (path, full, range) in equations {
            // The written name ends where the reference does, and has the
            // equation's segments, from the owner's last component on.
            let parts: Vec<&str> = full.split('.').collect();
            let eq = (parts.iter().enumerate().skip(1))
                .find(|(_, p)| {
                    p.strip_prefix("eq")
                        .is_some_and(|d| d.chars().all(|c| c.is_ascii_digit()))
                })
                .map_or(1, |(i, _)| i);
            let tail = parts[eq - 1..].join(".");
            let chain = line_of(&path, range[2])
                .and_then(|line| utf16_slice(&line, 0, range[3]).map(written_chain));
            let Some(at) = chain.as_deref().and_then(|c| ends_with_name(c, &tail)) else {
                caveats.push(Caveat {
                    at: Some((path.clone(), range)),
                    message: format!(
                        "`{full}` is written here in a way rename can't edit, so `{old_seg}` is left in it"
                    ),
                });
                continue;
            };
            let chain = chain.expect("found");
            let mut column = range[3] - utf16_len(&chain[at..]);
            for (k, part) in parts[eq - 1..].iter().enumerate() {
                if k + eq - 1 > eq && part == old_seg {
                    let edit = [range[2], column, range[2], column + utf16_len(part)];
                    sites.insert((Place::Program(path.clone()), edit), new_seg.clone());
                }
                column += utf16_len(part) + 1;
            }
        }
    }
    // The declaration's name, if no reference covered it. The range may be
    // a qualified name (`def Pt.sum`): its trailing component is edited.
    if let Place::Program(path) = &loc.place
        && !sites.keys().any(|(p, r)| {
            *p == loc.place && r[2] == loc.range[2] && r[3] == loc.range[3] && r[0] == loc.range[0]
        })
    {
        let at = (loc.range[0] == loc.range[2])
            .then(|| line_of(path, loc.range[0]))
            .flatten()
            .and_then(|line| utf16_slice(&line, loc.range[1], loc.range[3]).map(str::to_string))
            .and_then(|slice| ends_with_name(&slice, &old).map(|at| (slice, at)));
        if let Some((slice, at)) = at {
            let start = loc.range[3] - utf16_len(&slice[at..]);
            let range = [loc.range[0], start, loc.range[0], start + utf16_len(&old)];
            sites.insert((loc.place.clone(), range), new.to_string());
        } else {
            caveats.push(Caveat {
                at: Some((path.clone(), loc.range)),
                message: format!(
                    "the declaration's name `{old}` can't be found here, so it isn't renamed"
                ),
            });
        }
    }
    let mut edits: Vec<Edit> = sites
        .into_iter()
        .map(|((place, range), new_text)| Edit {
            place,
            range,
            new_text,
        })
        .collect();
    edits.sort_by(|a, b| (&a.place, a.range).cmp(&(&b.place, b.range)));
    edits.dedup();

    let mut renames = BTreeMap::new();
    if class == Class::Local
        && let Some(file) = answers.get(&loc.place)
        && let Some(owner) = owner_of(file, loc.range)
    {
        // A parameter's default is a declaration of its own, named after
        // both (`span.stop%default`).
        renames.insert(
            format!("{owner}.{old}%default"),
            format!("{owner}.{new}%default"),
        );
        // So is a local definition.
        let end = (loc.range[2], loc.range[3]);
        if let Place::Program(path) = &loc.place
            && let Some(was) = text(path).and_then(|text| local_definition(&text, end, owner))
            && let Some(start) = was.strip_suffix(&old)
        {
            renames.insert(was.clone(), format!("{start}{new}"));
        }
    }
    // A constructor's argument, `| Circle (radius: Nat)`: its name is part of
    // the data type's hash, as a record's field is. The type's own parameters
    // come before all the constructors.
    let of_ctor = (class == Class::Local)
        .then(|| answers.get(&loc.place))
        .flatten()
        .and_then(|file| {
            let at = (loc.range[0], loc.range[1]);
            let data = (file.outline.iter()).find(|i| {
                i.kind == "data"
                    && (i.full_range[0], i.full_range[1]) <= at
                    && at < (i.full_range[2], i.full_range[3])
            })?;
            (file.outline.iter())
                .any(|i| {
                    i.kind == "ctor"
                        && i.name.starts_with(&format!("{}.", data.name))
                        && (i.range[0], i.range[1]) < at
                })
                .then(|| data.name.clone())
        });
    let renamed = match name.rfind('.') {
        Some(dot) => format!("{}{new}", &name[..=dot]),
        None => new.to_string(),
    };
    if matches!(class, Class::Def | Class::Type) {
        renames.insert(name.clone(), renamed.clone());
    }
    // `def Path.extend` in another namespace than `Path`'s: a function of
    // that namespace, named with the type's name.
    if class == Class::Type {
        // Its local methods, `def Shape.fits` inside a definition.
        for (place, file) in answers {
            let Place::Program(path) = place else {
                continue;
            };
            let methods = (file.refs.iter()).filter(|r| {
                r.kind == "local"
                    && r.name.contains('.')
                    && (&r.target.place, r.target.range) == (place, r.range)
                    && (file.refs.iter()).any(|ty| {
                        ty.target == loc
                            && (ty.range[2], ty.range[3] + 1) == (r.range[0], r.range[1])
                    })
            });
            for method in methods {
                let end = (method.range[2], method.range[3]);
                let was = owner_of(file, method.range)
                    .and_then(|owner| local_definition(&text(path)?, end, owner));
                if let Some(was) = was
                    && let Some((ty, short)) = was.rsplit_once('.')
                    && let Some(start) = ty.strip_suffix(&old)
                {
                    renames.insert(was.clone(), format!("{start}{new}.{short}"));
                }
            }
        }
        for file in answers.values() {
            for item in &file.outline {
                let Some((prefix, last)) = item.name.rsplit_once('.') else {
                    continue;
                };
                let Some((ns, _)) = prefix.rsplit_once('.').filter(|(_, ty)| *ty == old) else {
                    continue;
                };
                // The type is written before the dot of the function's own
                // name, where the outline has the item.
                let [line, column, ..] = item.range;
                if prefix != name
                    && item.parent.is_none()
                    && (file.refs.iter())
                        .any(|r| r.target == loc && r.range[2] == line && r.range[3] + 1 == column)
                {
                    renames.insert(item.name.clone(), format!("{ns}.{new}.{last}"));
                }
            }
        }
    }
    let owner = of_ctor.as_deref().unwrap_or(owner);
    let style = match (&loc.place, class) {
        (Place::Program(path), _)
            if matches!(class, Class::Ctor | Class::Field) || of_ctor.is_some() =>
        {
            text(path).and_then(|text| stitchwort_elab::marks::style_of(&text, owner))
        }
        _ => None,
    };
    let member = |old: &str, new: &str| MemberRename {
        owner: owner.to_string(),
        old: old.to_string(),
        new: new.to_string(),
        style,
    };
    let promise = match class {
        Class::Local if of_ctor.is_some() => Promise::SameMeaningRenamed {
            renames,
            names: NameMap {
                fields: vec![member(&old, new)],
                ..NameMap::default()
            },
        },
        Class::Local | Class::Def => Promise::SameMeaning { renames },
        Class::Type => {
            let mut names = NameMap::default();
            names.types.insert(name.clone(), renamed);
            // A constructor named as the type, which only a `new` type has
            // and whose uses are edited with the type's.
            if !written_out {
                names.ctors.push(MemberRename {
                    owner: name.clone(),
                    old: old.clone(),
                    new: new.to_string(),
                    style: None,
                });
            }
            Promise::SameMeaningRenamed { renames, names }
        }
        Class::Ctor => Promise::SameMeaningRenamed {
            renames,
            names: NameMap {
                ctors: vec![member(&old, new)],
                segments: vec![(decapitalized(&old), decapitalized(new))],
                ..NameMap::default()
            },
        },
        Class::Op => Promise::SameMeaningRenamed {
            renames,
            names: NameMap {
                ops: vec![member(&old, new)],
                ..NameMap::default()
            },
        },
        Class::Field => Promise::SameMeaningRenamed {
            renames,
            names: NameMap {
                fields: vec![member(&old, new)],
                ..NameMap::default()
            },
        },
    };
    let mut notes = Vec::new();
    let owner_kind = (answers.values().flat_map(|f| &f.outline))
        .find(|i| i.name == owner)
        .map(|i| i.kind);
    let shown = match class {
        Class::Ctor => true,
        Class::Field => owner_kind != Some("interface"),
        // A `new` type's constructor is named as it, so prints its name.
        Class::Type => {
            new_type_ctor.is_some()
                || (answers.values().flat_map(|f| &f.refs))
                    .any(|r| r.target == loc && r.kind == "ctor")
        }
        _ => false,
    };
    if shown {
        notes.push(format!(
            "a derived `Show` prints `{new}` where it printed `{old}`"
        ));
    }
    if matches!(class, Class::Def | Class::Field) {
        let places = places_not_known(answers, text, &old);
        if !places.is_empty() {
            let places: Vec<String> = (places.iter())
                .map(|(path, range)| format!("{path}:{}:{}", range[0] + 1, range[1] + 1))
                .collect();
            notes.push(format!(
                "`.{old}` is left as it is at {}, in code with an error, where what it names isn't \
                 known: where it is `{name}`, rename it by hand",
                places.join(", ")
            ));
        }
    }
    Ok(RenamePlan {
        old,
        new: new.to_string(),
        name,
        kind,
        edits,
        promise,
        place: loc.place,
        caveats,
        notes,
        moves: Vec::new(),
    })
}

/// Where a declaration with an error writes `.name` and no reference says what
/// it is. Only the types say what a name after a dot is, so that is so where
/// checking never got: an argument of an unknown function, an arm of an unknown
/// constructor. In a declaration without an error it is so only of a name that is
/// no declaration's, as the `.read` of a proof.
fn places_not_known(
    answers: &Answers,
    text: &dyn Fn(&str) -> Option<String>,
    name: &str,
) -> Vec<(String, Range)> {
    let mut found = Vec::new();
    for (place, file) in answers {
        // A file without references is outside what was checked for the rename.
        let (Place::Program(path), false) = (place, file.refs.is_empty()) else {
            continue;
        };
        // The declaration a place is in, by how many begin before it: one whose
        // body doesn't parse has a range that ends before the body.
        let declaration = |range: &Range| {
            (file.outline.iter())
                .filter(|item| item.parent.is_none())
                .filter(|item| (item.full_range[0], item.full_range[1]) <= (range[0], range[1]))
                .count()
        };
        let with_errors: BTreeSet<usize> = (file.diagnostics.iter())
            .filter(|d| d.severity == Severity::Error)
            .map(|d| declaration(&d.range))
            .collect();
        if with_errors.is_empty() {
            continue;
        }
        let Some(source) = text(path).filter(|source| source.contains(name)) else {
            continue;
        };
        let id = SourceMap::new().add(String::new(), source.clone());
        let tokens = lex_recovering(id, &source).tokens;
        // `@[json.name "…"]` names no declaration.
        let mut in_attribute = false;
        for (i, token) in tokens.iter().enumerate() {
            match &token.tok {
                Tok::At => in_attribute = true,
                Tok::RBracket => in_attribute = false,
                Tok::Lower(written)
                    if written == name
                        && !in_attribute
                        && i > 0
                        && matches!(tokens[i - 1].tok, Tok::Dot) =>
                {
                    let span = token.span.range();
                    let range = lsp_range(&source, span.start, span.end);
                    let covers = |r: &Range| {
                        (r[0], r[1]) <= (range[0], range[1]) && (range[2], range[3]) <= (r[2], r[3])
                    };
                    if with_errors.contains(&declaration(&range))
                        && !file.refs.iter().any(|r| covers(&r.range))
                        && !file.outline.iter().any(|item| covers(&item.range))
                    {
                        found.push((path.clone(), range));
                    }
                }
                _ => {}
            }
        }
    }
    found
}

/// The namespace `target` names, if it names one and no declaration: a
/// full name that is a namespace of a file (or a prefix of one), or a
/// position in the path of a `namespace` or `import` line, which names
/// the namespace up to the component there.
fn namespace_target(
    answers: &Answers,
    text: &dyn Fn(&str) -> Option<String>,
    target: &Target,
) -> Option<String> {
    match target {
        Target::Name(name) => {
            let under = format!("{name}.");
            answers
                .keys()
                .filter_map(|place| match place {
                    Place::Program(path) => text(path),
                    Place::Library(_) => None,
                })
                .any(|t| {
                    namespace_line(&t)
                        .is_some_and(|(_, _, ns)| ns == *name || ns.starts_with(&under))
                })
                .then(|| name.clone())
        }
        Target::At { path, line, column } => {
            let text = text(path)?;
            let written = text.split('\n').nth(*line as usize)?;
            let (start, ns) = header_path(written)?;
            let mut at = start;
            let mut parts = Vec::new();
            for part in ns.split('.') {
                parts.push(part);
                let end = at + utf16_len(part);
                if (at..=end).contains(column) {
                    return Some(parts.join("."));
                }
                at = end + 1;
            }
            None
        }
    }
}

/// The path of a `namespace` or `import` line: where it starts (a UTF-16
/// column) and the path.
fn header_path(line: &str) -> Option<(u32, &str)> {
    let rest = line
        .strip_prefix("namespace ")
        .or_else(|| line.strip_prefix("import "))?;
    let trimmed = rest.trim_start_matches(' ');
    let start = utf16_len(&line[..line.len() - trimmed.len()]);
    let end = trimmed
        .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
        .unwrap_or(trimmed.len());
    let path = &trimmed[..end];
    (!path.is_empty() && path.starts_with(|c: char| c.is_uppercase())).then_some((start, path))
}

/// Where the items in brackets of the `import` that starts `lines` begin
/// with `name`: the line, from the first of `lines`, and the column.
fn imported_as(lines: &[&str], name: &str) -> Vec<(u32, u32)> {
    let mut found = Vec::new();
    let mut inside = false;
    for (i, line) in lines.iter().enumerate() {
        if i > 0 && !inside {
            break;
        }
        // An item starts after a bracket or a comma.
        let mut starts = i > 0;
        let code = line.split("--").next().unwrap_or(line);
        for (at, c) in code.char_indices() {
            match c {
                '(' => (inside, starts) = (true, true),
                ')' => return found,
                ',' => starts = true,
                _ if c.is_whitespace() => {}
                _ => {
                    let after = code[at..].strip_prefix(name);
                    let whole = after.is_some_and(|rest| {
                        !rest.starts_with(|c: char| c.is_alphanumeric() || c == '_' || c == '\'')
                    });
                    if inside && starts && whole {
                        found.push((i as u32, utf16_len(&code[..at])));
                    }
                    starts = false;
                }
            }
        }
    }
    found
}

/// A file's `namespace` line: its line number, the column its path starts
/// at, and the path.
fn namespace_line(text: &str) -> Option<(u32, u32, String)> {
    text.split('\n').enumerate().find_map(|(i, line)| {
        line.starts_with("namespace ")
            .then(|| header_path(line))
            .flatten()
            .map(|(start, path)| (i as u32, start, path.to_string()))
    })
}

/// The rename of namespace `ns` (and the namespaces under it) to have
/// `new` as its last component: its files' `namespace` lines, the `import`
/// lines that name it, every name written qualified by it, and the files
/// whose paths follow their namespaces (`src/Probe/Types.sw` for
/// `Probe.Types`), which move.
fn plan_namespace(
    answers: &Answers,
    text: &dyn Fn(&str) -> Option<String>,
    ns: &str,
    new: &str,
    upper: bool,
) -> Result<RenamePlan, RenameError> {
    let parts: Vec<&str> = ns.split('.').collect();
    let k = parts.len() - 1;
    let old = parts[k].to_string();
    if old == new {
        return Err(RenameError::SameName(old));
    }
    let renamed = match ns.rfind('.') {
        Some(dot) => format!("{}{new}", &ns[..=dot]),
        None => new.to_string(),
    };
    let under = format!("{ns}.");
    let is_under = |name: &str| name == ns || name.starts_with(&under);
    let mut caveats = Vec::new();
    if !upper {
        caveats.push(Caveat {
            at: None,
            message: format!(
                "`{new}` starts with a lowercase letter: a namespace's name starts with an uppercase one"
            ),
        });
    }
    let mut sites: BTreeMap<(Place, Range), String> = BTreeMap::new();
    let mut moves = Vec::new();
    let mut first: Option<Place> = None;
    let mut names = NameMap::default();
    // The `old` component of a path written at `start` on `line`.
    let component = |line: u32, start: u32, path: &str| {
        let column = start
            + (path.split('.').take(k))
                .map(|p| utf16_len(p) + 1)
                .sum::<u32>();
        [line, column, line, column + utf16_len(&old)]
    };
    for (place, file) in answers {
        let Place::Program(path) = place else {
            continue;
        };
        let Some(source) = text(path) else {
            continue;
        };
        let lines: Vec<&str> = source.split('\n').collect();
        if let Some((line, start, declared)) = namespace_line(&source)
            && is_under(&declared)
        {
            sites.insert(
                (place.clone(), component(line, start, &declared)),
                new.to_string(),
            );
            if first.is_none() {
                first = Some(place.clone());
            }
            // A file named after its namespace (`src/Probe/Types.sw` for
            // `Probe.Types`), or in a folder named after it
            // (`src/Trip/Proofs/Order.sw` for `Trip.Proofs`), moves with it.
            if let Some(moved) = moved_path(path, &declared, k, new) {
                moves.push((path.clone(), moved));
            }
        }
        for (i, line) in lines.iter().enumerate() {
            if line.starts_with("import ")
                && let Some((start, imported)) = header_path(line)
            {
                if is_under(imported) {
                    sites.insert(
                        (place.clone(), component(i as u32, start, imported)),
                        new.to_string(),
                    );
                }
                // `import Shop (Spec)`, for `Shop.Spec`.
                if ns.rsplit_once('.').is_some_and(|(p, _)| p == imported) {
                    for (line, column) in imported_as(&lines[i..], &old) {
                        let line = i as u32 + line;
                        let range = [line, column, line, column + utf16_len(&old)];
                        sites.insert((place.clone(), range), new.to_string());
                    }
                }
            }
        }
        // Names written qualified by the namespace: the qualifier's
        // component, where the written name lines up with the full name
        // (not a dot call, `p.sum`).
        for r in &file.refs {
            if r.alias || r.kind == "local" || !r.name.starts_with(&under) {
                continue;
            }
            let Some(line) = lines.get(r.range[2] as usize) else {
                continue;
            };
            let Some(chain) = utf16_slice(line, 0, r.range[3]).map(written_chain) else {
                continue;
            };
            let full: Vec<&str> = r.name.split('.').collect();
            let written: Vec<&str> = chain.split('.').collect();
            let m = written.len();
            if m > full.len() || full[full.len() - m..] != written[..] || full.len() - m > k {
                continue;
            }
            let start = r.range[3] - utf16_len(&chain);
            let column = start
                + (written.iter().take(k - (full.len() - m)))
                    .map(|p| utf16_len(p) + 1)
                    .sum::<u32>();
            sites.insert(
                (
                    place.clone(),
                    [r.range[2], column, r.range[2], column + utf16_len(&old)],
                ),
                new.to_string(),
            );
        }
        for item in &file.outline {
            if matches!(item.kind, "data" | "record" | "interface" | "ability")
                && item.name.starts_with(&under)
            {
                let moved = format!("{renamed}{}", &item.name[ns.len()..]);
                names.types.insert(item.name.clone(), moved);
            }
        }
    }
    let Some(place) = first else {
        return Err(RenameError::NoSuchName(ns.to_string()));
    };
    let edits: Vec<Edit> = sites
        .into_iter()
        .map(|((place, range), new_text)| Edit {
            place,
            range,
            new_text,
        })
        .collect();
    let mut renames = BTreeMap::new();
    renames.insert(ns.to_string(), renamed);
    Ok(RenamePlan {
        old,
        new: new.to_string(),
        name: ns.to_string(),
        kind: "namespace",
        edits,
        promise: Promise::SameMeaningRenamed { renames, names },
        place,
        caveats,
        notes: Vec::new(),
        moves,
    })
}

/// Where file `path` of namespace `declared` goes when the namespace's
/// component `k` is renamed to `new`, if its path follows the namespace:
/// the file's path without `.sw`, or its folder, ends with the namespace's
/// components.
fn moved_path(path: &str, declared: &str, k: usize, new: &str) -> Option<String> {
    let mut segments: Vec<String> = path.split('/').map(str::to_string).collect();
    let parts: Vec<&str> = declared.split('.').collect();
    let n = parts.len();
    let last = segments.len() - 1;
    let stem = segments[last].strip_suffix(".sw")?.to_string();
    let ends_with = |names: &[String]| {
        names.len() >= n
            && names[names.len() - n..]
                .iter()
                .zip(&parts)
                .all(|(a, b)| a == b)
    };
    let mut named = segments.clone();
    named[last] = stem;
    if ends_with(&named) {
        let at = named.len() - n + k;
        named[at] = new.to_string();
        named[last].push_str(".sw");
        return Some(named.join("/"));
    }
    if ends_with(&segments[..last]) {
        let at = last - n + k;
        segments[at] = new.to_string();
        return Some(segments.join("/"));
    }
    None
}

/// The kinds of name rename handles, by what a rename of one edits and
/// promises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    Local,
    /// A function or theorem: its name isn't hashed.
    Def,
    /// A data type, record, interface or ability: its name is hashed, and
    /// its members are named under it.
    Type,
    /// A constructor.
    Ctor,
    /// An ability's operation: a constructor of the ability's data type,
    /// named in lowercase.
    Op,
    /// A field of a record or an interface's method.
    Field,
}

impl Class {
    fn of(kind: &str) -> Option<Class> {
        Some(match kind {
            "local" => Class::Local,
            // A type synonym, `type Row = List Nat`, is a definition.
            "def" | "theorem" | "instance" | "type" | "rules" => Class::Def,
            "data" | "record" | "interface" | "ability" => Class::Type,
            "ctor" => Class::Ctor,
            "op" => Class::Op,
            "field" => Class::Field,
            _ => return None,
        })
    }

    /// What is wrong with the case of a new name, `upper` or not, for this
    /// kind: the parser's rules, as a caveat, since the text can still be
    /// written.
    fn case_caveat(self, kind: &str, upper: bool, new: &str) -> Option<String> {
        let what = match self {
            Class::Local if upper => "where a local is bound it reads as a constructor, not a name",
            Class::Type | Class::Ctor if !upper => "",
            Class::Field | Class::Op if upper => "",
            _ => return None,
        };
        Some(match self {
            Class::Local => format!("`{new}` starts with an uppercase letter, so {what}"),
            Class::Type => format!(
                "`{new}` starts with a lowercase letter: {} {}'s name starts with an uppercase one",
                if kind == "interface" || kind == "ability" {
                    "an"
                } else {
                    "a"
                },
                kind_word(kind)
            ),
            Class::Ctor => format!(
                "`{new}` starts with a lowercase letter: a constructor's name starts with an uppercase one"
            ),
            Class::Op => format!(
                "`{new}` starts with an uppercase letter: an operation's name starts with a lowercase one"
            ),
            _ => format!(
                "`{new}` starts with an uppercase letter: a field's name starts with a lowercase one"
            ),
        })
    }
}

/// `name` with its first letter in lower case, as a branch of an equation
/// through a constructor is named.
fn decapitalized(name: &str) -> String {
    let mut chars = name.chars();
    chars.next().map_or_else(String::new, |first| {
        first.to_lowercase().collect::<String>() + chars.as_str()
    })
}

/// If `after`, the text after a call's head, starts with the named
/// argument `[name := …]`, where `name` starts (in UTF-16 units).
fn named_instance(after: &str, name: &str) -> Option<u32> {
    let rest = after.trim_start_matches(' ').strip_prefix('[')?;
    let at = rest.trim_start_matches(' ');
    let tail = at.strip_prefix(name)?;
    if !tail.trim_start_matches(' ').starts_with(":=") {
        return None;
    }
    Some(utf16_len(&after[..after.len() - at.len()]))
}

/// If `after`, the text after a field's name, is ` = name` and then the
/// end of the field (`,` or `}`), the length of ` = name` in UTF-16 units.
fn pun_value(after: &str, name: &str) -> Option<u32> {
    let rest = after.trim_start_matches(' ').strip_prefix('=')?;
    let rest = rest.trim_start_matches(' ').strip_prefix(name)?;
    let end = rest.trim_start_matches(' ');
    if !(end.starts_with(',') || end.starts_with('}')) {
        return None;
    }
    Some(utf16_len(&after[..after.len() - rest.len()]))
}

/// If the value at `range` of `line` is all that the field `name` of a record
/// is given, `{ name = value }`, where the field's name starts, in UTF-16 units.
/// `(p.name = value, …)` isn't one.
fn punned_field(line: &str, range: Range, name: &str) -> Option<u32> {
    let after = utf16_slice(line, range[3], utf16_len(line))?.trim_start_matches(' ');
    if !(after.starts_with(',') || after.starts_with('}')) {
        return None;
    }
    let before = utf16_slice(line, 0, range[1])?.trim_end_matches(' ');
    let before = before.strip_suffix('=')?.trim_end_matches(' ');
    let before = before.strip_suffix(name)?;
    let around = before.trim_end_matches(' ');
    (around.is_empty() || around.ends_with(['{', ',', '|'])).then(|| utf16_len(before))
}

/// The qualified name `before` ends with: its trailing run of name
/// characters and dots.
fn written_chain(before: &str) -> String {
    let start = before
        .char_indices()
        .rev()
        .take_while(|(_, c)| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '%'))
        .last()
        .map_or(before.len(), |(i, _)| i);
    before[start..].to_string()
}

fn utf16_len(s: &str) -> u32 {
    s.encode_utf16().count() as u32
}

/// The full name of the declaration of `file` that `range` is in.
fn owner_of(file: &FileAnswers, range: Range) -> Option<&str> {
    let at = (range[0], range[1]);
    (file.outline.iter())
        .filter(|i| {
            (i.full_range[0], i.full_range[1]) <= at && at <= (i.full_range[2], i.full_range[3])
        })
        .min_by_key(|i| (i.full_range[2] - i.full_range[0], i.full_range[3]))
        .map(|i| i.name.as_str())
}

/// The full name of the local definition whose name ends at `end` in `text`,
/// under that of the declaration it is in, `owner`: `Shop.total.step.next`
/// for `next` in `step` in `total`. `None` if none has its name there.
fn local_definition(text: &str, end: (u32, u32), owner: &str) -> Option<String> {
    let before = text.split_inclusive('\n').take(end.0 as usize);
    let line_start: usize = before.map(str::len).sum();
    let line = text[line_start..].split('\n').next()?;
    let end = (line_start + utf16_slice(line, 0, end.1)?.len()) as u32;
    let id = SourceMap::new().add(String::new(), text.to_string());
    let tree = stitchwort_syntax::parse_tree(id, text, stitchwort_syntax::DEFAULT_STACK);
    let named = tree.tokens().iter().position(|t| t.span.end == end)?;
    let mut inside = (tree.decls()).find(|decl| decl.token_range().contains(&named));
    let mut full = owner.to_string();
    let mut last = None;
    while let Some(node) = inside {
        if last.is_some() && matches!(node.kind(), NodeKind::Def | NodeKind::Theorem) {
            let keyword = (node.token_range())
                .find(|&i| matches!(tree.tokens()[i].tok, Tok::KwDef | Tok::KwTheorem))?;
            let name = tree.tokens().get(keyword + 1)?;
            full = format!("{full}.{}", &text[name.span.range()]);
            last = Some(keyword + 1);
        }
        last = last.or(Some(usize::MAX));
        inside = (node.children()).find_map(|child| match child {
            Element::Node(child) if child.token_range().contains(&named) => Some(child),
            _ => None,
        });
    }
    (last == Some(named)).then_some(full)
}

/// The part of `line` between UTF-16 columns `from` and `to`.
fn utf16_slice(line: &str, from: u32, to: u32) -> Option<&str> {
    let mut column = 0;
    let (mut start, mut end) = (None, None);
    for (i, c) in line.char_indices() {
        if column == from {
            start = Some(i);
        }
        if column == to {
            end = Some(i);
        }
        column += c.len_utf16() as u32;
    }
    if column == from {
        start = Some(line.len());
    }
    if column == to {
        end = Some(line.len());
    }
    Some(&line[start?..end?])
}

/// Where in `slice` the name `word` starts, if the slice ends with it as a
/// whole name (not the end of a longer one).
fn ends_with_name(slice: &str, word: &str) -> Option<usize> {
    let at = slice.len().checked_sub(word.len())?;
    if !slice.is_char_boundary(at) || &slice[at..] != word {
        return None;
    }
    let before = slice[..at].chars().next_back();
    match before {
        Some(c) if c.is_alphanumeric() || c == '_' || c == '\'' => None,
        _ => Some(at),
    }
}

/// The declaration (or binder) `target` names: where it is declared, its
/// full name and kind.
fn resolve(answers: &Answers, target: &Target) -> Result<(Loc, String, &'static str), RenameError> {
    match target {
        Target::Name(name) => {
            for (place, file) in answers {
                if let Some(item) = file.outline.iter().find(|i| i.name == *name) {
                    return Ok((
                        Loc {
                            place: place.clone(),
                            range: item.range,
                        },
                        name.clone(),
                        item.kind,
                    ));
                }
            }
            // A name only the library declares.
            let in_library = (answers.values().flat_map(|f| &f.refs))
                .any(|r| r.name == *name && matches!(r.target.place, Place::Library(_)));
            if in_library {
                return Err(RenameError::Library(name.clone()));
            }
            Err(RenameError::NoSuchName(name.clone()))
        }
        Target::At { path, line, column } => {
            let nothing = || RenameError::NothingAt {
                path: path.clone(),
                line: *line,
                column: *column,
            };
            let place = Place::Program(path.clone());
            let file = answers.get(&place).ok_or_else(nothing)?;
            let at = (*line, *column);
            if let Some(item) = file
                .outline
                .iter()
                .find(|i| (i.range[0], i.range[1]) <= at && at < (i.range[2], i.range[3]))
            {
                let loc = Loc {
                    place,
                    range: item.range,
                };
                return Ok((loc, item.name.clone(), item.kind));
            }
            if let Some(r) = file.ref_at(*line, *column) {
                return Ok((r.target.clone(), r.name.clone(), r.kind));
            }
            if let Some(r) = file.binder_at(&place, *line, *column) {
                return Ok((r.target, r.name, r.kind));
            }
            Err(nothing())
        }
    }
}
