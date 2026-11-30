//! The edits of a rename (docs/proposals/refactoring.md §1.2, §3.1): given
//! what a checked project's navigation answers say, a target and a new name,
//! the text edits that rename it everywhere and the [`Promise`] to check them
//! against. [`LiveProject::trial`] then says what the edits would break.
//!
//! Covers locals, hypotheses, functions and theorems (R3). Fields,
//! constructors, types and namespaces have hashed names and more places to
//! edit (R7), and are refused with a message saying so.
//!
//! The new name may be written in either case (SW-5345): what a name's case
//! means is up to the parser, so rename adds no convention of its own. It
//! refuses a new name that is not one identifier ([`RenameError::BadName`]),
//! and records as a [`Caveat`] what it can still write but knows won't work
//! (a local named like a constructor) or can't find (a site it can't
//! locate). Callers with a force mode (`--anyway`, "Rename anyway") write
//! the edits regardless and list the caveats.

use std::collections::BTreeMap;

use stitchwort_syntax::{SourceMap, Tok, keywords, lex};

use crate::live::{
    Answers, Edit, LiveProject, Loc, MemberRename, NameMap, Place, Progress, Promise, Scope,
    equation_segment_renamed,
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
    /// itself: every namespace its full name could be in, or the file's for
    /// a position. A position on a use of a declaration from elsewhere
    /// widens the scope to the declaring namespace's once it is resolved,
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
                    scope.namespaces.insert(prefix.clone());
                }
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
            // doesn't use (`[`Shop.step`]`), so no import leads to it:
            // every file outside the scope with a link that could be one.
            let link_end = format!("{}`]", found.old);
            wider.extend(
                (self.paths())
                    .filter(|p| unchecked(p) && self.text(p).is_some_and(|t| t.contains(&link_end)))
                    .map(str::to_string),
            );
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

/// The edits renaming `target` to `new`. `text` gives a project file's text,
/// which the answers' ranges are from.
pub fn plan_rename(
    answers: &Answers,
    text: &dyn Fn(&str) -> Option<String>,
    target: &Target,
    new: &str,
) -> Result<RenamePlan, RenameError> {
    let upper = check_new_name(new)?;
    let (loc, name, kind) = resolve(answers, target)?;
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
    // the type (`GuardId.GuardId`).
    let ctor_name = format!("{name}.{old}");
    let new_type_ctor = (class == Class::Type)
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
                if item.parent.is_none() && item.name.starts_with(&generated_prefix) {
                    under.push((path.clone(), item.name.clone(), item.range));
                }
            }
        }
    }
    for (path, full, range) in under {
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
    {
        // A parameter's default is a declaration of its own, named after
        // both (`span.stop%default`).
        let at = (loc.range[0], loc.range[1]);
        let owner = (file.outline.iter())
            .filter(|i| {
                (i.full_range[0], i.full_range[1]) <= at && at <= (i.full_range[2], i.full_range[3])
            })
            .min_by_key(|i| (i.full_range[2] - i.full_range[0], i.full_range[3]));
        if let Some(owner) = owner {
            renames.insert(
                format!("{}.{old}%default", owner.name),
                format!("{}.{new}%default", owner.name),
            );
        }
    }
    let renamed = match name.rfind('.') {
        Some(dot) => format!("{}{new}", &name[..=dot]),
        None => new.to_string(),
    };
    if matches!(class, Class::Def | Class::Type) {
        renames.insert(name.clone(), renamed.clone());
    }
    let member = |old: &str, new: &str| MemberRename {
        owner: owner.to_string(),
        old: old.to_string(),
        new: new.to_string(),
    };
    let promise = match class {
        Class::Local | Class::Def => Promise::SameMeaning { renames },
        Class::Type => {
            let mut names = NameMap::default();
            names.types.insert(name.clone(), renamed);
            // A constructor named as the type, which only a `new` type has
            // and whose uses are edited with the type's; for any other
            // type, a constructor of the new name would be one the user
            // wrote, so this maps none.
            names.ctors.push(MemberRename {
                owner: name.clone(),
                old: old.clone(),
                new: new.to_string(),
            });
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
    })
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
            "def" | "theorem" => Class::Def,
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
