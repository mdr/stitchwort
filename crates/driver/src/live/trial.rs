//! A trial check of edits (docs/proposals/refactoring.md §3.1): what a
//! refactoring's text edits would do to a checked project, found by
//! checking the edited text, before anyone commits to them.
//!
//! [`LiveProject::trial`] applies the edits, rewinds to the mark before the
//! first namespace they change and checks from there (the namespaces that
//! use the edited ones last, see the module `live`), then compares with the
//! state before: the diagnostics (by file, code and declaration, so those
//! already there stay allowed) and the content hash of every declaration of
//! the edited namespaces and those using them against the refactoring's
//! [`Promise`]. What
//! it finds is a list of problems, not a verdict: the caller refuses the
//! edit when there are any, or applies it anyway and leaves the few
//! problem spots for the user to fix (D3467). Then [`LiveProject::keep`]
//! keeps the checked state, so applying costs no second check, or
//! [`LiveProject::restore`] goes back to the texts before and checks them
//! again (from the check cache, when the session has one).
//!
//! Some edits can't be checked at all, because they might land in the wrong
//! place or the comparison would mean nothing: those are [`Refusal`]s, with
//! no "anyway".

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use stitchwort_core::erase::proof_positions;
use stitchwort_core::hash::{
    ContentHash, Renaming, data_hash, def_hash, proofless_data_hash, proofless_hash,
    renamed_data_hash, renamed_def_hash, type_hash,
};
use stitchwort_core::term::Term;
use stitchwort_core::{DataId, DefId, Ev, Limits};
use stitchwort_elab::marks::Style;
use stitchwort_elab::search::{constants, data_types};
use stitchwort_syntax::{Diagnostic, Severity, Span};

use super::term_diff::{self, DeclTerms, Difference};
use super::{
    LiveProject, NamespaceOutcome, OutlineItem, Place, Progress, Step, lsp_range, syntactic_outline,
};
use crate::declhash::{DeclHash, owner, settled};
use crate::nav::Range;
use crate::project::dependents;
use crate::rewind::Cancelled;

/// A text edit: `range` of the file at `place`, in the text as it is now,
/// becomes `new_text`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit {
    pub place: Place,
    pub range: Range,
    pub new_text: String,
}

/// What a refactoring promises about the meaning of the project
/// (docs/proposals/refactoring.md §3.2).
#[derive(Clone, Debug)]
pub enum Promise {
    /// Every declaration keeps its content hash. Declarations are matched
    /// by position in their namespace, and their names through `renames`
    /// (full names, old to new; a declaration generated from a renamed one,
    /// `f.eq1` or `f.induct`, follows it). What is hashed with such a name,
    /// a partial definition's `f.Request`, is hashed with the old one put back.
    SameMeaning { renames: BTreeMap<String, String> },
    /// As `SameMeaning`, for a rename of data types, constructors, fields
    /// or ability operations, whose names are hashed (data types are
    /// nominal): the declarations after the edit are hashed with `names`
    /// put back ([`stitchwort_core::hash::Renaming`]), and must have the
    /// hashes they had. Declarations are matched as for `SameMeaning`, with
    /// the generated declarations named after a renamed member following
    /// it (`Shape.%Circle%0`, `Sized.%size`).
    SameMeaningRenamed {
        renames: BTreeMap<String, String>,
        names: NameMap,
    },
    /// Every statement stays what it is, and the proofs may change: for
    /// edits to a theorem's proof term that keep its statement (moving a
    /// `∀` variable before the colon turns `:= Nat.addZero` into
    /// `:= n => Nat.addZero n`, another term for the same theorem). A
    /// theorem may have another content hash if its type hash (what the
    /// statement says, whatever the proof) holds. Everything else keeps its
    /// content hash: a definition whose hash moves is a problem, and so is a
    /// theorem whose statement changed. A theorem that uses another only
    /// by its statement keeps its hash when that one is re-proved (rule I).
    /// Matched and renamed as for `SameMeaning`.
    SameStatement { renames: BTreeMap<String, String> },
    /// Only proofs change, inside definitions too: for edits to proofs
    /// written inside definitions (a structure's invariant, a
    /// `Quot.lift`'s respects-proof, a `decreasing` proof). A declaration
    /// may have another content hash if its hash without proofs
    /// (`proofless_hash`: the hash with every proof position left out,
    /// statements kept) holds, so it computes what it did and its
    /// statement says what it did, up to the proofs inside what it
    /// mentions. A theorem's hash without proofs is its statement's. The
    /// kernel still checks every declaration in full: this decides only
    /// which edits a refactoring calls safe. Matched and renamed as for
    /// `SameMeaning`.
    ProofsOnly { renames: BTreeMap<String, String> },
    /// New terms, definitionally equal to the old: for a lint's fix that
    /// writes `xs.toSet` for `Set.fromList xs` (docs/proposals/lint.md
    /// §3.2). A declaration may have another content hash if its type is
    /// the same term (up to proofs, its old ids read by name in the
    /// re-checked environment) and, for a definition, its old and new
    /// bodies are convertible: what `theorem _: old = new := byComputing`
    /// would check, asked of the kernel's conversion directly, since the
    /// old body has no name once the project is re-checked. A theorem's
    /// body is a proof, so for it only the type counts. Declarations that
    /// mention an edited one move with it and are judged the same way.
    /// Matched and renamed as for `SameMeaning`.
    Convertible { renames: BTreeMap<String, String> },
    /// No promise about hashes, only about diagnostics: for a lint's fix
    /// that is right by a theorem rather than by conversion (`xs.isEmpty`
    /// for `xs.length == 0`). Every hash may move; the trial still reports
    /// every new diagnostic, so a proof the edit breaks is caught.
    NoNewDiagnostics,
}

impl Promise {
    fn renames(&self) -> &BTreeMap<String, String> {
        static NONE: BTreeMap<String, String> = BTreeMap::new();
        match self {
            Promise::SameMeaning { renames }
            | Promise::SameMeaningRenamed { renames, .. }
            | Promise::SameStatement { renames }
            | Promise::ProofsOnly { renames }
            | Promise::Convertible { renames } => renames,
            Promise::NoNewDiagnostics => &NONE,
        }
    }

    /// Whether the trial keeps the old terms, to compare them with the new.
    fn keeps_terms(&self) -> bool {
        matches!(
            self,
            Promise::ProofsOnly { .. } | Promise::Convertible { .. }
        )
    }

    /// Whether `now` is what the promise allows for `was`.
    pub(crate) fn keeps(&self, was: &Decl, now: &Decl) -> bool {
        if matches!(self, Promise::NoNewDiagnostics) {
            return true;
        }
        if was.ran_out || now.ran_out {
            return false;
        }
        if was.hash == now.hash {
            return true;
        }
        match (self, &was.statement, &now.statement) {
            (Promise::SameStatement { .. }, Some(a), Some(b)) => {
                a.theorem && b.theorem && a.ty.is_some() && a.ty == b.ty
            }
            (Promise::ProofsOnly { .. }, _, _) => {
                was.proofless.is_some() && was.proofless == now.proofless
            }
            _ => false,
        }
    }

    pub(crate) fn compares_statements(&self) -> bool {
        matches!(
            self,
            Promise::SameStatement { .. } | Promise::ProofsOnly { .. }
        )
    }

    /// The promise of the rename back. Its [`Promise::renaming`] hashes the
    /// project before the edit as it should be after it, for a comparison
    /// where only the side before is at hand.
    pub fn reversed(&self) -> Promise {
        let back = |renames: &BTreeMap<String, String>| -> BTreeMap<String, String> {
            (renames.iter())
                .map(|(old, new)| (new.clone(), old.clone()))
                .collect()
        };
        let members = |members: &[MemberRename]| -> Vec<MemberRename> {
            (members.iter())
                .map(|m| MemberRename {
                    owner: self.renamed(&m.owner),
                    old: m.new.clone(),
                    new: m.old.clone(),
                    style: m.style,
                })
                .collect()
        };
        let mut promise = self.clone();
        match &mut promise {
            Promise::SameMeaning { renames }
            | Promise::SameStatement { renames }
            | Promise::ProofsOnly { renames }
            | Promise::Convertible { renames } => *renames = back(renames),
            Promise::SameMeaningRenamed { renames, names } => {
                *renames = back(renames);
                *names = NameMap {
                    types: back(&names.types),
                    ctors: members(&names.ctors),
                    ops: members(&names.ops),
                    fields: members(&names.fields),
                    segments: (names.segments.iter())
                        .map(|(old, new)| (new.clone(), old.clone()))
                        .collect(),
                };
            }
            Promise::NoNewDiagnostics => {}
        }
        promise
    }

    /// The name map to hash the edited project with, if the promise has
    /// one: by the declarations' names after the edit.
    pub fn renaming(&self) -> Option<Renaming> {
        let owners = |renames: &BTreeMap<String, String>| {
            let mut renaming = Renaming::default();
            for (old, new) in renames {
                // `span.stop%default` stands for the parameter `stop`.
                let param = |name: &str| {
                    let (owner, param) = name.strip_suffix("%default")?.rsplit_once('.')?;
                    Some((owner.to_string(), param.to_string()))
                };
                match (param(old), param(new)) {
                    (Some((_, old)), Some((owner, new))) => renaming.param(&owner, &new, &old),
                    _ => renaming.owner(new, old),
                }
            }
            renaming
        };
        let (mut renaming, names) = match self {
            Promise::SameMeaningRenamed { renames, names } => (owners(renames), names),
            Promise::SameMeaning { renames } => {
                let renaming = owners(renames);
                return (!renaming.is_empty()).then_some(renaming);
            }
            _ => return None,
        };
        for (old, new) in &names.types {
            renaming.data_type(new, old);
        }
        // A derived `Show` prints constructors' and fields' names
        // (`crates/elab/src/derive_show.rs`), so its text changes with
        // them: what it prints is the one thing such a rename changes,
        // which the rename says (`RenamePlan::notes`).
        for m in &names.ctors {
            let owner = self.renamed(&m.owner);
            renaming.ctor(&owner, &m.new, &m.old);
            renaming.shown(&owner, &m.new, &m.old);
        }
        for m in &names.ops {
            let owner = self.renamed(&m.owner);
            renaming.ctor(&owner, &format!("%{}", m.new), &format!("%{}", m.old));
        }
        for m in &names.fields {
            let owner = self.renamed(&m.owner);
            renaming.field(&owner, &m.new, &m.old);
            for open in ["{ ", " { ", ", "] {
                renaming.shown(
                    &owner,
                    &format!("{open}{} = ", m.new),
                    &format!("{open}{} = ", m.old),
                );
            }
        }
        Some(renaming)
    }

    /// The name declaration `old` should have after the edit.
    pub(crate) fn renamed(&self, old: &str) -> String {
        let member = match self {
            Promise::SameMeaningRenamed { names, .. } => names.member_renamed(old),
            _ => None,
        };
        let old = member.as_deref().unwrap_or(old);
        let renames = self.renames();
        // The longest renamed name that `old` is or is under, or is a copy of
        // (`f.step%2`, a local definition in an arm checked in two cases).
        let mut best: Option<(&String, &String)> = None;
        for (from, to) in renames {
            let under = old == from
                || old
                    .strip_prefix(from.as_str())
                    .is_some_and(|rest| rest.starts_with(['.', '%']));
            if under && best.is_none_or(|(b, _)| from.len() > b.len()) {
                best = Some((from, to));
            }
        }
        match best {
            Some((from, to)) => format!("{to}{}", &old[from.len()..]),
            None => old.to_string(),
        }
    }
}

/// The hashed names a rename changes ([`Promise::SameMeaningRenamed`]), by
/// their names before it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NameMap {
    /// Data types (records, interfaces and abilities too), full names, old
    /// to new.
    pub types: BTreeMap<String, String>,
    /// Constructors.
    pub ctors: Vec<MemberRename>,
    /// Ability operations: each is a constructor of the ability's data
    /// type, named `%op` there.
    pub ops: Vec<MemberRename>,
    /// Fields of records, interfaces' methods, and constructors' named
    /// fields.
    pub fields: Vec<MemberRename>,
    /// Segments of generated equations' names, old to new: a branch
    /// through a constructor is named after it in lower case
    /// (`unlink.eq.planned` for `Planned`).
    pub segments: Vec<(String, String)>,
}

/// A member of a data type renamed: `owner` is the data type's full name
/// before the rename, `old` and `new` the member's own names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemberRename {
    pub owner: String,
    pub old: String,
    pub new: String,
    /// How a mark on the data type writes the member's name, if the type
    /// says (`@[json.names "snake_case"]`).
    pub style: Option<Style>,
}

impl NameMap {
    /// The name after the rename of a declaration generated for a renamed
    /// member, named after it: `Shape.%Circle%0` (a constructor's field),
    /// `Pt.x` (a field's projection), `Sized.%size` (a method's).
    fn member_renamed(&self, name: &str) -> Option<String> {
        if let Some(renamed) = self
            .segments
            .iter()
            .find_map(|(old, new)| equation_segment_renamed(name, old, new))
        {
            return Some(renamed);
        }
        let members = (self.ctors.iter().map(|m| (m, false)))
            .chain(self.ops.iter().map(|m| (m, false)))
            .chain(self.fields.iter().map(|m| (m, true)));
        for (m, field) in members {
            let Some(rest) = name
                .strip_prefix(m.owner.as_str())
                .and_then(|r| r.strip_prefix('.'))
            else {
                continue;
            };
            // `Holder.size.update.name`, what an update of one field leaves of
            // another.
            let mut parts: Vec<&str> = rest.split('.').collect();
            if field && parts.len() > 2 && parts[1] == "update" {
                if parts[0] != m.old && parts[2] != m.old {
                    continue;
                }
                for part in [0, 2] {
                    if parts[part] == m.old {
                        parts[part] = &m.new;
                    }
                }
                return Some(format!("{}.{}", m.owner, parts.join(".")));
            }
            let (component, after) = match rest.find('.') {
                Some(dot) => rest.split_at(dot),
                None => (rest, ""),
            };
            let renamed = if component == m.old {
                m.new.clone()
            } else if let Some(tail) = component
                .strip_prefix('%')
                .and_then(|c| c.strip_prefix(m.old.as_str()))
                .filter(|tail| tail.is_empty() || tail.starts_with('%'))
            {
                format!("%{}{tail}", m.new)
            } else if let Some(parts) = component.strip_prefix('%')
                && let Some(renamed) = mark_part_renamed(parts, m, field)
            {
                renamed
            } else {
                continue;
            };
            return Some(format!("{}.{renamed}{after}", m.owner));
        }
        None
    }
}

/// A mark's generated name for a member (`%json%field%owner`, or
/// `%json%field%Circle%radius` for a constructor's field), given without
/// its first `%`, after the rename `m`: a field is its last part, a
/// constructor any part after the mark's own two. `None` if it names
/// neither.
fn mark_part_renamed(parts: &str, m: &MemberRename, field: bool) -> Option<String> {
    let mut parts: Vec<&str> = parts.split('%').collect();
    if parts.len() < 3 {
        return None;
    }
    let last = parts.len() - 1;
    let mut changed = false;
    for (i, part) in parts.iter_mut().enumerate().skip(2) {
        if *part == m.old && (!field || i == last) {
            *part = &m.new;
            changed = true;
        }
    }
    changed.then(|| format!("%{}", parts.join("%")))
}

/// `name` with segment `old` of its equation branch renamed to `new`, if
/// it is a generated equation's name (`f.eq2.planned`, `f.eq.some.planned`)
/// with that segment after its `eq` or `eqK` one.
pub fn equation_segment_renamed(name: &str, old: &str, new: &str) -> Option<String> {
    let mut parts: Vec<&str> = name.split('.').collect();
    let eq = (parts.iter().enumerate().skip(1)).find_map(|(i, p)| {
        p.strip_prefix("eq")
            .is_some_and(|d| d.chars().all(|c| c.is_ascii_digit()))
            .then_some(i)
    })?;
    let mut changed = false;
    for part in &mut parts[eq + 1..] {
        if *part == old {
            *part = new;
            changed = true;
        }
    }
    changed.then(|| parts.join("."))
}

/// Why edits can't be checked. None of these can be applied anyway: the
/// edits might land in the wrong place, or there's nothing to compare them
/// with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The project hasn't finished checking: the edits may miss uses in the
    /// namespaces not checked yet, and there is no "before" to compare with.
    NotChecked,
    /// The project can't be checked at all (a file without a namespace
    /// line, an import cycle).
    CantCheck,
    /// A file of the project doesn't parse: the positions the edits were
    /// made from may be from older text.
    Unparsed { path: String, range: Range },
    /// An edit is to a library file, which is never changed here.
    Library { path: String },
    /// An edit doesn't fit the file's text (a file not in the project, a
    /// range past its end, two edits overlapping).
    BadEdit { path: String, reason: &'static str },
}

/// A diagnostic the edited project has and the project before didn't.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NewDiagnostic {
    pub path: String,
    pub range: Range,
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    /// The declaration it's in, as named in its namespace, if it's in one.
    pub declaration: Option<String>,
}

/// A declaration that still checks but means something else: its content
/// hash isn't the one the promise says. No diagnostic will ever point at
/// it, so the trial does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChangedMeaning {
    pub namespace: String,
    /// As named in its namespace, after the edit.
    pub name: String,
    /// Where it's declared in the edited text, if that is known.
    pub path: Option<String>,
    pub range: Option<Range>,
    /// Another declaration whose meaning changed that this one uses, if
    /// any: then this one may have changed only because of it. Those
    /// without one are where to look first.
    pub uses: Option<String>,
    /// The theorems whose proof changed (and whose statement held) that
    /// this declaration mentions and that mention it back, itself or
    /// through a declaration generated from them (`t.%match1`): they are in
    /// its group, whose hash covers every member's body, so one of these
    /// may be why it moved. By full name.
    pub reproved: Vec<String>,
    /// Under [`Promise::ProofsOnly`]: the first place its old and new terms
    /// differ outside proof positions, when it has one.
    pub difference: Option<Difference>,
    /// A hash of it, before or after, ran out, or (under the convertible
    /// promise) the comparison of its new term with the old did, so it can't
    /// be told whether it changed: reported as a problem rather than
    /// assumed kept.
    pub undecided: bool,
}

/// A [`ChangedMeaning`] in the user's words ([`Problems::changed_told`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToldChange<'a> {
    pub change: &'a ChangedMeaning,
    /// The declaration as the user knows it: for what a mark such as `@[json]`
    /// generated, the type that has the mark.
    pub name: String,
    /// [`ChangedMeaning::uses`], named the same way.
    pub uses: Option<String>,
    pub message: String,
}

/// A file of the library that would load more of the library than it did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AddedLoads {
    pub path: String,
    /// The files it would load too, itself or through another.
    pub files: Vec<String>,
}

/// What the edits would break.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Problems {
    pub diagnostics: Vec<NewDiagnostic>,
    /// Those that use none of the others first.
    pub changed: Vec<ChangedMeaning>,
    /// Only a trial of the library's own files looks for these.
    pub loads: Vec<AddedLoads>,
}

impl Problems {
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn len(&self) -> usize {
        self.diagnostics.len() + self.changed.len() + self.loads.len()
    }

    /// Each problem in plain words, for `doing` (`renaming `h` to `n``):
    /// "renaming `h` to `n` would change what `step` means
    /// (src/Day05.sw, line 12)".
    pub fn describe(&self, doing: &str) -> Vec<String> {
        self.describe_renamed(doing, None)
    }

    /// [`Self::describe`] for a rename of the members in `names`. What a
    /// mark such as `@[json]` generated for a type is spoken of as the
    /// type's and the mark's, in one line for all of it; with `names`, a
    /// renamed field or constructor of that type is named as the key or
    /// tag that would change, with the attribute that keeps it.
    pub fn describe_renamed(&self, doing: &str, names: Option<&NameMap>) -> Vec<String> {
        let mut out = Vec::new();
        for d in &self.diagnostics {
            let what = match d.severity {
                Severity::Error => "an error",
                _ => "a warning",
            };
            let line = d.range[0] + 1;
            let at = match &d.declaration {
                Some(decl) => format!("in `{decl}` ({}, line {line})", d.path),
                None => format!("in {}, line {line}", d.path),
            };
            out.push(format!("{doing} would cause {what} {at}: {}", d.message));
        }
        let changed = self.changed_told(doing, names);
        out.extend(changed.into_iter().map(|told| told.message));
        for l in &self.loads {
            out.push(format!("{doing} {}", l.describe()));
        }
        out
    }

    /// The changed meanings as [`Self::describe_renamed`] tells them, one for
    /// each message: all that a mark generated for a type is one, by the
    /// type's name.
    pub fn changed_told(&self, doing: &str, names: Option<&NameMap>) -> Vec<ToldChange<'_>> {
        use stitchwort_elab::marks::Mark;
        let short = |full: &str| full.rsplit('.').next().unwrap_or(full).to_string();
        let written = |name: &str| {
            Mark::generated_for(name)
                .map_or(name, |(_, ty)| ty)
                .to_string()
        };
        let mut marked: Vec<(&str, &str)> = Vec::new();
        let mut out = Vec::new();
        for c in &self.changed {
            let mut tell = |message: String| {
                out.push(ToldChange {
                    change: c,
                    name: written(&c.name),
                    uses: c.uses.as_deref().map(written),
                    message,
                });
            };
            let at = match (&c.path, &c.range) {
                (Some(path), Some(range)) => format!(" ({path}, line {})", range[0] + 1),
                _ => format!(" (in `{}`)", c.namespace),
            };
            if let Some((mark, ty)) = Mark::generated_for(&c.name) {
                if marked.contains(&(mark.name, ty)) {
                    continue;
                }
                marked.push((mark.name, ty));
                // A mark with no attribute for a name has nothing to keep it.
                let names = names.filter(|_| !mark.rename.is_empty());
                let member = names.and_then(|names| {
                    // `ty` is as named in its namespace, an owner in full.
                    let full = format!("{}.{ty}", c.namespace);
                    let of = |ms: &'_ [MemberRename]| {
                        (ms.iter().find(|m| m.owner == ty || m.owner == full)).map(|m| {
                            let written = |name: &String| {
                                m.style.map_or_else(|| name.clone(), |s| s.write(name))
                            };
                            (written(&m.old), written(&m.new))
                        })
                    };
                    of(&names.fields)
                        .map(|m| (m, "key", "field"))
                        .or_else(|| of(&names.ctors).map(|m| (m, "tag", "constructor")))
                });
                let ty = short(ty);
                tell(match member {
                    Some(((old, new), what, member)) => format!(
                        "{doing} would change what `@[{mark}]` writes and reads for `{ty}`{at}: the \
                         {what} `{old}` would become `{new}`; to keep it, write \
                         `@[{attr} \"{old}\"]` before the {member} first, and the rename then \
                         changes only the name",
                        mark = mark.name,
                        attr = mark.rename,
                    ),
                    None => format!(
                        "{doing} would change what `@[{}]` writes and reads for `{ty}`{at}",
                        mark.name
                    ),
                });
                continue;
            }
            let because = match &c.uses {
                Some(other) => match Mark::generated_for(other) {
                    Some((mark, ty)) => format!(
                        ", because it uses what `@[{}]` writes and reads for `{}`",
                        mark.name,
                        short(ty)
                    ),
                    None => format!(", because it uses `{other}`"),
                },
                None => String::new(),
            };
            if c.undecided {
                tell(format!(
                    "{doing}: can't tell whether `{}` still means the same{at}: it ran out of steps (a hash of it, or comparing it with the old term)",
                    c.name
                ));
                continue;
            }
            let differs = match &c.difference {
                Some(d) => format!(
                    "; the first difference is at {} (`{}` → `{}`)",
                    d.at, d.old, d.new
                ),
                None => String::new(),
            };
            tell(format!(
                "{doing} would change what `{}` means{at}{because}{differs}",
                c.name
            ));
        }
        out
    }
}

impl AddedLoads {
    /// "would make List/Sum.sw load Int/Range.sw too".
    pub fn describe(&self) -> String {
        format!(
            "would make {} load {} too",
            self.path,
            self.files.join(", ")
        )
    }
}

impl Refusal {
    /// Whether the edits can still be written without the trial (a forced
    /// rename, SW-5345): nothing was checked, but the text is coherent. Not
    /// so for edits to a library file, which is never changed here, or
    /// edits that don't fit the text; nor while the project is still being
    /// checked, when the answers the edits come from are incomplete.
    pub fn overridable(&self) -> bool {
        matches!(self, Refusal::CantCheck | Refusal::Unparsed { .. })
    }

    /// The refusal in plain words, for `doing` (`renaming `h` to `n``).
    pub fn describe(&self, doing: &str) -> String {
        match self {
            Refusal::NotChecked => {
                format!("can't check {doing} yet: the project is still being checked")
            }
            Refusal::CantCheck => {
                format!("can't check {doing}: the project has errors that stop it being checked")
            }
            Refusal::Unparsed { path, range } => format!(
                "can't check {doing}: `{path}` doesn't parse (line {})",
                range[0] + 1
            ),
            Refusal::Library { path } => format!(
                "{doing} would change `{path}`, which is in the standard library and can't be changed here"
            ),
            Refusal::BadEdit { path, reason } => {
                format!("can't check {doing}: the edits don't fit `{path}` ({reason})")
            }
        }
    }
}

/// A trial that ran: its problems, and what [`LiveProject::restore`] needs
/// to undo it. Dropping it is the same as [`LiveProject::keep`].
#[derive(Debug)]
#[must_use = "keep or restore the trial"]
pub struct Trial {
    pub problems: Problems,
    /// Under [`Promise::SameStatement`]: the theorems (full names) whose
    /// proof changed and whose statement held, accepted. Empty under the
    /// other promises.
    pub proofs_changed: Vec<String>,
    /// Under [`Promise::ProofsOnly`]: the definitions and data types (full
    /// names) whose hash moved and whose hash without proofs held,
    /// accepted. Empty under the other promises.
    pub proofs_only: Vec<String>,
    /// The edited files' texts before.
    before: BTreeMap<String, String>,
}

#[derive(Debug)]
pub enum TrialOutcome {
    Refused(Vec<Refusal>),
    Checked(Trial),
}

/// A declaration's hash, by kind and position in its namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Id {
    Data(usize),
    Def(usize),
}

/// A namespace's declarations as checked: (full name, hash), datas then
/// definitions, in the order they were added.
struct Hashed {
    outcome: NamespaceOutcome,
    decls: Vec<Decl>,
}

/// A declaration as the trial compares it.
pub(crate) struct Decl {
    pub(crate) name: String,
    pub(crate) hash: Option<ContentHash>,
    /// Only when the promise compares statements, and for definitions.
    pub(crate) statement: Option<Statement>,
    /// The hash without proofs, only when the promise compares statements.
    pub(crate) proofless: Option<ContentHash>,
    /// Some hash of it ran out of steps or stack (its `None` is then not
    /// "not final"): the promise can't be judged, so it is never kept.
    pub(crate) ran_out: bool,
    /// The definition's type and body, only on the "before" side of a
    /// proofs-only trial, for saying where an edit first differs.
    pub(crate) terms: Option<DeclTerms>,
    /// A data type's terms, kept like `terms`.
    pub(crate) data_terms: Option<term_diff::DataTerms>,
    /// A theorem, so its statement alone is what it means.
    pub(crate) theorem: bool,
    /// A helper the elaborator lifted out of a declaration (a `match`'s):
    /// its name isn't its own, and doesn't say which helper it is across
    /// an edit.
    pub(crate) lifted: bool,
    /// The names of the lifted helpers it reaches, through other helpers
    /// too: what its hash, and a comparison of its terms, cover with it.
    pub(crate) helpers: BTreeSet<String>,
}

pub(crate) struct Statement {
    pub(crate) theorem: bool,
    /// `None` while something its type mentions isn't final.
    pub(crate) ty: Option<ContentHash>,
}

/// A lint a file of the project has, at the level the project gives it.
#[derive(Clone, Debug)]
pub struct LintFinding {
    pub path: String,
    pub range: Range,
    pub lint: &'static stitchwort_elab::lint::Lint,
    pub level: stitchwort_elab::lint::Level,
    /// What the fix needs besides the text
    /// (`stitchwort_elab::lint::fix_data`).
    pub data: Option<String>,
}

/// An error the project has, with where it is.
#[derive(Clone, Debug)]
pub struct ErrorFound {
    pub path: String,
    pub range: Range,
    pub code: String,
    pub message: String,
}

/// A diagnostic as plain data: (path, range), and the rest.
struct Placed<'a> {
    path: String,
    range: Range,
    diagnostic: &'a Diagnostic,
}

impl LiveProject {
    /// Every declaration of the project as checked, with its hashes:
    /// datas then definitions, namespace by namespace in checking order.
    pub fn declaration_hashes(&self) -> Vec<DeclHash> {
        self.declaration_hashes_renamed(None)
    }

    /// [`Self::declaration_hashes`], the content hashes with the names of
    /// `renaming` put back.
    pub fn declaration_hashes_renamed(&self, renaming: Option<&Renaming>) -> Vec<DeclHash> {
        let hashed = self.hashes(|_, _| true, true, false, renaming);
        let g = &self.session.elab.ev();
        let mut out = Vec::new();
        for step in &self.steps {
            let Some(h) = hashed.get(&step.name) else {
                continue;
            };
            // Datas, then the step's definitions in order.
            let defs = (0..step.datas.len())
                .map(|_| None)
                .chain(step.defs.clone().map(Some));
            for (decl, def) in h.decls.iter().zip(defs) {
                let mut listed = DeclHash::from_decl(decl);
                if let Some(i) = def {
                    listed.uses = crate::declhash::def_uses(g, i);
                    listed.statement_uses = crate::declhash::def_statement_uses(g, i);
                }
                out.push(listed);
            }
        }
        out
    }

    /// What each definition of the project mentions in its type and body,
    /// by full name (without hashing anything, unlike
    /// [`Self::declaration_hashes`]). Kept until the next step.
    pub fn declaration_uses(&self) -> Rc<super::DeclarationUses> {
        if let Some(uses) = &*self.uses_cache.borrow() {
            return uses.clone();
        }
        let g = &self.session.elab.ev();
        let uses: BTreeMap<String, Vec<String>> = (0..g.env.defs().len())
            .map(|i| {
                (
                    g.env.defs()[i].path().to_string(),
                    crate::declhash::def_uses(g, i),
                )
            })
            .collect();
        let uses = Rc::new(uses);
        *self.uses_cache.borrow_mut() = Some(uses.clone());
        uses
    }

    /// The lints the project's files have now, at the levels its
    /// `stitchwort.yaml` gives them: those `off`, and those in a file
    /// `lint: exclude:` lists, left out.
    pub fn lint_findings(&self) -> Vec<LintFinding> {
        let config = self.config.as_deref().and_then(|text| {
            crate::project::parse_config(
                stitchwort_syntax::SourceMap::new().add("stitchwort.yaml", text),
                "stitchwort.yaml",
                text,
            )
            .ok()
        });
        let lints = config.map(|c| c.lint).unwrap_or_default();
        let mut out = Vec::new();
        for placed in self.placed_diagnostics() {
            let d = placed.diagnostic;
            let Some(lint) = stitchwort_elab::lint::by_code(d.code) else {
                continue;
            };
            let level = lints.levels.get(lint.code).copied().unwrap_or(lint.level);
            if level == stitchwort_elab::lint::Level::Off
                || lints.excluded(&placed.path)
                || !self.texts.contains_key(&placed.path)
            {
                continue;
            }
            out.push(LintFinding {
                path: placed.path,
                range: placed.range,
                lint,
                level,
                data: stitchwort_elab::lint::fix_data(d),
            });
        }
        out
    }

    /// The errors (not warnings or hints) of what has been checked, in the
    /// project's files or in `stitchwort.yaml`. A namespace with an error has
    /// no lints, so none of its fixes can be found.
    pub fn errors(&self) -> Vec<ErrorFound> {
        self.placed_diagnostics()
            .into_iter()
            .filter(|p| p.diagnostic.severity == Severity::Error)
            .map(|p| ErrorFound {
                path: p.path,
                range: p.range,
                code: p.diagnostic.code.to_string(),
                message: p.diagnostic.message.clone(),
            })
            .collect()
    }

    /// [`LiveProject::errors`] as `check` prints them (the code, the source
    /// lines, the notes), in the same order. `color` as for
    /// [`crate::render::render`].
    pub fn errors_rendered(&self, color: bool) -> Vec<String> {
        self.placed_diagnostics()
            .into_iter()
            .filter(|p| p.diagnostic.severity == Severity::Error)
            .map(|p| crate::render::render(&self.session.sources, p.diagnostic, color))
            .collect()
    }

    /// Whether `lint: exclude:` in the project's `stitchwort.yaml` lists
    /// the file at `path`.
    pub fn lint_excluded(&self, path: &str) -> bool {
        self.config.as_deref().is_some_and(|text| {
            crate::project::parse_config(
                stitchwort_syntax::SourceMap::new().add("stitchwort.yaml", text),
                "stitchwort.yaml",
                text,
            )
            .is_ok_and(|c| c.lint.excluded(path))
        })
    }

    /// The namespace the file at `path` declares, if it parsed with one.
    pub fn namespace_of(&self, path: &str) -> Option<&str> {
        if self.sketched_only.contains(path) {
            let (name, _) = self.sketches.get(path)?.namespace.as_ref()?;
            return Some(name.text.as_str());
        }
        let parsed = self.parsed.get(path)?;
        Some(parsed.module.namespace.as_ref()?.path.text.as_str())
    }

    /// Where the environment is: (data types, definitions).
    pub(super) fn env_sizes(&self) -> (usize, usize) {
        let env = &self.session.elab.kernel.env;
        (env.datas().len(), env.defs().len())
    }

    /// Checks the project with `edits` applied and compares it with the
    /// project now, which must be fully checked. Unless refused, the edits
    /// stay applied and checked until [`LiveProject::restore`]. Cancelled
    /// through the session's flag, the texts are put back as they were and
    /// the project is left to check them again ([`LiveProject::step`]).
    pub fn trial(&mut self, edits: &[Edit], promise: &Promise) -> Result<TrialOutcome, Cancelled> {
        let refusals = self.refusals(edits);
        if !refusals.is_empty() {
            return Ok(TrialOutcome::Refused(refusals));
        }
        let edited = match self.edited_texts(edits) {
            Ok(edited) => edited,
            Err(refusal) => return Ok(TrialOutcome::Refused(vec![refusal])),
        };
        // What is compared: the diagnostics of every namespace, and the
        // hashes of the declarations of the namespaces with an edited file
        // and those that use them. The others keep their declarations, so
        // their hashes can't differ.
        let affected: BTreeSet<String> = {
            let analysis = self.analysis.as_ref().expect("checked");
            self.steps
                .iter()
                .filter(|s| s.files.iter().any(|(p, _)| edited.contains_key(p)))
                .flat_map(|s| dependents(analysis, &s.name))
                .collect()
        };
        // Under the proofs-only and convertible promises, keep the old terms
        // too: the rewind below forgets them, a refusal says where they
        // first differ, and conversion compares them with the new.
        let terms = promise.keeps_terms();
        let hashes_before = self.hashes(
            |_, name| affected.contains(name),
            promise.compares_statements(),
            terms,
            None,
        );
        let diagnostics_before = self.diagnostic_keys(promise);
        let reordered = (self.session.elab).reordered_by(|ability| promise.renamed(ability));

        let mut before = BTreeMap::new();
        for (path, text) in edited {
            let old = self
                .texts
                .get(&path)
                .cloned()
                .expect("an edited file is in the project");
            before.insert(path.clone(), old);
            self.set_text(&path, Some(text));
        }
        let compared = self.check_and_compare(
            &affected,
            reordered,
            diagnostics_before,
            &hashes_before,
            promise,
        );
        let Ok((problems, accepted)) = compared else {
            for (path, text) in before {
                self.set_text(&path, Some(text));
            }
            return Err(Cancelled);
        };
        Ok(TrialOutcome::Checked(Trial {
            problems,
            proofs_changed: accepted.theorems,
            proofs_only: accepted.others,
            before,
        }))
    }

    /// Checks the edited project, and compares it with what it was. Where the
    /// rename moves abilities in the rows (`reordered`), the meanings are
    /// compared with each of them where it was, as the terms hold a row's order,
    /// and the project is then checked again as it will be.
    fn check_and_compare(
        &mut self,
        affected: &BTreeSet<String>,
        reordered: BTreeMap<String, String>,
        diagnostics_before: DiagnosticKeys,
        hashes_before: &BTreeMap<String, Hashed>,
        promise: &Promise,
    ) -> Result<(Problems, Accepted), Cancelled> {
        let twice = !reordered.is_empty();
        self.session.elab.options.row_names = reordered;
        let checked = self.finish_fresh(affected);
        self.session.elab.options.row_names.clear();
        checked?;
        let mut problems = Problems {
            diagnostics: self.new_diagnostics(diagnostics_before.clone()),
            changed: Vec::new(),
            loads: Vec::new(),
        };
        let mut accepted = Accepted::default();
        if self.fatal.is_empty() {
            (problems.changed, accepted) = self.changed_meaning(hashes_before, promise);
        }
        if twice {
            let first = self.steps.iter().position(|s| affected.contains(&s.name));
            self.rewind_to(first.unwrap_or(0));
            self.dirty = true;
            self.finish_fresh(affected)?;
            // What fails only with the abilities where they were was compared
            // with nothing, so that is a problem too.
            let now = self.new_diagnostics(diagnostics_before);
            if !now.is_empty() {
                problems.diagnostics = now;
            }
        }
        Ok((problems, accepted))
    }

    /// [`Self::finish`], where every one of the `affected` namespaces is
    /// elaborated again: a fill ahead may take the whole lot at once, as
    /// `check --jobs` does.
    fn finish_fresh(&mut self, affected: &BTreeSet<String>) -> Result<(), Cancelled> {
        self.expect_fresh = affected.clone();
        let finished = self.finish();
        self.expect_fresh.clear();
        finished
    }

    /// Keeps a trial's edits, as checked.
    pub fn keep(&mut self, trial: Trial) {
        drop(trial);
    }

    /// Puts back the texts from before a trial, and checks them again. The
    /// diagnostics and answers are then those from before the trial.
    /// Cancelled, the texts are back but not all checked yet: stepping the
    /// project finishes it.
    pub fn restore(&mut self, trial: Trial) -> Result<(), Cancelled> {
        for (path, text) in trial.before {
            self.set_text(&path, Some(text));
        }
        self.finish()
    }

    fn finish(&mut self) -> Result<(), Cancelled> {
        while let Progress::Checked { .. } = self.step()? {}
        Ok(())
    }

    /// Why `edits` can't be checked, if they can't.
    fn refusals(&self, edits: &[Edit]) -> Vec<Refusal> {
        if !self.fatal.is_empty() {
            return vec![Refusal::CantCheck];
        }
        if self.pending() || self.analysis.is_none() {
            return vec![Refusal::NotChecked];
        }
        let mut out = Vec::new();
        let mut library = BTreeSet::new();
        for edit in edits {
            if let Place::Library(path) = &edit.place
                && library.insert(path.clone())
            {
                out.push(Refusal::Library { path: path.clone() });
            }
        }
        // Only a file of a namespace in the scope can use what the edits
        // change; one outside it that doesn't parse is no reason to refuse.
        let checked: BTreeSet<&str> = self.steps.iter().map(|s| s.name.as_str()).collect();
        for (path, parsed) in &self.parsed {
            if self
                .namespace_of(path)
                .is_some_and(|ns| !checked.contains(ns))
            {
                continue;
            }
            if let Some(error) = parsed.errors.first() {
                let range = error.labels.first().map_or([0; 4], |l| {
                    lsp_range(&parsed.text, l.span.start as usize, l.span.end as usize)
                });
                out.push(Refusal::Unparsed {
                    path: path.clone(),
                    range,
                });
            }
        }
        out
    }

    /// The texts of the files `edits` change, edited, without a trial: for
    /// a forced rename that could not be checked.
    pub fn edited_files(&self, edits: &[Edit]) -> Result<BTreeMap<String, String>, Refusal> {
        if let Some(path) = edits.iter().find_map(|e| match &e.place {
            Place::Library(path) => Some(path.clone()),
            Place::Program(_) => None,
        }) {
            return Err(Refusal::Library { path });
        }
        self.edited_texts(edits)
    }

    /// The texts of the files `edits` change, edited.
    fn edited_texts(&self, edits: &[Edit]) -> Result<BTreeMap<String, String>, Refusal> {
        apply_edits(edits, &|path| self.texts.get(path).cloned())
    }

    /// The declarations `step` added that are its namespace's own, datas
    /// then definitions: not the library's. A library file a namespace
    /// needs is loaded while it is checked, so its declarations are among
    /// the step's; but which step loads one depends on what was checked
    /// before (or answered by the check cache), so it differs between a
    /// trial's before and after, and no edit to the project can change
    /// what it means (SW-5417). A declaration under the namespace's name is
    /// always its own; one outside it is the library's if the library
    /// declares it, or a name it is generated under (`Std.List.foo.%match1`).
    fn own_ids(&self, step: &Step) -> Vec<Id> {
        let g = &self.session.elab.ev();
        let elab = &self.session.elab;
        let own = |name: &str| {
            let under = name
                .strip_prefix(step.name.as_str())
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'));
            under
                || !(name.match_indices('.').map(|(i, _)| &name[..i]))
                    .chain(std::iter::once(name))
                    .any(|prefix| elab.library_declares(prefix))
        };
        (step.datas.clone())
            .filter(|&i| own(g.env.datas()[i].path()))
            .map(Id::Data)
            .chain(
                (step.defs.clone())
                    .filter(|&i| own(g.env.defs()[i].path()))
                    .map(Id::Def),
            )
            .collect()
    }

    /// The hashes of the declarations of the steps `wanted` picks, by
    /// namespace.
    fn hashes(
        &self,
        wanted: impl Fn(usize, &str) -> bool,
        statements: bool,
        terms: bool,
        renaming: Option<&Renaming>,
    ) -> BTreeMap<String, Hashed> {
        let g = &self.session.elab.ev();
        let _op = g.machine.budget.operation(self.session.elab.options.limits);
        let lifted = self.session.elab.lifted_helpers();
        let mut out = BTreeMap::new();
        for (k, step) in self.steps.iter().enumerate() {
            if !wanted(k, &step.name) {
                continue;
            }
            let mut decls = Vec::new();
            let ids = self.own_ids(step);
            for i in ids.iter().filter_map(|id| match id {
                Id::Data(i) => Some(*i),
                Id::Def(_) => None,
            }) {
                let mut ran_out = false;
                let hash = match renaming {
                    Some(r) => settled(renamed_data_hash(g, DataId(i), r), &mut ran_out),
                    None => settled(data_hash(g, DataId(i)), &mut ran_out),
                };
                let proofless = statements
                    .then(|| settled(proofless_data_hash(g, DataId(i)), &mut ran_out))
                    .flatten();
                decls.push(Decl {
                    name: g.env.datas()[i].path().to_string(),
                    hash,
                    statement: None,
                    proofless,
                    ran_out,
                    terms: None,
                    data_terms: terms.then(|| term_diff::DataTerms::of(g, DataId(i))),
                    theorem: false,
                    lifted: false,
                    helpers: BTreeSet::new(),
                });
            }
            for i in ids.iter().filter_map(|id| match id {
                Id::Def(i) => Some(*i),
                Id::Data(_) => None,
            }) {
                let mut ran_out = false;
                let hash = match renaming {
                    Some(r) => settled(renamed_def_hash(g, DefId(i), r), &mut ran_out),
                    None => settled(def_hash(g, DefId(i)), &mut ran_out),
                };
                let statement = statements.then(|| Statement {
                    theorem: g.env.defs()[i].theorem(),
                    ty: settled(type_hash(g, DefId(i)), &mut ran_out),
                });
                let proofless = statements
                    .then(|| settled(proofless_hash(g, DefId(i)), &mut ran_out))
                    .flatten();
                let terms = terms.then(|| DeclTerms::of(g, &lifted, i));
                decls.push(Decl {
                    name: g.env.defs()[i].path().to_string(),
                    hash,
                    statement,
                    proofless,
                    ran_out,
                    terms,
                    data_terms: None,
                    theorem: g.env.defs()[i].theorem(),
                    lifted: lifted.contains(&i),
                    helpers: lifted_reach(g, &lifted, i),
                });
            }
            out.insert(
                step.name.clone(),
                Hashed {
                    outcome: step.outcome,
                    decls,
                },
            );
        }
        out
    }

    /// Every diagnostic of the project now, with where it is.
    fn placed_diagnostics(&self) -> Vec<Placed<'_>> {
        let all: Box<dyn Iterator<Item = &Diagnostic>> = if self.fatal.is_empty() {
            Box::new(self.steps.iter().flat_map(|s| &s.diagnostics))
        } else {
            Box::new(self.fatal.iter())
        };
        all.map(|d| {
            let (path, range) = match d.labels.first() {
                Some(label) => self.locate(label.span),
                None => ("stitchwort.yaml".to_string(), [0; 4]),
            };
            Placed {
                path,
                range,
                diagnostic: d,
            }
        })
        .collect()
    }

    /// The file (path within the project) and range of `span` of the
    /// session.
    fn locate(&self, span: Span) -> (String, Range) {
        let file = self.session.sources.get(span.file);
        let root = format!("{}/", self.project);
        let path = file.name.strip_prefix(&root).unwrap_or(&file.name);
        let range = lsp_range(&file.text, span.start as usize, span.end as usize);
        (path.to_string(), range)
    }

    /// The declaration of the file at `path` that `range` is in, as named
    /// in its namespace: the last top-level one to start before it (the
    /// outline from syntax has only the names' ranges; a definition's
    /// equations follow its signature).
    fn declaration_at(&self, outlines: &mut Outlines, path: &str, range: Range) -> Option<String> {
        let (namespace, items) = outlines.of(self, path)?;
        let start = |r: Range| (r[0], r[1]);
        items
            .iter()
            .filter(|item| item.parent.is_none() && start(item.full_range) <= start(range))
            .max_by_key(|item| start(item.full_range))
            .map(|item| short(namespace, &item.name))
    }

    /// The diagnostics now, each as (path, code, declaration after the
    /// promise's renames), with how many there are of each.
    fn diagnostic_keys(&self, promise: &Promise) -> DiagnosticKeys {
        let mut outlines = Outlines::default();
        let mut keys = BTreeMap::new();
        for placed in self.placed_diagnostics() {
            let decl = self
                .declaration_at(&mut outlines, &placed.path, placed.range)
                .map(|short_name| {
                    let namespace = outlines.namespace(&placed.path).unwrap_or_default();
                    short(
                        &promise.renamed(&namespace),
                        &promise.renamed(&full(&namespace, &short_name)),
                    )
                });
            *keys
                .entry((placed.path, placed.diagnostic.code, decl))
                .or_insert(0) += 1;
        }
        keys
    }

    /// The diagnostics now that aren't among `before` (by file, code and
    /// declaration, counting each).
    fn new_diagnostics(&self, mut before: DiagnosticKeys) -> Vec<NewDiagnostic> {
        let mut outlines = Outlines::default();
        let mut out = Vec::new();
        for placed in self.placed_diagnostics() {
            let d = placed.diagnostic;
            if d.code == "E-USES-FAILED" {
                // Says only that something used has errors, and those are
                // listed themselves.
                continue;
            }
            if d.code == stitchwort_elab::lint::UNUSED_IMPORT {
                // An edit that drops the last use of an imported name leaves
                // the import unneeded, not the program broken: the import's
                // own fix is offered next time, as any lint's.
                continue;
            }
            if d.severity == Severity::Hint
                && stitchwort_elab::lint::by_code(d.code).is_some_and(|l| l.fix.is_some())
            {
                // A hint whose lint has a fix is a suggestion the next round
                // of fixes applies (`.text ∈ earlier` after the membership
                // fix is a method-section site), not a break in the code the
                // edit wrote.
                continue;
            }
            let declaration = self.declaration_at(&mut outlines, &placed.path, placed.range);
            let key = (placed.path.clone(), d.code, declaration.clone());
            match before.get_mut(&key) {
                Some(n) if *n > 0 => *n -= 1,
                _ => out.push(NewDiagnostic {
                    path: placed.path,
                    range: placed.range,
                    severity: d.severity,
                    code: d.code,
                    message: d.message.clone(),
                    declaration,
                }),
            }
        }
        out
    }

    /// The declarations whose hash isn't what `promise` says, comparing the
    /// namespaces `before` has that were checked cleanly then and now. A
    /// namespace with errors now has them among the new diagnostics.
    fn changed_meaning(
        &self,
        before: &BTreeMap<String, Hashed>,
        promise: &Promise,
    ) -> (Vec<ChangedMeaning>, Accepted) {
        let renaming = (promise.renaming()).filter(|r| r.is_of(self.session.elab.ev().env));
        let now = self.hashes(
            |_, name| {
                before.contains_key(name) || before.keys().any(|k| promise.renamed(k) == name)
            },
            promise.compares_statements(),
            false,
            renaming.as_ref(),
        );
        let g = &self.session.elab.ev();
        // The re-checked ids, by name: an edit that adds or removes a
        // declaration shifts the ids after it.
        let new_ids = term_diff::NewIds::of(g, self.session.elab.lifted_helpers());
        let limits = self.session.elab.options.limits;
        // (namespace, full name, the declaration now, if there is one, and
        // where its terms first differ outside proofs).
        let mut changed: Vec<(String, String, Option<Id>, Option<Difference>)> = Vec::new();
        // Declarations with a hash that ran out, on either side, by their
        // name after the edit.
        let mut undecided: BTreeSet<String> = BTreeSet::new();
        // Declarations whose hash moved and the promise allows.
        let mut accepted: Vec<String> = Vec::new();
        // Those of them that aren't theorems.
        let mut others: Vec<String> = Vec::new();
        // Every accepted declaration, generated ones included.
        let mut accepted_ids: BTreeMap<Id, String> = BTreeMap::new();
        // What each changed declaration is, by its name after the edit.
        let mut kinds: BTreeMap<String, Kind> = BTreeMap::new();
        // The lifted helpers the accepted declarations reach.
        let mut accepted_helpers: BTreeSet<String> = BTreeSet::new();
        // Declarations whose conversion with the old term ran out of steps:
        // undecided, not known to differ (SW-5219).
        let ran_out_converting: std::cell::RefCell<BTreeSet<String>> = Default::default();
        let keeps = |was: &Decl, now: &Decl, id: Id| {
            promise.keeps(was, now)
                || (matches!(promise, Promise::Convertible { .. })
                    && !was.ran_out
                    && !now.ran_out
                    && (match convertible_definition(g, &new_ids, was, id, limits) {
                        term_diff::Verdict::Convertible => true,
                        term_diff::Verdict::NotConvertible => same_data(g, &new_ids, was, id),
                        term_diff::Verdict::RanOut => {
                            ran_out_converting.borrow_mut().insert(now.name.clone());
                            false
                        }
                    }))
        };
        for step in &self.steps {
            // A renamed namespace is compared with itself under its old
            // name.
            let was = before.get(&step.name).or_else(|| {
                (before.iter())
                    .find(|(name, _)| promise.renamed(name) == step.name)
                    .map(|(_, hashed)| hashed)
            });
            let (Some(was), Some(is)) = (was, now.get(&step.name)) else {
                continue;
            };
            if was.outcome != NamespaceOutcome::Checked || is.outcome != NamespaceOutcome::Checked {
                continue;
            }
            let ids = self.own_ids(step);
            let expected: Vec<(String, &Decl)> = was
                .decls
                .iter()
                .map(|decl| (promise.renamed(&decl.name), decl))
                .collect();
            undecided.extend(
                (expected
                    .iter()
                    .filter(|(_, d)| d.ran_out)
                    .map(|(n, _)| n.clone()))
                .chain(
                    is.decls
                        .iter()
                        .filter(|d| d.ran_out)
                        .map(|d| d.name.clone()),
                ),
            );
            let same_names = expected.len() == is.decls.len()
                && expected.iter().zip(&is.decls).all(|(e, i)| e.0 == i.name);
            if same_names {
                for ((exp, decl), id) in expected.iter().zip(&is.decls).zip(&ids) {
                    if !keeps(exp.1, decl, *id) {
                        kinds.insert(decl.name.clone(), Kind::of(Some(exp.1), Some(decl)));
                        changed.push((
                            step.name.clone(),
                            decl.name.clone(),
                            Some(*id),
                            definition_difference(g, &new_ids, exp.1, *id),
                        ));
                    } else if exp.1.hash != decl.hash {
                        accepted_helpers.extend(Kind::of(Some(exp.1), Some(decl)).helpers);
                        accepted.push(decl.name.clone());
                        if !is_theorem(decl) {
                            others.push(decl.name.clone());
                        }
                        accepted_ids.insert(*id, decl.name.clone());
                    }
                }
                continue;
            }
            // The declarations moved, or some appeared or went: match by
            // name, and what has no match changed.
            let was_by_name: BTreeMap<&str, &Decl> =
                expected.iter().map(|(n, d)| (n.as_str(), *d)).collect();
            let is_names: BTreeSet<&str> = is.decls.iter().map(|d| d.name.as_str()).collect();
            for (decl, id) in is.decls.iter().zip(&ids) {
                let was = was_by_name.get(decl.name.as_str()).copied();
                match was {
                    Some(was) if keeps(was, decl, *id) => {
                        if was.hash != decl.hash {
                            accepted_helpers.extend(Kind::of(Some(was), Some(decl)).helpers);
                            accepted.push(decl.name.clone());
                            if !is_theorem(decl) {
                                others.push(decl.name.clone());
                            }
                            accepted_ids.insert(*id, decl.name.clone());
                        }
                    }
                    _ => {
                        kinds.insert(decl.name.clone(), Kind::of(was, Some(decl)));
                        let difference =
                            was.and_then(|was| definition_difference(g, &new_ids, was, *id));
                        changed.push((step.name.clone(), decl.name.clone(), Some(*id), difference));
                    }
                }
            }
            for (name, decl) in &expected {
                if !is_names.contains(name.as_str()) {
                    kinds.insert(name.clone(), Kind::of(Some(decl), None));
                    changed.push((step.name.clone(), name.clone(), None, None));
                }
            }
        }
        // What the source declares, by full name: a declaration it doesn't
        // was generated by the elaborator (`f.eq1`, `f.%match1`).
        // Made only if asked: it reads the syntax of every file.
        let declared = std::cell::OnceCell::new();
        let where_declared = || declared.get_or_init(|| self.declared_at());
        let names: BTreeSet<String> = changed.iter().map(|c| c.1.clone()).collect();
        let under = |name: &str, owner: &str| {
            name.len() > owner.len()
                && name.starts_with(owner)
                && name.as_bytes()[owner.len()] == b'.'
        };
        // Generated from one of `owners`: not declared by the source, and
        // named under it. A user's `Grid.step` is never generated.
        let generated = |name: &str, owners: &BTreeSet<String>| {
            !where_declared().by_name.contains_key(name)
                && owners.iter().any(|owner| under(name, owner))
        };
        let accepted_names: BTreeSet<String> = accepted.iter().cloned().collect();
        // A changed declaration generated from a re-proved theorem is part
        // of its proof: the cones below go through it.
        for (_, name, id, _) in &changed {
            if let Some(id) = id
                && generated(name, &accepted_names)
            {
                accepted_ids.insert(*id, name.clone());
            }
        }
        // Which changed declarations aren't one more problem. A lifted
        // helper is judged with what reaches it, below. Another declaration
        // generated from a changed one (`f.eq1`, `f.%go`) is that one's
        // problem already. A theorem generated from an accepted one says
        // what its statement says about it (`f.eq1` follows `f`'s new
        // body); anything else generated from an accepted declaration is a
        // problem of its own (SW-5263).
        let kind = |name: &str| kinds.get(name).cloned().unwrap_or_default();
        changed.retain(|(_, name, _, _)| {
            let kind = kind(name);
            kind.lifted
                || !(generated(name, &names) || (kind.theorem && generated(name, &accepted_names)))
        });
        // A changed lifted helper is covered by a declaration that reaches
        // it: an accepted one's hash, or its comparison, which reads every
        // helper by its terms, never by name (SW-5263); a changed one is the
        // problem itself. A helper nothing compared reaches is a problem.
        let mut covered = accepted_helpers;
        for (_, name, _, _) in &changed {
            if !kind(name).lifted {
                covered.extend(kind(name).helpers);
            }
        }
        changed.retain(|(_, name, _, _)| !kind(name).lifted || !covered.contains(name));
        let generated_or_lifted = |name: &str| {
            generated(name, &accepted_names) || kinds.get(name).is_some_and(|k| k.lifted)
        };
        accepted.retain(|name| !generated_or_lifted(name));
        others.retain(|name| !generated_or_lifted(name));
        let other_names: BTreeSet<&String> = others.iter().collect();
        accepted.retain(|name| !other_names.contains(name));
        let ids: BTreeMap<Id, &str> = changed
            .iter()
            .filter_map(|(_, name, id, _)| Some(((*id)?, name.as_str())))
            .collect();
        let mentioned = |i: usize| -> BTreeSet<Id> {
            let def = &g.env.defs()[i];
            let mut terms = vec![def.ty()];
            terms.extend(def.body().map(|b| b.as_ref()));
            terms
                .into_iter()
                .flat_map(|t| {
                    let defs = constants(t).into_iter().map(|d| Id::Def(d.0));
                    let datas = data_types(t).into_iter().map(Id::Data);
                    defs.chain(datas).collect::<Vec<_>>()
                })
                .collect()
        };
        let mut out: Vec<ChangedMeaning> = changed
            .iter()
            .map(|(namespace, name, id, difference)| {
                let used: BTreeSet<Id> = match id {
                    Some(Id::Def(i)) => mentioned(*i),
                    _ => BTreeSet::new(),
                };
                // What it mentions, and what the declarations generated from
                // it do (a recursive definition's `decreasing` proofs).
                let own = |i: usize| {
                    let path = g.env.defs()[i].path();
                    path.len() > name.len()
                        && path.starts_with(name.as_str())
                        && path.as_bytes()[name.len()] == b'.'
                };
                let mut reach = used.clone();
                let mut todo: Vec<usize> = used
                    .iter()
                    .filter_map(|u| match u {
                        Id::Def(i) if own(*i) => Some(*i),
                        _ => None,
                    })
                    .collect();
                let mut seen: BTreeSet<usize> = BTreeSet::new();
                while let Some(i) = todo.pop() {
                    if !seen.insert(i) {
                        continue;
                    }
                    let more = mentioned(i);
                    todo.extend(more.iter().filter_map(|u| match u {
                        Id::Def(j) if own(*j) => Some(*j),
                        _ => None,
                    }));
                    reach.extend(more);
                }
                let uses = reach
                    .iter()
                    .filter(|u| Some(**u) != *id)
                    .filter_map(|u| ids.get(u))
                    .find(|other| !other.starts_with(&format!("{name}.")))
                    .map(|other| short(namespace, other));
                // The re-proved theorems in its group: those it mentions
                // that it is mentioned back by (or by what is generated
                // from them).
                let reproved: BTreeSet<String> = accepted_ids
                    .iter()
                    .filter(|(theorem, _)| used.contains(*theorem))
                    .filter(|(_, theorem_name)| {
                        let theorem = owner(theorem_name);
                        accepted_ids.iter().any(|(part, part_name)| {
                            owner(part_name) == theorem
                                && matches!(part, Id::Def(i) if (*id).is_some_and(|id| mentioned(*i).contains(&id)))
                        })
                    })
                    .map(|(_, theorem_name)| owner(theorem_name).to_string())
                    .collect();
                let reproved: Vec<String> = reproved.into_iter().collect();
                let (path, range) = match where_declared().find(name) {
                    Some((path, range)) => (Some(path), Some(range)),
                    None => (None, None),
                };
                ChangedMeaning {
                    namespace: namespace.clone(),
                    name: short(namespace, name),
                    path,
                    range,
                    uses,
                    reproved,
                    difference: difference.clone(),
                    undecided: undecided.contains(name) || ran_out_converting.borrow().contains(name),
                }
            })
            .collect();
        out.sort_by_key(|c| c.uses.is_some());
        (
            out,
            Accepted {
                theorems: accepted,
                others,
            },
        )
    }

    /// Where each declaration of the project's files is declared, by full
    /// name, from their syntax.
    fn declared_at(&self) -> Declarations {
        let mut by_name = BTreeMap::new();
        for path in self.parsed.keys() {
            let parsed = self.syntax(path).expect("a file of the project");
            for item in syntactic_outline(&parsed, None) {
                by_name.insert(item.name, (path.clone(), item.range));
            }
        }
        Declarations { by_name }
    }
}

/// How many diagnostics there are of each file, code and declaration.
type DiagnosticKeys = BTreeMap<(String, &'static str, Option<String>), usize>;

/// The declarations whose hash moved as the promise allows: theorems whose
/// proof changed, and (under [`Promise::ProofsOnly`]) the others.
#[derive(Default)]
struct Accepted {
    theorems: Vec<String>,
    others: Vec<String>,
}

/// The names of the lifted helpers definition `id` reaches, through other
/// helpers too.
fn lifted_reach(g: &Ev, lifted: &BTreeSet<usize>, id: usize) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut todo = vec![id];
    while let Some(i) = todo.pop() {
        let def = &g.env.defs()[i];
        let terms = std::iter::once(def.ty()).chain(def.body().map(|b| b.as_ref()));
        for (t, _) in terms.flat_map(|t| t.subterms()) {
            if let Term::Def(d) = t
                && lifted.contains(&d.0)
                && d.0 < g.env.defs().len()
                && seen.insert(d.0)
            {
                out.insert(g.env.defs()[d.0].path().to_string());
                todo.push(d.0);
            }
        }
    }
    out
}

/// What a changed declaration is, from its old and new versions.
#[derive(Clone, Default)]
struct Kind {
    /// A lifted helper on either side.
    lifted: bool,
    /// A theorem on every side it has.
    theorem: bool,
    /// The lifted helpers it reaches on either side.
    helpers: BTreeSet<String>,
}

impl Kind {
    fn of(was: Option<&Decl>, now: Option<&Decl>) -> Self {
        let sides = || was.into_iter().chain(now);
        Kind {
            lifted: sides().any(|d| d.lifted),
            theorem: sides().all(|d| d.theorem),
            helpers: sides().flat_map(|d| d.helpers.iter().cloned()).collect(),
        }
    }
}

fn is_theorem(decl: &Decl) -> bool {
    decl.statement.as_ref().is_some_and(|s| s.theorem)
}

/// Where definition `id`'s old and new type or body first differ outside
/// proof positions, if `was` kept its terms (a proofs-only trial) and the
/// declaration is a definition.
fn definition_difference(
    g: &Ev,
    ids: &term_diff::NewIds,
    was: &Decl,
    id: Id,
) -> Option<Difference> {
    let Id::Def(i) = id else {
        return None;
    };
    let old = was.terms.as_ref()?;
    let def = &g.env.defs()[i];
    let new_proof = proof_positions(g, DefId(i)).is_some_and(|positions| positions.result);
    // A declaration whose result is a proof is its type alone without
    // proofs: its body is a proof, so a difference there isn't one.
    let old_body = (!old.proof_result).then_some(old.body.as_deref()).flatten();
    let new_body = (!new_proof)
        .then(|| def.body().map(|body| body.as_ref()))
        .flatten();
    term_diff::declaration(g, old, old_body, def.ty(), new_body, ids)
}

/// Under [`Promise::Convertible`]: whether data type `id` has the terms
/// `was` had outside proofs, so that its hash moved only with something it
/// mentions. That doesn't leave it unchecked: what it mentions is compared
/// as a declaration of its own, and refused if it changed.
fn same_data(g: &Ev, ids: &term_diff::NewIds, was: &Decl, id: Id) -> bool {
    let (Id::Data(i), Some(old)) = (id, was.data_terms.as_ref()) else {
        return false;
    };
    term_diff::same_data(g, old, DataId(i), ids)
}

/// Under [`Promise::Convertible`]: whether definition `id` is the one
/// `was` was, up to conversion. A data type is [`same_data`] or not.
fn convertible_definition(
    g: &Ev,
    ids: &term_diff::NewIds,
    was: &Decl,
    id: Id,
    limits: Limits,
) -> term_diff::Verdict {
    let (Id::Def(i), Some(old)) = (id, was.terms.as_ref()) else {
        return term_diff::Verdict::NotConvertible;
    };
    let def = &g.env.defs()[i];
    let proof_result = proof_positions(g, DefId(i)).is_some_and(|positions| positions.result);
    term_diff::convertible(
        g,
        old,
        def.ty(),
        def.body().map(|body| body.as_ref()),
        proof_result,
        ids,
        limits,
    )
}

struct Declarations {
    by_name: BTreeMap<String, (String, Range)>,
}

impl Declarations {
    /// Where `name` is declared, or the declaration it was generated from
    /// (`f` for `f.eq1`).
    fn find(&self, name: &str) -> Option<(String, Range)> {
        let mut name = name;
        loop {
            if let Some(found) = self.by_name.get(name) {
                return Some(found.clone());
            }
            name = &name[..name.rfind('.')?];
        }
    }
}

/// The syntactic outline of each file asked about, made once.
#[derive(Default)]
struct Outlines {
    by_path: BTreeMap<String, Option<(String, Vec<OutlineItem>)>>,
}

impl Outlines {
    fn of(&mut self, project: &LiveProject, path: &str) -> Option<(&str, &[OutlineItem])> {
        let entry = self.by_path.entry(path.to_string()).or_insert_with(|| {
            let parsed = project.syntax(path)?;
            let namespace = parsed.module.namespace.as_ref()?.path.text.clone();
            Some((namespace, syntactic_outline(&parsed, None)))
        });
        entry
            .as_ref()
            .map(|(n, items)| (n.as_str(), items.as_slice()))
    }

    fn namespace(&self, path: &str) -> Option<String> {
        self.by_path.get(path)?.as_ref().map(|(n, _)| n.clone())
    }
}

/// `name` as named in `namespace`.
fn short(namespace: &str, name: &str) -> String {
    name.strip_prefix(namespace)
        .and_then(|n| n.strip_prefix('.'))
        .unwrap_or(name)
        .to_string()
}

/// `name`, named in `namespace`, in full.
fn full(namespace: &str, name: &str) -> String {
    if namespace.is_empty() {
        name.to_string()
    } else {
        format!("{namespace}.{name}")
    }
}

/// The texts of the program's files that `edits` change, edited. `text` gives
/// each as it is.
pub fn apply_edits(
    edits: &[Edit],
    text: &dyn Fn(&str) -> Option<String>,
) -> Result<BTreeMap<String, String>, Refusal> {
    let mut texts: BTreeMap<&str, String> = BTreeMap::new();
    let mut by_file: BTreeMap<&str, Vec<(usize, usize, &str)>> = BTreeMap::new();
    for edit in edits {
        let path = match &edit.place {
            Place::Program(path) => path,
            Place::Library(path) => return Err(Refusal::Library { path: path.clone() }),
        };
        let bad = |reason| Refusal::BadEdit {
            path: path.clone(),
            reason,
        };
        if !texts.contains_key(path.as_str()) {
            let read = text(path).ok_or_else(|| bad("not a file of the project"))?;
            texts.insert(path, read);
        }
        let text = &texts[path.as_str()];
        let [l1, c1, l2, c2] = edit.range;
        let start = offset_of(text, l1, c1).ok_or_else(|| bad("a range outside the text"))?;
        let end = offset_of(text, l2, c2).ok_or_else(|| bad("a range outside the text"))?;
        if end < start {
            return Err(bad("a range that ends before it starts"));
        }
        by_file
            .entry(path)
            .or_default()
            .push((start, end, &edit.new_text));
    }
    let mut out = BTreeMap::new();
    for (path, mut edits) in by_file {
        edits.sort_by_key(|&(start, end, _)| (start, end));
        if edits.windows(2).any(|w| w[1].0 < w[0].1) {
            return Err(Refusal::BadEdit {
                path: path.to_string(),
                reason: "two edits overlap",
            });
        }
        let mut text = texts.remove(path).expect("read above");
        for (start, end, new) in edits.into_iter().rev() {
            text.replace_range(start..end, new);
        }
        out.insert(path.to_string(), text);
    }
    Ok(out)
}

/// The byte offset of a position (UTF-16 columns) in `text`, if it is in
/// it: an edit at a position past a line's end or the text's is from some
/// other text.
fn offset_of(text: &str, line: u32, character: u32) -> Option<usize> {
    let start = if line == 0 {
        0
    } else {
        text.match_indices('\n').nth(line as usize - 1)?.0 + 1
    };
    let rest = &text[start..];
    let line_text = &rest[..rest.find('\n').unwrap_or(rest.len())];
    let mut column = 0;
    for (i, c) in line_text.char_indices() {
        if column == character {
            return Some(start + i);
        }
        column += c.len_utf16() as u32;
    }
    (column == character).then_some(start + line_text.len())
}
