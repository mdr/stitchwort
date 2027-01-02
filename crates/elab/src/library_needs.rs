//! The library declarations that the proofs of `arithmetic` and `algebra`
//! apply by name, and what to say when one isn't there.
//!
//! The library is read at run time, so it can be from another version than
//! the compiler. A session with the standard library asks for all of these as
//! it starts ([`LibraryIndex::missing_for_proofs`]), whether or not their
//! files will be loaded, so that a library without one is refused before
//! anything in a program is blamed for it. The built-ins the compiler knows by
//! identity have the same check (`registry::check_library_declares_all`).
//!
//! `scan_tests` keeps [`FOR_PROOFS`] equal to the names `omega/library.rs` and
//! `ring.rs` ask for.

use std::collections::BTreeSet;

use stitchwort_syntax::ast::FailedKind;
use stitchwort_syntax::{Diagnostic, Kind, Severity, Span};

use crate::check::Ctx;
use crate::library::{IndexedFile, LibraryIndex, LoadState};
use crate::module::{Ref, decl_refs};
use crate::project::{SourceUnit, grouped};
use crate::scope::Resolved;
use crate::{Elaborator, Global};

/// Every library name `omega/library.rs` and `ring.rs` can't do without.
const FOR_PROOFS: &[&str] = &[
    "Std.And.left",
    "Std.And.right",
    "Std.Bool.andFalseElim",
    "Std.Bool.andFalseLeft",
    "Std.Bool.andFalseRight",
    "Std.Bool.andIntro",
    "Std.Bool.andLeft",
    "Std.Bool.andRight",
    "Std.Bool.decEq",
    "Std.Bool.falseOfNotTrue",
    "Std.Bool.inspect",
    "Std.Bool.notFalse",
    "Std.Bool.notOfFalse",
    "Std.Bool.notOfTrue",
    "Std.Bool.notTrue",
    "Std.Bool.orElim",
    "Std.Bool.orFalseIntro",
    "Std.Bool.orFalseLeft",
    "Std.Bool.orFalseRight",
    "Std.Bool.orLeft",
    "Std.Bool.orRight",
    "Std.CommutativeRing.mul",
    "Std.CommutativeRing.neg",
    "Std.Decidable.and",
    "Std.Decidable.elimProof",
    "Std.Decidable.ifAndBranch",
    "Std.Decidable.ifAndIntro",
    "Std.Decidable.ifAndTest",
    "Std.Decidable.ifNotAndBranch",
    "Std.Decidable.ifNotAndIntro",
    "Std.Decidable.ifNotAndTest",
    "Std.Decidable.ifOrFalseBranch",
    "Std.Decidable.ifOrFalseTest",
    "Std.Decidable.not",
    "Std.Decidable.notNotOf",
    "Std.Decidable.or",
    "Std.Fin.ofNatLt",
    "Std.Fin.toNat",
    "Std.Fin.toNatLt",
    "Std.Fin.toNatOfNatLt",
    "Std.Int.compareOfLe",
    "Std.Int.compareOfLess",
    "Std.Int.compareOfMore",
    "Std.Int.decEq",
    "Std.Int.divAddMod",
    "Std.Int.leOfCompare",
    "Std.Int.lessOfCompare",
    "Std.Int.memRangeBounds",
    "Std.Int.memRangeFrom",
    "Std.Int.memRangeFromOf",
    "Std.Int.memRangeOf",
    "Std.Int.modLtAbs",
    "Std.Int.modNonneg",
    "Std.Int.moreOfCompare",
    "Std.Int.mulAssoc",
    "Std.Int.mulComm",
    "Std.Int.natAbsDichotomy",
    "Std.Int.neZeroOfNatAbs",
    "Std.Int.notMemRange",
    "Std.Int.notMemRangeFrom",
    "Std.Int.range",
    "Std.Int.rangeFrom",
    "Std.Int.subNatNat",
    "Std.Int.subNatNatFrom",
    "Std.Int.toNat",
    "Std.Int.toNatCases",
    "Std.List.Any",
    "Std.List.Mem",
    "Std.List.memRangeBounds",
    "Std.List.memRangeFrom",
    "Std.List.memRangeFromOf",
    "Std.List.memRangeOf",
    "Std.List.memStepRangeBounds",
    "Std.List.notMemRange",
    "Std.List.notMemRangeFrom",
    "Std.List.range",
    "Std.List.rangeFrom",
    "Std.List.stepRange",
    "Std.Nat.compareOfLe",
    "Std.Nat.compareOfLess",
    "Std.Nat.compareOfMore",
    "Std.Nat.decEq",
    "Std.Nat.divFuelBound",
    "Std.Nat.divFuelLe",
    "Std.Nat.divFuelZero",
    "Std.Nat.leAddLeft",
    "Std.Nat.leOfCompare",
    "Std.Nat.leRefl",
    "Std.Nat.leqFalse",
    "Std.Nat.leqFalseOfLess",
    "Std.Nat.lessOfCompare",
    "Std.Nat.max",
    "Std.Nat.min",
    "Std.Nat.modCases",
    "Std.Nat.moreOfCompare",
    "Std.Nat.mulAssoc",
    "Std.Nat.mulComm",
    "Std.Nat.succNotZero",
    "Std.Neg.sub",
    "Std.Omega.Cert.Cases",
    "Std.Omega.Cert.Close",
    "Std.Omega.Cert.Split",
    "Std.Omega.Cert.Then",
    "Std.Omega.Env.MkEnv",
    "Std.Omega.Fact.FEq",
    "Std.Omega.Fact.FIEq",
    "Std.Omega.Fact.FILe",
    "Std.Omega.Fact.FILt",
    "Std.Omega.Fact.FINe",
    "Std.Omega.Fact.FINotLe",
    "Std.Omega.Fact.FINotLt",
    "Std.Omega.Fact.FLe",
    "Std.Omega.Fact.FMax",
    "Std.Omega.Fact.FMin",
    "Std.Omega.Fact.FNe",
    "Std.Omega.Fact.FNotLe",
    "Std.Omega.Fact.FSub",
    "Std.Omega.Fact.holds",
    "Std.Omega.Goal.GILe",
    "Std.Omega.Goal.GILt",
    "Std.Omega.Goal.GINotLe",
    "Std.Omega.Goal.GINotLt",
    "Std.Omega.Goal.GLe",
    "Std.Omega.Goal.GVoid",
    "Std.Omega.ITerm.IAdd",
    "Std.Omega.ITerm.IMulLeft",
    "Std.Omega.ITerm.IMulRight",
    "Std.Omega.ITerm.INeg",
    "Std.Omega.ITerm.INegSucc",
    "Std.Omega.ITerm.IOfNat",
    "Std.Omega.ITerm.ISubNat",
    "Std.Omega.ITerm.IV",
    "Std.Omega.NTerm.MulLeft",
    "Std.Omega.NTerm.MulRight",
    "Std.Omega.NTerm.NAdd",
    "Std.Omega.NTerm.NLit",
    "Std.Omega.NTerm.NSucc",
    "Std.Omega.NTerm.NV",
    "Std.Omega.Row.MkRow",
    "Std.Omega.Step.Combine",
    "Std.Omega.Step.Divide",
    "Std.Omega.Step.Input",
    "Std.Omega.Step.NatNonneg",
    "Std.Omega.Step.NegGoal",
    "Std.Omega.check",
    "Std.Omega.prove",
    "Std.Omega.proveEq",
    "Std.Omega.proveIntEq",
    "Std.Or.elim",
    "Std.Ordering.decEq",
    "Std.Ring.Env.MkEnv",
    "Std.Ring.NExpr.NAdd",
    "Std.Ring.NExpr.NAtom",
    "Std.Ring.NExpr.NMul",
    "Std.Ring.NExpr.NNum",
    "Std.Ring.NExpr.NSucc",
    "Std.Ring.NExpr.poly",
    "Std.Ring.REnv.MkREnv",
    "Std.Ring.RExpr.RAdd",
    "Std.Ring.RExpr.RAtom",
    "Std.Ring.RExpr.RMul",
    "Std.Ring.RExpr.RNat",
    "Std.Ring.RExpr.RNeg",
    "Std.Ring.RExpr.ROne",
    "Std.Ring.RExpr.RPow",
    "Std.Ring.RExpr.RSub",
    "Std.Ring.RExpr.RZero",
    "Std.Ring.RExpr.poly",
    "Std.Ring.ZExpr.ZAdd",
    "Std.Ring.ZExpr.ZAtom",
    "Std.Ring.ZExpr.ZMul",
    "Std.Ring.ZExpr.ZNeg",
    "Std.Ring.ZExpr.ZNegSucc",
    "Std.Ring.ZExpr.ZOfNat",
    "Std.Ring.ZExpr.ZSub",
    "Std.Ring.ZExpr.poly",
    "Std.Ring.flipIn",
    "Std.Ring.flipInt",
    "Std.Ring.flipNat",
    "Std.Ring.prove",
    "Std.Ring.proveInt",
    "Std.Ring.proveIntWith",
    "Std.Ring.proveNat",
    "Std.Ring.proveNatWith",
    "Std.Ring.proveWith",
    "Std.Ring.scaleIn",
    "Std.Ring.scaleInt",
    "Std.Ring.scaleNat",
    "Std.Ring.subNat",
    "Std.Sub.add",
];

/// How many names, or files, a message lists before it counts the rest.
const LISTED: usize = 3;

impl LibraryIndex {
    /// What the proofs of `arithmetic` and `algebra` apply that no file of the
    /// library declares.
    pub fn missing_for_proofs(&self) -> Vec<&'static str> {
        (FOR_PROOFS.iter().copied())
            .filter(|name| self.owner(name).is_none())
            .collect()
    }

    /// `missing` ([`LibraryIndex::missing_for_proofs`]) as the message of the
    /// error that refuses the library.
    pub fn missing_message(&self, missing: &[&str]) -> String {
        format!(
            "it doesn't declare {}, which the proofs of `arithmetic` and `algebra` use",
            listed(missing.iter().map(|name| format!("`{name}`")).collect())
        )
    }

    /// The library files, by index, that write the name of one of `missing`,
    /// in code or in a comment.
    fn writing(&self, missing: &[&str]) -> BTreeSet<usize> {
        (self.files.iter().enumerate().skip(1))
            .filter(|(_, file)| {
                (missing.iter())
                    .any(|name| writes_name(&file.text, name.strip_prefix("Std.").unwrap_or(name)))
            })
            .map(|(f, _)| f)
            .collect()
    }

    /// The keys of the names that `file`, which has a syntax error, seems to
    /// declare and the library lacks: those of the declarations the parser
    /// gave up on, and the name after the first word of any line at the
    /// margin, for a declaration it didn't take for one (`theorm Nat.zero`).
    fn lost_names(&self, file: &IndexedFile) -> BTreeSet<String> {
        let refused = (file.module().failed.iter())
            .filter(|failed| failed.kind != FailedKind::Test)
            .map(|failed| failed.name.text.as_str());
        let headers = (file.text.lines())
            .filter(|line| line.starts_with(char::is_alphabetic))
            .filter_map(|line| {
                let mut words = line.split_whitespace();
                let first = words.next()?;
                if matches!(first, "import" | "namespace" | "test") {
                    return None;
                }
                words.map(|word| word.trim_end_matches(':')).find(|word| {
                    word.starts_with(char::is_alphabetic)
                        && (word.chars())
                            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.'))
                })
            });
        (refused.chain(headers).map(in_std))
            .filter(|key| self.owner(key).is_none())
            .collect()
    }

    /// For someone in the middle of renaming one of `missing`: the files that
    /// still write its old name.
    pub fn still_written(&self, missing: &[&str]) -> Option<String> {
        let files: Vec<String> = (self.writing(missing).into_iter())
            .map(|f| format!("`std/{}`", self.files[f].path))
            .collect();
        (!files.is_empty()).then(|| {
            format!(
                "still written in {}: if you renamed or removed it, change it there and in the \
                 compiler (`crates/elab/src`) too",
                listed(files)
            )
        })
    }
}

impl Elaborator {
    /// The library's own errors from lacking `missing`, by loading the files
    /// that write those names: what someone in the middle of renaming one is
    /// looking for. Empty if they load, or if a proof there couldn't be made
    /// for want of the same names, which says nothing about the file; and if a
    /// file doesn't parse, since those errors come first. Only for a session
    /// that is about to be refused.
    pub fn faults_from_missing(&mut self, missing: &[&str]) -> Vec<Diagnostic> {
        let Some(index) = self.library_index() else {
            return Vec::new();
        };
        if index.files.iter().any(|file| !file.parse_errors.is_empty()) {
            return Vec::new();
        }
        match self.load_libraries(&index.writing(missing)) {
            Err(faults) if !faults.iter().any(|d| d.kind == Kind::WrongProof) => faults,
            _ => Vec::new(),
        }
    }

    /// The syntax errors of the library files that lost a name `files` use
    /// where one of the errors `found` is: a name in a declaration that
    /// didn't parse is nobody's, so its use is refused as if there had never
    /// been one, and nothing loads the file it was in. (A file loaded for
    /// another of its names reports its syntax errors itself.) For the module
    /// just checked, a program's or a library file's.
    pub(crate) fn unparsed_library_errors(
        &mut self,
        files: &[SourceUnit],
        found: &[Diagnostic],
    ) -> Vec<Diagnostic> {
        let Some(index) = self.library_index() else {
            return Vec::new();
        };
        let lost: Vec<(String, usize)> = (index.files.iter().enumerate())
            .filter(|(_, file)| !file.parse_errors.is_empty())
            .flat_map(|(f, file)| index.lost_names(file).into_iter().map(move |key| (key, f)))
            .collect();
        if lost.is_empty() {
            return Vec::new();
        }
        let errors: Vec<Span> = (found.iter())
            .filter(|d| d.severity == Severity::Error)
            .filter_map(Diagnostic::primary_span)
            .collect();
        let in_error = |at: Span| {
            (errors.iter()).any(|e| e.file == at.file && e.start < at.end && at.start < e.end)
        };
        let mut blamed: BTreeSet<usize> = BTreeSet::new();
        let outer = self.unit.module.file;
        for (i, unit) in files.iter().enumerate() {
            self.unit.module.file = Some(i);
            for import in &unit.module.imports {
                for item in (import.items.iter()).filter(|item| in_error(item.name.span)) {
                    let key = in_std(&format!("{}.{}", import.path.text, item.name.text));
                    blamed.extend(lost.iter().filter(|(k, _)| *k == key).map(|(_, f)| f));
                }
            }
            for (decl, equations) in grouped(&unit.module.decls) {
                for (r, _) in decl_refs(decl, equations) {
                    let at = match &r {
                        Ref::Name(name) | Ref::Dot(name, ..) => name.span,
                    };
                    if in_error(at) {
                        let losing =
                            (lost.iter()).filter(|(key, _)| self.may_mean(&index, &r, key));
                        blamed.extend(losing.map(|(_, f)| f));
                    }
                }
            }
        }
        self.unit.module.file = outer;
        (blamed.into_iter())
            .flat_map(|f| index.files[f].parse_errors.iter().cloned())
            .collect()
    }

    /// Whether `r`, in the module just checked, may be a use of the library's
    /// `key`, which didn't parse. A dot call is one if it has the field's name
    /// and the module can have a value of the type, as for a name that is
    /// there ([`crate::library::DotTarget`]).
    fn may_mean(&self, index: &LibraryIndex, r: &Ref<'_>, key: &str) -> bool {
        let Some((namespace, field)) = key.rsplit_once('.') else {
            return false;
        };
        let dotted = |written: &str| {
            written == field
                && index.owner(namespace).is_some_and(|f| {
                    let reach = &self.unit.module.library_reach;
                    f == 0 || reach.as_ref().is_some_and(|reach| reach.contains(&f))
                })
        };
        match r {
            Ref::Dot(_, written, _) => dotted(written),
            Ref::Name(name) => match self.resolve(&name.text) {
                Resolved::Found {
                    key: start, rest, ..
                } => {
                    !rest.is_empty()
                        && (format!("{start}.{}", rest.join(".")) == key
                            || rest.iter().any(|part| dotted(part)))
                }
                _ => in_std(&name.text) == key,
            },
        }
    }

    /// Drops from the diagnostics of a whole run each repeat of an error of the
    /// library, which every namespace that needs that file, or misses a name of
    /// it, has.
    pub fn tell_library_errors_once(&self, diagnostics: &mut Vec<Diagnostic>) {
        let Some(library) = &self.session.library else {
            return;
        };
        let parsing = library.index.files.iter().flat_map(|f| &f.parse_errors);
        for error in parsing.chain(library.failed.values().flatten()) {
            let mut told = false;
            diagnostics.retain(|d| d != error || !std::mem::replace(&mut told, true));
        }
    }
}

/// The library's key for a name, written with `Std.` or without.
fn in_std(name: &str) -> String {
    match name.strip_prefix("Std.") {
        Some(_) => name.to_string(),
        None => format!("Std.{name}"),
    }
}

/// `items` in a row, the ones past [`LISTED`] counted.
fn listed(items: Vec<String>) -> String {
    match items.len().checked_sub(LISTED) {
        Some(more) if more > 0 => format!("{} and {more} more", items[..LISTED].join(", ")),
        _ => items.join(", "),
    }
}

/// Whether `text` writes the name `name`, not as part of a longer one.
fn writes_name(text: &str, name: &str) -> bool {
    let in_name = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'');
    text.match_indices(name).any(|(at, _)| {
        !text[..at].ends_with(in_name) && !text[at + name.len()..].starts_with(in_name)
    })
}

/// The error for `tactic` (`arithmetic` or `algebra`) in the library's core,
/// which is checked before the files that its proofs apply. It is a fault of the
/// file, not a proof that wasn't found, so no other way is tried
/// ([`Kind::WrongProof`]). `None` anywhere else.
pub(crate) fn before_the_library(cx: &Ctx, tactic: &'static str, span: Span) -> Option<Diagnostic> {
    if cx.e.session.library.is_some() || !cx.e.unit.loading_prelude {
        return None;
    }
    let code = match tactic {
        "algebra" => "E-ALGEBRA",
        _ => "E-ARITHMETIC",
    };
    Some(
        Diagnostic::error(
            code,
            format!("`{tactic}` can't be used in the library's core"),
        )
        .with_kind(Kind::WrongProof)
        .with_label(span, "used here")
        .with_note(format!(
            "`{tactic}` makes its proofs from lemmas in library files that need the core, \
                 which is checked before them: prove this from the lemmas above it, or move it to \
                 a library file outside `std/core`"
        )),
    )
}

/// Why a proof can't apply the library's `key`, for an internal error: a
/// library that doesn't declare it was refused as the session started, so
/// this says all that is known about where the name went.
pub(crate) fn unavailable(cx: &Ctx, key: &str) -> String {
    let Some(library) = &cx.e.session.library else {
        return format!("`{key}` isn't available: no library is installed");
    };
    let Some(file) = library.index.owner(key) else {
        return format!("`{key}` isn't available: no file of the library declares it");
    };
    let path = &library.index.files[file].path;
    let state = match library.state[file] {
        LoadState::NotLoaded => "isn't loaded",
        LoadState::Loading => "is still being loaded",
        LoadState::Loaded => "is loaded",
    };
    let name = match cx.e.named(key) {
        Some((Global::Pending(..), _)) => "the name still waits for its file",
        Some((Global::Unchecked(_), _)) => "its declaration hasn't been checked yet",
        Some((Global::Failed, _)) => "its declaration failed",
        Some(_) => "the name means another kind of declaration",
        None if cx.e.has_key(key) => "the name is known but doesn't lead to it here",
        None => "the name isn't known",
    };
    format!("`{key}` isn't available: `std/{path}`, which declares it, {state}, and {name}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_is_written_only_as_a_whole() {
        assert!(writes_name("exact (Nat.leAdd a b)", "Nat.leAdd"));
        assert!(writes_name("Std.Nat.leAdd", "Nat.leAdd"));
        assert!(!writes_name("Nat.leAddLeft a", "Nat.leAdd"));
        assert!(!writes_name("BigNat.leAdd a", "Nat.leAdd"));
    }

    #[test]
    fn a_long_list_is_counted() {
        let names = |n: usize| listed((1..=n).map(|i| i.to_string()).collect());
        assert_eq!(names(3), "1, 2, 3");
        assert_eq!(names(5), "1, 2, 3 and 2 more");
    }
}
