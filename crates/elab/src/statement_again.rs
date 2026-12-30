//! A theorem whose proof failed, with its statement read again (SW-8756).
//!
//! A computation moved between two rows while the rest of them is unknown is
//! another term than one moved between the rows they come to
//! ([`effects::rows_moved_open`]), though both print alike. On a program that
//! isn't known the two don't convert. So a proof can be of a statement that
//! prints as this one does and isn't it: a law instantiated at rows known by
//! then gives the one, and the statement was read as the other.
//!
//! Which of the two a proof needs can't be told from the statement. A
//! definition's body that says the same is read the first way, and so is every
//! theorem that checks, so the first way stands. Only where the declaration has
//! failed for good is the statement read once more, with its rows known from the
//! start, and the proof checked against that ([`Elaborator::statement_again`]). If
//! it checks, the kernel has the theorem at that type, and so has everything after
//! it. If not, the first statement is put back, and the first error is told.
//!
//! **Where.** A theorem in no group with others, with no `decreasing` and no
//! `match` in its statement, whose helpers are declared before it. In a group, the
//! other proofs are of the statement as it was. Not a definition: its signature is
//! part of what it is. Not where the proof ran out of steps or of the cases of a
//! `cases`, or has a `?`: it hasn't failed.
//!
//! **What it costs** a wrong proof of such a statement: at most the steps it took to
//! fail, or [`LEAST`] if that is more. A proof that checks: what it takes to read
//! what the statement's rows came to, about a thousand steps; and nothing if no
//! computation was moved in it.
//!
//! An interface pass can't leave out the proof of a theorem that may be read again,
//! since it wouldn't know which statement holds (`Elaborator::group_checked`), and one
//! that was has no proof record: the record's key has the statement as first read.

use stitchwort_core::globals::KernelMark;
use stitchwort_core::{DefId, Term};
use stitchwort_syntax::ast::Decl;
use stitchwort_syntax::{Diagnostic, Kind};

use crate::cases_followed::BodyBefore;
use crate::check::Result;
use crate::effects::{self, RowSeed};
use crate::module::Phase;
use crate::{Elaborator, kernel, retries, undo};

/// The steps the second check may take however few the first did, which may have
/// failed at the first thing it compared: one try of a `cases`, a second or so.
const LEAST: u64 = 20_000_000;

impl Elaborator {
    /// The rows of the statement just read, for reading it again, if `members` is a
    /// theorem that may be ([the module](self)) and a computation was moved in it
    /// before its row was known; else none.
    pub(crate) fn statement_rows(&self, members: &[(usize, &Decl, &[Decl])]) -> Vec<RowSeed> {
        let [(_, signature, _)] = members else {
            return Vec::new();
        };
        let Decl::Signature {
            name,
            theorem: true,
            instance: false,
            decreasing: None,
            ..
        } = signature
        else {
            return Vec::new();
        };
        let matches = (self.declaration_key(name))
            .is_ok_and(|key| self.decl.signature_matches.contains_key(&key));
        if matches {
            return Vec::new();
        }
        let outer = self.decl.moved_open.replace(Some(Vec::new()));
        let rows = effects::rows_moved_open(self);
        *self.decl.moved_open.borrow_mut() = outer;
        rows
    }

    /// What the proof of the theorem `id` gives, which failed with `first` for good,
    /// against its statement read again with `rows` known, and admitted by the
    /// kernel; `first`, with all as that check left it, if it isn't tried or fails
    /// too ([the module](self)). `start` is where the kernel was before the proof.
    pub(crate) fn statement_again(
        &mut self,
        (id, signature, equations): (DefId, &Decl, &[Decl]),
        rows: &[RowSeed],
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
    ) -> Result<(Term, Vec<(DefId, Term)>)> {
        let unfinished = |e: &Diagnostic| {
            undo::fatal(e)
                || e.ran_out().is_some()
                || matches!(e.kind, Kind::CasesBudget | Kind::OpenGoal)
        };
        if rows.is_empty()
            || first.is_certain()
            || unfinished(&first)
            || self.attempt.branch_errors.borrow().iter().any(unfinished)
            || !self.goals.borrow().pending.is_empty()
        {
            return Err(first);
        }
        let Decl::Signature { name, .. } = signature else {
            unreachable!()
        };
        let stated = self.kernel.def(id).ty().clone();
        let literals = self.decl.header_literals.borrow().clone();
        let empty_rows = self.decl.header_rows.borrow().clone();
        let bool_statement = self.decl.bool_statement.get();
        // For the messages about the first check.
        let said_where = std::mem::take(&mut self.decl.said_where);
        let both_branches = std::mem::take(&mut self.decl.both_branches);
        let budget = &self.kernel.machine.budget;
        let took = budget.total_work().saturating_sub(at_start.work);
        let mut limits = budget.limits();
        limits.work = limits.work.min(took.max(LEAST));
        let error = first.clone();
        let site = retries::Site::RowsKnown;
        let again = self.check_again(first, at_start, start, limits, site, |e| {
            if !e.restate(id, signature, rows)? {
                return Err(error);
            }
            let proof = e.in_body_of(id, &[id], |e| e.lifted_body(id, name, equations))?;
            let group: Vec<_> = std::iter::once((id, proof.0.clone()))
                .chain(proof.1.iter().cloned())
                .collect();
            kernel::define_group_or_leave(&mut e.kernel, &e.tables, &group)?;
            Ok(proof)
        });
        match &again {
            Ok(_) => self.proof_not_recorded(),
            Err(_) => {
                self.decl.said_where = said_where;
                self.decl.both_branches = both_branches;
                *self.decl.header_literals.borrow_mut() = literals;
                *self.decl.header_rows.borrow_mut() = empty_rows;
                self.decl.bool_statement.set(bool_statement);
                kernel::retype_def(&mut self.kernel, &self.tables, id, &stated)?;
            }
        }
        again
    }

    /// Reads the statement of the pending theorem `id` again with `rows` known, and
    /// gives it that type. `false` if it can't be read so.
    fn restate(&mut self, id: DefId, signature: &Decl, rows: &[RowSeed]) -> Result<bool> {
        let Decl::Signature {
            name,
            ty,
            instance,
            span,
            ..
        } = signature
        else {
            unreachable!()
        };
        let key = self.declaration_key(name)?;
        self.unit.module.phase = Phase::Signature;
        let warnings = self.unit.warnings.len();
        let lambda_warnings = self.attempt.lambda_warnings.borrow().len();
        let lint_facts = self.pending_lint_facts();
        let declared = self.kernel.env.def_count();
        effects::trace_seeds(self, rows);
        self.decl.row_seeds.replace(rows.to_vec());
        // As it was first read (`Elaborator::signature`).
        let total = self.tables.total_rows.contains_key(&id);
        self.decl.total_rows_only.set(total);
        // What it says of its names is noted already.
        let stated = self.unnoted(|e| e.signature_type_once(ty, *instance, *span, &key));
        self.decl.total_rows_only.set(false);
        let held = effects::seeded_rows_hold_their_seeds(self);
        self.decl.row_seeds.take();
        self.unit.warnings.truncate(warnings);
        (self.attempt.lambda_warnings.borrow_mut()).truncate(lambda_warnings);
        self.drop_lint_facts_since(lint_facts);
        self.unit.module.phase = Phase::Body;
        let (ty, _) = stated?;
        if !held || self.kernel.env.def_count() != declared {
            return Ok(false);
        }
        kernel::retype_def(&mut self.kernel, &self.tables, id, &ty)?;
        self.clear_metas();
        Ok(true)
    }
}
