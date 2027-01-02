--| Three rules, for every request that writes and any number of them at
--| once: the payments and credits of an invoice together never come to more
--| than its total, no two invoices of a year share a number, and a sent
--| invoice's lines stay as they were.
namespace Billing.Rules

import Billing.Access (asked, memberBy, newMember)
import Billing.Model (
  Agency,
  Credit,
  Credits,
  Invoice,
  Invoices,
  Line,
  Lines,
  Payment,
  Payments,
  State,
  Customers,
  Staff
)
import Billing.Model.State (Disputed, Draft, Paid, Sent, Void)
import Billing.Steps (Rest)
import Std (Bool, Eq, Fail, Http, List, Nat, Option, Result, Sql, Throw, auto)
import Std.Http (ApiError, Request, Response)

--| What a payment counts for an invoice.
def paidOn (invoice: Nat) (payment: Payment): Nat := if payment.invoice == invoice then payment.amount else 0

--| What a credit counts for an invoice.
def creditedOn (invoice: Nat) (credit: Credit): Nat := if credit.invoice == invoice then credit.amount else 0

def Agency.paid (agency: Agency) (invoice: Nat): Nat := agency.payments.sumBy (paidOn invoice)
def Agency.credited (agency: Agency) (invoice: Nat): Nat := agency.credits.sumBy (creditedOn invoice)

--| What of an invoice is settled, by payments and credits together.
def Agency.settled (agency: Agency) (invoice: Nat): Nat := agency.paid invoice + agency.credited invoice

def Agency.linesOf (agency: Agency) (invoice: Nat): List Line := agency.lines.filter (.invoice == invoice)

--| What the tables declare: numbers are distinct, and what a row refers to is there.
def Agency.Declared (agency: Agency): Prop :=
  Invoices.table.Enforced agency
    ∧ Lines.table.Enforced agency
    ∧ Payments.table.Enforced agency
    ∧ Credits.table.Enforced agency

--| The rules, and what their proofs need. `sent` is whether invoice `id` was
--| seen sent, or paid or void, with the lines `lines`: then it still has them.
type Sound (sent: Bool) (id: Nat) (lines: List Line) (agency: Agency): Prop = {
  declared: agency.Declared,
  balanced: ∀ (invoice ∈ agency.invoices) => agency.settled invoice.id + invoice.toPay = invoice.total,
  unsettled: ∀ (invoice ∈ agency.invoices) => invoice.state = Draft → agency.settled invoice.id = 0,
  frozen: sent = True
    → (∃ (invoice ∈ agency.invoices) => invoice.id = id ∧ invoice.state ≠ Draft) ∧ agency.linesOf id = lines
}

--| What a handler does inside a transaction keeps the rules.
def Keeps (handler: () → {Sql Agency, Fail, Throw ApiError} Response): Prop :=
  ∀ (seen: Bool) (id: Nat) (lines: List Line) (agency: Agency) (way: Sql.Way) (closed: Sql.Closed) => Sound seen id
      lines agency
    → Rest (left => Sound seen id lines left) closed agency agency way handler

theorem staffKeep: Staff.table.Keeps Agency.Declared := _ _ _ _ => auto
theorem customersKeep: Customers.table.Keeps Agency.Declared := _ _ _ _ => auto
theorem invoicesKeep: Invoices.table.Keeps Agency.Declared := _ _ _ _ => auto
theorem linesKeep: Lines.table.Keeps Agency.Declared := _ _ _ _ => auto
theorem paymentsKeep: Payments.table.Keeps Agency.Declared := _ _ _ _ => auto
theorem creditsKeep: Credits.table.Keeps Agency.Declared := _ _ _ _ => auto

--| A handler behind `asked` keeps a rule if what it does in the transaction does.
theorem askedKeeps ∀ (rule: Agency → Prop) (agency: Agency) (way: Sql.Way) (allowed: Billing.Model.Role → Bool)
    (request: Request) (handler: () → {Sql Agency, Fail, Throw ApiError} Response) (before: rule agency)
    (inner: ∀ (closed: Sql.Closed) => Sql.Within rule (left _ => rule left) closed agency agency way.asked handler):
    Sql.keeps rule agency way (Sql.outcome (() => asked allowed request handler)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match bearer: request.bearer with
      | None => before
      | Some token =>
        match found: (memberBy token).first.means way agency with
          | None => before
          | Some member =>
            match may: allowed member.role with
              | False => before
              | True => inner closed

--| The rules hold of an agency whose payments and credits are as they were, and
--| the lines of an invoice seen sent, and whose every invoice is an old one that kept its number, its total unless it
--| was a draft, and its being sent.
theorem Sound.changed ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency after: Agency)
    (before: Sound sent id lines agency) (declared: after.Declared)
    (payments: after.payments = agency.payments)
    (credits: after.credits = agency.credits)
    (sameLines: sent = True → after.linesOf id = agency.linesOf id)
    (from: ∀ (new ∈ after.invoices) => ∃ (old ∈ agency.invoices) => old.id = new.id
      ∧ ((new.total = old.total ∧ new.toPay = old.toPay) ∨ (old.state = Draft ∧ new.toPay = new.total))
      ∧ (new.state = Draft → old.state = Draft))
    (onward: ∀ (old ∈ agency.invoices) => old.state ≠ Draft
      → ∃ (new ∈ after.invoices) => new.id = old.id ∧ new.state ≠ Draft):
    Sound sent id lines after :=
  let settled: ∀ (invoice: Nat) => after.settled invoice = agency.settled invoice := invoice =>
    rewrite payments, credits
  {
    declared,
    balanced = new member =>
      let (old, there, isIts, total, _) := from new member
      rewrite settled new.id, <- isIts then
        match total with
          | Inl (same, left) => rewrite same, left then before.balanced old there
          | Inr (draft, all) => arithmetic [before.unsettled old there draft, all],
    unsettled = new member draft =>
      let (old, there, isIts, _, was) := from new member
      rewrite settled new.id, <- isIts then before.unsettled old there (was draft),
    frozen = seen =>
      let ((invoice, there, isIts, notDraft), same) := before.frozen seen
      let (new, member, its, still) := onward invoice there notDraft
      ((new, member, Eq.trans its isIts, still), Eq.trans (sameLines seen) same)
  }

theorem memberAdded ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency after: Agency) (name hash: Std.Text)
    (role: Billing.Model.Role) (made: Nat)
    (before: Sound sent id lines agency) (done: (newMember name role hash).Allows agency (Ok (made, after))):
    Sound sent id lines after :=
  let is := (newMember name role hash).savedIs agency made after done
  Sound.changed sent id lines agency after before
    (staffKeep.add before.declared done)
    (rewrite is)
    (rewrite is)
    (rewrite is then (_ => byComputing))
    (rewrite is then (new member => (new, member, byComputing, Inl (byComputing, byComputing), draft => draft)))
    (rewrite is then (old member notDraft => (old, member, byComputing, notDraft)))

theorem customerAdded ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency after: Agency)
    (new: Billing.Customers.NewCustomer) (made: Nat)
    (before: Sound sent id lines agency) (done: (Billing.Customers.newCustomer new).Allows agency (Ok (made, after))):
    Sound sent id lines after :=
  let is := (Billing.Customers.newCustomer new).savedIs agency made after done
  Sound.changed sent id lines agency after before
    (customersKeep.add before.declared done)
    (rewrite is)
    (rewrite is)
    (rewrite is then (_ => byComputing))
    (rewrite is then (new member => (new, member, byComputing, Inl (byComputing, byComputing), draft => draft)))
    (rewrite is then (old member notDraft => (old, member, byComputing, notDraft)))

--| What a change of some invoices must do for `Sound` to be kept: number and
--| lines stay, the total and what is left to pay of all but a draft, and what isn't a draft isn't
--| made one.
def Harmless (old new: Invoice): Prop :=
  new.id = old.id
    ∧ ((new.total = old.total ∧ new.toPay = old.toPay) ∨ (old.state = Draft ∧ new.toPay = new.total))
    ∧ (new.state = Draft → old.state = Draft)
    ∧ (old.state ≠ Draft → new.state ≠ Draft)

--| A `set` of the invoices whose number passes a test.
theorem setKeptThat ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency after: Agency)
    (changes: List (Sql.Change Invoice)) (which: Sql.Test Nat)
    (before: Sound sent id lines agency)
    (done: (Invoices.table.set changes .id which).apply agency = Ok after)
    (each: ∀ (old ∈ agency.invoices) => (which.on .id).holds old = True → Harmless old (Sql.Change.all changes old)):
    Sound sent id lines after :=
  let is := (Invoices.table.set changes .id which).savedIs agency after done
  Sound.changed sent id lines agency after before
    (invoicesKeep.set before.declared done)
    (rewrite is)
    (rewrite is)
    (rewrite is then (_ => byComputing))
    (rewrite is then
      (new member =>
        match List.memMapIf _ _ _ new member with
          | (old, there, Inl (isIt, same)) =>
            let (sameId, total, was, _) := each old there isIt
            (old, there, rewrite same then sameId.flipped, rewrite same then total, rewrite same then was)
          | (old, there, Inr (_, same)) =>
            rewrite same then (old, there, byComputing, Inl (byComputing, byComputing), draft => draft)))
    (rewrite is then
      (old there notDraft =>
        let passes := (row: Invoice) => (which.on .id).holds row
        let member :=
          List.memMapIntro agency.invoices old there (row => if passes row then Sql.Change.all changes row else row)
        match hit: passes old with
          | True =>
            let (sameId, _, _, still) := each old there hit
            (Sql.Change.all changes old, member, sameId, still notDraft)
          | False => (old, member, byComputing, notDraft)))

--| A `set` of the invoice with a number.
theorem setKept ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency after: Agency)
    (changes: List (Sql.Change Invoice)) (number: Nat)
    (before: Sound sent id lines agency)
    (done: (Invoices.table.set changes .id (Sql.is number)).apply agency = Ok after)
    (each: ∀ (old ∈ agency.invoices) => old.id = number → Harmless old (Sql.Change.all changes old)):
    Sound sent id lines after :=
  setKeptThat sent id lines agency after changes (Sql.is number) before done (old there passes =>
    each old there (Sql.isSound .id number old passes))

theorem sentNotDraft: Sent ≠ Draft := cases
theorem disputedNotDraft: Disputed ≠ Draft := cases
theorem paidNotDraft: Paid ≠ Draft := cases
theorem voidNotDraft: Void ≠ Draft := cases

--| What `setKept` asks of a change that leaves an invoice in another state
--| than a draft's, with its number and total.
theorem leavesDraft ∀ (old new: Invoice)
    (sameId: new.id = old.id)
    (total: new.total = old.total)
    (left: new.toPay = old.toPay)
    (is: new.state ≠ Draft):
    Harmless old new :=
  (sameId, Inl (total, left), draft => Std.Void.impossible (is draft), _ => is)
