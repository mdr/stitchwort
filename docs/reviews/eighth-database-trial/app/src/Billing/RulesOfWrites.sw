--| What the writes of `Billing.Invoicing` do to the rules, one theorem each.
namespace Billing.RulesOfWrites

import Billing.Invoicing (NewInvoice, NewLine, NewPayment, clear, lineOf, newDraft, newPayment, paidSoFar)
import Billing.Model (Agency, Invoice, Invoices, Line, Lines, Payment, Payments, State)
import Billing.Model.State (Draft, Paid, Sent, Void)
import Billing.Rules (Agency.linesOf, Agency.paid, Sound, invoicesKeep, linesKeep, paidOn, paymentsKeep, setKept)
import Billing.Rules.Agency (Declared)
import Billing.Rules.Sound (changed)
import Std (Bool, Date, Eq, List, Nat, Option, Result, Sql, auto)

--| The database's sum of an invoice's payments is the list's.
theorem paidIs ∀ (invoice: Nat) (agency: Agency): (paidSoFar invoice).value agency = (agency.paid invoice).toInt :=
  Payments.table.all.sumWhereIs .invoice invoice .amount agency

theorem paymentAdded ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency after: Agency) (invoice: Invoice) (number: Nat)
    (new: NewPayment) (made: Nat)
    (before: Sound sent id lines agency)
    (there: invoice ∈ agency.invoices)
    (its: invoice.id = number)
    (notDraft: invoice.state ≠ Draft)
    (free: agency.paid number + new.amount.toNat ≤ invoice.total)
    (done: (newPayment number new).Allows agency (Ok (made, after))):
    Sound sent id lines after :=
  let is := (newPayment number new).savedIs agency made after done
  let invoices: after.invoices = agency.invoices := rewrite is
  let one: ∀ (each ∈ agency.invoices) => number = each.id → invoice = each := each member same =>
    Invoices.table.sameRow .id before.declared.left.keyed there member (Eq.trans its same) byComputing byComputing
  {
    declared = paymentsKeep.add before.declared done,
    covered = each listed =>
      let member: each ∈ agency.invoices := rewrite <- invoices then listed
      let added := Payments.table.addSum (paidOn each.id) done
      match same: number == each.id with
        | True =>
          let isIt := one each member arithmetic
          rewrite <- its, isIt at free then arithmetic
        | False => arithmetic [before.covered each member],
    unpaid = each listed draft =>
      let member: each ∈ agency.invoices := rewrite <- invoices then listed
      let added := Payments.table.addSum (paidOn each.id) done
      match same: number == each.id with
        | True =>
          let isIt := one each member arithmetic
          Std.Void.impossible (notDraft (rewrite isIt then draft))
        | False => arithmetic [before.unpaid each member draft],
    frozen = seen => rewrite is then before.frozen seen
  }

--| An invoice no payment points at has been paid nothing.
theorem nothingPaid ∀ (payments: List Payment) (number: Nat)
    (none: ∀ (payment ∈ payments) => payment.invoice ≠ number):
    payments.sumBy (paidOn number) = 0 :=
  match payments with
    | [] => byComputing
    | [payment, ..rest] =>
      let restIs := nothingPaid rest number (each member => none each (Inr member))
      match its: payment.invoice == number with
        | True => Std.Void.impossible (none payment (Inl byComputing) arithmetic)
        | False => arithmetic [restIs]

theorem draftAdded ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency after: Agency) (today: Date)
    (new: NewInvoice) (made: Nat)
    (before: Sound sent id lines agency) (done: (newDraft today new).Allows agency (Ok (made, after))):
    Sound sent id lines after :=
  let is := (newDraft today new).savedIs agency made after done
  let unused: ∀ (old ∈ agency.invoices) => old.id ≠ made := Sql.Made.insertNew _ _ _ _ _ done
  let unpaid: agency.paid made = 0 := nothingPaid agency.payments made (payment paidOne =>
    let (invoice, there, its) :=
      Payments.table.pointsAt Agency.paymentOf .invoice .id before.declared.right.right.linked paidOne
    same => unused invoice there (Eq.trans its same))
  {
    declared = invoicesKeep.add before.declared done,
    covered = rewrite is then
      (each listed =>
        match listed with
          | Inl isNew =>
            let none: agency.paid each.id = 0 := rewrite <- isNew then unpaid
            arithmetic [none]
          | Inr old => before.covered each old),
    unpaid = rewrite is then
      (each listed =>
        match listed with
          | Inl isNew => rewrite <- isNew then (_ => unpaid)
          | Inr old => before.unpaid each old),
    frozen = seen =>
      let ((invoice, there, itsSent), same) := before.frozen seen
      rewrite is then ((invoice, Inr there, itsSent), same)
  }

-- Lines

--| Taking away the lines of one invoice leaves the lines of another.
theorem othersStay ∀ (rows: List Line) (number id: Nat)
    (other: number ≠ id):
    (rows.filter (row => !(((Sql.is number).on .invoice).holds row))).filter (.invoice == id)
      = rows.filter (.invoice == id) :=
  match rows with
    | [] => byComputing
    | [row, ..rest] =>
      let restIs := othersStay rest number id other
      match gone: ((Sql.is number).on .invoice).holds row with
        | True =>
          let isIt := Sql.isSound .invoice number row gone
          match mine: row.invoice == id with
            | True => Std.Void.impossible (other arithmetic)
            | False => restIs
        | False =>
          match mine: row.invoice == id with
            | True => rewrite restIs
            | False => restIs

--| Lines added to one invoice are none of another's.
theorem addedElsewhere ∀ (news: List (Nat, NewLine)) (keys: List Nat) (rows: List Line) (number id: Nat)
    (other: number ≠ id):
    ((news.zipWith keys (lineOf number)).reverseOnto rows).filter (.invoice == id) = rows.filter (.invoice == id) :=
  match news, keys with
    | [], _ => byComputing
    | [_, .._], [] => byComputing
    | [new, ..rest], [key, ..others] =>
      let restIs := addedElsewhere rest others [lineOf number new key, ..rows] number id other
      match mine: number == id with
        | True => Std.Void.impossible (other arithmetic)
        | False => restIs

theorem relinedSound ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency middle after: Agency) (invoice: Invoice)
    (number total: Nat) (news: List (Nat, NewLine)) (keys: List Nat)
    (before: Sound sent id lines agency)
    (there: invoice ∈ agency.invoices)
    (its: invoice.id = number)
    (draft: invoice.state = Draft)
    (cleared: (clear number total).apply agency = Ok middle)
    (allowed: Sql.Add.AllowsAll (news.map (one => Lines.table.add (lineOf number one))) middle (Ok (keys, after)))
    (added: after = { middle | lines = (news.zipWith keys (lineOf number)).reverseOnto middle.lines }):
    Sound sent id lines after :=
  let (priced, first, second) := Sql.Write.thenSaved _ _ agency middle cleared
  let start := setKept sent id lines agency priced [Sql.to .total total] number before first (old member same =>
    let isIt: old = invoice :=
      Invoices.table.sameRow .id before.declared.left.keyed member there
        (Eq.trans same its.flipped)
        byComputing
        byComputing
    (byComputing, Inr (rewrite isIt then draft), draft => draft, notDraft => notDraft))
  let without := (Lines.table.delete .invoice (Sql.is number)).savedIs priced middle second
  let elsewhere: sent = True → number ≠ id := seen same =>
    let ((frozen, isThere, isId, notDraft), _) := before.frozen seen
    let isIt: frozen = invoice :=
      Invoices.table.sameRow .id before.declared.left.keyed isThere there
        (Eq.trans isId (Eq.trans same.flipped its.flipped))
        byComputing
        byComputing
    notDraft (rewrite isIt then draft)
  let cleaned: Declared middle := linesKeep.delete start.declared second
  changed sent id lines priced after start
    (linesKeep.addEach cleaned allowed)
    (rewrite added, without)
    (seen =>
      let ofAdded: after.linesOf id = middle.linesOf id :=
        rewrite added then addedElsewhere news keys middle.lines number id (elsewhere seen)
      let ofCleared: middle.linesOf id = priced.linesOf id :=
        rewrite without then othersStay priced.lines number id (elsewhere seen)
      Eq.trans ofAdded ofCleared)
    (rewrite added, without then (new member => (new, member, byComputing, Inl byComputing, draft => draft)))
    (rewrite added, without then (old member notDraft => (old, member, byComputing, notDraft)))
