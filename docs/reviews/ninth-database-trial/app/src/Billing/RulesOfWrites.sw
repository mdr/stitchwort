--| What the writes of `Billing.Invoicing` do to the rules, one theorem each.
namespace Billing.RulesOfWrites

import Billing.Invoicing (
  NewCredit,
  NewInvoice,
  NewLine,
  NewPayment,
  clear,
  lineOf,
  newCredit,
  newDraft,
  newPayment,
  settle,
  settling
)
import Billing.Model (Agency, Credit, Credits, Invoice, Invoices, Line, Lines, Payment, Payments, State)
import Billing.Model.State (Draft, Paid, Sent, Void)
import Billing.Rules (
  Agency.credited,
  Agency.linesOf,
  Agency.paid,
  Agency.settled,
  Sound,
  creditedOn,
  creditsKeep,
  invoicesKeep,
  linesKeep,
  paidOn,
  paidNotDraft,
  paymentsKeep,
  setKept
)
import Billing.Rules.Agency (Declared)
import Billing.Rules.Sound (changed)
import Std (Bool, Date, Eq, List, Nat, Option, Result, Sql, auto)

--| The rules hold when `amount` more of an invoice, not a draft, is settled:
--| first by a write that leaves `middle`, where no invoice and no line has
--| changed, and then by `settle`. Proof idea: the invoice `settle` changes is
--| `invoice`, since numbers are distinct, and what it takes off `toPay` is
--| what the first write put on what is settled.
theorem Sound.settledMore ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency middle after: Agency)
    (invoice: Invoice) (amount: Nat)
    (before: Sound sent id lines agency)
    (there: invoice ∈ agency.invoices)
    (notDraft: invoice.state ≠ Draft)
    (fits: amount ≤ invoice.toPay)
    (declared: Declared middle)
    (invoices: middle.invoices = agency.invoices)
    (sameLines: middle.lines = agency.lines)
    (more: ∀ (each: Nat) => middle.settled each = agency.settled each + (if invoice.id == each then amount else 0))
    (done: (settle invoice amount).apply middle = Ok after):
    Sound sent id lines after :=
  let is := (settle invoice amount).savedIs middle after done
  let still: (if invoice.toPay - amount == 0 then Paid else invoice.state) ≠ Draft :=
    match invoice.toPay - amount == 0 with
      | True => paidNotDraft
      | False => notDraft
  let passes := (row: Invoice) => ((Sql.is invoice.id).on .id).holds row
  let isIt: ∀ (old ∈ middle.invoices) => passes old = True → old = invoice := old was passed =>
    Invoices.table.sameRow .id before.declared.left.keyed
      (rewrite <- invoices then was)
      there
      (Sql.isSound .id invoice.id old passed)
      byComputing
      byComputing
  let others: ∀ (old: Invoice) => passes old = False → middle.settled old.id = agency.settled old.id := old passed =>
    let grown := more old.id
    match same: invoice.id == old.id with
      | True =>
        let isNumber: old.id = invoice.id := arithmetic
        Std.Void.impossible (Bool.falseNotTrue (Eq.trans passed.flipped (Sql.isFinds .id old isNumber)))
      | False => arithmetic [grown]
  let its: middle.settled invoice.id = agency.settled invoice.id + amount :=
    rewrite more invoice.id, (arithmetic: (invoice.id == invoice.id) = True)
  {
    declared = invoicesKeep.set declared done,
    balanced = rewrite is then
      (new member =>
        match List.memMapIf _ _ _ new member with
          | (old, was, Inl (passed, same)) =>
            rewrite same, isIt old was passed then arithmetic [its, before.balanced invoice there]
          | (old, was, Inr (passed, same)) =>
            rewrite same then arithmetic [others old passed, before.balanced old (rewrite <- invoices then was)]),
    unsettled = rewrite is then
      (new member =>
        match List.memMapIf _ _ _ new member with
          | (old, was, Inl (passed, same)) =>
            rewrite same, isIt old was passed then (draft => Std.Void.impossible (still draft))
          | (old, was, Inr (passed, same)) =>
            rewrite same then
              (draft => arithmetic [others old passed, before.unsettled old (rewrite <- invoices then was) draft])),
    frozen = seen =>
      let ((old, was, itsId, oldNotDraft), sameOld) := before.frozen seen
      let inMiddle: old ∈ middle.invoices := rewrite invoices then was
      let member := List.memMapIntro middle.invoices old inMiddle (row =>
        if passes row then Sql.Change.all (settling invoice amount) row else row)
      rewrite is then
        match passed: passes old with
          | True =>
            ((Sql.Change.all (settling invoice amount) old, member, itsId, still), rewrite sameLines then sameOld)
          | False => ((old, member, itsId, oldNotDraft), rewrite sameLines then sameOld)
  }

theorem paymentAdded ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency middle after: Agency) (invoice: Invoice)
    (number: Nat) (new: NewPayment) (made: Nat)
    (before: Sound sent id lines agency)
    (there: invoice ∈ agency.invoices)
    (its: invoice.id = number)
    (notDraft: invoice.state ≠ Draft)
    (fits: new.amount.toNat ≤ invoice.toPay) (done: (newPayment number new).Allows agency (Ok (made, middle)))
    (settled: (settle invoice new.amount.toNat).apply middle = Ok after):
    Sound sent id lines after :=
  let is := (newPayment number new).savedIs agency made middle done
  let same: middle.credits = agency.credits := rewrite is
  Sound.settledMore sent id lines agency middle after invoice new.amount.toNat before there notDraft fits
    (paymentsKeep.add before.declared done)
    (rewrite is)
    (rewrite is)
    (each =>
      let added := Payments.table.addSum (paidOn each) done
      rewrite same, its then arithmetic)
    settled

theorem creditAdded ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency middle after: Agency) (invoice: Invoice)
    (number: Nat) (today: Date) (new: NewCredit) (made: Nat)
    (before: Sound sent id lines agency)
    (there: invoice ∈ agency.invoices)
    (its: invoice.id = number)
    (notDraft: invoice.state ≠ Draft)
    (fits: new.amount.toNat ≤ invoice.toPay) (done: (newCredit today number new).Allows agency (Ok (made, middle)))
    (settled: (settle invoice new.amount.toNat).apply middle = Ok after):
    Sound sent id lines after :=
  let is := (newCredit today number new).savedIs agency made middle done
  let same: middle.payments = agency.payments := rewrite is
  Sound.settledMore sent id lines agency middle after invoice new.amount.toNat before there notDraft fits
    (creditsKeep.add before.declared done)
    (rewrite is)
    (rewrite is)
    (each =>
      let added := Credits.table.addSum (creditedOn each) done
      rewrite same, its then arithmetic)
    settled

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

--| And one no credit points at has been credited nothing.
theorem nothingCredited ∀ (credits: List Credit) (number: Nat)
    (none: ∀ (credit ∈ credits) => credit.invoice ≠ number):
    credits.sumBy (creditedOn number) = 0 :=
  match credits with
    | [] => byComputing
    | [credit, ..rest] =>
      let restIs := nothingCredited rest number (each member => none each (Inr member))
      match its: credit.invoice == number with
        | True => Std.Void.impossible (none credit (Inl byComputing) arithmetic)
        | False => arithmetic [restIs]

theorem draftAdded ∀ (sent: Bool) (id: Nat) (lines: List Line) (agency after: Agency) (today: Date)
    (new: NewInvoice) (made: Nat)
    (before: Sound sent id lines agency) (done: (newDraft today new).Allows agency (Ok (made, after))):
    Sound sent id lines after :=
  let is := (newDraft today new).savedIs agency made after done
  let unused: ∀ (old ∈ agency.invoices) => old.id ≠ made := Sql.Made.insertNew _ _ _ _ _ done
  let unpaid: agency.paid made = 0 := nothingPaid agency.payments made (payment paidOne =>
    let (invoice, there, its) :=
      Payments.table.pointsAt Agency.paymentOf .invoice .id before.declared.right.right.left.linked paidOne
    same => unused invoice there (Eq.trans its same))
  let uncredited: agency.credited made = 0 := nothingCredited agency.credits made (credit creditedOne =>
    let (invoice, there, its) :=
      Credits.table.pointsAt Agency.creditOf .invoice .id before.declared.right.right.right.linked creditedOne
    same => unused invoice there (Eq.trans its same))
  let unsettled: agency.settled made = 0 := arithmetic [unpaid, uncredited]
  {
    declared = invoicesKeep.add before.declared done,
    balanced = rewrite is then
      (each listed =>
        match listed with
          | Inl isNew =>
            let none: agency.settled each.id = 0 := rewrite <- isNew then unsettled
            rewrite none, <- isNew
          | Inr old => before.balanced each old),
    unsettled = rewrite is then
      (each listed =>
        match listed with
          | Inl isNew => rewrite <- isNew then (_ => unsettled)
          | Inr old => before.unsettled each old),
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
  let start :=
    setKept sent id lines agency priced
      [Sql.to .total total, Sql.to .toPay total]
      number
      before
      first
      (old member same =>
        let isIt: old = invoice :=
          Invoices.table.sameRow .id before.declared.left.keyed member there
            (Eq.trans same its.flipped)
            byComputing
            byComputing
        (byComputing, Inr (rewrite isIt then draft, byComputing), draft => draft, notDraft => notDraft))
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
    (rewrite added, without)
    (seen =>
      let ofAdded: after.linesOf id = middle.linesOf id :=
        rewrite added then addedElsewhere news keys middle.lines number id (elsewhere seen)
      let ofCleared: middle.linesOf id = priced.linesOf id :=
        rewrite without then othersStay priced.lines number id (elsewhere seen)
      Eq.trans ofAdded ofCleared)
    (rewrite added, without then
      (new member => (new, member, byComputing, Inl (byComputing, byComputing), draft => draft)))
    (rewrite added, without then (old member notDraft => (old, member, byComputing, notDraft)))
