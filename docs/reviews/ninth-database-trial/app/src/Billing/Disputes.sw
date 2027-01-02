--| (d) While an invoice is disputed its payments stay as they were, whatever is
--| asked of the service, until somebody resolves the dispute. Every handler
--| that writes is gone through once more, for this rule.
namespace Billing.Disputes

import Billing.Access (NewMember, hired, newMember)
import Billing.Customers (NewCustomer, newCustomer)
import Billing.EveryRequest (Asked, everyRequest)
import Billing.Invoicing (
  patchOf,
  InvoicePatch,
  NewCredit,
  NewInvoice,
  NewLine,
  NewPayment,
  clear,
  credited,
  disputeIt,
  disputed,
  drafted,
  firstPaid,
  lastNumber,
  lineAdded,
  lineOf,
  newCredit,
  newDraft,
  newPayment,
  paid,
  patchTo,
  patched,
  paymentBy,
  received,
  relined,
  replaced,
  resolveIt,
  resolved,
  sent,
  settle,
  settledBy,
  settling,
  voidIt,
  voided
)
import Billing.Model (Agency, Customers, Invoice, Invoices, Line, Lines, Payment, Payments, State)
import Billing.Model.State (Disputed, Draft, Paid, Sent, Void)
import Billing.Proofs (customerAsked, invoiceAsked, lineKeeps, settledByKeeps)
import Billing.Rules (Sound, askedKeeps, creditsKeep, customersKeep, invoicesKeep, linesKeep, paymentsKeep, staffKeep)
import Billing.Rules.Agency (Declared)
import Billing.Service (Paths, respond)
import Billing.Steps (Rest, adding, finding, saving, testing, totalling)
import Std (Bool, Date, Eq, Fail, Http, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Response)
import Std.Http.Fit (Fits)

def Agency.paymentsOf (agency: Agency) (invoice: Nat): List Payment := agency.payments.filter (.invoice == invoice)

--| Nothing settles an invoice in this state, and only resolving a dispute
--| leaves it.
def Halted (state: State): Prop := state = Disputed ∨ state = Void

--| Invoice `id` was disputed when it had these payments, and nobody has
--| resolved that: it has them still.
type Held (id: Nat) (payments: List Payment) (agency: Agency): Prop = {
  declared: Declared agency,
  there: ∃ (invoice ∈ agency.invoices) => invoice.id = id ∧ Halted invoice.state,
  same: Agency.paymentsOf agency id = payments
}

theorem heldSame ∀ (id: Nat) (payments: List Payment) (agency after: Agency)
    (before: Held id payments agency)
    (declared: Declared after)
    (invoices: after.invoices = agency.invoices)
    (paid: after.payments = agency.payments):
    Held id payments after :=
  { declared, there = rewrite invoices then before.there, same = rewrite paid then before.same }

--| A `set` of an invoice, which if it is the disputed one stays halted.
theorem heldSet ∀ (id: Nat) (payments: List Payment) (agency after: Agency)
    (changes: List (Sql.Change Invoice)) (number: Nat)
    (before: Held id payments agency)
    (done: (Invoices.table.set changes .id (Sql.is number)).apply agency = Ok after)
    (each: ∀ (old ∈ agency.invoices) => old.id = number
      → old.id = id
      → (Sql.Change.all changes old).id = id ∧ Halted (Sql.Change.all changes old).state):
    Held id payments after :=
  let is := (Invoices.table.set changes .id (Sql.is number)).savedIs agency after done
  let (old, was, its, halted) := before.there
  let passes := (row: Invoice) => ((Sql.is number).on .id).holds row
  let member := List.memMapIntro agency.invoices old was (row => if passes row then Sql.Change.all changes row else row)
  {
    declared = invoicesKeep.set before.declared done,
    there = rewrite is then
      match passed: passes old with
        | True => (Sql.Change.all changes old, member, each old was (Sql.isSound .id number old passed) its)
        | False => (old, member, its, halted),
    same = rewrite is then before.same
  }

--| A `set` of another invoice.
theorem heldSetOther ∀ (id: Nat) (payments: List Payment) (agency after: Agency)
    (changes: List (Sql.Change Invoice)) (number: Nat)
    (before: Held id payments agency)
    (done: (Invoices.table.set changes .id (Sql.is number)).apply agency = Ok after)
    (other: number ≠ id):
    Held id payments after :=
  heldSet id payments agency after changes number before done (old _ isNumber isId =>
    Std.Void.impossible (other (Eq.trans isNumber.flipped isId)))

--| An invoice in another state is another invoice.
theorem notHeld ∀ [id: Nat] [payments: List Payment] [agency: Agency] [invoice: Invoice] [number: Nat]
    (before: Held id payments agency)
    (there: invoice ∈ agency.invoices)
    (its: invoice.id = number) (active: Halted invoice.state → Std.Void):
    number ≠ id :=
  same =>
    let (held, was, isId, halted) := before.there
    let isIt: held = invoice :=
      Invoices.table.sameRow .id before.declared.left.keyed was there
        (Eq.trans isId (Eq.trans same.flipped its.flipped))
        byComputing
        byComputing
    active (rewrite <- isIt then halted)

theorem draftActive ∀ (state: State) (is: ((state != Draft): Bool) = False) (halted: Halted state): Std.Void := cases
theorem sentActive ∀ (state: State) (is: ((state != Sent): Bool) = False) (halted: Halted state): Std.Void := cases
theorem openActive ∀ (state: State)
    (is: ((state != Sent ∧ state != Paid): Bool) = False)
    (halted: Halted state):
    Std.Void :=
  cases

--| What a handler does inside a transaction leaves the payments of a
--| disputed invoice.
def Leaves (id: Nat) (payments: List Payment) (handler: () → {Sql Agency, Fail, Throw ApiError} Response): Prop :=
  ∀ (agency: Agency) (way: Sql.Way) (closing: Sql.Closed) => Held id payments agency
    → Rest (left => Held id payments left) closing agency agency way handler

theorem hiredLeaves ∀ (id: Nat) (payments: List Payment) (token hash: Text) (new: NewMember):
    Leaves id payments (hired token hash new) :=
  agency way closing before =>
    adding (newMember new.name new.role hash) _ (_ => before) (made after done =>
      let is := (newMember new.name new.role hash).savedIs agency made after done
      heldSame id payments agency after before (staffKeep.add before.declared done) (rewrite is) (rewrite is))

theorem addedLeaves ∀ (id: Nat) (payments: List Payment) (new: NewCustomer):
    Leaves id payments (Billing.Customers.added new) :=
  agency way closing before =>
    match unnamed: new.legalName.trim == "", blank: new.tradingName.any (.trim == ""), mailed: new.email.contains
        "@", known: Billing.Customers.isCountry new.country with
      | True, _, _, _ => before
      | False, True, _, _ => before
      | False, False, False, _ => before
      | False, False, True, False => before
      | False, False, True, True =>
        adding
          (newCustomer new) _
          (match
            | Std.Sql.Clash.Taken _ => before
            | Std.Sql.Clash.CheckFails _ _ => before
            | _ => before)
          (made after done =>
            let is := (newCustomer new).savedIs agency made after done
            heldSame id payments agency after before (customersKeep.add before.declared done) (rewrite is) (rewrite is))

theorem draftedLeaves ∀ (id: Nat) (payments: List Payment) (today: Date) (new: NewInvoice):
    Leaves id payments (drafted today new) :=
  agency way closing before =>
    adding
      (newDraft today new) _
      (match
        | Std.Sql.Clash.Missing _ _ _ => before
        | _ => before)
      (made after done =>
        let is := (newDraft today new).savedIs agency made after done
        let (old, was, its, halted) := before.there
        {
          declared = invoicesKeep.add before.declared done,
          there = rewrite is then (old, Inr was, its, halted),
          same = rewrite is then before.same
        })

theorem patchedLeaves ∀ (id: Nat) (payments: List Payment) (number: Nat) (patch: InvoicePatch):
    Leaves id payments (patched number patch) :=
  agency way closing before =>
    invoiceAsked number _ before (invoice there its =>
      testing (invoice.state != Draft) _ _ (_ => before) (draft =>
        let other: invoice.id ≠ id := notHeld before there byComputing (draftActive invoice.state draft)
        saving (patchTo invoice patch) _ (_ => before) (after saved =>
          heldSetOther id payments agency after (patchOf invoice patch) invoice.id before saved other)))

theorem sentLeaves ∀ (id: Nat) (payments: List Payment) (today: Date) (number: Nat):
    Leaves id payments (sent today number) :=
  agency way closing before =>
    invoiceAsked number _ before (invoice there its =>
      testing (invoice.state != Draft) _ _ (_ => before) (draft =>
        let other: number ≠ id := notHeld before there its (draftActive invoice.state draft)
        testing (invoice.total == 0) _ _ (_ => before) (_ =>
          customerAsked invoice _ before (customer =>
            totalling (lastNumber today.year.toNat) _ (last _ =>
              saving _ _ (_ => before) (after saved =>
                heldSetOther id payments agency after _ number before saved other))))))

theorem disputedLeaves ∀ (id: Nat) (payments: List Payment) (number: Nat): Leaves id payments (disputed number) :=
  agency way closing before =>
    invoiceAsked number _ before (invoice there its =>
      testing (invoice.state != Sent) _ _ (_ => before) (isSent =>
        saving (disputeIt number) _ (_ => before) (after saved =>
          heldSetOther id payments agency after _ number before saved
            (notHeld before there its (sentActive invoice.state isSent)))))

--| Resolving another dispute.
theorem resolvedLeaves ∀ (id: Nat) (payments: List Payment) (number: Nat)
    (other: number ≠ id):
    Leaves id payments (resolved number) :=
  agency way closing before =>
    invoiceAsked number _ before (invoice _ _ =>
      testing (invoice.state != Disputed) _ _ (_ => before) (_ =>
        saving (resolveIt number) _ (_ => before) (after saved =>
          heldSetOther id payments agency after _ number before saved other)))

theorem voidedLeaves ∀ (id: Nat) (payments: List Payment) (number: Nat): Leaves id payments (voided number) :=
  agency way closing before =>
    invoiceAsked number _ before (invoice _ _ =>
      testing (invoice.state != Draft ∧ invoice.state != Sent ∧ invoice.state != Disputed) _ _ (_ => before) (_ =>
        testing (invoice.toPay != invoice.total) _ _ (_ => before) (_ =>
          saving (voidIt number) _ (_ => before) (after saved =>
            heldSet id payments agency after _ number before saved (old _ _ isId => (isId, Inr byComputing))))))

theorem creditedLeaves ∀ (id: Nat) (payments: List Payment) (today: Date) (number: Nat) (new: NewCredit):
    Leaves id payments (credited today number new) :=
  agency way closing before =>
    testing (new.reason.trim == "") _ _ (_ => before) (_ =>
      invoiceAsked number _ before (invoice there its =>
        testing
          (invoice.state != Sent ∧ invoice.state != Paid) _
          (settledBy invoice new.amount.toNat (newCredit today number new) "a credit is more than 0" (made =>
            Http.created
              ({
                id = made,
                amount = new.amount.toNat,
                reason = new.reason,
                day = today
              }: Billing.Invoicing.CreditView)))
          (_ => before)
          (isOpen =>
            settledByKeeps
              (left => Held id payments left)
              agency
              way.asked
              closing
              invoice _ _ _ _
              before
              (made middle after _ done settled =>
                let is := (newCredit today number new).savedIs agency made middle done
                let noted :=
                  heldSame id payments agency middle before
                    (creditsKeep.add before.declared done)
                    (rewrite is)
                    (rewrite is)
                heldSetOther id payments middle after _ invoice.id noted settled
                  (notHeld before there byComputing (openActive invoice.state isOpen))))))

theorem firstPaidLeaves ∀ (id: Nat) (payments: List Payment) (number: Nat) (new: NewPayment):
    Leaves id payments (firstPaid number new) :=
  agency way closing before =>
    invoiceAsked number _ before (invoice there its =>
      testing
        (invoice.state != Sent) _
        (settledBy invoice new.amount.toNat (newPayment number new) "a payment is more than 0" (received new))
        (_ => before)
        (isSent =>
          settledByKeeps
            (left => Held id payments left)
            agency
            way.asked
            closing
            invoice _ _ _ _
            before
            (made middle after _ done settled =>
              let is := (newPayment number new).savedIs agency made middle done
              let other := notHeld before there its (sentActive invoice.state isSent)
              let noted: Held id payments middle := {
                declared = paymentsKeep.add before.declared done,
                there = rewrite is then before.there,
                same = rewrite is then
                  match mine: number == id with
                    | True => Std.Void.impossible (other arithmetic)
                    | False => before.same
              }
              heldSetOther id payments middle after _ invoice.id noted settled
                (notHeld before there byComputing (sentActive invoice.state isSent)))))

theorem paidLeaves ∀ (id: Nat) (payments: List Payment) (number: Nat) (new: NewPayment):
    Leaves id payments (paid number new) :=
  agency way closing before =>
    finding (paymentBy new.reference) _ (row _ =>
      match row with
        | Some old => testing _ _ _ (_ => before) (_ => before)
        | None => firstPaidLeaves id payments number new agency way.asked closing before)

theorem replacedLeaves ∀ (id: Nat) (payments: List Payment) (number: Nat) (new: List NewLine)
    (other: number ≠ id):
    Leaves id payments (replaced number new) :=
  agency way closing before =>
    saving (clear number (new.sumBy .gross)) _ (_ => before) (middle cleared =>
      Lines.table.forEachAdded .id
        (lineOf number)
        (lineAdded number)
        (one now way rest goesOn =>
          lineKeeps (left => Held id payments left) closing agency now way number one rest before goesOn)
        new.withIndex
        middle
        way
        (_ => Http.noContent)
        (keys after later allowed added =>
          let (priced, first, second) := Sql.Write.thenSaved _ _ agency middle cleared
          let start := heldSetOther id payments agency priced _ number before first other
          let without := (Lines.table.delete .invoice (Sql.is number)).savedIs priced middle second
          let cleaned: Declared middle := linesKeep.delete start.declared second
          heldSame id payments priced after start
            (linesKeep.addEach cleaned allowed)
            (rewrite added.left, without)
            (rewrite added.left, without)))

theorem relinedLeaves ∀ (id: Nat) (payments: List Payment) (number: Nat) (new: List NewLine):
    Leaves id payments (relined number new) :=
  agency way closing before =>
    testing (!(new.all (.quantity.thousandths > 0))) _ _ (_ => before) (_ =>
      invoiceAsked number _ before (invoice there its =>
        testing (invoice.state != Draft) _ _ (_ => before) (draft =>
          replacedLeaves id payments number new
            (notHeld before there its (draftActive invoice.state draft))
            agency
            way.asked
            closing
            before)))

--| A request that doesn't resolve the dispute about invoice `id`: the path of
--| that route doesn't read `id` from it.
def LeavesDispute (id: Nat) (ask: Asked): Prop := Paths.resolve.read ask.request ask.request.path ≠ Fits (id, [])

test "the request that does resolve it is one the path reads" :=
  let request := Http.Test.postText "/invoices/7/resolve" ""
  match Paths.resolve.read request request.path with
    | Fits (id, rest) => id == 7 ∧ rest == []
    | _ => False

theorem everyRequestLeaves ∀ (id: Nat) (payments: List Payment) (agency: Agency) (way: Sql.Way) (ask: Asked)
    (other: LeavesDispute id ask)
    (before: Held id payments agency):
    Sql.keeps
      (left => Held id payments left)
      agency
      way
      (Sql.outcome (() => respond ask.today ask.token ask.request)) :=
  let rule := (left: Agency) => Held id payments left
  let behind :=
    (allowed: Billing.Model.Role → Bool) (handler: () → {Sql Agency, Fail, Throw ApiError} Response)
        (leaves: Leaves id payments handler) =>
      askedKeeps rule agency way allowed ask.request handler before (closing => leaves agency way.asked closing before)
  everyRequest rule agency way ask.today ask.token ask.request before {
    hires = new => behind _ _ (hiredLeaves id payments _ _ new),
    adds = new => behind _ _ (addedLeaves id payments new),
    drafts = new => behind _ _ (draftedLeaves id payments ask.today new),
    patches = number patch => behind _ _ (patchedLeaves id payments number patch),
    relines = number new => behind _ _ (relinedLeaves id payments number new),
    sends = number => behind _ _ (sentLeaves id payments ask.today number),
    disputes = number => behind _ _ (disputedLeaves id payments number),
    resolves = number reads =>
      behind _ _ (resolvedLeaves id payments number (same => other (rewrite <- same then reads))),
    voids = number => behind _ _ (voidedLeaves id payments number),
    pays = number new => behind _ _ (paidLeaves id payments number new),
    credits = number new => behind _ _ (creditedLeaves id payments ask.today number new)
  }

--| What may be asked while the dispute about invoice `id` goes on.
type Meanwhile (id: Nat) = { ask: Asked, other: LeavesDispute id ask }

--| (d) However many requests come, a disputed invoice's payments are the ones
--| it has now, as long as none of them resolves the dispute.
theorem disputedPaymentsStay ∀ (agency: Agency) (invoice: Invoice)
    (turns: List (Sql.Turn (Meanwhile invoice.id)))
    (sound: Sound False 0 [] agency)
    (there: invoice ∈ agency.invoices)
    (isDisputed: invoice.state = Disputed):
    let serve := (one: Meanwhile invoice.id) => Sql.outcome (() => respond one.ask.today one.ask.token one.ask.request)
    let after := (Sql.mixed serve agency turns).now
    Agency.paymentsOf after invoice.id = Agency.paymentsOf agency invoice.id :=
  let now: Held invoice.id (Agency.paymentsOf agency invoice.id) agency :=
    { declared = sound.declared, there = (invoice, there, byComputing, Inl isDisputed), same = byComputing }
  (Sql.everyMixtureKeeps
    (left => Held invoice.id (Agency.paymentsOf agency invoice.id) left) _
    agency
    turns
    (one way now held => everyRequestLeaves invoice.id _ now way one.ask one.other held)
    now).same
