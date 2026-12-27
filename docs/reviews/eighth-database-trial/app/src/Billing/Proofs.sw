--| Each handler that writes keeps the rules of `Billing.Rules`.
namespace Billing.Proofs

import Billing.Access (NewMember, hired, newMember)
import Billing.Customers (NewCustomer, newCustomer)
import Billing.Invoicing (
  InvoicePatch,
  NewInvoice,
  NewLine,
  NewPayment,
  clear,
  drafted,
  invoiceById,
  lastNumber,
  lineAdded,
  lineOf,
  newDraft,
  newLine,
  newPayment,
  paid,
  paidSoFar,
  patchTo,
  patched,
  paymentBy,
  relined,
  replaced,
  savedOr,
  sendAs,
  sent,
  settle,
  tooLarge,
  voidIt,
  voided
)
import Billing.Model (Agency, Customers, Invoice, Invoices, Line, Lines, Payment, Payments, State)
import Billing.Model.State (Draft, Paid, Sent, Void)
import Billing.Rules (
  Agency.paid,
  Keeps,
  Sound,
  customerAdded,
  customersKeep,
  invoicesKeep,
  leavesDraft,
  linesKeep,
  memberAdded,
  paidOn,
  paidNotDraft,
  paymentsKeep,
  sentNotDraft,
  setKept,
  staffKeep,
  voidNotDraft
)
import Billing.RulesOfWrites (draftAdded, paidIs, paymentAdded, relinedSound)
import Billing.Steps (Rest, adding, finding, saving, testing, totalling)
import Std (Bool, Date, DecEq, Eq, Fail, Http, List, Nat, Option, Result, Sql, Text, Throw, auto)
import Std.Sql.Clash (CantHold, CheckFails, IsMade, Missing, NoSuchRow, NotMade, StillUsed, Taken)
import Std.Http (ApiError, Response)

theorem hiredKeeps ∀ (token hash: Text) (new: NewMember): Keeps (hired token hash new) :=
  seen id lines agency way closed before =>
    adding (newMember new.name new.role hash) _ (_ => before) (made after done =>
      memberAdded seen id lines agency after new.name hash new.role made before done)

theorem addedKeeps ∀ (new: NewCustomer): Keeps (Billing.Customers.added new) :=
  seen id lines agency way closed before =>
    match unnamed: new.name.trim == "", mailed: new.email.contains "@", known: Billing.Customers.isCountry
        new.country with
      | True, _, _ => before
      | False, False, _ => before
      | False, True, False => before
      | False, True, True =>
        adding
          (newCustomer new) _
          (match
            | Taken _ => before
            | CheckFails _ _ => before
            | Missing _ _ _ => before
            | StillUsed _ _ _ => before
            | CantHold _ _ _ => before
            | IsMade _ _ => before
            | NotMade _ => before
            | NoSuchRow _ => before)
          (made after done => customerAdded seen id lines agency after new made before done)

theorem draftedKeeps ∀ (today: Date) (new: NewInvoice): Keeps (drafted today new) :=
  seen id lines agency way closed before =>
    adding (newDraft today new) _ (cases then before) (made after done =>
      draftAdded seen id lines agency after today new made before done)

theorem invoiceFound ∀ (agency: Agency) (way: Sql.Way) (number: Nat) (invoice: Invoice)
    (found: (invoiceById number).first.means way agency = Some invoice):
    invoice ∈ agency.invoices ∧ invoice.id = number :=
  Invoices.table.all.firstWhereIs .id number way agency invoice found

theorem isDraft ∀ (state: State) (is: ((state != Draft): Bool) = False): state = Draft := cases
theorem isSent ∀ (state: State) (is: ((state != Sent): Bool) = False): state ≠ Draft := cases

--| One turn of the loop in `replaced`. The add is any that `line` saves, so
--| that the checker doesn't compute with all five tables.
theorem turnKeeps ∀ (rule: Agency → Prop) (closed: Sql.Closed) (start now: Agency) (way: Sql.Way) (add: Sql.Add Agency)
    (rest: () → {Sql Agency, Fail, Throw ApiError} Response) (before: rule start)
    (goesOn: ∀ (key: Nat) (after: Agency) => add.onModel way now = Ok (key, after)
      → Rest rule closed start after way.next rest):
    Rest rule closed start now way (() =>
      rest
        (match add.save with
          | Err _ => tooLarge
          | Ok _ => ())) :=
  match ran: add.onModel way now with
    | Err _ => before
    | Ok (key, after) => goesOn key after ran

theorem lineKeeps ∀ (rule: Agency → Prop) (closed: Sql.Closed) (start now: Agency) (way: Sql.Way) (invoice: Nat)
    (new: (Nat, NewLine)) (rest: () → {Sql Agency, Fail, Throw ApiError} Response) (before: rule start)
    (goesOn: ∀ (key: Nat) (after: Agency) => (newLine invoice new).onModel way now = Ok (key, after)
      → Rest rule closed start after way.next rest):
    Rest rule closed start now way (() => rest (lineAdded invoice new)) :=
  turnKeeps rule closed start now way (newLine invoice new) rest before goesOn

theorem replacedKeeps ∀ (seen: Bool) (id: Nat) (lines: List Line) (agency: Agency) (way: Sql.Way) (closed: Sql.Closed)
    (invoice: Invoice) (number: Nat) (new: List NewLine)
    (before: Sound seen id lines agency)
    (there: invoice ∈ agency.invoices)
    (its: invoice.id = number)
    (draft: invoice.state = Draft):
    Rest (left => Sound seen id lines left) closed agency agency way (replaced number new) :=
  saving (clear number (new.sumBy .gross)) _ (_ => before) (middle cleared =>
    Lines.table.forEachAdded .id
      (lineOf number)
      (lineAdded number)
      (one now way rest goesOn =>
        lineKeeps (left => Sound seen id lines left) closed agency now way number one rest before goesOn)
      new.withIndex
      middle
      way
      (_ => Http.noContent)
      (keys after later allowed added =>
        relinedSound seen id lines agency middle after invoice number
          (new.sumBy .gross)
          new.withIndex
          keys
          before
          there
          its
          draft
          cleared
          allowed
          added.left))

theorem relinedKeeps ∀ (number: Nat) (new: List NewLine): Keeps (relined number new) :=
  seen id lines agency way closed before =>
    testing (!(new.all (.quantity.thousandths > 0))) _ _ (_ => before) (_ =>
      finding (invoiceById number) _ (row found =>
        match row with
          | None => before
          | Some invoice =>
            let (there, its) := invoiceFound agency way number invoice found
            testing (invoice.state != Draft) _ _ (_ => before) (draft =>
              replacedKeeps seen id lines agency way.asked closed invoice number new before there its
                (isDraft invoice.state draft))))

--| The handler's own test, as the rule has it.
theorem enough ∀ [agency: Agency] [number total amount: Nat] [sum: Std.Int]
    (is: (paidSoFar number).value agency = sum)
    (fits: ((sum + amount.toInt > total.toInt): Bool) = False):
    agency.paid number + amount ≤ total :=
  arithmetic [paidIs number agency]

theorem paidKeeps ∀ (number: Nat) (new: NewPayment): Keeps (paid number new) :=
  seen id lines agency way closed before =>
    finding (paymentBy new.reference) _ (row _ =>
      match row with
        | Some old => testing _ _ _ (_ => before) (_ => before)
        | None => finding (invoiceById number) _ (row found =>
          match row with
            | None => before
            | Some invoice =>
              let (there, its) := invoiceFound agency way.asked number invoice found
              testing (invoice.state != Sent) _ _ (_ => before) (notDraft =>
                totalling (paidSoFar number) _ (sum is =>
                  testing (sum + new.amount.toNat.toInt > invoice.total.toInt) _ _ (_ => before) (fits =>
                    adding (newPayment number new) _ (_ => before) (made after done =>
                      let added :=
                        paymentAdded seen id lines agency after invoice number new made before there its
                          (isSent invoice.state notDraft)
                          (enough is fits)
                          done
                      testing
                        (sum + new.amount.toNat.toInt == invoice.total.toInt) _ _
                        (_ =>
                          saving (settle number) _ (_ => before) (last saved =>
                            setKept seen id lines after last _ number added saved (old _ _ =>
                              leavesDraft old _ byComputing byComputing paidNotDraft)))
                        (_ => added)))))))

theorem patchedKeeps ∀ (number: Nat) (patch: InvoicePatch): Keeps (patched number patch) :=
  seen id lines agency way closed before =>
    finding (invoiceById number) _ (row found =>
      match row with
        | None => before
        | Some invoice => testing _ _ _ (_ => before) (_ =>
          saving (patchTo invoice patch) _ (_ => before) (after saved =>
            setKept seen id lines agency after _ invoice.id before saved (old there _ =>
              (byComputing, Inl byComputing, draft => draft, notDraft => notDraft)))))

theorem voidedKeeps ∀ (number: Nat): Keeps (voided number) := seen id lines agency way closed before =>
  finding (invoiceById number) _ (row found =>
    match row with
      | None => before
      | Some invoice => testing (invoice.state != Draft ∧ invoice.state != Sent) _ _ (_ => before) (_ =>
        totalling (paidSoFar number) _ (already _ =>
          testing (already > 0) _ _ (_ => before) (_ =>
            saving (voidIt number) _ (_ => before) (after saved =>
              setKept seen id lines agency after _ number before saved (old _ _ =>
                leavesDraft old _ byComputing byComputing voidNotDraft))))))

theorem sentKeeps ∀ (today: Date) (number: Nat): Keeps (sent today number) := seen id lines agency way closed before =>
  finding (invoiceById number) _ (row found =>
    match row with
      | None => before
      | Some invoice => testing (invoice.state != Draft) _ _ (_ => before) (_ =>
        testing (invoice.total == 0) _ _ (_ => before) (_ =>
          finding (Customers.table.all |> .whereIs .id invoice.customer) _ (row _ =>
            match row with
              | None => before
              | Some customer => totalling (lastNumber today.year.toNat) _ (last _ =>
                saving _ _ (_ => before) (after saved =>
                  setKept seen id lines agency after _ number before saved (old _ _ =>
                    leavesDraft old _ byComputing byComputing sentNotDraft)))))))
