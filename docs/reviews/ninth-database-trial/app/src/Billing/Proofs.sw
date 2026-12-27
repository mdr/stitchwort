--| Each handler that writes keeps the rules of `Billing.Rules`.
namespace Billing.Proofs

import Billing.Access (NewMember, hired, newMember)
import Billing.Customers (NewCustomer, newCustomer)
import Billing.Invoicing (
  customerOf,
  CreditView,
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
  invoiceById,
  lastNumber,
  lineAdded,
  lineOf,
  newCredit,
  newDraft,
  newLine,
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
  savedOr,
  sendAs,
  sent,
  theInvoice,
  settle,
  settledBy,
  tooLarge,
  voidIt,
  voided
)
import Billing.Model (Agency, Customer, Customers, Invoice, Invoices, Line, Lines, Payment, Payments, State)
import Billing.Model.State (Disputed, Draft, Paid, Sent, Void)
import Billing.Rules (
  Agency.settled,
  Keeps,
  Sound,
  customerAdded,
  customersKeep,
  disputedNotDraft,
  invoicesKeep,
  leavesDraft,
  linesKeep,
  memberAdded,
  paidOn,
  paymentsKeep,
  sentNotDraft,
  setKept,
  staffKeep,
  voidNotDraft
)
import Billing.RulesOfWrites (creditAdded, draftAdded, paymentAdded, relinedSound)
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
    adding
      (newDraft today new) _
      (match
        | Missing _ _ _ => before
        | _ => before)
      (made after done => draftAdded seen id lines agency after today new made before done)

theorem invoiceFound ∀ (agency: Agency) (way: Sql.Way) (number: Nat) (invoice: Invoice)
    (found: (invoiceById number).first.means way agency = Some invoice):
    invoice ∈ agency.invoices ∧ invoice.id = number :=
  Invoices.table.all.firstWhereIs .id number way agency invoice found

--| A step of a handler: it asks for the invoice with a number.
theorem invoiceAsked ∀ [rule: Agency → Prop] [closing: Sql.Closed] [start now: Agency] [way: Sql.Way] (number: Nat)
    (rest: Invoice → {Sql Agency, Fail, Throw ApiError} Response) (before: rule start)
    (each: ∀ (invoice ∈ now.invoices) => invoice.id = number
      → Rest rule closing start now way.asked (() => rest invoice)):
    Rest rule closing start now way (() => rest (theInvoice number)) :=
  match found: (invoiceById number).first.means way now with
    | None => before
    | Some invoice =>
      let (there, its) := invoiceFound now way number invoice found
      each invoice there its

--| The same for the customer an invoice is to.
theorem customerAsked ∀ [rule: Agency → Prop] [closing: Sql.Closed] [start now: Agency] [way: Sql.Way]
    (invoice: Invoice) (rest: Customer → {Sql Agency, Fail, Throw ApiError} Response) (before: rule start)
    (each: ∀ (customer: Customer) => Rest rule closing start now way.asked (() => rest customer)):
    Rest rule closing start now way (() => rest (customerOf invoice)) :=
  match (Customers.table.all |> .whereIs .id invoice.customer).first.means way now with
    | None => before
    | Some customer => each customer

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
      invoiceAsked number _ before (invoice there its =>
        testing (invoice.state != Draft) _ (replaced number new) (_ => before) (draft =>
          replacedKeeps seen id lines agency way.asked closed invoice number new before there its
            (isDraft invoice.state draft))))

theorem isSentOrPaid ∀ (state: State) (is: ((state != Sent ∧ state != Paid): Bool) = False): state ≠ Draft := cases

--| An entry that keeps a rule, once `settle` has followed it, keeps it as
--| `settledBy` saves it.
theorem settledByKeeps ∀ (rule: Agency → Prop) (agency: Agency) (way: Sql.Way) (closing: Sql.Closed) (invoice: Invoice)
    (amount: Nat) (entry: Sql.Add Agency) (refused: Text) (answer: Nat → Response) (before: rule agency)
    (keeps: ∀ (made: Nat) (middle after: Agency) => amount ≤ invoice.toPay
      → entry.Allows agency (Ok (made, middle))
      → (settle invoice amount).apply middle = Ok after
      → rule after):
    Rest rule closing agency agency way (settledBy invoice amount entry refused answer) :=
  testing (amount > invoice.toPay) _ _ (_ => before) (fits =>
    adding entry _ (_ => before) (made middle done =>
      saving (settle invoice amount) _ (_ => before) (after settled =>
        keeps made middle after arithmetic done settled)))

theorem firstPaidKeeps ∀ (number: Nat) (new: NewPayment): Keeps (firstPaid number new) :=
  seen id lines agency way closing before =>
    invoiceAsked number _ before (invoice there its =>
      testing
        (invoice.state != Sent) _
        (settledBy invoice new.amount.toNat (newPayment number new) "a payment is more than 0" (received new))
        (_ => before)
        (sent =>
          settledByKeeps
            (left => Sound seen id lines left)
            agency
            way.asked
            closing
            invoice _ _ _ _
            before
            (made middle after fits done settled =>
              paymentAdded seen id lines agency middle after invoice number new made before there its
                (isSent invoice.state sent)
                fits
                done
                settled)))

theorem paidKeeps ∀ (number: Nat) (new: NewPayment): Keeps (paid number new) :=
  seen id lines agency way closing before =>
    finding (paymentBy new.reference) _ (row _ =>
      match row with
        | Some old => testing _ _ _ (_ => before) (_ => before)
        | None => firstPaidKeeps number new seen id lines agency way.asked closing before)

theorem creditedKeeps ∀ (today: Date) (number: Nat) (new: NewCredit): Keeps (credited today number new) :=
  seen id lines agency way closing before =>
    testing (new.reason.trim == "") _ _ (_ => before) (_ =>
      invoiceAsked number _ before (invoice there its =>
        testing
          (invoice.state != Sent ∧ invoice.state != Paid) _
          (settledBy invoice new.amount.toNat (newCredit today number new) "a credit is more than 0" (made =>
            Http.created ({ id = made, amount = new.amount.toNat, reason = new.reason, day = today }: CreditView)))
          (_ => before)
          (notDraft =>
            settledByKeeps
              (left => Sound seen id lines left)
              agency
              way.asked
              closing
              invoice _ _ _ _
              before
              (made middle after fits done settled =>
                creditAdded seen id lines agency middle after invoice number today new made before there its
                  (isSentOrPaid invoice.state notDraft)
                  fits
                  done
                  settled))))

theorem patchedKeeps ∀ (number: Nat) (patch: InvoicePatch): Keeps (patched number patch) :=
  seen id lines agency way closed before =>
    invoiceAsked number _ before (invoice _ _ =>
      testing (invoice.state != Draft) _ _ (_ => before) (_ =>
        saving (patchTo invoice patch) _ (_ => before) (after saved =>
          setKept seen id lines agency after _ invoice.id before saved (old there _ =>
            (byComputing, Inl (byComputing, byComputing), draft => draft, notDraft => notDraft)))))

theorem disputedKeeps ∀ (number: Nat): Keeps (disputed number) := seen id lines agency way closing before =>
  invoiceAsked number _ before (invoice _ _ =>
    testing (invoice.state != Sent) _ _ (_ => before) (_ =>
      saving (disputeIt number) _ (_ => before) (after saved =>
        setKept seen id lines agency after _ number before saved (old _ _ =>
          leavesDraft old _ byComputing byComputing byComputing disputedNotDraft))))

theorem resolvedKeeps ∀ (number: Nat): Keeps (resolved number) := seen id lines agency way closing before =>
  invoiceAsked number _ before (invoice _ _ =>
    testing (invoice.state != Disputed) _ _ (_ => before) (_ =>
      saving (resolveIt number) _ (_ => before) (after saved =>
        setKept seen id lines agency after _ number before saved (old _ _ =>
          leavesDraft old _ byComputing byComputing byComputing sentNotDraft))))

theorem voidedKeeps ∀ (number: Nat): Keeps (voided number) := seen id lines agency way closing before =>
  invoiceAsked number _ before (invoice _ _ =>
    testing (invoice.state != Draft ∧ invoice.state != Sent ∧ invoice.state != Disputed) _ _ (_ => before) (_ =>
      testing (invoice.toPay != invoice.total) _ _ (_ => before) (_ =>
        saving (voidIt number) _ (_ => before) (after saved =>
          setKept seen id lines agency after _ number before saved (old _ _ =>
            leavesDraft old _ byComputing byComputing byComputing voidNotDraft)))))

theorem sentKeeps ∀ (today: Date) (number: Nat): Keeps (sent today number) := seen id lines agency way closed before =>
  invoiceAsked number _ before (invoice _ _ =>
    testing (invoice.state != Draft) _ _ (_ => before) (_ =>
      testing (invoice.total == 0) _ _ (_ => before) (_ =>
        customerAsked invoice _ before (customer =>
          totalling (lastNumber today.year.toNat) _ (last _ =>
            saving _ _ (_ => before) (after saved =>
              setKept seen id lines agency after _ number before saved (old _ _ =>
                leavesDraft old _ byComputing byComputing byComputing sentNotDraft)))))))
