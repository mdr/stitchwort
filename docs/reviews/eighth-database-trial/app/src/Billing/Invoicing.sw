--| What can be done with an invoice: drafted, changed, sent, paid, voided.
namespace Billing.Invoicing

import Billing.Model (Agency, Customer, Customers, Invoice, Invoices, Line, Lines, Payment, Payments, State, numbered)
import Billing.Model.State (Draft, Paid, Sent, Void)
import Billing.Money (Quantity, Rate, netOf, vatOf)
import Std (Bool, Date, Fail, Http, Int, Json, List, Nat, Option, Result, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Response, Status)
import Std.Sql.Clash (CantHold, Missing, Taken)

@[json]
type NewInvoice = {
  customer: SafeNat,
  due: Option Date,
  note: Option Text,
  reference: Option Text
}

@[json]
type NewLine = {
  description: Text,
  quantity: Quantity,
  price: SafeNat,
  vat: Rate
}

@[json]
type InvoicePatch = {
  due: Json.Patch Date,
  note: Json.Patch Text,
  reference: Json.Patch Text
}

@[json]
type NewPayment = { reference: Text, amount: SafeNat, day: Date }

@[json]
type LineView = {
  description: Text,
  quantity: Quantity,
  @[json.digits] price: Nat,
  vat: Rate,
  @[json.digits] net: Nat,
  @[json.digits] vatAmount: Nat
}

@[json]
type InvoiceView = {
  @[json.digits] id: Nat,
  number: Option Text,
  @[json.digits] customer: Nat,
  state: State,
  day: Date,
  due: Option Date,
  note: Option Text,
  reference: Option Text,
  @[json.digits] total: Nat,
  @[json.digits] paid: Nat,
  overdue: Bool,
  lines: List LineView
}

@[json]
type PaymentView = {
  @[json.digits] id: Nat,
  reference: Text,
  @[json.digits] amount: Nat,
  day: Date
}

def Line.view (line: Line): LineView := {
  description = line.description,
  quantity = { thousandths = line.thousandths },
  price = line.price,
  vat = line.rate,
  net = line.net,
  vatAmount = line.vat
}

def Payment.view (payment: Payment): PaymentView :=
  { id = payment.id, reference = payment.reference, amount = payment.amount, day = payment.day }

def invoiceById (id: Nat): Sql.Query Agency Invoice := Invoices.table.all |> .whereIs .id id
def linesOf (id: Nat): Sql.Ordered Agency Line Line := Lines.table.all |> .whereIs .invoice id |> .orderBy .position

--| What an invoice has been paid so far, in cents.
def paidSoFar (id: Nat): Sql.One Agency Int :=
  Payments.table.all |> .whereIs .invoice id |> .total (Sql.the .amount).sumOrZero

def noSuchInvoice: {Throw ApiError} a := Http.refuse Status.notFound "no_such_invoice" "no invoice has that number"

def shown (id: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let Some invoice := (invoiceById id).first.fetch else noSuchInvoice
  Http.ok
    ({
      id = invoice.id,
      number = invoice.numberText,
      customer = invoice.customer,
      state = invoice.state,
      day = invoice.day,
      due = invoice.due,
      note = invoice.note,
      reference = invoice.reference,
      total = invoice.total,
      paid = (paidSoFar id).fetch.toNat,
      overdue = invoice.overdue,
      lines = (linesOf id).fetch.map .view
    }: InvoiceView)

--| What a write is answered with: `answer` if it was saved, and a 409 if a
--| constraint refused it, which no caller's mistake is known to cause.
def savedOr (answer: Response) (message: Text) (came: Result () Sql.Clash): {Throw ApiError} Response := match came with
  | Ok _ => answer
  | Err _ => Http.refuse Status.conflict "not_saved" message

-- Drafts

def newDraft (today: Date) (new: NewInvoice): Sql.Add Agency := Invoices.table.add (id =>
  {
    id,
    customer = new.customer.toNat,
    state = Draft,
    day = today,
    due = new.due,
    note = new.note,
    reference = new.reference,
    total = 0,
    overdue = False,
    year = None,
    number = None
  })

def drafted (today: Date) (new: NewInvoice) (): {Sql Agency, Fail, Throw ApiError} Response :=
  match (newDraft today new).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err (Missing _ _ _) => Http.refuse Status.unprocessable "no_such_customer" "no customer has that number"
    | Err _ => Http.refuse Status.unprocessable "not_drafted" "the invoice could not be saved"

--| The line for `new` at `position`, its amounts rounded here.
def lineOf (invoice: Nat) (new: (Nat, NewLine)) (id: Nat): Line :=
  let net := netOf new.snd.quantity new.snd.price.toNat
  {
    id,
    invoice,
    position = new.fst + 1,
    description = new.snd.description,
    thousandths = new.snd.quantity.thousandths,
    price = new.snd.price.toNat,
    rate = new.snd.vat,
    net,
    vat = vatOf new.snd.vat net
  }

def newLine (invoice: Nat) (new: (Nat, NewLine)): Sql.Add Agency := Lines.table.add (lineOf invoice new)

def NewLine.gross (new: NewLine): Nat :=
  let net := netOf new.quantity new.price.toNat
  net + vatOf new.vat net

--| Takes the old lines away and gives the invoice its new total.
def clear (id total: Nat): Sql.Write Agency :=
  Invoices.table.set [Sql.to .total total] .id (Sql.is id) |> .then (Lines.table.delete .invoice (Sql.is id))

def tooLarge: {Throw ApiError} a :=
  Http.refuse Status.unprocessable "cannot_be_kept"
      "an amount or a quantity is too large, or a text has a character that can't be kept"

--| Saves one line, refusing the request if it can't be kept.
def lineAdded (invoice: Nat) (new: (Nat, NewLine)): {Sql Agency, Fail, Throw ApiError} () :=
  match (newLine invoice new).save with
    | Err _ => tooLarge
    | Ok _ => ()

--| Puts `new` in the place of all the lines of an invoice.
def replaced (id: Nat) (new: List NewLine) (): {Sql Agency, Fail, Throw ApiError} Response :=
  match (clear id (new.sumBy .gross)).save with
    | Err _ => tooLarge
    | Ok _ =>
      new.withIndex.forEach (lineAdded id)
      Http.noContent

--| Puts `new` in the place of all the lines of a draft.
@[allow "split-transaction"] -- `Access.writing` has the transaction, round this and the look-up of the caller
def relined (id: Nat) (new: List NewLine) (): {Sql Agency, Fail, Throw ApiError} Response :=
  if !(new.all (.quantity.thousandths > 0)) then
    Http.refuse Status.unprocessable "bad_line" "a line's quantity is more than 0"
  let Some invoice := (invoiceById id).first.fetch else noSuchInvoice
  if invoice.state != Draft then Http.refuse Status.conflict "not_a_draft" "only a draft's lines can change"
  replaced id new ()

def patchTo (invoice: Invoice) (patch: InvoicePatch): Sql.Write Agency :=
  let changes := [
    Sql.to .due (patch.due.on invoice.due),
    Sql.to .note (patch.note.on invoice.note),
    Sql.to .reference (patch.reference.on invoice.reference)
  ]
  Invoices.table.set changes .id (Sql.is invoice.id)

--| Changes a draft's note, due date and customer reference.
@[allow "split-transaction"] -- `Access.writing` has the transaction, round this and the look-up of the caller
def patched (id: Nat) (patch: InvoicePatch) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let Some invoice := (invoiceById id).first.fetch else noSuchInvoice
  if invoice.state != Draft then Http.refuse Status.conflict "not_a_draft" "only a draft can change"
  savedOr Http.noContent "the invoice could not be saved" (patchTo invoice patch).save

-- Sent, paid and void

--| The last number given in a year, if any was.
def lastNumber (year: Nat): Sql.One Agency (Option Int) :=
  Invoices.table.all |> .whereIs .year (Some year) |> .total (Sql.the .number).greatest

def sendAs (id year number: Nat) (today due: Date): Sql.Write Agency :=
  let changes := [
    Sql.to .state Sent,
    Sql.to .day today,
    Sql.to .due (Some due),
    Sql.to .year (Some year),
    Sql.to .number (Some number)
  ]
  Invoices.table.set changes .id (Sql.is id)

--| Sends a draft: it gets the year's next number, and if it has no due date
--| the one its customer's term gives. Other copies of the service can't take
--| the number in between, since this is all in one transaction.
@[allow "split-transaction"] -- `Access.writing` has the transaction, round this and the look-up of the caller
def sent (today: Date) (id: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let Some invoice := (invoiceById id).first.fetch else noSuchInvoice
  if invoice.state != Draft then Http.refuse Status.conflict "not_a_draft" "only a draft can be sent"
  if invoice.total == 0 then Http.refuse Status.conflict "nothing_to_pay" "an invoice of nothing can't be sent"
  let Some customer := (Customers.table.all |> .whereIs .id invoice.customer).first.fetch
    else Fail.fail "invoice ${id} has no customer"
  let year := today.year.toNat
  let last := (lastNumber year).fetch
  let number := (last.getOr 0).toNat + 1
  let due := invoice.due.getOr (today.addDays customer.termDays.toInt)
  savedOr (Http.ok (numbered year number)) "the invoice could not be sent" (sendAs id year number today due).save

def voidIt (id: Nat): Sql.Write Agency := Invoices.table.set [Sql.to .state Void, Sql.to .overdue False] .id (Sql.is id)

--| Voids a draft, or a sent invoice nothing has been paid of: money that
--| came in has to be given back first, and this service knows of no refunds.
@[allow "split-transaction"] -- `Access.writing` has the transaction, round this and the look-up of the caller
def voided (id: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let Some invoice := (invoiceById id).first.fetch else noSuchInvoice
  if invoice.state != Draft ∧ invoice.state != Sent then
    Http.refuse Status.conflict "not_voidable" "only a draft or a sent invoice can be voided"
  let already := (paidSoFar id).fetch
  if already > 0 then Http.refuse Status.conflict "part_paid" "some of that invoice is paid"
  savedOr Http.noContent "the invoice could not be voided" (voidIt id).save

-- Payments

def paymentBy (reference: Text): Sql.Query Agency Payment := Payments.table.all |> .whereIs .reference reference

def newPayment (invoice: Nat) (new: NewPayment): Sql.Add Agency :=
  Payments.table.add (id => { id, invoice, reference = new.reference, amount = new.amount.toNat, day = new.day })

def settle (id: Nat): Sql.Write Agency := Invoices.table.set [Sql.to .state Paid, Sql.to .overdue False] .id (Sql.is id)

def received (id: Nat) (new: NewPayment): Response :=
  Http.created ({ id, reference = new.reference, amount = new.amount.toNat, day = new.day }: PaymentView)

--| Takes a payment. One whose reference is known already is answered as it
--| was the first time, and refused if it isn't the same payment.
@[allow "split-transaction"] -- `Access.writing` has the transaction, round this and the look-up of the caller
def paid (id: Nat) (new: NewPayment) (): {Sql Agency, Fail, Throw ApiError} Response :=
  match (paymentBy new.reference).first.fetch with
    | Some old =>
      if old.invoice == id ∧ old.amount == new.amount.toNat ∧ old.day == new.day then received old.id new
      else Http.refuse Status.conflict "reference_used" "another payment has that reference"
    | None =>
      let Some invoice := (invoiceById id).first.fetch else noSuchInvoice
      if invoice.state != Sent then Http.refuse Status.conflict "not_payable" "only a sent invoice can be paid"
      let before := (paidSoFar id).fetch
      let after := before + new.amount.toNat.toInt
      if after > invoice.total.toInt then Http.refuse Status.unprocessable "too_much" "that is more than is left to pay"
      match (newPayment id new).save with
        | Err _ => Http.refuse Status.unprocessable "not_taken" "a payment is more than 0"
        | Ok made =>
          if after == invoice.total.toInt then
            match (settle id).save with
              | Err _ => Fail.fail "invoice ${id} could not be marked paid"
              | Ok _ => received made new
          else received made new
