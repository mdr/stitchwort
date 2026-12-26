--| What can be done with an invoice: drafted, changed, sent, disputed, paid,
--| credited, voided.
namespace Billing.Invoicing

import Billing.Model (
  Agency,
  Credits,
  Customer,
  Customers,
  Invoice,
  Invoices,
  Line,
  Lines,
  Payment,
  Payments,
  State,
  numbered
)
import Billing.Model.State (Disputed, Draft, Paid, Sent, Void)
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
type NewCredit = { amount: SafeNat, reason: Text }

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
  @[json.digits] credited: Nat,
  @[json.digits] toPay: Nat,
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

@[json]
type CreditView = {
  @[json.digits] id: Nat,
  @[json.digits] amount: Nat,
  reason: Text,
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

--| What of an invoice has been credited so far, in cents.
def creditedSoFar (id: Nat): Sql.One Agency Int :=
  Credits.table.all |> .whereIs .invoice id |> .total (Sql.the .amount).sumOrZero

def noSuchInvoice: {Throw ApiError} a := Http.refuse Status.notFound "no_such_invoice" "no invoice has that number"

--| The invoice with a number, or a 404.
def theInvoice (id: Nat): {Sql Agency, Fail, Throw ApiError} Invoice :=
  let Some invoice := (invoiceById id).first.fetch else noSuchInvoice
  invoice

--| The customer an invoice is to: there is one, as the column is a link.
def customerOf (invoice: Invoice): {Sql Agency, Fail, Throw ApiError} Customer :=
  let Some customer := (Customers.table.all |> .whereIs .id invoice.customer).first.fetch
    else Fail.fail "invoice ${invoice.id} has no customer"
  customer

def shown (id: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let invoice := theInvoice id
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
      credited = (creditedSoFar id).fetch.toNat,
      toPay = invoice.toPay,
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
    number = None,
    toPay = 0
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
  Invoices.table.set [Sql.to .total total, Sql.to .toPay total] .id (Sql.is id)
    |> .then (Lines.table.delete .invoice (Sql.is id))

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
def relined (id: Nat) (new: List NewLine) (): {Sql Agency, Fail, Throw ApiError} Response :=
  if !(new.all (.quantity.thousandths > 0)) then
    Http.refuse Status.unprocessable "bad_line" "a line's quantity is more than 0"
  let invoice := theInvoice id
  if invoice.state != Draft then Http.refuse Status.conflict "not_a_draft" "only a draft's lines can change"
  replaced id new ()

def patchOf (invoice: Invoice) (patch: InvoicePatch): List (Sql.Change Invoice) := [
  Sql.to .due (patch.due.on invoice.due),
  Sql.to .note (patch.note.on invoice.note),
  Sql.to .reference (patch.reference.on invoice.reference)
]

def patchTo (invoice: Invoice) (patch: InvoicePatch): Sql.Write Agency :=
  Invoices.table.set (patchOf invoice patch) .id (Sql.is invoice.id)

--| Changes a draft's note, due date and customer reference.
def patched (id: Nat) (patch: InvoicePatch) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let invoice := theInvoice id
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
def sent (today: Date) (id: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let invoice := theInvoice id
  if invoice.state != Draft then Http.refuse Status.conflict "not_a_draft" "only a draft can be sent"
  if invoice.total == 0 then Http.refuse Status.conflict "nothing_to_pay" "an invoice of nothing can't be sent"
  let customer := customerOf invoice
  let year := today.year.toNat
  let last := (lastNumber year).fetch
  let number := (last.getOr 0).toNat + 1
  let due := invoice.due.getOr (today.addDays customer.termDays.toInt)
  savedOr (Http.ok (numbered year number)) "the invoice could not be sent" (sendAs id year number today due).save

def voidIt (id: Nat): Sql.Write Agency := Invoices.table.set [Sql.to .state Void, Sql.to .overdue False] .id (Sql.is id)

def disputeIt (id: Nat): Sql.Write Agency :=
  Invoices.table.set [Sql.to .state Disputed, Sql.to .overdue False] .id (Sql.is id)

--| The customer disputes a sent invoice: until that is resolved it takes no
--| payment, and isn't late.
def disputed (id: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let invoice := theInvoice id
  if invoice.state != Sent then Http.refuse Status.conflict "not_disputable" "only a sent invoice can be disputed"
  savedOr Http.noContent "the invoice could not be disputed" (disputeIt id).save

def resolveIt (id: Nat): Sql.Write Agency := Invoices.table.set [Sql.to .state Sent] .id (Sql.is id)

--| A dispute ends with the invoice standing as it was sent. (If it ends the
--| other way the invoice is voided.)
def resolved (id: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let invoice := theInvoice id
  if invoice.state != Disputed then Http.refuse Status.conflict "not_disputed" "that invoice is not disputed"
  savedOr Http.noContent "the invoice could not be sent back" (resolveIt id).save

--| Voids a draft, or a sent or disputed invoice nothing has been paid or credited of:
--| money that came in has to be given back first, and this service knows of
--| no refunds.
def voided (id: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let invoice := theInvoice id
  if invoice.state != Draft ∧ invoice.state != Sent ∧ invoice.state != Disputed then
    Http.refuse Status.conflict "not_voidable" "only a draft or a sent or disputed invoice can be voided"
  if invoice.toPay != invoice.total then
    Http.refuse Status.conflict "part_paid" "some of that invoice is paid or credited"
  savedOr Http.noContent "the invoice could not be voided" (voidIt id).save

-- What payments and credits share

--| Takes `amount` off what is left to pay of an invoice, which is paid when
--| nothing is.
def settling (invoice: Invoice) (amount: Nat): List (Sql.Change Invoice) :=
  let left := invoice.toPay - amount
  [
    Sql.to .toPay left,
    Sql.to .state (if left == 0 then Paid else invoice.state),
    Sql.to .overdue (invoice.overdue ∧ left != 0)
  ]

def settle (invoice: Invoice) (amount: Nat): Sql.Write Agency :=
  Invoices.table.set (settling invoice amount) .id (Sql.is invoice.id)

--| Saves `entry`, which settles `amount` more of an invoice, if that much is
--| left. `refused` is what a caller is told of an entry that can't be saved.
def settledBy (invoice: Invoice) (amount: Nat) (entry: Sql.Add Agency) (refused: Text) (answer: Nat → Response) ():
    {Sql Agency, Fail, Throw ApiError} Response :=
  if amount > invoice.toPay then Http.refuse Status.unprocessable "too_much" "that is more than is left to pay"
  match entry.save with
    | Err _ => Http.refuse Status.unprocessable "not_taken" refused
    | Ok made =>
      match (settle invoice amount).save with
        | Err _ => Fail.fail "what is left to pay of invoice ${invoice.id} could not be saved"
        | Ok _ => answer made

-- Payments

def paymentBy (reference: Text): Sql.Query Agency Payment := Payments.table.all |> .whereIs .reference reference

def newPayment (invoice: Nat) (new: NewPayment): Sql.Add Agency :=
  Payments.table.add (id => { id, invoice, reference = new.reference, amount = new.amount.toNat, day = new.day })

def received (new: NewPayment) (id: Nat): Response :=
  Http.created ({ id, reference = new.reference, amount = new.amount.toNat, day = new.day }: PaymentView)

--| Takes a payment whose reference is new.
def firstPaid (id: Nat) (new: NewPayment) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let invoice := theInvoice id
  if invoice.state != Sent then Http.refuse Status.conflict "not_payable" "only a sent invoice can be paid"
  settledBy invoice new.amount.toNat (newPayment id new) "a payment is more than 0" (received new) ()

--| Takes a payment. One whose reference is known already is answered as it
--| was the first time, and refused if it isn't the same payment.
def paid (id: Nat) (new: NewPayment) (): {Sql Agency, Fail, Throw ApiError} Response :=
  match (paymentBy new.reference).first.fetch with
    | Some old =>
      if old.invoice == id ∧ old.amount == new.amount.toNat ∧ old.day == new.day then received new old.id
      else Http.refuse Status.conflict "reference_used" "another payment has that reference"
    | None => firstPaid id new ()

-- Credits

def newCredit (today: Date) (invoice: Nat) (new: NewCredit): Sql.Add Agency :=
  Credits.table.add (id => { id, invoice, amount = new.amount.toNat, reason = new.reason, day = today })

--| Takes back part of a sent or paid invoice, or all of it, as far as it
--| isn't settled yet. What is paid can't be credited, since this service
--| knows of no refunds: so of a paid invoice there is nothing left to credit.
def credited (today: Date) (id: Nat) (new: NewCredit) (): {Sql Agency, Fail, Throw ApiError} Response :=
  if new.reason.trim == "" then Http.refuse Status.unprocessable "no_reason" "a credit has a reason"
  let invoice := theInvoice id
  if invoice.state != Sent ∧ invoice.state != Paid then
    Http.refuse Status.conflict "not_creditable" "only a sent or paid invoice can be credited"
  settledBy invoice new.amount.toNat
    (newCredit today id new)
    "a credit is more than 0"
    (made => Http.created ({ id = made, amount = new.amount.toNat, reason = new.reason, day = today }: CreditView))
    ()
