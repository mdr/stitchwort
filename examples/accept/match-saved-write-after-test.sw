-- As match-saved-write-of-wide-table.sw, with a test of the invoice's state
-- before the write. The goal is then very large once computed: both proofs ran
-- out of resources, and the `match` on the test was later made only on the goal
-- as it is written, with a warning. `patchedAlone` has no transaction around it,
-- so its goal is larger still from the first step. (docs/guide, chapter 15;
-- SW-8550)
import Std (auto, Bool, Date, Fail, Int, Json, List, Nat, Option, Result, Spelling, Sql, Text, Throw)

type State = | Draft | Sent | Paid | Void

def State.spelling: Spelling State :=
  Spelling.of (match
    | Draft => "draft"
    | Sent => "sent"
    | Paid => "paid"
    | Void => "void")

instance State.stored: Sql.Stored State := State.spelling.stored

@[sql]
type Customer = { id: Nat, name: Text }

@[sql]
type Invoice = {
  id: Nat,
  customer: Nat,
  state: State,
  day: Date,
  due: Option Date,
  note: Option Text,
  reference: Option Text,
  total: Nat,
  overdue: Bool,
  year: Option Nat,
  number: Option Nat
}

@[sql]
type Line = { id: Nat, invoice: Nat, position: Nat, text: Text }

@[sql]
type Payment = {
  id: Nat,
  invoice: Nat,
  reference: Text,
  amount: Nat,
  day: Date
}

type Agency = {
  customers: List Customer,
  invoices: List Invoice,
  lines: List Line,
  payments: List Payment
}

def Agency.customerOf: Sql.Link Agency Invoice Customer := Sql.link .invoices .customer (to := .customers) (key := .id)
def Agency.lineOf: Sql.Link Agency Line Invoice := Sql.link .lines .invoice (to := .invoices) (key := .id)
def Agency.paymentOf: Sql.Link Agency Payment Invoice := Sql.link .payments .invoice (to := .invoices) (key := .id)

def Invoices.table: Sql.Table Agency Invoice :=
  Sql.table .invoices (key := .id)
    |> .withMade .id
    |> .withUniqueAll (.year, .number)
    |> .refersBy Agency.customerOf
    |> .referredToBy Agency.lineOf
    |> .referredToBy Agency.paymentOf

def invoiceById (id: Nat): Sql.Query Agency Invoice := Invoices.table.all |> .whereIs .id id

type InvoicePatch = {
  due: Json.Patch Date,
  note: Json.Patch Text,
  reference: Json.Patch Text
}

def patchTo (invoice: Invoice) (patch: InvoicePatch): Sql.Write Agency :=
  let changes := [Sql.to .due (patch.due.on invoice.due)]
  Invoices.table.set changes .id (Sql.is invoice.id)

def patched (id: Nat) (patch: InvoicePatch) (): {Sql Agency, Fail, Throw Text} () := Sql.transaction (() =>
  let Some invoice := (invoiceById id).first.fetch else Throw.throw "none"
  if invoice.state != State.Draft then Throw.throw "not a draft"
  match (patchTo invoice patch).save with
    | Err _ => Throw.throw "no"
    | Ok _ => ())

@[allow "split-transaction"] -- a proof about one without a transaction is the point
def patchedAlone (id: Nat) (patch: InvoicePatch) (): {Sql Agency, Fail, Throw Text} () :=
  let Some invoice := (invoiceById id).first.fetch else Throw.throw "none"
  if invoice.state != State.Draft then Throw.throw "not a draft"
  match (patchTo invoice patch).save with
    | Err _ => Throw.throw "no"
    | Ok _ => ()

theorem invoicesKeep: Invoices.table.Keeps Invoices.table.Enforced := _ _ _ _ => auto

theorem patchedKeeps ∀ (agency: Agency) (way: Sql.Way) (id: Nat)
    (patch: InvoicePatch) (before: Invoices.table.Enforced agency):
    Sql.keeps Invoices.table.Enforced agency way (Sql.outcome (patched id patch)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (invoiceById id).first.means way agency with
      | None => before
      | Some invoice =>
        match draft: invoice.state != State.Draft with
          | True => before
          | False =>
            match saved: (patchTo invoice patch).apply agency with
              | Err _ => before
              | Ok after => invoicesKeep.set before saved

theorem patchedAloneKeeps ∀ (agency: Agency) (way: Sql.Way) (closed: Sql.Closed) (id: Nat)
    (patch: InvoicePatch) (before: Invoices.table.Enforced agency):
    Sql.Within
      [r := Text]
      Invoices.table.Enforced
      (left _ => Invoices.table.Enforced left)
      closed
      agency
      agency
      way
      (patchedAlone id patch) :=
  match found: (invoiceById id).first.means way agency with
    | None => before
    | Some invoice =>
      match draft: invoice.state != State.Draft with
        | True => before
        | False =>
          match saved: (patchTo invoice patch).apply agency with
            | Err _ => before
            | Ok after => invoicesKeep.set before saved
