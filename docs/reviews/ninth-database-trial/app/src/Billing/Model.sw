--| The records of the service and their tables.
namespace Billing.Model

import Billing.Money (Rate)
import Billing.Schema (Schema)
import Std (Bool, Date, Int, Json, List, Nat, Option, Spelling, Sql, Text, byDecision)

--| What somebody may do: a reader changes nothing, and only an admin takes
--| on staff.
type Role = | Admin | Editor | Reader

def Role.spelling: Spelling Role :=
  Spelling.of (match
    | Admin => "admin"
    | Editor => "editor"
    | Reader => "reader")

instance Role.json: Json.Codec Role := Role.spelling.json
instance Role.stored: Sql.Stored Role := Role.spelling.stored

--| Somebody who uses the service. `tokenHash` is the SHA-256 of their token,
--| which is kept nowhere.
@[sql]
type Member = { id: Nat, name: Text, role: Role, tokenHash: Text }

@[sql]
type Customer = {
  id: Nat,
  email: Text,
  country: Text,
  termDays: Nat,
  legalName: Text,
  tradingName: Option Text
}

--| What a customer is called on lists: the trading name if there is one.
def Customer.called (customer: Customer): Text := customer.tradingName.getOr customer.legalName

type State = | Draft | Sent | Disputed | Paid | Void

def State.spelling: Spelling State :=
  Spelling.of (match
    | Draft => "draft"
    | Sent => "sent"
    | Disputed => "disputed"
    | Paid => "paid"
    | Void => "void")

--| Whether an invoice in this state counts in what a year came to: every one
--| that was sent and isn't void.
def State.counts: State → Bool
  | Draft => False
  | Sent => True
  | Disputed => True
  | Paid => True
  | Void => False

instance State.json: Json.Codec State := State.spelling.json
instance State.stored: Sql.Stored State := State.spelling.stored

--| An invoice. `day` is the day it was drafted, and once it is sent the day
--| of that. `total` is what its lines come to with VAT, in cents. `year` and
--| `number` are given when it is sent. `overdue` is what the nightly job
--| marked. `toPay` is what no payment or credit has settled yet of the total.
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
  number: Option Nat,
  toPay: Nat
}

--| A line of an invoice, `thousandths` being its quantity. `net` and `vat`
--| are its rounded amounts, kept so that a rate that changes one day changes
--| no old invoice.
@[sql]
type Line = {
  id: Nat,
  invoice: Nat,
  position: Nat,
  description: Text,
  thousandths: Nat,
  price: Nat,
  rate: Rate,
  net: Nat,
  vat: Nat
}

--| Money received. `reference` is the caller's, and no two payments share one.
@[sql]
type Payment = {
  id: Nat,
  invoice: Nat,
  reference: Text,
  amount: Nat,
  day: Date
}

--| Part of an invoice's total taken back, on the day it was, and why.
@[sql]
type Credit = { id: Nat, invoice: Nat, amount: Nat, reason: Text, day: Date }

type Agency = {
  staff: List Member,
  customers: List Customer,
  invoices: List Invoice,
  lines: List Line,
  payments: List Payment,
  credits: List Credit
}

def Agency.customerOf: Sql.Link Agency Invoice Customer := Sql.link .invoices .customer (to := .customers) (key := .id)
def Agency.lineOf: Sql.Link Agency Line Invoice := Sql.link .lines .invoice (to := .invoices) (key := .id)
def Agency.paymentOf: Sql.Link Agency Payment Invoice := Sql.link .payments .invoice (to := .invoices) (key := .id)
def Agency.creditOf: Sql.Link Agency Credit Invoice := Sql.link .credits .invoice (to := .invoices) (key := .id)

def Staff.table: Sql.Table Agency Member := Sql.table .staff (key := .id) |> .withMade .id |> .withUnique .tokenHash

def Customers.table: Sql.Table Agency Customer :=
  Sql.table .customers (key := .id)
    |> .withMade .id
    |> .withUnique .email
    |> .withCheck "term_is_short" (row => row.termDays ≤ 365)
    |> .referredToBy Agency.customerOf

def Invoices.table: Sql.Table Agency Invoice :=
  Sql.table .invoices (key := .id)
    |> .withMade .id
    |> .withUniqueAll (.year, .number)
    |> .refersBy Agency.customerOf
    |> .referredToBy Agency.lineOf
    |> .referredToBy Agency.paymentOf
    |> .referredToBy Agency.creditOf

def Lines.table: Sql.Table Agency Line :=
  Sql.table .lines (key := .id) |> .withMade .id |> .withUniqueAll (.invoice, .position) |> .refersBy Agency.lineOf

def Payments.table: Sql.Table Agency Payment :=
  Sql.table .payments (key := .id)
    |> .withMade .id
    |> .withUnique .reference
    |> .withCheck "amount_is_something" (row => row.amount > 0)
    |> .refersBy Agency.paymentOf

def Credits.table: Sql.Table Agency Credit :=
  Sql.table .credits (key := .id)
    |> .withMade .id
    |> .withCheck "credit_is_something" (row => row.amount > 0)
    |> .refersBy Agency.creditOf

def Tables.all: List Sql.Described := [
  Staff.table.described,
  Customers.table.described,
  Invoices.table.described,
  Lines.table.described,
  Payments.table.described,
  Credits.table.described
]

--| What the database has and the program doesn't use: the old `customers.name`,
--| which stays until no version that reads it runs. A migration then drops it,
--| and this list is empty again.
def Tables.leftOver: List Text := ["the schema's column customers.name is not among the table's columns"]

theorem tablesFit: Schema.current.faults Tables.all = Tables.leftOver := byDecision

--| `INV-2026-0001`, and a fifth digit after the 9999th.
def numbered (year number: Nat): Text := "INV-${year}-${"${number}".padLeft 4 '0'}"

--| The invoice's number as it is printed, once it is sent.
def Invoice.numberText (invoice: Invoice): Option Text := match invoice.year, invoice.number with
  | Some year, Some number => Some (numbered year number)
  | _, _ => None

test "the printed number" := numbered 2026 1 == "INV-2026-0001" ∧ numbered 2026 12345 == "INV-2026-12345"
