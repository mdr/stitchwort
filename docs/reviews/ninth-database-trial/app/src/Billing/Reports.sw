--| What a year came to, as a report and as CSV text, and the nightly job.
namespace Billing.Reports

import Billing.Model (Agency, Credits, Customer, Customers, Invoice, Invoices, Line, Lines, Payment, Payments, State)
import Billing.Model.State (Sent)
import Billing.Money (Quantity, Rate, decimal)
import Std (Bool, Bytes, Date, Fail, Http, Int, Json, List, Map, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Response, Status)

--| The invoices sent in a year, but for the void ones.
def sentIn (year: Nat): Sql.Query Agency Invoice :=
  Invoices.table.all |> .whereIs .year (Some year) |> .where .state (Sql.isIn (State.spelling.values.filter .counts))

--| Those of any invoices that should have been paid before `today`. While
--| an invoice is disputed nothing of it is late.
def late (today: Date) (invoices: Sql.Query Agency Invoice): Sql.Query Agency Invoice :=
  invoices |> .whereIs .state Sent |> .where .due (Sql.lessThan (Some today))

type Invoiced = { count: Nat, total: Int }

def invoiced: Sql.Total Invoice Invoiced :=
  Sql.Totals.of (count total => { count, total })
    |> .with .count Sql.count
    |> .with .total (Sql.the .total).sumOrZero
    |> .total

--| What has been paid of `invoices`, by customer.
def paidOf (invoices: Sql.Query Agency Invoice): Sql.Groups Agency Nat Int :=
  Payments.table.all.join invoices Agency.paymentOf.toTarget
    |> .groupBy (Sql.ofRight .customer) (Sql.ofLeft .amount).sumOrZero

--| What has been credited of `invoices`, by customer.
def creditedOf (invoices: Sql.Query Agency Invoice): Sql.Groups Agency Nat Int :=
  Credits.table.all.join invoices Agency.creditOf.toTarget
    |> .groupBy (Sql.ofRight .customer) (Sql.ofLeft .amount).sumOrZero

--| The VAT of `invoices` for each day and rate. SQL's month of a day isn't
--| among the library's functions, so the days are added up here.
def vatByDay (invoices: Sql.Query Agency Invoice): Sql.Groups Agency (Date, Rate) Int :=
  Lines.table.all.join invoices Agency.lineOf.toTarget
    |> .groupByAll (Sql.ofRight .day, Sql.ofLeft .rate) (Sql.ofLeft .vat).sumOrZero

@[json]
type CustomerYear = {
  customer: Text,
  @[json.digits] invoices: Nat,
  @[json.digits] invoiced: Int,
  @[json.digits] paid: Int,
  @[json.digits] credited: Int,
  @[json.digits] overdue: Int,
  last: Option Text
}

@[json]
type MonthVat = {
  @[json.digits] month: Nat,
  rate: Rate,
  @[json.digits] vat: Int
}

@[json]
type YearReport = {
  @[json.digits] year: Nat,
  customers: List CustomerYear,
  vat: List MonthVat
}

--| The report of a year, as things stand `today`.
def reported (today: Date) (year: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let all := sentIn year
  let sums := (all.groupBy (Sql.the .customer) invoiced).fetch
  let paid := (paidOf all).fetch.map (group => (group.key, group.total)) |> .toMap
  let credited := (creditedOf all).fetch.map (group => (group.key, group.total)) |> .toMap
  let owed := ((late today all).groupBy (Sql.the .customer) (Sql.the .total).sumOrZero).fetch
  let part := (paidOf (late today all)).fetch.map (group => (group.key, group.total)) |> .toMap
  let off := (creditedOf (late today all)).fetch.map (group => (group.key, group.total)) |> .toMap
  let overdue :=
    owed.map (group => (group.key, group.total - (part.get group.key).getOr 0 - (off.get group.key).getOr 0)) |> .toMap
  let last := (all.firstOfEach (Sql.the .customer) [Sql.descending .number]).fetch |> Map.indexBy .customer
  let customers := (Customers.table.all |> .where .id (Sql.isIn (sums.map .key))).fetch |> Map.indexBy .id
  let vat := (vatByDay all).fetch.groupBy (group => (group.key.fst.month, group.key.snd))
  Http.ok
    ({
      year,
      customers = sums.map (group =>
        {
          customer = (customers.get group.key).map .called |> .getOr "",
          invoices = group.total.count,
          invoiced = group.total.total,
          paid = (paid.get group.key).getOr 0,
          credited = (credited.get group.key).getOr 0,
          overdue = (overdue.get group.key).getOr 0,
          last = (last.get group.key).flatMap .numberText
        })
        |> .sortOn .customer,
      vat = vat.toList.map (((month, rate), groups) => { month, rate, vat = groups.sumBy .total })
    }: YearReport)

--| A field of a CSV file, as RFC 4180 has it: in quotes if it has a comma, a
--| quote or a line break in it, and each quote in it written twice.
def field (text: Text): Text :=
  if text.toList.any (char => char == ',' ∨ char == '"' ∨ char == '\n' ∨ char == '\r') then
    "\"${text.replace "\"" "\"\""}\""
  else text

def row (fields: List Text): Text := Text.joinWith (fields.map field) "," ++ "\r\n"

def heading: List Text :=
  ["invoice", "day", "due", "state", "customer", "description", "quantity", "price", "vat rate", "net", "vat"]

--| A line of the export: one for each line of an invoice.
def exportedRow (customers: Map Nat Customer) (joined: Sql.Joined Line Invoice): List Text :=
  let line := joined.left
  let invoice := joined.right
  [
    invoice.numberText.getOr "",
    "${invoice.day}",
    (invoice.due.map .text).getOr "",
    State.spelling.word invoice.state,
    (customers.get invoice.customer).map .called |> .getOr "",
    line.description,
    (thousandthsText line.thousandths),
    decimal line.price,
    "${line.rate.percent}%",
    decimal line.net,
    decimal line.vat
  ]

def thousandthsText (count: Nat): Text := "${count / 1000}.${"${count % 1000}".padLeft 3 '0'}"

def exported (year: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let customers := Customers.table.all.fetch |> Map.indexBy .id
  let lines :=
    (Lines.table.all.join (sentIn year) Agency.lineOf.toTarget
      |> .ordered (Sql.ofRight .number).ascending
      |> .thenBy (Sql.ofLeft .position).ascending).fetch
  let text := Text.joinWith [row heading, ..lines.map (joined => row (exportedRow customers joined))] ""
  { Http.Response.empty Status.ok | body = text.utf8 }.withHeader "content-type" "text/csv; charset=utf-8"

--| Marks the invoices that should have been paid before `today`, and
--| answers those it marked, which were not marked before.
def marked (today: Date): {Sql Agency, Fail, Throw Text} List Invoice := Sql.transaction (() =>
  let found := (late today Invoices.table.all |> .whereIs .overdue False |> .orderBy .id).fetch
  match (Invoices.table.set [Sql.to .overdue True] .id (Sql.isIn (found.map .id))).save with
    | Ok _ => found
    | Err clash => Throw.throw "the overdue invoices could not be marked: ${clash}")
