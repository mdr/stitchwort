--| The list of invoices, a page at a time or whole as CSV: filters, a search
--| and an order.
namespace Billing.Listing

import Billing.Model (Agency, Customer, Customers, Invoice, Invoices, State)
import Billing.Money (decimal)
import Std (Bool, Csv, Date, Fail, Http, Json, List, Map, Nat, Option, Result, Spelling, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Response, Status)

type Sort = | DayUp | DayDown | AmountUp | AmountDown | LeftUp | LeftDown

def Sort.spelling: Spelling Sort :=
  Spelling.of (match
    | DayUp => "day"
    | DayDown => "-day"
    | AmountUp => "amount"
    | AmountDown => "-amount"
    | LeftUp => "left"
    | LeftDown => "-left")

def statesRead (text: Text): Option (List State) := ((text.splitList ',').map State.spelling.read).allSome

--| Which invoices are asked for, and in which order.
type Wanted = {
  customer: Option Nat,
  states: Option (List State),
  overdue: Option Bool,
  from: Option Date,
  until: Option Date,
  search: Option Text,
  sort: Option Sort
}

--| A page of them: those after a place in the list, from `next`.
type Ask = { wanted: Wanted, after: Option Text, limit: Option Nat }

def Paths.wanted: Path Wanted :=
  Path.of (customer states overdue from until search sort => { customer, states, overdue, from, until, search, sort })
    |> .query .customer (Hole.nat "customer")
    |> .query .states
      ((Hole.text "state").refine "list of states, such as sent,paid" statesRead (states =>
        Text.joinWith (states.map State.spelling.word) ","))
    |> .query .overdue (Hole.bool "overdue")
    |> .query .from (Hole.date "from")
    |> .query .until (Hole.date "until")
    |> .query .search (Hole.text "search")
    |> .query .sort (Hole.spelled "sort" Sort.spelling)
    |> .path

def Paths.invoices: Path Ask :=
  Path.of (wanted after limit => { wanted, after, limit })
    |> .at "invoices"
    |> .with .wanted Paths.wanted
    |> .query .after (Hole.text "after")
    |> .query .limit (Hole.nat "limit")
    |> .path

--| All of them.
type Export = { wanted: Wanted }

def Paths.export: Path Export :=
  Path.of (wanted => { wanted }) |> .at "invoices.csv" |> .with .wanted Paths.wanted |> .path

def Sort.ordered (sort: Sort) (query: Sql.Query Agency Invoice): Sql.Ordered Agency Invoice Invoice := match sort with
  | DayUp => query.ordered (Sql.ascending .day) |> .thenBy (Sql.ascending .id)
  | DayDown => query.ordered (Sql.descending .day) |> .thenBy (Sql.descending .id)
  | AmountUp => query.ordered (Sql.ascending .total) |> .thenBy (Sql.ascending .id)
  | AmountDown => query.ordered (Sql.descending .total) |> .thenBy (Sql.descending .id)
  | LeftUp => query.ordered (Sql.ascending .toPay) |> .thenBy (Sql.ascending .id)
  | LeftDown => query.ordered (Sql.descending .toPay) |> .thenBy (Sql.descending .id)

--| The invoices with the text in their reference, or of these customers.
def matching (text: Text) (customers: List Nat): Sql.Condition Invoice :=
  ((Sql.containsIgnoringCase text).on .reference).or ((Sql.isIn customers).on .customer)

--| The invoices wanted, the newest first unless `sort` says otherwise,
--| `named` being the customers the search finds.
def Wanted.list (wanted: Wanted) (named: List Nat): Sql.Ordered Agency Invoice Invoice :=
  Invoices.table.all
    |> .whereGiven .customer Sql.is wanted.customer
    |> .whereGiven .state Sql.isIn wanted.states
    |> .whereGiven .overdue Sql.is wanted.overdue
    |> .whereGiven .day Sql.atLeast wanted.from
    |> .whereGiven .day Sql.atMost wanted.until
    |> .whereThatGiven (text => matching text named) wanted.search
    |> (wanted.sort.getOr DayDown).ordered

@[json]
type Listed = {
  @[json.digits] id: Nat,
  number: Option Text,
  customer: Text,
  state: State,
  day: Date,
  due: Option Date,
  reference: Option Text,
  @[json.digits] total: Nat,
  @[json.digits] left: Nat,
  overdue: Bool
}

@[json]
type Page = { invoices: List Listed, next: Option Text }

--| The customers with the text in one of their names.
def named (text: Text): Sql.Query Agency Customer :=
  Customers.table.all
    |> .whereThat (((Sql.containsIgnoringCase text).on .legalName).or ((Sql.containsIgnoringCase text).on .tradingName))

--| The customers a search finds, and none where there is no search.
def found (search: Option Text): {Sql Agency, Fail} List Nat := match search with
  | None => []
  | Some text => (named text).fetch.map .id

--| The invoices as lists show them, with their customers' names.
def shown (invoices: List Invoice): {Sql Agency, Fail} List Listed :=
  let customers := (Customers.table.all |> .where .id (Sql.isIn (invoices.map .customer))).fetch |> Map.indexBy .id
  invoices.map (invoice =>
    {
      id = invoice.id,
      number = invoice.numberText,
      customer = (customers.get invoice.customer).map .called |> .getOr "",
      state = invoice.state,
      day = invoice.day,
      due = invoice.due,
      reference = invoice.reference,
      total = invoice.total,
      left = invoice.toPay,
      overdue = invoice.overdue
    })

--| A page of `limit` invoices of a list, from the place that `ask` names.
--| `next` is the address of the page after it. One row more than the page is
--| fetched, to know whether there is one.
def page (ask: Ask) (limit: Nat) (list: Sql.Ordered Agency Invoice Invoice) ():
    {Sql Agency, Fail, Throw ApiError} Response :=
  let Some rest := list.afterGiven ask.after
    else Http.refuse Status.badRequest "bad_after" "after: not a place in this list"
  let rows := (rest.limit (limit + 1)).fetch
  let page := rows.take limit
  let next := match page.last with
    | Some last if rows.length > limit => Some (Paths.invoices.link { ask | after = Some (list.cursor last) })
    | _ => None
  Http.ok ({ invoices = shown page, next }: Page)

--| A page of the invoices asked for, 20 of them or `limit`.
def listed (ask: Ask) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let limit := ask.limit.getOr 20
  if limit == 0 ∨ limit > 100 then Http.refuse Status.badRequest "bad_limit" "limit: from 1 to 100"
  page ask limit (ask.wanted.list (found ask.wanted.search)) ()

def heading: List Text := ["invoice", "customer", "state", "day", "due", "reference", "total", "left to pay", "overdue"]

--| A row of the export. What people wrote is kept from being a formula.
def Listed.row (invoice: Listed): List Text := [
  invoice.number.getOr "",
  Csv.notFormula invoice.customer,
  State.spelling.word invoice.state,
  "${invoice.day}",
  (invoice.due.map .text).getOr "",
  Csv.notFormula (invoice.reference.getOr ""),
  decimal invoice.total,
  decimal invoice.left,
  if invoice.overdue then "yes" else "no"
]

--| All the invoices wanted, as CSV.
def exported (ask: Export) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let rows := shown (ask.wanted.list (found ask.wanted.search)).fetch
  Http.okText "text/csv; charset=utf-8" (Csv.text [heading, ..rows.map .row])
