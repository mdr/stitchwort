--| The list of invoices: filters, a search, an order, and a page at a time.
namespace Billing.Listing

import Billing.Model (Agency, Customers, Invoice, Invoices, Payments, State)
import Std (Bool, Date, Fail, FieldOf, Http, Int, Json, List, Map, Nat, Option, Result, Spelling, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Response, Status)

type Sort = | DayUp | DayDown | AmountUp | AmountDown

def Sort.spelling: Spelling Sort :=
  Spelling.of (match
    | DayUp => "day"
    | DayDown => "-day"
    | AmountUp => "amount"
    | AmountDown => "-amount")

--| Where a page ended: what the last invoice was sorted by, a day counted as
--| `Date.days` or an amount in cents, and its number. As text, `20448.17`.
type Cursor = { place: Int, id: Nat }

def Cursor.text (cursor: Cursor): Text := "${cursor.place}.${cursor.id}"

def Cursor.read (text: Text): Option Cursor :=
  let Some (place, id) := text.splitOnce "." else None
  let Some place := place.toInt else None
  let Some id := id.toNat else None
  Some { place, id }

def statesRead (text: Text): Option (List State) := ((text.splitList ',').map State.spelling.read).allSome

type Ask = {
  customer: Option Nat,
  states: Option (List State),
  from: Option Date,
  until: Option Date,
  search: Option Text,
  sort: Option Sort,
  after: Option Cursor,
  limit: Option Nat
}

def Paths.invoices: Path Ask :=
  Path.of (customer states from until search sort after limit =>
    { customer, states, from, until, search, sort, after, limit })
    |> .at "invoices"
    |> .query .customer (Hole.nat "customer")
    |> .query .states
      ((Hole.text "state").refine "list of states, such as sent,paid" statesRead (states =>
        Text.joinWith (states.map State.spelling.word) ","))
    |> .query .from (Hole.date "from")
    |> .query .until (Hole.date "until")
    |> .query .search (Hole.text "search")
    |> .query .sort (Hole.spelled "sort" Sort.spelling)
    |> .query .after ((Hole.text "after").refine "place in the list, from `next`" Cursor.read .text)
    |> .query .limit (Hole.nat "limit")
    |> .path

--| The query narrowed by `narrow` if there is something to narrow it by.
def given (query: Sql.Query db row) (value: Option a) (narrow: Sql.Query db row → a → Sql.Query db row):
    Sql.Query db row :=
  match value with
    | None => query
    | Some value => narrow query value

--| The invoices past a place in an order by `of` and then by number.
def past (beyond: a → Sql.Test a) (of: FieldOf Invoice a) (place: a) (id: Nat) (further: Nat → Sql.Test Nat)
    [auto stored: Sql.Stored a] [auto eq: Std.DecEq a]:
    Sql.Condition Invoice :=
  ((beyond place).on of).or (((Sql.is place).on of).and ((further id).on .id))

def Sort.past (sort: Sort) (cursor: Cursor): Sql.Condition Invoice :=
  let day: Date := { days = cursor.place }
  let amount := cursor.place.toNat
  match sort with
    | DayUp => past Sql.moreThan .day day cursor.id Sql.moreThan
    | DayDown => past Sql.lessThan .day day cursor.id Sql.lessThan
    | AmountUp => past Sql.moreThan .total amount cursor.id Sql.moreThan
    | AmountDown => past Sql.lessThan .total amount cursor.id Sql.lessThan

def Sort.ordered (sort: Sort) (query: Sql.Query Agency Invoice): Sql.Ordered Agency Invoice Invoice := match sort with
  | DayUp => query.ordered (Sql.ascending .day) |> .thenBy (Sql.ascending .id)
  | DayDown => query.ordered (Sql.descending .day) |> .thenBy (Sql.descending .id)
  | AmountUp => query.ordered (Sql.ascending .total) |> .thenBy (Sql.ascending .id)
  | AmountDown => query.ordered (Sql.descending .total) |> .thenBy (Sql.descending .id)

def Sort.cursor (sort: Sort) (invoice: Invoice): Cursor := {
  place = match sort with
    | DayUp => invoice.day.days
    | DayDown => invoice.day.days
    | AmountUp => invoice.total.toInt
    | AmountDown => invoice.total.toInt,
  id = invoice.id
}

--| The invoices with the text in their reference, or of these customers.
def matching (text: Text) (customers: List Nat): Sql.Condition Invoice :=
  ((Sql.containsIgnoringCase text).on .reference).or ((Sql.isIn customers).on .customer)

--| What `ask` asks for, `named` being the customers its search finds.
def Ask.query (ask: Ask) (named: List Nat): Sql.Query Agency Invoice :=
  Invoices.table.all
    |> given ask.customer (query customer => query.whereIs .customer customer)
    |> given ask.states (query states => query.where .state (Sql.isIn states))
    |> given ask.from (query day => query.where .day (Sql.atLeast day))
    |> given ask.until (query day => query.where .day (Sql.atMost day))
    |> given ask.search (query text => query.whereThat (matching text named))
    |> given ask.after (query cursor => query.whereThat ((ask.sort.getOr DayDown).past cursor))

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
  overdue: Bool
}

@[json]
type Page = { invoices: List Listed, next: Option Text }

--| The customers whose name has the text in it.
def named (text: Text): Sql.Query Agency Billing.Model.Customer :=
  Customers.table.all |> .where .name (Sql.containsIgnoringCase text)

--| A page of the invoices asked for, 20 of them or `limit`, the newest
--| first unless `sort` says otherwise. `next` is the address of the page
--| after it. One row more than the page is fetched, to know whether there is
--| one.
def listed (ask: Ask) (): {Sql Agency, Fail, Throw ApiError} Response :=
  let limit := ask.limit.getOr 20
  if limit == 0 ∨ limit > 100 then Http.refuse Status.badRequest "bad_limit" "limit: from 1 to 100"
  let sort := ask.sort.getOr DayDown
  let found := match ask.search with
    | None => []
    | Some text => (named text).fetch.map .id
  let rows := ((sort.ordered (ask.query found)).limit (limit + 1)).fetch
  let page := rows.take limit
  let names := (Customers.table.all |> .where .id (Sql.isIn (page.map .customer))).fetch |> Map.indexBy .id
  let next := match page.last with
    | Some last =>
      if rows.length > limit then Some (Paths.invoices.link { ask | after = Some (sort.cursor last) }) else None
    | None => None
  Http.ok
    ({
      invoices = page.map (invoice =>
        {
          id = invoice.id,
          number = invoice.numberText,
          customer = (names.get invoice.customer).map .name |> .getOr "",
          state = invoice.state,
          day = invoice.day,
          due = invoice.due,
          reference = invoice.reference,
          total = invoice.total,
          overdue = invoice.overdue
        }),
      next
    }: Page)
