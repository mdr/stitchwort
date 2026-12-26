-- A list narrowed by filters that may be absent and sorted as a request asks.
-- Until the request is known, every order it may ask for is in the goal, once
-- for each field of the order that is read. So a goal about the handler is too
-- large to compute in full, and `match` looks through it with a budget. The
-- library keeps what follows an order's `from` in one field for that. A test
-- (crates/driver/tests/proofs/rewrite.rs) checks this file with little to spare.
import Std (Bool, Date, Fail, Http, Int, List, Nat, Option, Sql, Text, Throw)
import Std.Http (ApiError, Status)

@[sql]
type Customer = { id: Nat, name: Text }

@[sql]
type Invoice = {
  id: Nat,
  customer: Nat,
  day: Date,
  due: Option Date,
  reference: Option Text,
  total: Nat
}

type Agency = { customers: List Customer, invoices: List Invoice }

def Customers.table: Sql.Table Agency Customer := Sql.table .customers (key := .id)
def Invoices.table: Sql.Table Agency Invoice := Sql.table .invoices (key := .id)

type Sort = | DayUp | DayDown | AmountUp | AmountDown

type Ask = {
  customer: Option Nat,
  from: Option Date,
  until: Option Date,
  atLeast: Option Nat,
  search: Option Text,
  sort: Option Sort,
  after: Option Int,
  limit: Option Nat
}

--| The query narrowed by `narrow` if there is something to narrow it by.
def given (query: Sql.Query db row) (value: Option a) (narrow: Sql.Query db row → a → Sql.Query db row):
    Sql.Query db row :=
  match value with
    | None => query
    | Some value => narrow query value

--| The invoices past a place in the order.
def Sort.past (sort: Sort) (place: Int): Sql.Condition Invoice :=
  let day: Date := { days = place }
  match sort with
    | DayUp => (Sql.moreThan day).on .day
    | DayDown => (Sql.lessThan day).on .day
    | AmountUp => (Sql.moreThan place.toNat).on .total
    | AmountDown => (Sql.lessThan place.toNat).on .total

def Sort.ordered (sort: Sort) (query: Sql.Query Agency Invoice): Sql.Ordered Agency Invoice Invoice := match sort with
  | DayUp => query.ordered (Sql.ascending .day) |> .thenBy (Sql.ascending .id)
  | DayDown => query.ordered (Sql.descending .day) |> .thenBy (Sql.descending .id)
  | AmountUp => query.ordered (Sql.ascending .total) |> .thenBy (Sql.ascending .id)
  | AmountDown => query.ordered (Sql.descending .total) |> .thenBy (Sql.descending .id)

--| The invoices with the text in their reference, or of these customers.
def matching (text: Text) (customers: List Nat): Sql.Condition Invoice :=
  ((Sql.containsIgnoringCase text).on .reference).or ((Sql.isIn customers).on .customer)

def Ask.query (ask: Ask) (named: List Nat): Sql.Query Agency Invoice :=
  Invoices.table.all
    |> given ask.customer (query customer => query.whereIs .customer customer)
    |> given ask.from (query day => query.where .day (Sql.atLeast day))
    |> given ask.until (query day => query.where .day (Sql.atMost day))
    |> given ask.atLeast (query amount => query.where .total (Sql.atLeast amount))
    |> given ask.search (query text => query.whereThat (matching text named))
    |> given ask.after (query place => query.whereThat ((ask.sort.getOr DayDown).past place))

--| The customers whose name has the text in it.
def named (text: Text): Sql.Query Agency Customer := Customers.table.all |> .where .name (Sql.containsIgnoringCase text)

--| What the invoices asked for come to, each with its customer's name, and
--| whether there are more.
def listed (ask: Ask) (): {Sql Agency, Fail, Throw ApiError} (List (Text, Nat), Bool) :=
  let limit := ask.limit.getOr 20
  if limit == 0 ∨ limit > 100 then Http.refuse Status.badRequest "bad_limit" "limit: from 1 to 100"
  let found := match ask.search with
    | None => []
    | Some text => (named text).fetch.map .id
  let rows := (((ask.sort.getOr DayDown).ordered (ask.query found)).limit (limit + 1)).fetch
  let page := rows.take limit
  let customers := (Customers.table.all |> .where .id (Sql.isIn (page.map .customer))).fetch
  let nameOf := (id: Nat) => (customers.find (.id == id)).map .name |> .getOr ""
  (page.map (invoice => (nameOf invoice.customer, invoice.total)), rows.length > limit)

theorem listedReads ∀ (ask: Ask): Sql.OnlyReads (listed ask) := rule =>
  let limit := ask.limit.getOr 20
  let bad: Bool := limit == 0 ∨ limit > 100
  match is: bad, search: ask.search with
    | True, _ => _ => byComputing
    | False, None => _ _ _ => _ _ _ => byComputing
    | False, Some text => _ _ _ => _ _ _ => _ _ _ => byComputing
