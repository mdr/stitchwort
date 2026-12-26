-- A long list a page at a time: the rows after the last one seen, in the
-- list's own order, with filters that a request may leave out. The cursor in
-- the link to the next page is made from the order and a row, so nothing can
-- compare it by another order. A theorem says that the pages are the list.
import Std (Bool, Date, Eq, Fail, Http, List, Nat, Option, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Response, Status)
import Std.Sql.Way (Kept)

@[sql]
type Invoice = {
  id: Nat,
  customer: Nat,
  day: Date,
  due: Option Date,
  reference: Text
}

type Books = { invoices: List Invoice }

def Invoices.table: Sql.Table Books Invoice := Sql.table .invoices (key := .id)

--| What a request may ask for: each part may be left out.
type Ask = {
  customers: Option (List Nat),
  from: Option Date,
  search: Option Text,
  after: Option Text
}

def numbersRead (text: Text): Option (List Nat) := ((text.splitList ',').map .toNat).allSome

def Paths.invoices: Path Ask :=
  Path.of (customers from search after => { customers, from, search, after })
    |> .at "invoices"
    |> .query .customers
      ((Hole.text "customer").refine "list of customers, such as 3,7" numbersRead (.map .toText |> .joinWith ","))
    |> .query .from (Hole.date "from")
    |> .query .search (Hole.text "search")
    |> .query .after (Hole.text "after")
    |> .path

--| The invoices asked for.
def Ask.found (ask: Ask): Sql.Query Books Invoice :=
  Invoices.table.all
    |> .whereGiven .customer Sql.isIn ask.customers
    |> .whereGiven .day Sql.atLeast ask.from
    |> .whereGiven .reference Sql.containsIgnoringCase ask.search

--| The newest first.
def Ask.sorted (ask: Ask): Sql.Ordered Books Invoice Invoice :=
  ask.found.ordered (Sql.descending .day) |> .thenBy (Sql.descending .id)

@[json]
type Page = { invoices: List Text, next: Option Text }

--| A page of two, and the link to the next where there is more: one row more
--| than the page is fetched, to know.
def listed (ask: Ask): {Sql Books, Fail, Throw ApiError} Response :=
  let sorted := ask.sorted
  let Some rest := sorted.afterGiven ask.after
    else Http.refuse Status.badRequest "bad_after" "after: not a place in this list"
  let rows := (rest.limit 3).fetch
  let page := rows.take 2
  let next := match page.last with
    | Some last if rows.length > 2 => Some (Paths.invoices.link { ask | after = Some (sorted.cursor last) })
    | _ => None
  Http.ok ({ invoices = page.map .reference, next }: Page)

def invoice (id customer day: Nat) (due: Option Date) (reference: Text): Invoice :=
  { id, customer, day = (Date.of 2026 12 1).addDays day.toInt, due, reference }

def lamp: Invoice := invoice (id := 3) (customer := 7) (day := 4) None "lamp"

def books: Books := {
  invoices = [
    invoice 1 3 0 None "desk",
    invoice 2 3 4 (Some (Date.of 2027 1 4)) "chair",
    lamp,
    invoice 4 3 2 (Some (Date.of 2026 12 9)) "desk again",
    invoice 5 9 4 None "shelf"
  ]
}

def nothing: Ask := { customers = None, from = None, search = None, after = None }

--| The status and the page that an address answers.
def answered (ask: Ask): (Nat, Text) :=
  let answer := (Sql.onModel books Kept (() => Fail.toResult (() => Throw.toResult (() => listed ask)))).snd
  match answer with
    | Ok (Ok response) => (response.status.code, response.body.toText.getOr "")
    | Ok (Err refusal) => (refusal.status.code, refusal.code)
    | Err _ => (500, "")

test "the pages, by the links, are the whole list" :=
  (nothing.sorted.pages books 2 9).map (.map .id) == [[5, 3], [2, 4], [1]]

test "a page, and the one after its last invoice" :=
  let later := { nothing | after = Some (nothing.sorted.cursor lamp) }
  let first := answered nothing
  first.fst == 200
    ∧ first.snd.startsWith "{\"invoices\":[\"shelf\",\"lamp\"],\"next\":\"/invoices?after="
    ∧ first.snd.endsWith "${Paths.invoices.link later}\"}"
    ∧ (answered later).snd.startsWith "{\"invoices\":[\"chair\",\"desk again\"],\"next\":"
    ∧ answered { later | from = Some (Date.of 2026 12 4) } == (200, "{\"invoices\":[\"chair\"]}")

test "a filter left out asks for nothing" :=
  nothing.sorted.statement.text
    == "select \"id\", \"customer\", \"day\", \"due\", \"reference\" from \"invoices\" order by \"day\" desc, \"id\" desc"
    ∧ ({ nothing | customers = Some [3], search = Some "DESK" }.sorted.run books).map .id == [4, 1]

test "a cursor of another list's order is refused, and so is one made up" :=
  let other := (Invoices.table.all.orderBy .id).cursor lamp
  (answered { nothing | after = Some other }) == (400, "bad_after")
    ∧ (answered { nothing | after = Some "20" }).fst == 400

--| What is sent for the second page: one comparison, which an index on
--| `(day, id)` serves.
test "the page after an invoice, as it is sent" :=
  let sorted := Invoices.table.all.ordered (Sql.descending .day) |> .thenBy (Sql.descending .id)
  match sorted.after (sorted.cursor lamp) with
    | None => False
    | Some rest => rest.statement.text.contains "where (\"day\", \"id\") < ($1, $2) order by \"day\" desc, \"id\" desc"

--| An order by a column that may be null: the ones with no day due come last
--| going up, and the pages go on into them.
test "by the day due, those with none last" :=
  let sorted := Invoices.table.all.ordered (Sql.ascending .due) |> .thenBy (Sql.ascending .id)
  (sorted.pages books 2 9).map (.map .id) == [[4, 2], [1, 3], [5]]

--| Whatever is asked for, and however long a page is, the pages one after
--| another are the whole list, each invoice once. That the order ends in the
--| table's key is found by computing, whichever filters are left out.
theorem pagesAreAll ∀ (ask: Ask) (state: Books) (size: Nat)
    (some: 0 < size) (keyed: Invoices.table.Keyed state):
    (ask.sorted.pages state size (ask.sorted.rows state).length).concat = ask.sorted.run state :=
  Invoices.table.pagesAreAll .id keyed ask.sorted byComputing (_ => byComputing) byComputing some (Nat.leRefl _)

-- What the library's lemma leaves to say of a list it isn't made for, such as
-- one of a join: that no two rows are level, by a column that tells them apart
-- (`Sql.Ordered.apartByKey`), and that its columns can be gone on from.

--| The order ends in the key, so invoices level in it have one number.
theorem sortedTells ∀ (ask: Ask) (first second: Invoice)
    (level: ask.sorted.rank first = ask.sorted.rank second):
    first.id = second.id :=
  let place := List.consInjectiveHead (Eq.cong (.drop 1) level)
  let numbers: 0 - first.id.toInt = 0 - second.id.toInt := List.consInjectiveHead (Eq.cong .snd place)
  arithmetic

--| No two invoices asked for are level, said of their numbers by hand.
theorem sortedApart ∀ (ask: Ask) (state: Books)
    (keys: List.Distinct (state.invoices.map .id)):
    List.Distinct ((ask.sorted.rows state).map ask.sorted.rank) :=
  let all := Invoices.table.all
  let ofCustomers := all.whereGivenKeys .customer Sql.isIn ask.customers .id state keys
  let since := Sql.Query.whereGivenKeys _ .day Sql.atLeast ask.from .id state ofCustomers
  let found := Sql.Query.whereGivenKeys _ .reference Sql.containsIgnoringCase ask.search .id state since
  ask.sorted.apartByKey .id (ask.sorted.rows state) (sortedTells ask) found
