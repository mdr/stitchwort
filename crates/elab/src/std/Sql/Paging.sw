import Sql.Piece (Raw, Hole)
import Sql.Value (Whole, Words)
import Sql.Wrong (NoColumn)

-- A long list a page at a time: the rows after the last one seen, in
-- whatever order the list has, and the text that says where that was.

--| What tells one order from another in a cursor: a number worked out from
--| the order's SQL. It is no secret and guards nothing: it makes a cursor
--| of one order refused by another, though both are by a number.
def Sql.Ordered.mark (ordered: Sql.Ordered db row out): Text :=
  let sum := (ordered.by.joinWith ", ").toList.foldLeft 7 (sum char => (sum * 31 + char.toNat) % 4294967296)
  sum.toText

--| What a cursor keeps of a row for one column of an order. An order made
--| by hand may say nothing of it.
def Sql.Onward.kept (onward: Option (Sql.Onward row)) (r: row): Option Text := match onward with
  | Some onward => onward.text r
  | None => None

--| What a cursor keeps of a row, for each column of the order.
def Sql.Ordered.kept (ordered: Sql.Ordered db row out) (r: row): List (Option Text) :=
  ordered.onwards.map (onward => Sql.Onward.kept onward r)

--| A row's place in the order as it is read back from what a cursor keeps.
def Sql.Order.placeKept (order: Sql.Order row) (r: row): Option (Int, List Int) := match order.onward with
  | Some onward => (onward.read (onward.text r)).map .rank
  | None => None

--| Where a list has got to, as a text for a link: what the order looks at
--| in the row, and which order that is ([`Sql.Ordered.mark`]). Give it the
--| last row shown, and [`Sql.Ordered.after`] goes on from there.
--|
--| Whoever has the text can read those values and write others: it lets
--| nobody see a row the query doesn't have, and an order by a column that
--| nobody may know would tell it.
def Sql.Ordered.cursor (ordered: Sql.Ordered db row out) (last: row): Text :=
  Json.encodeText [Some ordered.mark, ..ordered.kept last]

--| The columns of an order each with the value a cursor has for it: `None`
--| where one is no value of its column, there are more or fewer of them, or
--| a column can't be gone on from.
def Sql.Onward.places: (onwards: List (Option (Sql.Onward row)))
      → (texts: List (Option Text))
      → Option (List (Sql.Onward row, Sql.Place))
  | [], [] => Some []
  | [Some onward, ..onwards], [text, ..texts] =>
    match onward.read text, Sql.Onward.places onwards texts with
      | Some place, Some rest => Some [(onward, place), ..rest]
      | _, _ => None
  | _, _ => None

--| The condition that a row comes after a place, one column after another:
--| further on in the first, or level there and further on in the rest.
--| `None` where no row can be.
def Sql.Onward.further (naming: Text → Text): (steps: List (Sql.Onward row, Sql.Place)) → Option (List Sql.Piece)
  | [] => None
  | [(onward, place), ..rest] =>
    let subject := onward.subject naming
    let later := (Sql.Onward.further naming rest).map (pieces =>
      [Raw "(", ..place.level subject] ++ [Raw ") and (", ..pieces] ++ [Raw ")"])
    match place.further subject, later with
      | Some here, Some later => Some ([Raw "(", ..here] ++ [Raw ") or (", ..later] ++ [Raw ")"])
      | Some here, None => Some here
      | None, later => later

--| The condition as one comparison of all the columns, `("day", "id") <
--| ($1, $2)`: `None` where that says something else, which is where one
--| column goes up and another down, where one may be null, and where no
--| column can hold the value.
def Sql.Onward.together (naming: Text → Text) (down: Bool) (steps: List (Sql.Onward row, Sql.Place)):
    Option (List Sql.Piece) :=
  let sent :=
    (steps.map ((onward, place) =>
      if onward.nullable || onward.down != down then None else place.value.map (value => [Hole value]))).allSome
  sent.map (values =>
    let subjects := (steps.map ((onward, _) => onward.subject naming)).joinWith ", "
    [Raw "(${subjects}) ${if down then "<" else ">"} (", ..Sql.Piece.join values ", "] ++ [Raw ")"])

--| The condition that a row comes after a place, as it is sent. One
--| comparison of all the columns where that says it
--| ([`Sql.Onward.together`]). Otherwise the longer condition, and before it,
--| where one says it, a bound on the first column, which an index that
--| begins with it serves.
def Sql.Onward.after (naming: Text → Text) (steps: List (Sql.Onward row, Sql.Place)): List Sql.Piece :=
  match steps, Sql.Onward.further naming steps with
    | _, None => [Raw "false"]
    | [_], Some further => further
    | [], Some further => further
    | [(onward, place), .._], Some further =>
      match Sql.Onward.together naming onward.down steps, place.bound (onward.subject naming) with
        | Some together, _ => together
        | None, Some bound => [Raw "(", ..bound] ++ [Raw ") and (", ..further] ++ [Raw ")"]
        | None, None => further

--| The steps a cursor gives this order, or `None` for a text that is no
--| cursor of it.
def Sql.Ordered.steps (ordered: Sql.Ordered db row out) (cursor: Text): Option (List (Sql.Onward row, Sql.Place)) :=
  match Json.decodeText [a := List (Option Text)] cursor with
    | Ok [Some mark, ..texts] =>
      if mark == ordered.mark && !(texts.isEmpty) then Sql.Onward.places ordered.onwards texts else None
    | _ => None

--| Whether a row comes after a place in the order, and not level with it.
def Sql.Ordered.isAfter (ordered: Sql.Ordered db row out) (place: List (Int, List Int)) (r: row): Bool :=
  !(Ordering.isLessEq (Ord.compare (ordered.rank r) place))

--| The rows after the place that the steps say, in the same order.
def Sql.Ordered.beyond (ordered: Sql.Ordered db row out) (steps: List (Sql.Onward row, Sql.Place)):
    Sql.Ordered db row out :=
  { ordered |
    tailWith = more => ordered.tailWith [Sql.Onward.after ordered.naming steps, ..more],
    rows = state => (ordered.rows state).filter (ordered.isAfter (steps.map (.snd.rank)))
  }

--| The rows that come after the one a cursor was made of
--| ([`Sql.Ordered.cursor`]), in the same order, and `None` for a text that
--| isn't a cursor of this order: one of another order, or one that somebody
--| wrote by hand. For a cursor that a request may leave out there is
--| [`Sql.Ordered.afterGiven`].
--|
--| A page of twenty is the rows after the last one seen, cut to twenty:
--|
--|   let sorted := Invoices.table.all.ordered (Sql.descending .day) |> .thenBy (Sql.descending .id)
--|   let Some rest := sorted.after cursor else …
--|   let page := (rest.limit 20).fetch
--|
--| and the next page is after `sorted.cursor` of the last row of this one.
--| Nothing says twice what the order is, so the two can't disagree. A
--| `limit` counts from the place, whichever of the two is written first.
--|
--| End the order with the table's key. Rows level with the last one seen in
--| every column are not after it, so a page that ends among several would
--| lose the rest of them. With no two rows level, the pages one after another
--| are the whole list, each row once ([`Sql.Ordered.pagesAreAll`]). A row
--| that is added or moved in between is in a later page if its place is after
--| the last one seen, and in none if it is before: no row comes twice because
--| of another, and none is passed over, as with pages counted by number.
--|
--| Nulls are where the order puts them, last going up and first going down,
--| and a text is compared by code point, as the order itself does.
--|
--| Where all the columns go one way and none may be null, what is sent is one
--| comparison, `("day", "id") < ($1, $2)`, which an index on the same columns
--| in the same order serves. Otherwise it is the longer condition, with a
--| bound on the first column in front, `"day" <= $1`, for an index that begins
--| with it. (Not for a column going up that may be null, whose nulls come
--| after every place.)
--|
--| After a `select` a cursor is still made of a whole row, which the answer
--| no longer has: choose the values in the program, from the page's rows.
def Sql.Ordered.after (ordered: Sql.Ordered db row out) (cursor: Text): Option (Sql.Ordered db row out) :=
  (ordered.steps cursor).map ordered.beyond

--| The rows after a cursor where there is one, and all of them where there is
--| none: a list's first page is asked for with no cursor. `None` is still the
--| answer to a text that is no cursor of this order
--| ([`Sql.Ordered.after`]), which a service refuses:
--|
--|   let Some rest := sorted.afterGiven ask.after
--|     else Http.refuse Status.badRequest "bad_after" "after: not a place in this list"
def Sql.Ordered.afterGiven (ordered: Sql.Ordered db row out) (cursor: Option Text): Option (Sql.Ordered db row out) :=
  match cursor with
    | None => Some ordered
    | Some cursor => ordered.after cursor

--| The answers to a whole list read a page of `size` rows at a time, each
--| page after the last row of the one before it, on a model where nothing
--| changes in between. `most` is how many pages to read at most. For proofs
--| and tests: [`Sql.Ordered.pagesAreAll`].
def Sql.Ordered.pages (ordered: Sql.Ordered db row out) (state: db) (size most: Nat): List (List out) := match most with
  | Zero => []
  | Succ most =>
    match ((ordered.whole state).take size).last with
      | None => []
      | Some last =>
        let later := match ordered.after (ordered.cursor last) with
          | None => []
          | Some next => next.pages state size most
        [(ordered.limit size).run state, ..later]

--| For this library's tests: what is sent for the rows after `last`, from
--| the `where` on.
def Sql.Example.sentAfter (ordered: Sql.Ordered db row out) (last: row): (Text, List Sql.Value) :=
  match ordered.after (ordered.cursor last) with
    | None => ("no cursor of this order", [])
    | Some rest =>
      let statement := rest.statement
      match statement.text.splitOnce " where " with
        | Some (_, condition) => (condition, statement.values)
        | None => (statement.text, statement.values)

--| For this library's tests: a row with a text to order by.
type Sql.Example.Entry = { id: Nat, name: Text }

--| For this library's tests: some of them, as something to put in order.
def Sql.Example.entries: Sql.From (List Sql.Example.Entry) Sql.Example.Entry := {
  name = "entries",
  columns = ["\"id\"", "\"name\""],
  source = [Raw "\"entries\""],
  rows = rows => rows,
  read = _ => Err { table = "entries", column = "", wrong = NoColumn }
}

test "Sql: after a row, columns that all go one way are compared together" :=
  let up := Sql.Example.entries.ordered (Sql.byCodePoint .name).ascending |> .thenBy (Sql.ascending .id)
  let down := Sql.Example.entries.ordered (Sql.byCodePoint .name).descending |> .thenBy (Sql.descending .id)
  let last := { id = 3, name = "x" }
  let rows := [(1, "b"), (2, "a"), (3, "b"), (4, "é"), (5, "a")].map ((id, name) => ({ id, name }: Sql.Example.Entry))
  Sql.Example.sentAfter up last
    == ("(\"name\" collate \"C\", \"id\") > ($1, $2) order by \"name\" collate \"C\", \"id\"", [Words "x", Whole 3])
    ∧ (Sql.Example.sentAfter down last).fst
      == "(\"name\" collate \"C\", \"id\") < ($1, $2) order by \"name\" collate \"C\" desc, \"id\" desc"
    ∧ (up.pages rows 2 9).map (.map .id) == [[2, 5], [1, 3], [4]]
    ∧ (down.pages rows 2 9).map (.map .id) == [[4, 3], [1, 5], [2]]
    ∧ (Sql.Example.sentAfter up { id = 3, name = "x\u{0}" }).fst
      == "(not (\"name\" collate \"C\" <= $1)) and ((not (\"name\" collate \"C\" <= $2)) or ((\"name\" collate \"C\" <> \"name\" collate \"C\") and (\"id\" > $3))) order by \"name\" collate \"C\", \"id\""

test "Sql: after a row, one column up and another down, with a bound for an index" :=
  let sorted := Sql.Example.table.all.ordered (Sql.descending Sql.Example.a) |> .thenBy (Sql.ascending Sql.Example.a)
  Sql.Example.sentAfter sorted { a = 3, b = None }
    == (
      "(\"a\" <= $1) and ((\"a\" < $2) or ((\"a\" = $3) and (\"a\" > $4))) order by \"a\" desc, \"a\"",
      [Whole 3, Whole 3, Whole 3, Whole 3]
    )

test "Sql: after a row, in an order of a column with nulls" :=
  let all := Sql.Example.table.all
  let up := all.ordered (Sql.ascending Sql.Example.b) |> .thenBy (Sql.ascending Sql.Example.a)
  let down := all.ordered (Sql.descending Sql.Example.b) |> .thenBy (Sql.ascending Sql.Example.a)
  (Sql.Example.sentAfter up { a = 2, b = Some 1 }).fst
    == "(\"b\" > $1 or \"b\" is null) or ((\"b\" = $2) and (\"a\" > $3)) order by \"b\", \"a\""
    ∧ (Sql.Example.sentAfter up { a = 1, b = None }).fst == "(\"b\" is null) and (\"a\" > $1) order by \"b\", \"a\""
    ∧ (Sql.Example.sentAfter down { a = 1, b = None }).fst
      == "(\"b\" is not null) or ((\"b\" is null) and (\"a\" > $1)) order by \"b\" desc, \"a\""
    ∧ (Sql.Example.sentAfter down { a = 2, b = Some 1 }).fst
      == "(\"b\" <= $1) and ((\"b\" < $2) or ((\"b\" = $3) and (\"a\" > $4))) order by \"b\" desc, \"a\""
    ∧ (up.pages Sql.Example.rows 2 9).map (.map .a) == [[2, 3], [4, 1], [5]]
    ∧ (down.pages Sql.Example.rows 2 9).map (.map .a) == [[1, 5], [4, 2], [3]]

test "Sql: after a row, with a condition before it and a limit after" :=
  let sorted := Sql.Example.table.all.where Sql.Example.b Sql.isNull |> .ordered (Sql.descending Sql.Example.a)
  match sorted.after (sorted.cursor { a = 5, b = None }) with
    | None => False
    | Some rest =>
      (rest.limit 3).statement
        == {
          text = "select \"a\", \"b\" from \"pairs\" where (\"b\" is null) and (\"a\" < $1) order by \"a\" desc limit $2",
          values = [Whole 5, Whole 3]
        }
        ∧ (rest.run Sql.Example.rows).map .a == [1]

test "Sql: after a group" :=
  let groups :=
    Sql.Example.table.all.groupBy (Sql.the Sql.Example.b) Sql.count
      |> .having .total (Sql.atLeast 1)
      |> .ordered Sql.byTotal.descending
      |> .thenBy Sql.byKey.ascending
  (groups.pages Sql.Example.rows 1 9).map (.map .key) == [[Some 1], [None], [Some 9]]
    ∧ (Sql.Example.sentAfter groups { key = Some 1, total = 2 }).fst
      == "((\"total\" >= $1)) and ((\"total\" <= $2) and ((\"total\" < $3) or ((\"total\" = $4) and (\"key\" > $5 or \"key\" is null)))) order by \"total\" desc, \"key\""

test "Sql: a text that is no cursor of the order is refused" :=
  let up := Sql.Example.table.all.ordered (Sql.ascending Sql.Example.a)
  let down := Sql.Example.table.all.ordered (Sql.descending Sql.Example.a)
  let last := { a = 3, b = None }
  let refused := (cursor: Text) => (up.after cursor).isNone
  (up.after (up.cursor last)).isSome
    ∧ ((up.afterGiven None).map (.statement)) == Some up.statement
    ∧ (up.afterGiven (Some "3")).isNone
    ∧ refused (down.cursor last)
    ∧ [
          "",
          "3",
          "[]",
          "[null]",
          "[\"${up.mark}\"]",
          "[\"${up.mark}\",\"3\",\"4\"]",
          "[\"${up.mark}\",\"-3\"]",
          "[\"${up.mark}\",\"x\"]",
          "[\"${up.mark}\",null]"
        ].all refused

test "Sql: after a value that no column can hold" :=
  let up := Sql.Example.table.all.ordered (Sql.ascending Sql.Example.a)
  Sql.Example.sentAfter up { a = 9223372036854775808, b = None } == ("\"a\" <> \"a\" order by \"a\"", [])
