import Sql.Piece (Raw, Hole)
import Sql.Value (Whole)
import Sql.Wrong (NoColumn, Named, Typed, Extra)

-- Joins of two queries, `exists` along a link, choosing columns, and
-- order in either direction, each with what is sent and what it means,
-- as Sql.sw has them for one table. docs/proposals/sql-library.md,
-- "Step 2", is the design.

--| How rows of two tables go together: the left row's column equals the
--| right row's. A [`Sql.Link`] gives both directions, so the condition is
--| written once, where the reference is declared.
type Sql.On (left: Type) (right: Type) = {
  left: Sql.Field left,
  right: Sql.Field right
}

--| Whether two rows go together: the left row's value is not null and
--| equals the right row's. A null equals nothing, as in SQL.
def Sql.On.matches (on: Sql.On left right) (l: left) (r: right): Bool :=
  !((on.left.write l).isNull) && on.right.write r == on.left.write l

--| From the rows that hold the reference to the rows they point at: at
--| most one for each, when the target's key is kept
--| ([`Sql.Link.findsOne`]).
def Sql.Link.toTarget (link: Sql.Link db from to): Sql.On from to := { left = link.column, right = link.key }

--| From the rows pointed at to the rows that point at them: any number
--| for each.
def Sql.Link.fromTarget (link: Sql.Link db from to): Sql.On to from := { left = link.key, right = link.column }

--| A row of a join: one row of each side. A left join's `right` is an
--| `Option`, `None` where no right row went with the left one.
type Sql.Joined (left: Type) (right: Type) = { left: left, right: right }

--| Something to choose rows from, as a `from` clause has it: a query, or
--| two queries joined. `name` is for messages, `columns` are its columns
--| as its statement names them, `source` is what follows `from`, and
--| `read` makes a row of the cells a database sends for one.
type Sql.From (db: Type) (row: Type) = {
  name: Text,
  columns: List Text,
  source: List Sql.Piece,
  rows: db → List row,
  read: List Sql.Cell → Result row Sql.Unread
}

--| A query's `where`, as pieces: nothing when it has no condition.
def Sql.Query.filter (query: Sql.Query db row): List Sql.Piece := match query.conditions with
  | [] => []
  | [only] => [Raw " where ", ..only]
  | several => [Raw " where (", ..Sql.Piece.join several ") and ("] ++ [Raw ")"]

--| The query as something to choose from, total or sort.
def Sql.Query.asFrom (query: Sql.Query db row): Sql.From db row := {
  name = query.table,
  columns = query.columns.map Sql.name,
  source = [Raw (Sql.name query.table), ..query.filter],
  rows = query.rows,
  read = query.read
}

--| The two sides of a join and its condition, as pieces. Each side is its
--| whole query in brackets, named `"l"` or `"r"`: so a side's conditions
--| read their own columns, a column name both tables have is told apart
--| by its side, and a table joined to itself needs nothing more.
def Sql.joinPieces (word: Text) (left: Sql.Query db a) (right: Sql.Query db b) (on: Sql.On a b): List Sql.Piece :=
  [Raw "(", ..left.pieces]
    ++ [Raw ") as \"l\" ${word} (", ..right.pieces]
    ++ [Raw ") as \"r\" on \"l\".${Sql.name on.left.name} = \"r\".${Sql.name on.right.name}"]

--| The columns of both sides, each with its side.
def Sql.joinColumns (left: Sql.Query db a) (right: Sql.Query db b): List Text :=
  left.columns.map (name => "\"l\"." ++ Sql.name name) ++ right.columns.map (name => "\"r\"." ++ Sql.name name)

--| Each row of this query with each row of `right` that goes with it: a
--| row with none is left out, and one with several appears once for
--| each. A condition on either side is put on that side's query before
--| joining. A row is read as the left side's cells, then the right's.
def Sql.Query.join (left: Sql.Query db a) (right: Sql.Query db b) (on: Sql.On a b): Sql.From db (Sql.Joined a b) := {
  name = "${left.table} join ${right.table}",
  columns = Sql.joinColumns left right,
  source = Sql.joinPieces "join" left right on,
  rows = state =>
    (left.rows state).flatMap (l => ((right.rows state).filter (on.matches l)).map (r => { left = l, right = r })),
  read = cells =>
    match left.read (cells.take left.columns.length), right.read (cells.drop left.columns.length) with
      | Ok l, Ok r => Ok { left = l, right = r }
      | Err unread, _ => Err unread
      | _, Err unread => Err unread
}

--| The right rows that go with a left row, or `None` once when there are
--| none.
def Sql.On.found (on: Sql.On a b) (rights: List b) (l: a): List (Sql.Joined a (Option b)) :=
  match rights.filter (on.matches l) with
    | [] => [{ left = l, right = None }]
    | [first, ..rest] => [first, ..rest].map (r => { left = l, right = Some r })

--| Whether the cells of a left join's right side are of no row: the
--| column the join is on is null. A right row that was found has a value
--| there, since a null goes with nothing; so this tells "no right row"
--| from a right row whose other columns are null.
def Sql.On.absent (on: Sql.On a b) (cells: List Sql.Cell): Bool :=
  cells.any (cell => cell.name == on.right.name && cell.text.isNone)

--| Each row of this query with each row of `right` that goes with it, or
--| with `None` when none does: no row of this query is lost
--| ([`Sql.Query.leftJoinKeeps`]). A condition on `right`'s query is part
--| of what "goes with" means: a right row that fails it is not there to
--| be found, and its left row comes with `None`.
def Sql.Query.leftJoin (left: Sql.Query db a) (right: Sql.Query db b) (on: Sql.On a b):
    Sql.From db (Sql.Joined a (Option b)) :=
  {
    name = "${left.table} left join ${right.table}",
    columns = Sql.joinColumns left right,
    source = Sql.joinPieces "left join" left right on,
    rows = state => (left.rows state).flatMap (on.found (right.rows state)),
    read = cells =>
      match left.read (cells.take left.columns.length) with
        | Err unread => Err unread
        | Ok l =>
          if on.absent (cells.drop left.columns.length) then Ok { left = l, right = None }
          else (right.read (cells.drop left.columns.length)).map (r => { left = l, right = Some r })
  }

--| `exists` over the rows of `others` that go with the row of the table
--| named `table`. The inner query is named `"sub"`, or `"sub2"` for a
--| table itself called `sub`, so the outer column is never mistaken for
--| an inner one, also when a table refers to itself.
def Sql.existsPieces (table: Text) (others: Sql.Query db other) (on: Sql.On row other): List Sql.Piece :=
  let inner := if table == "sub" then "sub2" else "sub"
  [Raw "exists (select 1 from (", ..others.pieces]
    ++ [
      Raw
        ") as ${Sql.name inner} where ${Sql.name inner}.${Sql.name on.right.name} = ${Sql.name table}.${Sql.name on.left.name})"
    ]

--| The rows that some row of `others` goes with: `where exists`. Unlike
--| a join, a row with several is answered once.
def Sql.Query.whereAny (query: Sql.Query db row) (others: Sql.Query db other) (on: Sql.On row other):
    Sql.Query db row :=
  { query |
    conditions = query.conditions ++ [Sql.existsPieces query.table others on],
    rows = state => (query.rows state).filter (r => (others.rows state).any (on.matches r))
  }

--| The rows that no row of `others` goes with: `where not exists`. A row
--| whose own column is null goes with nothing, so it is among them.
def Sql.Query.whereNone (query: Sql.Query db row) (others: Sql.Query db other) (on: Sql.On row other):
    Sql.Query db row :=
  { query |
    conditions = query.conditions ++ [[Raw "not ", ..Sql.existsPieces query.table others on]],
    rows = state => (query.rows state).filter (r => !((others.rows state).any (on.matches r)))
  }

--| Read a cell as a stored type, whatever its column is called: its type
--| number must be of the type's kind.
def Sql.Stored.cell [auto stored: Sql.Stored a] (cell: Sql.Cell): Result a Sql.Wrong :=
  if stored.kind.takes cell.number then stored.read cell.text else Err (Typed stored.kind cell.number)

--| A value of each row, with the SQL that names it and how its cell is
--| read: a column of a query's row (`column.expr`), or of one side of a
--| join (`column.ofLeft`, `column.ofRight`, `column.ifAny`). `name` is
--| the column's name in an answer.
type Sql.Expr (row: Type) (a: Type) = {
  name: Text,
  text: Text,
  get: row → a,
  read: Sql.Cell → Result a Sql.Wrong
}

--| The column, of a query on its own table.
def Sql.Column.expr [auto stored: Sql.Stored a] (column: Sql.Column row a): Sql.Expr row a :=
  { name = column.name, text = Sql.name column.name, get = column.get, read = Sql.Stored.cell }

--| The column, of a join's left side.
def Sql.Column.ofLeft [auto stored: Sql.Stored a] (column: Sql.Column row a): Sql.Expr (Sql.Joined row other) a := {
  name = column.name,
  text = "\"l\"." ++ Sql.name column.name,
  get = pair => column.get pair.left,
  read = Sql.Stored.cell
}

--| The column, of a join's right side.
def Sql.Column.ofRight [auto stored: Sql.Stored a] (column: Sql.Column row a): Sql.Expr (Sql.Joined other row) a := {
  name = column.name,
  text = "\"r\"." ++ Sql.name column.name,
  get = pair => column.get pair.right,
  read = Sql.Stored.cell
}

--| A column that is never null, of a left join's right side: `None`
--| where there is no right row, which the database answers as a null.
def Sql.Column.ifAny [auto plain: Sql.Plain a] (column: Sql.Column row a):
    Sql.Expr (Sql.Joined other (Option row)) (Option a) :=
  {
    name = column.name,
    text = "\"r\"." ++ Sql.name column.name,
    get = pair => pair.right.map column.get,
    read = Sql.Stored.cell
  }

--| A column that may be null, of a left join's right side: `None` where
--| there is no right row and where the right row has a null, which a
--| database answers alike.
def Sql.Column.ifAnyValue [auto plain: Sql.Plain a] (column: Sql.Column row (Option a)):
    Sql.Expr (Sql.Joined other (Option row)) (Option a) :=
  {
    name = column.name,
    text = "\"r\"." ++ Sql.name column.name,
    get = pair => pair.right.flatMap column.get,
    read = Sql.Stored.cell
  }

--| The next cell read as the value, its column's name checked.
def Sql.Expr.take (expr: Sql.Expr row a) (table: Text): (cells: List Sql.Cell) → Result (a, List Sql.Cell) Sql.Unread
  | [] => Err { table, column = expr.name, wrong = NoColumn }
  | [cell, ..rest] =>
    if cell.name == expr.name then
      match expr.read cell with
        | Ok x => Ok (x, rest)
        | Err wrong => Err { table, column = expr.name, wrong }
    else Err { table, column = expr.name, wrong = Named cell.name }

--| Which values to answer for each row, and what to make of them: start
--| with [`Sql.choose`] and add each value with `of`. `read` makes the
--| same of the cells a database sends.
type Sql.Choice (row: Type) (out: Type) = {
  columns: List Text,
  make: row → out,
  read: Text → List Sql.Cell → Result (out, List Sql.Cell) Sql.Unread
}

--| A choice that will be made by `make`, a function of the values still
--| to be added: `Sql.choose ((tracking: Text) (grams: Nat) => { tracking,
--| grams }) |> .of Parcels.tracking.expr |> .of Parcels.grams.expr`.
def Sql.choose (make: out): Sql.Choice row out :=
  { columns = [], make = r => make, read = table cells => Ok (make, cells) }

--| The choice with its next value.
def Sql.Choice.of (choice: Sql.Choice row (a → out)) (expr: Sql.Expr row a): Sql.Choice row out := {
  columns = choice.columns ++ [expr.text],
  make = r => choice.make r (expr.get r),
  read = table cells =>
    match choice.read table cells with
      | Err unread => Err unread
      | Ok (make, rest) => (expr.take table rest).map (taken => (make taken.fst, taken.snd))
}

--| A whole row read by the choice: every value, and no cell over.
def Sql.Choice.whole (choice: Sql.Choice row out) (table: Text) (cells: List Sql.Cell): Result out Sql.Unread :=
  match choice.read table cells with
    | Err unread => Err unread
    | Ok (made, []) => Ok made
    | Ok (_, [extra, .._]) => Err { table, column = extra.name, wrong = Extra }

--| A finished `select` with no order: what is sent, the rows it means on
--| the model, in the model's order, which the database doesn't promise,
--| and how a row a database sends is read.
type Sql.Rows (db: Type) (row: Type) = {
  pieces: List Sql.Piece,
  rows: db → List row,
  read: List Sql.Cell → Result row Sql.Unread
}

--| The answers a database may give: the rows in any order.
def Sql.Rows.Allows (rows: Sql.Rows db row) (state: db) (answer: List row): Prop := List.Perm answer (rows.rows state)

--| One allowed answer, for tests: the rows in the model's order.
def Sql.Rows.run (rows: Sql.Rows db row) (state: db): List row := rows.rows state

--| What is sent.
def Sql.Rows.statement (rows: Sql.Rows db row): Sql.Statement := Sql.Statement.of rows.pieces

--| `select` of the given columns `from` the source.
def Sql.selectPieces (columns: List Text) (source: List Sql.Piece): List Sql.Piece :=
  [Raw "select ${columns.joinWith ", "} from ", ..source]

--| Every column of every row.
def Sql.From.listed (from: Sql.From db row): Sql.Rows db row :=
  { pieces = Sql.selectPieces from.columns from.source, rows = from.rows, read = from.read }

--| The answers a database may give: the rows in any order.
def Sql.From.Allows (from: Sql.From db row) (state: db) (answer: List row): Prop := from.listed.Allows state answer

--| One allowed answer, for tests: the rows in the model's order.
def Sql.From.run (from: Sql.From db row) (state: db): List row := from.rows state

--| What is sent.
def Sql.From.statement (from: Sql.From db row): Sql.Statement := from.listed.statement

--| Only the chosen values of each row, made into what the choice makes.
--| Rows are not merged: two rows with the same values are two answers.
def Sql.From.select (from: Sql.From db row) (choice: Sql.Choice row out): Sql.Rows db out := {
  pieces = Sql.selectPieces choice.columns from.source,
  rows = state => (from.rows state).map choice.make,
  read = choice.whole from.name
}

--| Only the chosen values of each row.
def Sql.Query.select (query: Sql.Query db row) (choice: Sql.Choice row out): Sql.Rows db out :=
  query.asFrom.select choice

--| The one cell of a one-column answer, read as a stored type.
def Sql.Stored.only [auto stored: Sql.Stored a] (table column: Text): (cells: List Sql.Cell) → Result a Sql.Unread
  | [] => Err { table, column, wrong = NoColumn }
  | [cell] =>
    match Sql.Stored.cell [a := a] cell with
      | Ok x => Ok x
      | Err wrong => Err { table, column, wrong }
  | [_, extra, .._] => Err { table, column = extra.name, wrong = Extra }

--| Whether there is any row: one answer, always. Sent as `select exists`.
def Sql.From.any (from: Sql.From db row): Sql.Rows db Bool := {
  pieces = [Raw "select exists (select 1 from ", ..from.source] ++ [Raw ")"],
  rows = state => [!((from.rows state).isEmpty)],
  read = Sql.Stored.only from.name "exists"
}

--| Whether the query has any row.
def Sql.Query.any (query: Sql.Query db row): Sql.Rows db Bool := query.asFrom.any

--| One column of an order: its SQL, and each row's place in it.
type Sql.Order (row: Type) = { text: Text, rank: row → (Int, Int) }

--| Smallest first, nulls last.
def Sql.Expr.ascending [auto ranked: Sql.Ranked a] (expr: Sql.Expr row a): Sql.Order row :=
  { text = expr.text, rank = r => match ranked.rank (expr.get r) with | (group, place) => (group.toInt, place) }

--| Greatest first, nulls first: the ascending order turned round, which
--| is where PostgreSQL puts nulls under `desc`.
def Sql.Expr.descending [auto ranked: Sql.Ranked a] (expr: Sql.Expr row a): Sql.Order row := {
  text = expr.text ++ " desc",
  rank = r => match ranked.rank (expr.get r) with | (group, place) => (0 - group.toInt, 0 - place)
}

--| The column of a query on its own table, smallest first.
def Sql.Column.ascending [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (column: Sql.Column row a):
    Sql.Order row :=
  column.expr.ascending

--| The column of a query on its own table, greatest first.
def Sql.Column.descending [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (column: Sql.Column row a):
    Sql.Order row :=
  column.expr.descending

--| Rows asked for in an order, perhaps only the first few, and perhaps
--| only some values of each (`shown`, with `columns` their SQL and `read`
--| how a database's row is read). The order is of the whole rows, so it
--| may use a value the answer leaves out.
type Sql.Sorted (db: Type) (row: Type) (out: Type) = {
  name: Text,
  columns: List Text,
  source: List Sql.Piece,
  rows: db → List row,
  by: List Text,
  rank: row → List (Int, Int),
  count: Option Nat,
  shown: row → out,
  read: List Sql.Cell → Result out Sql.Unread
}

--| The rows in the given order.
def Sql.From.sortBy (from: Sql.From db row) (order: Sql.Order row): Sql.Sorted db row row := {
  name = from.name,
  columns = from.columns,
  source = from.source,
  rows = from.rows,
  by = [order.text],
  rank = r => [order.rank r],
  count = None,
  shown = r => r,
  read = from.read
}

--| The query's rows in the given order: `.sortBy Parcels.grams.descending`.
def Sql.Query.sortBy (query: Sql.Query db row) (order: Sql.Order row): Sql.Sorted db row row :=
  query.asFrom.sortBy order

--| Rows that the earlier orders leave tied, in this one.
def Sql.Sorted.thenBy (sorted: Sql.Sorted db row out) (order: Sql.Order row): Sql.Sorted db row out :=
  { sorted | by = sorted.by ++ [order.text], rank = r => sorted.rank r ++ [order.rank r] }

--| At most the first `count` rows.
def Sql.Sorted.limit (sorted: Sql.Sorted db row out) (count: Nat): Sql.Sorted db row out :=
  { sorted | count = Some count }

--| Only the chosen values of each row, in the same order.
def Sql.Sorted.select (sorted: Sql.Sorted db row any) (choice: Sql.Choice row out): Sql.Sorted db row out := {
  name = sorted.name,
  columns = choice.columns,
  source = sorted.source,
  rows = sorted.rows,
  by = sorted.by,
  rank = sorted.rank,
  count = sorted.count,
  shown = choice.make,
  read = choice.whole sorted.name
}

--| Whether `first` may come before `second`.
def Sql.Sorted.inOrder (sorted: Sql.Sorted db row out) (first second: row): Bool :=
  Ordering.isLessEq (Ord.compare (sorted.rank first) (sorted.rank second))

--| The whole rows in an order a database may give them, before any
--| limit: rows tied on every order may come either way round.
def Sql.Sorted.AllowsWhole (sorted: Sql.Sorted db row out) (state: db) (whole: List row): Prop :=
  List.Perm whole (sorted.rows state) ∧ List.Sorted sorted.inOrder whole

--| The first rows the limit leaves, each as the answer has it.
def Sql.Sorted.cut (sorted: Sql.Sorted db row out) (whole: List row): List out := match sorted.count with
  | None => whole.map sorted.shown
  | Some count => (whole.take count).map sorted.shown

--| The answers a database may give: the first rows of some allowed
--| order of the whole.
def Sql.Sorted.Allows (sorted: Sql.Sorted db row out) (state: db) (answer: List out): Prop :=
  ∃ (whole: List row) => sorted.AllowsWhole state whole ∧ answer = sorted.cut whole

--| The whole rows in order as the model gives them: ties in the model's
--| order.
def Sql.Sorted.whole (sorted: Sql.Sorted db row out) (state: db): List row := (sorted.rows state).sortOn sorted.rank

--| One allowed answer, for tests. Ties come in the model's order, which
--| no database promises: order by a key as well to leave none.
def Sql.Sorted.run (sorted: Sql.Sorted db row out) (state: db): List out := sorted.cut (sorted.whole state)

--| What is sent: the select, `order by`, and the limit as a value.
def Sql.Sorted.statement (sorted: Sql.Sorted db row out): Sql.Statement :=
  let limit := match sorted.count with
    | None => []
    | Some count => [Raw " limit ", Hole (Whole count.toInt)]
  Sql.Statement.of
    (Sql.selectPieces sorted.columns sorted.source ++ [Raw " order by ${sorted.by.joinWith ", "}"] ++ limit)

--| For this library's tests: [`Sql.Example.table`] read as referring to
--| itself, a row's `b` being another row's `a`.
def Sql.Example.above: Sql.On (Nat, Option Nat) (Nat, Option Nat) :=
  { left = Sql.Example.b.field, right = Sql.Example.a.field }

--| The other direction of [`Sql.Example.above`]: the rows whose `b` is
--| this row's `a`.
def Sql.Example.below: Sql.On (Nat, Option Nat) (Nat, Option Nat) :=
  { left = Sql.Example.a.field, right = Sql.Example.b.field }

--| Rows for this library's tests: 2 and 3 are below 1, 4 is below a row
--| that isn't there, and 1 and 5 are below nothing.
def Sql.Example.rows: List (Nat, Option Nat) := [(1, None), (2, Some 1), (3, Some 1), (4, Some 9), (5, None)]

test "Sql: a join names its sides, so a table joins itself" :=
  let joined := Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
  joined.statement.text
    == "select \"l\".\"a\", \"l\".\"b\", \"r\".\"a\", \"r\".\"b\" from (select \"a\", \"b\" from \"pairs\") as \"l\" join (select \"a\", \"b\" from \"pairs\") as \"r\" on \"l\".\"b\" = \"r\".\"a\""
    ∧ joined.run Sql.Example.rows
      == [{ left = (2, Some 1), right = (1, None) }, { left = (3, Some 1), right = (1, None) }]

test "Sql: a left join keeps every left row, and a condition on the right is part of the match" :=
  let narrowed := Sql.Example.table.all.where (Sql.Example.a.atMost 0)
  let joined := Sql.Example.table.all.leftJoin Sql.Example.table.all Sql.Example.above
  let none := Sql.Example.table.all.leftJoin narrowed Sql.Example.above
  (joined.run Sql.Example.rows).map (.right.map .fst) == [None, Some 1, Some 1, None, None]
    ∧ (none.run Sql.Example.rows).map (.right.map .fst) == [None, None, None, None, None]
    ∧ none.statement
      == {
        text = "select \"l\".\"a\", \"l\".\"b\", \"r\".\"a\", \"r\".\"b\" from (select \"a\", \"b\" from \"pairs\") as \"l\" left join (select \"a\", \"b\" from \"pairs\" where \"a\" <= $1) as \"r\" on \"l\".\"b\" = \"r\".\"a\"",
        values = [Whole 0]
      }

test "Sql: exists and not exists along a link, a null going with nothing" :=
  let some := Sql.Example.table.all.whereAny Sql.Example.table.all Sql.Example.below
  let none := Sql.Example.table.all.whereNone Sql.Example.table.all Sql.Example.above
  (some.run Sql.Example.rows).map .fst == [1]
    ∧ (none.run Sql.Example.rows).map .fst == [1, 4, 5]
    ∧ some.statement.text
      == "select \"a\", \"b\" from \"pairs\" where exists (select 1 from (select \"a\", \"b\" from \"pairs\") as \"sub\" where \"sub\".\"b\" = \"pairs\".\"a\")"
    ∧ none.statement.text
      == "select \"a\", \"b\" from \"pairs\" where not exists (select 1 from (select \"a\", \"b\" from \"pairs\") as \"sub\" where \"sub\".\"a\" = \"pairs\".\"b\")"

test "Sql: a table called sub is not mistaken for the inner query" :=
  let table := { Sql.Example.table | name = "sub" }
  (table.all.whereAny table.all Sql.Example.below).statement.text
    == "select \"a\", \"b\" from \"sub\" where exists (select 1 from (select \"a\", \"b\" from \"sub\") as \"sub2\" where \"sub2\".\"b\" = \"sub\".\"a\")"

test "Sql: descending puts nulls first, and the answer may leave out what it is ordered by" :=
  let sorted :=
    Sql.Example.table.all
      |> .sortBy Sql.Example.b.descending
      |> .thenBy Sql.Example.a.ascending
      |> .limit 3
      |> .select (Sql.choose ((a: Nat) => a) |> .of Sql.Example.a.expr)
  sorted.run Sql.Example.rows == [1, 5, 4]
    ∧ sorted.statement
      == { text = "select \"a\" from \"pairs\" order by \"b\" desc, \"a\" limit $1", values = [Whole 3] }

test "Sql: chosen columns of a join, each from its side" :=
  let chosen :=
    Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
      |> .select
        (Sql.choose ((below above: Nat) => (below, above)) |> .of Sql.Example.a.ofLeft |> .of Sql.Example.a.ofRight)
  chosen.run Sql.Example.rows == [(2, 1), (3, 1)]
    ∧ chosen.statement.text
      == "select \"l\".\"a\", \"r\".\"a\" from (select \"a\", \"b\" from \"pairs\") as \"l\" join (select \"a\", \"b\" from \"pairs\") as \"r\" on \"l\".\"b\" = \"r\".\"a\""

test "Sql: whether there is any row is one answer" :=
  let any := Sql.Example.table.all.where (Sql.Example.a.atLeast 99) |> .any
  any.run Sql.Example.rows == [False]
    ∧ any.run [(99, None)] == [True]
    ∧ any.statement == { text = "select exists (select 1 from \"pairs\" where \"a\" >= $1)", values = [Whole 99] }

--| For this library's tests: the cells a database sends for a row of
--| [`Sql.Example.table`], `None` being a null.
def Sql.Example.cells (a b: Option Text): List Sql.Cell :=
  [{ name = "a", number = 20, text = a }, { name = "b", number = 20, text = b }]

test "Sql: a join's row is read as the left cells, then the right" :=
  let joined := Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
  joined.read (Sql.Example.cells (Some "2") (Some "1") ++ Sql.Example.cells (Some "1") None)
    == Ok { left = (2, Some 1), right = (1, None) }

test "Sql: a left join reads no right row apart from a right row with nulls" :=
  let joined := Sql.Example.table.all.leftJoin Sql.Example.table.all Sql.Example.above
  joined.read (Sql.Example.cells (Some "4") (Some "9") ++ Sql.Example.cells None None)
    == Ok { left = (4, Some 9), right = None }
    ∧ joined.read (Sql.Example.cells (Some "2") (Some "1") ++ Sql.Example.cells (Some "1") None)
      == Ok { left = (2, Some 1), right = Some (1, None) }

test "Sql: chosen values are read in their order, and a wrong column is named" :=
  let chosen :=
    Sql.Example.table.all.leftJoin Sql.Example.table.all Sql.Example.above
      |> .select
        (Sql.choose ((below: Nat) (above: Option Nat) => (below, above))
          |> .of Sql.Example.a.ofLeft
          |> .of Sql.Example.a.ifAny)
  chosen.read [{ name = "a", number = 20, text = Some "4" }, { name = "a", number = 20, text = None }] == Ok (4, None)
    ∧ chosen.read [{ name = "a", number = 20, text = Some "2" }, { name = "a", number = 20, text = Some "1" }]
      == Ok (2, Some 1)
    ∧ chosen.read [{ name = "a", number = 20, text = Some "2" }, { name = "b", number = 20, text = Some "1" }]
      == Err { table = "pairs left join pairs", column = "a", wrong = Named "b" }
