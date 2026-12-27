import Sql.Piece (Raw, Hole)
import Sql.Value (Whole, Words, Null)
import Sql.Wrong (NoColumn, Typed, Extra)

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
--| as its statement names them, `source` is what follows `from`, up to the
--| `where`, whose conditions are `conditions` ([`Sql.From.tail`]), and
--| `read` makes a row of the cells a database sends for one. `naming` is
--| how the statement writes the column of a field of the row, given the
--| field's name: in quotes, or for a join with its side ([`Sql.sided`]).
@[audit.byWord]
type Sql.From (db: Type) (row: Type) = {
  name: Text,
  columns: List Text,
  source: List Sql.Piece,
  rows: db → List row,
  read: List Sql.Cell → Result row Sql.Unread,
  naming: Text → Text := Sql.name,
  conditions: List (List Sql.Piece) := []
}

--| A `where` that asks for all the conditions, as pieces: nothing when there
--| is none.
def Sql.wherePieces (conditions: List (List Sql.Piece)): List Sql.Piece := match conditions with
  | [] => []
  | [only] => [Raw " where ", ..only]
  | several => [Raw " where (", ..Sql.Piece.join several ") and ("] ++ [Raw ")"]

--| A query's `where`, as pieces: nothing when it has no condition.
def Sql.Query.filter (query: Sql.Query db row): List Sql.Piece := Sql.wherePieces query.conditions

--| What follows `from`: the source and its `where`.
def Sql.From.tail (from: Sql.From db row): List Sql.Piece := from.source ++ Sql.wherePieces from.conditions

--| The query as something to choose from, total or sort.
def Sql.Query.asFrom (query: Sql.Query db row): Sql.From db row := {
  name = query.table,
  columns = query.columns.map Sql.name,
  source = query.chosenFrom,
  rows = query.rows,
  read = query.read,
  conditions = query.conditions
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

--| How a join's statement writes the column of a field of its row
--| ([`Sql.Joined`]): `left.due` is the left side's column `due`, `"l"."due"`,
--| which is what [`Sql.ofLeft`] sends, and `left.left.due` its column
--| `left.due`, `"l"."left.due"`. The side is always written: `"left.due"`
--| alone would be a column of that name on either side, or none.
def Sql.sided (name: Text): Text := match name.stripPrefix "left." with
  | Some column => "\"l\"." ++ Sql.name column
  | None =>
    match name.stripPrefix "right." with
      | Some column => "\"r\"." ++ Sql.name column
      | None => Sql.name name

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
      | _, Err unread => Err unread,
  naming = Sql.sided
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
          else (right.read (cells.drop left.columns.length)).map (r => { left = l, right = Some r }),
    naming = Sql.sided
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
    tests = state => query.tests state ++ [r => (others.rows state).any (on.matches r)],
    rows = state => (query.rows state).filter (r => (others.rows state).any (on.matches r))
  }

--| The rows that no row of `others` goes with: `where not exists`. A row
--| whose own column is null goes with nothing, so it is among them.
def Sql.Query.whereNone (query: Sql.Query db row) (others: Sql.Query db other) (on: Sql.On row other):
    Sql.Query db row :=
  { query |
    conditions = query.conditions ++ [[Raw "not ", ..Sql.existsPieces query.table others on]],
    tests = state => query.tests state ++ [r => !((others.rows state).any (on.matches r))],
    rows = state => (query.rows state).filter (r => !((others.rows state).any (on.matches r)))
  }

--| What a left join's right side says of a left row: a right row that
--| goes with it, or `None` only when no right row does
--| ([`Sql.Query.leftJoinSound`]).
def Sql.On.Says (on: Sql.On a b) (rights: List b) (l: a): (right: Option b) → Prop
  | Some r => (r ∈ rights) ∧ (on.matches l r = True)
  | None => rights.any (on.matches l) = False

--| Read a cell as a stored type, whatever its column is called: its type
--| number must be of the type's kind.
def Sql.Stored.cell [auto stored: Sql.Stored a] (cell: Sql.Cell): Result a Sql.Wrong :=
  if stored.kind.takes cell.number then stored.read cell.text else Err (Typed stored.kind cell.number)

--| The law for each cell: a value's cell, whatever its column is called,
--| is read back as the value.
theorem Sql.Stored.cellBack ∀ [auto stored: Sql.Stored a] (x: a) (name: Text):
    Sql.Stored.cell { name, number = stored.kind.number, text = (stored.write x).sent } = Ok x :=
  let typed: stored.kind.takes stored.kind.number = True := cases
  rewrite typed, stored.back x

--| A value of each row with the SQL that names it: a field's column
--| (`Sql.the (.grams)`), or one of a side of a join (`Sql.ofLeft (.due)`,
--| `Sql.ofRight (.name)`, `Sql.ifAny (.name)`). `column` reads the value
--| from the row, and names and reads its cell in an answer.
--|
--| `said` is the SQL, given how the statement it goes into writes a
--| field's column ([`Sql.From`]'s `naming`): the same field is `"due"` of a
--| table's row, and `"l"."due"` of a join's.
@[audit.byWord]
type Sql.Expr (row: Type) (a: Type) = {
  said: (naming: Text → Text) → Text,
  column: Sql.Column row a,
  worked: Bool := False -- the SQL is no column but worked out from one, so its answer has no name of its own
}

--| The value's SQL in a statement on one table.
def Sql.Expr.text (expr: Sql.Expr row a): Text := expr.said Sql.name

--| Whether an answer has to give the value's column its name: it would have
--| none, or another than the field's.
def Sql.Expr.renamed (expr: Sql.Expr row a) (naming: Text → Text): Bool :=
  let text := expr.said naming
  expr.worked || (text != Sql.name expr.column.name && text == naming expr.column.name)

--| The value as an answer's column: its SQL, and `as` its column's name
--| ([`Sql.answerName`]) where the answer would have none or another, since a
--| cell is read by its name ([`Sql.Expr.inAnswer`]). A join answers
--| `"l"."due"` as `due`, and the field of its row is `left.due`.
def Sql.Expr.answered (expr: Sql.Expr row a) (naming: Text → Text): Text :=
  let text := expr.said naming
  if expr.renamed naming then "${text} as ${Sql.name (Sql.answerName expr.column.name)}" else text

--| The value's column as an answer has it, to read its cell: called what
--| [`Sql.Expr.answered`] calls it.
def Sql.Expr.inAnswer (expr: Sql.Expr row a): Sql.Column row a :=
  { expr.column | name = Sql.answerName expr.column.name }

--| The field's column: `Sql.the (.grams)`. A join's row has the fields
--| `left` and `right`, so of a join `Sql.the (.left.due)` is what
--| `Sql.ofLeft (.due)` is ([`Sql.theLeft`]).
def Sql.the (of: FieldOf row a): Sql.Expr row a :=
  let column := Sql.column of
  { said = naming => naming column.name, column }

--| The field's column, of a join's left side.
def Sql.ofLeft (of: FieldOf row a): Sql.Expr (Sql.Joined row other) a :=
  let column := Sql.column of
  {
    said = _ => "\"l\"." ++ Sql.name column.name,
    column = {
      name = column.name,
      get = pair => column.get pair.left,
      put = pair x => { pair | left = column.put pair.left x }
    }
  }

--| The field's column, of a join's right side.
def Sql.ofRight (of: FieldOf row a): Sql.Expr (Sql.Joined other row) a :=
  let column := Sql.column of
  {
    said = _ => "\"r\"." ++ Sql.name column.name,
    column = {
      name = column.name,
      get = pair => column.get pair.right,
      put = pair x => { pair | right = column.put pair.right x }
    }
  }

--| A column that is never null, of a left join's right side: `None`
--| where there is no right row, which the database answers as a null.
--| For a column that may itself be null, [`Sql.ifAnyValue`].
def Sql.ifAny (of: FieldOf row a): Sql.Expr (Sql.Joined other (Option row)) (Option a) :=
  let column := Sql.column of
  {
    said = _ => "\"r\"." ++ Sql.name column.name,
    column = {
      name = column.name,
      get = pair => pair.right.map column.get,
      put = pair x =>
        match x with
          | Some value => { pair | right = pair.right.map (r => column.put r value) }
          | None => { pair | right = None }
    }
  }

--| A column that may be null, of a left join's right side: `None` where
--| there is no right row and where the right row has a null, which a
--| database answers alike.
def Sql.ifAnyValue (of: FieldOf row (Option a)): Sql.Expr (Sql.Joined other (Option row)) (Option a) :=
  let column := Sql.column of
  {
    said = _ => "\"r\"." ++ Sql.name column.name,
    column = {
      name = column.name,
      get = pair => pair.right.flatMap column.get,
      put = pair x => { pair | right = pair.right.map (r => column.put r x) }
    }
  }

--| A type that has a day, and `b`, the type of the day: a moment, whose
--| day is a `Date`, and an `Option` of one, where a null has none. `day`
--| is the day in UTC, and `onDay` the same time of another day (a null
--| stays one). An instance for a type of your own must give UTC's day of the
--| moment that is written in the column, which nothing checks.
@[audit.byWord]
interface Sql.Dated (a: Type) (b: Type) = { day: a → b, onDay: a → b → a }

instance Sql.Dated.instant: Sql.Dated Instant Date :=
  { day = .date, onDay = instant day => { sinceEpoch = day.days * 86400000000 + instant.sinceEpoch % 86400000000 } }

instance Sql.Dated.option [auto dated: Sql.Dated a b]: Sql.Dated (Option a) (Option b) :=
  { day = moment => moment.map dated.day, onDay = moment day => moment.flatMap (at => day.map (dated.onDay at)) }

--| The day a moment is on, in UTC, whatever the connection's time zone:
--| see [`Sql.dayOf`].
--|
--| In an answer it is called `day in UTC`, a name no field has. Called as
--| the moment's column is, it would be what `order by` that column means,
--| since there PostgreSQL takes an answer's name before a table's.
def Sql.Expr.dayOf [auto dated: Sql.Dated a b] (expr: Sql.Expr row a): Sql.Expr row b := {
  said = naming => "(${expr.said naming} at time zone 'UTC')::date",
  column = {
    name = "day in UTC",
    get = dated.day ∘ expr.column.get,
    put = r day => expr.column.put r (dated.onDay (expr.column.get r) day)
  },
  worked = True
}

--| The day a column of moments is on, a day being UTC's, from midnight to
--| midnight: `instant.date` in a program. To group by
--| (`.groupBy (Sql.dayOf (.placed)) Sql.count`), to order by
--| (`(Sql.dayOf (.placed)).ascending`), to choose, and to ask for
--| (`.whereThat ((Sql.dayOf (.placed)).passes (Sql.is day))`). With
--| another key, as in "per room per day", [`Sql.From.groupByAll`].
--|
--| The database can't be asked for the days of another time zone yet. The
--| rows of one such day can be: they are those from its first moment up
--| to the next day's, two moments the program works out
--| (`Instant.read "2026-12-24T00:00:00+01:00"` is midnight an hour ahead
--| of UTC). For a total of each such day, fetch the moments and count them
--| in the program.
--|
--| An index on the column doesn't serve a question about its day. The
--| rows of one day are also those from its first moment up to the next
--| day's ([`Sql.dayOfIsRange`]), which an index does serve:
--| `.where (.placed) (Sql.atLeast start) |> .where (.placed) (Sql.lessThan next)`.
def Sql.dayOf [auto dated: Sql.Dated a b] (of: FieldOf row a): Sql.Expr row b := (Sql.the of).dayOf

--| A type that has a day of the calendar, for its month and its year, and
--| `b`, the type of a day of it: a day itself, a moment, whose day is UTC's,
--| and an `Option` of either, where a null has none. `moved` is a day worked
--| out from the value's, `onDay` the same value of another day, and `civil`
--| the SQL of the value's day or time as a `timestamp`, which knows no time
--| zone. That `civil` is the time `moved` starts from is the word of whoever
--| writes an instance.
@[audit.byWord]
interface Sql.OnCalendar (a: Type) (b: Type) = {
  moved: (Date → Date) → a → b,
  onDay: a → b → a,
  civil: (said: Text) → Text
}

instance Sql.OnCalendar.date: Sql.OnCalendar Date Date :=
  { moved = to day => to day, onDay = _ day => day, civil = said => "${said}::timestamp" }

instance Sql.OnCalendar.instant: Sql.OnCalendar Instant Date := {
  moved = to moment => to moment.date,
  onDay = Sql.Dated.instant.onDay,
  civil = said => "(${said} at time zone 'UTC')"
}

instance Sql.OnCalendar.option [auto calendar: Sql.OnCalendar a b]: Sql.OnCalendar (Option a) (Option b) := {
  moved = to value => value.map (calendar.moved to),
  onDay = value day => value.flatMap (at => day.map (calendar.onDay at)),
  civil = calendar.civil
}

--| The first day of a part of the calendar that the value is in, `part`
--| being PostgreSQL's name for the part, which `date_trunc` cuts a time to.
def Sql.Expr.startOf [auto calendar: Sql.OnCalendar a b] (expr: Sql.Expr row a) (part: Text) (first: Date → Date):
    Sql.Expr row b :=
  {
    said = naming => "date_trunc('${part}', ${calendar.civil (expr.said naming)})::date",
    column = {
      name = "${part} in UTC",
      get = calendar.moved first ∘ expr.column.get,
      put = r day => expr.column.put r (calendar.onDay (expr.column.get r) day)
    },
    worked = True
  }

--| The month of a value that is no field as it is: see [`Sql.monthOf`].
def Sql.Expr.monthOf [auto calendar: Sql.OnCalendar a b] (expr: Sql.Expr row a): Sql.Expr row b :=
  expr.startOf "month" .firstOfMonth

--| The year of a value that is no field as it is: see [`Sql.yearOf`].
def Sql.Expr.yearOf [auto calendar: Sql.OnCalendar a b] (expr: Sql.Expr row a): Sql.Expr row b :=
  expr.startOf "year" .firstOfYear

--| The month that a column of days, or of moments, is in, as the month's
--| first day: 1 December 2026 for the 24th. In a program it is
--| `day.firstOfMonth`, or `instant.date.firstOfMonth`, a moment's month being
--| UTC's as its day is ([`Sql.dayOf`]).
--|
--| It is a `Date` like any other: to group by (`.groupBy (Sql.monthOf .day)
--| Sql.count`), with another key too ([`Sql.From.groupByAll`]), to order by,
--| to choose, and to ask for (`.whereThat ((Sql.monthOf .day).passes
--| (Sql.is (Date.of 2026 12 1)))`, always with a month's first day). A month
--| with no rows makes no group.
--|
--| An index on the column doesn't serve a question about its month. The rows
--| of one month are also those from its first day up to the next month's,
--| which an index does serve:
--| `.where .day (Sql.atLeast first) |> .where .day (Sql.lessThan next)`.
def Sql.monthOf [auto calendar: Sql.OnCalendar a b] (of: FieldOf row a): Sql.Expr row b := (Sql.the of).monthOf

--| The year that a column of days, or of moments, is in, as its 1 January:
--| `day.firstOfYear`. Otherwise as [`Sql.monthOf`].
def Sql.yearOf [auto calendar: Sql.OnCalendar a b] (of: FieldOf row a): Sql.Expr row b := (Sql.the of).yearOf

--| The condition that the value passes a test, for a value that isn't a
--| field as it is: `(Sql.dayOf (.placed)).passes (Sql.is day)`. A field's
--| own is [`Sql.Test.on`].
def Sql.Expr.passes (expr: Sql.Expr row a) (check: Sql.Test a): Sql.Condition row :=
  { said = naming => check.pieces (expr.said naming), truth = check.truth ∘ expr.column.get }

--| A whole row read by a shape: every value, and no cell over.
def Sql.Shape.whole (shape: Sql.Shape row f) (table: Text) (cells: List Sql.Cell): Result f Sql.Unread :=
  match shape.read table cells with
    | Err unread => Err unread
    | Ok (made, []) => Ok made
    | Ok (_, [extra, .._]) => Err { table, column = extra.name, wrong = Extra }

--| Which values to answer for each row, and what to make of them: a
--| [`Sql.Shape`], as a table has, with each value's SQL. Begun with
--| [`Sql.Choice.of`] and given each value with `with`, as a shape is.
--| `columns` is each value's SQL, given how the statement writes a
--| field's column, as [`Sql.Expr`]'s `said` is.
@[audit.byWord]
type Sql.Choice (row: Type) (out: Type) = {
  columns: (naming: Text → Text) → List Text,
  shape: Sql.Shape row out
}

--| A choice that will be made by `make`, a function of the values still
--| to be added: `Sql.Choice.of ((tracking: Text) (grams: Nat) =>
--| { tracking, grams }) |> .with Parcels.tracking.expr |> .with
--| Parcels.grams.expr`.
def Sql.Choice.of (make: out): Sql.Choice row out := { columns = _ => [], shape = Sql.Shape.of make }

--| The choice with its next value.
def Sql.Choice.with [auto stored: Sql.Stored a] (choice: Sql.Choice row (a → out)) (expr: Sql.Expr row a):
    Sql.Choice row out :=
  { columns = naming => choice.columns naming ++ [expr.answered naming], shape = choice.shape.withColumn expr.inAnswer }

--| A finished `select` with no order: what is sent, the rows it means on
--| the model, in the model's order, which the database doesn't promise,
--| and how a row a database sends is read.
@[audit.byWord]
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

--| A read that always has exactly one answer (`any`, a total over all
--| the rows): what is sent, the answer on the model, and how the one row
--| a database sends is read. Its `fetch` is the answer itself, not a
--| list of one.
@[audit.byWord]
type Sql.One (db: Type) (a: Type) = {
  pieces: List Sql.Piece,
  value: db → a,
  read: List Sql.Cell → Result a Sql.Unread
}

--| The answer a database may give: the model's, and no other.
def Sql.One.Allows (one: Sql.One db a) (state: db) (answer: a): Prop := answer = one.value state

--| The answer on the model.
def Sql.One.run (one: Sql.One db a) (state: db): a := one.value state

--| What is sent.
def Sql.One.statement (one: Sql.One db a): Sql.Statement := Sql.Statement.of one.pieces

--| The answer as a select of one row, for code that treats every select
--| alike.
def Sql.One.listed (one: Sql.One db a): Sql.Rows db a :=
  { pieces = one.pieces, rows = state => [one.value state], read = one.read }

--| `select` of the given columns `from` the source.
def Sql.selectPieces (columns: List Text) (source: List Sql.Piece): List Sql.Piece :=
  [Raw "select ${columns.joinWith ", "} from ", ..source]

--| Every column of every row.
def Sql.From.listed (from: Sql.From db row): Sql.Rows db row :=
  { pieces = Sql.selectPieces from.columns from.tail, rows = from.rows, read = from.read }

--| The answers a database may give: the rows in any order.
def Sql.From.Allows (from: Sql.From db row) (state: db) (answer: List row): Prop := from.listed.Allows state answer

--| One allowed answer, for tests: the rows in the model's order.
def Sql.From.run (from: Sql.From db row) (state: db): List row := from.rows state

--| What is sent.
def Sql.From.statement (from: Sql.From db row): Sql.Statement := from.listed.statement

--| Only the chosen values of each row, made into what the choice makes.
--| Rows are not merged: two rows with the same values are two answers.
def Sql.From.select (from: Sql.From db row) (choice: Sql.Choice row out): Sql.Rows db out := {
  pieces = Sql.selectPieces (choice.columns from.naming) from.tail,
  rows = state => (from.rows state).map choice.shape.again,
  read = choice.shape.whole from.name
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
def Sql.From.any (from: Sql.From db row): Sql.One db Bool := {
  pieces = [Raw "select exists (select 1 from ", ..from.tail] ++ [Raw ")"],
  value = state => !((from.rows state).isEmpty),
  read = Sql.Stored.only from.name "exists"
}

--| Whether the query has any row.
def Sql.Query.any (query: Sql.Query db row): Sql.One db Bool := query.asFrom.any

--| A value of a column of an order, to go on after ([`Sql.Ordered.after`]):
--| its place in the order, and the conditions that compare the column with
--| it, each given the column's SQL. `level` is met by the rows level with
--| it, `further` by those after it (`None` where there can be none, after a
--| null that comes last), and `bound`, where one comparison says it, by both:
--| an index on the column serves that one. `value` is what to send in a
--| comparison of several columns at once, where it is no null and a column
--| can hold it.
@[audit.byWord]
type Sql.Place = {
  rank: (Int, List Int),
  value: Option Sql.Value,
  level: (subject: Text) → List Sql.Piece,
  further: (subject: Text) → Option (List Sql.Piece),
  bound: (subject: Text) → Option (List Sql.Piece)
}

--| How an order's column is gone on from: its SQL without the `desc`,
--| whether it goes down, whether it may be null, the text a cursor keeps of
--| a row's value (`None` for a null), and the value read back from such a
--| text, which is `None` for a text that is no value of the column.
@[audit.byWord]
type Sql.Onward (row: Type) = {
  subject: (naming: Text → Text) → Text,
  down: Bool,
  nullable: Bool,
  text: row → Option Text,
  read: Option Text → Option Sql.Place
}

--| One column of an order: its SQL, given how the statement writes a
--| field's column ([`Sql.Expr`]'s `said`), and each row's place in it.
--| `onward` is for paging ([`Sql.Ordered.after`]): the library's orders have
--| it, and one made by hand without it can't be gone on from.
@[audit.byWord]
type Sql.Order (row: Type) = {
  said: (naming: Text → Text) → Text,
  rank: row → (Int, List Int),
  onward: Option (Sql.Onward row) := None
}

--| The order's SQL in a statement on one table.
def Sql.Order.text (order: Sql.Order row): Text := order.said Sql.name

--| A value's place in the order going up, or going `down`: the same place
--| turned round.
def Sql.Ranked.place [auto ranked: Sql.Ranked a] (down: Bool) (x: a): (Int, List Int) := match ranked.rank x with
  | (group, place) => if down then (0 - group.toInt, place.map (n => 0 - n)) else (group.toInt, place)

--| The place of a value among a column's, nulls last going up and first
--| going down.
def Sql.Place.of [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (down: Bool) (x: a): Sql.Place :=
  let isNull := (stored.write x).isNull
  let sendable := !isNull && stored.fits x
  {
    rank = Sql.Ranked.place down x,
    value = if sendable then Some (stored.write x) else None,
    level = subject =>
      if isNull then [Raw "${subject} is null"]
      else if sendable then [Raw "${subject} = ", Hole (stored.write x)]
      else Sql.Test.settled subject False,
    further = subject =>
      match (isNull, down) with
        | (True, True) => Some [Raw "${subject} is not null"]
        | (True, False) => None
        | (False, True) => Some ((Sql.lessThan x).pieces subject)
        | (False, False) =>
          Some ((Sql.moreThan x).pieces subject ++ [if stored.nullable => Raw " or ${subject} is null"]),
    bound = subject =>
      match (isNull, down) with
        | (True, _) => None
        | (False, True) => Some ((Sql.atMost x).pieces subject)
        | (False, False) => if stored.nullable then None else Some ((Sql.atLeast x).pieces subject)
  }

--| How a column's order is gone on from.
def Sql.Expr.onward [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (expr: Sql.Expr row a) (down: Bool):
    Sql.Onward row :=
  {
    subject = expr.said,
    down,
    nullable = stored.nullable,
    text = r => (stored.write (expr.column.get r)).sent,
    read = text =>
      match stored.read text with
        | Ok x => Some (Sql.Place.of down x)
        | Err _ => None
  }

--| Smallest first, nulls last.
def Sql.Expr.ascending [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (expr: Sql.Expr row a): Sql.Order row :=
  {
    said = expr.said,
    rank = r => Sql.Ranked.place False (expr.column.get r),
    onward = Some (expr.onward (down := False))
  }

--| Greatest first, nulls first: the ascending order turned round, which
--| is where PostgreSQL puts nulls under `desc`.
def Sql.Expr.descending [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (expr: Sql.Expr row a): Sql.Order row :=
  {
    said = naming => expr.said naming ++ " desc",
    rank = r => Sql.Ranked.place True (expr.column.get r),
    onward = Some (expr.onward (down := True))
  }

--| The column of a query on its own table, smallest first.
def Sql.ascending [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (of: FieldOf row a): Sql.Order row :=
  (Sql.the of).ascending

--| The column of a query on its own table, greatest first.
def Sql.descending [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (of: FieldOf row a): Sql.Order row :=
  (Sql.the of).descending

--| A text value of each row, to be ordered and compared by code point:
--| `(Sql.byCodePoint (.owner)).ascending`, `.descending`, `.atLeast "m"`,
--| `.atMost "m"`, `.lessThan "m"`, `.moreThan "m"`, and as totals `.least`
--| and `.greatest`.
--|
--| This is the only order of text the library gives, and it is not the
--| dictionary's: every capital comes before every small letter (`Zebra`
--| before `apple`), an accented letter after all the plain ones (`zoo`
--| before `École`), a space and most punctuation before the digits and
--| letters, a text before every longer text that starts with it. A
--| database's own order of text is its collation's, different from one
--| database to the next and stated nowhere a proof could use, so none is
--| offered.
--|
--| What is sent names the order, `collate "C"`, whatever the database's
--| or the column's collation is. PostgreSQL's manual says of the `C`
--| collation that it sorts "by byte values rather than natural language
--| order"; a database's text is UTF-8 (the library's schema is for such a
--| database), whose byte order is code point order.
--|
--| The cost: the manual also says "An index can support only one
--| collation per index column", so an ordinary index on the column can't
--| serve these orders and comparisons. One made for them can: `create
--| index … on parcels (owner collate "C")`, or the column itself declared
--| `text collate "C"`.
@[audit.byWord]
type Sql.ByCodePoint (row: Type) (a: Type) = {
  expr: Sql.Expr row a,
  worded: Sql.Worded a,
  nullable: Bool -- whether the column may hold a null
}

--| The value, to order and compare by code point: see [`Sql.ByCodePoint`].
def Sql.Expr.byCodePoint [auto worded: Sql.Worded a] [auto stored: Sql.Stored a] (expr: Sql.Expr row a):
    Sql.ByCodePoint row a :=
  { expr, worded, nullable = stored.nullable }

--| The column of a query on its own table, to order and compare by code
--| point: see [`Sql.ByCodePoint`].
def Sql.byCodePoint [auto worded: Sql.Worded a] [auto stored: Sql.Stored a] (of: FieldOf row a):
    Sql.ByCodePoint row a :=
  (Sql.the of).byCodePoint

--| The value's SQL with its order named, given how the statement writes a
--| field's column.
def Sql.ByCodePoint.said (by: Sql.ByCodePoint row a) (naming: Text → Text): Text :=
  by.expr.said naming ++ " collate \"C\""

--| The value's SQL with its order named, in a statement on one table.
def Sql.ByCodePoint.text (by: Sql.ByCodePoint row a): Text := by.said Sql.name

--| A text up to its first U+0000, and whether it had one. No column
--| holds that character, so a comparison with a text that has it is
--| settled by the part before: a column's text is past the whole text
--| exactly when it is past that part.
def Sql.ByCodePoint.sendable (text: Text): (Text, Bool) :=
  let kept := text.toList.takeWhile (.toNat != 0)
  (Text.fromList kept, kept.length != text.length)

--| A comparison of `subject`, whose order is named, with a text or a null,
--| `operator` being SQL's, and `above` whether it asks for the texts past
--| it. No column's text is one with a U+0000, so there `>=` and `>` ask the
--| same, and so do `<=` and `<`.
def Sql.ByCodePoint.against (subject operator: Text) (above: Bool) (text: Option Text): List Sql.Piece :=
  match text with
    | None => [Raw "${subject} ${operator} ", Hole Null]
    | Some text =>
      match Sql.ByCodePoint.sendable text with
        | (whole, False) => [Raw "${subject} ${operator} ", Hole (Words whole)]
        | (start, True) =>
          if above then [Raw "not (${subject} <= ", Hole (Words start), Raw ")"]
          else [Raw "${subject} <= ", Hole (Words start)]

--| The comparison's SQL: [`Sql.ByCodePoint.against`] the value.
def Sql.ByCodePoint.compared (by: Sql.ByCodePoint row a) (operator: Text) (above: Bool) (x: a) (naming: Text → Text):
    List Sql.Piece :=
  Sql.ByCodePoint.against (by.said naming) operator above (by.worded.words x)

--| Where a text, or a null, comes by code point: [`Sql.Worded.ranked`]'s
--| place, or that turned round going `down`.
def Sql.ByCodePoint.place (down: Bool) (text: Option Text): (Int, List Int) :=
  Sql.Ranked.place [ranked := Sql.Worded.ranked [a := Option Text]] down text

--| How the order by code point is gone on from. A cursor keeps the text as
--| it is.
def Sql.ByCodePoint.onward (by: Sql.ByCodePoint row a) (down: Bool): Sql.Onward row := {
  subject = by.said,
  down,
  nullable = by.nullable,
  text = by.worded.words ∘ by.expr.column.get,
  read = text =>
    Some {
      rank = Sql.ByCodePoint.place down text,
      value = match text.map Sql.ByCodePoint.sendable with
        | Some (whole, False) => Some (Words whole)
        | _ => None,
      level = subject =>
        match text.map Sql.ByCodePoint.sendable with
          | None => [Raw "${subject} is null"]
          | Some (whole, False) => [Raw "${subject} = ", Hole (Words whole)]
          | Some (_, True) => Sql.Test.settled subject False,
      further = subject =>
        match (text.isNone, down) with
          | (True, True) => Some [Raw "${subject} is not null"]
          | (True, False) => None
          | (False, True) => Some (Sql.ByCodePoint.against subject "<" (above := False) text)
          | (False, False) =>
            Some
              (Sql.ByCodePoint.against subject ">" (above := True) text
                ++ [if by.nullable => Raw " or ${subject} is null"]),
      bound = subject =>
        match (text.isNone, down) with
          | (True, _) => None
          | (False, True) => Some (Sql.ByCodePoint.against subject "<=" (above := False) text)
          | (False, False) =>
            if by.nullable then None else Some (Sql.ByCodePoint.against subject ">=" (above := True) text)
    }
}

--| First by code point first, nulls last.
def Sql.ByCodePoint.ascending (by: Sql.ByCodePoint row a): Sql.Order row := {
  said = by.said,
  rank = r => Sql.ByCodePoint.place False (by.worded.words (by.expr.column.get r)),
  onward = Some (by.onward (down := False))
}

--| Last by code point first, nulls first.
def Sql.ByCodePoint.descending (by: Sql.ByCodePoint row a): Sql.Order row := {
  said = naming => by.said naming ++ " desc",
  rank = r => Sql.ByCodePoint.place True (by.worded.words (by.expr.column.get r)),
  onward = Some (by.onward (down := True))
}

--| The text is `x` or after it by code point. Unknown when either is
--| null.
def Sql.ByCodePoint.atLeast (by: Sql.ByCodePoint row a) (x: a): Sql.Condition row :=
  let ranked := Sql.Worded.ranked [worded := by.worded]
  {
    said = by.compared ">=" (above := True) x,
    truth = r =>
      if (by.worded.words (by.expr.column.get r)).isNone || (by.worded.words x).isNone then None
      else Some (ranked.rank x ≤ ranked.rank (by.expr.column.get r))
  }

--| The text is `x` or before it by code point. Unknown when either is
--| null.
def Sql.ByCodePoint.atMost (by: Sql.ByCodePoint row a) (x: a): Sql.Condition row :=
  let ranked := Sql.Worded.ranked [worded := by.worded]
  {
    said = by.compared "<=" (above := False) x,
    truth = r =>
      if (by.worded.words (by.expr.column.get r)).isNone || (by.worded.words x).isNone then None
      else Some (ranked.rank (by.expr.column.get r) ≤ ranked.rank x)
  }

--| The text is before `x` by code point, and not `x` itself. Unknown when
--| either is null.
def Sql.ByCodePoint.lessThan (by: Sql.ByCodePoint row a) (x: a): Sql.Condition row :=
  let ranked := Sql.Worded.ranked [worded := by.worded]
  {
    said = by.compared "<" (above := False) x,
    truth = r =>
      if (by.worded.words (by.expr.column.get r)).isNone || (by.worded.words x).isNone then None
      else Some (ranked.rank (by.expr.column.get r) < ranked.rank x)
  }

--| The text is after `x` by code point, and not `x` itself. Unknown when
--| either is null.
def Sql.ByCodePoint.moreThan (by: Sql.ByCodePoint row a) (x: a): Sql.Condition row :=
  let ranked := Sql.Worded.ranked [worded := by.worded]
  {
    said = by.compared ">" (above := True) x,
    truth = r =>
      if (by.worded.words (by.expr.column.get r)).isNone || (by.worded.words x).isNone then None
      else Some (ranked.rank x < ranked.rank (by.expr.column.get r))
  }

--| Rows asked for in an order, perhaps only the first few, and perhaps
--| only some values of each: `row` is what is put in order and `out` what
--| is answered, the same until a `select` (`shown`, with `columns` its
--| SQL and `read` how a database's row is read). The order is of the
--| whole rows, so it may use a value the answer leaves out. `naming` is
--| how the statement writes the column of a field of `row`, as in
--| [`Sql.From`]. `onwards` is how each column of the order is gone on from
--| ([`Sql.Ordered.after`]). `tailWith` is what follows `from`, up to the
--| `order by`, with these conditions after the `where`'s own.
-- One field, not the source and the conditions: in a proof about a list
-- sorted as a request asks, a field read from an order not yet known has
-- every order it may be written out in it, so each reading counts.
@[audit.byWord]
type Sql.Ordered (db: Type) (row: Type) (out: Type) = {
  name: Text,
  columns: List Text,
  tailWith: (more: List (List Sql.Piece)) → List Sql.Piece,
  rows: db → List row,
  by: List Text,
  rank: row → List (Int, List Int),
  count: Option Nat,
  shown: row → out,
  read: List Sql.Cell → Result out Sql.Unread,
  naming: Text → Text := Sql.name,
  onwards: List (Option (Sql.Onward row)) := []
}

--| What follows `from`: the source and its `where`.
def Sql.Ordered.tail (ordered: Sql.Ordered db row out): List Sql.Piece := ordered.tailWith []

--| The rows in the given order.
def Sql.From.ordered (from: Sql.From db row) (order: Sql.Order row): Sql.Ordered db row row := {
  name = from.name,
  columns = from.columns,
  tailWith = more => from.source ++ Sql.wherePieces (from.conditions ++ more),
  rows = from.rows,
  by = [order.said from.naming],
  rank = r => [order.rank r],
  count = None,
  shown = r => r,
  read = from.read,
  naming = from.naming,
  onwards = [order.onward]
}

--| The query's rows in the given order: `.ordered (Sql.descending (.grams))`.
def Sql.Query.ordered (query: Sql.Query db row) (order: Sql.Order row): Sql.Ordered db row row :=
  query.asFrom.ordered order

--| The query's rows by a field, smallest first, nulls last: `.orderBy
--| (.grams)`. Any other order is [`Sql.Query.ordered`].
def Sql.Query.orderBy [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a]
    (query: Sql.Query db row) (of: FieldOf row a):
    Sql.Ordered db row row :=
  query.ordered (Sql.ascending of)

--| Rows that the earlier orders leave tied, in this one.
def Sql.Ordered.thenBy (ordered: Sql.Ordered db row out) (order: Sql.Order row): Sql.Ordered db row out := { ordered |
  by = ordered.by ++ [order.said ordered.naming],
  rank = r => ordered.rank r ++ [order.rank r],
  onwards = ordered.onwards ++ [order.onward]
}

--| At most the first `count` rows.
def Sql.Ordered.limit (ordered: Sql.Ordered db row out) (count: Nat): Sql.Ordered db row out :=
  { ordered | count = Some count }

--| Only the chosen values of each row, in the same order.
def Sql.Ordered.select (ordered: Sql.Ordered db row any) (choice: Sql.Choice row out): Sql.Ordered db row out := {
  name = ordered.name,
  columns = choice.columns ordered.naming,
  tailWith = ordered.tailWith,
  rows = ordered.rows,
  by = ordered.by,
  rank = ordered.rank,
  count = ordered.count,
  shown = choice.shape.again,
  read = choice.shape.whole ordered.name,
  naming = ordered.naming,
  onwards = ordered.onwards
}

--| Whether `first` may come before `second`.
def Sql.Ordered.inOrder (ordered: Sql.Ordered db row out) (first second: row): Bool :=
  Ordering.isLessEq (Ord.compare (ordered.rank first) (ordered.rank second))

--| The whole rows in an order a database may give them, before any
--| limit: rows tied on every order may come either way round.
def Sql.Ordered.AllowsWhole (ordered: Sql.Ordered db row out) (state: db) (whole: List row): Prop :=
  List.Perm whole (ordered.rows state) ∧ List.Sorted ordered.inOrder whole

--| The first rows the limit leaves, each as the answer has it.
def Sql.Ordered.cut (ordered: Sql.Ordered db row out) (whole: List row): List out := match ordered.count with
  | None => whole.map ordered.shown
  | Some count => (whole.take count).map ordered.shown

--| The answers a database may give: the first rows of some allowed
--| order of the whole.
def Sql.Ordered.Allows (ordered: Sql.Ordered db row out) (state: db) (answer: List out): Prop :=
  ∃ (whole: List row) => ordered.AllowsWhole state whole ∧ answer = ordered.cut whole

--| The whole rows in order as the model gives them: ties in the model's
--| order.
def Sql.Ordered.whole (ordered: Sql.Ordered db row out) (state: db): List row :=
  (ordered.rows state).sortOn ordered.rank

--| One allowed answer, for tests. Ties come in the model's order, which
--| no database promises: order by a key as well to leave none.
def Sql.Ordered.run (ordered: Sql.Ordered db row out) (state: db): List out := ordered.cut (ordered.whole state)

--| The limit as it is sent, with its number as a value. One past `bigint`
--| is past every table's rows and is not sent.
def Sql.Ordered.limited (ordered: Sql.Ordered db row out): List Sql.Piece := match ordered.count with
  | None => []
  | Some count => if Sql.fitsBigint count.toInt then [Raw " limit ", Hole (Whole count.toInt)] else []

--| What is sent: the select, `order by`, and the limit
--| ([`Sql.Ordered.limited`]).
def Sql.Ordered.statement (ordered: Sql.Ordered db row out): Sql.Statement :=
  Sql.Statement.of
    (Sql.selectPieces ordered.columns ordered.tail ++ [Raw " order by ${ordered.by.joinWith ", "}"] ++ ordered.limited)

--| Whether there is any row, as [`Sql.Query.any`] says of a query: one
--| answer, always. The order makes no difference to it and is not sent; a
--| limit does when it is 0.
def Sql.Ordered.any (ordered: Sql.Ordered db row out): Sql.One db Bool := {
  pieces = [Raw "select exists (select 1 from ", ..ordered.tail] ++ ordered.limited ++ [Raw ")"],
  value = state => !((ordered.cut (ordered.rows state)).isEmpty),
  read = Sql.Stored.only ordered.name "exists"
}

--| The rows cut to the first: `limit 1`, or still `limit 0` where that was
--| asked.
def Sql.Ordered.one (ordered: Sql.Ordered db row out): Sql.Ordered db row out :=
  ordered.limit
    (match ordered.count with
      | Some Zero => 0
      | _ => 1)

--| The first rows a database may give ([`Sql.Ordered.first`]): the first
--| of the whole rows in some order they may come in, as the answer shows
--| it, and `None` where there are none.
def Sql.Ordered.AllowsFirst (ordered: Sql.Ordered db row out) (state: db) (answer: Option out): Prop :=
  ∃ (whole: List row) => ordered.AllowsWhole state whole ∧ answer = (ordered.one.cut whole).head

--| A database's whole answer read row by row, as [`Sql.Query.answer`]
--| does: the first row that doesn't fit is the answer.
def Sql.answer (table: Text) (read: List Sql.Cell → Result row Sql.Unread)
    (heading: List (Text, Nat)) (rows: List (List (Option Text))):
    Result (List row) Sql.Unread :=
  Result.traverse rows (values =>
    match Sql.Cell.zip heading values with
      | Some cells => read cells
      | None => Err { table, column = "", wrong = NoColumn })

--| Read a database's answer, keeping the rows' order.
def Sql.Ordered.answer (ordered: Sql.Ordered db row out) (heading: List (Text, Nat)) (rows: List (List (Option Text))):
    Result (List out) Sql.Unread :=
  Sql.answer ordered.name ordered.read heading rows

--| Read a database's answer to a join or a query.
def Sql.From.answer (from: Sql.From db row) (heading: List (Text, Nat)) (rows: List (List (Option Text))):
    Result (List row) Sql.Unread :=
  Sql.answer from.name from.read heading rows

--| For this library's tests: [`Sql.Example.table`] read as referring to
--| itself, a row's `b` being another row's `a`.
def Sql.Example.above: Sql.On Sql.Example.Pair Sql.Example.Pair :=
  { left = Sql.field Sql.Example.b, right = Sql.field Sql.Example.a }

--| The other direction of [`Sql.Example.above`]: the rows whose `b` is
--| this row's `a`.
def Sql.Example.below: Sql.On Sql.Example.Pair Sql.Example.Pair :=
  { left = Sql.field Sql.Example.a, right = Sql.field Sql.Example.b }

--| Rows for this library's tests: 2 and 3 are below 1, 4 is below a row
--| that isn't there, and 1 and 5 are below nothing.
def Sql.Example.rows: List Sql.Example.Pair :=
  [{ a = 1, b = None }, { a = 2, b = Some 1 }, { a = 3, b = Some 1 }, { a = 4, b = Some 9 }, { a = 5, b = None }]

test "Sql: a join names its sides, so a table joins itself" :=
  let joined := Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
  joined.statement.text
    == "select \"l\".\"a\", \"l\".\"b\", \"r\".\"a\", \"r\".\"b\" from (select \"a\", \"b\" from \"pairs\") as \"l\" join (select \"a\", \"b\" from \"pairs\") as \"r\" on \"l\".\"b\" = \"r\".\"a\""
    ∧ joined.run Sql.Example.rows
      == [
        { left = { a = 2, b = Some 1 }, right = { a = 1, b = None } },
        { left = { a = 3, b = Some 1 }, right = { a = 1, b = None } }
      ]

test "Sql: a left join keeps every left row, and a condition on the right is part of the match" :=
  let narrowed := Sql.Example.table.all.where Sql.Example.a (Sql.atMost 0)
  let joined := Sql.Example.table.all.leftJoin Sql.Example.table.all Sql.Example.above
  let none := Sql.Example.table.all.leftJoin narrowed Sql.Example.above
  (joined.run Sql.Example.rows).map (.right.map .a) == [None, Some 1, Some 1, None, None]
    ∧ (none.run Sql.Example.rows).map (.right.map .a) == [None, None, None, None, None]
    ∧ none.statement
      == {
        text = "select \"l\".\"a\", \"l\".\"b\", \"r\".\"a\", \"r\".\"b\" from (select \"a\", \"b\" from \"pairs\") as \"l\" left join (select \"a\", \"b\" from \"pairs\" where \"a\" <= $1) as \"r\" on \"l\".\"b\" = \"r\".\"a\"",
        values = [Whole 0]
      }

test "Sql: exists and not exists along a link, a null going with nothing" :=
  let some := Sql.Example.table.all.whereAny Sql.Example.table.all Sql.Example.below
  let none := Sql.Example.table.all.whereNone Sql.Example.table.all Sql.Example.above
  (some.run Sql.Example.rows).map .a == [1]
    ∧ (none.run Sql.Example.rows).map .a == [1, 4, 5]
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
      |> .ordered (Sql.descending Sql.Example.b)
      |> .thenBy (Sql.ascending Sql.Example.a)
      |> .limit 3
      |> .select (Sql.Choice.of ((a: Nat) => a) |> .with (Sql.the Sql.Example.a))
  sorted.run Sql.Example.rows == [1, 5, 4]
    ∧ sorted.statement
      == { text = "select \"a\" from \"pairs\" order by \"b\" desc, \"a\" limit $1", values = [Whole 3] }

test "Sql: chosen columns of a join, each from its side" :=
  let chosen :=
    Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
      |> .select
        (Sql.Choice.of ((below above: Nat) => (below, above))
          |> .with (Sql.ofLeft Sql.Example.a)
          |> .with (Sql.ofRight Sql.Example.a))
  chosen.run Sql.Example.rows == [(2, 1), (3, 1)]
    ∧ chosen.statement.text
      == "select \"l\".\"a\", \"r\".\"a\" from (select \"a\", \"b\" from \"pairs\") as \"l\" join (select \"a\", \"b\" from \"pairs\") as \"r\" on \"l\".\"b\" = \"r\".\"a\""

test "Sql: a field of a join's row is sent with its side, in an order and in a choice" :=
  let joined := Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
  let sorted := joined.ordered (Sql.descending (.left.a)) |> .thenBy (Sql.ascending (.right.b)) |> .limit 5
  let chosen := sorted.select (Sql.Choice.of ((above: Nat) => above) |> .with (Sql.the (.right.a)))
  let from :=
    "from (select \"a\", \"b\" from \"pairs\") as \"l\" join (select \"a\", \"b\" from \"pairs\") as \"r\" on \"l\".\"b\" = \"r\".\"a\" order by \"l\".\"a\" desc, \"r\".\"b\" limit $1"
  (sorted.run Sql.Example.rows).map .left.a == [3, 2]
    ∧ sorted.statement.text == "select \"l\".\"a\", \"l\".\"b\", \"r\".\"a\", \"r\".\"b\" ${from}"
    ∧ chosen.run Sql.Example.rows == [1, 1]
    ∧ chosen.statement.text == "select \"r\".\"a\" as \"right.a\" ${from}"
    ∧ chosen.read [{ name = "right.a", number = 20, text = Some "1" }] == Ok 1

test "Sql: a column called left.a is told from the left side's a" :=
  ["due", "left.due", "right.due", "left.left.due", "right.left.due", "leftover"].map Sql.sided
    == ["\"due\"", "\"l\".\"due\"", "\"r\".\"due\"", "\"l\".\"left.due\"", "\"r\".\"left.due\"", "\"leftover\""]

test "Sql: whether there is any row is one answer" :=
  let any := Sql.Example.table.all.where Sql.Example.a (Sql.atLeast 99) |> .any
  any.run Sql.Example.rows == False
    ∧ any.run [{ a = 99, b = None }] == True
    ∧ any.listed.run [{ a = 99, b = None }] == [True]
    ∧ any.statement == { text = "select exists (select 1 from \"pairs\" where \"a\" >= $1)", values = [Whole 99] }

--| For this library's tests: the cells a database sends for a row of
--| [`Sql.Example.table`], `None` being a null.
def Sql.Example.cells (a b: Option Text): List Sql.Cell :=
  [{ name = "a", number = 20, text = a }, { name = "b", number = 20, text = b }]

test "Sql: a join's row is read as the left cells, then the right" :=
  let joined := Sql.Example.table.all.join Sql.Example.table.all Sql.Example.above
  joined.read (Sql.Example.cells (Some "2") (Some "1") ++ Sql.Example.cells (Some "1") None)
    == Ok { left = { a = 2, b = Some 1 }, right = { a = 1, b = None } }

test "Sql: a left join reads no right row apart from a right row with nulls" :=
  let joined := Sql.Example.table.all.leftJoin Sql.Example.table.all Sql.Example.above
  joined.read (Sql.Example.cells (Some "4") (Some "9") ++ Sql.Example.cells None None)
    == Ok { left = { a = 4, b = Some 9 }, right = None }
    ∧ joined.read (Sql.Example.cells (Some "2") (Some "1") ++ Sql.Example.cells (Some "1") None)
      == Ok { left = { a = 2, b = Some 1 }, right = Some { a = 1, b = None } }

test "Sql: chosen values are read in their order, and a wrong column is named" :=
  let chosen :=
    Sql.Example.table.all.leftJoin Sql.Example.table.all Sql.Example.above
      |> .select
        (Sql.Choice.of ((below: Nat) (above: Option Nat) => (below, above))
          |> .with (Sql.ofLeft Sql.Example.a)
          |> .with (Sql.ifAny Sql.Example.a))
  chosen.read [{ name = "a", number = 20, text = Some "4" }, { name = "a", number = 20, text = None }] == Ok (4, None)
    ∧ chosen.read [{ name = "a", number = 20, text = Some "2" }, { name = "a", number = 20, text = Some "1" }]
      == Ok (2, Some 1)
    ∧ chosen.read [{ name = "a", number = 20, text = Some "2" }, { name = "b", number = 20, text = Some "1" }]
      == Err { table = "pairs left join pairs", column = "a", wrong = Sql.Wrong.Named "b" }

test "Sql: order is ascending with nulls last, and a limit takes the first" :=
  let ordered := Sql.Example.table.all |> .orderBy Sql.Example.b |> .thenBy (Sql.ascending Sql.Example.a)
  ordered.run [{ a = 1, b = None }, { a = 2, b = Some 9 }, { a = 3, b = Some 4 }]
    == [{ a = 3, b = Some 4 }, { a = 2, b = Some 9 }, { a = 1, b = None }]
    ∧ (ordered.limit 1).run [{ a = 1, b = None }, { a = 2, b = Some 9 }, { a = 3, b = Some 4 }]
      == [{ a = 3, b = Some 4 }]
    ∧ (ordered.limit 1).statement
      == { text = "select \"a\", \"b\" from \"pairs\" order by \"b\", \"a\" limit $1", values = [Whole 1] }

test "Sql: a limit past bigint is not sent" :=
  (Sql.Example.table.all.orderBy Sql.Example.a |> .limit 9223372036854775808).statement
    == { text = "select \"a\", \"b\" from \"pairs\" order by \"a\"", values = [] }

test "Sql: text is ordered by code point, and what is sent says so" :=
  let word: Sql.Expr Text Text :=
    { said = _ => "\"w\"", column = { name = "w", get = text => text, put = old new => new } }
  let texts := ["apple", "Zebra", "", "École", "ab", "a", "zoo"]
  word.byCodePoint.ascending.text == "\"w\" collate \"C\""
    ∧ word.byCodePoint.descending.text == "\"w\" collate \"C\" desc"
    ∧ texts.sortOn word.byCodePoint.ascending.rank == ["", "Zebra", "a", "ab", "apple", "zoo", "École"]
    ∧ texts.sortOn word.byCodePoint.descending.rank == ["École", "zoo", "apple", "ab", "a", "Zebra", ""]
    ∧ texts.filter (word.byCodePoint.atLeast "ab").holds == ["apple", "École", "ab", "zoo"]
    ∧ (word.byCodePoint.atMost "ab").pieces == [Raw "\"w\" collate \"C\" <= ", Hole (Words "ab")]

test "Sql: a comparison with a text that has U+0000 is settled by the part before it" :=
  let word: Sql.Expr Text Text :=
    { said = _ => "\"w\"", column = { name = "w", get = text => text, put = old new => new } }
  let texts := ["a", "ab", "b", ""]
  (word.byCodePoint.atLeast "a\u{0}b").pieces == [Raw "not (\"w\" collate \"C\" <= ", Hole (Words "a"), Raw ")"]
    ∧ (word.byCodePoint.atMost "a\u{0}b").pieces == [Raw "\"w\" collate \"C\" <= ", Hole (Words "a")]
    ∧ texts.filter (word.byCodePoint.atLeast "a\u{0}b").holds == ["ab", "b"]
    ∧ texts.filter (word.byCodePoint.atMost "a\u{0}b").holds == ["a", ""]
    ∧ (word.byCodePoint.moreThan "a\u{0}b").pieces == (word.byCodePoint.atLeast "a\u{0}b").pieces
    ∧ (word.byCodePoint.lessThan "a\u{0}b").pieces == (word.byCodePoint.atMost "a\u{0}b").pieces
    ∧ texts.filter (word.byCodePoint.moreThan "a\u{0}b").holds == ["ab", "b"]
    ∧ texts.filter (word.byCodePoint.lessThan "a\u{0}b").holds == ["a", ""]

test "Sql: texts before one and after one by code point, itself in neither" :=
  let word: Sql.Expr Text Text :=
    { said = _ => "\"w\"", column = { name = "w", get = text => text, put = old new => new } }
  let texts := ["apple", "Zebra", "ab", "zoo"]
  texts.filter (word.byCodePoint.lessThan "apple").holds == ["Zebra", "ab"]
    ∧ texts.filter (word.byCodePoint.moreThan "apple").holds == ["zoo"]
    ∧ (word.byCodePoint.lessThan "ab").pieces == [Raw "\"w\" collate \"C\" < ", Hole (Words "ab")]
    ∧ (word.byCodePoint.moreThan "ab").pieces == [Raw "\"w\" collate \"C\" > ", Hole (Words "ab")]

test "Sql: a text column that may be null: nulls last, and unknown in a comparison" :=
  let word: Sql.Expr (Option Text) (Option Text) :=
    { said = _ => "\"w\"", column = { name = "w", get = text => text, put = old new => new } }
  [None, Some "b", Some "a"].sortOn word.byCodePoint.ascending.rank == [Some "a", Some "b", None]
    ∧ [None, Some "b", Some "a"].sortOn word.byCodePoint.descending.rank == [None, Some "b", Some "a"]
    ∧ (word.byCodePoint.atLeast (Some "a")).truth None == None
    ∧ (word.byCodePoint.lessThan (Some "a")).truth None == None
    ∧ (word.byCodePoint.moreThan None).truth (Some "a") == None
