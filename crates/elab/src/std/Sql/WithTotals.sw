import Sql.Piece (Raw)
import Sql.Value (Whole)

-- Totals of other tables beside each row of a query, with what they mean on
-- the model and their laws.

--| The column as one of a record that holds the row in its field `of`: the
--| invoice's `total` is `invoice.total` of a record with an `invoice`.
def Sql.Field.within (field: Sql.Field a) (of: FieldOf t a): Sql.Field t :=
  let name := "${(Sql.column of).name}.${field.name}"
  {
    name,
    path = Some name,
    kind = field.kind,
    nullable = field.nullable,
    write = field.write ∘ of.get,
    unheld = field.unheld ∘ of.get,
    words = field.words
  }

--| How rows of two tables go together, for a record that holds the left row
--| in its field `of`: `Agency.customerOf.toTarget.within .invoice`, to join
--| the rows of a [`Sql.WithTotals`] with their customers.
def Sql.On.within (on: Sql.On a other) (of: FieldOf t a): Sql.On t other :=
  { left = on.left.within of, right = on.right }

--| The cells under other names: each that is called `from` of a pair, `to`.
--| The rest are left as they are.
def Sql.Cell.recalled: (names: List (Text, Text)) → (cells: List Sql.Cell) → List Sql.Cell
  | [(from, to), ..names], [cell, ..cells] =>
    [{ cell | name = if cell.name == from then to else cell.name }, ..Sql.Cell.recalled names cells]
  | _, cells => cells

--| Cells that have the names, and nothing beyond them renamed.
theorem Sql.Cell.recalledWritten ∀ (fields: List (Sql.Field row)) (from: Sql.Field row → Text)
    (r: row) (rest: List Sql.Cell):
    Sql.Cell.recalled
      (fields.map (field => (from field, field.name)))
      (fields.map (field => { field.cell r | name = from field }) ++ rest)
      = fields.map (.cell r) ++ rest :=
  match fields with
    | [] => cases
    | [field, ..more] =>
      let same: (from field == from field) = True := DecEq.refl (from field)
      rewrite same, Sql.Cell.recalledWritten more from r rest

--| A query's rows being put into a record of the program's own, `t`, each
--| with totals of other tables' rows that go with it: begun with
--| [`Sql.WithTotals.of`] and [`Sql.WithTotals.Made.each`], given each total by
--| [`Sql.WithTotals.with`], and made a query by [`Sql.WithTotals.query`]. `f`
--| is what the totals have made so far, a function from those still to come,
--| and in the end `t` itself.
--|
--| `columns` is the SQL of each column, with its name, `value` what a row
--| makes on the model, and `shape` how the record is read.
@[audit.byWord]
type Sql.WithTotals (db: Type) (row: Type) (t: Type) (f: Type) = {
  rows: Sql.Query db row,
  columns: List (List Sql.Piece),
  value: db → row → f,
  shape: Sql.Shape t f
}

--| How a record that begins with a whole row is read: `make` takes the row,
--| which is the record's field `of` and whose columns are named with it.
def Sql.Columns.starting (columns: Sql.Columns a) (of: FieldOf t a) (make: a → f): Sql.Shape t f := {
  fields = columns.shape.fields.map (.within of),
  read = table cells =>
    let own := Sql.Cell.recalled (columns.shape.fields.map (field => ((field.within of).name, field.name))) cells
    match columns.shape.read table own with
      | Err unread => Err unread
      | Ok (r, rest) => Ok (make r, rest),
  again = make ∘ of.get,
  law = table x rest =>
    rewrite List.mapMap columns.shape.fields (.cell x) (.within of),
        Sql.Cell.recalledWritten columns.shape.fields (field => (field.within of).name) (of.get x) rest,
        columns.shape.law table (of.get x) rest,
        columns.whole.same (of.get x)
}

--| How a record is made of a row and its totals, before anything says which:
--| what [`Sql.WithTotals.of`] gives.
type Sql.WithTotals.Made (f: Type) = { make: f }

--| Each row of a query with totals of the rows of other tables that go with
--| it, as a query of its own. What is left to pay of each invoice,
--| where payments and credit notes each have a table:
--|
--|   import Std (Int, List, Nat, Sql)
--|
--|   @[sql]
--|   type Invoice = { id: Nat, total: Nat }
--|
--|   @[sql]
--|   type Payment = { id: Nat, invoice: Nat, amount: Nat }
--|
--|   @[sql]
--|   type Credit = { id: Nat, invoice: Nat, amount: Nat }
--|
--|   type Books = { invoices: List Invoice, payments: List Payment, credits: List Credit }
--|
--|   def Books.paymentOf: Sql.Link Books Payment Invoice := Sql.link .payments .invoice (to := .invoices) (key := .id)
--|   def Books.creditOf: Sql.Link Books Credit Invoice := Sql.link .credits .invoice (to := .invoices) (key := .id)
--|
--|   def Invoices.table: Sql.Table Books Invoice := Sql.table .invoices (key := .id)
--|   def Payments.table: Sql.Table Books Payment := Sql.table .payments (key := .id)
--|   def Credits.table: Sql.Table Books Credit := Sql.table .credits (key := .id)
--|
--|   type Account = { invoice: Invoice, paid: Int, credited: Int }
--|
--|   def accounts: Sql.Query Books Account :=
--|     Sql.WithTotals.of (invoice paid credited => { invoice, paid, credited })
--|       |> .each .invoice Invoices.table.all
--|       |> .with .paid Payments.table.all Books.paymentOf.fromTarget (Sql.the .amount).sumOrZero
--|       |> .with .credited Credits.table.all Books.creditOf.fromTarget (Sql.the .amount).sumOrZero
--|       |> .query
--|
--|   def left: Sql.Expr Account Int := (Sql.the .invoice.total).minus (Sql.the .paid) |> .minus (Sql.the .credited)
--|
--|   def mostLeft: Sql.Ordered Books Account Account :=
--|     accounts.whereThat (left.passes (Sql.moreThan 0)) |> .ordered left.descending
--|
--| Each row comes once, whatever goes with it ([`Sql.WithTotals.rowsKept`]),
--| so two totals don't disturb each other, as the rows of two joins would:
--| there each payment is counted once for every credit note.
--|
--| The result is a query like any other, on the record's fields: `.where
--| .invoice.state …`, `Sql.the .paid`, `Sql.ascending .invoice.id`. It can be
--| narrowed, ordered, paged, chosen from, grouped, totalled and joined
--| ([`Sql.On.within`] for the row's own links). `each` takes a query too, so
--| the rows may be narrowed before.
--|
--| `make` makes the record of the row and then the totals, in the order they
--| are given. A total left out, or one put in another's field, doesn't
--| compile.
--|
--| It is sent as one statement, with a subquery in brackets for each total.
--| The database works a total out for each row it looks at, and may do so
--| again for each place in the statement that names it, so give the other
--| table an index on the column that refers to this one.
def Sql.WithTotals.of (make: f): Sql.WithTotals.Made f := { make }

--| The rows that get totals, for the record's field `of`: `.each .invoice
--| Invoices.table.all`. Their columns are those of the row's record, which is
--| marked `@[sql]`; a table whose columns are given by hand needs the same
--| `[columns := …]` here.
def Sql.WithTotals.Made.each [auto columns: Sql.Columns row] (made: Sql.WithTotals.Made (row → f))
    (of: FieldOf t row) (query: Sql.Query db row):
    Sql.WithTotals db row t f :=
  {
    rows = query,
    columns = columns.shape.fields.map (field => [Raw "${Sql.name field.name} as ${Sql.name (field.within of).name}"]),
    value = _ r => made.make r,
    shape = columns.starting of made.make
  }

--| The SQL of a total of the rows of `others` that go with the row of the
--| table named `table`, as one value. The names are as in
--| [`Sql.existsPieces`].
def Sql.Total.within (total: Sql.Total other a) (table: Text) (others: Sql.Query db other) (on: Sql.On row other):
    List Sql.Piece :=
  let inner := Sql.name (if table == "sub" then "sub2" else "sub")
  let said := (total.columns (name => "${inner}.${Sql.name name}")).map .said |> .joinWith ", "
  [Raw "(select ${said} from (", ..others.pieces]
    ++ [Raw ") as ${inner} where ${inner}.${Sql.name on.right.name} = ${Sql.name table}.${Sql.name on.left.name})"]

--| One more total, for the field `of`: of the rows of `others` that go with
--| each row, `Books.paymentOf.fromTarget` being the payments of an invoice.
--| `others` is a query, so it may be narrowed, and the same table may be
--| asked twice under different conditions.
--|
--| Where no row goes with one, the total is that of no rows: `.sumOrZero`
--| and `Sql.count` are 0, and `.sum`, `.least` and `.greatest` are `None`. A
--| row whose own column is null goes with nothing. A sum past `bigint` is the
--| database's error for the whole statement, as [`Sql.Expr.sum`] says, and
--| may be for a row that another condition leaves out.
--|
--| A total is one value here: for a count and a sum of the same rows, give
--| each its own `with`.
def Sql.WithTotals.with [auto stored: Sql.Stored a] (soFar: Sql.WithTotals db row t (a → f)) (of: FieldOf t a)
    (others: Sql.Query db other) (on: Sql.On row other) (total: Sql.Total other a):
    Sql.WithTotals db row t f :=
  {
    rows = soFar.rows,
    columns = soFar.columns
      ++ [total.within soFar.rows.table others on ++ [Raw " as ${Sql.name (Sql.column of).name}"]],
    value = state r => soFar.value state r (total.of ((others.rows state).filter (on.matches r))),
    shape = soFar.shape.with of
  }

--| The rows with their totals, as a query: see [`Sql.WithTotals.of`].
--| `whole`, that the record made again from its fields is the record, is
--| found by computing ([`Sql.Shape.Whole`]).
def Sql.WithTotals.query (soFar: Sql.WithTotals db row t t)
    [auto whole: Sql.Shape.Whole t soFar.shape.again]:
    Sql.Query db t :=
  {
    table = soFar.rows.table,
    fields = soFar.shape.fields,
    source = Some
      ([Raw "(select ", ..Sql.Piece.join soFar.columns ", "]
        ++ [Raw " from ", ..soFar.rows.chosenFrom]
        ++ soFar.rows.filter
        ++ [Raw ") as ${Sql.name soFar.rows.table}"]),
    conditions = [],
    rows = state => (soFar.rows.rows state).map (soFar.value state),
    -- A column's name has the row's field before it, and may so be one that
    -- PostgreSQL cuts: it answers the cut name.
    read = cells =>
      soFar.shape.whole soFar.rows.table
        (Sql.Cell.recalled (soFar.shape.fields.map (field => (Sql.cutName field.name, field.name))) cells)
  }

--| Each row that the query answers is made of one of the query's rows and
--| the totals of what goes with it, and each of the query's rows makes one.
--| With the record written out, `soFar.value state r` computes to it:
--| `{ invoice = r, paid = …, credited = … }`.
theorem Sql.WithTotals.found ∀ (soFar: Sql.WithTotals db row t t)
    [auto whole: Sql.Shape.Whole t soFar.shape.again]
    (state: db) (made: t):
    (made ∈ (soFar.query [whole := whole]).rows state)
      ↔ (∃ (r ∈ soFar.rows.rows state) => soFar.value state r = made) :=
  {
    forward = found => List.memMapElim (soFar.value state) made (soFar.rows.rows state) found,
    backward = match
      | (r, member, is) => rewrite <- is then List.memMapIntro (soFar.rows.rows state) r member (soFar.value state)
  }

--| The query's own rows come back, each as often as it was there and in the
--| model's order, whatever goes with them. `kept`, that the record's field
--| `of` is the row, is `_ => byComputing` of a record written out.
theorem Sql.WithTotals.rowsKept ∀ (soFar: Sql.WithTotals db row t t)
    [auto whole: Sql.Shape.Whole t soFar.shape.again]
    (state: db) (of: FieldOf t row)
    (kept: ∀ (r: row) => of.get (soFar.value state r) = r):
    ((soFar.query [whole := whole]).rows state).map of.get = soFar.rows.rows state :=
  let rows := soFar.rows.rows state
  rewrite List.mapMap rows of.get (soFar.value state), List.mapCong rows _ (r => r) kept, List.mapId rows

--| What a database sends for a record is read as the record, its columns'
--| names as PostgreSQL keeps them.
theorem Sql.WithTotals.readBack ∀ (soFar: Sql.WithTotals db row t t)
    [auto whole: Sql.Shape.Whole t soFar.shape.again] (made: t):
    (soFar.query [whole := whole]).read
      (soFar.shape.fields.map (field => { field.cell made | name = Sql.cutName field.name }))
      = Ok made :=
  let cells := soFar.shape.fields.map (field => { field.cell made | name = Sql.cutName field.name })
  let named := Sql.Cell.recalledWritten soFar.shape.fields (field => Sql.cutName field.name) made []
  rewrite List.appendNil cells, List.appendNil (soFar.shape.fields.map (.cell made)) at named then
    (rewrite named, soFar.shape.wholeWritten soFar.rows.table made, whole.same made)

--| The total beside a row is the total of the other query narrowed to it: the
--| payments whose `invoice` is this invoice's `id`. So the laws of a query's
--| total say what it is, such as [`Sql.Query.sumWhereIs`], and those of the
--| writes how it changes. `on` is written out in the statement; that of a
--| [`Sql.link`] between two columns computes to it.
theorem Sql.Query.totalBeside ∀ [auto stored: Sql.Stored k] [auto eq: DecEq k] (others: Sql.Query db other)
    (of: FieldOf other k) (total: Sql.Total other a) (state: db) (key: FieldOf row k) (r: row)
    [auto present: (stored.write (key.get r)).isNull = False]:
    let on: Sql.On row other := { left = Sql.field key, right = Sql.field of }
    total.of ((others.rows state).filter (on.matches r)) = ((others.whereIs of (key.get r)).total total).value state :=
  let on: Sql.On row other := { left = Sql.field key, right = Sql.field of }
  let same: ∀ (o: other) => on.matches r o = ((Sql.is (key.get r)).on of).holds o := o =>
    rewrite Sql.Test.isHolds of o [x := key.get r] [present := present] then
      (match equal: of.get o == key.get r with
        | True => Sql.matchesFinds key of r o present (DecEq.sound equal)
        | False =>
          match together: on.matches r o with
            | False => byComputing
            | True =>
              let is: of.get o = key.get r := Sql.matchesSound key of r o together
              (Bool.trueNotFalse (rewrite is, DecEq.refl (key.get r) at equal then equal)).impossible)
  Eq.cong total.of (List.filterCong (others.rows state) (on.matches r) ((Sql.is (key.get r)).on of).holds same)

--| For this library's tests: a row of [`Sql.Example.table`], how many rows
--| are below it, and what their numbers from 3 up come to.
type Sql.Example.Counted = {
  pair: Sql.Example.Pair,
  below: Nat,
  sum: Option Int
}

--| For this library's tests: see [`Sql.Example.Counted`].
def Sql.Example.counted (rows: Sql.Query (List Sql.Example.Pair) Sql.Example.Pair):
    Sql.Query (List Sql.Example.Pair) Sql.Example.Counted :=
  let all := Sql.Example.table.all
  Sql.WithTotals.of (pair below sum => { pair, below, sum })
    |> .each .pair rows [columns := { shape = Sql.Example.table.shape, whole = Sql.Example.table.whole }]
    |> .with .below all Sql.Example.below Sql.count
    |> .with .sum (all.where Sql.Example.a (Sql.atLeast 3)) Sql.Example.below (Sql.the Sql.Example.a).sum
    |> .query

test "Sql: totals of other rows beside each row, and of no rows where none goes with it" :=
  (Sql.Example.counted Sql.Example.table.all).run Sql.Example.rows |> .map (row => (row.pair.a, row.below, row.sum))
    == [(1, 2, Some 3), (2, 0, None), (3, 0, None), (4, 0, None), (5, 0, None)]

test "Sql: totals beside each row are one statement, its values in order" :=
  let some := Sql.Example.counted (Sql.Example.table.all.where Sql.Example.a (Sql.atMost 9))
  let sorted := some.where .below (Sql.atLeast 1) |> .ordered (Sql.descending .sum) |> .thenBy (Sql.ascending .pair.a)
  sorted.statement
    == {
      text = "select \"pair.a\", \"pair.b\", \"below\", \"sum\" from (select \"a\" as \"pair.a\", \"b\" as \"pair.b\", (select count(*) from (select \"a\", \"b\" from \"pairs\") as \"sub\" where \"sub\".\"b\" = \"pairs\".\"a\") as \"below\", (select cast(sum(\"sub\".\"a\") as bigint) from (select \"a\", \"b\" from \"pairs\" where \"a\" >= $1) as \"sub\" where \"sub\".\"b\" = \"pairs\".\"a\") as \"sum\" from \"pairs\" where \"a\" <= $2) as \"pairs\" where \"below\" >= $3 order by \"sum\" desc, \"pair.a\"",
      values = [Whole 3, Whole 9, Whole 1]
    }
    ∧ (sorted.run Sql.Example.rows).map .pair.a == [1]
