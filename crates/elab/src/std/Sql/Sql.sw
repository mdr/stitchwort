import Sql.Value (Null, Words, Whole, Flag)
import Sql.Kind (TextKind, IntegerKind, BooleanKind)
import Sql.Piece (Raw, Hole)
import Sql.Clash (Taken, Missing, StillUsed)

--| A value as a database is sent it: null, text, a whole number or a
--| truth value. Values travel beside a statement's text, never inside it.
type Sql.Value =
  | Null
  | Words (text: Text)
  | Whole (number: Int)
  | Flag (flag: Bool)

--| What a column holds.
type Sql.Kind = | TextKind | IntegerKind | BooleanKind

--| The kind's name in SQL: `text`, `bigint` or `boolean`.
def Sql.Kind.name: (kind: Sql.Kind) → Text
  | TextKind => "text"
  | IntegerKind => "bigint"
  | BooleanKind => "boolean"

--| A type a column can hold: its kind, whether it may be null, and the
--| value written for one. `Text`, `Nat`, `Int` and `Bool` are stored and
--| never null; `Option a` is the same column allowed to be null.
interface Sql.Stored (a: Type) = {
  kind: Sql.Kind,
  nullable: Bool,
  write: a → Sql.Value
}

instance Sql.Stored.text: Sql.Stored Text := { kind = TextKind, nullable = False, write = text => Words text }

instance Sql.Stored.nat: Sql.Stored Nat := { kind = IntegerKind, nullable = False, write = n => Whole n.toInt }

instance Sql.Stored.int: Sql.Stored Int := { kind = IntegerKind, nullable = False, write = n => Whole n }

instance Sql.Stored.bool: Sql.Stored Bool := { kind = BooleanKind, nullable = False, write = flag => Flag flag }

instance Sql.Stored.option [auto stored: Sql.Stored a]: Sql.Stored (Option a) := {
  kind = stored.kind,
  nullable = True,
  write = match
    | Some x => stored.write x
    | None => Null
}

--| A type whose order the database and the program agree on, so that a
--| column of it can be compared and sorted by: numbers and truth values
--| (false first), and an `Option` of one, where a null comes after every
--| value, as it does in PostgreSQL's ascending order. `Text` is left out:
--| its order in a database is its collation's, which the model doesn't
--| know.
interface Sql.Ranked (a: Type) = { rank: a → (Nat, Int) }

instance Sql.Ranked.nat: Sql.Ranked Nat := { rank = n => (0, n.toInt) }

instance Sql.Ranked.int: Sql.Ranked Int := { rank = n => (0, n) }

instance Sql.Ranked.bool: Sql.Ranked Bool := { rank = flag => (0, if flag then 1 else 0) }

instance Sql.Ranked.option [auto ranked: Sql.Ranked a]: Sql.Ranked (Option a) := {
  rank = match
    | Some x => ranked.rank x
    | None => (1, 0)
}

--| A part of a statement being built: text the library wrote, or the
--| place of a value.
type Sql.Piece = | Raw (text: Text) | Hole (value: Sql.Value)

--| What is sent: text whose values are the placeholders `$1`, `$2`, …, and
--| the values in that order.
type Sql.Statement = { text: Text, values: List Sql.Value }

--| The statement of some pieces: each value becomes the next numbered
--| placeholder and joins `values`. No value reaches the text.
def Sql.Statement.of (pieces: List Sql.Piece): Sql.Statement :=
  pieces.foldLeft { text = "", values = [] } (soFar piece =>
    match piece with
      | Raw text => { text = soFar.text ++ text, values = soFar.values }
      | Hole value =>
        { text = soFar.text ++ "$" ++ (soFar.values.length + 1).toText, values = soFar.values ++ [value] })

--| A table's or column's name as a statement holds it: in double quotes,
--| with any double quote inside doubled, so no name can end its own
--| quoting and be read as SQL. A quoted name keeps its capitals.
def Sql.name (name: Text): Text := "\"" ++ name.replace "\"" "\"\"" ++ "\""

--| Pieces joined by a separator.
def Sql.Piece.join (parts: List (List Sql.Piece)) (separator: Text): List Sql.Piece := match parts with
  | [] => []
  | [only] => only
  | [first, ..rest] => first ++ [Raw separator] ++ Sql.Piece.join rest separator

--| A column of a table whose rows are `row`: its name in the database, and
--| how to read it from a row and replace it in one.
type Sql.Column (row: Type) (a: Type) = {
  name: Text,
  get: row → a,
  put: row → a → row
}

--| A column with its value's type forgotten: its name, kind and whether
--| it may be null, and the value it writes for a row. A table lists its
--| columns as fields.
type Sql.Field (row: Type) = {
  name: Text,
  kind: Sql.Kind,
  nullable: Bool,
  write: row → Sql.Value
}

--| The column as a field.
def Sql.Column.field [auto stored: Sql.Stored a] (column: Sql.Column row a): Sql.Field row :=
  { name = column.name, kind = stored.kind, nullable = stored.nullable, write = stored.write ∘ column.get }

--| A condition on a row. Its truth has three values, as SQL's has: `None`
--| is "unknown", which a comparison with a null gives.
type Sql.Condition (row: Type) = {
  pieces: List Sql.Piece,
  truth: row → Option Bool
}

--| Whether a row passes: only when the condition is true. A row for which
--| it is unknown is dropped, as one for which it is false is.
def Sql.Condition.holds (condition: Sql.Condition row) (r: row): Bool := match condition.truth r with
  | Some True => True
  | _ => False

--| Whether a written value is null.
def Sql.Value.isNull: (value: Sql.Value) → Bool := matches | Null

--| The column equals `x`. Unknown when either is null: `column.is None`
--| passes no row. Ask for nulls with [`Sql.Column.isNull`].
def Sql.Column.is [auto stored: Sql.Stored a] [auto eq: DecEq a] (column: Sql.Column row a) (x: a): Sql.Condition row :=
  {
    pieces = [Raw (Sql.name column.name ++ " = "), Hole (stored.write x)],
    truth = r =>
      if (stored.write (column.get r)).isNull || (stored.write x).isNull then None else Some (column.get r == x)
  }

--| The column is null.
def Sql.Column.isNull (column: Sql.Column row (Option a)): Sql.Condition row :=
  { pieces = [Raw (Sql.name column.name ++ " is null")], truth = r => Some (column.get r).isNone }

--| The column is not null.
def Sql.Column.notNull (column: Sql.Column row (Option a)): Sql.Condition row :=
  { pieces = [Raw (Sql.name column.name ++ " is not null")], truth = r => Some (column.get r).isSome }

--| The column is `x` or more. Unknown when either is null.
def Sql.Column.atLeast [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (column: Sql.Column row a) (x: a):
    Sql.Condition row :=
  {
    pieces = [Raw (Sql.name column.name ++ " >= "), Hole (stored.write x)],
    truth = r =>
      if (stored.write (column.get r)).isNull || (stored.write x).isNull then None
      else Some (ranked.rank x ≤ ranked.rank (column.get r))
  }

--| The column is `x` or less. Unknown when either is null.
def Sql.Column.atMost [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (column: Sql.Column row a) (x: a):
    Sql.Condition row :=
  {
    pieces = [Raw (Sql.name column.name ++ " <= "), Hole (stored.write x)],
    truth = r =>
      if (stored.write (column.get r)).isNull || (stored.write x).isNull then None
      else Some (ranked.rank (column.get r) ≤ ranked.rank x)
  }

--| The opposite condition. Unknown stays unknown, so a row with a null
--| can pass neither a condition nor its opposite.
def Sql.Condition.not (condition: Sql.Condition row): Sql.Condition row :=
  { pieces = [Raw "not (", ..condition.pieces] ++ [Raw ")"], truth = r => (condition.truth r).map (known => !known) }

--| Three-valued "and": false if either is false, else unknown if either
--| is unknown.
def Sql.and3: (left: Option Bool) → (right: Option Bool) → Option Bool
  | Some False, _ => Some False
  | _, Some False => Some False
  | Some True, Some True => Some True
  | _, _ => None

--| Three-valued "or": true if either is true, else unknown if either is
--| unknown.
def Sql.or3: (left: Option Bool) → (right: Option Bool) → Option Bool
  | Some True, _ => Some True
  | _, Some True => Some True
  | Some False, Some False => Some False
  | _, _ => None

--| Both conditions.
def Sql.Condition.and (left right: Sql.Condition row): Sql.Condition row := {
  pieces = [Raw "(", ..left.pieces] ++ [Raw ") and (", ..right.pieces] ++ [Raw ")"],
  truth = r => Sql.and3 (left.truth r) (right.truth r)
}

--| Either condition.
def Sql.Condition.or (left right: Sql.Condition row): Sql.Condition row := {
  pieces = [Raw "(", ..left.pieces] ++ [Raw ") or (", ..right.pieces] ++ [Raw ")"],
  truth = r => Sql.or3 (left.truth r) (right.truth r)
}

--| Columns that no two rows may share: a primary key or a unique
--| constraint.
type Sql.Unique (row: Type) = { fields: List (Sql.Field row) }

--| The column as a key or a unique constraint by itself.
def Sql.Column.unique [auto stored: Sql.Stored a] (column: Sql.Column row a): Sql.Unique row :=
  { fields = [column.field] }

--| The names of the constraint's columns.
def Sql.Unique.columns (unique: Sql.Unique row): List Text := unique.fields.map .name

--| The values a row has in the constraint's columns.
def Sql.Unique.values (unique: Sql.Unique row) (r: row): List Sql.Value := unique.fields.map (.write r)

--| Whether two rows share the key: their values in its columns are equal
--| and none is null. Nulls are distinct, as in SQL: any number of rows
--| may have a null in a unique column.
def Sql.Unique.clash (unique: Sql.Unique row) (a b: row): Bool :=
  !((unique.values a).any .isNull) && unique.values a == unique.values b

--| Whether no two of the rows share the key.
def Sql.Unique.kept (unique: Sql.Unique row): (rows: List row) → Bool
  | [] => True
  | [first, ..rest] => !(rest.any (unique.clash first)) && unique.kept rest

--| Why a write was refused: a key or unique constraint's columns already
--| hold those values; a reference's column points at no row of its
--| target; or a row to be removed or changed is still pointed at by the
--| column of the table `by`.
type Sql.Clash =
  | Taken (table: Text) (columns: List Text)
  | Missing (table: Text) (column: Text) (target: Text)
  | StillUsed (table: Text) (by: Text) (column: Text)

--| A reference from one table's column to another's key, as its two
--| tables need it: `column` of the rows `rows` (the table named `table`)
--| holds a value of `key` in `targetRows` (the table named `target`), or
--| null.
type Sql.Link (db: Type) (from: Type) (to: Type) = {
  table: Text,
  column: Sql.Field from,
  rows: db → List from,
  target: Text,
  key: Sql.Field to,
  targetRows: db → List to
}

--| A reference as the table holding the column sees it.
type Sql.Reference (db: Type) (row: Type) = {
  column: Text,
  target: Text,
  key: Text,
  present: db → row → Bool
}

--| A reference as the table pointed at sees it.
type Sql.Referrer (db: Type) = { table: Text, column: Text, intact: db → Bool }

--| Whether the row a row points at is there: its column is null, or some
--| row of the target has that value as its key.
def Sql.Link.present (link: Sql.Link db from to) (state: db) (r: from): Bool :=
  (link.column.write r).isNull || (link.targetRows state).any (target => link.key.write target == link.column.write r)

--| The link, for the `references` of the table that holds the column.
def Sql.Link.out (link: Sql.Link db from to): Sql.Reference db from :=
  { column = link.column.name, target = link.target, key = link.key.name, present = link.present }

--| The link, for the `referredBy` of the table pointed at.
def Sql.Link.back (link: Sql.Link db from to): Sql.Referrer db :=
  { table = link.table, column = link.column.name, intact = state => (link.rows state).all (link.present state) }

--| A table of a database modelled as `db`: its name and columns, its key,
--| its other unique constraints, the references it holds and those that
--| point at it, and where its rows are in the model. `stored` says the
--| model keeps what is put.
--|
--| The model's rows are a list, but its order means nothing: no query
--| promises it ([`Sql.Query.Allows`]).
type Sql.Table (db: Type) (row: Type) = {
  name: Text,
  columns: List (Sql.Field row),
  key: Sql.Unique row,
  unique: List (Sql.Unique row),
  references: List (Sql.Reference db row),
  referredBy: List (Sql.Referrer db),
  rows: db → List row,
  put: db → List row → db,
  stored: ∀ (state: db) (new: List row) => rows (put state new) = new
}

--| The key and the unique constraints.
def Sql.Table.uniques (table: Sql.Table db row): List (Sql.Unique row) := [table.key, ..table.unique]

--| Whether no two rows of the table share its key or a unique constraint.
def Sql.Table.sound (table: Sql.Table db row) (state: db): Bool := table.uniques.all (.kept (table.rows state))

--| The model with the table's rows replaced, or the constraint that
--| refuses it. Every constraint is judged on the state the statement
--| would leave, as PostgreSQL judges at a statement's end: no two rows
--| share a key, each of the table's rows points at rows that are there,
--| and no reference to the table is left pointing at nothing. When
--| several fail, which one is reported is not promised to be the
--| database's choice.
def Sql.Table.settle (table: Sql.Table db row) (state: db) (new: List row): Result db Sql.Clash :=
  match table.uniques.find (unique => !(unique.kept new)) with
    | Some unique => Err (Taken table.name unique.columns)
    | None =>
      let after := table.put state new
      match table.references.find (reference => !(new.all (reference.present after))) with
        | Some reference => Err (Missing table.name reference.column reference.target)
        | None =>
          match table.referredBy.find (referrer => !(referrer.intact after)) with
            | Some referrer => Err (StillUsed table.name referrer.table referrer.column)
            | None => Ok after

--| A query on one table that may still be narrowed: what is sent, and the
--| rows it means on the model. `rows` is in the model's order, which the
--| database doesn't promise: what a server may answer is
--| [`Sql.Query.Allows`].
type Sql.Query (db: Type) (row: Type) = {
  table: Text,
  columns: List Text,
  conditions: List (List Sql.Piece),
  rows: db → List row
}

--| Every row of the table.
def Sql.Table.all (table: Sql.Table db row): Sql.Query db row :=
  { table = table.name, columns = table.columns.map .name, conditions = [], rows = table.rows }

--| The rows the condition is true of.
def Sql.Query.where (query: Sql.Query db row) (condition: Sql.Condition row): Sql.Query db row := { query |
  conditions = query.conditions ++ [condition.pieces],
  rows = state => (query.rows state).filter condition.holds
}

--| The answers a database may give: the query's rows in any order.
def Sql.Query.Allows (query: Sql.Query db row) (state: db) (answer: List row): Prop :=
  List.Perm answer (query.rows state)

--| One allowed answer, for tests: the rows in the model's order. A test
--| that compares it with a list leans on an order no database promises;
--| sort it first, or order the query.
def Sql.Query.run (query: Sql.Query db row) (state: db): List row := query.rows state

--| The pieces of `select … from … where …`.
def Sql.Query.pieces (query: Sql.Query db row): List Sql.Piece :=
  let head := [Raw "select ${(query.columns.map Sql.name).joinWith ", "} from ${Sql.name query.table}"]
  match query.conditions with
    | [] => head
    | [only] => head ++ [Raw " where ", ..only]
    | several => head ++ [Raw " where (", ..Sql.Piece.join several ") and ("] ++ [Raw ")"]

--| What is sent.
def Sql.Query.statement (query: Sql.Query db row): Sql.Statement := Sql.Statement.of query.pieces

--| A query whose rows are asked for in an order, and perhaps only the
--| first few. `rank` is each row's place: the ranks of its ordering
--| columns, first column first.
type Sql.Ordered (db: Type) (row: Type) = {
  query: Sql.Query db row,
  by: List Text,
  rank: row → List (Nat, Int),
  count: Option Nat
}

--| The rows in the column's ascending order, nulls last.
def Sql.Query.orderBy [auto ranked: Sql.Ranked a] (query: Sql.Query db row) (column: Sql.Column row a):
    Sql.Ordered db row :=
  { query, by = [column.name], rank = r => [ranked.rank (column.get r)], count = None }

--| Rows that the earlier columns leave tied, in this column's ascending
--| order.
def Sql.Ordered.thenBy [auto ranked: Sql.Ranked a] (ordered: Sql.Ordered db row) (column: Sql.Column row a):
    Sql.Ordered db row :=
  { ordered | by = ordered.by ++ [column.name], rank = r => ordered.rank r ++ [ranked.rank (column.get r)] }

--| At most the first `count` rows.
def Sql.Ordered.limit (ordered: Sql.Ordered db row) (count: Nat): Sql.Ordered db row := { ordered | count = Some count }

--| Whether `first` may come before `second`.
def Sql.Ordered.inOrder (ordered: Sql.Ordered db row) (first second: row): Bool :=
  Ordering.isLessEq (Ord.compare (ordered.rank first) (ordered.rank second))

--| A whole answer before any limit: the query's rows, each before the
--| next in the order. Rows tied on every ordering column may come either
--| way round.
def Sql.Ordered.AllowsWhole (ordered: Sql.Ordered db row) (state: db) (whole: List row): Prop :=
  List.Perm whole (ordered.query.rows state) ∧ List.Sorted ordered.inOrder whole

--| The answers a database may give: a whole answer, or with a limit the
--| first rows of one.
def Sql.Ordered.Allows (ordered: Sql.Ordered db row) (state: db) (answer: List row): Prop := match ordered.count with
  | None => ordered.AllowsWhole state answer
  | Some count => ∃ (whole: List row) => ordered.AllowsWhole state whole ∧ answer = whole.take count

--| The whole answer the model gives: ties in the model's order.
def Sql.Ordered.whole (ordered: Sql.Ordered db row) (state: db): List row :=
  (ordered.query.rows state).sortOn ordered.rank

--| One allowed answer, for tests. Ties come in the model's order, which
--| no database promises: order by a key as well to leave none.
def Sql.Ordered.run (ordered: Sql.Ordered db row) (state: db): List row := match ordered.count with
  | None => ordered.whole state
  | Some count => (ordered.whole state).take count

--| What is sent: the query, `order by`, and the limit as a value.
def Sql.Ordered.statement (ordered: Sql.Ordered db row): Sql.Statement :=
  let order := [Raw " order by ${(ordered.by.map Sql.name).joinWith ", "}"]
  let limit := match ordered.count with
    | None => []
    | Some count => [Raw " limit ", Hole (Whole count.toInt)]
  Sql.Statement.of (ordered.query.pieces ++ order ++ limit)

--| One or more writes that are saved together or not at all: the
--| statements sent in one transaction, and what they do to the model,
--| which is the new state or the constraint that refused them.
type Sql.Write (db: Type) = {
  statements: List Sql.Statement,
  apply: db → Result db Sql.Clash
}

--| The model after the write: the new state, or the old one unchanged
--| when it was refused.
def Sql.Write.leaves (write: Sql.Write db) (state: db): db := match write.apply state with
  | Ok after => after
  | Err _ => state

--| Both writes in one transaction: if either is refused, neither is saved.
def Sql.Write.then (first second: Sql.Write db): Sql.Write db :=
  { statements = first.statements ++ second.statements, apply = state => (first.apply state).flatMap second.apply }

--| Add a row.
def Sql.Table.insert (table: Sql.Table db row) (new: row): Sql.Write db := {
  statements = [
    Sql.Statement.of
      ([
        Raw
          "insert into ${Sql.name table.name} (${(table.columns.map (field => Sql.name field.name)).joinWith ", "}) values ("
      ]
        ++ Sql.Piece.join (table.columns.map (field => [Hole (field.write new)])) ", "
        ++ [Raw ")"])
  ],
  apply = state => table.settle state [new, ..table.rows state]
}

--| A column given a new value: written `column.to x`.
type Sql.Change (row: Type) = { name: Text, value: Sql.Value, apply: row → row }

--| The column set to `x`.
def Sql.Column.to [auto stored: Sql.Stored a] (column: Sql.Column row a) (x: a): Sql.Change row :=
  { name = column.name, value = stored.write x, apply = r => column.put r x }

--| A row with each change made, first to last.
def Sql.Change.all (changes: List (Sql.Change row)) (r: row): row :=
  changes.foldLeft r (soFar change => change.apply soFar)

--| Make the changes to every row the condition is true of.
def Sql.Table.set (table: Sql.Table db row) (changes: List (Sql.Change row)) (condition: Sql.Condition row):
    Sql.Write db :=
  {
    statements = [
      Sql.Statement.of
        ([Raw "update ${Sql.name table.name} set "]
          ++ Sql.Piece.join (changes.map (change => [Raw (Sql.name change.name ++ " = "), Hole change.value])) ", "
          ++ [Raw " where ", ..condition.pieces])
    ],
    apply = state =>
      table.settle state ((table.rows state).map (r => if condition.holds r then Sql.Change.all changes r else r))
  }

--| Replace the row that has `new`'s key by `new`. With no such row,
--| nothing changes.
def Sql.Table.change (table: Sql.Table db row) (new: row): Sql.Write db := {
  statements = [
    Sql.Statement.of
      ([Raw "update ${Sql.name table.name} set "]
        ++ Sql.Piece.join
          (table.columns.map (field => [Raw (Sql.name field.name ++ " = "), Hole (field.write new)]))
          ", "
        ++ [Raw " where "]
        ++ Sql.Piece.join
          (table.key.fields.map (field => [Raw (Sql.name field.name ++ " = "), Hole (field.write new)]))
          " and ")
  ],
  apply = state => table.settle state ((table.rows state).map (r => if table.key.clash r new then new else r))
}

--| Remove every row the condition is true of. Refused, with `StillUsed`,
--| while another table's row points at one of them.
def Sql.Table.delete (table: Sql.Table db row) (condition: Sql.Condition row): Sql.Write db := {
  statements = [Sql.Statement.of [Raw "delete from ${Sql.name table.name} where ", ..condition.pieces]],
  apply = state => table.settle state ((table.rows state).filter (r => !(condition.holds r)))
}
