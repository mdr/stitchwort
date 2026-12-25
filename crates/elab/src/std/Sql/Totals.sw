import Sql.Piece (Raw, Hole)
import Sql.Value (Whole)
import Sql.Wrong (NoColumn, Extra)

-- Totals over a query's or a join's rows: counts, sums, the least and
-- the greatest, overall or for each value of a key, with a bound on the
-- total. docs/proposals/sql-library.md, "Step 2", is the design.

--| A type a total can be taken of: whole numbers, and an `Option` of one,
--| whose `None` is a null. `amount` is the number, or `None` for a null,
--| which every total passes over. An instance for a type of your own must
--| give the number as it is written in the column, which nothing checks.
@[audit.byWord]
interface Sql.Numeric (a: Type) = { amount: a → Option Int }

instance Sql.Numeric.nat: Sql.Numeric Nat := { amount = n => Some n.toInt }

instance Sql.Numeric.int: Sql.Numeric Int := { amount = n => Some n }

instance Sql.Numeric.safeNat: Sql.Numeric SafeNat := { amount = n => Some n.value.toInt }

instance Sql.Numeric.safeInt: Sql.Numeric SafeInt := { amount = n => Some n.value }

instance Sql.Numeric.option [auto numeric: Sql.Numeric a]: Sql.Numeric (Option a) := {
  amount = match
    | Some x => numeric.amount x
    | None => None
}

--| One value worked out from many rows, with its SQL: a count, a sum, a
--| least or a greatest. `stored` is how its cell in an answer is read
--| ([`Sql.Total.read`]), so every total has the law of a stored type:
--| what is written is read back ([`Sql.Total.readBack`]). `said` is its
--| SQL, given how the statement writes a field's column, as
--| [`Sql.Expr`]'s is.
@[audit.byWord]
type Sql.Total (row: Type) (a: Type) = {
  said: (naming: Text → Text) → Text,
  of: List row → a,
  stored: Sql.Stored a
}

--| The total's SQL in a statement on one table.
def Sql.Total.text (total: Sql.Total row a): Text := total.said Sql.name

--| How many rows: `count(*)`. Never null: no rows count 0. Over a left
--| join it counts a left row with no right row as one row; to count the
--| right rows, count one of their columns ([`Sql.Expr.counted`]).
def Sql.count: Sql.Total row Nat := { said = _ => "count(*)", of = .length, stored = Sql.Stored.the }

--| How many rows have a value here that is not null: `count(column)`.
--| Of a left join's right side (`(Sql.ifAny (.id)).counted`) it is how many
--| right rows there are, 0 for a left row with none.
def Sql.Expr.counted [auto stored: Sql.Stored a] (expr: Sql.Expr row a): Sql.Total row Nat := {
  said = naming => "count(${expr.said naming})",
  of = rows => rows.count (r => !((stored.write (expr.column.get r)).isNull)),
  stored = Sql.Stored.the
}

--| The values that are not null.
def Sql.Expr.amounts [auto numeric: Sql.Numeric a] (expr: Sql.Expr row a) (rows: List row): List Int :=
  rows.filterMap (numeric.amount ∘ expr.column.get)

--| The sum of the values that are not null, and `None` when there are
--| none: SQL's sum of no rows is null, not 0. PostgreSQL's sum of a
--| `bigint` column is a `numeric`; what is sent casts it back, so a sum
--| past `bigint`'s range is the database's error, not a wrong number.
def Sql.Expr.sum [auto numeric: Sql.Numeric a] (expr: Sql.Expr row a): Sql.Total row (Option Int) := {
  said = naming => "cast(sum(${expr.said naming}) as bigint)",
  of = rows =>
    match expr.amounts rows with
      | [] => None
      | [first, ..rest] => Some (List.sum [first, ..rest]),
  stored = Sql.Stored.the
}

--| The sum of the values that are not null, 0 when there are none: sent
--| as `coalesce(sum(…), 0)`, so the database answers 0 too. Past
--| `bigint`'s range it is the database's error, as [`Sql.Expr.sum`] is.
def Sql.Expr.sumOrZero [auto numeric: Sql.Numeric a] (expr: Sql.Expr row a): Sql.Total row Int := {
  said = naming => "cast(coalesce(sum(${expr.said naming}), 0) as bigint)",
  of = rows => List.sum (expr.amounts rows),
  stored = Sql.Stored.the
}

--| A type the least and the greatest can be taken of, and `b`, the type
--| they are answered in: whole numbers as an `Int`, a moment as an
--| `Instant`, a day as a `Date`, and an `Option` of one as the one, its
--| `None` being a null, which they pass over. Moments and days have no
--| [`Sql.Numeric`], so a sum of them isn't offered. An instance for a type
--| of your own must give the value as it is written in the column, which
--| nothing checks.
@[audit.byWord]
interface Sql.Extremal (a: Type) (b: Type) = { present: a → Option b }

instance Sql.Extremal.nat: Sql.Extremal Nat Int := { present = n => Some n.toInt }

instance Sql.Extremal.int: Sql.Extremal Int Int := { present = n => Some n }

instance Sql.Extremal.safeNat: Sql.Extremal SafeNat Int := { present = n => Some n.value.toInt }

instance Sql.Extremal.safeInt: Sql.Extremal SafeInt Int := { present = n => Some n.value }

instance Sql.Extremal.instant: Sql.Extremal Instant Instant := { present = instant => Some instant }

instance Sql.Extremal.date: Sql.Extremal Date Date := { present = date => Some date }

instance Sql.Extremal.option [auto extremal: Sql.Extremal a b]: Sql.Extremal (Option a) b :=
  { present = value => value.flatMap extremal.present }

--| The values that are not null, to take the least or the greatest of.
def Sql.Expr.presents [auto extremal: Sql.Extremal a b] (expr: Sql.Expr row a) (rows: List row): List b :=
  rows.filterMap (extremal.present ∘ expr.column.get)

--| The least value that is not null, `None` when there are none: of
--| moments and days the earliest.
def Sql.Expr.least [auto extremal: Sql.Extremal a b] [auto ordered: Ord b]
    [auto plain: Sql.Plain b] (expr: Sql.Expr row a):
    Sql.Total row (Option b) :=
  { said = naming => "min(${expr.said naming})", of = rows => (expr.presents rows).minimum, stored = Sql.Stored.the }

--| The greatest value that is not null, `None` when there are none: of
--| moments and days the latest.
def Sql.Expr.greatest [auto extremal: Sql.Extremal a b] [auto ordered: Ord b]
    [auto plain: Sql.Plain b] (expr: Sql.Expr row a):
    Sql.Total row (Option b) :=
  { said = naming => "max(${expr.said naming})", of = rows => (expr.presents rows).maximum, stored = Sql.Stored.the }

--| The texts that are not null.
def Sql.ByCodePoint.texts (by: Sql.ByCodePoint row a) (rows: List row): List Text :=
  rows.filterMap (by.worded.words ∘ by.expr.column.get)

--| The first text by code point that is not null, `None` when there are
--| none: `min` under `collate "C"` ([`Sql.ByCodePoint`]).
def Sql.ByCodePoint.least (by: Sql.ByCodePoint row a): Sql.Total row (Option Text) :=
  { said = naming => "min(${by.said naming})", of = rows => (by.texts rows).minimum, stored = Sql.Stored.the }

--| The last text by code point that is not null, `None` when there are
--| none.
def Sql.ByCodePoint.greatest (by: Sql.ByCodePoint row a): Sql.Total row (Option Text) :=
  { said = naming => "max(${by.said naming})", of = rows => (by.texts rows).maximum, stored = Sql.Stored.the }

--| The instance in scope, as a value to keep.
def Sql.Stored.the [auto stored: Sql.Stored a]: Sql.Stored a := stored

--| A total's cell in an answer, read: by its type number, whatever its
--| column is called.
def Sql.Total.read (total: Sql.Total row a) (cell: Sql.Cell): Result a Sql.Wrong :=
  Sql.Stored.cell [stored := total.stored] cell

--| The one cell of a total's answer, read. `column` is the total's SQL, to
--| name it by where it can't be read.
def Sql.Total.only (total: Sql.Total row a) (table column: Text): (cells: List Sql.Cell) → Result a Sql.Unread
  | [] => Err { table, column, wrong = NoColumn }
  | [cell] =>
    match total.read cell with
      | Ok x => Ok x
      | Err wrong => Err { table, column, wrong }
  | [_, extra, .._] => Err { table, column = extra.name, wrong = Extra }

--| The total over all the rows: one answer, always, also when there are
--| no rows.
def Sql.From.total (from: Sql.From db row) (total: Sql.Total row a): Sql.One db a := {
  pieces = Sql.selectPieces [total.said from.naming] from.source,
  value = total.of ∘ from.rows,
  read = total.only from.name (total.said from.naming)
}

--| The total over all the query's rows.
def Sql.Query.total (query: Sql.Query db row) (total: Sql.Total row a): Sql.One db a := query.asFrom.total total

--| A key with the total of the rows that have it.
type Sql.Group (k: Type) (t: Type) = { key: k, total: t }

--| The rows of one group: a key, and the rows that have it.
type Sql.Members (k: Type) (row: Type) = { key: k, members: List row }

--| The groups with one more row: put with the rows that have its key, or
--| a new group by itself when none has.
def Sql.Members.add [auto eq: DecEq k] (get: row → k) (new: row):
    (groups: List (Sql.Members k row)) → List (Sql.Members k row)
  | [] => [{ key = get new, members = [new] }]
  | [first, ..rest] =>
    if get new == first.key then [{ key = first.key, members = [new, ..first.members] }, ..rest]
    else [first, ..Sql.Members.add get new rest]

--| Rows put into groups by a key: every row is in exactly one group, with
--| the other rows that have its key ([`Sql.Members.keepAll`],
--| [`Sql.Members.haveKey`]).
def Sql.Members.of [auto eq: DecEq k] (get: row → k): (rows: List row) → List (Sql.Members k row)
  | [] => []
  | [first, ..rest] => Sql.Members.add get first (Sql.Members.of get rest)

--| A value to group by, its type forgotten: its SQL, the same as an
--| answer's column ([`Sql.Expr.answered`]), and that column's name.
type Sql.KeyColumn = { text: Text, answered: Text, name: Text }

--| The value as one to group by, given how the statement writes a field's
--| column.
def Sql.Expr.keyColumn (expr: Sql.Expr row a) (naming: Text → Text): Sql.KeyColumn :=
  { text = expr.said naming, answered = expr.answered naming, name = expr.column.name }

--| A total for each value of a key: `group by`. `bounds` holds the
--| `having` conditions on the total, `name` is for messages, and `read`
--| makes a group of the cells a database sends for one.
--|
--| An answer's columns are the key, the total, and then the `others`: the
--| second key and later ones ([`Sql.From.groupByAll`]).
@[audit.byWord]
type Sql.Groups (db: Type) (k: Type) (t: Type) = {
  name: Text,
  key: Sql.KeyColumn,
  total: Text,
  source: List Sql.Piece,
  bounds: List (List Sql.Piece),
  rows: db → List (Sql.Group k t),
  read: List Sql.Cell → Result (Sql.Group k t) Sql.Unread,
  others: List Sql.KeyColumn := []
}

--| The total of the rows with each value of `key`. A group is never
--| empty: a key that no row has is not answered, so "zero included"
--| needs the rows to be there, from a left join. Rows whose key is null
--| are one group, as in SQL.
def Sql.From.groupBy [auto eq: DecEq k] [auto stored: Sql.Stored k] (from: Sql.From db row)
    (key: Sql.Expr row k) (total: Sql.Total row t):
    Sql.Groups db k t :=
  {
    name = from.name,
    key = key.keyColumn from.naming,
    total = total.said from.naming,
    source = from.source,
    bounds = [],
    rows = state =>
      (Sql.Members.of key.column.get (from.rows state)).map (group =>
        { key = group.key, total = total.of group.members }),
    read = cells =>
      match key.column.read from.name cells with
        | Err unread => Err unread
        | Ok (value, rest) =>
          (total.only from.name (total.said from.naming) rest).map (amount => { key = value, total = amount })
  }

--| The total of the query's rows with each value of `key`. For several
--| keys, [`Sql.Query.groupByAll`].
def Sql.Query.groupBy [auto eq: DecEq k] [auto stored: Sql.Stored k] (query: Sql.Query db row)
    (key: Sql.Expr row k) (total: Sql.Total row t):
    Sql.Groups db k t :=
  query.asFrom.groupBy key total

--| Several values to group by, as one: `columns` has the SQL of each, given
--| how the statement writes a field's column, and `shape` is how the key
--| they make is read from its cells and from a row.
@[audit.byWord]
type Sql.GroupKeys (row: Type) (k: Type) = {
  columns: (naming: Text → Text) → List Sql.KeyColumn,
  shape: Sql.Shape row k
}

--| One value as the last, or the only, key.
def Sql.GroupKeys.last [auto stored: Sql.Stored k] (key: Sql.Expr row k): Sql.GroupKeys row k := {
  columns = naming => [key.keyColumn naming],
  shape = {
    fields = [key.column.field],
    read = table cells => key.column.read table cells,
    again = key.column.get,
    law = table r rest => key.column.readWritten table r rest
  }
}

--| The keys with one more before them, in a pair with theirs: before a
--| pair, it makes the key `(a, b, c)`.
def Sql.GroupKeys.after [auto stored: Sql.Stored a] (rest: Sql.GroupKeys row k) (key: Sql.Expr row a):
    Sql.GroupKeys row (a, k) :=
  {
    columns = naming => [key.keyColumn naming, ..rest.columns naming],
    shape = {
      fields = [key.column.field, ..rest.shape.fields],
      read = table cells =>
        match key.column.read table cells with
          | Err unread => Err unread
          | Ok (first, others) =>
            match rest.shape.read table others with
              | Err unread => Err unread
              | Ok (more, left) => Ok ((first, more), left),
      again = r => (key.column.get r, rest.shape.again r),
      law = table r others =>
        rewrite key.column.readWritten table r (rest.shape.fields.map (.cell r) ++ others),
            rest.shape.law table r others
    }
  }

--| One value with how it is stored, as a key before the last.
type Sql.StoredExpr (row: Type) (a: Type) = {
  expr: Sql.Expr row a,
  stored: Sql.Stored a
}

--| What may be one of several keys: a value of the row, `Sql.the (.room)`
--| or `Sql.dayOf (.starts)`. It is asked apart from [`Sql.GroupKey`] so that
--| no tuple stands before the last key: then the place of each key in the
--| answer is told by the key's type, as [`Sql.Expr.second`] needs.
interface Sql.GroupKeyPart (given: Type) (row: Type) (a: Type) = {
  key: given → Sql.StoredExpr row a
}

instance Sql.GroupKeyPart.expr [auto stored: Sql.Stored a]: Sql.GroupKeyPart (Sql.Expr row a) row a :=
  { key = expr => { expr, stored } }

--| What may be the second key and any after it: one value, or a tuple of
--| them.
interface Sql.GroupKey (given: Type) (row: Type) (k: Type) = {
  keys: given → Sql.GroupKeys row k
}

instance Sql.GroupKey.expr [auto stored: Sql.Stored k]: Sql.GroupKey (Sql.Expr row k) row k :=
  { keys = Sql.GroupKeys.last }

instance Sql.GroupKey.pair [auto first: Sql.GroupKeyPart g row a] [auto rest: Sql.GroupKey h row k]:
    Sql.GroupKey (g, h) row (a, k) :=
  {
    keys = (given, others) =>
      Sql.GroupKeys.after [stored := (first.key given).stored] (rest.keys others) (first.key given).expr
  }

--| The total of the rows with each two values of two keys, or of three or
--| more, written as a tuple. Bookings per room per day:
--|
--|   bookings.groupByAll (Sql.the (.room), Sql.dayOf (.starts)) Sql.count
--|     |> .ordered Sql.byKey.first.ascending
--|     |> .thenBy Sql.byKey.second.ascending
--|
--| A group's `key` is the pair, `(room, day)`. To order by one of the keys,
--| say which: [`Sql.Expr.first`] or [`Sql.Expr.second`] of
--| [`Sql.byKey`]; a pair by itself has no order. A text key goes by code
--| point, `Sql.byKey.first.byCodePoint.ascending`.
--|
--| With three keys, `(room, day, who)` is a pair of the room and
--| `(day, who)`, and `second` is that pair. So, by day, then by who, then
--| by room:
--|
--|   bookings.groupByAll (Sql.the (.room), Sql.dayOf (.starts), Sql.the (.who)) Sql.count
--|     |> .ordered Sql.byKey.second.first.ascending
--|     |> .thenBy Sql.byKey.second.second.byCodePoint.ascending
--|     |> .thenBy Sql.byKey.first.ascending
--|
--| As with one key, a pair no row has is not answered, and nulls go
--| together: rows are in one group when each key is equal in both, two
--| nulls being equal here. A group's total is that of all the rows with
--| its keys ([`Sql.From.bothGroupIsAll`]).
def Sql.From.groupByAll [auto eq: DecEq (a, k)] [auto stored: Sql.Stored a] [auto rest: Sql.GroupKey g row k]
    (from: Sql.From db row) (keys: (Sql.Expr row a, g)) (total: Sql.Total row t):
    Sql.Groups db (a, k) t :=
  let others := rest.keys keys.snd
  let all := others.after keys.fst
  {
    name = from.name,
    key = keys.fst.keyColumn from.naming,
    total = total.said from.naming,
    source = from.source,
    bounds = [],
    rows = state =>
      (Sql.Members.of all.shape.again (from.rows state)).map (group =>
        { key = group.key, total = total.of group.members }),
    read = match
      | [first, amount, ..later] =>
        (match all.shape.read from.name [first, ..later] with
          | Err unread => Err unread
          | Ok (value, left) => (total.only from.name (total.said from.naming) [amount, ..left]).map (amount =>
            { key = value, total = amount }))
      | _ => Err { table = from.name, column = total.said from.naming, wrong = NoColumn },
    others = others.columns from.naming
  }

--| The total of the query's rows with each two values of two keys, or of
--| more: `bookings.groupByAll (Sql.the (.room), Sql.dayOf (.starts))
--| Sql.count`. See [`Sql.From.groupByAll`].
def Sql.Query.groupByAll [auto eq: DecEq (a, k)] [auto stored: Sql.Stored a] [auto rest: Sql.GroupKey g row k]
    (query: Sql.Query db row) (keys: (Sql.Expr row a, g)) (total: Sql.Total row t):
    Sql.Groups db (a, k) t :=
  query.asFrom.groupByAll keys total

--| Only the groups whose total passes the test, the tests being those a
--| column takes ([`Sql.Test`]): `having`, as in `.having (Sql.atLeast 5)`.
--| A total that is null (a sum of nothing) passes no test. A value no
--| column can hold, a number outside `bigint` say, is not sent, since a
--| database would answer it with an error: every total that isn't null
--| passes, or none does, and what is sent says which
--| ([`Sql.Test.settled`]).
def Sql.Groups.having [auto extremal: Sql.Extremal t b] (groups: Sql.Groups db k t) (check: Sql.Test b):
    Sql.Groups db k t :=
  { groups |
    bounds = groups.bounds ++ [check.pieces groups.total],
    rows = state =>
      (groups.rows state).filter (group =>
        match extremal.present group.total with
          | None => False
          | Some amount => check.truth amount == Some True)
  }

--| What follows `from`: the source, `group by`, and `having`.
def Sql.Groups.tail (groups: Sql.Groups db k t): List Sql.Piece :=
  let keys := [groups.key, ..groups.others].map .text
  let grouped := groups.source ++ [Raw " group by ${keys.joinWith ", "}"]
  match groups.bounds with
    | [] => grouped
    | several => grouped ++ [Raw " having (", ..Sql.Piece.join several ") and ("] ++ [Raw ")"]

--| The groups as a finished select, in no order.
def Sql.Groups.listed (groups: Sql.Groups db k t): Sql.Rows db (Sql.Group k t) := {
  pieces = Sql.selectPieces [groups.key.answered, groups.total, ..groups.others.map .answered] groups.tail,
  rows = groups.rows,
  read = groups.read
}

--| The answers a database may give: the groups in any order.
def Sql.Groups.Allows (groups: Sql.Groups db k t) (state: db) (answer: List (Sql.Group k t)): Prop :=
  groups.listed.Allows state answer

--| One allowed answer, for tests: the groups in the model's order.
def Sql.Groups.run (groups: Sql.Groups db k t) (state: db): List (Sql.Group k t) := groups.rows state

--| What is sent.
def Sql.Groups.statement (groups: Sql.Groups db k t): Sql.Statement := groups.listed.statement

--| A group's key, to order groups by: `.ordered Sql.byKey.ascending`. It
--| is the field, `Sql.the (.key)`. Of several keys, one is picked:
--| `Sql.byKey.first.ascending`, `Sql.byKey.second.ascending`.
def Sql.byKey: Sql.Expr (Sql.Group k t) k := Sql.the (.key)

--| The first of a group's several keys, to order groups by:
--| `.ordered Sql.byKey.first.ascending` ([`Sql.From.groupByAll`]).
def Sql.Expr.first (expr: Sql.Expr (Sql.Group k t) (a, b)): Sql.Expr (Sql.Group k t) a :=
  let name := expr.column.name ++ ".fst"
  {
    said = naming => naming name,
    column = {
      name,
      get = group => (expr.column.get group).fst,
      put = group x => expr.column.put group (x, (expr.column.get group).snd)
    }
  }

--| The second of a group's several keys, to order groups by:
--| `.ordered Sql.byKey.second.descending`. Of three keys it is the pair of
--| the second and the third, so the second is `Sql.byKey.second.first` and
--| the third `Sql.byKey.second.second`.
def Sql.Expr.second (expr: Sql.Expr (Sql.Group k t) (a, b)): Sql.Expr (Sql.Group k t) b :=
  let name := expr.column.name ++ ".snd"
  {
    said = naming => naming name,
    column = {
      name,
      get = group => (expr.column.get group).snd,
      put = group x => expr.column.put group ((expr.column.get group).fst, x)
    }
  }

--| A group's total, to order groups by: `.ordered Sql.byTotal.descending`.
--| It is the field, `Sql.the (.total)`.
def Sql.byTotal: Sql.Expr (Sql.Group k t) t := Sql.the (.total)

--| What the keys at `name` are called as columns, `later` being how many
--| come after the first of them: `key` alone, and of three `key.fst`,
--| `key.snd.fst` and `key.snd.snd`, as [`Sql.Expr.first`] and
--| [`Sql.Expr.second`] of [`Sql.byKey`] call them.
def Sql.Groups.keyNames (name: Text) (later: Nat): List Text := match later with
  | 0 => [name]
  | Succ n => ["${name}.fst", ..Sql.Groups.keyNames "${name}.snd" n]

--| An answer's columns as the groups in order call them, each with the SQL
--| it is and the name a group's `read` knows it by: by the fields of
--| [`Sql.Group`], in the order of [`Sql.Groups.listed`].
def Sql.Groups.fields (groups: Sql.Groups db k t): List (Text, Sql.KeyColumn) :=
  let total: (Text, Sql.KeyColumn) := ("total", { text = groups.total, answered = groups.total, name = groups.total })
  match Sql.Groups.keyNames "key" groups.others.length with
    | [] => [total]
    | [first, ..later] => [(first, groups.key), total, ..later.zip groups.others]

--| The groups as a query of their own, whose columns are called what the
--| fields of [`Sql.Group`] are. In it `"total"` is the group's total, and
--| no column of the rows that were grouped can be named, which one called
--| `total` would be otherwise.
def Sql.Groups.nested (groups: Sql.Groups db k t): List Sql.Piece :=
  let columns := groups.fields.map ((name, column) => "${column.text} as ${Sql.name name}")
  [Raw "(", ..Sql.selectPieces columns groups.tail] ++ [Raw ") as \"groups\""]

--| The cells of a group under the names its `read` knows, where they have
--| the names [`Sql.Groups.nested`] gave them.
def Sql.Groups.renamed: (fields: List (Text, Sql.KeyColumn)) → (cells: List Sql.Cell) → List Sql.Cell
  | [(name, column), ..fields], [cell, ..cells] =>
    [{ cell | name = if cell.name == name then column.name else cell.name }, ..Sql.Groups.renamed fields cells]
  | _, cells => cells

--| The groups in the given order: by the key, by the total, or by what is
--| made of them, `(Sql.the (.total)).descending` or
--| `Sql.byTotal.descending`. What is sent selects from the groups as a
--| query of their own ([`Sql.Groups.nested`]).
def Sql.Groups.ordered (groups: Sql.Groups db k t) (order: Sql.Order (Sql.Group k t)):
    Sql.Ordered db (Sql.Group k t) (Sql.Group k t) :=
  {
    name = groups.name,
    columns = groups.fields.map (field => Sql.name field.fst),
    source = groups.nested,
    rows = groups.rows,
    by = [order.text],
    rank = group => [order.rank group],
    count = None,
    shown = group => group,
    read = cells => groups.read (Sql.Groups.renamed groups.fields cells)
  }

test "Sql: a count of no rows is 0, a sum of none is null, and sumOrZero says 0" :=
  let none := Sql.Example.table.all.where Sql.Example.a (Sql.atLeast 99)
  (none.total Sql.count).run Sql.Example.rows == 0
    ∧ (none.total (Sql.the Sql.Example.a).sum).run Sql.Example.rows == None
    ∧ (none.total (Sql.the Sql.Example.a).sumOrZero).run Sql.Example.rows == 0
    ∧ (none.total (Sql.the Sql.Example.a).least).run Sql.Example.rows == None
    ∧ (none.total (Sql.the Sql.Example.a).sum).statement
      == { text = "select cast(sum(\"a\") as bigint) from \"pairs\" where \"a\" >= $1", values = [Whole 99] }

test "Sql: totals pass over nulls" :=
  let all := Sql.Example.table.all
  (all.total Sql.count).run Sql.Example.rows == 5
    ∧ (all.total (Sql.the Sql.Example.b).counted).run Sql.Example.rows == 3
    ∧ (all.total (Sql.the Sql.Example.b).sum).run Sql.Example.rows == Some 11
    ∧ (all.total (Sql.the Sql.Example.b).least).run Sql.Example.rows == Some 1
    ∧ (all.total (Sql.the Sql.Example.b).greatest).run Sql.Example.rows == Some 9
    ∧ (all.where Sql.Example.b Sql.isNull |> .total (Sql.the Sql.Example.b).sum).run Sql.Example.rows == None

test "Sql: rows with a null key are one group" :=
  let groups :=
    Sql.Example.table.all.groupBy (Sql.the Sql.Example.b) (Sql.the Sql.Example.a).sum |> .ordered Sql.byKey.ascending
  groups.run Sql.Example.rows
    == [{ key = Some 1, total = Some 5 }, { key = Some 9, total = Some 4 }, { key = None, total = Some 6 }]
    ∧ groups.statement.text
      == "select \"key\", \"total\" from (select \"b\" as \"key\", cast(sum(\"a\") as bigint) as \"total\" from \"pairs\" group by \"b\") as \"groups\" order by \"key\""

test "Sql: a bound on a total, a null total being within none" :=
  let groups :=
    Sql.Example.table.all.groupBy (Sql.the Sql.Example.a) (Sql.the Sql.Example.b).sum
      |> .having (Sql.atMost 5)
      |> .ordered Sql.byKey.descending
  groups.run Sql.Example.rows == [{ key = 3, total = Some 1 }, { key = 2, total = Some 1 }]
    ∧ groups.statement
      == {
        text = "select \"key\", \"total\" from (select \"a\" as \"key\", cast(sum(\"b\") as bigint) as \"total\" from \"pairs\" group by \"a\" having (cast(sum(\"b\") as bigint) <= $1)) as \"groups\" order by \"key\" desc",
        values = [Whole 5]
      }

test "Sql: over a left join, count(*) counts the row with no right row and a counted right column doesn't" :=
  let joined := Sql.Example.table.all.leftJoin Sql.Example.table.all Sql.Example.below
  let star := joined.groupBy (Sql.ofLeft Sql.Example.a) Sql.count |> .ordered Sql.byKey.ascending
  let counted :=
    joined.groupBy (Sql.ofLeft Sql.Example.a) (Sql.ifAny Sql.Example.a).counted |> .ordered Sql.byKey.ascending
  (star.run Sql.Example.rows).map .total == [2, 1, 1, 1, 1]
    ∧ (counted.run Sql.Example.rows).map .total == [2, 0, 0, 0, 0]
    ∧ counted.statement.text
      == "select \"key\", \"total\" from (select \"l\".\"a\" as \"key\", count(\"r\".\"a\") as \"total\" from (select \"a\", \"b\" from \"pairs\") as \"l\" left join (select \"a\", \"b\" from \"pairs\") as \"r\" on \"l\".\"a\" = \"r\".\"b\" group by \"l\".\"a\") as \"groups\" order by \"key\""

test "Sql: a field of a join's row is totalled and grouped by with its side" :=
  let joined := Sql.Example.table.all.leftJoin Sql.Example.table.all Sql.Example.above
  let from :=
    "from (select \"a\", \"b\" from \"pairs\") as \"l\" left join (select \"a\", \"b\" from \"pairs\") as \"r\" on \"l\".\"b\" = \"r\".\"a\""
  let total := joined.total (Sql.the (.left.a)).sum
  let groups := joined.groupBy (Sql.the (.left.b)) (Sql.the (.left.a)).greatest
  total.run Sql.Example.rows == Some 15
    ∧ total.statement.text == "select cast(sum(\"l\".\"a\") as bigint) ${from}"
    ∧ groups.statement.text == "select \"l\".\"b\" as \"left.b\", max(\"l\".\"a\") ${from} group by \"l\".\"b\""
    ∧ groups.read [{ name = "left.b", number = 20, text = None }, { name = "max", number = 20, text = Some "5" }]
      == Ok { key = None, total = Some 5 }
    ∧ (groups.ordered Sql.byKey.ascending).statement.text
      == "select \"key\", \"total\" from (select \"l\".\"b\" as \"key\", max(\"l\".\"a\") as \"total\" ${from} group by \"l\".\"b\") as \"groups\" order by \"key\""

test "Sql: groups ordered by their total, nulls first when descending" :=
  let groups :=
    Sql.Example.table.all.groupBy (Sql.the Sql.Example.a) (Sql.the Sql.Example.b).greatest
      |> .ordered Sql.byTotal.descending
      |> .thenBy Sql.byKey.ascending
      |> .limit 3
  (groups.run Sql.Example.rows).map .key == [1, 5, 4]
    ∧ groups.statement.text
      == "select \"key\", \"total\" from (select \"a\" as \"key\", max(\"b\") as \"total\" from \"pairs\" group by \"a\") as \"groups\" order by \"total\" desc, \"key\" limit $1"

--| For this library's tests: a row whose columns are called as a group's
--| fields are.
type Sql.Example.Named = { key: Nat, total: Nat }

--| For this library's tests: a table of them.
def Sql.Example.named: Sql.Table (List Sql.Example.Named) Sql.Example.Named := {
  name = "groups",
  shape = Sql.Shape.of ((key total: Nat) => { key, total }) |> .with (.key) |> .with (.total),
  key = Sql.unique (.key),
  rows = rows => rows,
  put = state new => new,
  stored = state new => byComputing
}

test "Sql: a group's field is the group's column, where the table has a column of that name too" :=
  let rows := [{ key = 1, total = 5 }, { key = 2, total = 5 }, { key = 3, total = 9 }]
  let groups := Sql.Example.named.all.groupBy (Sql.the (.total)) Sql.count
  let sorted := groups.ordered (Sql.descending (.total)) |> .thenBy (Sql.ascending (.key))
  let nested :=
    "(select \"total\" as \"key\", count(*) as \"total\" from \"groups\" group by \"total\") as \"groups\" order by \"total\" desc, \"key\""
  let totals := sorted.select (Sql.Choice.of ((total: Nat) => total) |> .with (Sql.the (.total)))
  sorted.run rows == [{ key = 5, total = 2 }, { key = 9, total = 1 }]
    ∧ sorted.statement.text == "select \"key\", \"total\" from ${nested}"
    ∧ (groups.ordered Sql.byTotal.descending |> .thenBy Sql.byKey.ascending).statement == sorted.statement
    ∧ totals.run rows == [2, 1]
    ∧ totals.statement.text == "select \"total\" from ${nested}"
    ∧ groups.statement.text == "select \"total\", count(*) from \"groups\" group by \"total\""

test "Sql: a group in order is read by its fields' names, and what doesn't fit is said of the table's column" :=
  let groups := Sql.Example.table.all.groupBy (Sql.the Sql.Example.b) Sql.count |> .ordered Sql.byKey.ascending
  let total := { name = "total", number = 20, text = Some "2" }
  groups.read [{ name = "key", number = 20, text = Some "7" }, total] == Ok { key = Some 7, total = 2 }
    ∧ groups.read [{ name = "key", number = 25, text = Some "7" }, total]
      == Err { table = "pairs", column = "b", wrong = Sql.Wrong.Typed Sql.Kind.IntegerKind 25 }
    ∧ groups.read [{ name = "a", number = 20, text = Some "7" }, total]
      == Err { table = "pairs", column = "b", wrong = Sql.Wrong.Named "a" }

--| Six pairs in which the second key, the total and the first key each put
--| the groups in another order.
def Sql.Example.crossed: List Sql.Example.Pair := [
  { a = 1, b = Some 7 },
  { a = 1, b = Some 7 },
  { a = 2, b = Some 5 },
  { a = 3, b = None },
  { a = 3, b = None },
  { a = 3, b = None }
]

test "Sql: two keys and the total, each order by its own column" :=
  let both := Sql.Example.table.all.groupByAll (Sql.the Sql.Example.a, Sql.the Sql.Example.b) Sql.count
  let keys := (order: Sql.Order (Sql.Group (Nat, Option Nat) Nat)) =>
    ((both.ordered order).run Sql.Example.crossed).map .key
  let sent := (order: Sql.Order (Sql.Group (Nat, Option Nat) Nat)) => (both.ordered order).statement.text
  let nested :=
    "select \"key.fst\", \"total\", \"key.snd\" from (select \"a\" as \"key.fst\", count(*) as \"total\", \"b\" as \"key.snd\" from \"pairs\" group by \"a\", \"b\") as \"groups\""
  both.listed.statement.text == "select \"a\", count(*), \"b\" from \"pairs\" group by \"a\", \"b\""
    ∧ keys Sql.byTotal.descending == [(3, None), (1, Some 7), (2, Some 5)]
    ∧ keys Sql.byKey.second.ascending == [(2, Some 5), (1, Some 7), (3, None)]
    ∧ keys Sql.byKey.first.ascending == [(1, Some 7), (2, Some 5), (3, None)]
    ∧ sent Sql.byTotal.descending == "${nested} order by \"total\" desc"
    ∧ sent Sql.byKey.second.ascending == "${nested} order by \"key.snd\""
    ∧ sent Sql.byKey.first.ascending == "${nested} order by \"key.fst\""

test "Sql: nulls in either of two keys go together, and a bound is on the total" :=
  let both := Sql.Example.table.all.groupByAll (Sql.the Sql.Example.b, Sql.the Sql.Example.a) Sql.count
  let some := both.having (Sql.moreThan 1) |> .ordered Sql.byKey.second.descending
  some.run Sql.Example.crossed == [{ key = (None, 3), total = 3 }, { key = (Some 7, 1), total = 2 }]
    ∧ some.statement
      == {
        text = "select \"key.fst\", \"total\", \"key.snd\" from (select \"b\" as \"key.fst\", count(*) as \"total\", \"a\" as \"key.snd\" from \"pairs\" group by \"b\", \"a\" having (count(*) > $1)) as \"groups\" order by \"key.snd\" desc",
        values = [Whole 1]
      }
    ∧ both.run [] == []

test "Sql: a group of two keys is read as the first, its total, then the second" :=
  let both := Sql.Example.table.all.groupByAll (Sql.the Sql.Example.a, Sql.the Sql.Example.b) Sql.count
  let a := { name = "a", number = 20, text = Some "1" }
  let count := { name = "count", number = 20, text = Some "2" }
  let b := { name = "b", number = 20, text = None }
  both.read [a, count, b] == Ok { key = (1, None), total = 2 }
    ∧ both.read [a, b, count] == Err { table = "pairs", column = "b", wrong = Sql.Wrong.Named "count" }
    ∧ both.read [a, count] == Err { table = "pairs", column = "b", wrong = NoColumn }
    ∧ both.read [a] == Err { table = "pairs", column = "count(*)", wrong = NoColumn }
    ∧ both.read [a, count, b, b] == Err { table = "pairs", column = "b", wrong = Extra }

test "Sql: three keys of a join, each ordered by its own column" :=
  let joined := Sql.Example.table.all.leftJoin Sql.Example.table.all Sql.Example.below
  let three :=
    joined.groupByAll
      (Sql.ofLeft Sql.Example.a, Sql.ifAny Sql.Example.a, Sql.ofLeft Sql.Example.b)
      (Sql.ofLeft Sql.Example.a).sum
  let sorted :=
    three.ordered Sql.byKey.second.second.ascending
      |> .thenBy Sql.byKey.second.first.descending
      |> .thenBy Sql.byKey.first.ascending
  sorted.statement.text.endsWith
      "group by \"l\".\"a\", \"r\".\"a\", \"l\".\"b\") as \"groups\" order by \"key.snd.snd\", \"key.snd.fst\" desc, \"key.fst\""
    ∧ sorted.statement.text.startsWith
        "select \"key.fst\", \"total\", \"key.snd.fst\", \"key.snd.snd\" from (select \"l\".\"a\" as \"key.fst\", cast(sum(\"l\".\"a\") as bigint) as \"total\", \"r\".\"a\" as \"key.snd.fst\", \"l\".\"b\" as \"key.snd.snd\" from "
    ∧ (sorted.run [{ a = 1, b = Some 1 }, { a = 2, b = Some 1 }, { a = 3, b = None }]).map .key
      == [(2, None, Some 1), (1, Some 2, Some 1), (1, Some 1, Some 1), (3, None, None)]

test "Sql: a total's cell is read by its type, whatever its column is called" :=
  let all := Sql.Example.table.all
  (all.total Sql.count).read [{ name = "count", number = 20, text = Some "5" }] == Ok 5
    ∧ (all.total (Sql.the Sql.Example.b).sum).read [{ name = "sum", number = 20, text = None }] == Ok None
    ∧ (all.total (Sql.the Sql.Example.b).sum).read [{ name = "sum", number = 20, text = Some "11" }] == Ok (Some 11)
    ∧ (all.total (Sql.the Sql.Example.b).sum).read [{ name = "sum", number = 1700, text = Some "11" }]
      == Err {
        table = "pairs",
        column = "cast(sum(\"b\") as bigint)",
        wrong = Sql.Wrong.Typed Sql.Kind.IntegerKind 1700
      }
    ∧ all.any.read [{ name = "exists", number = 16, text = Some "t" }] == Ok True

test "Sql: a group is read as its key, then its total" :=
  let groups := Sql.Example.table.all.groupBy (Sql.the Sql.Example.b) (Sql.the Sql.Example.a).sum
  groups.read [{ name = "b", number = 20, text = None }, { name = "sum", number = 20, text = Some "6" }]
    == Ok { key = None, total = Some 6 }

--| The cell a database sends for a total whose value is `x`, under
--| whatever name it gives the column.
def Sql.Total.cell (total: Sql.Total row a) (name: Text) (x: a): Sql.Cell :=
  { name, number = total.stored.kind.number, text = (total.stored.write x).sent }

test "Sql: a bound past bigint is settled without sending it" :=
  let groups := Sql.Example.table.all.groupBy (Sql.the Sql.Example.a) (Sql.the Sql.Example.b).sum
  let past := 9223372036854775808
  (groups.having (Sql.atLeast past)).listed.statement
    == {
      text = "select \"a\", cast(sum(\"b\") as bigint) from \"pairs\" group by \"a\" having (cast(sum(\"b\") as bigint) <> cast(sum(\"b\") as bigint))",
      values = []
    }
    ∧ (groups.having (Sql.atMost past)).listed.statement
      == {
        text = "select \"a\", cast(sum(\"b\") as bigint) from \"pairs\" group by \"a\" having (cast(sum(\"b\") as bigint) = cast(sum(\"b\") as bigint))",
        values = []
      }
    ∧ ((groups.having (Sql.atMost past)).listed.run [{ a = 1, b = Some 4 }, { a = 2, b = None }]).map .key == [1]

test "Sql: groups in their text keys' order by code point, and a text total" :=
  let word: Sql.Expr Sql.Example.Pair Text :=
    { said = _ => "\"w\"", column = { name = "w", get = r => if r.a == 1 then "apple" else "Zebra", put = r x => r } }
  let groups := Sql.Example.table.all.groupBy word Sql.count
  (groups.ordered Sql.byKey.byCodePoint.ascending).statement.text
    == "select \"key\", \"total\" from (select \"w\" as \"key\", count(*) as \"total\" from \"pairs\" group by \"w\") as \"groups\" order by \"key\" collate \"C\""
    ∧ (groups.ordered Sql.byKey.byCodePoint.descending).statement.text
      == "select \"key\", \"total\" from (select \"w\" as \"key\", count(*) as \"total\" from \"pairs\" group by \"w\") as \"groups\" order by \"key\" collate \"C\" desc"
    ∧ ((groups.ordered Sql.byKey.byCodePoint.ascending).run [
          { a = 1, b = None },
          { a = 2, b = None },
          { a = 3, b = None }
        ]).map .key
      == ["Zebra", "apple"]
    ∧ (Sql.Example.table.all.total word.byCodePoint.least).statement.text
      == "select min(\"w\" collate \"C\") from \"pairs\""
    ∧ (Sql.Example.table.all.total word.byCodePoint.greatest).run [{ a = 1, b = None }, { a = 2, b = None }]
      == Some "apple"
