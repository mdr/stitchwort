import Sql.Piece (Raw)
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

--| One column of a total: its SQL, and `path`, which field of the total it
--| is: `""` for a total that is one value, `".contacts"` for the field
--| `contacts` of one that is a record ([`Sql.Totals`]).
type Sql.TotalColumn = { path: Text, said: Text }

--| What is worked out from many rows, with its SQL: a count, a sum, a least
--| or a greatest ([`Sql.Total.one`]), or a record of several
--| ([`Sql.Totals`]).
--|
--| `columns` is the SQL of each of its values, given how the statement
--| writes a field's column, as [`Sql.Expr`]'s `said` is, and `of` is what it
--| comes to on the model. `read` takes its cells from the front of a row
--| that a database sent, by their type numbers, whatever they are called,
--| and `cells` are those of a value, given what each is called. `law`: they
--| are read back as the value.
@[audit.byWord]
type Sql.Total (row: Type) (a: Type) = {
  columns: (naming: Text → Text) → List Sql.TotalColumn,
  of: List row → a,
  read: (table: Text) → (naming: Text → Text) → List Sql.Cell → Result (a, List Sql.Cell) Sql.Unread,
  cells: (called: Text → Text) → a → List Sql.Cell,
  law: ∀ (table: Text) (naming called: Text → Text) (x: a) (rest: List Sql.Cell) => read table naming
    (cells called x ++ rest)
    = Ok (x, rest)
}

--| A total that is one value: its SQL, given how the statement writes a
--| field's column, and what it is of some rows.
def Sql.Total.one [auto stored: Sql.Stored a] (said: (naming: Text → Text) → Text) (of: List row → a):
    Sql.Total row a :=
  {
    columns = naming => [{ path = "", said = said naming }],
    of,
    read = table naming cells =>
      match cells with
        | [] => Err { table, column = said naming, wrong = NoColumn }
        | [cell, ..rest] =>
          match Sql.Stored.cell [stored := stored] cell with
            | Ok x => Ok (x, rest)
            | Err wrong => Err { table, column = said naming, wrong },
    cells = called x => [{ name = called "", number = stored.kind.number, text = (stored.write x).sent }],
    law = table naming called x rest => rewrite Sql.Stored.cellBack [stored := stored] x (called "")
  }

--| Several totals being put into a record of the program's own, `t`, each
--| beside the field it is for: `f` is what they have made so far, a function
--| from the totals still to come, and in the end `t` itself, when
--| [`Sql.Totals.total`] makes one [`Sql.Total`] of them. That is taken
--| wherever a total is, so one statement answers all of them:
--|
--|   import Std (List, Nat, Option, Sql, Text)
--|
--|   @[sql]
--|   type Contact = { id: Nat, team: Nat, email: Option Text }
--|
--|   type Db = { contacts: List Contact }
--|
--|   def Contacts.table: Sql.Table Db Contact := Sql.table .contacts (key := .id)
--|
--|   type TeamTotals = { contacts: Nat, withEmail: Nat }
--|
--|   def teamTotals: Sql.Total Contact TeamTotals :=
--|     Sql.Totals.of (contacts withEmail => { contacts, withEmail })
--|       |> .with .contacts Sql.count
--|       |> .with .withEmail (Sql.the .email).counted
--|       |> .total
--|
--|   def perTeam: Sql.Ordered Db (Sql.Group Nat TeamTotals) (Sql.Group Nat TeamTotals) :=
--|     Contacts.table.all
--|       |> .groupBy (Sql.the .team) teamTotals
--|       |> .having .total.withEmail (Sql.atLeast 1)
--|       |> .ordered (Sql.descending .total.contacts)
--|
--| A group's `total` is then the record, and `group.total.withEmail` one of
--| them. None of these compiles: a total left out (the function still wants
--| a value), one of another type than its field's, and two in another order
--| in the function than below it ([`Sql.Shape.Whole`]).
@[audit.byWord]
type Sql.Totals (row: Type) (t: Type) (f: Type) = {
  columns: (naming: Text → Text) → List Sql.TotalColumn,
  value: List row → f,
  read: (table: Text) → (naming: Text → Text) → List Sql.Cell → Result (f, List Sql.Cell) Sql.Unread,
  cells: (called: Text → Text) → t → List Sql.Cell,
  again: t → f,
  law: ∀ (table: Text) (naming called: Text → Text) (x: t) (rest: List Sql.Cell) => read table naming
    (cells called x ++ rest)
    = Ok (again x, rest)
}

--| Starts a record of totals: `make` takes the totals in the order they
--| come and gives the record, `Sql.Totals.of (contacts withEmail => {
--| contacts, withEmail })`.
def Sql.Totals.of (make: f): Sql.Totals row t f := {
  columns = _ => [],
  value = _ => make,
  read = table naming cells => Ok (make, cells),
  cells = called x => [],
  again = _ => make,
  law = table naming called x rest => byComputing
}

--| One more total, for the field `of`: `|> .with .contacts Sql.count`. It may
--| be a record of several itself, whose field is then that record.
def Sql.Totals.with (totals: Sql.Totals row t (a → f)) (of: FieldOf t a) (total: Sql.Total row a): Sql.Totals row t f :=
  let path := "." ++ (Sql.column of).name
  {
    columns = naming =>
      totals.columns naming ++ (total.columns naming).map (column => { column | path = path ++ column.path }),
    value = rows => totals.value rows (total.of rows),
    read = table naming cells =>
      match totals.read table naming cells with
        | Err unread => Err unread
        | Ok (make, rest) =>
          match total.read table naming rest with
            | Err unread => Err unread
            | Ok (x, left) => Ok (make x, left),
    cells = called x => totals.cells called x ++ total.cells (inner => called (path ++ inner)) (of.get x),
    again = x => totals.again x (of.get x),
    law = table naming called x rest =>
      let own := total.cells (inner => called (path ++ inner)) (of.get x)
      rewrite List.appendAssoc (totals.cells called x) own rest,
          totals.law table naming called x (own ++ rest),
          total.law table naming (inner => called (path ++ inner)) (of.get x) rest
  }

--| The several totals as one, once every field has its own. `whole`, that
--| the record made again from its fields is the record, is found by
--| computing ([`Sql.Shape.Whole`]).
def Sql.Totals.total (totals: Sql.Totals row t t) [auto whole: Sql.Shape.Whole t totals.again]: Sql.Total row t := {
  columns = totals.columns,
  of = totals.value,
  read = totals.read,
  cells = totals.cells,
  law = table naming called x rest => rewrite totals.law table naming called x rest, whole.same x
}

--| How many rows: `count(*)`. Never null: no rows count 0. Over a left
--| join it counts a left row with no right row as one row; to count the
--| right rows, count one of their columns ([`Sql.Expr.counted`]).
def Sql.count: Sql.Total row Nat := Sql.Total.one (_ => "count(*)") .length

--| How many rows have a value here that is not null: `count(column)`.
--| Of a left join's right side (`(Sql.ifAny (.id)).counted`) it is how many
--| right rows there are, 0 for a left row with none.
def Sql.Expr.counted [auto stored: Sql.Stored a] (expr: Sql.Expr row a): Sql.Total row Nat :=
  Sql.Total.one (naming => "count(${expr.said naming})") (.count (r => !((stored.write (expr.column.get r)).isNull)))

--| The values that are not null.
def Sql.Expr.amounts [auto numeric: Sql.Numeric a] (expr: Sql.Expr row a) (rows: List row): List Int :=
  rows.filterMap (numeric.amount ∘ expr.column.get)

--| The sum of the values that are not null, and `None` when there are
--| none: SQL's sum of no rows is null, not 0. PostgreSQL's sum of a
--| `bigint` column is a `numeric`; what is sent casts it back, so a sum
--| past `bigint`'s range is the database's error, not a wrong number.
def Sql.Expr.sum [auto numeric: Sql.Numeric a] (expr: Sql.Expr row a): Sql.Total row (Option Int) :=
  Sql.Total.one (naming => "cast(sum(${expr.said naming}) as bigint)") (rows =>
    match expr.amounts rows with
      | [] => None
      | [first, ..rest] => Some (List.sum [first, ..rest]))

--| The sum of the values that are not null, 0 when there are none: sent
--| as `coalesce(sum(…), 0)`, so the database answers 0 too. Past
--| `bigint`'s range it is the database's error, as [`Sql.Expr.sum`] is.
def Sql.Expr.sumOrZero [auto numeric: Sql.Numeric a] (expr: Sql.Expr row a): Sql.Total row Int :=
  Sql.Total.one (naming => "cast(coalesce(sum(${expr.said naming}), 0) as bigint)") (rows =>
    List.sum (expr.amounts rows))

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
  { present = .flatMap extremal.present }

--| The values that are not null, to take the least or the greatest of.
def Sql.Expr.presents [auto extremal: Sql.Extremal a b] (expr: Sql.Expr row a) (rows: List row): List b :=
  rows.filterMap (extremal.present ∘ expr.column.get)

--| The least value that is not null, `None` when there are none: of
--| moments and days the earliest. Leave `ordered` to be found: the database's
--| `min` is by its own order, and `stitchwort audit` names a definition that
--| gives another.
@[audit.given]
def Sql.Expr.least [auto extremal: Sql.Extremal a b] [auto ordered: Ord b]
    [auto plain: Sql.Plain b] (expr: Sql.Expr row a):
    Sql.Total row (Option b) :=
  Sql.Total.one (naming => "min(${expr.said naming})") (rows => (expr.presents rows).minimum)

--| The greatest value that is not null, `None` when there are none: of
--| moments and days the latest. Leave `ordered` to be found, as for
--| [`Sql.Expr.least`].
@[audit.given]
def Sql.Expr.greatest [auto extremal: Sql.Extremal a b] [auto ordered: Ord b]
    [auto plain: Sql.Plain b] (expr: Sql.Expr row a):
    Sql.Total row (Option b) :=
  Sql.Total.one (naming => "max(${expr.said naming})") (rows => (expr.presents rows).maximum)

--| The texts that are not null.
def Sql.ByCodePoint.texts (by: Sql.ByCodePoint row a) (rows: List row): List Text :=
  rows.filterMap (by.worded.words ∘ by.expr.column.get)

--| The first text by code point that is not null, `None` when there are
--| none: `min` under `collate "C"` ([`Sql.ByCodePoint`]).
def Sql.ByCodePoint.least (by: Sql.ByCodePoint row a): Sql.Total row (Option Text) :=
  Sql.Total.one (naming => "min(${by.said naming})") (rows => (by.texts rows).minimum)

--| The last text by code point that is not null, `None` when there are
--| none.
def Sql.ByCodePoint.greatest (by: Sql.ByCodePoint row a): Sql.Total row (Option Text) :=
  Sql.Total.one (naming => "max(${by.said naming})") (rows => (by.texts rows).maximum)

--| The instance in scope, as a value to keep.
def Sql.Stored.the [auto stored: Sql.Stored a]: Sql.Stored a := stored

--| The cells of a total and nothing after them, read: `naming` is for
--| messages, which name a total by its SQL.
def Sql.Total.only (total: Sql.Total row a) (table: Text) (naming: Text → Text) (cells: List Sql.Cell):
    Result a Sql.Unread :=
  match total.read table naming cells with
    | Err unread => Err unread
    | Ok (x, []) => Ok x
    | Ok (_, [extra, .._]) => Err { table, column = extra.name, wrong = Extra }

--| The total over all the rows: one answer, always, also when there are
--| no rows. A record of several ([`Sql.Totals`]) is one statement too.
def Sql.From.total (from: Sql.From db row) (total: Sql.Total row a): Sql.One db a := {
  pieces = Sql.selectPieces ((total.columns from.naming).map .said) from.tail,
  value = total.of ∘ from.rows,
  read = total.only from.name from.naming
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
@[allow "fold"] -- the proofs go down the list with it
def Sql.Members.of [auto eq: DecEq k] (get: row → k): (rows: List row) → List (Sql.Members k row)
  | [] => []
  | [first, ..rest] => Sql.Members.add get first (Sql.Members.of get rest)

--| A value to group by, its type forgotten: its SQL, the same as an
--| answer's column ([`Sql.Expr.answered`]), and the name it is read by
--| ([`Sql.Expr.inAnswer`]).
type Sql.KeyColumn = { text: Text, answered: Text, name: Text }

--| The value as one to group by, given how the statement writes a field's
--| column.
def Sql.Expr.keyColumn (expr: Sql.Expr row a) (naming: Text → Text): Sql.KeyColumn :=
  { text = expr.said naming, answered = expr.answered naming, name = expr.inAnswer.name }

--| A total for each value of a key: `group by`. `bounds` holds the
--| conditions on the groups ([`Sql.Groups.having`]), `name` is for messages,
--| and `read` makes a group of the cells a database sends for one.
--|
--| An answer's columns are the `keys`, one of them unless the groups are
--| those of several ([`Sql.From.groupByAll`]), and then the `totals`, one
--| of them unless the total is a record of several ([`Sql.Totals`]).
@[audit.byWord]
type Sql.Groups (db: Type) (k: Type) (t: Type) = {
  name: Text,
  keys: List Sql.KeyColumn,
  totals: List Sql.TotalColumn,
  source: List Sql.Piece,
  bounds: List (List Sql.Piece),
  rows: db → List (Sql.Group k t),
  read: List Sql.Cell → Result (Sql.Group k t) Sql.Unread
}

--| The total of the rows with each value of `key`. A group is never
--| empty: a key that no row has is not answered, so "zero included"
--| needs the rows to be there, from a left join. Rows whose key is null
--| are one group, as in SQL. For several totals of each group at once,
--| [`Sql.Totals`]; for a row of each group, [`Sql.Query.firstOfEach`].
def Sql.From.groupBy [auto eq: DecEq k] [auto stored: Sql.Stored k] (from: Sql.From db row)
    (key: Sql.Expr row k) (total: Sql.Total row t):
    Sql.Groups db k t :=
  {
    name = from.name,
    keys = [key.keyColumn from.naming],
    totals = total.columns from.naming,
    source = from.tail,
    bounds = [],
    rows = state =>
      (Sql.Members.of key.column.get (from.rows state)).map (group =>
        { key = group.key, total = total.of group.members }),
    read = cells =>
      match key.inAnswer.read from.name cells with
        | Err unread => Err unread
        | Ok (value, rest) => (total.only from.name from.naming rest).map (amount => { key = value, total = amount })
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
    fields = [key.inAnswer.field],
    read = table cells => key.inAnswer.read table cells,
    again = key.column.get,
    law = table r rest => key.inAnswer.readWritten table r rest
  }
}

--| The keys with one more before them, in a pair with theirs: before a
--| pair, it makes the key `(a, b, c)`.
def Sql.GroupKeys.after [auto stored: Sql.Stored a] (rest: Sql.GroupKeys row k) (key: Sql.Expr row a):
    Sql.GroupKeys row (a, k) :=
  {
    columns = naming => [key.keyColumn naming, ..rest.columns naming],
    shape = {
      fields = [key.inAnswer.field, ..rest.shape.fields],
      read = table cells =>
        match key.inAnswer.read table cells with
          | Err unread => Err unread
          | Ok (first, others) =>
            match rest.shape.read table others with
              | Err unread => Err unread
              | Ok (more, left) => Ok ((first, more), left),
      again = r => (key.column.get r, rest.shape.again r),
      law = table r others =>
        rewrite key.inAnswer.readWritten table r (rest.shape.fields.map (.cell r) ++ others),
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
  let all := (rest.keys keys.snd).after keys.fst
  {
    name = from.name,
    keys = all.columns from.naming,
    totals = total.columns from.naming,
    source = from.tail,
    bounds = [],
    rows = state =>
      (Sql.Members.of all.shape.again (from.rows state)).map (group =>
        { key = group.key, total = total.of group.members }),
    read = cells =>
      match all.shape.read from.name cells with
        | Err unread => Err unread
        | Ok (value, left) => (total.only from.name from.naming left).map (amount => { key = value, total = amount })
  }

--| The total of the query's rows with each two values of two keys, or of
--| more: `bookings.groupByAll (Sql.the (.room), Sql.dayOf (.starts))
--| Sql.count`. See [`Sql.From.groupByAll`].
def Sql.Query.groupByAll [auto eq: DecEq (a, k)] [auto stored: Sql.Stored a] [auto rest: Sql.GroupKey g row k]
    (query: Sql.Query db row) (keys: (Sql.Expr row a, g)) (total: Sql.Total row t):
    Sql.Groups db (a, k) t :=
  query.asFrom.groupByAll keys total

--| Only the groups the condition is true of, a group's row being a
--| [`Sql.Group`]: for what one test of one number doesn't say.
--| `.havingThat (((Sql.atLeast 5).on .total.contacts).or ((Sql.is 0).on
--| .total.withEmail))` joins two, and a total that is a text is compared by
--| code point, `.havingThat ((Sql.byCodePoint .total.first).lessThan (Some
--| "m"))` ([`Sql.ByCodePoint`]). For one test, [`Sql.Groups.having`].
--|
--| What is sent is a `where` over the groups as a query of their own
--| ([`Sql.Groups.nested`]), which means what `having` does.
def Sql.Groups.havingThat (groups: Sql.Groups db k t) (condition: Sql.Condition (Sql.Group k t)): Sql.Groups db k t :=
  { groups |
    bounds = groups.bounds ++ [condition.said groups.naming],
    rows = state => (groups.rows state).filter condition.holds
  }

--| Only the groups with a number, a moment or a day that passes the test,
--| the tests being those a column takes ([`Sql.Test`]):
--| `.having .total (Sql.atLeast 5)`, or of a record of several totals
--| ([`Sql.Totals`]) one of them, `.having .total.contacts (Sql.atLeast 5)`.
--| A total that is null (a sum of nothing) passes no test. A value no
--| column can hold, a number outside `bigint` say, is not sent, since a
--| database would answer it with an error: every total that isn't null
--| passes, or none does, and what is sent says which
--| ([`Sql.Test.settled`]).
def Sql.Groups.having [auto extremal: Sql.Extremal a b] (groups: Sql.Groups db k t)
    (of: FieldOf (Sql.Group k t) a) (check: Sql.Test b):
    Sql.Groups db k t :=
  groups.havingThat {
    said = naming => check.pieces ((Sql.the of).said naming),
    truth = group => (extremal.present (of.get group)).flatMap check.truth
  }

--| What follows `from`: the source and `group by`.
def Sql.Groups.tail (groups: Sql.Groups db k t): List Sql.Piece :=
  groups.source ++ [Raw " group by ${(groups.keys.map .text).joinWith ", "}"]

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
--| It is the field, `Sql.the (.total)`. Of a record of several totals
--| ([`Sql.Totals`]) one is picked: `.ordered (Sql.descending
--| .total.contacts)`.
def Sql.byTotal: Sql.Expr (Sql.Group k t) t := Sql.the (.total)

--| What the keys at `name` are called as columns, `later` being how many
--| come after the first of them: `key` alone, and of three `key.fst`,
--| `key.snd.fst` and `key.snd.snd`, as [`Sql.Expr.first`] and
--| [`Sql.Expr.second`] of [`Sql.byKey`] call them.
def Sql.Groups.keyNames (name: Text) (later: Nat): List Text := match later with
  | 0 => [name]
  | Succ n => ["${name}.fst", ..Sql.Groups.keyNames "${name}.snd" n]

--| The fields of [`Sql.Group`] that an answer's columns are, `key` or
--| `key.fst` and `total` or `total.contacts`, in the order of
--| [`Sql.Groups.listed`].
def Sql.Groups.paths (groups: Sql.Groups db k t): List Text :=
  Sql.Groups.keyNames "key" (groups.keys.length - 1) ++ groups.totals.map (total => "total" ++ total.path)

--| What the columns for these fields are called: each as its field, or by
--| its place, `column 3`, where PostgreSQL would cut the field's name
--| ([`Sql.keepsName`]) and two long ones could become one. `place` is the
--| first one's, counted from 1. No field is called `column 3`.
def Sql.Groups.called: (paths: List Text) → (place: Nat) → List Text
  | [], _ => []
  | [path, ..paths], place =>
    [if Sql.keepsName path then path else "column ${place}", ..Sql.Groups.called paths (place + 1)]

--| How the groups in order write the column of a field of [`Sql.Group`],
--| given the field's name ([`Sql.Groups.called`]).
def Sql.Groups.naming (groups: Sql.Groups db k t) (path: Text): Text :=
  if Sql.keepsName path then Sql.name path
  else
    match (groups.paths.zip (Sql.Groups.called groups.paths 1)).find (.fst == path) with
      | Some (_, name) => Sql.name name
      | None => Sql.name path

--| An answer's columns as the groups in order call them
--| ([`Sql.Groups.called`]), each with the SQL it is and the name a group's
--| `read` knows it by.
def Sql.Groups.fields (groups: Sql.Groups db k t): List (Text, Sql.KeyColumn) :=
  (Sql.Groups.called groups.paths 1).zip
    (groups.keys ++ groups.totals.map (total => { text = total.said, answered = total.said, name = total.said }))

--| The groups as a query of their own, whose columns are called what the
--| fields of [`Sql.Group`] are. In it `"total"` is the group's total, and no
--| column of the rows that were grouped can be named, which one called
--| `total` would be otherwise.
def Sql.Groups.inner (groups: Sql.Groups db k t): List Sql.Piece :=
  let columns := groups.fields.map ((name, column) => "${column.text} as ${Sql.name name}")
  [Raw "(", ..Sql.selectPieces columns groups.tail] ++ [Raw ") as \"groups\""]

--| The conditions on the groups, as one condition on [`Sql.Groups.inner`],
--| or none.
def Sql.Groups.bounded (groups: Sql.Groups db k t): List (List Sql.Piece) := match groups.bounds with
  | [] => []
  | several => [[Raw "(", ..Sql.Piece.join several ") and ("] ++ [Raw ")"]]

--| The groups as a query of their own, and the conditions on them.
def Sql.Groups.nested (groups: Sql.Groups db k t): List Sql.Piece := groups.inner ++ Sql.wherePieces groups.bounded

--| The cells of a group under the names its `read` knows, where they have
--| the names [`Sql.Groups.nested`] gave them.
def Sql.Groups.renamed: (fields: List (Text, Sql.KeyColumn)) → (cells: List Sql.Cell) → List Sql.Cell
  | [(name, column), ..fields], [cell, ..cells] =>
    [{ cell | name = if cell.name == name then column.name else cell.name }, ..Sql.Groups.renamed fields cells]
  | _, cells => cells

--| The groups as a finished select, in no order: selected from the grouped
--| rows, or where there are conditions on the groups from
--| [`Sql.Groups.nested`].
def Sql.Groups.listed (groups: Sql.Groups db k t): Sql.Rows db (Sql.Group k t) := match groups.bounds with
  | [] => {
    pieces = Sql.selectPieces (groups.keys.map .answered ++ groups.totals.map .said) groups.tail,
    rows = groups.rows,
    read = groups.read
  }
  | _ => {
    pieces = Sql.selectPieces (groups.fields.map (field => Sql.name field.fst)) groups.nested,
    rows = groups.rows,
    read = cells => groups.read (Sql.Groups.renamed groups.fields cells)
  }

--| The answers a database may give: the groups in any order.
def Sql.Groups.Allows (groups: Sql.Groups db k t) (state: db) (answer: List (Sql.Group k t)): Prop :=
  List.Perm answer (groups.rows state)

--| One allowed answer, for tests: the groups in the model's order.
def Sql.Groups.run (groups: Sql.Groups db k t) (state: db): List (Sql.Group k t) := groups.rows state

--| What is sent.
def Sql.Groups.statement (groups: Sql.Groups db k t): Sql.Statement := groups.listed.statement

--| The groups in the given order: by the key, by the total, or by what is
--| made of them, `(Sql.the (.total)).descending` or
--| `Sql.byTotal.descending`. What is sent selects from the groups as a
--| query of their own ([`Sql.Groups.nested`]).
def Sql.Groups.ordered (groups: Sql.Groups db k t) (order: Sql.Order (Sql.Group k t)):
    Sql.Ordered db (Sql.Group k t) (Sql.Group k t) :=
  {
    name = groups.name,
    columns = groups.fields.map (field => Sql.name field.fst),
    tailWith = more => groups.inner ++ Sql.wherePieces (groups.bounded ++ more),
    rows = groups.rows,
    by = [order.said groups.naming],
    rank = group => [order.rank group],
    count = None,
    shown = group => group,
    read = cells => groups.read (Sql.Groups.renamed groups.fields cells),
    naming = groups.naming,
    onwards = [order.onward]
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
      |> .having .total (Sql.atMost 5)
      |> .ordered Sql.byKey.descending
  groups.run Sql.Example.rows == [{ key = 3, total = Some 1 }, { key = 2, total = Some 1 }]
    ∧ groups.statement
      == {
        text = "select \"key\", \"total\" from (select \"a\" as \"key\", cast(sum(\"b\") as bigint) as \"total\" from \"pairs\" group by \"a\") as \"groups\" where (\"total\" <= $1) order by \"key\" desc",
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
    "select \"key.fst\", \"key.snd\", \"total\" from (select \"a\" as \"key.fst\", \"b\" as \"key.snd\", count(*) as \"total\" from \"pairs\" group by \"a\", \"b\") as \"groups\""
  both.listed.statement.text == "select \"a\", \"b\", count(*) from \"pairs\" group by \"a\", \"b\""
    ∧ keys Sql.byTotal.descending == [(3, None), (1, Some 7), (2, Some 5)]
    ∧ keys Sql.byKey.second.ascending == [(2, Some 5), (1, Some 7), (3, None)]
    ∧ keys Sql.byKey.first.ascending == [(1, Some 7), (2, Some 5), (3, None)]
    ∧ sent Sql.byTotal.descending == "${nested} order by \"total\" desc"
    ∧ sent Sql.byKey.second.ascending == "${nested} order by \"key.snd\""
    ∧ sent Sql.byKey.first.ascending == "${nested} order by \"key.fst\""

test "Sql: nulls in either of two keys go together, and a bound is on the total" :=
  let both := Sql.Example.table.all.groupByAll (Sql.the Sql.Example.b, Sql.the Sql.Example.a) Sql.count
  let some := both.having .total (Sql.moreThan 1) |> .ordered Sql.byKey.second.descending
  some.run Sql.Example.crossed == [{ key = (None, 3), total = 3 }, { key = (Some 7, 1), total = 2 }]
    ∧ some.statement
      == {
        text = "select \"key.fst\", \"key.snd\", \"total\" from (select \"b\" as \"key.fst\", \"a\" as \"key.snd\", count(*) as \"total\" from \"pairs\" group by \"b\", \"a\") as \"groups\" where (\"total\" > $1) order by \"key.snd\" desc",
        values = [Whole 1]
      }
    ∧ both.run [] == []

test "Sql: a group of two keys is read as the first, the second, then its total" :=
  let both := Sql.Example.table.all.groupByAll (Sql.the Sql.Example.a, Sql.the Sql.Example.b) Sql.count
  let a := { name = "a", number = 20, text = Some "1" }
  let count := { name = "count", number = 20, text = Some "2" }
  let b := { name = "b", number = 20, text = None }
  both.read [a, b, count] == Ok { key = (1, None), total = 2 }
    ∧ both.read [a, count, b] == Err { table = "pairs", column = "b", wrong = Sql.Wrong.Named "count" }
    ∧ both.read [a, b] == Err { table = "pairs", column = "count(*)", wrong = NoColumn }
    ∧ both.read [a] == Err { table = "pairs", column = "b", wrong = NoColumn }
    ∧ both.read [a, b, count, b] == Err { table = "pairs", column = "b", wrong = Extra }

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
        "select \"key.fst\", \"key.snd.fst\", \"key.snd.snd\", \"total\" from (select \"l\".\"a\" as \"key.fst\", \"r\".\"a\" as \"key.snd.fst\", \"l\".\"b\" as \"key.snd.snd\", cast(sum(\"l\".\"a\") as bigint) as \"total\" from "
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

--| For this library's tests: three totals of one group's pairs.
type Sql.Example.Summary = { pairs: Nat, valued: Nat, most: Option Int }

--| For this library's tests: the three as one total.
def Sql.Example.summary: Sql.Total Sql.Example.Pair Sql.Example.Summary :=
  Sql.Totals.of (pairs valued most => { pairs, valued, most })
    |> .with .pairs Sql.count
    |> .with .valued (Sql.the Sql.Example.b).counted
    |> .with .most (Sql.the Sql.Example.a).greatest
    |> .total

test "Sql: several totals of each group in one record, each to bound and to order by" :=
  let groups := Sql.Example.table.all.groupBy (Sql.the Sql.Example.b) Sql.Example.summary
  let some := groups.having .total.pairs (Sql.atLeast 2) |> .ordered (Sql.descending .total.valued)
  groups.run Sql.Example.crossed
    == [
      { key = None, total = { pairs = 3, valued = 0, most = Some 3 } },
      { key = Some 5, total = { pairs = 1, valued = 1, most = Some 2 } },
      { key = Some 7, total = { pairs = 2, valued = 2, most = Some 1 } }
    ]
    ∧ groups.statement.text == "select \"b\", count(*), count(\"b\"), max(\"a\") from \"pairs\" group by \"b\""
    ∧ (some.run Sql.Example.crossed).map .key == [Some 7, None]
    ∧ some.statement
      == {
        text = "select \"key\", \"total.pairs\", \"total.valued\", \"total.most\" from (select \"b\" as \"key\", count(*) as \"total.pairs\", count(\"b\") as \"total.valued\", max(\"a\") as \"total.most\" from \"pairs\" group by \"b\") as \"groups\" where (\"total.pairs\" >= $1) order by \"total.valued\" desc",
        values = [Whole 2]
      }

--| For this library's tests: two totals whose fields are alike in the 63
--| bytes that PostgreSQL keeps of `total.` and their names.
type Sql.Example.LongTotals = {
  parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedAll: Nat,
  parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedValued: Nat
}

--| For this library's tests: the two as one total.
def Sql.Example.longTotals: Sql.Total Sql.Example.Pair Sql.Example.LongTotals :=
  Sql.Totals.of (all valued =>
    {
      parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedAll = all,
      parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedValued = valued
    })
    |> .with .parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedAll Sql.count
    |> .with .parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedValued (Sql.the Sql.Example.b).counted
    |> .total

test "Sql: totals whose names PostgreSQL would cut are called by their place, wherever they are named" :=
  let groups := Sql.Example.table.all.groupBy (Sql.the Sql.Example.b) Sql.Example.longTotals
  let bounded := groups.having .total.parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedAll (Sql.atLeast 2)
  let sorted :=
    bounded.ordered (Sql.descending .total.parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedValued)
      |> .thenBy (Sql.ascending .total.parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedAll)
  let one :=
    sorted.select
      (Sql.Choice.of ((valued: Nat) => valued)
        |> .with (Sql.the .total.parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedValued))
  let from :=
    "from (select \"b\" as \"key\", count(*) as \"column 2\", count(\"b\") as \"column 3\" from \"pairs\" group by \"b\") as \"groups\" where (\"column 2\" >= $1) order by \"column 3\" desc, \"column 2\""
  let cell := (name n: Text) => ({ name, number = 20, text = Some n }: Sql.Cell)
  let short := "total.parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYea..."
  sorted.statement == { text = "select \"key\", \"column 2\", \"column 3\" ${from}", values = [Whole 2] }
    ∧ one.statement.text == "select \"column 3\" as \"${short}\" ${from}"
    ∧ one.read [cell short "7"] == Ok 7
    ∧ sorted.read [cell "key" "5", cell "column 2" "3", cell "column 3" "1"]
      == Ok {
        key = Some 5,
        total = {
          parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedAll = 3,
          parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearCountedValued = 1
        }
      }
    ∧ one.run Sql.Example.crossed == [2, 0]

test "Sql: of many keys, the ones whose names PostgreSQL would cut are called by their place" :=
  let names := Sql.Groups.keyNames "key" 16
  names.length == 17
    ∧ (Sql.Groups.called names 1).drop 13
      == ["key${".snd".repeat 13}.fst", "key${".snd".repeat 14}.fst", "column 16", "column 17"]

test "Sql: a name PostgreSQL would cut is shortened in an answer, at a character's edge" :=
  let long := (count: Nat) => "a".repeat count
  Sql.answerName (long 63) == long 63
    ∧ Sql.answerName (long 64) == long 60 ++ "..."
    ∧ Sql.answerName (long 59 ++ "éé") == long 59 ++ "éé"
    ∧ Sql.answerName (long 59 ++ "ééé") == long 59 ++ "..."

test "Sql: several totals are read in order, and one that doesn't fit is named by its SQL" :=
  let groups := Sql.Example.table.all.groupBy (Sql.the Sql.Example.b) Sql.Example.summary
  let key: Sql.Cell := { name = "b", number = 20, text = None }
  let count := (n: Text) => ({ name = "count", number = 20, text = Some n }: Sql.Cell)
  let most: Sql.Cell := { name = "max", number = 20, text = Some "3" }
  groups.read [key, count "3", count "0", most] == Ok { key = None, total = { pairs = 3, valued = 0, most = Some 3 } }
    ∧ groups.read [key, count "3", count "0"] == Err { table = "pairs", column = "max(\"a\")", wrong = NoColumn }
    ∧ groups.read [key, count "3", count "0", most, most] == Err { table = "pairs", column = "max", wrong = Extra }
    ∧ groups.read [key, count "3", { most | number = 25 }, most]
      == Err { table = "pairs", column = "count(\"b\")", wrong = Sql.Wrong.Typed Sql.Kind.IntegerKind 25 }

test "Sql: several totals over all the rows are one answer, no rows included" :=
  let one := Sql.Example.table.all.total Sql.Example.summary
  one.run Sql.Example.crossed == { pairs = 6, valued = 3, most = Some 3 }
    ∧ one.run [] == { pairs = 0, valued = 0, most = None }
    ∧ one.statement.text == "select count(*), count(\"b\"), max(\"a\") from \"pairs\""

test "Sql: a condition of two totals, and a bound past bigint that isn't sent" :=
  let groups := Sql.Example.table.all.groupBy (Sql.the Sql.Example.b) Sql.Example.summary
  let either := groups.havingThat (((Sql.is 1).on .total.pairs).or ((Sql.is 0).on .total.valued))
  either.run Sql.Example.crossed |> .map .key == [None, Some 5]
    ∧ either.statement.text.endsWith " as \"groups\" where ((\"total.pairs\" = $1) or (\"total.valued\" = $2))"
    ∧ (groups.having .total.most (Sql.lessThan 9223372036854775808)).statement.text.endsWith
        " as \"groups\" where (\"total.most\" = \"total.most\")"

test "Sql: a bound past bigint is settled without sending it" :=
  let groups := Sql.Example.table.all.groupBy (Sql.the Sql.Example.a) (Sql.the Sql.Example.b).sum
  let past := 9223372036854775808
  let nested :=
    "select \"key\", \"total\" from (select \"a\" as \"key\", cast(sum(\"b\") as bigint) as \"total\" from \"pairs\" group by \"a\") as \"groups\""
  (groups.having .total (Sql.atLeast past)).statement
    == { text = "${nested} where (\"total\" <> \"total\")", values = [] }
    ∧ (groups.having .total (Sql.atMost past)).statement
      == { text = "${nested} where (\"total\" = \"total\")", values = [] }
    ∧ ((groups.having .total (Sql.atMost past)).run [{ a = 1, b = Some 4 }, { a = 2, b = None }]).map .key == [1]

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
