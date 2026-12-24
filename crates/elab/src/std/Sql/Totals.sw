import Sql.Piece (Raw, Hole)
import Sql.Value (Whole)

-- Totals over a query's or a join's rows: counts, sums, the least and
-- the greatest, overall or for each value of a key, with a bound on the
-- total. docs/proposals/sql-library.md, "Step 2", is the design.

--| A type a total can be taken of: whole numbers, and an `Option` of one,
--| whose `None` is a null. `amount` is the number, or `None` for a null,
--| which every total passes over.
interface Sql.Numeric (a: Type) = { amount: a → Option Int }

instance Sql.Numeric.nat: Sql.Numeric Nat := { amount = n => Some n.toInt }

instance Sql.Numeric.int: Sql.Numeric Int := { amount = n => Some n }

instance Sql.Numeric.option [auto numeric: Sql.Numeric a]: Sql.Numeric (Option a) := {
  amount = match
    | Some x => numeric.amount x
    | None => None
}

--| One value worked out from many rows, with its SQL: a count, a sum, a
--| least or a greatest.
type Sql.Total (row: Type) (a: Type) = { text: Text, of: List row → a }

--| How many rows: `count(*)`. Never null: no rows count 0. Over a left
--| join it counts a left row with no right row as one row; to count the
--| right rows, count one of their columns ([`Sql.Cell.counted`]).
def Sql.count: Sql.Total row Nat := { text = "count(*)", of = .length }

--| How many rows have a value here that is not null: `count(column)`.
--| Of a left join's right side (`column.ifAny.counted`) it is how many
--| right rows there are, 0 for a left row with none.
def Sql.Cell.counted [auto stored: Sql.Stored a] (cell: Sql.Cell row a): Sql.Total row Nat :=
  { text = "count(${cell.text})", of = rows => rows.count (r => !((stored.write (cell.get r)).isNull)) }

--| The values that are not null.
def Sql.Cell.amounts [auto numeric: Sql.Numeric a] (cell: Sql.Cell row a) (rows: List row): List Int :=
  rows.filterMap (numeric.amount ∘ cell.get)

--| The sum of the values that are not null, and `None` when there are
--| none: SQL's sum of no rows is null, not 0. PostgreSQL's sum of a
--| `bigint` column is a `numeric`; what is sent casts it back, so a sum
--| past `bigint`'s range is the database's error, not a wrong number.
def Sql.Cell.sum [auto numeric: Sql.Numeric a] (cell: Sql.Cell row a): Sql.Total row (Option Int) := {
  text = "cast(sum(${cell.text}) as bigint)",
  of = rows =>
    match cell.amounts rows with
      | [] => None
      | [first, ..rest] => Some (List.sum [first, ..rest])
}

--| The sum of the values that are not null, 0 when there are none: sent
--| as `coalesce(sum(…), 0)`, so the database answers 0 too.
def Sql.Cell.sumOrZero [auto numeric: Sql.Numeric a] (cell: Sql.Cell row a): Sql.Total row Int :=
  { text = "cast(coalesce(sum(${cell.text}), 0) as bigint)", of = rows => List.sum (cell.amounts rows) }

--| The least value that is not null, `None` when there are none.
def Sql.Cell.least [auto numeric: Sql.Numeric a] (cell: Sql.Cell row a): Sql.Total row (Option Int) :=
  { text = "min(${cell.text})", of = rows => (cell.amounts rows).minimum }

--| The greatest value that is not null, `None` when there are none.
def Sql.Cell.greatest [auto numeric: Sql.Numeric a] (cell: Sql.Cell row a): Sql.Total row (Option Int) :=
  { text = "max(${cell.text})", of = rows => (cell.amounts rows).maximum }

--| The total over all the rows: one answer, always, also when there are
--| no rows.
def Sql.From.total (from: Sql.From db row) (total: Sql.Total row a): Sql.Rows db a :=
  { pieces = Sql.selectPieces [total.text] from.source, rows = state => [total.of (from.rows state)] }

--| The total over all the query's rows.
def Sql.Query.total (query: Sql.Query db row) (total: Sql.Total row a): Sql.Rows db a := query.asFrom.total total

--| A key with the total of the rows that have it.
type Sql.Group (k: Type) (t: Type) = { key: k, total: t }

--| The different values of a list, each once.
def Sql.distinct [auto eq: DecEq a]: (values: List a) → List a
  | [] => []
  | [first, ..rest] =>
    if (Sql.distinct rest).any (value => value == first) then Sql.distinct rest else [first, ..Sql.distinct rest]

--| A total for each value of a key: `group by`. `bounds` holds the
--| `having` conditions on the total.
type Sql.Groups (db: Type) (k: Type) (t: Type) = {
  key: Text,
  total: Text,
  source: List Sql.Piece,
  bounds: List (List Sql.Piece),
  rows: db → List (Sql.Group k t)
}

--| The total of the rows with each value of `key`. A group is never
--| empty: a key that no row has is not answered, so "zero included"
--| needs the rows to be there, from a left join. Rows whose key is null
--| are one group, as in SQL.
def Sql.From.groupBy [auto eq: DecEq k] (from: Sql.From db row) (key: Sql.Cell row k) (total: Sql.Total row t):
    Sql.Groups db k t :=
  {
    key = key.text,
    total = total.text,
    source = from.source,
    bounds = [],
    rows = state =>
      (Sql.distinct ((from.rows state).map key.get)).map (value =>
        { key = value, total = total.of ((from.rows state).filter (r => key.get r == value)) })
  }

--| The total of the query's rows with each value of `key`.
def Sql.Query.groupBy [auto eq: DecEq k] (query: Sql.Query db row) (key: Sql.Cell row k) (total: Sql.Total row t):
    Sql.Groups db k t :=
  query.asFrom.groupBy key total

--| A bound on a total: `Sql.atLeast 5` or `Sql.atMost 5`.
type Sql.Bound = { sign: Text, value: Int, passes: Int → Bool }

--| The total is `value` or more.
def Sql.atLeast (value: Int): Sql.Bound := { sign = ">=", value, passes = total => value ≤ total }

--| The total is `value` or less.
def Sql.atMost (value: Int): Sql.Bound := { sign = "<=", value, passes = total => total ≤ value }

--| Only the groups whose total is within the bound: `having`. A total
--| that is null (a sum of nothing) is within no bound.
def Sql.Groups.having [auto numeric: Sql.Numeric t] (groups: Sql.Groups db k t) (bound: Sql.Bound): Sql.Groups db k t :=
  { groups |
    bounds = groups.bounds ++ [[Raw "${groups.total} ${bound.sign} ", Hole (Whole bound.value)]],
    rows = state =>
      (groups.rows state).filter (group =>
        match numeric.amount group.total with
          | None => False
          | Some amount => bound.passes amount)
  }

--| What follows `from`: the source, `group by`, and `having`.
def Sql.Groups.tail (groups: Sql.Groups db k t): List Sql.Piece :=
  let grouped := groups.source ++ [Raw " group by ${groups.key}"]
  match groups.bounds with
    | [] => grouped
    | several => grouped ++ [Raw " having (", ..Sql.Piece.join several ") and ("] ++ [Raw ")"]

--| The groups as a finished select, in no order.
def Sql.Groups.listed (groups: Sql.Groups db k t): Sql.Rows db (Sql.Group k t) :=
  { pieces = Sql.selectPieces [groups.key, groups.total] groups.tail, rows = groups.rows }

--| The answers a database may give: the groups in any order.
def Sql.Groups.Allows (groups: Sql.Groups db k t) (state: db) (answer: List (Sql.Group k t)): Prop :=
  groups.listed.Allows state answer

--| One allowed answer, for tests: the groups in the model's order.
def Sql.Groups.run (groups: Sql.Groups db k t) (state: db): List (Sql.Group k t) := groups.rows state

--| What is sent.
def Sql.Groups.statement (groups: Sql.Groups db k t): Sql.Statement := groups.listed.statement

--| A group's key, to order groups by: `.sortBy Sql.byKey.ascending`.
--| Sent as the answer's first column.
def Sql.byKey: Sql.Cell (Sql.Group k t) k := { text = "1", get = .key }

--| A group's total, to order groups by: `.sortBy Sql.byTotal.descending`.
--| Sent as the answer's second column.
def Sql.byTotal: Sql.Cell (Sql.Group k t) t := { text = "2", get = .total }

--| The groups in the given order.
def Sql.Groups.sortBy (groups: Sql.Groups db k t) (order: Sql.Order (Sql.Group k t)):
    Sql.Sorted db (Sql.Group k t) (Sql.Group k t) :=
  {
    columns = [groups.key, groups.total],
    source = groups.tail,
    rows = groups.rows,
    by = [order.text],
    rank = group => [order.rank group],
    count = None,
    read = group => group
  }
