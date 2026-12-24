# The database library, step 1: `Std.Sql`, the pure part

**Status:** 24 December 2026, SW-7963. Built: `crates/elab/src/std/Sql/`
(`Sql.sw`, `Laws.sw`, `Schema.sw`) and `examples/accept/sql-parcels.sw`.
It follows [database-approaches.md](database-approaches.md) (approach 3)
and the decisions D4201 (every operation has a meaning to prove about),
D4202 (pipes; checked SQL text for what they can't say) and D4203 (a
proof may assume a transaction ran alone). No ability, no network, no
compiler change. Not resting on D4204 to D4206, which are open.

## What an author writes

```
def Parcels.owner: Sql.Column Parcel Text := { name = "owner", get = .owner, put = r x => { r | owner = x } }

def Parcels.table: Sql.Table Depot Parcel := {
  name = "parcels",
  columns = [Parcels.id.field, Parcels.tracking.field, Parcels.owner.field, …],
  key = Parcels.id.unique,
  unique = [Parcels.tracking.unique],
  references = [Depot.carriedBy.out],        -- parcels.courier → couriers.id
  referredBy = [Depot.eventOf.back],         -- events.parcel → parcels.id
  rows = .parcels,
  put = depot rows => { depot | parcels = rows },
  stored = depot rows => byComputing
}

def parcelsOf (owner: Text) (atLeast: Nat): Sql.Ordered Depot Parcel :=
  Parcels.table.all
    |> .where (Parcels.owner.is owner)
    |> .where (Parcels.grams.atLeast atLeast)
    |> .orderBy Parcels.grams
    |> .thenBy Parcels.id

def deliver (id event: Nat): Sql.Write Depot :=
  Parcels.table.set [Parcels.delivered.to True] (Parcels.id.is id)
    |> .then (Events.table.insert { id = event, parcel = id, kind = "delivered" })

theorem parcelsFit: Parcels.table.faults Schema.current = [] := byDecision
```

## The names, and what each means

| Name | Meaning |
|---|---|
| `Sql.Column row a` | A column: its name, and how to read and replace it in a row. Written by hand for now; whatever D4204 decides replaces how one is *made*, and nothing else uses its inside. |
| `Sql.Stored a`, `Sql.Ranked a` | The types a column can hold (`Text`, `Nat`, `Int`, `Bool`, and `Option` of one for a nullable column), and those the database and the model order alike (not `Text`: a database orders text by collation). |
| `Sql.Condition row` | `column.is x`, `atLeast`, `atMost`, `isNull`, `notNull`; `not`, `and`, `or`. Truth is `Option Bool`: a comparison with a null is unknown, and only "true" passes. |
| `Sql.Table db row` | A table as a value: name, columns, `key`, `unique`, `references`, `referredBy`, and where its rows are in the model `db` (the author's own record of lists). |
| `Sql.Link db from to` | One foreign key, written once; `.out` goes in the holder's `references`, `.back` in the target's `referredBy`. |
| `Sql.Query`, `Sql.Ordered` | `table.all`, `.where`; then `.orderBy`, `.thenBy`, `.limit`. Two types, so `where` after `limit` (a subquery in SQL) is a type error. `.statement` is what is sent, `.rows`/`.run` the model's answer, `.Allows state answer` every answer a database may give. |
| `Sql.Write db` | `table.insert row`, `table.change row` (by key), `table.set [column.to x] condition`, `table.delete condition`, and `first.then second` (one transaction). `.apply: db → Result db Sql.Clash`; `.leaves` is the state afterwards, unchanged if refused. `.steps` is what is sent: each a statement, and for an insert the clash that "no row came back" means. |
| `Sql.Clash` | `Taken table`, `Missing table column target`, `StillUsed table by column`. |
| `table.clashing row` | The query for the rows in the way of an insert: those sharing its key or a unique column's value. |
| `Sql.Statement` | `text` with `$1`, `$2`, … and `values` apart. Names are double-quoted with quotes doubled; a value is never put in the text. |
| `Sql.Schema`, `table.faults schema` | The database's tables as data, and the list in words of how a table value differs. |

The theorems (in `Laws.sw`): `Column.isSound`, `Condition.notSound`,
`andHolds`, `orHolds`; `Query.whereSound`, `whereNarrows`, `whereMeans`,
`runAllowed`, `allowedFrom`, `allowedLength`; `Ordered.runAllowed`,
`allowedFrom`, `allowedSorted`; `Table.insertSaved`, `setSaved`,
`changeSaved`, `deleteSaved` (what the state is afterwards, and keys
still distinct); `Table.settleTaken`, `settleMissing`, `settleUsed`,
`insertTaken` (a refusal is said only when it is so); `Write.thenSaved`,
`thenRefused`, `refusedLeaves`, `savedLeaves`; `Unique.keptApart`,
`clashOfSame`.

## How the model stays honest

- **Order.** The model keeps rows in a list, but a query's meaning is a
  relation, not that list: `query.Allows state answer` is "`answer` is the
  rows in some order". Theorems are stated for every allowed answer.
  **Why not `Bag`:** a bag needs an `Ord` on every row type and its
  lemmas are about counts; and it can't say the two things that come
  next, an ordered answer with ties and a limit over ties, which are
  neither a bag nor one list but a set of lists. The relation says all
  three in one form, and the author's proof pays one extra lemma
  (`allowedFrom`), not arithmetic on counts.
- **Ties** are not promised: `Ordered.Allows` is any arrangement that is a
  permutation and sorted, and with a limit the first rows of any such.
- **Nulls**: unknown in comparisons; distinct in unique keys; last in
  ascending order, as PostgreSQL's default.
- **Constraints** are judged on the state a statement would leave (keys,
  references out, references in), which is PostgreSQL's default timing.
  When several fail, which is reported is not promised.
- **An insert asks for its clash** (docs/reviews/serializable-rerun.md,
  rule 8): it is sent as `insert … on conflict do nothing returning` the
  key. No row back is `Taken`, by a row the transaction can see; a caught
  unique violation inside a serializable transaction can name a row it
  can't see, which no proof may rest on. So `Taken` no longer says which
  key: of the two ways offered, the value says only that the row clashed,
  *and* the read that finds out is its own query value,
  `table.clashing row`, which answers every row in the way (one insert
  can clash with several, one per constraint). The model's meaning is
  unchanged: a clash is a value and the table is as it was.
- **A pair of writes** is two statements in one transaction. An insert
  that clashes raises no error, so nothing in the database undoes the
  first statement: the runner must roll back when any step is refused
  (by an error or by no row), and send no later step. `Sql.Write` states
  this as what its runner owes; the next step's handler has to keep it.
- **A known difference.** The model judges keys at a statement's end.
  PostgreSQL checks a non-deferrable key "immediately whenever a row is
  inserted or modified" (sql-createtable, "Non-Deferred Uniqueness
  Constraints", read 24 Dec 2026), so a `set` that moves several rows'
  key values past each other may be refused there and saved in the
  model. No theorem here promises that a write succeeds, only what holds
  if it did; `change` and `set` still learn a clash from the error.
- **Not modelled, so not offered:** text ordering and comparison,
  descending order, `on delete cascade`, deferred constraints, defaults
  and generated keys, number ranges (`Nat` is written as `bigint`).

`run` answers in the model's order, so a test that compares an unordered
`run` with a list leans on an order no database promises; the docs say to
sort or to order the query. An abstract result type would close that and
is the next thing to try if tests go wrong this way.

## Left for later steps, and the room for them

- **Joins and totals.** A query's row type is a parameter, so a join is a
  `Sql.Query db (a, b)`; columns then need a side (`column.left`), which
  is where a table qualifier goes. `Allows` already speaks of bags of rows.
- **The `Sql` ability and reading rows.** `Sql.Stored` gains `read:
  Sql.Value → Option a`; a statement is already text and values. A
  serializable transaction run again on conflict (D4203) takes a
  `Sql.Write`, or a function to one.
- **Checked SQL text** (D4202) would produce the same `Sql.Query` /
  `Sql.Write` values from text, checked against the same `Sql.Schema`.
- **Constraint names.** `Sql.Clash` names tables and columns; mapping a
  server's error (a constraint's name) to one needs names in the schema.
- **The trust list.** That PostgreSQL agrees with each operation's model
  (database-approaches.md §3, P1 to P8) is to be tested against a real
  server, once per operation, when there is a client.

## What a compiler change would have helped

- A field as a value (D4204): the 11 column lines, and the one mistake
  the library can't catch (a column named `"tracking"` reading `.owner`
  of the same type). A wrong getter is caught only when a theorem or test
  mentions the column.
- A proof field with a default (`stored`), so a table needn't say it.
- `x ∈ xs` through a permutation needs `DecEq` on the row
  (`List.memPerm`), so `allowedFrom` asks for it.
