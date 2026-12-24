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
- **Not modelled, so not offered:** text ordering and comparison (descending
  order came with step 2), `on delete cascade`, deferred constraints, defaults
  and generated keys, number ranges (`Nat` is written as `bigint`).

`run` answers in the model's order, so a test that compares an unordered
`run` with a list leans on an order no database promises; the docs say to
sort or to order the query. An abstract result type would close that and
is the next thing to try if tests go wrong this way.

## Left for later steps, and the room for them

- **Joins and totals.** Built: "Step 2" below. The plan was: a join is a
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

## Step 2: two tables at once, and totals (SW-7974)

**Status:** 24 December 2026. Built beside `Sql.sw`, which is unchanged:
`Sql/Join.sw`, `Sql/Totals.sw`, `Sql/JoinLaws.sw`; the eight queries, their
tests and four theorems are in `examples/accept/sql-parcels.sw`. Not
resting on D4204. The measure taken from Matt ("we don't want to have the
framework do too much") is that an ordinary service's queries read
plainly, not that SQL is covered.

### The eight queries, as written

```
-- 1. a parcel with its courier's name
parcelById id
  |> .join Couriers.table.all Depot.carriedBy.toTarget
  |> .select (Sql.shape ((tracking: Text) (courier: Text) => { tracking, courier })
    |> .of Parcels.tracking.ofLeft
    |> .of Couriers.name.ofRight)

-- 2. all parcels, with their courier if any        : (Parcel, Option Courier) as { left, right }
Parcels.table.all |> .leftJoin Couriers.table.all Depot.carriedBy.toTarget

-- 3. parcels with no event yet
Parcels.table.all |> .whereNone Events.table.all Depot.eventOf.fromTarget

-- 4. events of an owner's parcels, newest first
Events.table.all
  |> .whereAny (Parcels.table.all |> .where (Parcels.owner.is owner)) Depot.eventOf.toTarget
  |> .sortBy Events.id.descending

-- 5. how many parcels each courier carries, zero included
Couriers.table.all
  |> .leftJoin Parcels.table.all Depot.carriedBy.fromTarget
  |> .groupBy Couriers.id.ofLeft Parcels.id.ifAny.counted
  |> .sortBy Sql.byKey.ascending

-- 6. total weight per owner, over a limit
Parcels.table.all |> .groupBy Parcels.owner.cell Parcels.grams.cell.sum |> .having (Sql.atLeast grams)

-- 7. the three heaviest
Parcels.table.all |> .sortBy Parcels.grams.descending |> .thenBy Parcels.id.ascending |> .limit 3

-- 8. does this owner have any undelivered parcel
Parcels.table.all |> .where (Parcels.owner.is owner) |> .where (Parcels.delivered.is False) |> .any
```

### The design, in five choices

1. **A join's sides are whole queries, and conditions stay on their own
   side.** `left.join right on` is sent as `(left's select) as "l" join
   (right's select) as "r" on "l"."x" = "r"."y"`. Each side's `where` is
   inside its own brackets and reads its own columns, so `Sql.Condition`
   needed no qualifier and `Sql.sw` no change; a name both tables have is
   told apart by its side; a table joined to itself needs nothing more.
   PostgreSQL runs such a subquery as part of the outer query (it "pulls
   up" a plain subquery in `from`), so the brackets cost nothing; that is
   from its planner's behaviour as I know it, not measured here.
   **What this can't say:** a condition that compares the two sides
   (other than the join's own), such as "parcels heavier than their
   courier's limit". That goes to checked SQL text (D4202) or a later
   step.
2. **The condition comes from the link.** `Sql.On left right` is two
   fields, and `link.toTarget` / `link.fromTarget` give it in each
   direction, so the reference declared once for the constraints is also
   the join's condition. Any two fields can be paired by hand:
   `{ left = Parcels.grams.field, right = Parcels.grams.field }`.
3. **The answer is `Sql.Joined left right`, a record with `left` and
   `right`**, and a left join's `right` is an `Option` of the whole row.
   No numbers, and no pair of pairs: a third table is brought in by
   `whereAny` / `whereNone` on a side (query 4), which answers only that
   side's columns. **A join of three tables that answers columns of all
   three is not built.** The way there is `From.join`, whose left field
   is picked from a side; it needs sides named by more than `"l"` and
   `"r"`.
4. **Values are named by where they are**: `column.cell` on a query of
   its own table, `column.ofLeft`, `column.ofRight`, and `column.ifAny`
   for a left join's right side (an `Option`). They are what `select`,
   `sortBy`, `groupBy` and the totals take. The row type keeps them
   honest: `ofLeft` fits only a `Sql.Joined`.
5. **Three result types.** `Sql.From` (a query or a join: may be chosen
   from, totalled, grouped, sorted), `Sql.Rows` (a finished select with no
   order), `Sql.Sorted db row out` (ordered, perhaps limited, perhaps
   only some values: the order is of the whole rows, so `order by` may
   use a column the answer leaves out). Each has `statement`, `run` and
   `Allows`, as step 1's have: no order is promised before `sortBy`, and
   none among ties.

### The names

| Name | Meaning |
|---|---|
| `Sql.On`, `on.matches`, `link.toTarget`, `link.fromTarget` | How two rows go together; a null goes with nothing. |
| `query.join other on`, `query.leftJoin other on` | `Sql.From db (Sql.Joined a b)` and `… (Sql.Joined a (Option b))`. A condition on a left join's right query is part of the match: a right row that fails it is not found, and its left row comes with `None`. |
| `query.whereAny others on`, `query.whereNone others on` | `where exists` / `where not exists`; still a `Sql.Query`, so everything of step 1 follows. A row whose own column is null goes with nothing, so `whereNone` keeps it. |
| `Sql.Cell row a`; `column.cell`, `.ofLeft`, `.ofRight`, `.ifAny` | A value of a row with its SQL. |
| `Sql.shape make \|> .of cell \|> …`, `.select shape` | Chosen values, made into the author's own type by `make`. On a query, a join, or a sorted result. |
| `cell.ascending`, `cell.descending`; `column.ascending`, `column.descending` | One order. Descending is the ascending order turned round, nulls first, PostgreSQL's default for `desc`. |
| `.sortBy order`, `.thenBy order`, `.limit n` | `Sql.Sorted`. |
| `.any` | Whether there is a row: `select exists (…)`, one answer. |
| `Sql.count`, `cell.counted`, `cell.sum`, `cell.sumOrZero`, `cell.least`, `cell.greatest` | `Sql.Total row a`. `Sql.Numeric` is what can be summed: `Nat`, `Int` and an `Option` of one. |
| `.total total` | The total of all rows: one answer, always. |
| `.groupBy key total` | `Sql.Groups db k t`, rows `Sql.Group k t = { key, total }`. |
| `.having (Sql.atLeast n)`, `Sql.atMost n` | A bound on the total. |
| `Sql.byKey`, `Sql.byTotal` | A group's key and total, to sort groups by (`order by 1`, `order by 2`). |

### SQL's edges, and what the types say

- **A sum of no rows is null**, a count is 0. `cell.sum` is `Option Int`
  and `None` over no rows or only nulls; `cell.sumOrZero` is `Int` and is
  sent as `coalesce(sum(…), 0)`, so the database answers 0 as the model
  does. `least` and `greatest` are `Option Int`. `Sql.count` is `Nat`.
- **Totals pass over nulls.** `cell.counted` is `count(column)`: the rows
  whose value is not null.
- **A left join's empty group.** Over a left join, `Sql.count` counts a
  left row with no right row as one row, as `count(*)` does; "zero
  included" is `rightColumn.ifAny.counted`. The model says both, and a
  test holds them side by side.
- **A sum over `bigint` is `numeric`** in PostgreSQL (checked: `pg_typeof`
  says `numeric`). What is sent is `cast(sum(…) as bigint)`, so the answer
  is a `bigint` again and a sum past its range is the database's error,
  not a wrong number. The model's numbers have no range, as in step 1.
- **Groups are never empty** and rows with a null key are one group.
- **A null total is within no bound**: `having` drops it, as SQL does.
- **Sums are `Int`**, also of a `Nat` column: one type for every total
  kept the interface to one method. A `Nat` answer for a `Nat` column
  would be kinder.
- **Text** can be a group's key but not an order, as in step 1.

### Theorems (`Sql/JoinLaws.sw`)

`Query.joinSound` (a join's rows come from both sides and go together),
`joinFinds` (and every such pair is there); `leftJoinKeeps` (no left row
is lost), `leftJoinSound` (a `None` only when no right row goes with it);
`whereAnyMeans` (`whereAny` keeps a row exactly when the join has a row
with it on the left), `whereNoneSound`; `Link.findsOne` (with the
target's key kept and the reference present and not null, a row goes with
exactly one target row: a join along a sound reference neither loses nor
repeats it); `From.countsAddUp` (the groups' counts add up to the count
of all), `groupMeans`, `Members.keepAll`, `Members.haveKey` (grouping
puts every row in one group, with rows of its key); `Sorted.runAllowed`,
`allowedFrom`.

On the parcel service: `historyIsTheirs` (every event an owner is shown,
in any answer a database may give, is of a parcel of theirs),
`manifestHasAll`, `carriedOnce`, `countsCoverParcels`.

### Checked against PostgreSQL 18.7

The statements of 41 queries (the eight, and edge cases: no rows, nulls
as keys, in sums and under `desc`, a left join whose right side is
narrowed, a table joined to itself and asked `exists` of itself, a table
called `sub`) were prepared and executed with their values on a server
from nix, on the same rows as the model. Every answer agreed, unordered
ones as bags. The probes are not in the repo: they print with `IO`, and
turning them into a kept differential test wants the client that isn't
there yet.

### Left out, and why

- A join of three tables answering all three; a condition across the two
  sides; `distinct`; several totals in one select; grouping by two keys;
  `offset`; totals of an expression. None was needed by the eight; each
  has a place (`Sql.From`, `Sql.Total`) to go.
- `Sql.Ordered` (step 1) and `Sql.Sorted` (here) are two types for one
  idea, because `Sql.sw` was another lane's to change today. `Sql.Sorted`
  says everything `Sql.Ordered` does; folding them is a small follow-up.
- A lambda given to `Sql.shape` needs its parameters' types written
  (`(tracking: Text) (courier: Text) => …`): the compiler refuses a
  lambda where the expected type is still unknown.
- Reading a left join's right row: the database answers nulls in every
  right column, and the reader (SW-7973's side) must turn those into
  `None` by a column that is never null, the key.
