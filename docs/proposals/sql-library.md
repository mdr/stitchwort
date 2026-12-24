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
  shape = Sql.Shape.of ((id: Nat) (tracking: Text) (owner: Text) … => { id, tracking, owner, … })
    |> .with Parcels.id
    |> .with Parcels.tracking
    |> .with Parcels.owner …,
  whole = parcel => byComputing,             -- a record made from its own columns is itself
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
| `Sql.Clash` | `Taken table`, `Missing table column target`, `StillUsed table by column`, `CantHold table column`. |
| `Sql.Plain a`, `Sql.Stored a` | `Plain`: a type of a column that is never null (`Text`, `Nat`, `Int`, `Bool`), with `write`, `read`, `fits` and its two laws. `Stored`: a `Plain` type or an `Option` of one, with the law `read (write x).sent = Ok x`. |
| `Sql.Shape row f`, `Sql.Shape.of`, `.with` | How a record is made from its columns, with no blank record: a constructor function, then each column in order. |
| `Sql.Cell`, `Sql.Cell.zip` | One column of a row a database sent: name, type number, text or null. `zip` pairs a heading with a row of optional texts (the wire's rows). |
| `table.read cells`, `query.answer heading rows` | A row, or a whole answer, into records; or a `Sql.Unread` (`table`, `column`, `wrong`), whose `.words` never holds the value. |
| `Sql.Wrong` | `NoColumn`, `Named found`, `Typed expected number`, `IsNull`, `Negative`, `Unreadable`, `Extra`. |
| `Sql.Step` | A statement and how its refusal shows: `noRow` (no row back means the clash) or `atRows` (a read sent first; that many rows back mean the clash). |
| `table.blocking new`, `table.setGuards` | The reads a `change` and a `set` send before their update. |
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
`clashOfSame`. Added with reading and the guards: `Column.readWritten`
and `Table.readWritten` (reading what is written gives the record back);
`Table.insertTakenFound` (after `Taken`, `clashing` finds a row),
`Table.insertSucceeds` (nothing clashing, references present: saved),
`Table.changeTakenFound` (after `Taken`, `blocking` finds a row), with
`Unique.sharesOfClash`, `clashOfShares`, `clashFlip`, `clashVia`,
`brokenBy`, `Table.blockingOfClash`.

## Reading rows

A row arrives as, for each column, its name, its type number and a text
or null (postgres.md section 4). `table.read` takes the cells in the
table's column order, which is the order its own `select` lists them, and
checks each cell's name and type number before reading its text; so a
renamed, missing, extra or retyped column is said in its own words, with
the table and column, and the value is never in the message.

How the record is built was the choice. Three ways were weighed:

| | Lines a table costs | Mistakes caught when the file is checked |
|---|---|---|
| `Sql.Shape.of make |> .with column …` and `whole` (chosen) | one for the constructor, one a column, one for `whole` | a column missing, twice, out of order or of the wrong type (the constructor's type); a column whose `get` reads another field of the same type (`whole` fails, naming the field) |
| a `make: List Sql.Value → Option row` on the table | about the same, with positions written as list patterns | none of the above: every one is a test's to find |
| `Described`, as the JSON mark uses | none, if the mark wrote it | field order and types, by construction; but column names become field names, shapes with no column meaning (lists, unions) need refusing somewhere, and it gives no `get`/`put`, so conditions still need hand-written columns, unchecked against it |

`whole` also closes the gap the first step listed: a column named
`"tracking"` that reads `.owner` no longer checks. D4204's answer changes
only how a column is written (`.with .owner`); the shape stays.

`Option (Option a)` has no `Sql.Stored`, since `Some None` and `None`
would both be a null and the law would be false.

## Values a database can't hold

A `Text` with the character U+0000, and a `Nat` or `Int` outside
`bigint`, are refused by the library before anything is sent: `insert`,
`change` and `set` answer `CantHold table column` with no steps. The
model says the same, so the theorems are unchanged in form
(`insertSaved` holds as before; `insertSucceeds` asks that the row fits).
A value in a condition (`column.is x`) is not checked: there the server
refuses the statement, an error and not a `Sql.Clash`.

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
  model.
- **A change and a set ask first too.** An update that breaks a key
  raises an error that ends the transaction, so nothing after it can be
  trusted. `change` sends `blocking` first (other rows sharing one of the
  new row's unique values) and a row back means `Taken`;
  `changeTakenFound` says the model's `Taken` always has such a row.
  `set` sends two reads when it gives a single-column key a value: two or
  more rows to change, or a row outside the condition already holding
  the value. A `set` on part of a several-column key has no guard: its
  clash is the database's error, and no `Sql.Clash` to rest on. The
  guards for `set` are tested, not proved.
- **Not modelled, so not offered:** text ordering and comparison,
  descending order, `on delete cascade`, deferred constraints, defaults
  and generated keys, number ranges (`Nat` is written as `bigint`).

`run` answers in the model's order, so a test that compares an unordered
`run` with a list leans on an order no database promises; the docs say to
sort or to order the query. An abstract answer (asked `.are [..]`, not
compared with `==`) was tried and dropped: a failing test then says only
"evaluated to False", where a list shows both sides and the first
difference.

## Statements written as SQL text (`Sql/Written.sw`, SW-7987)

D4202's second half: what the pipes can't say is written as text and
read against the schema when the file is checked.

```
type Latest = { parcel: Nat, kind: Text }

def latestEvents: Sql.Checked Schema.current () Latest := {
  written = {
    text = "select distinct on (parcel) parcel, kind from events order by parcel, id desc",
    given = Sql.Given.none,
    shape = Sql.Shape.of ((parcel: Nat) (kind: Text) => { parcel, kind }) |> .column "parcel" .parcel |> .column "kind" .kind
  },
  fits = byDecision
}
```

`Sql.Written input row` is the text, the parameters' types (`Sql.Given`,
from `none`, `one` and `and`; the values travel apart as `$1`, `$2`) and
the answer's shape (the `Sql.Shape` a table uses; `.column name get` adds
a column of the answer). `written.faults schema` reads the text and
lists what is wrong; `Sql.Checked schema input row` is a written
statement with the proof that the list is empty, and is the only form
that gives a `statement` to send or reads an `answer`.

**What it reads.** Chosen from what the pipes and the joins lane don't
say, by what services reach for:

| Read | Why |
|---|---|
| `for update`, `for update skip locked` | the job queue: PostgreSQL's SELECT page says skipping locked rows "can be used to avoid lock contention with multiple consumers accessing a queue-like table" |
| `distinct on (…)`, `distinct` | the latest row of each group (latest event of each parcel) |
| `with name as (…)`, each seeing the earlier ones | naming a step; the only way to filter on a window function's result |
| `row_number()`, `rank()`, `dense_rank()`, `count(*)`, `min`, `max` `over (partition by … order by …)` | top n of each group, running position |
| `union`, `union all` | two sources as one list |
| joins (`join`, `left join … on`), `where` with `and`/`or`/`not`/brackets/`is null`, `group by` with `count(*)`, `min`, `max`, `order by`, `limit $n` | what the statements above are made of |

Not read, each refused with its place: any write (`update … from`, the
update with a join, included: a written write would need a meaning on
the model or it changes the state behind every theorem's back; that is
scope, below), subqueries in `from` or `where`, `having`, `offset`,
`sum` (the sum of a `bigint` is `numeric`, which the library has no
type for), every other function, arithmetic, literals of any kind
(numbers and quoted text: values are parameters), `select *`, quoted
names, comments, `;`. Facts leaned on (PostgreSQL 19 documentation, read
24 Dec 2026): `count` gives `bigint`; `min` and `max` give their
argument's type; `row_number`, `rank` and `dense_rank` give `bigint`;
"The DISTINCT ON expression(s) must match the leftmost ORDER BY
expression(s)"; the locking clauses "cannot be specified with GROUP BY"
(nor `HAVING`, `WINDOW`), and not with `UNION` or `DISTINCT`; after a
`union`, `order by` and `limit` apply to the whole; without `recursive`,
a `with` query sees only earlier ones.

**What is checked.** Every table and column is the schema's (or an
earlier `with` query's), a bare column is in one table only, two columns
compared are of one kind, each parameter is given the kind of the column
it is compared with (`limit`: a whole number), none is given unused, a
column outside `group by` isn't selected beside a total, a `union`'s
sides agree, and the answer's columns are the shape's by name, kind and
nullability. A column from the far side of a `left join` may be null; so
may `min`/`max` over no group or a window. How tests are joined
(`and`/`or`/`not`) and which way an order runs are read and not kept,
since they change no name or type.

**Messages.** The problem comes first, then the place and the statement,
with the nearest name for a misspelt one:

```
no column trackng; the nearest is tracking: at character 11, before `trackng from`, in "select id, trackng from …"
`$1` is used with parcels.owner, text, and is given boolean: at character 47, before `$1 limit $2`, in "…"
expected `select`, and found `update`: at character 0, …
```

The error is at the statement's own `fits = byDecision` line.

**A text made at run time.** `fits = byDecision` on a text with a
variable in it is refused when the file is checked (`E-AUTO-STUCK`: "only
a text written out in full can pass it"). What can't be prevented with
what we have: a program may run the same check as it runs (`if h:
written.faults schema = [] then …`) and so make a `Sql.Checked` from a
text it built. Such a text is still read whole, names only the schema's
tables and columns, is one `select`, and carries its values apart; but
which tables it reads is then decided at run time. Only a special literal
(Matt's open question) or keeping `Sql.Checked`'s constructor private
would close that.

**Cost.** 20 statements in one file added about 1.2 to 1.7 s of
processor time to its check (0.06 to 0.09 s each), measured three times
on a busy machine (load 47), where the file without them took 9.8 s.

**Meaning (a question for Matt).** A written statement has no meaning on
the model here: it is not a `Sql.Query`, has no `rows`, and no theorem
can speak of its answer. Two ways on:

- *None (as built).* `carried` can be run and read; a theorem about "the
  parcels listed" can't mention it. The pipes stay the only operations a
  proof rests on.
- *The author gives one.* Beside the text, a function on the model:

  ```
  def carriedMeans: Meant () Carried := {
    statement = carried,
    rows = _ depot => depot.parcels.map (parcel =>
      { tracking = parcel.tracking, courier = (depot.couriers.find (courier => Some courier.id == parcel.courier)).map .name })
  }

  theorem everyParcelIsListed ∀ (depot: Depot) (parcel ∈ depot.parcels) =>
      parcel.tracking ∈ (carriedMeans.rows () depot).map .tracking
  ```

  The theorem checks (tried in scratch), but it is about the author's
  function; that the SQL means it is believed, not proved. It would be
  trusted by name: each such pairing a declaration `audit` lists, as it
  lists axioms.

Recommended: none by default, and the author's meaning as a separate,
named step (`Sql.Trusted`, made only by one function, listed by
`audit`), built with the ability, when there is a run for the trust to
be about. Then a proof that rests on a written statement says so in its
audit, and one that rests on pipes alone stays clean.

## Left for later steps, and the room for them

- **Joins and totals.** A query's row type is a parameter, so a join is a
  `Sql.Query db (a, b)`; columns then need a side (`column.left`), which
  is where a table qualifier goes. `Allows` already speaks of bags of rows.
- **The `Sql` ability.** A statement is already text and values, an
  answer is read by `query.answer`, and a step says how its refusal
  shows. A
  serializable transaction run again on conflict (D4203) takes a
  `Sql.Write`, or a function to one.
- **Checked SQL text** (D4202) is `Sql.Written`, above; written writes
  and an unchecked form are not built.
- **Constraint names.** `Sql.Clash` names tables and columns; mapping a
  server's error (a constraint's name) to one needs names in the schema.
- **The trust list.** That PostgreSQL agrees with each operation's model
  (database-approaches.md §3, P1 to P8) is to be tested against a real
  server, once per operation, when there is a client.

## What a compiler change would have helped

- A field as a value (D4204): the 11 column lines. (A column reading
  the wrong field is now caught by the table's `whole`.)
- The constructor lambda's parameters need their types written
  (`(id: Nat) (name: Text) => …`): `Sql.Shape.of`'s argument is checked
  before the `.with` calls say what it is.
- A proof field with a default (`stored`), so a table needn't say it.
- `x ∈ xs` through a permutation needs `DecEq` on the row
  (`List.memPerm`), so `allowedFrom` asks for it.
