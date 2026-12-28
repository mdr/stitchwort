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

def parcelsOf (owner: Text) (atLeast: Nat): Sql.Ordered Depot Parcel Parcel :=
  Parcels.table.all
    |> .where (Parcels.owner.is owner)
    |> .where (Parcels.grams.atLeast atLeast)
    |> .orderBy Parcels.grams.ascending
    |> .thenBy Parcels.id.ascending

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
| `Sql.Query`, `Sql.Ordered` | `table.all`, `.where`; then `.orderBy order`, `.thenBy order`, `.limit` (an order is `column.ascending` or `column.descending`; `Sql.Ordered` is in `Join.sw` since SW-7991, one type with step 2's). Two types, so `where` after `limit` (a subquery in SQL) is a type error. `.statement` is what is sent, `.rows`/`.run` the model's answer, `.Allows state answer` every answer a database may give. |
| `Sql.Write db` | `table.insert row`, `table.change row` (by key), `table.set [column.to x] condition`, `table.delete condition`, and `first.then second` (one transaction). `.apply: db → Result db Sql.Clash`; `.leaves` is the state afterwards, unchanged if refused. `.steps` is what is sent: each a statement, and for an insert the clash that "no row came back" means. |
| `Sql.Clash` | `Taken table`, `Missing table column target`, `StillUsed table by column`, `CantHold table column why`; since SW-8279 `CheckFails table check`, for a rule of one row given by `.withCheck`, which the program runs before it writes (Sql/Sql.sw, Sql/Checked.sw). |
| `Sql.Plain a`, `Sql.Stored a` | `Plain`: a type of a column that is never null (`Text`, `Nat`, `Int`, `Bool`), with `write`, `read`, `unheld` (why a database can't hold a value, if it can't) and its two laws; also `SafeNat` and `SafeInt`, whose `read` refuses a number outside their range (`OutOfRange`), and a type of the author's own, by `Sql.Plain.through` or `Sql.Stored.through`. `Stored`: a `Plain` type or an `Option` of one, with the law `read (write x).sent = Ok x`. |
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
`allowedFrom`, `allowedRows`, `allowedSorted` (in `JoinLaws.sw`); `Table.insertSaved`, `setSaved`,
`changeSaved`, `deleteSaved` (what the state is afterwards, and keys
still distinct); `Table.setIntact`, `changeIntact`, `deleteIntact`
(references to the table still find their rows, `Link.intactFinds`);
`Table.settleTaken`, `settleMissing`, `settleUsed`,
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
`change` and `set` answer `CantHold table column why` with no steps
([why](#why-a-value-cant-be-held-sqlunheld-sw-8731)). The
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
- **When a key is judged.** The model judges keys at a statement's end.
  PostgreSQL checks a non-deferrable key "immediately whenever a row is
  inserted or modified" (sql-createtable, "Non-Deferred Uniqueness
  Constraints", read 24 Dec 2026). No `set` tells the two apart: it gives
  every row it changes the same values, so a row that meets one still to
  be changed clashes with it at the end too.
- **A change and a set ask first too.** An update that breaks a key
  raises an error that ends the transaction, so nothing after it can be
  trusted. `change` sends `blocking` first (other rows sharing one of the
  new row's unique values) and a row back means `Taken`;
  `changeTakenFound` says the model's `Taken` always has such a row.
  `set` sends two reads when it gives a column of a key a value: whether
  two of the rows to change would be the same in the key's columns
  (two or more rows to change, or, when it gives only some of the
  columns, two that agree in the others), and whether a row outside the
  condition already holds what one of them would. The guards for `set`
  are tested, not proved.
- **Not modelled, so not offered:** text ordering and comparison (descending
  order came with step 2), `on delete cascade`, deferred constraints, defaults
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
  written = Sql.written
    "select distinct on (parcel) parcel, kind from events order by parcel, id desc"
    (Sql.Shape.of ((parcel: Nat) (kind: Text) => { parcel, kind }) |> .column "parcel" .parcel |> .column "kind" .kind),
  fits = byDecision
}
```

`Sql.Written input row` is the text, the parameters' types (`Sql.Given`,
found from `input` by `Sql.written`: `()`, a value, or pairs of them; the
values travel apart as `$1`, `$2`) and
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

The error is at the statement's own `fits = byDecision` line, and its
note lists the faults one to a line, each in full (`E-AUTO-FALSE`: the
first twelve, up to 1,000 characters each, and a count of the rest).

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

## Migrations (`Sql/Migrate.sw`, SW-8001)

D4206, provisionally (the coordinator's call, not yet Matt's): numbered
SQL files are the truth; a command runs them on an empty database and
writes what it finds as a small Stitchwort file; the compiler compares
that file with the tables' types. Shown at work, against PostgreSQL 18.7,
in `docs/reviews/sql-migrations/` (`run.sh`, `output.txt`).

**The command** is a Stitchwort program of five lines
(`parcels/migrate.sw`) around `Sql.Migrate.command`; nothing in the
`stitchwort` CLI changed. It is a file outside the project's sources, so
it still runs when the tables no longer fit the schema, which is when it
is needed.

```
stitchwort run migrate.sw -- schema 127.0.0.1 PORT USER migrations src/Post/Schema.sw Post
stitchwort run migrate.sw -- apply  127.0.0.1 PORT USER DATABASE migrations
```

**`schema`** makes a database named from the clock on the server, runs
every migration on it (through the same runner as `apply`), reads the
catalogue of the schema `public`, drops the database and writes the file.
Tables are in the order of their names, columns in the database's order,
constraints by their columns; a list is laid out as the formatter would
(on a line if it fits in 120 characters, else an item a line), so the
file is already formatted, two runs give the same bytes, and renaming a
column changed two lines (the header and the column). What the schema
type can't say is written at the top of the file as comments and printed:
a view or a foreign table, a partitioned table (in the data as a plain
one, its partitions not), a table that inherits from another (in the
data as one of its own), a column of a type with no kind or that the
database generates (left out of the data, SW-8343), a narrower type read as a wider (`integer`,
`varchar(40)`), a reference over several columns, `on delete` or `on
update` that does more than refuse (the model refuses there), a
deferrable or exclusion constraint, a unique index that is partial, over
an expression, `nulls not distinct` or invalid, a trigger. A check's text
is kept in the data (`checks`, new in `Sql.Schema.Table`), for a reader;
nothing compares it.

**The comparison** is the existing `table.faults Schema.current = []`,
by `byDecision`. A renamed column is now one message naming both:

```
parcels.owner is not in the schema, and the schema's parcels.sender is not among the table's columns: was owner renamed to sender?
```

(`parcels/rename-error.txt` is the whole error; the fix is the three
places in `Tables.sw` that said `owner`.)

**`apply`**, on a live database:

- *What has run* is recorded in `stitchwort_migrations` (number, file,
  hash, time). The hash is SHA-256 of the file's text in hex,
  `Crypto.sha256Hex` (SW-8007). Until std could hash, the database
  computed it (`encode(sha256(convert_to($1, 'UTF8')), 'hex')`), which
  gives the same text, so records made then still match.
- *Refused, with nothing run:* a recorded file whose text has changed, or
  that is gone or renamed; a new file numbered before one that has run;
  two files with one number; a file that opens or ends a transaction
  itself; an empty file.
- *One runner at a time:* `pg_try_advisory_lock` on a fixed number at the
  start, `pg_advisory_unlock` at the end. A second runner is told and
  stops; it doesn't wait. The lock is the session's: "Once acquired at
  session level, an advisory lock is held until explicitly released or
  the session ends" (PostgreSQL 19 manual, 13.3.5 Advisory Locks), so a
  runner that dies lets go.
- *A file is one transaction, with its record.* A file is split into
  statements (the client sends one statement a message: "The query string
  contained in a Parse message cannot include more than one SQL
  statement", 54.2.3) and they are sent in one write with the record's
  insert last and one Sync: "an implicit transaction block is started and
  each Sync ordinarily causes an implicit COMMIT" (54.2.4, Pipelining).
  A file that fails part way leaves nothing and is not recorded (tried:
  `cases/fails`).
- *`create index concurrently`:* "a regular CREATE INDEX command can be
  performed within a transaction block, but CREATE INDEX CONCURRENTLY
  cannot" (CREATE INDEX, Building Indexes Concurrently); in a pipeline
  such a command "will fail unless it is the first command after a Sync"
  (54.2.4). So it must be the only statement of its file, which is
  refused otherwise before anything runs; it is sent alone, and recorded
  by a second write. If it fails, PostgreSQL may "leave behind an
  'invalid' index" and "the recommended recovery method in such cases is
  to drop the index and try again"; the runner's message says so, and
  the schema command reports an invalid unique index. If the record's
  write fails after the statement succeeded, the message says to record
  it by hand. The same rule covers `drop index concurrently`, `reindex …
  concurrently`, `vacuum`, and making or dropping a database (the last
  two stated on their pages: "cannot be executed inside a transaction
  block").

**Not done, or not known.** That DDL is rolled back with its transaction
is tried here (`cases/fails`) and is PostgreSQL's known behaviour, but I
found no sentence for it in the manual pages read, only a wiki page. Only
the schema `public` is read. A name with a comma in it would be misread
in a constraint's column list. `E'…'` texts with backslash-escaped quotes
are not understood by the statement splitter.

## The check at start (`Sql/Verify.sw`, SW-8008)

Item 3 of the ability's trust list (sql-ability.md, "What is trusted":
the live tables are `Schema.current`) is checked, not trusted:
`Sql.verify connection schema migrations` reads the catalogue and
answers a `Sql.Verify.Report { stops, notes }`. The handler calls it on
connecting and listens only when `stops` is empty.

**The rule.** A difference stops the service when a statement the
library sends could be answered otherwise than the model built from the
schema says; a difference no statement of the library can meet gets a
note. So:

| Difference | Why | |
|---|---|---|
| A schema table or column missing; the table is a view or a foreign table | the statement fails, or isn't looked into | stop |
| The table is partitioned (SW-8342): compared as a plain one, so a key wider than the schema's stops | PostgreSQL makes the key hold the columns it is split by | as for a plain one |
| One partition alone has a unique index, a constraint, a trigger or a column that is never null; the schema has a table and its partition | the model saves rows the partition refuses, or keeps the two apart | stop |
| No default partition; one partition alone has a check | a write that no partition takes, or the check refuses, fails aloud | note |
| Another kind; a type with no kind; a narrower type (`integer`, `varchar(20)`) | a value the model holds is refused or can't be read | stop |
| May be null on one side only | a null can't be read, or a null the model saves is refused | stop |
| Never null in the schema, by a `not null` that is `not valid` in the database (SW-8369) | a null in a row from before it can't be read | stop |
| A schema column generated by the database | the library's writes give every column | stop |
| Key, unique constraint or reference on one side only | the model and the database refuse different writes | stop |
| A generated column in the key, the same on both sides (SW-8369) | no table value fits it, so the library sends the table nothing | note |
| A reference of the schema's that is `not enforced`, or `not valid` (SW-8357) | a row may point at nothing, which no state of the model has | stop |
| An extra column that must be given and has no default | every insert is refused | stop |
| On a schema table: trigger, rule, row security, a reference that cascades or sets null, a deferrable or exclusion constraint, a reference over several columns, a unique index that is partial, over an expression, `nulls not distinct` or invalid | rows change or hide, or a write is refused, where the model doesn't | stop |
| A table that inherits from a schema table, in the schema or not (SW-8277); a partition is not one | a read of the parent gives the child's rows too, and no key holds across the two | stop |
| A reference from a table the schema doesn't have; an extra column that is generated, or of a domain that may refuse what an insert gives it (SW-8277) | a write or a delete it refuses fails aloud | note |
| A migration of the program's not run (named by file); a recorded file changed or gone (the database is ahead) | the schema is not the one the program was checked against | stop |
| An extra table, view or other relation | the library never names it | note |
| An extra column that may be null or has a default | every statement names its columns | note |
| A reference the schema doesn't have, or a check, that is `not enforced`; a check that is `not valid` (SW-8357) | the first two refuse nothing; the third fails aloud, for a change of an old row too | note |
| A check on one side only; a check no table declares with `.withCheck`, or one declared that the database has none of by its name (SW-8279) | a write that an undeclared check refuses fails aloud; a declared rule the program keeps itself | note |
| An index that is not unique | changes no answer | not read |

Nothing is wider than a kind (`bigint`, `text`, `boolean` are the widest
types each kind reads), so "a wider type" has no case yet; a narrower
one stops, because the model's bounds (`CantHold`) are the kind's.

A stop the author accepts is passed only by naming it word for word:
`report.allowing ["parcels: the trigger parcels_touch"]`, which moves
it to the notes as `accepted: …`. There is no switch that passes a whole
class. A stop's first line is its name; the lines under it say why and
what can be done, and a service that doesn't start ends its report with
the whole `(accepted := […])` to paste (SW-8309).

**Cost.** One round trip: the five catalogue queries of `Sql.Migrate`,
five more (rules, row security, defaults and generation, whether the
record of migrations is there, and what stands beside the schema's
tables), in one
write. A second reads the record, when the schema names its migrations and the
database keeps one. For a schema that names none it is one, and the
report notes that they were not compared. On the parcels' schema (three
tables, two migrations) against PostgreSQL 18.7 on the same machine the
check took 13 to 16 ms, measured by the program round the call, with
the interpreter's time in it (`docs/reviews/sql-migrations/verify.sh`,
its output `verify-output.txt`).

**From PostgreSQL's manual (version 19 pages).** `pg_rewrite.ev_class`:
"The table this rule is for"; a view's own rule is "Conventionally …
named `_RETURN`" (the query reads rules of plain tables only).
`pg_class.relrowsecurity`: "True if table has row-level security
enabled". "Table owners normally bypass row security as well", and "If
no policy exists for the table, a default-deny policy is used, meaning
that no rows are visible or can be modified": the check stops whoever
the service connects as, since it doesn't know. `pg_attribute`:
`atthasdef` "This column has a default expression or generation
expression"; `attidentity` "`a` = generated always, `d` = generated by
default"; `attgenerated` "`s` = stored, `v` = virtual". An invalid
unique index: "the "invalid" index continues to enforce its uniqueness
constraint afterwards" (for a failure in the second scan).
`to_regclass` "will return `NULL` rather than throwing an error if the
name is not found".

**Not checked.** That every transaction is Serializable is the
handler's doing, and that no other program breaks the rule (item 4)
can't be seen in a catalogue. A trigger on a table outside the schema
can still write a table inside it: it is not looked for. Only the
schema `public` is read, but a reference or a child from another schema
is found; the server's `search_path` is not looked at.

### The program's tables, compared at the start too (SW-8138)

The `faults` theorems can be left out, and nothing said so: a service
whose tables were a column behind its schema was checked, started and
served. `Sql.overPostgres` now takes `tables := [Jobs.table.described,
…]` and compares them with the schema before it connects. A difference is
a stop, which `accepted` can pass. A table of the schema that isn't given
is a note, and so is an empty list. The argument has no default since
SW-8258: a service that left it out started beside a renamed column with
only a note, and every request failed.

It is a note and not a stop because a program may use only some of a
database's tables. Two other places were looked at. A type that asks for
the proofs (`Sql.overPostgres` taking `faults = []` for each table) would
refuse every program that has none today, and still couldn't see a table
left out. A line from the `schema` command would be printed once, to
whoever ran it, and the command doesn't know the program's tables.

### The migrations in the schema file (SW-8012)

`Sql.Schema` has a second field, `migrations: List Sql.Schema.Migration
:= []` (`{ number, file, hash }`), and the `schema` command writes it:
the record the scratch database kept as the migrations ran on it, so the
hashes are the ones a live database records. `Sql.verify connection
Schema.current` is then all a service writes: it reads no file and
hashes nothing, and compares the schema's list with the database's
record. A schema written by hand has no list, and the report notes that
the migrations were not compared.

The words at start: "the database is behind this program: F has not
been run on it"; "the database is ahead of this program: F has been run
on it, and the program's schema was written without it"; a file run
with another text than the schema was written from is named with both
hashes. A narrower type reads "parcels.grams is integer in the
database, narrower than the schema's bigint: a value the model holds
would be refused there" (the check words it itself now, where it took
the schema file's comment before).

**A migration edited and the schema file not written again.** Nothing
noticed before, unless the file had already run on the database `apply`
was pointed at. Now two things do. `schema --check HOST PORT USER
MIGRATIONS OUT [NAMESPACE]` writes nothing and fails when `OUT` is not,
byte for byte, what `schema` would write, for a build script; it needs
a server, as `schema` does. And a service built from the stale file
stops at start on a database the edited file ran on, since the hashes
differ. Neither sees an edit to a file that has run on a live database
and is then put back.

The cost is now nine queries in one write, and the record's read: 8 to
15 ms on the parcels' schema, as measured before.

## Left for later steps, and the room for them

- **Joins and totals.** Built: "Step 2" below. The plan was: a join is a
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

## Step 2: two tables at once, and totals (SW-7974)

**Status:** 24 December 2026. Built beside `Sql.sw`, which is unchanged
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
  |> .select (Sql.Choice.of ((tracking: Text) (courier: Text) => { tracking, courier })
    |> .with Parcels.tracking.ofLeft
    |> .with Couriers.name.ofRight)

-- 2. all parcels, with their courier if any        : (Parcel, Option Courier) as { left, right }
Parcels.table.all |> .leftJoin Couriers.table.all Depot.carriedBy.toTarget

-- 3. parcels with no event yet
Parcels.table.all |> .whereNone Events.table.all Depot.eventOf.fromTarget

-- 4. events of an owner's parcels, newest first
Events.table.all
  |> .whereAny (Parcels.table.all |> .where (Parcels.owner.is owner)) Depot.eventOf.toTarget
  |> .orderBy Events.id.descending

-- 5. how many parcels each courier carries, zero included
Couriers.table.all
  |> .leftJoin Parcels.table.all Depot.carriedBy.fromTarget
  |> .groupBy Couriers.id.ofLeft Parcels.id.ifAny.counted
  |> .orderBy Sql.byKey.ascending

-- 6. total weight per owner, over a limit
Parcels.table.all |> .groupBy Parcels.owner.expr Parcels.grams.expr.sum |> .having .total (Sql.atLeast grams)

-- 7. the three heaviest
Parcels.table.all |> .orderBy Parcels.grams.descending |> .thenBy Parcels.id.ascending |> .limit 3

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
4. **Values are named by where they are**: `column.expr` on a query of
   its own table, `column.ofLeft`, `column.ofRight`, and `column.ifAny`
   for a left join's right side (an `Option`). They are what `select`,
   `orderBy`, `groupBy` and the totals take. The row type keeps them
   honest: `ofLeft` fits only a `Sql.Joined`.
5. **Three result types.** `Sql.From` (a query or a join: may be chosen
   from, totalled, grouped, sorted), `Sql.Rows` (a finished select with no
   order), `Sql.Ordered db row out` (ordered, perhaps limited, perhaps
   only some values: the order is of the whole rows, so `order by` may
   use a column the answer leaves out). Each has `statement`, `run` and
   `Allows`, as step 1's have: no order is promised before `orderBy`, and
   none among ties.

### The names

| Name | Meaning |
|---|---|
| `Sql.On`, `on.matches`, `link.toTarget`, `link.fromTarget` | How two rows go together; a null goes with nothing. |
| `query.join other on`, `query.leftJoin other on` | `Sql.From db (Sql.Joined a b)` and `… (Sql.Joined a (Option b))`. A condition on a left join's right query is part of the match: a right row that fails it is not found, and its left row comes with `None`. |
| `query.whereAny others on`, `query.whereNone others on` | `where exists` / `where not exists`; still a `Sql.Query`, so everything of step 1 follows. A row whose own column is null goes with nothing, so `whereNone` keeps it. |
| `Sql.Expr row a`; `column.expr`, `.ofLeft`, `.ofRight`, `.ifAny` | A value of a row with its SQL. |
| `Sql.Choice.of make \|> .with expr \|> …`, `.select choice` (`Sql.Choice`) | Chosen values, made into the author's own type by `make`. On a query, a join, or a sorted result. |
| `expr.ascending`, `expr.descending`; `column.ascending`, `column.descending` | One order. Descending is the ascending order turned round, nulls first, PostgreSQL's default for `desc`. |
| `.orderBy order`, `.thenBy order`, `.limit n` | `Sql.Ordered`. |
| `.any` | Whether there is a row: `select exists (…)`, one answer: a `Sql.One db Bool`, whose `fetch` is the `Bool`. |
| `Sql.count`, `expr.counted`, `expr.sum`, `expr.sumOrZero`, `expr.least`, `expr.greatest` | `Sql.Total row a`. `Sql.Numeric` is what can be summed: `Nat`, `Int` and an `Option` of one. |
| `.total total` | The total of all rows: one answer, always: a `Sql.One db a`, whose `fetch` is the answer. |
| `.groupBy key total` | `Sql.Groups db k t`, rows `Sql.Group k t = { key, total }`. |
| `Sql.Totals.of make \|> .with .field total \|> … \|> .total` | Several totals in one record, a `Sql.Total` like any other (SW-8453). |
| `.having .total (Sql.atLeast n)`, `.having .total.field test`, `.havingThat condition` | A bound on the total, on one of several, or any condition on the group. Sent as a `where` over the groups as a query of their own. |
| `query.firstOfEach key orders` | The first row of each group, still a `Sql.Query`: `select distinct on`, the row's own columns last in its order, so that no two rows are level unless they are equal. |
| `Sql.byKey`, `Sql.byTotal` | A group's key and total, to sort groups by: its fields, `Sql.the (.key)` and `Sql.the (.total)`. Sorted groups are sent as a query of their own, `select "key", "total" from (…) as "groups" order by "key"`, so a field of a group is never a column of the table that was grouped (docs/reviews/SW-8306). |

### SQL's edges, and what the types say

- **A sum of no rows is null**, a count is 0. `expr.sum` is `Option Int`
  and `None` over no rows or only nulls; `expr.sumOrZero` is `Int` and is
  sent as `coalesce(sum(…), 0)`, so the database answers 0 as the model
  does. `least` and `greatest` are `Option Int`. `Sql.count` is `Nat`.
- **Totals pass over nulls.** `expr.counted` is `count(column)`: the rows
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
puts every row in one group, with rows of its key); `Ordered.runAllowed`,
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
- A lambda given to `Sql.Choice.of` needs its parameters' types written
  (`(tracking: Text) (courier: Text) => …`): the compiler refuses a
  lambda where the expected type is still unknown.
- A whole answer read at once (`query.answer heading rows`, step 1b) for
  the new result types: each has `read` for one row, and a runner maps it.

### Totals of other tables beside each row (SW-8678)

A list of invoices, sorted and filtered by the total less payments less credit
notes, with those two in tables of their own. One join of both counts each
payment once for every credit note. Four ways were compared:

| Way | For | Against |
|---|---|---|
| A correlated subquery as a `Sql.Expr`, `(Sql.the .total).minus paid` | Reads best where it is used | A value's meaning is a function of the row, `column.get: row → a`. This one needs the whole database, so `Sql.Expr`, `Sql.Condition`, `Sql.Order` and `Sql.Total` would each take the state, and nearly every statement about them would change. An expression's SQL is a text without values, so the payments couldn't be narrowed |
| A join with a grouped query | One pass over the child table | A row of the join has the group in an `Option`, so each use needs `orZero`; two children need a join of joins, which there isn't; and the row is `.left.left` and not an invoice |
| `Sql.Joined` with a total on the right, one more level for each | One definition, no builder | `.left.left.total` and `.left.right` where the reader wants `.invoice.total` and `.paid` |
| **Built:** `Sql.WithTotals`, a query whose rows are a record of the program's: the row, and each total in a field | Every field is then of the row, so conditions, orders, pages, choices, groups, joins and their laws serve as they are, and no statement changed. The builder is the one `Sql.Totals` has, with the same check that no field is left out or exchanged | The record has to be declared, and `.invoice` written before the row's own fields |

It is sent as `select … from (select "id" as "invoice.id", …, (select
cast(coalesce(sum("sub"."amount"), 0) as bigint) from (…) as "sub" where
"sub"."invoice" = "invoices"."id") as "paid" from "invoices") as "invoices"`,
the subquery in `from` being how `firstOfEach` stays a `Sql.Query` too. On the
model a row's total is the total of the other query's rows that match it, and
by `Sql.Query.totalBeside` that is the total of that query narrowed to the
row's key.

Left out: a record of several totals in one field (give each its own `.with`),
rows with totals inside rows with totals, and any promise of speed: the
subquery is worked out for each row looked at, and PostgreSQL 18.6's plan has it
once for each place that names it (the answer, the condition and the order), so
the child's column wants an index. Two columns whose names are alike in 63 bytes once the row's field is
before them are refused by PostgreSQL as ambiguous when the query is sent.

### Reading the answers (after merging SW-7973)

Every result type has `read: List Sql.Cell → Result row Sql.Unread`, as
`Sql.Query` now has.

- **A join** reads the left side's cells, then the right's, each by its
  own query's `read`.
- **A left join** must tell "no right row" from "a right row of nulls".
  It looks at the right side's column the join is on: a right row that
  was found has a value there, since a null goes with nothing, so a null
  there means no row. No key need be known, and a right table whose
  every other column is null is read correctly.
- **Chosen values** are read in order, each cell's name and type number
  checked as a table's are. `column.ifAny` is for a column that is never
  null; `column.ifAnyValue` for one that may be, where "no row" and "a
  null in the row" are one `None`, which is all a database says.
- **Totals** are read by type number, whatever the column is called
  (`count`, `sum`, `coalesce`, `min`, `max`, `exists`: asked of the
  server with `\gdesc`). A sum is cast to `bigint` in what is sent, so its
  cell is a `bigint`'s and needs no kind of its own; an uncast `numeric`
  (type 1700) is refused with `Typed`, tested.

## Tidied before the ability is built on it (SW-7991)

**One type for one idea.**

- `Sql.Ordered db row out` is the one ordered type: step 1's
  `Sql.Ordered` and step 2's `Sql.Sorted` folded, in `Join.sw`. It is
  made by `.orderBy order` on a query, a join or groups, then `.thenBy
  order`, `.limit n` and `.select choice`; an order is
  `column.ascending` or `column.descending` (`expr.ascending` on a
  join). So step 1's `.orderBy Parcels.grams` is now `.orderBy
  Parcels.grams.ascending`, and a query's own type is written with the
  row twice (`Sql.Ordered Depot Parcel Parcel`: what is ordered, and
  what is answered). What is sent is the same text as before.
- `Sql.Choice row out` is a `Sql.Shape` with each value's SQL: `{
  columns, shape: Sql.Shape row out }`, begun with
  `Sql.Choice.of make` and given values with `.with expr`, as a table's
  shape is begun with `Sql.Shape.of make` and given columns with
  `.with column`. `Sql.Shape` itself is unchanged. `Sql.Expr row a` is
  `{ said, column }`: a `Sql.Column` of the row (for a join's side, of
  the pair) with the SQL that names it, so one reader and one law
  serve a table's columns and chosen ones. The SQL is a function of how
  the statement writes a field's column (`Sql.From`'s `naming`), since
  the field `due` is `"due"` of a table's row and `left.due` is
  `"l"."due"` of a join's; so are a `Sql.Choice`'s `columns`, and the
  `said` of a `Sql.Order` and a `Sql.Total` (SW-8307).
- A total keeps the stored type its cell is read by (`stored`), in
  place of a reading function, so the law of a stored type is a total's
  too.
- `Sql.On.Says` is in `Join.sw` beside the left join it describes, and
  `Sql.sw`'s module doc names the other files.

**What is written is read back, for each reader** (`JoinLaws.sw`).
"Written" is the cells a database sends for values this library wrote:
`field.cell row` for a column, `total.cell name value` for a total.

| Reader | The law | What it means here |
|---|---|---|
| each cell | `Sql.Stored.cellBack` | a value's cell, whatever its column is called, reads as the value |
| chosen columns | `Shape.wholeWritten`, `From.selectReadBack` | the cells written for a row's chosen values read as what the model answers for the row. One line whatever the columns: the shape carries the law, a cell at a time, so no proof splits on a nullable column |
| a total, a group | `Total.readBack`, `From.totalReadBack`, `From.groupReadBack` | the cell for what the model answers reads as that answer; a group's is its key's cell, then its total's |
| a join | `Query.joinReadBack` | where each side reads its own cells, the join reads the left's followed by the right's as the pair |
| a left join | `Query.leftJoinReadBack`, `leftJoinReadNone`, `On.foundNotAbsent` | with a right row: read with it, when the cells are not those of no row; with none: `None`. The third says the first's condition holds for every right row that was found: the column joined on has a value, since a null goes with nothing. So "no right row" is never read where there was one, and a right row whose other columns are all null is still a row |

The join laws take each side's reading as a hypothesis, which
`Table.readWritten` gives for a table's query; they are not yet stated
for a join of joins' written cells in one piece.

**What `set` and `insert` leave** (`Laws.sw`): `Table.setRow` (every
row after a saved `set` was a row before, changed if the condition was
true of it and as it was otherwise), `Table.insertRows` (the rows after
a saved insert), `Table.setKeeps` and `insertKeeps` (any part of the
model the table's rows aren't in is as it was). On them the example's
`deliverRecorded` is 15 lines, from 28.

What still makes it 15: three lines restate the two writes, because a
`_` for a write isn't worked out from a hypothesis `write.apply state =
Ok after` (the hypothesis computes to a `match` before the write is
looked for); and three name what each table is afterwards. A tactic
that took `done` and gave, for each table of the model, its rows
afterwards in terms of the rows before (walking `then`, `set` and
`insert` by these lemmas) would leave the five lines that are the
author's argument. That is the shape `Db.onModel`'s laws in
`sql-ability.md` want too. `change` and `delete` have no such lemmas
yet.

- **Names clashed** with SW-7973's `Sql.Cell` and `Sql.Shape`: this
  step's are `Sql.Expr` (`column.expr`) and `Sql.Choice` (`Sql.choose`).
  `Sql.Choice` and `Sql.Shape` are close cousins (values in order, made
  into a record, read back); one could be built on the other.

## Step 3: the `Sql` ability (SW-7999)

Built as [sql-ability.md](sql-ability.md) writes it: `Sql/Ability.sw` and
`Sql/AbilityLaws.sw`, with the parcel service as
`examples/accept/sql-service.sw` (handlers, routes, eight tests with no
database, and the theorems about the handlers and the whole service).

| Name | Meaning |
|---|---|
| `ability Sql (db: Type)` | The operations `ask`, `write` and `mark`, which are the library's own. |
| `query.fetch` | On a `Sql.Query`, `Sql.From` (a join), `Sql.Rows` (chosen columns), `Sql.Ordered` and `Sql.Groups`: its rows, in `{Sql db, Fail}`. On a `Sql.One` (`any`, a total): the one answer. `query.first.fetch`: the first row or `None`, for a read by key. |
| `write.save` | All of the write or none: `Result () Sql.Clash`, in `{Sql db}`. |
| `Sql.transaction body` | The body's reads and writes as one; a throw or a failure takes back what it saved. The body's row is closed: `{Sql db, Fail, Throw r}`. |
| `Sql.Reading db a` | A read as a value: its statement, its meaning on the model, how a database's answer is read. `query.reading` for each query type; `reading.fetch`. |
| `Sql.onModel start way prog` | Answers from a `db` value: `(the state left, the result)`. |
| `Sql.Way` | Which of the answers a database may give the model gives: an order for each read's rows (`orders`), and the numbers adds make. `Kept` and `Reversed` are the two for tests. The paper calls it `Sql.Order`, a name the joins had taken. |
| `Sql.recording prog` | Passes everything on and lists what was sent. |

Laws: `Sql.fetchOnModel`, `Sql.saveOnModel` (a read is its meaning, a
write its `apply`), and for each query type `fetchAllowed` (whichever
way the model answers is an answer a database may give).

SQL text as a read: "SQL text through the ability", below.

## Step 4: the handler over PostgreSQL (SW-7999)

`Sql.overPostgres settings schema prog` (`Sql/OverPostgres.sw`) performs a
program's `Sql` operations on a server, over one `Postgres.Connection` that
it opens, owns and closes. Tests against scripted servers are in
`Sql/OverPostgresTests.sw`; `examples/accept/sql-service.sw` has a `main`
that sends the tests' requests to a real server and compares the answers
with the model's (`docs/reviews/postgres-conformance/run.sh` runs it; its
part of `output.txt` is from PostgreSQL 18.7).

What has been run on a real server (PostgreSQL 18.7), and what has not.
Run: the service's eight trial requests, whose answers equal the model's
(reads, a saved write, clashes, a refused transaction); the check of each
connection against the service's schema; an outage (`outage.sh`: stopped,
500s, started, 200, without restarting the service); and a real
serialization failure, 40001 (`conflict.sh`: a rival commits between a
transaction's read and its write, the server log has one "could not
serialize access", the transaction is run again and books `ada1`, having
seen the rival's seat). SW-8020's review ran more against the stage 2
handler (`docs/reviews/SW-8020-probes/`): savepoints nested three deep,
errors inside nested transactions, a killed backend, rows that don't fit
their types. Only scripted, never on a real server: a lost `COMMIT`, a
connection that goes silent, a deadlock (40P01), a connection that is not
serializable, and three tries used up. Adds have been run since
(`added.sh`, `added-output.txt`): alone, inside a transaction with a write
that uses the number, refused by a unique constraint, with a later step
refused by the database, and with a later step refused before it is sent;
the tables read afterwards hold only what was saved, and `Sql.onModel`
gives the same lines both ways round, the numbers aside.

| The program does | The server hears |
|---|---|
| `fetch` outside a transaction | The statement; sent again at a conflict (40001, 40P01), up to `tries` times. |
| `save` outside a transaction | Nothing for a write refused before sending or with no steps; one statement for one step; for more, `BEGIN ISOLATION LEVEL SERIALIZABLE; SAVEPOINT body` with the first step, each later step in turn until one clashes, then `COMMIT`, or after a clash `ROLLBACK TO SAVEPOINT body; COMMIT`. Sent again at a conflict. |
| `Sql.transaction body` | `BEGIN …; SAVEPOINT body` with the body's first statement (a body that asks nothing sends nothing), then `COMMIT`; after a throw or a `Fail` in the body, `ROLLBACK TO SAVEPOINT body; COMMIT`, so that what the body read to decide is believed only once committed. At a conflict, at a statement or at either `COMMIT`: `ROLLBACK` if the transaction is still open, and the body again from its beginning. |
| `save` of several steps inside a transaction | `SAVEPOINT write` with the first step; `RELEASE SAVEPOINT write`, or after a clash `ROLLBACK TO SAVEPOINT write; RELEASE SAVEPOINT write`, with whatever is sent next. |
| A transaction inside another | `SAVEPOINT nested`, and `RELEASE SAVEPOINT nested` or `ROLLBACK TO SAVEPOINT nested; RELEASE SAVEPOINT nested`, each with whatever is sent next. |

**Running again.** An operation can't take the transaction's body (an
operation's type can't be polymorphic), so the handler never holds the body.
It holds the program's continuation from just after `Begin`, in its own
state, until the transaction's `Commit` or `TakeBack` is answered, and
there drops it; at a conflict it rolls back and resumes that continuation
again, with one try fewer. That is sound because nothing past `Commit` has
run when a conflict is known, and the body's row is closed, so nothing it
did outside the database happens twice. Whatever the program handles
between the handler and the transaction is, on a run again, as it was at
`Begin`, since it is part of the continuation. Every resume is the last
thing its arm does, so a finished transaction leaves nothing behind.

**One copy of the rules.** What decides lives in `Postgres/Connection.sw`
and both loops call it: `Postgres.Failure.isConflict` and `verdict`,
`Postgres.Connection.worthAnother`,
`Postgres.Connection.opening`, `saving`, `declining`, and
`Postgres.Connection.closing`, which sends an ending and says `Committed`,
`Again`, `Unsaved why` or `Unanswered why`. `Postgres.Connection.rerunning`
and the handler differ only in how they run the body again.

**When the database is broken** (SW-8017) the operation that met it fails,
with `Fail`, where the program asked, so under `Http.serveWith` one request
is a 500 and the service goes on. For that each operation can answer that
the database is broken (`Sql.Answer.Broken why`; `write` and `mark` answer
`Result … Text`), which `fetch`, `save` and `Sql.transaction` turn into the
`Fail`. `Sql.Write.save` therefore has `Fail` in its row, since on a real
database it can; on the model it never fails, and `Sql.saveOnModel` says so
(`Fail.toResult` round a save is `Ok` of what the write answers, in every
state). A `COMMIT` of writes whose answer never came says "nobody knows
whether the transaction was saved"; a write outside a transaction that
loses the connection says the same of itself; every other failure inside a
transaction says nothing of it was saved. Once a transaction is broken its
remaining operations are answered broken without being sent, until it ends.

**Connecting again.** The handler replaces a lost connection at the next
operation: one attempt, no waiting, no loop. With the database down an
operation fails as soon as the connection is refused; at worst (an address
that doesn't answer) after `connectWithin` for connecting and again for
signing in, 5 s each by default, and a statement in flight when the
database went waits `replyWithin` (30 s) first. It sends again by itself,
within `tries`, only what can't have been saved: a statement on a
connection found closed before anything was sent, a read outside a
transaction, and a transaction whose `COMMIT` was not yet sent (the server
rolled it back), from `Begin`, as at a conflict. Never a lost `COMMIT`, nor
a write outside a transaction that may have been received. Only a server
that can't be reached, or fails the check below, when the handler starts
fails the handler itself.
`docs/reviews/sql-over-postgres/outage.sh` stops and starts a real server
under the service: 200, then 500s, then 200 (`outage-output.txt`).

**Every connection is checked** (SW-8008's `Sql.verify`; SW-8020's item 4).
Before a connection is used, the first and each one made again, the
handler asks `show transaction_isolation`, which must answer
`serializable` (a pooler that drops the start-up setting would otherwise
take the whole basis away without a word), and runs `Sql.verify connection
schema`. A stop not listed in `accepted` refuses the connection, which is
closed; the report is the failure's text. Nothing is remembered: a
request that meets a database that differs fails, and the next one looks
again, so a database put right heals the service without a restart. The
first connection's notes go to the program through `notes`, a function
the caller may give (the example prints them); a later connection's notes
are dropped, since the handler has no way to say them where no operation
asked. The check is one statement and one write of ten catalogue
queries. So the worst a request waits when it has to connect is
`connectWithin` twice (connecting, signing in; 5 s each) and `replyWithin`
twice (the two answers; 30 s each) against a server that accepts and then
says nothing; against one that is down, no time at all.

**Smaller things from the review.** `tries := 0` is read as one try. A
statement that ends the transaction it is in (a `COMMIT` in SQL of the
author's own) no longer says "nothing of it was saved" but "what of it was
saved is not known". A statement refused by the server (a constraint the
schema doesn't know, a dropped column) fails the operation that met it
and the connection is kept (SW-8017). A statement outside a transaction on
a connection found closed before sending is sent again on a new one.

**Every refusal the model answers, the database answers too** (SW-8044).
A newcomer's service saved a loan of a book that wasn't there: the model
answered `Missing "loans" "book" "books"`, and PostgreSQL error 23503, which
failed the request; a 404 was tested and proved on an arm that never ran.
Only `Taken` was asked for; `Missing` and `StillUsed` were left to the
foreign key's error. Now the library's writes ask for all three before
they write, in the model's order (`Sql.Table.settle`: `Taken`, then the
first reference `Missing`, then the first `StillUsed`):

| Write | Asked first |
|---|---|
| `insert`, and an `add`, into a table that holds references | is the key or a unique value taken (so a row both taken and pointing at nothing is `Taken` on both sides); then, for each reference with a value, is the target's row there: `select 1 from "books" where "id" = $1` |
| `change`, `set` | the unique guards as before; for each reference column given a value, is the target's row there, unless the write touches no row; for each reference to a key column being given a value, does a row of the other table point at the old one |
| `delete` | for each reference to the table, does a row of the other table point at a row to be removed |

They are asked, not caught, for rule 8's reason: a caught constraint error
ends the transaction and can name a row the transaction can't see
(scenario 10 of `docs/reviews/serializable-rerun.md` showed it for 23505).
The reads are ordinary reads of a serializable transaction, so a rival's
change between the asking and the write is a 40001 and a run again. So the
constraint's name in the database plays no part, and a migration that
names a foreign key by hand changes nothing: `refused.sh` names them so. A
write into a table with references is now two or three statements, so
outside a transaction it is a transaction of its own; a table with none
sends what it did.

Run on PostgreSQL 18.7 through `Sql.overPostgres`
(`docs/reviews/sql-over-postgres/refused.sh`, `refused-output.txt`): each
kind alone, as a step of a longer write, inside a transaction that goes
on, in an add, by `set` and by `change`, and a row that breaks two
constraints at once. The model gives the same lines both ways round, and
the server's log has no foreign key error.

Why the agreement run (`agree.sh`) missed it: it ran a write's steps with
a runner of its own, not the handler, and counted a 23503 as agreeing with
the model's `Missing` or `StillUsed` (`fits`). It no longer does: for
those two an error is a difference.

Still the database's error, a `Fail` for the request: a constraint the
table value doesn't declare (`Sql.verify` stops on a foreign key the
schema lacks, and `table.faults` on one the table value lacks); and a table that refers to itself, where a `delete` or
a change of key is not asked about (the rows that point may be among those
changed), and a row pointing at itself is left to the database, which
allows it as the model does.

**Only `Sql.transaction` begins a transaction** (SW-8020's finding 1). The
review ran a program that performed `Sql.mark Begin` itself, acted outside
the database between the marks, and was run again at a real 40001 with
that act done twice. Now every `Sql.Mark` carries a `Sql.Closed`, an
abstract type with one value that only its home can build
(`Sql.Closed.around`, which is what `Sql.transaction` calls). A program
that writes `Sql.mark (Begin …)` has nothing to put there: building one is
`E-ABSTRACT`, and the witness of the lemma below can't be taken out of its
proof (`E-PROP-ELIM`); `docs/reviews/sql-over-postgres/forged-marks.sw.txt`
has the three attempts and what the compiler says. So "running again is
safe" holds as written.

What it costs:

- A theorem that computes through a transaction opens it first, since the
  home's functions are sealed: `match Sql.Closed.aroundIs with | Witness
  closed same => rewrite same then …`, three lines, after which the model
  computes as before (it never looks at the `Sql.Closed`). The example's
  two such proofs and the library's one have them; no statement changed.
- Handlers of `Sql` outside the library can still be written: they are
  passed marks, can tell which edge each is, and pass them on
  (`Sql.recording` is one). What an author loses is making a mark: a
  handler can't begin a transaction of its own invention, and a test
  can't send a bare `Begin`.
- Not closed, and accepted: a handler of `Sql` written between the program
  and `Sql.overPostgres` sees a re-run transaction's operations each time
  (a logging handler logs them twice), and one that keeps the `Sql.Closed`
  out of a mark it is passed can perform a mark of its own later (the
  fourth route in `forged-marks.sw.txt`, which checks). So the honest
  statement is: a program can't make a mark, and can take one only with a
  handler of `Sql` written to do it. Shutting that would mean no handlers
  of `Sql` outside the library, since a handler that may pass a mark on
  may keep it, and one that sees a transaction's operations may act
  outside the database at each.

**An add** (SW-8010; the design is the next section). `Sql.Add.save`
performs the ability's fourth operation, `add`, which answers the number
the database made. On the model it is `add.run` with the way's gap
(`Sql.Way.gap`: 0 kept, 1 reversed), so a test that names a number passes
one way and not the other; `Sql.addOnModel` says so, and
`Sql.addOnModelAllowed` that whatever the model answers is an outcome a
database may give. On PostgreSQL the handler sends, in one transaction (or
under `SAVEPOINT write` inside one): `add.before`, the insert, reads the
number from the one row it returns (no row is its clash), asks `add.unfit`
of the number and on a clash sends nothing more, then `add.rest`. A clash
anywhere takes back all of it, the steps of `before` too. Outside a
transaction it is run again at a conflict or a connection lost before
`COMMIT`, as a write of several steps is. Scripted tests cover the order
(`before` first), no row, `unfit`, a refusal before sending, and a refused
add inside a transaction that then goes on.

## SQL text through the ability (`Sql/Meant.sw`, SW-8054)

A checked statement is run like any read: `checked.fetch values`, in
`{Sql db, Fail}`. On a database the text is sent with its values apart
and the answer read by its shape.

**On the model a text has no meaning unless its author gives one**
(D4209, provisional). Nothing in the library says what rows a text gives,
so without a meaning the model fails, naming the text, and never answers
empty (`Sql.Checked.fetchOnModel`): a test that reaches such a statement
fails loudly, where an empty answer would pass a test for the wrong
reason. With one, the model answers with it:

```
def heaviest: Sql.Meant Schema.current Depot Nat Top := heaviestText.meaning (places way depot =>
  (way.arrange depot.parcels).filter (parcel => (depot.parcels.filter (.before parcel)).length < places)
    |> .map (parcel => { owner = parcel.owner, tracking = parcel.tracking, grams = parcel.grams }))
```

`checked.meaning means` is a `Sql.Meant schema db input row`: the checked
text and a plain function `input → Sql.Way → db → List row`. A database
never sees the function and the model never reads the text; nothing
checks one against the other. `meant.fetch values` is its
`Sql.Reading`'s fetch, and `Sql.Meant.fetchOnModel` says that on the
model it answers what the meaning says and leaves the state alone, which
is where a proof starts. Queries only: there are no writes as text.

`examples/accept/sql-service.sw` has the route: `GET /owners/heaviest`,
each owner's heaviest parcel, by `row_number() over (partition by owner
order by grams desc, id)`, which the pipes can't say. Its test runs on
the model both ways round; a second test shows the same text without a
meaning failing there; `topIsHeaviest` proves, from the meaning, that no
parcel of the owner is heavier than the one answered; and the trial
against a real PostgreSQL sends the route and compares the answer with
the model's, which is the only check that text and meaning agree, and
only on the trial's rows.

**What the author's file shows.** The SQL, the row type and the meaning,
and still two things more: the answer's shape (which field each column
fills) and `fits = byDecision`. `Sql.written` took away the parameters'
kinds (`given = Sql.Given.one.and Sql.Given.one` is now found from the
input type). The other two need the compiler:
- the shape needs a derived instance for a record of stored fields (there
  is none for `Sql.Shape`, as `@[json]` is for JSON);
- the proof of fit can be an automatic argument (`[auto fits:
  written.faults schema = []]`), and the error for a wrong text is then
  the fault itself, but only while the input is one value: with a pair
  the automatic proof runs before the pair's instance is settled and
  stops (`E-AUTO-STUCK`, "values that aren't known here"), where
  `byDecision` at the same place decides it. One call that works for
  some input types and not others would be worse than the line it saves.

**`audit` lists meanings as trusted** (SW-8064). A definition gives a
meaning when its body calls `Sql.Checked.meaning` or builds a `Sql.Meant`
by hand (`crates/driver/src/meanings.rs`). `stitchwort audit FILE` lists
the givers `main` reaches as a third kind of trust, beside operations and
natives; `--trust` explains them, each with its place and the name of the
definition that holds its text. And a theorem that depends on a giver,
through its statement or its proof, is printed with a line for each, as
`topIsHeaviest` is:

```
✓ topIsHeaviest
    rests on the meaning `heaviest` (sql-service.sw:213) gives to the text `heaviestText`, which nothing checks against the text
```

It is found by the walk that finds a theorem's axioms, so it follows
every definition the theorem mentions. A theorem about a meaning that is
a parameter (the library's own `Sql.Meant.fetchOnModel`) rests on none.
It is a note, not a failure: there is no allowlist of meanings.

The other records that hold SQL text beside a function (`Sql.Order`,
`Sql.Reading`, `Sql.Write`) are listed too when a program builds one by
hand (SW-8382). Which they are is said on their declarations,
`@[audit.byWord]`, and so for the functions that are given both
(`Sql.Checked.meaning`, `Sql.Reading.unordered`). A table's own
definition is the program's model and is taken at its word.

Also listed are a program's own instances of `Sql.Ranked` and its likes,
which say how the database orders or adds up a type, and a definition
that performs `Sql.ask` itself (SW-8411, SW-8412). An instance of
`Sql.Stored` is listed where a call is given another than the one the
compiler finds, by which the column is written (SW-8847).

## A key the database makes (SW-8004)

**The problem.** Until now the caller gave a new row's number, which no
real service does: the database numbers the row and says which number.

**As written.**

```
def Parcels.table: Sql.Table Depot Parcel := { name = "parcels", …, made = Some Parcels.id }

def book (tracking owner: Text): Sql.Add Depot :=
  Parcels.table.add (Parcel.booked tracking owner)
    |> .then (parcel => Statuses.table.insert { parcel, kind = "booked" })
```

The table declares the column as made by the database (`made`, since SW-8009)
(`bigint generated always as identity`). `table.add make` gives the
row for any number (`id => { id, tracking, owner, … }`) and sends
every column but that one, `returning` it. `.then` joins a write that
uses the number, in the same transaction. The result is a `Sql.Add`,
not a `Sql.Write`: it answers a number.

**What PostgreSQL promises of the number, and what it doesn't**
(manual, version 18):

- Numbers come from a sequence: "An identity column is a special column
  that is generated automatically from an implicit sequence", and it "is
  automatically marked as `NOT NULL`"
  (https://www.postgresql.org/docs/18/ddl-identity-columns.html).
- Each is distinct: "even if multiple sessions execute `nextval`
  concurrently, each will safely receive a distinct sequence value"
  (https://www.postgresql.org/docs/18/functions-sequence.html).
- There are gaps, and a rolled-back or refused insert uses a number up:
  "the value obtained by `nextval` is not reclaimed for re-use if the
  calling transaction later aborts … an `INSERT` with an `ON CONFLICT`
  clause will compute the to-be-inserted tuple, including doing any
  required `nextval` calls, before detecting any conflict … Thus,
  PostgreSQL sequence objects cannot be used to obtain "gapless"
  sequences" (same page). "`nextval` and `setval` calls are never rolled
  back" (https://www.postgresql.org/docs/18/sql-createsequence.html).
- They needn't rise in the order transactions commit. The manual doesn't
  say this in one sentence; it follows from a number being taken when
  the insert runs, not when its transaction commits, and it is what the
  server did (below). With a cache above one, numbers aren't even made
  in order across sessions: "you should only assume that the `nextval`
  values are all distinct, not that they are generated purely
  sequentially" (the create-sequence page). An identity column's
  sequence had a cache of 1 here (`pg_sequence.seqcache`).
- The column alone "does not guarantee uniqueness … a sequence could be
  reset, or values could be inserted manually" (identity-columns page).
  This library never sends `overriding system value` and never resets a
  sequence, and the made column is the table's key, so a number that
  was somehow in use would be refused by the key. **The model assumes
  nobody else resets the sequence or overrides the column**; if someone
  did, an add could answer `Taken` where the model says it can't.
- `generated always` refuses a number that is given: "a user-specified
  value is only accepted if the `INSERT` statement specifies
  `OVERRIDING SYSTEM VALUE`" (identity-columns page).

**So the meaning is a relation**, as an order's is. `Sql.Add.Allows
state outcome`: saved with a number *no row has* and the state the
write leaves with that number; or refused, for a cause the write has
with some such number. Nothing says the number is the next, the
largest, or positive.

**Run on the model**, an add takes a `gap` (`add.run gap state`): the
number is `gap` above one more than the sum of the rows' numbers.
`Add.runAllowed` says every gap's outcome is allowed. Two gaps make two
numbers, so a test that names a number passes with one and fails with
the other; a test that passes with both leans only on what it should.
For the ability, the paper's `Way` picks the gap (`Kept` 0, `Reversed`
1). What two runs don't find out: a test that leans on numbers *rising*
(both runs rise), which only a theorem about every allowed outcome
rules out.

**Theorems** (`Sql/MadeLaws.sw`): `Add.runAllowed`; `Made.insertSaved`
(the number was no row's, the state is the old one with the new row,
keys still distinct), and in the shapes a proof wants, `insertRows`,
`insertKeeps`, `insertNew`, `freshMeans`; `Add.thenSaved` and
`thenRefused` (an add with more writes is saved, or refused, only as
its parts were, with the same number). On the example (the claims of
`examples/accept/sql-parcels.sw`, "A key the database makes"; it was a
file of its own, `sql-made-keys.sw`, about parcels and their statuses,
until SW-8025): `openedIsNew` (the number answered is no earlier
claim's) and `openStaged` (the rule "every settled claim has a stage"
survives opening one, whichever number is made: 14 lines). The parcel
service, `sql-service.sw`, numbers its parcels this way too, and its
`bookRecorded` and `everyRequestKeepsRecorded` hold for every number a
booking may be given.

**Tried on PostgreSQL 18.7** (a scratch server, the statements as the
library sends them, prepared and executed):

| Tried | The server | The model |
|---|---|---|
| the returned column | `id`, `bigint` | read as a `Nat` by type number |
| book, then the status with the number | 1, saved | allowed |
| a code in use (`on conflict do nothing`) | no row, nothing saved | `Taken`, state as it was |
| the next booking | 3: the refused insert used 2 | allowed: any number no row has |
| insert, roll back, insert again | 4 then 5 | allowed |
| an insert held open, a later one committed first | 7 was committed and visible before 6 | allowed: no order promised |
| a number given for the made column | error: "cannot insert a non-DEFAULT value into column "id"" | not sent by `made.insert`; a plain `table.insert` of such a table would be |
| a status for a parcel that isn't there | foreign key error | `Missing` |
| in a transaction, the parcel saved and its status refused, rolled back | the parcel isn't there | nothing saved |

**Left out, and why.**

- **Two made keys in one write.** `add.then` takes a write, not another
  add, so a parcel and an event that both get numbers are two adds in a
  transaction (the probe below). One `Sql.Add` answering both needs the
  type to be a chain of adds, each given the numbers before it.
- **A refusal for a number that can't be held.** `Allows` lets a number
  above `bigint` be chosen, for which the write says `CantHold`; a
  database never makes one. It makes the relation a little wider than
  the truth, which is the safe side for "whatever the database answers"
  theorems.
- **The sequence running out** is a database's error, as being down is.

**The ability** (`ask`, `write`, `mark`) answers `Result () Sql.Clash`
for a write, with no room for the number. The smallest change is one
more operation, `add: Sql.Add db → {Sql db} Result Nat Sql.Clash`, with
its arm in `Sql.onModel` (`add.run` with the way's gap), its arm in
`Sql.recording`, `Sql.Add.save` and a law `addOnModel`: about 25 lines.
It is written out and run in `docs/proposals/sql-ability/made-keys.sw.txt`
(the ability again as `Db`, the new lines marked), with a parcel and
its event, both numbered by the database, booked in one transaction and
tested both ways.

## The made column is the table's own (SW-8009)

**In the table.** `Sql.Table` has `made: Option (Sql.Column row Nat)`,
`None` unless said, so ordinary tables need no new line. With it:

| The write | On a table with a made column |
|---|---|
| `table.insert row` | refused before sending, `IsMade table column`: a whole row would give the number |
| `table.add make` | the insert that leaves the number to the database (`Sql.Add`) |
| `table.set [column.to x] …` of the made column | refused before sending, `IsMade` |
| `table.set` of other columns, `table.delete` | as before |
| `table.change row` | the made column is left out of what is set when it is in the key (the row found by the key has that number already, so the model is unchanged); refused with `IsMade` when it is outside the key |
| `table.add` on a table with no made column | refused before sending, `NotMade table` |

**Not when the program is checked.** A refusal at check time would
need `insert` to take a proof that the table has no made column, or
tables with and without one to be two types; either puts a new line or
a new argument on every ordinary table's writes, and every law about
`insert` gains a hypothesis. So it is a value, known before anything is
sent, like a value a database can't hold; a test of a handler on the
model meets it at once.

**The laws.** Every statement stands but one: `Table.insertSucceeds`
takes `fits: table.insertRefusal new = None` where it took
`table.unfit new = None` (the same thing for a table with no made
column). New: `Table.insertSettled` and `changeSettled` (a write
refused as `Taken` was refused by the constraints, not before sending).

**The schema.** `Sql.Schema.Column` has `made: Bool` (False unless
said). `faults` says when the schema's column is numbered by the
database and the table doesn't declare it, and the other way round. The
migration tool's catalogue query reads each column's `attidentity` and
default:

| In the database | In the schema | Said in words |
|---|---|---|
| `generated always as identity` | `made = True` | nothing |
| `generated by default as identity` | a column the program gives | that the database numbers a row only when no number is given, and to make it `always` for the library to leave the number to the database |
| a default from a sequence (`serial`, `bigserial`) | a column the program gives | the same |

Only `always` counts because only it refuses a given number. With the
other two a given number is accepted and the sequence makes it again
later: tried on PostgreSQL 18.7, `insert (id) values (1)` then an
insert without `id` fails with a duplicate key, for both. The same
server gave `a`, `d` and an empty identity with
`nextval('c_serial_id_seq'::regclass)` for the three, and refused
`update … set "id" = 1` on an `always` column even to its own value
("column "id" can only be updated to DEFAULT"), which is why `change`
leaves it out.

On connecting (`Sql/Verify.sw`), a made column on both sides passes; on
one side only it stops the service, either way round.

**A write before an add.** `write.thenAdd add` is an `Sql.Add`: the
write's steps are sent first (`before`), and the number is one no row
has once the write is done (`Write.thenAddSaved`).

**A chain of adds in one `Sql.Add` is not built.** Two things stand in
the way, and both are the type, not a proof:

1. *The meaning is a function of one number.* `apply: Nat → db →
   Result db Sql.Clash` says what is saved once the number is known. A
   second add's number is chosen by the database when its insert runs,
   on the state the first left, so the meaning of a chain is a
   relation over outcomes, or a function of every number made.
2. *What is sent is one insert and then a list.* `rest: Nat → List
   Sql.Step` can't hold an insert whose own number later steps use: a
   runner must stop at each add and read a number.

The end state that says both is an add with an answer type, joined by
one `then`:

```
Sql.Add db a          -- allows: db → Result (a, db) Sql.Clash → Prop
                      -- run:    Nat → db → Result (a, db) Sql.Clash, with run allowed
                      -- script: steps to send, stopping to read a number at each add
table.add make      : Sql.Add db Nat
write.asAdd         : Sql.Add db ()
add.then (a => next): Sql.Add db b      -- saved: ∃ a middle, add allowed (a, middle) ∧ next a allowed from middle
```

`Add.thenSaved`, `thenRefused` and `thenAddSaved` then hold by the
definition of `then`, and `add.then`, `write.thenAdd` and a chain are
one operation. It replaces `Sql.Add`'s fields, which another lane was
changing while this was written (a refusal known once the number is),
so it is a lane of its own, after that one. Until then two adds go in a
transaction, as `docs/proposals/sql-ability/made-keys.sw.txt` does.

SW-8024 looked at this with the programs before and after
(`docs/proposals/sql-library/one-add.md`): one `then` reads worse in
every program that exists and loses `Sql.Add.savedIs` for a chain, so it
is not built; the variant to build when a program needs a chain keeps
the answer as everything made, `add.thenAdd (a => next): Sql.Add db (a,
b)`.

## What a saved write leaves (SW-8003)

The proofs that a write keeps a rule (`deliverRecorded` in the two
parcel examples, `bookRecorded` in `sql-made-keys.sw`, which is
`openStaged` in `sql-parcels.sw` since SW-8025) all began the
same way: take `then` apart with `Sql.Write.thenSaved`, name the state
in the middle, and for each write on the way call one law for the
table it changed (`setRow`, `insertRows`) and one for each table it
left alone (`setKeeps`, `insertKeeps`), then rewrite with them at the
right places. Only what came after was the proof's own: which row a
parcel came from, and where its event is.

The repeated part is a computation, so the write now carries it. A
`Sql.Write` has `does: db → db`, the model a saved write leaves, with
no constraint in it, and `saves`, its law: `apply state = Ok after`
gives `after = does state`. `insert`, `set`, `change` and `delete` each
give theirs (`table.put` of the new rows), and `then` composes them, so
the law of a joined write is proved once, in the library. `Sql.Add` has
the same pair, given the number. A proof starts with one rewrite,
`Sql.Write.savedIs` (or `Sql.Add.savedIs`), and the goal is then about
the tables as the write changed them: the other tables as they were,
by computing.

Measured on the three proofs, by hand, proof lines after the statement:

| Proof | Before | After |
|---|---|---|
| `deliverRecorded`, `sql-parcels.sw` | 15 | 7 |
| `deliverRecorded`, `sql-service.sw` | 28 | 8 |
| `bookRecorded` there | 9 | 8 |
| `bookRecorded`, `sql-made-keys.sw` | 14 | 7 |

What is left in each is the proof's own argument. For a `set` it opens
with `List.memMapIf`: a member of the changed rows came from a row that
passed the condition, changed, or one that didn't, as it was.

This is the first of the three things tried (lemmas a `rewrite` does it
with), and it was enough, so no mark for a tactic and no new tactic.
The older laws stay: `insertSaved` and the others also say the table is
`sound` afterwards, which `does` doesn't, and `setRow`, `insertRows`
and the `Keeps` laws serve a proof about a write whose state after is
only known through `apply`.

Left out: a write isn't `sound`-carrying through `does` (a proof that
needs the constraints afterwards still calls `settleSaved` or the table
laws); and a refused write says nothing here (`thenRefused`,
`refusedLeaves` as before).

## One answer is one answer, and the laws a newcomer looked for (SW-8047, SW-8046)

From the trial in `docs/reviews/library-loans.md`, findings 3 and 5.

**A read with one answer.** `any` and `total` were `Sql.Rows`, so
their `fetch` was a list that always had one element, and every caller
wrote `== [True]` or matched a list. They are now a `Sql.One db a`:
what is sent, `value: db → a` on the model, and how the one row is
read. `one.fetch` is the answer, `one.run state` too, and
`one.Allows state answer` is `answer = one.value state`: a database
has no choice here, so the model answers the same either way round
(`Sql.One.fetchAllowed`). `one.listed` gives the old one-row select to
code that treats every select alike (the conformance program). Nothing
changes in what is sent. Through a real database the read goes by
`Sql.Reading`, as every read does, so the handler over PostgreSQL is
untouched; a database that sent no row or several fails the read, in
words (`Sql.Wrong.NotOne`).

**A read by key.** `query.first` is a `Sql.Reading db (Option row)`:
the first row or `None`. It sends the query as it is and takes the
first row of the answer, so the model and a database agree for every
query, not only one by key: with several rows the answer is one of
them and nothing says which (`Sql.Query.firstFrom`: it is one of the
query's rows; `firstNone`: `None` only when there are none). It does
not say "at most one": that is the table's key law
(`Sql.Table.sound`), not the read's. Not built: a `limit 1` in what is
sent, which would save reading rows that a by-key query never has.

**Laws.** An answer without a limit holds every row:
`Sql.Ordered.allowedAll` (beside `allowedFrom`, which is the other
half), `Sql.Ordered.allowedWhole` (what `Allows` says, opened: all the
rows, in an allowed order, as shown), and `allowedAll` for
`Sql.Query`, `Sql.Rows` and `Sql.From`, with `allowedFrom` for the
last two. What `holds` means, as equations to rewrite with:
`Sql.Column.isNullHolds`, `notNullHolds`, and for a column of `Nat`
`isHoldsNat`, `atLeastHoldsNat`, `atMostHoldsNat`,
`notAtLeastHoldsNat`, `notAtMostHoldsNat`; one-way forms
`isNullSound` and `isNullFinds`. A link's `matches`:
`Sql.Column.matchesSound` (rows that go together hold the same value,
for any stored type) and `matchesFinds` (the same value, not null, goes
together). From the trial into the list library:
`List.lengthFilterMapShrinks` (was `filterAfterMapShrinks`) beside
`lengthFilterLe`, and `List.sortedMap` beside `sortedCong`.

Left out: the `Nat` equations for `Int`, `Text` and `Option` columns
(an `Option` column's comparison is unknown on a null, so its law has a
condition); `first` on a join or an ordered read.

## A write that must find a row (`Sql/Existing.sw`, SW-8139)

A saved `delete` or `set` that matches no row answers `Ok`, so a handler
that wants a 404 had to read first, inside a transaction. Three ways to
say it in one statement, each as the handler that deletes a runner:

```stitchwort
-- 1. The write answers a count.
match (Runners.table.delete (.id) (Sql.is id)).saveCounting with
  | Ok 0 => noSuchRunner
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.conflict "has_finished" "…"

-- 2. An operation of its own beside `save`: whether there was a row.
match (Runners.table.delete (.id) (Sql.is id)).saveIfAny with
  | Ok True => Http.noContent
  | Ok False => noSuchRunner
  | Err _ => Http.refuse Status.conflict "has_finished" "…"

-- 3. A write that is refused when it finds nothing.
match (Runners.table.deleteExisting (.id) (Sql.is id)).save with
  | Ok _ => Http.noContent
  | Err (NoSuchRow _) => noSuchRunner
  | Err _ => Http.refuse Status.conflict "has_finished" "…"
```

All three read well for one step. The third is built, for what happens
past that.

- *Several steps.* `finish` marks a job and inserts its charge. A count
  of the whole write is never 0, since the insert counts one, and by the
  time a handler sees a count per step the insert has been saved. In the
  third the refusal is a clash like the others, so `then` takes back
  everything, and the step after the missing row is never sent.
- *A proof.* The first two add an answer to the ability, a function to
  the model that says what the count is, and a law between that and
  `apply`. A proof about a handler then needs two facts, that the write
  was saved and how many rows it changed. The third is a `Sql.Write`,
  so a proof splits on `apply` as before. In the `Ok` arm
  `deleteExistingSaved` gives the plain write's own law; the
  `NoSuchRow` arm left the state as it was, like every refusal.
- *What it leaves alone.* `save`, the ability, its handlers and the plain
  writes are unchanged. The third adds a constructor to `Sql.Clash`, so
  a `match` that lists every clash gains an arm.

What the third doesn't give is a number. Nothing has asked for one yet;
if something does, it is a new operation, and these stay.

**On the server.** The statements are the plain write's. The last step
has `noChange`, read from the count in the command's answer (`DELETE 0`),
so there is no `returning` and no row is sent back. PostgreSQL's
count for an update is "the number of rows updated, including matched rows
whose values did not change"
([UPDATE](https://www.postgresql.org/docs/current/sql-update.html)), which
is the model's: whether the condition is true of some row. A trigger can
change the count, and `Sql.verify` stops on one.

## A column the program reads and never writes (SW-8344)

**Status:** a proposal, nothing built. The probes are in
[sql-library/read-only/](sql-library/read-only/).

**Who meets them.**

| Kind | Who | What the model could say |
|---|---|---|
| Generated: `total bigint generated always as (price * count) stored` | whoever filters or orders by a value worked out from the row | all of it: the value depends on nothing but the row ("can only use immutable functions", nothing "other than the current row", [PostgreSQL](https://www.postgresql.org/docs/18/ddl-generated-columns.html)) |
| Filled by a default or a trigger: `updated_at` | many tables, but the program can write it: Ecto's `timestamps` are set by its repository ([Ecto](https://ecto.hexdocs.pm/3.14.1/Ecto.Schema.md)) | nothing: a trigger may write anything |
| Written by another service | tables two services share | nothing; and chapter 15's proofs already assume that nobody else writes the tables |

Only the first is worth a first version.

**What others do.** The column is a field of the record, and a write
leaves it out: Slick ("silently ignored", for `AutoInc`,
[queries](https://scala-slick.org/doc/stable/queries.html)), jOOQ
("simply ignored",
[readonly columns](https://www.jooq.org/doc/dev/manual/sql-building/column-expressions/readonly-columns/)),
Diesel (`skip_insertion`,
[Insertable](https://docs.rs/diesel_derives/latest/diesel_derives/derive.Insertable.html)),
Ecto (`writable: :never`, with `read_after_writes`). Quill leaves out
what `returningGenerated` answers
([writing queries](https://zio.dev/zio-quill/writing-queries/)). None of
them has a model to keep true. Here a value ignored without a word makes
a law false (design 2).

**Today**, with no change (`today.sw.txt`):

- To read it, don't: `def Order.total (order: Order): Nat := order.price
  * order.count`. It is true of every row, with nothing trusted.
- To filter or order by it in the database, an `Sql.Expr` put together by
  hand works, and `dear` below checks with one. Nothing checks that the
  column is there, and `audit` doesn't name the meaning as the author's
  word.
- SQL text is no way round. It is read against the schema, which leaves
  the column out: "no column total; the nearest is id". Nor does it take
  arithmetic.
- For a time, an ordinary column, written from `Clock.now ()`.

### Three designs

Each begins with `type Shop = { orders: List Order }`, and in 1 and 3
`Order` is the columns the program writes:

```
@[sql]
type Order = { id: Nat, price: Nat, count: Nat }

def Orders.table: Sql.Table Shop Order := Sql.table .orders (key := .id) |> .withMade .id
```

**1. Beside the record, with what it means** (`worked.sw.txt`).

```
def Orders.total: Sql.Expr Order Nat :=
  Orders.table.workedOut Schema.current "total" "(price * count)" (order => order.price * order.count)

def dear (least: Nat): Sql.Ordered Shop Order Bill :=
  Orders.table.all
    |> .whereThat (Orders.total.passes (Sql.atLeast least))
    |> .ordered Orders.total.descending
    |> .select (Sql.Choice.of ((id total: Nat) => { id, total }) |> .with (Sql.the .id) |> .with Orders.total)
```

An add gives an `Order`, and a read gives an `Order`; the total is chosen
beside it. The formula's text is compared with the schema's when the file
is checked, so a migration that changes it stops the build at this line:
"orders.total is (price * count) in the schema and (price + count) here".

**2. In the record, filled in by the library** (`inside.sw.txt`).

```
@[sql]
type Order = { id: Nat, price: Nat, count: Nat, total: Nat }

def Orders.table: Sql.Table Shop Order :=
  Sql.table .orders (key := .id) |> .withMade .id |> .withWorkedOut .total (order => order.price * order.count)

def book (price count: Nat): Sql.Add Shop := Orders.table.add (id => { id, price, count, total = 0 })
```

A read gives the total with the row. An add has to give one too, which is
thrown away.

**3. Beside the record, with no meaning** (`beside.sw.txt`). For a
default, a trigger or another service.

```
def Orders.touched: Sql.Seen Order Instant := Sql.seen "touched" (such := Instant.epoch)

def touchedOf (id: Nat): Sql.Reading Shop (List (Order, Instant)) :=
  Orders.table.all |> .whereIs .id id |> .beside Orders.touched
```

On the model the value comes from the `Way`, as an order or a made number
does, and may be anything.

| | 1. Beside, with a meaning | 2. In the record | 3. Beside, any value |
|---|---|---|---|
| The model says | the function of the row; the state doesn't hold it | the state holds it; every write fills it | whatever the `Way` says, afresh at each read |
| Can be proved | of every state: what `dear` finds is in the table and comes to `least` or more (`dearIsDear`) | the same, but only with a rule that every row's total is right, which every write must be shown to keep | the rows are the query's, whatever the values (`besideRows`) |
| Mustn't be | nothing false, if the function is the formula. That is the author's word | "a read gives the row that was added": 0 was given, 6 is read | anything about the value, even that two reads agree |
| Laws | none change | `insertSaved`, `insertRows`, `changeSaved`, `setSaved` and `Made.insertSaved` speak of the filled row; `insertRefusal` too | none change; `Sql.Way` gains a field |
| The start compares | the column is generated, with its formula, kind and nulls | the same | the column's kind and nulls. A trigger is a stop today, and would become a note only if it writes nothing but such columns, which a catalogue can't show |

A fourth idea, the value kept in the model and never written there, is
wrong. "Setting the price leaves `touched` as it was" is then a theorem
(`kept-in-the-model.sw.txt`), and the trigger is there to break it.

### Recommended: design 1, small, and the others not

It adds one thing an author can't do soundly now, which is to filter and
order by the column. No law changes. The cost is one more thing believed:
that the function means the formula. Where the two can part:

- `price - discount` is 0 on a `Nat` and negative in PostgreSQL;
- `lower(name)` depends on the database's collation;
- a product past `bigint` is an error there ("bigint out of range", tried
  on 18.6), so a row the model saves is a 500. The start already notes
  that of a generated column.

So `audit` must name it, as it names the meaning of an SQL text.

**Stages.**

1. `Sql.Schema.Table` gains `generated: List Sql.Schema.Generated := []`
   (name, kind, nulls, formula), apart from `columns`, so a table that
   ignores it fits as before. The `schema` command writes it; its
   catalogue query reads the formula already. `Sql.verify` compares it.
   PostgreSQL says such a column may be null even when all it is made of
   can't be, so the fault for a `Nat` says to add `not null`.
2. `table.workedOut`, about 25 lines in the probe with its faults, and
   the comparison laws for an `Sql.Expr` (today's are for a field; the
   probe's `dearMeans` is one, by `cases`).
3. `audit` names the meaning. The guide, and the `schema` command's
   advice, which today says only to work the value out in the program.

1 and 3 touch what is compared and what is trusted, so they are for
review.

**Left out.** The column of a join's side; a generated column that is
unique, in the key or refers to a table (a stop, or no table fits, as
now); reading the formula in Stitchwort to check the function against it;
and design 3, until a program needs a value that only a trigger or
another service can write. For a time of the last change, drop the
trigger and write it from the clock.

## Searching a text, and one of several values (`Sql/Search.sw`, SW-8450)

`Sql.contains`, `Sql.startsWith`, the two ignoring case, `Sql.isIgnoringCase`
and `Sql.isIn` came from the seventh trial, whose author wrote the first by
hand and the last as a chain of `or`s. The names are provisional: they read
beside `Sql.is`, `.where .name (Sql.contains "ada")`.

**Contains.** `strpos(x collate "C", $1) > 0`, not `like`, so that `%`, `_`
and `\` need no care. `collate "C"` makes it compare bytes, which in UTF-8 is
comparing characters. Without it, on a column with a nondeterministic
collation, PostgreSQL 17.11 answers "nondeterministic collations are not
supported for substring searches".

**Ignoring case.** The choices:

| | What it does | Why not |
|---|---|---|
| `lower(x)`, `ilike` | "according to the rules of the database's locale" ([lower](https://www.postgresql.org/docs/18/functions-string.html)), "according to the active locale" ([ilike](https://www.postgresql.org/docs/18/functions-matching.html)) | the model doesn't know the locale. In the C locale only A to Z are letters |
| `lower(x collate "pg_c_utf8")`, or `casefold` | Unicode's simple case mapping, "stable within a PostgreSQL major version" ([collations](https://www.postgresql.org/docs/18/collation.html)) | the model would need each version's table, and the builtin provider is [new in 17](https://www.postgresql.org/docs/17/release-17.html) |
| a folded column that the program stores | one table, ours | every write must fill it, and every table to be searched needs one. Still the way to an index, and to a unique name ignoring case |
| **our folding, sent with the search** | `translate(x collate "C", $1, $2)`, which replaces one character by another and asks no locale | nothing kept it out |

The table is Unicode 17.0's simple case folding ([CaseFolding.txt](https://www.unicode.org/Public/17.0.0/ucd/CaseFolding.txt),
status C and S), as `Text.foldCase`. Its 1,512 pairs are not all sent: only
the letters that fold to one in the text looked for, a few for each. That is
enough. A character of the column that isn't changed, though the full table
would change it, folds to a character that the text looked for doesn't have;
and it isn't itself in that text, whose characters are all folded.
`Sql/SearchLaws.sw` proves it, for all three searches and every text
(`Sql.foldedForContains`, `foldedForStartsWith`, `foldedForIs`), given that
`translate` does what its page says.

So the model and the database say the same for every text, and theorems know
the answer in full. What it doesn't do is in the doc of `Text.foldCase`: `ß`
is not `ss`, the Turkish `İ` and `ı` are themselves, and accents count.
If the table is ever taken from a later Unicode, a folded text that a program
stored may need to be stored again, for letters that Unicode added since.

**One of several.** `x = any($1::bigint[])`, the values as one array in text
form. No limit is needed: 70,000 were compared, more than a statement can have
parameters. [An array of none gives false](https://www.postgresql.org/docs/18/functions-comparisons.html),
for a null too. A `None` among the values is sent as `or null` outside the
array, since [`array_nulls`](https://www.postgresql.org/docs/18/arrays.html)
can make `NULL` inside one a text.

**Compared** on PostgreSQL 18.7 and 17.11 (`task test:postgres`), in the C
locale and an ICU one: all 1,512 pairs, and names made of quotes, wildcards,
emoji, combining accents, right-to-left letters and both cases of seven
scripts. A library broken on purpose, in the folding and in the array's
quoting, was found each time.

## A row put in, new or not (`Sql/InsertOrChange.sw`, SW-8716)

A sync writes each item of somebody else's list, whether it met the item
before or not. `insert` refuses the second time and `change` does nothing the
first. Trial 12 wrote a delete and an insert in one: two statements for each
row at every sync, `StillUsed` as soon as another table refers to the row, and
most of a proof's 115 lines (docs/reviews/SW-8713-trial-12-in-step.md).

```stitchwort
Refunds.table.insertOrChange refund   -- a Sql.Write, saved, joined and refused as the others are
```

**The name** is provisional. `insertOrChange` is made of the two writes it is
one or the other of, and is found by who looks for either. The second choice
is `upsert`, which people who know SQL search for; its doc has the SQL.
`put` can't be: it is a field of `Sql.Table`, how the model's rows are
replaced. `Map.insert` replaces, and `Table.insert` refuses, so `insert` with
another word beside it was out too.

**Which key.** The table's own, `on conflict (key columns) do update`, of
however many columns. PostgreSQL
[infers](https://www.postgresql.org/docs/18/sql-insert.html) from the columns
the unique index that has exactly those. It must not be deferrable, which
`Sql.verify` stops on already. A clash on *another* unique column is a 23505
from the same statement, so it is asked for first, as `change` does
(`Sql.Table.blocking`: another row with that value), and is `Taken`. A key
column isn't in the `set`, since it would be set to what it is. A table that
is all key gets `do nothing`.

**Refused before sending,** by the rules of `insert`:

- *A number the database makes* (`withMade`): `IsMade`, whatever the key is.
  PostgreSQL refuses to be given one (428C9), and a row that has its number
  was there before, so `add` and `change` say all there is to say.
- *Defaults.* Every column of the row is sent, so none is used. A column that
  the database has and the row type hasn't keeps its value in a row that was
  there, and gets its default in a new one. (Delete and insert loses it.)
- *Versions.* The library has none; a table with one would want a refusal
  here, since the caller hasn't read the row.

**What it returns: nothing.** The command's answer is `INSERT 0 1` in both
cases ("the number of rows inserted or updated"). PostgreSQL 18 can say it:
`returning old.id is null`, since old values are null for a new row. 17 has no
documented way. It would also need a write that answers something, as
`Sql.Add` does, with a law for the answer. Who needs to know reads first in
the same transaction.

**Two at once.** The documents promise "an atomic INSERT or UPDATE outcome …
even under high concurrency", and in Read Committed the update may touch a row
that the statement can't see. They
[don't say](https://www.postgresql.org/docs/18/transaction-iso.html) what
happens above that level, so it was run on 18.6 (table below): serializable
answers 40001 for a key saved unseen, exactly as for `do nothing`, and the
handler runs the transaction again (rules 6 to 8 of
docs/reviews/serializable-rerun.md). An unseen row with the same value in
another unique column is a 23505, though it was asked for; the handler knows
that the write asked (`Sql.Live.asksTaken`) and runs it again. So nothing in
the handler had to change.

**On the model** the new row goes in front and any row with its key goes out:
`[new, ..rows.filter (table.isOther new)]`. The order of a model's rows means
nothing. This form, and not a replacement in place, has laws that need nothing
known of the rows before.

**The laws** (`Sql/InsertOrChangeLaws.sw`):

| Law | In words |
|---|---|
| `insertOrChangeSaved`, `Rows`, `Row`, `Keeps` | the row is there, the rows with another key are as they were, and no others; other tables are untouched |
| `insertOrChangeKeyed`, `Checked`, `Intact`, `Keeps.insertOrChange` | what the table declares stays true, so `Sql.Write.Keeps.step` takes it |
| `insertOrChangeSucceeds`, `insertOrChangeSaves` | saved, when no other row has its unique values and its references are there; the short one is for a table with only a key |
| `insertOrChangeStillThere` | rows that point at the table's key don't stand in the way |
| `insertOrChangeTwice` | saved twice is saved once: the second answers `Ok` with the same state |
| `putAllInTwice` | the same for the rows that a list leaves, each of them saved, with one key in it twice too |

`Sql.Write.thenSaves`, which the trial missed as well, is beside `thenSaved`:
two writes joined are saved when each is.

**A list in one statement: not now.** One key twice in it is an error in
PostgreSQL (21000, "cannot affect row a second time"), so it would need a
rule for such a list, limits (65,535 parameters), and an answer to one bad
row among many. A loop costs a round trip for each row.
Nothing has asked for more yet.

**Not done:** a row that is as it was is written again all the same. `where …
is distinct from …` on the update would spare the table and its log that, for
a statement twice as long.

**Run on PostgreSQL 18.6**, two sessions in psql, the second saving between
the first's snapshot and its write:

| The first writes | Level | Answer |
|---|---|---|
| `do update`, the key saved unseen | serializable | 40001 |
| `do update`, the key saved unseen | read committed | updates the unseen row |
| `do nothing`, the key saved unseen | serializable | 40001 |
| `do update`, the row changed unseen | serializable | 40001 |
| `do update`, another unique value saved unseen | serializable | 23505 |
| `do update`, a deferrable key | any | 55000 |

**Compared** by the library's own programs, which now draw this write too:
`postgres-conformance/agreement.sw` (12 fixed cases, among them a row with
events, another row's tracking and values that can't be held, and six
generated kinds, keys of two columns and tables with checks) had no
difference but the one known, in the C locale and an ICU one. With the
question before the insert taken out on purpose it had four.
`sql-over-postgres/race.sw`, four sessions after the same keys, had an order
of the transactions for every one of its 300 rounds, 229 of these writes among
them.

**Trial 12 with it:** its `put` is `Refunds.table.insertOrChange row`, and
its proof that a second sync changes nothing went from 115 lines to 31, with
the statement as it was.

## Why a value can't be held (`Sql.Unheld`, SW-8731)

A log said `CantHold "refunds" "status"`, and nobody could tell what was wrong
with the row. The clash arises in one place, the library, before anything is
sent: a server that refuses a value itself (22003, 22021) is a failure, not a
clash. These are the values:

| Reason | The value | Where it is found |
|---|---|---|
| `OutsideBigint` | a `Nat` or `Int` outside `bigint` | `Sql.Plain.ofNat`, `.ofInt` |
| `HasU0000` | a text with U+0000, or a word with it | `Sql.Plain.ofText`, `Spelling.plain`, `Spelling.Open.plain` |
| `OutsideYears` | a moment or a day outside the years 1 to 9999 | `Sql.Plain.ofInstant`, `.ofDate` |
| `WordOfAnother word` | `Other "pending"` | `Spelling.Open.plain` |
| `OwnRule rule` | what a type of the program's own refuses | its `Sql.Plain` or `Sql.Stored` |

**The type says it.** `Sql.Plain` and `Sql.Stored` had `fits: a → Bool`. They
have `unheld: a → Option Sql.Unheld` in its place, `fits` is worked out from it,
and `CantHold` has the reason as a third field. So a value is refused exactly
when there is a reason. The model, an add whose number is known late, and the
connection read the one function, and give the same clash.

Weighed against it:

- **Worked out when the clash is shown.** The clash would have to hold the
  value, which may be private, and which a program could then log by accident.
- **Worked out from the value that would be sent.** `Other "pending"` is sent
  as a text with U+0000 in front, and so is a plain text that begins so: the
  first would be taken for the second, or somebody's text shown as a word.
- **A `Text`.** A program can't match on it, and a test would repeat a sentence.
- **`fits` kept, and a reason beside it.** The two could disagree.

**What is shown.** The value never is, as with `Sql.Wrong`. `WordOfAnother` has
the word, which is one the program lists. `"${clash}"` has the reason in words;
inside another value, and in a test that fails, the clash is shown as source,
`CantHold "refunds" "status" (WordOfAnother "pending")`.

**Not reached:** the name of the constructor whose word it is (`Pending`) and of
the spelling (`Status.spelling`). A `Spelling.Open` knows its values and
their words, and no names. The line says "the word of another value" and "the
spelling's `read`".
