# `@[sql]`: a record's columns, from its declaration

**Status:** built (SW-8065, 24 December 2026), on calls that are
provisional. Matt has approved exploring `@[sql]` (D4220): a mark on the
record that supplies the columns, with writing them by hand still possible.
The answers to questions 1 to 3 (D4221 to D4223) are the orchestrator's
provisional calls, taken so that the work could go on, and Matt may change
any of them. Question 4 (D4224) is not decided and nothing of it is built.
**[run]** means checked with this branch's compiler.

A database table is described in Stitchwort by a value, `Jobs.table`. It
says what the table is called, where its rows are in the *model* (the plain
record that tests and theorems use in place of a database), its columns and
its key. The columns were the hardest part to read. They repeat the record.

## 1. Before and after

The guide's workshop, before:

```
type Job = { id: Nat, bike: Text, owner: Text, done: Bool }
type Charge = { job: Nat, pence: Nat }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id bike owner done => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done))
    (key := (.id))
    |> .withMade (.id)
    |> .withReferrer Shop.chargeOf

def Charges.table: Sql.Table Shop Charge :=
  Sql.table "charges"
    (.charges)
    (Sql.Shape.of (job pence => { job, pence }) |> .with (.job) |> .with (.pence))
    (key := (.job))
    |> .withReference Shop.chargeOf
```

After **[run]**:

```
@[sql]
type Job = { id: Nat, bike: Text, owner: Text, done: Bool }

@[sql]
type Charge = { job: Nat, pence: Nat }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table .jobs (key := .id) |> .withMade .id |> .referredToBy Shop.chargeOf

def Charges.table: Sql.Table Shop Charge := Sql.table .charges (key := .job) |> .refersBy Shop.chargeOf
```

With links and a column that may be null (`docs/reviews/library-loans`); its
table was 13 lines:

```
@[sql]
type Loan = { id: Nat, book: Nat, reader: Nat, lent: Nat, due: Nat, returned: Option Nat }

def Loans.table: Sql.Table Library Loan :=
  Sql.table .loans (key := .id) |> .refersBy Library.ofBook |> .refersBy Library.borrower
```

By hand, for a record that isn't marked, or that holds a record whose fields
are columns of this table **[run]**:

```
def Parcels.table: Sql.Table Depot Parcel :=
  Sql.table .parcels (key := .id)
    [columns := Sql.Shape.of (id grams => { id, weight = { grams } }) |> .with .id |> .with .weight.grams |> .columns]
```

A model that is no record, or a key of several columns, is the record
`{ name, shape, key, … }: Sql.Table`, as before.

**A renamed column.** The mark can't make one: each column is called what
its field is. Columns by hand can (`.withColumn { Sql.column .bike | name =
"bike_name" }`). The table is accepted where it is written, and
`table.faults schema` has a fault that names the column and the field, so
the theorem that ties the table to the schema can't be proved, and
`Sql.overPostgres` stops at the start when it is given the table. A program
that does neither gets PostgreSQL's own refusal, as before.

## 2. How it works

`@[json]` couldn't be reused. The compiler had one kind of mark, listed in
its own source: it writes a *description*, which turns a value into untyped
data and back. A column needs the typed field itself (`.owner`, which reads
and replaces it), and nothing recovers that from the description. Libraries
declaring marks was decided (D4171, D4175) but not built.

So there is a second kind, about 380 lines of compiler with its comments,
declared in std:

```
@[mark "sql", mark.help "a column holds one value: …"]
interface Sql.Columns (row: Type) = { shape: Sql.Shape row row, whole: Sql.Shape.Whole row shape.again }
```

The compiler gives the record's fields, one at a time, to three ordinary
functions beside the interface: `begin`, `field` and `finish`. It knows
nothing of SQL: `mark.help` is what the library adds to the error about a
field that doesn't fit. For now only std may write `@[mark]`, and a mark so declared
has no options and needs no import. The spelling is the one
[declaring-marks.md](declaring-marks.md) recommends, which is still an open
question there (SW-7742).

The marked table equals the one written by hand, by computing
(`examples/accept/sql-mark.sw`), so every theorem about one holds of the
other. It won't have the same hash, since its term is made otherwise (not
measured). Checking costs the same: 20 tables of six columns took 0.93 s of processor time
marked and 0.91 s by hand, of which about 0.8 s is there with no table, so
about 6 ms a table either way (three runs each).

## 3. Recommendations

**A column named differently from its field: `@[sql.name "created_at"]`,
and never `@[json.name]`.** The two names have different owners. The JSON
name belongs to the service's callers and the column's to the database, and
renaming one must not rename the other. Each mark already keeps to its own
attributes. If a name is wrong, the theorem that compares the table with the
schema (`jobsFit`) fails.

It isn't built, because the library can't rename a column yet, even
by hand. A condition takes the column's name from the field, not from the
table. A shape that calls `.bike` `bike_name` checks today, and its query is
sent as `select "id", "bike_name" … where "bike" = $1` **[run]**. The names
have to come from the table wherever a statement is written, which is the
largest piece left. It is worth it: a database that exists already has names
like `created_at`.

**Which types are columns: those with a `Sql.Stored`, as now.** `Text`,
`Nat`, `Int`, `Bool`, `Instant`, `Date`, and an `Option` of one where the
column may be null. Whatever the field, the mark asks no more than writing
the column by hand did.

| Field | At first | Now |
|---|---|---|
| A list, a pair | Refused at the field's type: "no `Sql.Stored` instance for `List Nat`" | `E-MARK-FIELD` at the same place: "`Runner` is marked `@[sql]`, and its field `times` doesn't fit: no `Sql.Stored` instance for `List Nat`", with what a column may hold and "Give a list a table of its own that refers to this one" |
| A record | The same error | The same words, with "put a record's fields in this record". The mark doesn't flatten it, which would invent column names |
| The author's own type (`Status`, `JobId = new Nat`) | Works once it has a `Sql.Stored`, seven parts by hand | `Sql.Stored.through` makes `JobId`'s in one line |
| A proof (`inOrder: lent ≤ due`) | Refused: "a fact about the others", with a way out | Keep. A row is made from whatever the columns hold, so nothing proves the fact. The way out is a type that holds the fact, whose `Sql.Stored` refuses to read a bad value |
| A field with a default | A column like any other; the default is for Stitchwort code | Keep, and say so in the guide. It is not the database's default |

**`key`, `made`, `unique` and links stay in the table.** On the fields it
would look like this:

```
@[sql]
type Job = { @[sql.key, sql.made] id: Nat, @[sql.unique] ticket: Text, owner: Text }
```

For a first reading this has a point: it is how `create table` looks. But a
key belongs to a table, not to a record, so two tables of one record could
not differ. A key of two columns has no field to stand on. A link names
another table, so it would stay outside, and the reader would look in two
places. In the table, one short definition answers every question but "what
are the columns?", and the record answers that one.

**Two tables, one record.** Two tables of the same record, `jobs` and
`archived_jobs`, share the mark and differ in name, place and key. The
columns can hardly differ: every table must hold the whole record, or a row
read back would lack a field. For the same reason a table of *part* of a
record is refused even by hand ("`note` is given `""`") **[run]**; it is a
smaller record of its own. By hand remains for flattened records. The two
forms sit side by side under one name if the columns are an argument that is
found when left out **[run]**:

```
Sql.table .jobs (key := .id)                                             -- the mark's
Sql.table .parcels (key := .id) [columns := Sql.Shape.of … |> .columns]   -- by hand
```

**Both marks: `@[json, sql]`.** It reads well **[run]**:

```
@[json, sql]
type Club = { @[json.digits] id: Nat, @[json.name "clubName"] name: Text }
```

One thing jars. JSON refuses a plain `Nat` and suggests `SafeNat`, which is
was no column; now `SafeNat` and `SafeInt` are. Often
the two should be separate records all the same, since a column added for
the database would otherwise be sent to every caller. The guide should show
that first.

## 4. What was hard to read in the rest

All but the renaming of `withMade` are built.

**`(.jobs)` and `(.id)`.** *Drop the brackets.* They aren't needed: `.jobs`,
`(key := .id)` and `.whereIs .id id` check today, and the formatter leaves
them. The guide should write them bare, and introduce `.id` once as "the
field `id`".

**The table's name, said twice.** *Take it from the place.* `.jobs` knows it
is called `jobs`, so `Sql.table .jobs (key := .id)` is enough, with
`(name := "job_list")` where the database's name differs.

**`Sql.link`'s six arguments.** Two are names that the places know. *Leave
them out*, and *name the two at the far end*:

```
def Shop.chargeOf := Sql.link "charges" (.charges) (.job) "jobs" (.jobs) (.id)      -- now
def Shop.chargeOf := Sql.link .charges .job (to := .jobs) (key := .id)              -- proposed, and built
```

"From `charges`, by `job`, to `jobs`, whose key is `id`." The two links are
equal by computing.

**`withReference` and `withReferrer`.** They differ by two letters and say
which end of the link this table is. *Say it as a sentence:*
`|> .refersBy Shop.chargeOf` on charges, `|> .referredToBy Shop.chargeOf` on
jobs. Saying a link only once would be better still. I found no way: each
table is defined with the link, so the link can't be made from the tables.

**The `|>` steps.** *Keep them.* Each is one fact, and a table with none has
none. The other idea, arguments with defaults (`(made := Some .id)
(referredBy := [Shop.chargeOf.back])`), works but reads worse. `withMade`
could say who makes it: `.numberedByDatabase .id`.

All of it together:

```
def Shop.chargeOf: Sql.Link Shop Charge Job := Sql.link .charges .job (to := .jobs) (key := .id)

def Jobs.table: Sql.Table Shop Job :=
  Sql.table .jobs (key := .id) |> .withMade .id |> .referredToBy Shop.chargeOf

def Charges.table: Sql.Table Shop Charge :=
  Sql.table .charges (key := .job) |> .refersBy Shop.chargeOf
```

## 5. Questions for Matt

Q1 to Q3 were built on provisional calls, which are the recommendations;
they are still Matt's to change.

- **Q1 (D4221): which form is called `Sql.table`?** Provisional: the marked
  one, with columns by hand as its `[columns := …]`. The record form stays.
- **Q2 (D4222): do the tables' names come from the model's fields?**
  Provisional: yes, in `Sql.table` and `Sql.link`, with `(name := "…")` for
  one that differs (and a link's `(toName := "…")` for its far end).
- **Q3 (D4223): `refersBy` and `referredToBy`** for `withReference` and
  `withReferrer`? Provisional: yes.
- **Q4 (D4224), not decided: build `@[sql.name "…"]`**, independent of `@[json.name]`? It means
  changing how the library names columns in every statement. [rec: yes]

### If the answer to Q4 is yes: how names would come from the table

**Where a column's name comes from now.** Five things take it from the
table's shape: the list after `select`, an insert's columns, the columns a
whole-row change sets, the reading of whole rows, and the comparison of
columns with the schema. Everything else makes it from the field
(`Sql.column`), often as finished text before any table is in sight:
conditions, orders, groups, totals, chosen columns, `Sql.to`, keys, unique
and made columns, and links. So a column with another name than its field's
gets two names. SW-8245's small fix stops such a table when it is compared
with the schema and when the service starts.

**What would change.**

- *A column keeps its field.* `Sql.Column` and `Sql.Field` hold the name in
  the database and the field's (`path`, `weight.grams` for a field of a
  field). `{ Sql.column .bike | name = "bike_name" }` in the shape is the
  renamed column; `@[sql.name "bike_name"]` would write it.
- *SQL waits for the names.* A condition, a value, an order and a total hold
  a function from the names to SQL (`Sql.Names`: how to write a field of
  this row, of a join's left row and of its right row). The query, join or
  table they are given to supplies its shape's names. A program that writes
  `.where .bike (Sql.is x)` stays as it is.
- *Keys, unique and made columns and changes* are looked up in the table's
  shape where the statement is made.
- *An answer is called as the fields are.* A chosen column is sent as
  `"slips"."bike_name" as "bike"`. `Sql.From.selectReadBack` and
  `Sql.From.groupReadBack` speak of the field's column, so they keep their
  statements.
- *A renamed column has its table in front.* `order by "b"` means the
  answer's `b` before the table's. With the field `a` in a column `b` and
  the field `b` in a column `c`, a bare name would sort by the wrong one.

**Links are the exception.** A link sees neither table, and
`Sql.Query.leftJoinReadBack` is about `on.absent`, which has only the link's
own name to look for. So a renamed column is named in the link too:

```
def Jobs.bike: Sql.Column Job Nat := { Sql.column .bike | name = "bike_id" }
def Shop.bikeOf := { Sql.link .jobs .bike (to := .bikes) (key := .id) | column = Jobs.bike.field }
```

A link that leaves it out is a fault when the tables are compared with the
schema. In a program that skips the comparison, PostgreSQL refuses the
statement, since it has no such column. If the tables are marked, a link
could find the names from the rows' types, which I haven't tried.

**What it costs an author.** Only somebody who writes these by hand notices:
a `Sql.Column` needs its `path`, and a `Sql.Condition`'s `pieces` is a
function of the names. Nothing in the repository outside std does either.

**How far it is.** It is written, on the branch `lane/SW-8245-names`, not
finished and not for merging. `Sql`, `Join`, `Totals`, `Made`, `Laws`,
`JoinLaws` and `MadeLaws` check with no law's statement changed and no
condition added. A table with a renamed column sends one name in the insert,
`set`, whole-row change and chosen-column statements I looked at. Left to do:
check `Schema`, `ExistingLaws`, `Written`, the examples and the guide; replace
the small fix's fault, which refuses every renamed column, by one for a link
that misses the name; tests of the two swapped names; a real PostgreSQL
through every kind of statement; and the attribute.

**Where that branch stands (SW-8669, 26 December 2026).** `@[sql.names
"snake_case"]` needs the same work first: without it every table it renames
is a fault (`Sql.table` in `Sql.sw`). Conditions, orders, groups, totals,
keys, unique and made columns and links take their names from the field.
The branch (e62ad220da) conflicts with main in `Sql`, `Join`, `Totals`,
`Made` and `ExistingLaws`. Newer than it, and not examined: `Paging`,
`PagingKeys`, `Search`, `Keyed`, `KeyedWrites`, `First`, `FindsOne`,
`Steps` and most of `Verify`, `Migrate` and `Totals`.

## 6. What is left

Q4, if it is wanted: the rest of the branch above, and the attribute (a
declared mark's first option). About 45 minutes of my own time.

`Sql.Stored.through`, and `SafeNat` and `SafeInt` as columns, are SW-8246.
Marks declared outside std, with their imports and options, are SW-7742's
and not counted.
