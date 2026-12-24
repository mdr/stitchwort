# A typed layer over a database, for Stitchwort services

**Status:** 23 December 2026, SW-7770. A paper lane: planning only, nothing
in the compiler or std changed. It sits on top of
[postgres.md](postgres.md) (the client and the `Sql` ability, not built
yet) and plans the stages after it. The samples: `pipes.sw` (design C on a
model), `model.sw` (a fake with a unique key and a reference),
`columns-record.sw`, `schema.sw`, and two refused programs kept as `.txt`;
run each with `stitchwort test FILE` or `check FILE`.

How claims are marked: **[run]** checked or run tonight with the compiler
of tonight's `main`, on the samples in [typed-database/](typed-database/);
**[read]** read in this repository; **[web]** read tonight on the page
cited, through research agents that summarise pages (spot-check a quote
before repeating it in public); **[guess]** my reasoning or estimate.
**Decided** means Matt has decided it; **proposal** means it is mine.

## 0. The page that stands alone

**The problem.** A program and its database each hold a copy of the same
facts: which tables there are, which columns, which may be null, which
values may not repeat. Nothing keeps the two copies the same, so a
misspelt column, a null nobody expected or a tracking code used twice is
found by a customer. A compiler can catch some of these outright (data
getting into a statement's text, a null read as a number, two kinds of id
mixed up), and can catch the rest *if* it is given a copy of the schema to
compare with. What it can never see is the data, or what other
transactions are doing.

**The designs, from least to most**, on one service (parcels, couriers,
delivery events) and the same five tasks (§2):

| | What you write | What it catches before the program runs |
|---|---|---|
| A. SQL with typed holes | `Sql.query "select … where owner = ${owner}"`, rows read into a marked record | injection; nulls; a row that doesn't fit is an error at the edge, at run time |
| B. Tables described | the same, plus `Table.find id`, `Table.insert parcel` for a marked type that names its table, key and unique columns | also: the type against the schema (a theorem, §3); a clash on a unique key is a value in the type, not an exception |
| C. Queries with pipes | `Parcels.all \|> .where (Parcels.owner.is owner) \|> .join …` | also: every column name and type in a query; the query runs on a fake with no SQL engine |
| D. Tracked objects (an ORM) | `Session.load`, change, `Session.save` | nothing more than B; hides when the database is asked |

**The recommendation** (proposal).

1. *Build A, then B. Design B so that C can sit on it later. Never D.*
   A is postgres.md's design and its stage 4; B adds three attributes and
   four functions to it, and with them three of the five tasks need no
   SQL. C is the best to use but costs the most and needs one thing the
   language lacks (a field as a value, §7); it should wait for a real
   service with enough queries to show what it must express.
2. *The schema's truth is the migration files, as SQL.* A command applies
   them to a scratch database and writes what it finds as a Stitchwort
   source file of plain data. The program's types are then compared with
   that file by a theorem the compiler decides: a stale type is a compile
   error, with no database at build time **[run: schema.sw]**. At start
   the service asks the real database one question, whether it matches
   the same file, and refuses to serve if not.
3. *Null is `Option`, a key is its own type, a unique key shapes the
   function's type, a check is a proof field.* A proof field such as
   `Weight`'s survives a round trip because reading proves it again: a
   row that breaks it is an error at the edge, never a value with a false
   proof **[run, for JSON today]**.
4. *Tests use both a fake and a real Postgres, for different things.*
   Service logic runs on a fake that is honest about keys and transactions
   **[run: model.sw]**. Whether a statement is right SQL can only be
   learned from Postgres, in a command outside `test`.
5. *What is worth proving* is short (§6): no value reaches a statement's
   text; reading undoes writing; the fake keeps its constraints; and, with
   C, a query's rows satisfy its conditions **[run: `Query.whereSound`]**.
   None of it says Postgres agrees with the model. That is tested, not
   proved.

**The first stage** is small and useful alone: the `row` mark, so a query's
rows are read into a record by column name (postgres.md's stage 4, 4 to 6
lane-hours **[guess]**). It needs the client (postgres.md stages 1 and 2)
or just its fake.

**Questions for Matt** (§8): where the schema's truth lives; and whether
pipe queries (C) are a goal now or after a first real service.

## 1. What goes wrong between a program and its database

Each row is a way the two disagree, where it is found today in a typical
service, and the earliest a compiler could find it.

| # | What goes wrong | Example | Earliest it can be caught |
|---|---|---|---|
| 1 | A request's data becomes part of the statement | a postcode of `'); drop table parcels; --` | compile time, by types alone (postgres.md §2) **[run, there]** |
| 2 | A statement isn't valid SQL, or names a column that isn't there | `select ownr from parcels` | compile time *with a copy of the schema*; else the first run |
| 3 | A value of the wrong type goes in or comes out | a `ParcelId` where a `CourierId` belongs; text read as a number | compile time for ids (new types); with a schema copy for columns |
| 4 | A null where the program expected a value | `courier` is null until a courier is assigned; a left join | compile time, if nullable columns must be `Option` and the schema copy says which are |
| 5 | The schema moved and the program didn't (or the reverse) | a migration renamed `grams`; yesterday's build is still serving | compile time against the copy; at start against the live database |
| 6 | A constraint refuses a write, and the program treats it as a crash | the same tracking code booked twice | compile time can make the clash part of the function's type, so it can't be ignored |
| 7 | A value the program's types forbid is in the table | `grams = 0`, written by another program | never at compile time; at the read, as an error naming the column |
| 8 | Half of a change is saved | parcel marked delivered, event not written | by construction: a transaction scope that commits only on return (postgres.md §5) |
| 9 | Two requests interleave | both read `status = Out`, both write | not by a compiler. Postgres's default level lets "two successive `SELECT` commands … see different data" **[web: transaction-iso.html]** |
| 10 | The database is slow, down, or answers late | | not by a compiler; time limits and the pool (postgres.md stage 5) |
| 11 | A query is correct and too slow | a missing index; one query per row in a loop | not by a compiler; a query per row is at least visible, since every database call is an ability on an arrow (decided) |

So a compiler alone settles 1, 3 (ids), 6 and 8. With a schema copy it
also settles 2, 3, 4 and 5. Rows 7 and 9 to 11 need run-time checks, tests
or care. Every design below is a different trade between how much of 2 to
5 is caught and how much of SQL can still be said.

## 2. Four designs, five tasks

The service:

```
type Status = | Booked | Out | Delivered

type Parcel = {
  tracking: Text,              -- no two parcels share one
  owner: UserId,
  postcode: Text,
  weight: Weight,              -- { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }
  courier: Option CourierId,   -- none until one is assigned
  status: Status
}
type Courier = { name: Text }
type Event = { parcel: ParcelId, at: Instant, kind: Status, note: Option Text }
```

The tasks: **(1)** a parcel by id; **(2)** an owner's parcels over a
weight; **(3)** parcels out for delivery with their courier's name;
**(4)** book a parcel, whose tracking code may be taken; **(5)** mark a
parcel delivered and record the event, both or neither.

None of the code in this section was run as written: it needs the `row`
mark, statement literals and the client, none of which exist. What stands
behind each design is said under it.

### A. SQL text with typed holes, rows read by description

postgres.md's design, with its `row` mark (**decided:** marks, D4171 and
D4175; descriptions and no macros, D4169).

```
@[row]
type Parcel = { tracking: Text, owner: UserId, postcode: Text, weight: Weight,
                courier: Option CourierId, status: Status }

@[row]
type OnTheVan = { tracking: Text, postcode: Text, courierName: Text }

def find (id: ParcelId): {Sql, Throw Sql.Error} Option Parcel :=
  Sql.optional "select ${Sql.columns Parcel} from parcels where id = ${id}"

def heavyOf (owner: UserId) (grams: Nat): {Sql, Throw Sql.Error} List Parcel :=
  Sql.query "select ${Sql.columns Parcel} from parcels where owner = ${owner} and weight >= ${grams} order by id"

def onTheVan: {Sql, Throw Sql.Error} List OnTheVan :=
  Sql.query "select p.tracking, p.postcode, c.name as courier_name
             from parcels p join couriers c on c.id = p.courier where p.status = ${Out}"

def book (parcel: Parcel): {Sql, Throw Sql.Error} Option ParcelId :=
  Sql.optional "insert into parcels (${Sql.columns Parcel}) values (${Sql.values parcel})
                on conflict (tracking) do nothing returning id"

def deliver (id: ParcelId) (at: Instant): {Sql, Throw Sql.Error} () := Sql.transaction (() =>
  Sql.execute "update parcels set status = ${Delivered} where id = ${id}"
  Sql.execute "insert into events (parcel, at, kind) values (${id}, ${at}, ${Delivered})")
```

Task 4 shows why a clash has to be designed for. Inside a transaction a
failed statement can't simply be caught: "all commands except COMMIT and
ROLLBACK are rejected" afterwards, and `ROLLBACK TO` a savepoint "is the
only way to regain control" **[web: tutorial-transactions.html,
sql-savepoint.html]**. So the insert asks the database not to fail:
with `on conflict do nothing`, "only rows that were successfully inserted
… will be returned" **[web: sql-insert.html]**, and no row back means the
code was taken.

*What it hides:* the wire, parameters, reading rows, the transaction's
edges. *What it can't express:* nothing; it is SQL. *What it doesn't
catch:* rows 2 to 5 of §1. `ownr`, a `Parcel` read from a query that
doesn't select `status`, and a `courier_name` that is null are all found
when the statement first runs, or by postgres.md's `sql check` command
(its stage 6), which asks a database about each literal. `book`'s
`Option` means "taken" only because its author wrote the `on conflict`.

*What others say about this design.* doobie is here, with a check run in
tests: "`check` is a run-time check, which is a bit too late to be
learning about possible problems" **[web: underscore.io, 2015]**. sqlx is
here with the check moved into the build: "offline mode is finicky to use
and it's easy to forget to run `cargo sqlx prepare` before committing",
and many checked statements are "painfully slow" to compile **[web:
sqlx issue 1598]**. Both guess at nullability across outer joins (doobie
calls its own guarantee "weak"; sqlx can fail at run time with
`UnexpectedNull`) **[web: doobie docs 06-Checking; docs.rs sqlx
macro.query]**.

*Behind it:* postgres/parcels (5 tests) **[run, in postgres.md]**.

### B. Tables as descriptions, SQL still written

The marked type also says which table it is, which column is the key and
which are unique. From that description (a plain value, D4169) a library
function can write the four statements every table needs, and knows their
result types. Everything else is still SQL, as in A.

```
@[row, row.table "parcels", row.key ParcelId]
type Parcel = {
  @[row.unique] tracking: Text,
  owner: UserId,
  postcode: Text,
  weight: Weight,
  @[row.references Courier] courier: Option CourierId,
  status: Status
}

def find (id: ParcelId): {Sql, Throw Sql.Error} Option Parcel := Table.find id

def heavyOf (owner: UserId) (grams: Nat): {Sql, Throw Sql.Error} List Parcel :=
  Sql.query "select ${Sql.columns Parcel} from ${Sql.table Parcel} where owner = ${owner} and weight >= ${grams}"

def onTheVan: {Sql, Throw Sql.Error} List OnTheVan := …        -- as in A

def book (parcel: Parcel): {Sql, Throw Sql.Error} Result ParcelId Sql.Clash := Table.insert parcel

def deliver (id: ParcelId) (at: Instant): {Sql, Throw Sql.Error} () := Sql.transaction (() =>
  Table.change id ((parcel: Parcel) => { parcel | status = Delivered })
  Table.add ({ parcel = id, at, kind = Delivered, note = None }: Event))
```

- The key is not a field of the record, so a parcel not yet stored and a
  stored one are the same type, and the database makes the id. A query
  that wants both reads `Sql.Keyed ParcelId Parcel`. (persistent does the
  same; Diesel instead has a second struct per table for inserts **[web:
  yesodweb.com/book/persistent; diesel.rs getting started]**.)
- `Table.insert`'s result is a `Result` *because* the description has a
  unique column or a reference; `Sql.Clash` is `Taken "tracking"` or
  `Missing "courier"`, read from the error's constraint-name field
  (field `n`, "the name of the constraint" **[web:
  protocol-error-fields.html]**) and codes 23505 and 23503 **[web:
  errcodes-appendix.html]**. A type with neither gets `Table.add`, which
  returns the key alone. persistent's `insertUnique` and Ecto's declared
  `unique_constraint` are the same idea **[web: hackage persistent;
  ecto.hexdocs.pm Ecto.Changeset]**.
- `Table.change` reads the row with `for update`, applies the function
  and writes the row back, in the enclosing transaction. Without the lock
  it would be the classic lost update (§1 row 9).

*What it hides:* the SQL of find, insert, change and delete. *What it
can't express without SQL:* any filter, join, ordering or partial update;
those are still text and still unchecked, though `${Sql.table Parcel}` and
`${Sql.columns Parcel}` now come from the type. *What it adds over A:*
the type can be compared with the schema without asking a database about
each statement (§3); the fake can be generic (§5); tasks 1, 4 and 5 have
no SQL to get wrong.

*Behind it:* the description device is built and used by `@[json]`
**[read: deriving-from-shape.md §10]**; a library declaring its own mark
with field options is designed, not built **[read: declaring-marks.md]**.
The clash as a value is model.sw **[run]**.

### C. A query built with pipes, whose type is known

A table's columns are values; a query is a value built from them with
pipes (the style **decided** for routes, D4183), and its row type is in
its type. Tasks 4 and 5's writes are as in B.

```
def find (id: ParcelId): {Sql, Throw Sql.Error} Option Parcel :=
  Parcels.all |> .where (Parcels.id.is id) |> Sql.first

def heavyOf (owner: UserId) (grams: Nat): {Sql, Throw Sql.Error} List Parcel :=
  Parcels.all
    |> .where (Parcels.owner.is owner)
    |> .where (Parcels.grams.atLeast grams)
    |> .orderBy Parcels.id
    |> Sql.list

def onTheVan: {Sql, Throw Sql.Error} List (Parcel, Courier) :=
  Parcels.all
    |> .where (Parcels.status.is Out)
    |> .join Couriers.all Parcels.courier Couriers.id
    |> Sql.list

def deliver (id: ParcelId) (at: Instant): {Sql, Throw Sql.Error} () := Sql.transaction (() =>
  Parcels.all |> .where (Parcels.id.is id) |> .set Parcels.status Delivered |> Sql.update
  Table.add ({ parcel = id, at, kind = Delivered, note = None }: Event))
```

pipes.sw is this, cut down, and it runs **[run: 2 tests, 2 theorems]**:
`Table`, `Col`, `Cond` and `Query` are four records; `where` and `join`
are ordinary functions; `Parcels.all |> .where … |> .join Couriers.table
Parcels.courier Couriers.id` has the type `Query Depot (Parcel, Courier)`
with no annotation inside the chain. The join's two columns must have the
same type, so joining on `Parcels.owner` is a type error. A left join
would give `(Parcel, Option Courier)`.

The sample's queries carry **two readings**: the text to send, and a
function from a model of the database to rows. That is the design's real
gain for us, more than the checked names: the fake needs no SQL engine
(§5), and facts about queries can be stated and proved against the model
(§6).

*What it hides:* SQL's text. *What it can't express:* whatever the
library has no function for yet. Every library of this kind has the same
history: aggregates, windows, sub-queries, `with`, database functions and
upserts arrive one at a time, and until then users drop to text
**[guess: my reading of the survey]**. Prisma users report raw SQL
ten times faster on a nine-way join and joins done as "many select
queries" **[web: prisma discussions 12715; issue 13306, from a search
summary]**; persistent "does not directly provide joins" **[web: its
README]**. So C never replaces A; it sits beside it.

*What others say about this design.* The complaints are about what the
type machinery costs, not about the idea:

| Library | Complaint |
|---|---|
| Slick | "Compile times start being measured in multi-digit minutes"; "type errors are unintelligible"; generated SQL "pure evil" **[web: users.scala-lang.org, 2017; scalac.io, 2015]** |
| Quill | its own site: "will probably make the slow scala compiler even slower"; a query can silently stop being checked at compile time **[web: zio.dev/zio-quill; issue 701]** |
| Diesel | "I don't see how the average person could figure out how to use this library without just reading the source code" **[web: diesel issue 2450]** |
| Beam | "relatively indecipherable type errors"; "trading build times with correctness" **[web: beam issue 364; discourse.haskell.org]** |
| Opaleye | its own tutorial: "put type signatures on everything in sight to minimize the number of confusing error messages" **[web]** |
| esqueleto | "it is possible to write type-checked esqueleto queries that fail at runtime" **[web: hackage]** |
| rel8 | its column representation "appeared to be the main bottleneck" for compile time **[web: rel8 issue 428]** |

Those libraries encode a row as a type-level list or a record over a type
function, and the errors and build times come from that. The sample uses
neither: a row is the user's own record, a column is a name and a getter.
Its error for a join on `Parcels.owner` is one line under the second
column: "expected `Col Courier Text`, but this has type `Col Courier
Nat`" **[run]**. The price is in §7: somebody has
to write `Parcels.owner`, and today that is a line per column.

### D. A full ORM: objects tracked and saved

```
def deliver (id: ParcelId) (at: Instant): {Session, Throw Sql.Error} () :=
  let parcel := Session.load Parcel id
  Session.save id { parcel | status = Delivered }
  Session.add ({ parcel = id, at, kind = Delivered, note = None }: Event)
-- nothing is sent until `Session.run` commits
```

A session keeps every loaded row by key, notices which changed, and
writes them at commit; related rows load when touched.

Most of that has no meaning in Stitchwort, and that is to its credit.
Values don't change, so there is nothing to track: `Session.save` is B's
`Table.change` with a cache in front. A field access performs nothing
(abilities are on arrows: **decided**), so `parcel.events` can't quietly
run a query. That hidden query is the complaint about ORMs: "the dreaded
n+1 selects problem" in Hibernate's own guide, the "partial-object
problem and the load-time paradox" in Neward's essay, and in Ecto, which
makes loading explicit, "remembering to call the preloads … becomes kind
of a manual process" **[web: docs.hibernate.org user guide; odbms.org
Neward 2006; elixirforum.com]**. What is left of D is a cache of rows
inside a transaction and writes delayed to its end. The first gives stale
reads and the second moves a constraint's refusal away from the line that
caused it.

*What it hides:* when the database is asked, and for what. *What it can't
express:* a set-based update, a query that isn't "load these objects".
*Proposal: never build it.* Fowler's defence of ORMs is that they handle
"80-90% of the mapping problems" **[web: martinfowler.com OrmHate]**; B's
four functions are that share without the session.

### The five tasks, side by side

| Task | A | B | C | D |
|---|---|---|---|---|
| 1 by id | SQL | no SQL | pipes | no SQL |
| 2 filtered list | SQL | SQL | pipes, checked | SQL or a query language of its own |
| 3 join | SQL, own row type | SQL, own row type | pipes, a pair | navigation; a query per row unless told |
| 4 unique clash | by hand, `on conflict` | in the type | in the type | at commit, far from the cause |
| 5 transaction | scope | scope, lock taken for you | scope | the session |

## 3. Where the schema's truth lives

Three places it can live, and who does each **[web, each library's
documentation, URLs under Sources]**:

| Truth | The other side is | Who | Mismatch found |
|---|---|---|---|
| The database | generated or checked from it | jOOQ (code generated from a database, or from DDL files), sqlx (`.sqlx` directory), Diesel (`schema.rs` from `print-schema`), doobie (`check` in tests) | at build, if the generated copy is fresh |
| The program | the database is changed to fit | persistent (`runMigration`; "only recommended in development"), Prisma ("the Prisma schema serves as the source of truth"; migrations generated from it, drift found with a shadow database) | when migrating |
| Both written by hand | compared on request | Slick, Ecto (schemas and migrations kept apart), Beam (`verifySchema`, "when you call it"), rel8 (`getSchemaErrors`), Opaleye (no check found) | at start or in a test, if somebody calls the check; else when the query runs |

**Proposal: migration files are the truth, and a generated file of data
carries it to the compiler.**

1. Migrations are numbered `.sql` files (postgres.md §8). They say things
   a type can't: indexes, checks, a column's change with its data moved.
   Generating them from types is what persistent's own book calls "only
   recommended in development environments", and it doesn't handle a
   rename **[web: yesodweb.com/book/persistent]**.
2. `stitchwort sql schema` applies the migrations to an empty scratch
   database, reads the catalogue, and writes `Schema.sw`: a value for each
   table listing its columns, their types, which may be null, the unique
   keys, the references and the text of each check. It is data, not
   types, and it is committed. This is the one step that needs a Postgres,
   and only when a migration changes.
3. The `row` mark, for a type that names its table, also states a theorem:
   the type's columns are in that table with fitting types, every
   `Option` matches a nullable column and the reverse, and every
   `row.unique` and `row.references` is a real constraint. The compiler
   decides it by computing. schema.sw does exactly this by hand: the
   matching type's theorem checks, and a type that asks for a column
   `weight` the table doesn't have is refused, `E-AUTO-FALSE`, at build,
   with no database **[run]**.
4. At start, `Sql.verify Schema.current` asks the live database for the
   same catalogue rows and compares (a query or two **[guess]**), and a service built
   against another schema refuses to serve instead of failing on some
   request. (Beam and rel8 offer this check; neither runs it for you.)
5. At the first query, what is left is a row that doesn't fit: an error
   naming the column (postgres.md §4).

So a mismatch between type and schema is found when compiled; between
schema file and database, at start; between a *written statement* and the
schema, at its first run or by postgres.md's `sql check`. Design C closes
the last gap for the queries written with it, since they are built from
the same checked columns. A build never needs a database: it reads
`Schema.sw` like any source file.

This differs from postgres.md §7, which keeps a snapshot keyed by each
statement's text. The two fit together: `Schema.sw` is the schema once,
for types; the per-statement snapshot is for text. With B and C in place
fewer statements are text, and I would build `Schema.sw` first.

One weakness, seen in the run: the refusal says the theorem is false, not
which column is missing. checked-text.md found the same about `auto`
(its finding 3) and its stage 0 is the fix.

## 4. Null, keys and checks as types

| In the database | In the program | How sure |
|---|---|---|
| A column that may be null | `Option a`. Only an `Option` reads a null; a null anywhere else is an error naming the column **[run, postgres/parcels]** | With §3's theorem, the type and the schema agree on every column of a table type. In written SQL, a left join or an expression can still be null where the row type says not: found at run time, as in doobie and sqlx |
| A primary key | Its own type (`ParcelId = new Nat`), outside the record. `Table.find` gives an `Option`, never a list | By types: a `CourierId` can't be used to find a parcel |
| A unique key | `@[row.unique]`. `Table.insert` returns `Result key Sql.Clash`; `Table.findBy Parcel.tracking code` could return an `Option` (needs §7's field values) | The clash can't be ignored. That the column really is unique is §3's theorem |
| A foreign key | `@[row.references Courier]` on a field of type `CourierId` | Only half. The type says which table the id belongs to. It can't say the courier still exists: holding a `CourierId` proves nothing about a row. A dangling one is `Missing "courier"` from the insert, and the database stays the judge |
| A check | A proof field: `Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }` | See below |
| A column type | `Sql.Column a` (postgres.md §4): numbers from their digits, so nothing rounds | Row 3 of §1 |

**Does a proof field survive a round trip?** Yes, by being proved again.
A proof is not stored. Writing a `Weight` writes `grams`. Reading builds
the `Weight` by deciding `0 < grams ∧ grams ≤ 30000` for the number that
came back, and a number that fails is refused with the fact it broke.
`@[json]` does this today: `weight: Weight needs 0 < grams.value ∧
grams.value ≤ 30000`, with the path to the record **[run:
examples/accept/json-marks.sw, 16 tests]**, and the `row` mark uses the
same description. So no `Weight` in the program ever has a false proof,
whatever another program wrote to the table. The cost is that one bad row
fails the whole query that reads it.

The database's own `check (weight between 1 and 30000)` is written
separately, in a migration. Nothing ties it to the proposition. Generating
one from the other would need a translation from propositions to SQL that
we could trust, for a small gain: without the check the bad row is still
stopped, at the read instead of the write. *Proposal:* `Schema.sw` carries
each check's text so a reviewer can see both; a conformance test (§5)
inserts a weight of 0 into a real Postgres and expects code 23514.

Timestamps hold "1 microsecond" **[web: datatype-datetime.html]**, which
confirms postgres.md's recalled claim: `Instant` must be finer than a
millisecond or a value read back isn't the value written.

## 5. Tests without a database

Tests are pure, and abilities are handled into IO only by a runner
(**decided**, D4173), so `test` can't reach a Postgres. Three levels, and
all three are wanted:

1. **Fake the service's own ability** (`Parcels` in memory), for
   controllers and routes. As postgres.md §6.
2. **A fake that is honest about constraints and transactions**, for the
   storage code itself. This is what B and C buy:
   - With B, std can have one generic fake for the table functions: a map
     from key to row for each table, the unique columns and references
     taken from the description, a transaction as a private copy that
     replaces the original on commit. model.sw is its core by hand: a
     primary key is a map's key, so it is unique by its type; inserting a
     tracking code twice answers `Taken "parcels_tracking_key"`; a courier
     that isn't there answers `Missing "parcels_courier_fkey"` **[run: 2
     tests]**. Transactions on a fake are in postgres/parcels **[run,
     there]**.
   - With C, the same fake answers every pipe query, because each query
     carries its own meaning on the model **[run: pipes.sw, "what it means
     on the model"]**. No SQL is interpreted.
   - Written SQL (A) can't run on either. A test of such a statement
     supplies its answer by hand, as postgres.md's `Sql.fake answer` does,
     which tests the code around the statement and not the statement.
3. **A real Postgres, in a command** (`stitchwort sql test`, starting one
   from Nix), for what only Postgres knows: that a statement parses and
   returns what its row type expects, that the migrations apply, that the
   checks and keys refuse what §4 says. With C it can also be
   *differential*: run the same queries on the same generated data
   through the fake and through Postgres and compare. That is the only
   evidence the model is right, and it is one generic test, not one per
   query.

What others do: Ecto wraps each test in a rolled-back transaction on a
real database, and its documentation warns that deferred constraints are
then never checked; sqlx gives each test a fresh database; jOOQ ships a
mock connection and marks emulating a database with it "NOT RECOMMENDED";
Quill's mirror context returns the SQL without running it; Slick's sample
uses in-memory H2, a different database from production **[web:
ecto-sql.hexdocs.pm Sandbox; docs.rs sqlx attr.test; jooq.org
mocking-connection; zio.dev/zio-quill/contexts; scala-slick.org]**. Not
proposed here, as in postgres.md: an in-memory SQL engine of our own.

What the fake is honest about, and what it isn't: keys, unique columns,
references, not-null, a transaction's all-or-nothing. Not: checks written
only in SQL, defaults, triggers, sort order of text, and anything two
transactions do to each other.

## 6. What could be proved, and what it's worth

| Theorem | State | Worth to a service's author |
|---|---|---|
| A statement's text doesn't depend on its values | holds by the abstract type; tested **[run, postgres.md]** | Injection needs no review. The strongest claim here, and it holds against the real database, since it is about what is sent |
| Reading a row undoes writing it, for every marked type | the description's law, planned (deriving-from-shape.md stage 4) | What is saved is what is loaded, proof fields included, as far as our code goes |
| A type's columns are in the schema | decided by the compiler per type **[run: `Parcel.fitsSchema`]** | Row 5 of §1 becomes a compile error |
| The generic fake keeps its constraints: after any sequence of operations no two rows share a unique value and every reference points at a row | not attempted; about a day's proof **[guess]** | A test that passes on the fake didn't pass through a state Postgres would have refused |
| A transaction that throws leaves the fake's committed state unchanged | tested **[run, postgres/parcels]**; provable on the fake | The same, for all-or-nothing |
| A pipe query's rows satisfy its conditions; a `where` changes nothing else of the statement | proved for `where` on the sample: `Query.whereSound`, one line from `List.memFilter` **[run]** | The base for the next row |
| Facts about the service, on the model: "a delivered parcel has exactly one `Delivered` event", "booking never yields two parcels with one code" | possible once B or C exists; each is an ordinary proof about pure functions | These are the facts a service's author cares about. Each is worth exactly as much as the model's agreement with Postgres |
| The model agrees with Postgres | can't be proved here: Postgres is not in the logic | Tested by §5's differential run |
| Anything about two transactions at once | not until there is a concurrency model (undecided) | |

Others' attempts say the same. The Lean libraries type queries against a
schema and prove facts about their own in-memory evaluator; "agreement
with real drivers is only tested" **[web: github.com/palladin/lean-linq,
the project's own claim]**. lean-pgx generates types from DDL and proves
things about a finite model of constraints, "not that the live database
matches" **[web: github.com/pb64-lean/lean-pgx]**. "The Power of Pi"
checks the schema when connecting and types queries against it afterwards
**[web: Oury and Swierstra 2008]**, which is §3's step 4. Proofs about SQL
itself (HoTTSQL's rewrite rules, DBCert's verified compiler) need a
semantics of SQL **[web: arxiv 1607.04822, 2203.08941]**, which is the
SQL engine this paper declines to write.

The honest summary for a reader: the proofs are about our side of the
wire. They remove whole kinds of mistake (1, 3 to 6 and 8 of §1); they
don't make the database part of what is proved.

## 7. Recommendation, stages, and what the language lacks

All of this is **proposal**. Sizes are lane-hours **[guess]**, scaled to
how lanes have run; each stage is usable when it lands.

| # | Stage | A service author gets | Size | Needs |
|---|---|---|---|---|
| T1 | **The `row` mark** (design A). `Sql.Record` from the description, read by column name; `Sql.columns`, `Sql.values`; `Sql.optional`, `Sql.one`; `Column` for new types, enumerations and one-field records with proof fields | every query's rows as records, nulls as `Option`, `Weight` re-proved on read | 4 to 6 | postgres.md stage 2, or only its fake; the mark can be a second row of the compiler's table as JSON's is **[read: marks.rs has one table]**, until libraries declare marks |
| T2 | **Tables** (design B). `row.table`, `row.key`, `row.unique`, `row.references`; `Table.find`, `insert`/`add`, `change`, `delete`; `Sql.Clash`; the generic fake | tasks 1, 4 and 5 with no SQL; storage tests with honest constraints | 6 to 9 | T1; field options on a mark (declaring-marks.md) |
| T3 | **The schema file.** `stitchwort sql schema`, `Schema.sw`, the fits theorem stated by the mark, `Sql.verify` at start; migrations | a renamed column is a compile error; a wrong database is refused at start | 6 to 9 | T2; postgres.md stage 6's catalogue reading; checked-text.md stage 0 for a message that names the column |
| T4 | **Pipe queries** (design C) for filter, order, limit, join, left join, and set-based update, each with its meaning on the fake; the differential test | tasks 2 and 3 checked and runnable in tests | 8 to 12 | T2, T3; a field as a value (below) |
| | **Never:** a session of tracked objects (D); an SQL engine of our own; migrations generated from types | | | |

Stop rules: T2, if the generic fake passes 300 lines or needs to know
SQL; T4, if a query's type error takes more than one note to explain, or
the column lines can't be generated (then it stays a library for those
who write them).

**What the language lacks, each checked by trying.**

1. **A field as a value: its name and its getter together.** C needs
   `Parcels.owner: Col Parcel UserId`. A description (D4169) gives a
   field's name as text and no typed getter, and a getter (`.owner`)
   doesn't know its name. In pipes.sw each column is a line written by
   hand, where a misspelt name or the wrong getter of the same type goes
   unseen **[run]**. Two ways out: the mark writes one such value per
   field (more than the designed mark does: declaring-marks.md's is an
   interface and options); or a record declared once over a type
   function, `ParcelOf Option` for a row and `ParcelOf Col` for its
   columns, which checks today **[run: columns-record.sw]** and is rel8's
   device, at the cost of every field type being written `f Text`. This
   is the one real gap, and only C needs it.
2. **Statement literals with holes** (checked-text.md; postgres.md
   question 1): not decided. Every design here assumes them; without them
   each `"…${x}…"` above is `Statement.template [..] [..]`.
3. **Library-declared marks with field options** (declaring-marks.md):
   designed, not built. T1 can avoid them; T2 can't, unless `Sql` is in
   std with its own row of the compiler's table.
4. **Operators can't build a condition.** `grams < limit` between two
   column expressions is a `Prop`, and `==` a `Bool` **[run:
   operators.sw.txt, both refused]**. So conditions are methods,
   `Parcels.grams.atLeast 1000`. I think that reads well and is no loss;
   it also keeps a condition on the database visibly different from a test
   in the program.
5. Small things met on the way **[run]**: `.eq` can't be a method's name
   (`Parcels.owner.eq` is taken for the definition's equations, so the
   sample says `.is`); `type` can't be a field name, so a column called
   `type` needs `@[row.name "type"]`; the equality interface is `DecEq`,
   and `Eq` gives an import note, not a "did you mean".
6. Types std lacks, from postgres.md and unchanged: a decimal, a UUID, an
   `Instant` finer than a millisecond.

**Not decided, and not needed for T1 to T3:** concurrency (a pool, and
what isolation level a transaction asks for), and how much a framework
does by itself (D4181), for example whether its runner calls `Sql.verify`
and wraps each request in a transaction.

## 8. Questions that are Matt's

Two. Each changes what is built first.

1. **Where does the schema's truth live?** *Recommend: SQL migration
   files, with a generated `Schema.sw` the compiler compares types with
   (§3).* The problem: the program and the database each describe the
   tables, and one must give way. The change: migrations are written as
   SQL; a command turns their result into a data file; a marked type that
   disagrees is a compile error. What it does: a build needs no database,
   and indexes, checks and data moves stay in plain SQL. The other answer
   is the program as truth (persistent, Prisma): T3 would instead
   generate `create table` and migrations from the types, which reads
   well on day one, and is what persistent's book recommends only for
   development. Example: renaming `grams` to `weight` is, under the
   recommendation, a migration file plus a compile error at `Parcel`
   until its field is renamed; under the other, a renamed field plus a
   generated migration that must guess between a rename and a drop-and-add.

2. **Are pipe queries (C) a goal now, or after a first real service?**
   *Recommend: after.* The problem: C is the pleasantest design and the
   only one that checks filters and joins and runs them in tests, but it
   is the largest stage, needs a language decision (a field as a value),
   and every library of its kind is remembered for what it couldn't yet
   say. The change if "now": T4 moves ahead of T3, and the field-as-value
   question becomes a design note next. What "after" does: T1 to T3 give
   a service everything in §0's table but checked filters and joins, in
   about 16 to 24 lane-hours **[guess]**, and the first service's actual
   queries then say what C must cover. Example: `heavyOf` stays a line of
   SQL whose column names are checked when it first runs, until T4.

Not asked, because the answers change nothing built next: whether D is
ever built (recommended never), and how the fake is written.

## 9. Findings

- `Parcels.owner.eq x`, where `eq` is a method of the column's type, is
  `E-UNKNOWN-NAME: unknown name Probe.Parcels.owner.eq … no such
  equation` **[run]**. A method named `eq` on any type can't be called on
  a definition by dot. The message could say a method of that name exists.
- `[auto eq: Eq a]` says `Eq` is a namespace; it could suggest `DecEq`.
- A false `byDecision` statement over a library's `fits` function reports
  only "is false" (§3). Already checked-text.md's finding 3.
- postgres.md §13 listed as recalled: timestamps hold microseconds, and
  the codes 23505 and 40001. Read tonight; both right **[web]**.

## 10. What I couldn't verify

- None of §2's code ran as written. pipes.sw is C's shape on a model, with
  `?` places and no client; B's table functions exist only as model.sw's
  insert.
- That a mark can state a theorem about the type it marks (§3 step 3).
  schema.sw states it by hand.
- The size of every stage, and the day for the fake's invariant proof.
- The libraries' quotations came through summarising fetches, and several
  complaints are years old (Slick 2015 and 2017, doobie 2015); I did not
  check whether they still hold. The Prisma "ten times faster" figure and
  its engine rewrite are from search summaries, not the pages. Prisma's
  documentation now describes a new major version with a different query
  API; what is cited here is version 7's.
- Brady's Idris book: only a secondary summary was found (a
  schema-indexed data store, not SQL access). No typed-query claim was
  found for Idris's SQLite bindings.
- Whether Slick's DSL queries and Opaleye's tables are ever compared with
  a live database: no such check was found, which is not proof there is
  none.

## Sources

Read 23 December 2026.

- PostgreSQL 19: postgresql.org/docs/current/ `sql-insert.html`,
  `tutorial-transactions.html`, `sql-savepoint.html`,
  `errcodes-appendix.html`, `protocol-error-fields.html`,
  `datatype-datetime.html`, `transaction-iso.html`
- Slick: scala-slick.org/doc/stable/ (`queries.html`, `schemas.html`,
  `code-generation.html`, `sql.html`, `dbio.html`);
  users.scala-lang.org/t/using-slick-3-2-0-provides-classic-example-of-why-implicit-drives-people-out-of-scala/297;
  scalac.io/blog/scala-slick-experience/
- doobie: typelevel.org/doobie/docs/ (`06-Checking.html`,
  `09-Error-Handling.html`, `13-Unit-Testing.html`,
  `14-Managing-Connections.html`); github.com/typelevel/doobie/issues/177;
  underscore.io/blog/posts/2015/05/28/typechecking-sql.html
- Quill: zio.dev/zio-quill/ (`writing-queries/`, `contexts`,
  `compiler-performance`); github.com/zio/zio-quill/issues/701, 803, 2737
- jOOQ: jooq.org/doc/latest/manual/ (`code-generation/`,
  `sql-execution/mocking-connection/`,
  `sql-execution/transaction-management/`,
  `sql-execution/exception-handling/`); github.com/jOOQ/jOOQ/issues/12347,
  13338
- Ecto: ecto.hexdocs.pm (`Ecto.Repo.html`, `Ecto.Query.html`,
  `Ecto.Changeset.html`, `Ecto.Schema.html`);
  ecto-sql.hexdocs.pm/Ecto.Adapters.SQL.Sandbox.html;
  elixirforum.com/t/your-thoughts-on-best-practices-around-ecto-preloads/62070
- Diesel: diesel.rs/guides/ (`getting-started.html`, `relations.html`,
  `schema-in-depth.html`); docs.rs/diesel (`Connection`, `Error`,
  `DatabaseErrorKind`); github.com/diesel-rs/diesel/issues/2450,
  discussions/2865, 3972
- sqlx: docs.rs/sqlx (`macro.query.html`, `attr.test.html`,
  `struct.Transaction.html`, `DatabaseError`);
  github.com/launchbadge/sqlx (README, `sqlx-cli/README.md`, issues 1598,
  3141)
- Prisma (version 7): prisma.io/docs/orm/v7/ (`prisma-client/queries/crud`,
  `relation-queries`, `transactions`,
  `prisma-migrate/understanding-prisma-migrate/mental-model`);
  prisma.io/docs/orm/reference/error-reference;
  github.com/prisma/prisma/discussions/12715, issues/13306
- ORMs: martinfowler.com/bliki/OrmHate.html; Neward, "The Vietnam of
  Computer Science" (2006), copy at odbms.org; the Hibernate user guide,
  docs.hibernate.org
- persistent and esqueleto: yesodweb.com/book/persistent;
  github.com/yesodweb/persistent (README, issue 647);
  hackage.haskell.org/package/persistent, /package/esqueleto;
  github.com/bitemyapp/esqueleto/issues/49
- Beam: haskell-beam.github.io/beam/user-guide/queries/relationships/;
  hackage beam-migrate (`Database.Beam.Migrate.Simple`);
  github.com/haskell-beam/beam/issues/243, 364;
  discourse.haskell.org/t/looking-to-improve-build-times-for-beam-users/14443
- rel8: rel8.readthedocs.io/en/latest/tutorial.html; hackage rel8 1.7.0.0
  (`Rel8.Table.Verify`); github.com/circuithub/rel8/issues/46, 428
- Opaleye: github.com/tomjaguarpaw/haskell-opaleye
  (`Doc/Tutorial/TutorialBasic.lhs`); hackage opaleye
  (`Opaleye-Manipulation`)
- Lean: github.com/palladin/lean-linq; github.com/typednotes/lean-pq;
  github.com/pb64-lean/lean-pgx
- Oury and Swierstra, "The Power of Pi" (ICFP 2008); Chu and others,
  "HoTTSQL" (arxiv.org/abs/1607.04822); cosette.cs.washington.edu; DBCert
  (arxiv.org/abs/2203.08941); Chlipala, "Ur/Web" (from search excerpts)
