# Typed, provable database access: the approaches, each tried

**Status:** 24 December 2026, SW-7951. Research: options with evidence, not
a plan. Nothing in the compiler or std changed. It follows
[typed-database.md](typed-database.md) and [postgres.md](postgres.md), whose
recommendations (and "never"s) are treated here as open. The surveys of
Scala's libraries (SW-7949, `docs/research/typed-database-scala.md` on its
branch, **[Scala survey]**) and of other languages (SW-7950,
`docs/research/typed-database-fp.md`, **[survey]**) are sibling papers; this one is about what Stitchwort itself can do.

The programs are in [database-approaches/](database-approaches/). Each is
the same small service on a pretend database, and each runs with
`stitchwort test FILE`:

| File | Approach | Tests | Theorems |
|---|---|---|---|
| `sql.sw` | 1: SQL text, parsed and checked when compiled | 8 | 12 |
| `pipes.sw` | 3 (and 2): a query as a value, with its meaning | 12 | 4 |
| `modes.sw` | 3's columns: one record read as values and as columns | 2 | 0 |
| `rows-ability.sw` | 4: a query as ordinary code over an ability | 2 | 0 |
| `dependent.sw` | 5: types computed from the schema; constraints as facts | 8 | 4, and 3 writes that prove their facts |
| `repository.sw` | 6: a pure model, the service behind a repository | 13 | 3 |
| `events.sw` | 7: an event log as the only table | 9 | 1 |

`*-mistakes.sw.txt` hold the refused programs and the compiler's messages.

How claims are marked: **[run]** run or checked for this paper, with the
compiler of 24 December's `main`; **[read]** read in this repository;
**[web]** read on the page cited, through an agent that quotes pages;
**[guess]** my reasoning or estimate. **Decided** means Matt has decided it.

What is decided and kept: abilities belong to arrows only, never to a type;
no macros, type descriptions and `@[…]` marks instead; `main` has IO; pipes
for routes; strict simple things first, and the framework not doing too
much. The database comes after the HTTP service and is not skipped.

## 0. The page that stands alone

**The problem.** The earlier paper asked "what can a compiler catch between
a program and its database?" and treated proof as an extra. Stitchwort's
point is proof, so this paper asks the other question first: *what would a
service's author want to be sure of, and which way of writing database code
lets them state it and prove it?*

**What an author wants to be sure of** comes in three kinds, and the
approaches differ mostly in which kinds they reach:

1. **Shape.** The column exists, has this type, may be null. Every approach
   below settles this when the program is compiled, given a copy of the
   schema as a value **[run]**.
2. **What one query means.** "It returns only this owner's rows." "The
   refactored query means the same." This needs the query to have a meaning
   inside Stitchwort: a function on a model of the tables.
3. **What stays true as the service runs.** "No two parcels share a code."
   "Every delivered parcel has its event." "Deleting a courier leaves no
   parcel pointing at it." This needs a model of the *state* and of every
   write.

Every proof is about a model. It holds in the world only as far as Postgres
agrees with the model, and that part is trusted and tested, never proved
(§3). The useful question for each approach is how small and how testable
that trusted part is.

**The approaches**, on one service (parcels, couriers, delivery events) and
seven tasks: a parcel by id; an owner's parcels over a weight, in order; an
inner join; a left join; a total by group; an insert that may clash; two
writes together.

| # | Approach | Shape checked | Kind 2: a query's meaning | Kind 3: what stays true | Library, in the probe | Author, in the probe |
|---|---|---|---|---|---|---|
| 1 | SQL text, parsed when compiled against a schema value | yes: one decided theorem a statement; nulls computed, a left join's included **[run]** | proved about the parsed statement, on the library's own SQL evaluator **[run]** | on that evaluator; not tried | 410 lines for a toy subset; a real one is a SQL grammar, type checker and evaluator | 205 lines; a statement is text, a writer, a reader and a one-line theorem |
| 2 | Table values with a few functions | yes | as 3, for one table | as 3 | part of 3's (the earlier probe's layer was 292 lines **[read]**) | 2 lines a table |
| 3 | A query as a value built with pipes: its SQL and its meaning | yes, by ordinary types **[run]** | one line each: sound filter, "means the plain function" **[run]** | writes have meanings too; invariants as in 6 | 155 lines | 99 lines, 14 of them column values the language should write |
| 4 | Ordinary code over an ability or lists, sent to the database | yes | nothing to prove: the code *is* the meaning | as 6 | none possible today: needs the function's own syntax as data (§4) | least of all |
| 5 | Row types computed from the schema; constraints as facts in the state | yes, but the messages are poor **[run]** | not its subject | by the state's type: true of every state there is **[run]** | 59 lines | 173 lines, about 60 of proof |
| 6 | A pure model and a repository; storage refines the model | in the storage layer, by 1 or 3 | by reading: queries are list code | ordinary proofs, 12 lines for the delivery rule **[run]** | none | 129 lines, and the storage layer again in SQL |
| 7 | An event log as the only table; state folded from it | the event type | list code on the folded state | by induction on the log, for every history; 11 lines **[run]** | none (an append and a fold) | 77 lines |

**The same task in each**, "an owner's parcels over a weight, in order":

```
-- 1  sql.sw
def heavyOf: Prepared (Text, Nat) Parcel := {
  text = "select id, tracking, owner, grams, courier, delivered from parcels where owner = ? and grams >= ? order by grams",
  args = Write.text.and Write.nat, row = Parcel.reader }
theorem heavyOfFits: heavyOf.faults Schema.current = [] := byDecision

-- 3  pipes.sw
def parcelsOf (owner: Text) (atLeast: Nat): Query Depot Parcel :=
  Parcels.table.all |> .where (Parcels.owner.is owner) |> .where (Parcels.grams.atLeast atLeast) |> .orderBy Parcels.grams

-- 4, 6, 7  repository.sw, events.sw (and what 4 would send, if it could)
def Depot.parcelsOf (depot: Depot) (owner: Text) (atLeast: Nat): List Parcel :=
  depot.parcels.filter (p => p.owner == owner && atLeast ≤ p.grams) |> .sortOn .grams

-- 5  dependent.sw: a cell's type is computed from the schema value
getAt "grams" Parcels.schema row      -- : Nat
getAt "courier" Parcels.schema row    -- : Option Nat
```

**Which are layers and which are rivals** (§5).

- *A schema value* (the tables, columns, nulls and constraints as data) is
  under everything that touches SQL. It is not a choice.
- *How a query is written* is the real rivalry: text (1), values (2, 3) or
  plain code (4).
- *A model and proofs on it* (6) is a layer above any of them. Approach 5's
  "facts carried by the state" is one way to write that model, not a rival.
- *An event log* (7) is a rival for how state is stored, not for how it is
  queried.

**Three end states that hold together** (§5):

- **A. Checked SQL.** Queries are SQL text, checked for shape. Proofs are
  about the pure functions that decide, as guide chapter 13 does today.
  Least to build that is ours to design; kinds 2 and 3 stay tests.
- **B. Queries with meanings.** Queries and writes are values (3). Each has
  its SQL and its meaning on a model made from the same table values. The
  author's theorems of kinds 2 and 3 are about those meanings. What is
  trusted is one list of statements about the *library's* operations, tested
  once against a real Postgres, not per service.
- **C. Model first.** The author writes the model and the proofs (6), and
  the storage layer in SQL by hand (1). Each query is written twice, and
  their agreement is the author's to test.

**My leaning (mine, not decided):** B, with A's checked text as the marked
way out for queries the pipes can't say, and C's model as how a service
states its rules. The evidence for B is that the same pipe value was
proved sound in one line, proved equal to the plain list function in one
line, and refused the three typical mistakes by ordinary type errors
**[run]**; and that B is the only end state where the trusted part does
not grow with each query. The evidence against is cost: a field as a typed
value is a language gap (§4), and B is a library to keep.

**Questions for Matt** (§6): whether the database stage must give every
operation a meaning one can prove about; how queries are written; and
whether a transaction's proof may assume it ran alone.

## 1. What an author wants to be sure of

Each row is a statement in everyday words, where it can be stated, how it
was or would be proved, and what it leans on in Postgres (the P numbers are
§3's list).

| The author's words | Kind | Stated and proved | Leans on |
|---|---|---|---|
| A query returns only this owner's rows | 2 | `parcelsOfOwner` in `pipes.sw`, one line from the library's `Query.whereSound` **[run]**; `heavyOnlyOwners` in `sql.sw`, three lines on the parsed statement **[run]**; by reading the code in 4, 6, 7 | P4: `where` keeps exactly the rows its condition is true of |
| A refactored query means the same | 2 | `ownedByIsTheQuery` in `pipes.sw`: the pipe query's meaning equals the plain function, on every database, one line **[run]**. Two pipe queries are compared the same way. Two SQL texts: only through 1's evaluator | P4 |
| The total equals the sum of the lines | 2 | true by how `totalBy` and `gramsByOwner` are defined; a theorem would say it for a named query **[guess]** | P4, and `sum`'s type and its null on no rows |
| No two parcels share a code | 3 | `Depot.noSharedCode` in `dependent.sw`: a field of the state, re-proved by `book` in 8 lines **[run]** | P1: the unique index. Here Postgres can do more than the proof: it holds against other writers too |
| Deleting a courier leaves no parcel pointing at it | 3 | `Depot.noDangling` in `dependent.sw`; `removeCourier` proves it in 9 lines **[run]** | P2: the foreign key |
| Every delivered parcel has its event | 3 | `Depot.deliverRecorded` in `repository.sw`, 12 lines **[run]**; `deliveredHasEvent` in `events.sw`, 11 lines, for every log **[run]**; a field in `dependent.sw` **[run]** | P3 and P7. *No constraint says this.* It holds only if every writer is this code. With 7 it leans on nothing but the log being append-only |
| A transfer keeps the money | 3 | not tried; the same shape as the delivery rule: a sum over a list is the same before and after the write's function **[guess]** | P3, P7 |
| A booking is refused only for its cause | 3 | `Depot.codeTakenIsAClash` ("code taken" means a parcel with that code is there) and `Depot.bookSucceeds` (a new code and a known courier always succeed, and only that parcel is added), 6 and 2 lines, in `repository.sw` **[run]** | P1, P2: that the server's refusals are these and no others. The survey found nobody proving this **[survey §1]** |
| A refused write changes nothing | 3 | tested in `repository.sw` and `pipes.sw` **[run]**; provable where a write is a function to `Result` | P3, and that an error inside a transaction loses the rest (25P02) |

Two things stand out.

**The rule that matters most to the author is often one no database
constraint can say** (delivered means recorded; a transfer keeps the
money). Shape checking does nothing for these. They need a model of the
writes, which approaches 1 and 2 don't give by themselves.

**A proved rule and a database constraint are different strengths.** A
unique index holds against every writer and every interleaving. A theorem
holds for this program's writes, run one at a time. Where both exist the
constraint is the stronger, and the theorem's use is that the program
never *asks* for something the constraint would refuse except where its
type says so (`Err (Taken …)`).

## 2. The approaches, each tried

### 1. SQL text, parsed when compiled (`sql.sw`)

The library holds a schema value, a parser for a subset of SQL, a function
`faults` that lists in words what is wrong with a statement, the result
columns with their nulls *computed from the statement*, and an evaluator on
a pretend database. The author writes each statement as text with a writer
for its holes and a reader for its rows, and one theorem beside it.

**What ran.** All seven tasks go through parsed text: one optional inner or
left join, `where` with `=` and `>=`, `group by` with `sum`, `order by`,
`insert`, a one-column `update` **[run]**. Parsing text at compile time is
not slow: the whole file checks in 0.73 s of CPU **[run]**.

**Checked.** A misspelt column, a nullable column read as not null, and a
hole of the wrong type are all refused when compiled **[run]**:

```
theorem byIdFits: byId.faults Schema.current = [] := byDecision
  left:  ["no column traking"]
  left:  ["column 2 (couriers.name) may be null, and is read as a value that can't be"]
  left:  ["hole 2 is compared with grams, a whole number, and is given text"]
```

The second is the notable one: `couriers.name` is not null in the schema.
The `left join` in the text makes it so, and that is computed. The
weaknesses: the error is at the theorem, lines below the text, with no
position in the text; and nothing makes the author write the theorem.

**Proved.** `heavyOfRuns`: running the text is running this parsed
statement, by computing. `heavyOnlyOwners`: every row it keeps has that
owner, on every database, in three lines. Not reached: the same for the
`Parcel` values after ordering and reading (std lacks membership through a
sort; 40 to 60 lines **[guess]**).

**What it rests on.** The proofs are about the library's evaluator, which
is a second SQL engine. For them to mean anything, Postgres must parse each
text as our parser does and evaluate it as our evaluator does. That is
HoTTSQL's and DBCert's subject **[read: typed-database.md §6, their
sources]**, and it is the cost the earlier paper declined. Used for shape
only (no evaluator), approach 1 is much cheaper and proves nothing of kinds
2 and 3. Cheaper still is to let Postgres check each statement when it is
prepared, at start or in a test: that has lasted in Scala where both
compile-time database checks have gone or stalled **[Scala survey §1]**,
and Postgres doesn't report the nulls an outer join adds **[survey §1]**,
which this probe computes.

**Null and friends.** Comparison with null is false in `where`, `on` and
the unique check. Three-valued logic is not modelled: `faults` refuses
`not` and `or`, so unknown and false can't be told apart in the subset.
Results are bags. Only `order by` fixes order; without it the pretend
database returns rows backwards on purpose, so a test that leans on
insertion order fails **[run]**. Ordering by text is refused, since that
order is the database's collation.

**Cost.** Library 410 lines for a toy. Author 205, of which 28 are the
reader and writer for one six-field type (the `row` mark would write them)
and 36 the schema value (a command would write it).

### 2. Table values with a few functions

The earlier paper's design B, already tried **[read: SW-7851]**. Here it
is the `Table` part of `pipes.sw` (`Parcels.table.insert parcel`,
`Parcels.table.set …`) **[run]**: approach 3 without joins, groups or
order. Once a table function has a meaning on a model it is a one-table
query value, so I don't count it as differing really from 3.

### 3. A query as a value, with its meaning (`pipes.sw`)

A `Query db row` is a record: the parts of its SQL, and `run: db → List
row`, what it means on a model. Each pipe step extends both. A `Write` is
the same for inserts and updates, and `first.then second` is two writes in
one transaction.

**What ran.** All seven tasks, the SQL text of two of them compared in
tests, and a clash and a missing reference as values **[run]**.

**Checked**, by ordinary type errors with no special machinery **[run]**:

```
unknown name `Parcels.ownr`
Parcels.courier.is 7            expected `Option Nat`, but this has type `Nat`
Parcels.grams.is "heavy"        expected `Nat`, but this has type `Text`
.where (Couriers.id.is 7)       expected `Cond Parcel`, but this has type `Cond Courier`
pair.snd.name  (left join)      `Option` has no field or function `name`
```

Not caught: a column *value* written wrongly. `{ table = "parcels", name =
"ownr", get = .tracking, … }` compiles **[run]**. The fourteen lines of
column values are the place a mistake hides, which is why the language
should write them (§4).

**Proved** **[run]**:

```
theorem Query.whereSound …  (found: r ∈ (query.where cond).run state):
    (r ∈ query.run state) ∧ (cond.holds r = True)            -- library, 1 line
theorem parcelsOfOwner …    parcel.owner = owner               -- author, 1 line
theorem ownedByIsTheQuery ∀ (owner: Text) (depot: Depot):
    (Parcels.table.all |> .where (Parcels.owner.is owner)).run depot = depot.ownedBy owner   -- 1 line
```

The last is the refactoring statement, and also the link to approach 6:
the query the storage layer sends *means* the model's function. "A
function's result equals a specification over the tables" is one of the
things the survey found nobody proving **[survey §1]**; here it is a line.

**What it rests on.** `run` is written by the library's author, once a
combinator. So the trusted claim is per combinator ("`where` keeps the
rows its condition is true of; `leftJoin` gives nulls when nothing
matches"), not per query, and each can be tested against a real server by
generated queries. That is the smallest trusted part of the SQL-sending
approaches **[guess]**.

**Null and friends.** A condition's truth is three-valued (`Option Bool`):
a null row passes neither `courier = 7` nor `not (courier = 7)`, tested
**[run]**. A join's key may be null on the left and a null equals nothing.
Results are lists, so the model has an order even with no `orderBy`; that
is a flaw in the probe, and the honest type is a bag until `orderBy`
(std has `Bag`) **[guess]**. Ties under `orderBy` keep the model's order,
which Postgres doesn't promise.

**What is sent for a left join.** One flat statement, `… from parcels left
join couriers on parcels.courier = couriers.id`, no subquery: each step
adds to the `from` text. The row's type is `(Parcel, Option Courier)`, a
whole-row `Option`, which is where Slick gets extra subqueries **[Scala
survey §1]**. Here the cost would be in reading, not in the SQL: the
reader must decide `None` from the columns, by testing one of the right
side's not-null columns, as rel8 does **[survey §1]**. The probe has no
reader, so that is not tried. Approach 1 sends the text as written and 5
gives each right-side column its own `Option`; 6 and 7 send nothing.

**A clash as a value** (`Err (Taken "parcels_tracking_key")`) is in 1, 3,
5 and 6 here; the Scala survey found no library that gives one **[Scala
survey §1]**. In 6 it is also proved to be said only when true.

**Cost.** Library 155 lines. Author 99: 14 of column values, 36 of table
values (names, keys, references), 12 for the seven tasks.

### 4. Ordinary code, sent to the database (`rows-ability.sw`)

The dream: write `depot.parcels.filter (p => p.owner == owner)` and have it
sent as SQL. The code is its own meaning, so kind 2 needs no proof at all.

It can't be built today, for a reason the probe shows. Written over an
ability (`let p := Rows.parcel (); let c := Rows.courier (); if p.courier
== Some c.id then …`), the query runs and is right. But a handler gets each
operation and the rest of the program as a function it can only call. It
can't see the test that follows. So the join happens in the program: four
statements for three parcels, one a row **[run]**. Abilities can say *that*
a function touches the database, and which tables; they can't carry the
filter to it.

What it needs is the function's own syntax as data, for a restricted form
of function. Other languages get this from quotation or macros **[guess,
from memory; SW-7949 has the sources]**, and macros are refused here. The
fitting form would be a mark, `@[query]`, on a definition, giving a library
the definition's tree as D4169 gives it a type's description. That is a
language design of its own, and the restricted form (which functions may
be sent) is its hard part. Until then approach 4's code is exactly approach
6's specification, which is how I'd use it.

Two points from the survey **[survey §1, §5]**. Links refuses all
recursion in a query. Stitchwort checks termination, so recursion over
values known before the query runs (a list of filters folded into one
condition) could in principle be unfolded safely. I think that is only
attractive here, not real: it needs the quoted form first, then a way to
say which values are known early. Approach 3 has it already, with no
feature: the program that builds a query value may recurse as it likes.
And lean-linq gets "no query a row" by counting database operations in a
type; `rows-ability.sw` counts them as a value (the list of statements),
which a test or a theorem could bound.

### 5. Types from the schema, constraints as facts (`dependent.sw`)

Two ideas, both run.

**A row's type computed from a schema value works today** **[run]**.
`RowOf: List ColumnFact → Type` gives nested pairs by recursion, and `getAt
"grams" Parcels.schema row` has type `Nat` while `getAt "courier" …` has
type `Option Nat`: text equality on literals computes inside types. A left
join's row type is `RowOf (Parcels.schema ++ Couriers.schema.map
ColumnFact.orNull)`, so the courier's name comes out `Option Text` by
computing. This is "The Power of Pi"'s device **[read: typed-database.md
§6]**.

But it doesn't read well **[run]**:

```
getAt "gramz" Parcels.schema row
  expected `Nat`, but this has type `CellAt "gramz" Parcels.schema`
```

The message never computes the type, so a misspelt column and a nullable
one look alike, and an `auto` condition on the getter doesn't improve it.
A row is positional pairs: no `row.grams`, and the schema is named at each
use. I'd not offer this to an author as it stands. Its use is inside a
library (1's computed result columns could be this).

**Constraints as facts carried by the state work, and read well**
**[run]**:

```
type Depot = { parcels: List Parcel, couriers: List Courier, events: List Event, next: Nat,
  codes: List.Distinct (parcels.map (p => p.tracking)),
  refs: ∀ (p ∈ parcels) => ∀ (c: Nat) => p.courier = Some c → c ∈ couriers.map (x => x.id),
  logged: ∀ (p ∈ parcels) => p.delivered = True → { parcel = p.id, kind = Delivered } ∈ events }
```

Every write returns a `Depot`, so it must prove the facts again; the three
author's theorems are then one line each, true of every state there can
be. The mistake messages are the best in this paper **[run]**:

```
[E-RECORD-UPDATE] updating `parcels` needs `codes` updated too
  expected: tracking ∉ depot.parcels.map (p => p.tracking) ∧ (…).Distinct
  found:    (…).Distinct
```

The compiler says which fact a careless booking breaks and what is
missing. The cost is about 60 lines of proof for three writes, and 11 to
prove the facts of three literal rows (`byDecision` can't decide a fact
with `∀ … ∀ (c: Nat)` in it).

**What it rests on.** `codes` and `refs` have a Postgres constraint behind
them (P1, P2). `logged` has none. And a `Depot` in the program is a
snapshot: its facts are about the snapshot, not the table a moment later
(P7).

**Null and friends.** Null is `Option`, computed from `nullable`.
Comparisons are two-valued; `None == None` is true where SQL's `null =
null` isn't. Tables are lists in insertion order.

### 6. A pure model behind a repository (`repository.sw`)

The author writes what each request means as a pure function of the
tables (`Depot.parcelsOf`, `Depot.book`, `Depot.deliver`), an ability
`Store` in the service's own words, and the service against that ability.
The handler `Store.onModel` answers from the model. A second handler, not
written here, would send SQL.

**What ran.** The seven tasks, the service through the repository, and a
refused booking leaving the tables as they were **[run]**. No library.

**Proved.** `Depot.deliverRecorded`: if every delivered parcel had its
event before a delivery, it has after. Twelve lines, on the third try, in
minutes **[run]**. Break the rule (drop the event from `deliver`) and the
proof stops at the line that needed it **[run]**:

```
expected `e ∈ depot.events`, but this has type `_p ∨ e ∈ depot.events`
```

**A transaction with a closed row.** `Store.together` takes `body: () →
{Store} Result a Refusal`. The row is closed, so nothing but the
repository can happen inside: no print, no call to another service while
the transaction is open. This is Unison's idea **[survey §1]**, and it is
abilities on an arrow, so it keeps the decided rule. A body that prints is
refused **[run]**: "this may perform `IO`, which isn't allowed here". It
also makes re-running a transaction safe (P7), since the body can do
nothing else. `Err` gives the tables back as they were, tested **[run]**.
It costs nothing and fits every approach here.

**Checked.** `p.ownr`: "did you mean `owner`?"; `p.courier == c.id`:
"expected `Option Nat`, but this has type `Nat`" **[run]**. These are
about the model's types. Nothing here checks the SQL: that is the storage
layer's job, by approach 1 or 3.

**What it rests on: refinement.** The claim "the storage handler answers
as the model does" is everything. Three ways to back it:

- storage written with 3's query values: `ownedByIsTheQuery` *is* the
  refinement of one query, proved in a line **[run]**, leaning on P4 once;
- storage in SQL text with 1's evaluator: proved against the evaluator,
  leaning on the evaluator;
- storage in SQL text, unchecked meaning: tested, query by query, against
  a real server. Every query is written twice and the trusted part grows
  with the service.

**Null and friends.** The model is the author's list code, so the traps
are the author's. `Depot.everyParcel` looks a courier up with `find`,
which is a left join only because no two couriers share an id; with
duplicates the SQL gives two rows and the model one. Nothing warns. This
is the approach where a wrong model is easiest to write.

### 7. An event log as the only table (`events.sw`)

One table of events, appended to and never changed. What the service knows
is `Depot.after log`, a fold. A request reads the folded state, decides
(`Depot.decide: Command → Result (List Event) Refusal`), and appends.

**What ran.** The seven tasks. "Two writes together" disappears:
delivering is one event, and "delivered" is *defined* by it **[run]**.

**Proved.** `deliveredHasEvent`: after any log at all, a delivered parcel
has a `Delivered` event with its id in the log. Eleven lines by induction
**[run]**. This is stronger than 6's theorem: not "each write keeps the
rule" but "no history breaks it". Break it (a booking that arrives
delivered) and the compiler answers with a counterexample **[run]**:

```
Note 1: this statement is false; a counterexample:
  log = [Booked { id = 0, tracking = "", owner = "", grams = 0, courier = None }]
  `p.delivered` holds        `Delivered p.id ∈ log` is false
```

**Checked.** A forgotten event in the fold: "missing case: no arm matches
`CourierJoined _ _`" **[run]**.

**What it rests on.** The least of any approach: rows of the log are read
back as written and in order (P5), and an append is refused if another
request appended first, which is one unique key on the log's position
(P1). No joins, no nulls in conditions, no isolation levels: the check
"nobody wrote since I read" is the unique key.

**The cost is elsewhere.** Reading means folding the whole log, or keeping
tables built from it, and then those tables need approach 3 or 1 again,
with "the table agrees with the fold" as a new claim. A changed event type
needs old events read forever. Uniqueness across the whole log ("no two
parcels share a code") is checked in the fold, not by an index. It suits a
service whose state is small or whose history matters; it is not a general
answer **[guess]**.

## 3. Trust: what is proved, about what, leaning on what

**What is proved, and about which model.**

| Approach | The model | Who writes it | Proved about it |
|---|---|---|---|
| 1 | a SQL evaluator on cells | the library, once | statements fit the schema; one statement's rows |
| 3 | `run` of each combinator, on the service's own types | the library, once a combinator | filters are sound; a query equals a plain function |
| 5, 6 | the tables as lists, with or without facts | the author, per service | the service's rules, per write |
| 7 | the fold of the log | the author, per service | the service's rules, for every history |

**The statements about Postgres the rest leans on.** Each has a test
against a real server. None was run for this paper; the quotes are from
PostgreSQL's current documentation **[web]**.

| # | Statement | Why it isn't free | Test |
|---|---|---|---|
| P1 | A unique index refuses a second equal non-null value, whatever the interleaving (23505) | "two null values are not considered equal", so several nulls are allowed unless `NULLS NOT DISTINCT` [1]; the model must say the same | insert twice; twice with null; from two connections |
| P2 | A foreign key refuses a row pointing at nothing, and a delete of a row pointed at (23503) | with the default `NO ACTION` the check is at the statement's end, and can be deferred to commit [2]; `CASCADE` and `SET NULL` change other rows, which a model must then do too | each case, and inside a transaction |
| P3 | A transaction's writes are all saved or none | after an error the server refuses the rest (25P02) [3]; a lost connection at `COMMIT` leaves it unknown **[read: SW-7860]** | a failing second write; the session probe's cases |
| P4 | A statement the library builds returns the bag its meaning gives | `where` discards a row "if the result is false or null" [4]; comparisons "yield null … when either input is null" [5]; a left join adds "a joined row … with null values" [4]; `sum` over `bigint` is `numeric`, and "of no rows returns null" [6] | random tables and random queries from the combinators, compared as bags; nulls in every column |
| P5 | A value read back is the value written; null is `None` | number ranges, text encoding, time zones | round trips at the edges of each type |
| P6 | The live schema is the schema value | migrations; hardly any library checks this **[survey §1]** | compare with the catalogue at start, always, not on request |
| P7 | What a transaction read is still true when it writes | the default level is Read Committed, where "two successive `SELECT` commands can see different data" [7]. *Every* kind-3 proof here assumes the write's function sees the state it changes | two connections; then serializable, retrying on 40001 [7] |
| P8 | Without `order by`, order means nothing; with it, ties mean nothing | "the rows will be returned in an unspecified order" [8]; nulls sort "as if larger than any non-null value" [8]; text order is the collation's | shuffle the fake's answers; compare ordered columns only |
| P9 | Nobody else writes rows that break a rule which isn't a constraint | other programs, a manual `update` | none: an agreement, or a check constraint or trigger where SQL can say the rule |

Approach 7 leans on P1 (one key), P3 for one insert, and P5. Approach 3
leans on all of them, but P4 is stated once per combinator, in the
library. Approach 1 leans on P4 for a whole SQL subset plus "Postgres
parses this text as we do". Approach 6 leans on P4 per hand-written query
unless its storage is 3.

**P7 is the one I think is under-weighed.** A proof that `deliver` keeps a
rule is about a function from the state to the next state. Under Read
Committed two requests can both read, both decide, both write. The ways
to make the proof mean something: a constraint that says the rule (then
P1 or P2 carries it); `select … for update` on what was read (the lending
desk's `locked` premise **[read: SW-7851]**); serializable transactions,
re-run on a 40001; or approach 7's unique position. An ability handler can
re-run a transaction's function, since the transaction is a thunk
**[guess]**. Whichever is chosen should be visible in the theorem, as a
premise or in the transaction's type.

**How each treats the four hazards.**

| | Null | Unknown (three values) | Duplicates | Order |
|---|---|---|---|---|
| 1 `sql.sw` | equals nothing, in `where`, joins, unique | not modelled; `not` and `or` refused | bags | only by `order by`; the fake reverses otherwise; text order refused |
| 3 `pipes.sw` | `Option`; a null key joins nothing | modelled: `Option Bool`, and `not` keeps unknown **[run]** | lists, nothing removed | lists (should be bags before `orderBy`); ties keep the model's order |
| 5 `dependent.sw` | `Option`, computed | two-valued `==`; `None == None` is true | lists; one key known distinct | insertion order |
| 6, 7 | `Option` | the author's `==` | the author's choice; `find` hides duplicates | list order |

A mistake here makes every proof on the model misleading, so it matters
who can make it. In 1 and 3 the library's author can, once, and the P4
test is aimed at exactly these. In 5, 6 and 7 each service's author can,
in each function.

## 4. Language gaps, each with its smallest program

All **[run]** unless marked.

1. **A field as a typed value.** Approach 3 needs `Parcels.owner: Col
   Parcel Text`, a field's name, getter and setter together. Today each is
   written by hand, and this compiles: `{ table = "parcels", name = "ownr",
   get = .tracking, put = r x => { r | owner = x } }`. A description
   (D4169) gives the name as text with no typed getter. The other route is
   ScalaSql's and rel8's **[Scala survey §1; survey §1]**: one record
   declared over a type function, read as values or as columns. It checks
   today with no mark (`modes.sw`): `type ParcelOf (f: Type → Type) = {
   owner: f Text, grams: f Nat, … }`, `type Parcel = ParcelOf Same`, and
   `Parcels.columns: ParcelOf Expr`. The author sees plain records, and
   the errors are good: "did you mean `grams`?"; "expects `Expr Nat` here,
   but this has type `Expr (Option Nat)`". One wart: a row's field shows
   as `Same (Option Nat)`. **But a type description can't describe it:**
   `@[json]` on `ParcelOf` is refused, "its field `owner` holds a `f
   Text`, which has no `Json.Codec`". So the column names in `ParcelOf
   Expr` are still typed by hand (though now one value a table, with every
   field required and typed), and reading rows by description needs the
   mark to accept a record over a type function, or to be put on `ParcelOf
   Same`. Either way this is the gap that most decides approach 3's cost.
2. **A function's syntax as data.** Approach 4. There is no smallest
   failing program: `p => p.owner == owner` is a `Parcel → Bool` and
   nothing gives its tree. `rows-ability.sw` shows what a handler can and
   can't see.
3. **Operators can't build a condition.** `def viaOperator: Expr Bool :=
   grams < limit` is "expected `Expr Bool`, but this has type `Prop`", and
   `==` gives `Bool`. So conditions are methods (`.is`, `.atLeast`). I
   think that is fine; it keeps a condition sent to the database looking
   different from a test in the program.
4. **A computed type isn't computed in messages.** `def n: Nat := getAt
   "courier" Parcels.schema row` reports `CellAt "courier" Parcels.schema`,
   not `Option Nat`. This is what makes approach 5's row types unfriendly,
   and it would matter for any library that computes a type.
5. **No computed record type.** A type computed from a schema is nested
   pairs; there is no `row.grams`. Records stage 3 and 4 (anonymous record
   types) would be the base **[read: syntax.md status line]**.
6. **No statement literal.** In approach 1 the hole and row types can't be
   computed from the text, so the author writes text, writer and reader,
   and a theorem checks they agree. Parsing text when compiled already
   works and is fast; what is missing is a type that depends on it, plus a
   message placed inside the text.
7. **`byDecision` can't decide `∀ (p ∈ xs) => ∀ (c: Nat) => …`**, even on
   literal data, so approach 5's starting facts are proved by hand.
8. Small things: `test` can't be a parameter or pattern name (`match test:
   …` is `E-PARSE`); a theorem can't be named after a lower-case
   definition (`theorem two.even`); `Unit` is a `Prop`, so `| [] => Unit`
   in a type-valued function is `E-UNIVERSE`; `None = Some c` has no
   `.impossible`; std has no membership-through-sort lemma (stops approach
   1's theorem at the last step) **[read, by grep]**.

What helped: a `match` on a test refines the hypotheses by itself; a
record update names the facts to give again; a false statement comes back
with a counterexample.

## 5. How they combine

### End state A: checked SQL

Queries are SQL text. A schema value and a decided theorem per statement
settle shape, with a left join's nulls computed **[run]**. Proofs are
about pure functions that decide, kept apart from the database, as the
lending desk does.

- *For it:* SQL is the language people know and Postgres speaks; nothing
  is hidden; no gap in §4 blocks it (a statement literal would make it
  pleasant, not possible).
- *Against it:* kinds 2 and 3 can't be stated about the code that runs. To
  state them the library needs a SQL evaluator, and then the trusted part
  is a second SQL engine. The parser must grow with every feature anyone
  uses; an unparsed statement must be either refused or unchecked.
- *Size:* the toy is 410 lines; a useful subset's parser and checker,
  with no evaluator, perhaps 1,500 to 3,000 **[guess]**.

### End state B: queries with meanings

Queries and writes are values built with pipes (3, with 2 inside). Each
carries its SQL and its meaning on a model made from the same table
values. A service's rules are theorems about those meanings, or facts in
the model's type (5b). Approach 1's checked text is the way out for what
pipes can't say, marked as "meaning not known".

- *For it:* the author writes each query once; kinds 2 and 3 are stated
  about the code that runs; the mistakes are plain type errors **[run]**;
  the trusted part is a fixed list about the library (P4 per combinator),
  testable by random queries, and does not grow with the service.
- *Against it:* it is a query language to design and keep, with the usual
  pull to cover more of SQL; gap 1 must be closed for it to be safe;
  queries don't look like SQL; the model's `run` can be wrong about nulls
  or order in ways only the P4 test finds. "We don't want the framework to
  do too much" (decided) pulls against it, though a query value does
  nothing by itself: it is data until sent.
- *Size:* 155 lines in the probe; with more of SQL and the differential
  test perhaps 600 to 1,000 **[guess]**. ScalaSql is about 8,000 **[Scala
  survey §1]**, with no meanings.

### End state C: model first

The author writes the model and its proofs (6), a repository ability, and
the storage handler in SQL (A's checked text).

- *For it:* no query library; the proofs are the easiest to write and
  read, since the model is ordinary list code; the service is testable
  with no database at all; it is what guide chapter 13 already teaches.
- *Against it:* everything is written twice, and "the SQL means what the
  model says" is tested per query, by the author, forever. The model is
  where null and duplicate mistakes are easiest (§3).

### How they compare

| | A | B | C |
|---|---|---|---|
| Shape mistakes found when compiled | yes | yes | yes, in the storage layer |
| "Only this owner's rows" | a test | a one-line theorem | by reading the model; a test for the SQL |
| "Delivered means recorded" | proof on a deciding function; the writes are tests | theorem about the writes' meanings | theorem on the model; refinement is tests |
| Trusted about Postgres | P1–P9, P4 per statement | P1–P9, P4 per combinator | P1–P9, P4 per statement |
| Each query written | once, as text | once, as pipes | twice |
| Language work first | none needed | a field as a value | none |
| Library to keep | parser, checker | combinators, their meanings, the differential test | none |

B and C are not far apart: C with its storage written in B's values *is*
B plus a repository, and then the refinement is proved, not tested
(`ownedByIsTheQuery`). An event log (7) fits under any of them for the
parts of a service where history matters; I'd not make it the general
storage.

**My leaning, marked as mine.** B, reached in this order: the schema value
and row reading (common to all three); table functions with meanings (2);
then pipes for joins and groups. A's checked text beside it from the
start, since some query will always need it. The reasons are the one-line
proofs, the plain error messages, and that it is the only end state whose
trusted part is the library's and fixed. What would change my mind: if
closing gap 1 turns out dear, or if the P4 test finds the combinators'
meanings hard to get right for nulls, then C is the fallback and costs
nothing to start, since its model and proofs carry over.

## 6. Questions for Matt

Three, each changing what is built next.

1. **Must the database stage give its operations a meaning one can prove
   about?** *The problem:* shape checking (end state A) catches misspelt
   columns and nulls, and proves nothing about what a query returns or
   what a write keeps true. *The change:* decide now that every library
   operation that reads or writes has a pure meaning on a model (B or C),
   so the first stage's table functions are designed with one. *What it
   should do:* statements such as "only this owner's rows" and "delivered
   means recorded" become theorems about the code that runs; measured
   here at one and twelve lines. **Recommended: yes.**
2. **How are queries written: SQL text, pipe values, or pipes with text as
   the marked way out?** *The problem:* text is familiar and needs a
   second SQL engine to be proved about; pipes are provable and are a
   query language to keep, needing a field as a typed value (§4, gap 1).
   *The change:* pick which is the main road. *What it should do:* decides
   whether the next language work is the field-as-value mark (pipes) or a
   statement literal (text). **Recommended: pipes, with checked text as
   the way out.**
3. **May a proof about a transaction assume it ran alone?** *The problem:*
   every rule proved here is about one write at a time, and Postgres's
   default lets two requests interleave (P7). *The change:* choose what a
   transaction that reads and then writes does by default: serializable
   and re-run on conflict; or locks taken by the table functions; or
   nothing, with the assumption written as a premise of each theorem.
   *What it should do:* makes "proved" mean something under load.
   **Recommended: serializable with re-running, since a transaction is
   already a function the handler can call again [guess]; it also bears on
   the undecided concurrency design.**

## 7. What I couldn't settle

- Nothing ran against a real Postgres. P1 to P9 are from documentation,
  and the session probe (SW-7860) is the only real-server evidence
  **[read]**.
- Whether re-running a transaction on a serialisation failure fits the
  `Sql` ability as designed. Not tried.
- The cost of closing gap 1. The record over a type function runs; the
  mark that would describe it wasn't designed.
- Approach 3 with a bag-typed result before `orderBy`. Said, not tried.
- Approach 1's theorem about the `Parcel` values read (not just the rows
  kept): stopped by a missing sort lemma, 40 to 60 lines **[guess]**.
- How approach 3's meanings fare with aggregates over nulls, `limit`,
  subqueries and `or`. The probe has `=`, `>=`, `not`, two joins, one
  aggregate.
- "A transfer keeps the money", "a hand-kept index agrees with its table"
  and "a migration keeps the data's meaning" were not written. Sizes of
  real libraries are guesses from toys.

## Sources

PostgreSQL documentation, current version, read 24 December 2026 **[web]**:

Pages under https://www.postgresql.org/docs/current/: [1]
`ddl-constraints.html`; [2] `sql-set-constraints.html` ("`IMMEDIATE`
constraints are checked at the end of each statement. `DEFERRED`
constraints are not checked until transaction commit."); [3]
`errcodes-appendix.html`; [4] `queries-table-expressions.html`; [5]
`functions-comparison.html`; [6] `functions-aggregate.html`; [7]
`transaction-iso.html`; [8] `queries-order.html`.

In this repository **[read]**: [typed-database.md](typed-database.md),
[postgres.md](postgres.md), [SW-7851](../reviews/SW-7851-typed-database-probe.md),
[SW-7860](../reviews/SW-7860-postgres-session-probe.md), guide chapter 13;
**[survey]** is SW-7950's `docs/research/typed-database-fp.md`, section 1.
