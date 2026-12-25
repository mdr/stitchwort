# The database ability, as a service's author uses it

**Status:** a paper with probes (SW-7980, 24 December 2026, Fable). Nothing in
the library or the compiler is changed. It follows
[sql-library.md](sql-library.md) (`Std.Sql`, the pure part, built),
[database-approaches.md](database-approaches.md) (approaches 3, 5 and 6) and
[the serializable trial](../reviews/serializable-rerun.md), and the decisions
D4201 (every operation has a meaning to prove about), D4202 (pipes, checked
SQL text for the rest), D4203 (a proof may assume a transaction ran alone)
and D4166 (`main` performs only IO, Fail and Partial).

Labels: **[run]** checked or tested today with the compiler of batch 33 and
this branch's library; the files are in [sql-ability/](sql-ability/) and
`check.sh` there re-runs them. **[read]** from this repository. **[guess]**
nothing run behind it.

**Built** (SW-7999): the ability is in the library as written here
(`Sql/Ability.sw`), except that `Sql.Order` is `Sql.Way` there, the joins
having taken the name. The probe `parcels.sw` that this paper cites is
replaced by `examples/accept/sql-service.sw`, the same service on the
library's ability; the probe, with its hand-made ability, its stand-in for
the real handler and `main`, is in this repository's history (20f600e077).

In the probes the ability is called `Db`, and `Db.rows query` and `Db.save
write` stand for `query.fetch` and `write.save`: a program can't add to the
library's `Sql` namespace. This paper writes the names the library would have.

## 0. The page that stands alone

### The program

The tables, columns and `Schema.current` are those of
`examples/accept/sql-parcels.sw`, unchanged. The rest of the service **[run,
`parcels.sw`]**:

```
def parcelById (id: Nat): Sql.Query Depot Parcel := Parcels.table.all |> .where (Parcels.id.is id)

def parcelsOf (owner: Text): Sql.Ordered Depot Parcel Parcel :=
  Parcels.table.all |> .where (Parcels.owner.is owner) |> .orderBy Parcels.grams.ascending

def deliver (id: Nat): Sql.Write Depot :=
  Parcels.table.set [Parcels.delivered.to True] (Parcels.id.is id)
    |> .then (Events.table.insert { id, parcel = id, kind = "delivered" })

--| One statement, outside any transaction: the clash is the database's answer.
def book (booking: Booking): {Sql Depot, Throw ApiError} Response :=
  match (Parcels.table.insert booking.parcel).save with
    | Ok _ => Http.created booking.tracking
    | Err _ => Http.refuse Status.conflict "taken" "a parcel has that number or that tracking code"

--| Reads, decides and writes, as one transaction.
def delivered (id: Nat): {Sql Depot, Fail, Throw ApiError} Response := Sql.transaction (() =>
  match (parcelById id).fetch with
    | [] => Http.refuse Status.notFound "no_such_parcel" "no parcel has that number"
    | [parcel, .._] =>
      match (deliver id).save with
        | Ok _ => Http.ok parcel.tracking
        | Err _ => Http.refuse Status.conflict "already_delivered" "that parcel was delivered before")

def shown (owner: Text): {Sql Depot, Fail} List Parcel := (parcelsOf owner).fetch

def listed (owner: Text): {Sql Depot, Fail} Response := Http.ok ((shown owner).map .tracking)

def carried (courier: Nat): {Sql Depot, Fail} Response := Http.ok "${(carriedBy courier).fetch.sumBy .grams}"

--| A total for each courier: a read pipes can't say yet (§1).
def totals: {Sql Depot, Fail} Response :=
  Http.ok (gramsByCourier.fetch.map (total => "${total.fst}: ${total.snd}"))

def respond (request: Request): {Throw ApiError, Fail, Sql Depot} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "parcels" |> .body Booking) book,
      Route.on Post (Paths.parcel |> .at "delivery") delivered,
      Route.on Get (Path.from "owners" |> .hole (Hole.text "owner") |> .at "parcels") listed,
      Route.on Get (Path.from "couriers" |> .hole (Hole.nat "id") |> .at "grams") carried,
      Route.fixed Get (Path.from "couriers" |> .at "grams") (() => totals)
    ]
    request

def main(): {IO, Fail, Partial} () := Env.real (() =>
  let database := Sql.Settings.read "PARCELS_DB"
  Sql.overPostgres database Schema.current (() => Http.serveWith (port := 8080) respond))
```

A test needs no database: the same `respond`, answered from a `Depot` value.

```
def served (order: Sql.Order) (requests: List Request): (Depot, List (Nat, Text)) :=
  Sql.onModel depot order (() => requests.map (request => …Http.answer respond request…))

test "delivered once with its event, then a 409, and a 404 for no parcel" :=
  let (after, answers) := served Kept [deliver2, deliver2, Http.Test.request Post "/parcels/9/delivery" "".utf8]
  answers.map .fst == [200, 409, 404] ∧ after.events.map .parcel == [2]
```

### The ability

Three operations, which are the library's own; an author uses the four
functions over them and never the operations.

```
ability Sql (db: Type) where
  ask: Sql.Statement → {Sql db} Sql.Answer db              -- a read
  write: Sql.Write db → {Sql db} Result () Sql.Clash       -- a write, all of it or none
  mark: Sql.Mark → {Sql db} ()                             -- a transaction's begin, commit, take back

query.fetch, ordered.fetch, reading.fetch : {Sql db, Fail} …   -- rows, rows in order, any read with a meaning
write.save                                : {Sql db} Result () Sql.Clash
Sql.transaction (body: () → {Sql db, Fail, Throw r} a) : {Sql db, Fail, Throw r} a

Sql.onModel start order prog   -- the model: a `db` value, no database
Sql.recording prog             -- passes everything on, and lists what was sent
Sql.overPostgres settings schema prog   -- a connection (built since: Sql/OverPostgres.sw)
```

### What it proves

All **[run]**, in `parcels.sw`, on the service exactly as written above.

| Theorem | Says | Author's lines |
|---|---|---|
| `shownAreTheirs` | whatever the depot holds and whichever way the database orders its answer, every parcel `shown owner` answers has that owner | 11 as formatted: three steps |
| `deliveredKeepsRecorded` | the delivery handler, answering 200, 404 or 409, leaves "every delivered parcel has its event" true if it was | 6, on the write's own theorem (15 lines, from the library's example; 28 before the library said what `set` and `insert` leave, SW-7991) |
| `everyRequestKeepsRecorded` | whatever request is sent to the five routes (a body that doesn't read, the 404 and 405 included), the rule is kept | 20 for the five routes, 8 for the booking |
| `findMeans` | a storage ability of the service's own, handled into the database, means its query: by computing | 1 |

The handler theorems were each right on the first try. The proof is a split on
what the read found and on whether the write was saved; everything between is
computed through the handlers. A handler that saves the two writes one at a
time, with no transaction round them, is refused the same proof
(`mistakes.sw.txt`, 1).

### What is trusted

The theorems are about `Sql.onModel`. They carry to a real database on these,
none of them proved (the numbers are database-approaches.md's, as revised by
the serializable trial):

1. **Each statement means what the model says** (P4, with P1 and P2 for the
   constraints, P5 for values, P8 for order). Stated once for each library
   combinator, to be tested against a real server with generated queries.
   Order is not trusted: the model answers either way round, and the
   library's law says each is an answer a database may give.
2. **A transaction ran alone** (D4203, replacing P7): PostgreSQL's
   Serializable level; the handler's re-running (48 lines in the trial); that
   a refusal is committed before it is believed and a clash is asked for, not
   caught (the trial's rules 5 and 8); and that the body does nothing but the
   database, which the compiler checks from its row.
3. **The live tables are `Schema.current`** (P6): to be checked by the
   handler when it connects, before the service listens.
4. **Nobody else breaks the rule** (P9): every program that writes these
   tables uses Serializable and keeps the rule; a hand-typed `update` is
   outside every theorem.
5. **A read written as SQL text means its hand-written meaning**
   (`gramsByCourier`), one read at a time, until checked SQL text or totals
   in pipes replace it.
6. **The client**: the wire code (its state machine has laws, SW-7965), the
   reader of rows (a law per table, `reader.sw`), and the host's network.

What a theorem here does not say: that a request is answered at all. A real
database can fail where the model can't (it is down, or a transaction met a
conflict on each of its tries); then nothing was saved, except when the
connection was lost at `COMMIT`, where nobody knows.

### What the paper found that needs work

- **A panic.** A transaction body that performs something it may not is
  refused with a compiler panic, not a message, when the ability has a
  parameter (`closed-row-panic.sw.txt`, 17 lines). It is never accepted.
- **Whole-service laws don't reach `respond`.** Routes whose handlers use
  the database can't be given a name (a row can't be a type's argument), and
  the law's conclusion is refused as a statement about `respond request`
  though `respond` is those routes (`mistakes.sw.txt`, 5 and 6). The theorem
  checks with the routes written out in its statement.
- **Two databases** can't be used in one function: a row has each ability
  once.

## 1. The operations

**`fetch`, `save`, `transaction`: yes.** As methods of the values an author
already has, so a handler reads forward: `(parcelById id).fetch`, `(deliver
id).save`.

**An operation can't answer rows of any type** **[run]**: `ask: [row: Type] →
Sql.Query db row → {Sql db} List row` is refused, "an operation's type must be
`A -> {Sql …} B`" (`mistakes.sw.txt`, 4). So the read is one operation on a
statement, and what comes back is one of two things:

```
type Sql.Answer (db: Type) = | Known (state: db) (order: Sql.Order) | Cells (rows: List (List Sql.Value))

def Sql.Reading.fetch (reading: Sql.Reading db a): {Sql db, Fail} a := match Sql.ask reading.statement with
  | Known state order => reading.means order state      -- the model reads nothing back
  | Cells rows => …reading.read rows, or a Fail…         -- a real database's cells
```

`Sql.Reading db a` is a statement with its meaning (`means: Sql.Order → db →
a`). A `Sql.Query`, a `Sql.Ordered`, a total and, later, checked SQL text each
become one; the ability has this one way in for reads. `gramsByCourier` in the
probe is one written by hand, a `group by` with list code beside it: the place
D4202's checked text fills.

The other shape, a model that answers cells which `fetch` reads back, would
put the reader inside every proof. It isn't needed for honesty: the reader's
fact is separate, "what is written reads back", proved once for a table
(`Parcels.readBack` in `reader.sw` **[run]**: a blank row, a line for each
column, a 3-line proof). Under D4204 (a field as a value) the blank row and
the lines would be generated. The proof as written splits on each nullable
column; the library now gives the law for each cell (`Sql.Stored.cellBack`,
`Sql.Column.readWritten`) and for every reader (joins, chosen columns, totals:
`sql-library.md`), and a table's is one line, `Sql.Table.readWritten`.

**One ability, not two.** With reading apart from writing, every writing
handler's row lists both, the transaction's closed row lists both, and each
handler function handles two abilities over one state. What it buys, a type
that says a handler only reads, the theorem already says: the three GET
routes' proofs in `everyRequestKeepsRecorded` are the word `before`, because
the depot afterwards computes to the depot before. Question 1 asks.

**The database's type is the ability's parameter**, because `Sql.Write db`
and a read's meaning mention it; there is no way to hide it. What that does
**[run]**:

- *Inference:* nothing to write. `(parcelById id).fetch` in a function typed
  `{Sql Depot, Fail}` finds its `Sql`; the row is the only place `Depot`
  appears beyond the queries.
- *A wrong database* is a type error: "`Db` is used with different arguments:
  `Depot` and `Ledger`" (`mistakes.sw.txt`, 2).
- *Two databases:* `{Sql Depot, Sql Ledger}` is refused, "a row has each
  ability at most once" (and `{State Nat, State Text}` likewise). What works
  is a function for each database, one handled while the other is still open
  (`two-databases.sw`). A function that reads both in turn can't be written.
  That is a limit of rows, not of this design, and the first version should
  live with it: one database for a program is the usual case, and a
  transaction can't span two anyway.

**A single statement outside a transaction** is a write or a read on its
own: `book` above. A `Sql.Write` is all or none already (the library says
its runner owes that), so a lone `save` is its own transaction. With the
connection's default level set to Serializable (the trial's rule 1) a lone
statement is a serializable transaction of one statement, and the handler can
send it again on a conflict without the program's help, since no program
logic lies between its parts. A lone statement meeting a conflict was not
tried in the trial, and isn't here.

**A refused write inside a transaction** is a value, `Err clash`; the body
decides. `delivered` throws its 409, and the throw takes the transaction
back. In the model a refused write leaves the state as it was. A real handler
owes the same: an insert's clash is asked for and raises no error; a `set` or
`change` refused by an error needs a savepoint round it, as the trial's rule
9 does for an inner transaction **[guess]**.

**The transaction's row is closed**, the orchestrator's call: `() → {Sql db,
Fail, Throw r} a`. The body's refusal type is the caller's choice; a route
handler throws `ApiError` straight from inside (`delivered`). The compiler
must refuse anything else in the body; today it panics instead when the
ability has a parameter (§0).

## 2. The handlers

**The model**, `Sql.onModel start order prog`, 11 lines and 7 for the marks **[run]**: the state,
and a state to go back to for each open transaction. `begin` keeps a copy,
`commit` drops it, a throw or a `Fail` in the body puts it back.

**Order, as built (SW-8317).** Two ways round were not enough: a theorem about both
was false of PostgreSQL, which may put a middle row first, and may answer two reads of
one transaction in two orders (docs/reviews/SW-8317). A `Sql.Way` now has `orders`, an
order for each read, and every answer a database may give a read is some way's
(`Sql.Query.fetchEvery`, `Sql.Ordered.fetchEvery`). `Kept` and `Reversed` are still the
two for tests. What follows is the paper as it was.

**Order.** The model must not promise what a database doesn't. `Sql.Order` is
`Kept` or `Reversed`: an unordered query's rows come as the model keeps them
or the other way round, and an ordered query's tied rows follow. A test names
which, and one that leans on an order is found out by running it both ways
**[run]**:

```
test "an owner's parcels, lightest first, whichever way the database answers" :=
  (served Kept [Http.Test.get "/owners/ada/parcels"]).snd == [(200, "[\"SW2\",\"SW1\"]")]
    ∧ (served Reversed [Http.Test.get "/owners/ada/parcels"]).snd == [(200, "[\"SW2\",\"SW1\"]")]

test "an unordered answer changes with the order, so a test that leans on it is found out" :=
  …(carriedBy 7).fetch.map .id…  == Ok [1, 3] under Kept, and Ok [3, 1] under Reversed
```

Two ways round are not every order. For theorems that is covered by the
library's laws `Reading.ofAllowed` and `ofOrderedAllowed` **[run]**: whatever
the model answers is among `query.Allows`, and `shownAreTheirs` goes through
that, so its proof is about any allowed answer. If a theorem should say "for
every answer" under the handler itself, `Sql.Order` becomes an arrangement (a
list of positions) and nothing else changes **[guess]**.

**What else the model doesn't say:** that a transaction meets no conflict,
and that the database is there. A model test never sees a re-run or a `Fail`.
The known difference in sql-library.md stands (keys moved past each other by
one `set`).

**Recording**, `Sql.recording prog`, 13 lines **[run]**: it passes each
operation to the handler outside and lists the statements. A test of what a
delivery sends:

```
["begin", "select … from \"parcels\" where \"id\" = $1", "update \"parcels\" set \"delivered\" = $1 where \"id\" = $2",
 "insert into \"events\" (…) values ($1, $2, $3) on conflict do nothing returning \"id\"", "commit"]
```

**Real**, `Sql.overPostgres settings schema prog`. **Built since** (SW-7999,
`Sql/OverPostgres.sw`), and not as the rest of this paragraph expected: the
ability has no "run again" answer. The handler keeps the program's
continuation from `Begin` in its own state until the transaction ends, and
at a conflict resumes it a second time, so `Sql.transaction` is the same
function on the model and on the server; "Step 4" of
[sql-library.md](sql-library.md) says how. When this paper was written it
was not built: its shape is
checked in the probe by a stand-in of the same type that fails every
operation (`Db.connected`), under which `main` above checks **[run]**. It
does what the trial's rules say; `Sql.transaction`'s re-running sits between
the body and it, as `Sql.attempt` does in the trial's `rerun.sw`, so the real
operations answer one thing more than the model's, "run again", which only
`Sql.transaction` sees.

## 3. The theorems

Both are in §0. How they go:

**Only this owner's parcels.** The statement runs the handler's own function
under the model: `(Sql.onModel depot order (() => Fail.toResult (() => shown
owner))).snd = Ok answer → parcel ∈ answer → parcel.owner = owner`. The
premise computes to "`answer` is the read's meaning"; the library's law makes
that an allowed answer; from there it is the library example's proof
(`allowedFrom`, `whereSound`, `isSound`). Three steps, the author's.

**Delivering keeps the rule, with its refusals.** `(afterDelivery depot order
id).Recorded` from `depot.Recorded`, where `afterDelivery` is the depot the
handler leaves under the model whatever it answered. Six lines:

```
match found: order.arrange ((parcelById id).rows depot) with
  | [] => before                                                    -- the 404
  | [parcel, ..rest] =>
    match saved: (deliver id).apply depot with
      | Ok after => deliverRecorded depot after id before saved     -- the 200
      | Err clash => before                                         -- the 409, taken back
```

The transaction's take-back is why the refusals are `before`: the kernel
computes the model's state back to `depot`.

**The whole service.** `Http.Routes.everyRespond` fits: its property is about
a thunk with the routes' own abilities, so it can be "the depot the model is
left with keeps the rule". One proof for each route; the three reads are
`before`. What I'd need from the lane on services whose handlers keep state:

- a name for routes whose handlers perform an ability of the program's
  (today `Http.Routes {Sql Depot}` isn't a type, so the list is written out
  in `respond` and again in the theorem);
- the law's conclusion as a statement about the service's own `respond`: it
  is refused, as is a handler's own lemma used for its route, because the
  same handler at the law's row and at the service's closed row are different
  terms ("they first differ at `o => R (R (R o))` against
  `Std.Effect.noInject`", `mistakes.sw.txt`, 5 and 6). I inlined the lemma's
  proof and stated the theorem over the routes.

**From one request to every history.** `everyRequestKeepsRecorded` is the
premise of the trial's `serialKeeps` (`serializable-rerun/model.sw`): a rule
every body keeps alone holds after any history. Each handler here is one
transaction or one statement, so a request is a body. A handler that ran two
transactions would be two bodies, and would need its theorem for each. Not
run here.

**How much is the author's work.** The rule (3 lines), the write's theorem
(15 on the library's lemmas for what `set` and `insert` leave, from 28; a
tactic that walked a write would leave about 5: `sql-library.md`, "Tidied
before the ability is built on it"), and 6 to 12 for each handler or service
theorem. No
line is about handlers, transactions or the model's plumbing.

## 4. Beside a storage ability of the service's own

layered.sw's `Parcels.find` is an ability in the service's words. With `Sql`
it is a handler of five lines into the database **[run]**:

```
def Store.inDepot (prog: () → {Store, Sql Depot, Fail | e} a): {Sql Depot, Fail | e} a :=
  handle prog() with
    | return result => result
    | Store.find id, resume => resume (parcelById id).fetch.head
    | Store.add parcel, resume => resume (Parcels.table.insert parcel).save
```

A test stacks it on the model, and what an operation means is a theorem by
computing (`findMeans`). So the two meet with no new machinery, and the
approach-6 claim "the storage answers as the model does" is that one line for
each operation.

Does an author still want one? Mostly no. The named queries and writes
(`parcelById`, `deliver`) are already the service's vocabulary, they are
values that carry their meaning, and the model handler is the fake. A storage
ability earns its place when a layer must not know there are tables, or a
second storage is real. Then one thing to know: a transaction's row is
closed, so the storage handler goes inside it, `Sql.transaction (() =>
Store.inDepot (() => …))`, and the layer that says "together" is the layer
that knows the database.

## 5. The connection

- **The program never holds one.** There is no connection value in a
  service's code: `Sql.overPostgres` owns it, as `Files.onDisk` owns the
  disk. This is the decision that lets a pool come later.
- **Opened in `main`, round `Http.serveWith`,** after the settings are read
  and before the service listens: it connects, signs in and compares the live
  tables with `Schema.current` (P6), so a wrong password or a stale schema
  stops the program at the start, as a damaged file does in the lending desk.
- **Settings from Env:** `Sql.Settings.read "PARCELS_DB"` reads
  `PARCELS_DB_HOST`, `_PORT`, `_NAME`, `_USER` and `_PASSWORD` (a `Secret`),
  in `{Env, Fail}` **[run]**.
- **One connection for each worker now.** How requests share a program isn't
  decided; whatever is, a handler installed for each worker gives each its
  connection with no change to a service.
- **Decided now, so a pool changes no program:** nothing a program can say
  depends on which connection carries it. The level is in each `BEGIN` and
  the start-up settings (rule 1), there is no `set`, temporary table, lock or
  named prepared statement in the surface, and a transaction's begin and end
  are operations the handler sees, so a pool knows which statements must
  share a connection (those between the marks) and may send any other
  anywhere.
- **A lost connection** outside a transaction is reopened for the next
  statement (the session probe did this for a first statement); inside one it
  is a `Fail`, and at `COMMIT` the "nobody knows" `Fail`, never run again.

## 6. What the open decisions change

- **D4205, a broken database is a `Fail`** (recommended yes). With yes, the
  `Fail` is performed by `Sql.overPostgres` itself, outside the service: rows
  stay as written above, `save` has no `Fail` in its type, and a transaction
  can't catch it (the take-back code sits inside the body's handler; the
  connection's failure is raised outside it) **[guess, from how clauses
  run]**. With no, `fetch`, `save` and `transaction` each gain a `Throw
  Sql.Down`, the transaction's closed row gains it, every handler maps it to
  a response, and each handler theorem gains a case for each operation.
  Either way `fetch` keeps a `Fail` for cells that don't read as rows, and a
  transaction out of tries is a `Fail`. One thing follows from yes: `Http`
  answers a `Fail` with 500, and the trial says a transaction out of tries
  should be a 503.
- **D4206, SQL files as the truth about the tables.** It changes where
  `Schema.current` comes from (a tool reading the files, or the hand-written
  value) and nothing in the ability: the `faults = []` theorems and the check
  at connecting compare with the same value either way.

## 7. Stages

In agent hours, scaled on the library (23 minutes) and the protocol (30).

| # | Stage | Needs | Hours |
|---|---|---|---|
| 1 | `Sql` ability in the library: `Reading`, the operations, `fetch`, `save`, `transaction`, `onModel`, `recording`, the laws, an example, a guide page | nothing; the probe is the draft | 0.5 |
| 2 | Fix the closed-row panic, with the trial's three refusals as tests on a parameterised ability | nothing | 0.3 |
| 3 | Readers: `Sql.Stored.read`, a table's reader, the law for each cell so a table's read-back is one line | 1 | 0.4 |
| 4 | `Sql.overPostgres`: connect and sign in, a statement as an exchange, the transaction by the trial's rules 1 to 9, the schema compared at connecting, settings | 1, 3, the connection (SW-7964) | 1 |
| 5 | The trust tests against a real server: P1 to P5 and P8 for each combinator with generated queries, the trial's scenarios through the library's handler, a lone statement meeting a conflict | 4, question 2 | 0.75 |
| 6 | The parcel service as a guide chapter, with its theorems | 1; better after the routes can be named | 0.4 |
| 7 | Totals and joins in pipes, or checked SQL text, each a way to make a `Sql.Reading` | 1 | their own papers |
| 8 | A pool | 4, the concurrency decision | later |

Stages 1 to 3 can start now and run side by side.

## 8. Questions for Matt

1. **Should a handler's type be able to say "this only reads the
   database"?** Today's design has one ability, so `listed` and `delivered`
   both say `{Sql Depot}`, and "a GET changes nothing" is a theorem (one word
   for each route here). The other way is two abilities, so `listed` says
   `{Sql.Read Depot}` and `delivered` says `{Sql.Read Depot, Sql.Write
   Depot}`: the type says it, and every writing function, every transaction
   and every handler names two. *Recommend one ability.* It changes stage 1.
2. **May the tests that back the trust list need a PostgreSQL server?**
   Stage 5 compares the model with a real server; it can't be done without
   one. It would be its own task (`task test:postgres`), run by the rolling
   check and never by a lane, with the server from the dev shell. *Recommend
   yes.* Without it, the claim "each statement means what the model says"
   stays untested.
3. **In the first version, does the caller supply a new row's number?** The
   model has no generated keys, so `book` takes the parcel's id in the
   request. Numbers given by the database need the model to say which number
   comes back without promising what a sequence doesn't (they skip when a
   transaction is taken back). *Recommend: yes for the first version, and
   generated keys as their own stage straight after stage 4,* since most real
   services want them.

## 9. Not settled

- A wait between tries, and how many tries: the trial's numbers, untouched.
- What a `set` or `change` refused inside a transaction costs on the wire (a
  savepoint for each, or only for writes that can be refused by an error).
- `Sql.Order` as two ways round against every arrangement (§2).
- The 503 for a transaction out of tries, under D4205.
- A read-only transaction that waits for a safe moment (the trial's rule
  11): it would be a second entry point, `Sql.report`, and is where a
  reads-only type would pay if question 1 goes the other way.
