# Review: does `Sql.overPostgres` do what `Sql.onModel` says? (SW-8020)

Reviewed at 523136518d (`Sql/OverPostgres.sw`, `Sql/Ability.sw`,
`Postgres/Connection.sw`, `Postgres/Exchange.sw`), 24 Dec 2026, with the
batch 38 compiler, scripted servers (`Net.expecting`) and PostgreSQL 18.7
started as `docs/reviews/postgres-conformance/run.sh` does. Probes and
their output are in [SW-8020-probes/](SW-8020-probes/).

## Verdict

For a program that uses the four functions an author is told to use
(`fetch`, `save`, `Sql.transaction`, and a write's `then`), I found no
place where the handler answers something the model wouldn't, saves
something the model says is not saved, or reports a lost `COMMIT` as
saved or as not saved. Every disagreement I could produce is of the kind
the trust list already allows: the handler fails with `Fail` and nothing
was saved (or, at a lost `COMMIT` or lone write, nobody knows, and it says
so).

One finding breaks the promise, and it needs only the ability's public
operation: **a transaction begun with `Sql.mark Begin` by hand is run
again at a conflict with everything it did outside the database done
twice**, and the file's doc says running again is safe without saying
that this holds only for `Sql.transaction` (finding 1). Three smaller
ones follow.

## Findings

### 1. High: `Sql.mark` by hand, and what is done outside happens twice

`Sql.overPostgres` resumes the continuation kept from `Begin`. That is
sound for `Sql.transaction`, whose body's row is closed. But `mark` is an
ordinary operation of a public ability, the program's row under the
handler is `{Sql db, Net, Clock, Fail | e}`, and nothing stops a program
writing `Sql.mark Begin`, doing something in `Net`, `IO` or `e`, and
`Sql.mark Commit`. `OverPostgres.sw`'s own doc and "Step 4" both speak of
programs that do so ("a transaction it began with `Sql.mark`").

- **Ran (scripted):** `by-hand-scripted.sw.txt`: `Begin`, a read, a note
  in a `State` handled *outside* the handler ("mail sent: N taken"), a
  write, `Commit`; the server answers 40001 at `COMMIT`, then all is well.
  **Result:** `["mail sent: 0 taken", "mail sent: 1 taken"]`, program
  answers "done". The note was made twice, and the first from a read of a
  transaction that never committed.
- **Ran (PostgreSQL 18.7):** `raced` in `real-server.sw.txt`: the same
  shape, with a rival transaction on a second connection between the read
  and the write. A real 40001 came, the handler ran again, and the outside
  `State` held `run saw [] | rival saw 0 | run saw [rival] | no rival`:
  the program acted outside on "no seats taken", which no serial order of
  the two transactions gives it (the rival committed first and the final
  row is `ada1`).
- **The model says:** one run, one note, and the read's answer is the
  state's.
- **PostgreSQL's manual:** "applications must not depend on results read
  during a transaction that later aborted" and "It is important to retry
  the complete transaction, including all logic that decides which SQL to
  issue" (transaction-iso.html, "Serializable Isolation Level";
  mvcc-serialization-failure-handling.html).
- **Where an author reads it:** `Sql.transaction`'s doc says the body may
  be run again and why that is safe. `OverPostgres.sw` says "Running again
  is safe because the body's row is closed", true only of
  `Sql.transaction`. The ability's doc says the operations "are the
  library's own" but not that using `mark` directly loses the guarantee.
  The language guide doesn't mention the handler at all yet.
- **Ways out** (a decision on what authors may write, so Matt's): make
  `mark` unreachable for authors if the language can hide an operation;
  or have the handler refuse to run a hand-begun transaction again (it
  can't tell the two apart today, so `Begin` would need to say whether it
  came from `Sql.transaction`, e.g. a `Mark` constructor only the library
  can build); at the least, say it in all three docs.

### 2. Medium: any statement the server refuses stops the whole program, and a request can cause one

A refusal that is not a conflict ends the handler: `Sql.Live.fail` closes
the connection and the program is never resumed. Under
`Sql.overPostgres … (() => Http.serveWith …)` that is the service. This
is next to SW-8017 (a lost connection stops the service) but is not a
lost connection: the connection is rolled back, in step and usable.

- **Ran (PostgreSQL 18.7):** a check constraint inside a nested
  transaction (23514), a deferred unique constraint at `COMMIT` (23505), a
  lone statement refused at its end (23505), a dropped column (42703), a
  dropped table (42P01): each "HANDLER FAILED", nothing saved (checked by
  a read on a new connection each time).
- **The model says:** a write the model saves, or refuses with a
  `Sql.Clash` the program goes on from. `Sql.Table.set`'s doc names two
  such cases itself (a unique constraint over several columns, keys moved
  past each other); a value longer than a `varchar(n)` (22001) is a third
  that a request's data can reach if the live table has one, which
  `Sql.Kind.takes` reads as text (type number 1043).
- It is a `Fail` with nothing saved, so it is inside the trust list's
  "a real database can fail where the model can't". The cost is
  availability, not a wrong promise. **For SW-8017:** after such a
  refusal the handler has already sent `ROLLBACK` and the connection is
  idle, so failing only the transaction (or the request) and carrying on
  is safe as far as the database goes.

### 3. Low: one wrong "nothing of it was saved"

`Sql.Live.send` treats a statement that leaves the server outside a
transaction as a failure, and `Sql.Live.stopped` then says "the database
failed inside a transaction, and nothing of it was saved". If the
statement was a hand-written `COMMIT` (a `Sql.Reading` or `Sql.Step` with
SQL text of the author's own), everything before it *was* saved. Read,
not run. It needs SQL text that is a lie about its meaning (trust item
5), so it is low; the message could say "the transaction was ended by a
statement of its own; what was saved is not known".

### 4. Low: wording and edges

- A lone statement on a connection found closed before anything was sent
  (`Gone`) is reported as "the database refused a statement: the
  connection was found closed; nothing was sent". Nothing was refused,
  and this is the one loss that is certainly safe to send again
  (SW-8017).
- `tries := 0` makes every operation fail with "met a conflict on each of
  its 0 tries" with nothing sent. Read, not run.
- A program whose own `Fail` ends it inside a hand-begun transaction has
  its reason replaced by "the program ended inside a transaction, which
  was taken back".
- Three tries follow each other at once, with no wait; under a real
  conflict storm the third try is likely to meet the same rival. Not a
  correctness matter.

## 1. The table: each operation against each server behaviour

"Fail" is the handler's own `Fail`: the program is not resumed and the
connection is closed. "Model allows" means the outcome is one the model
gives, or the trust list's "the database failed and nothing was saved /
nobody knows". R = run on PostgreSQL 18.7, S = an existing scripted test
in `OverPostgresTests.sw` (all 17 pass), P = my scripted probe, read =
by reading only.

**`ask` (a `fetch`)**

| Server | Outside a transaction | Inside one | Left in the database | Model allows |
|---|---|---|---|---|
| answers | the rows, after `ReadyForQuery` (so after the one-statement transaction committed) | the rows; believed outside only after `COMMIT` | nothing | yes (R, S) |
| error, not a conflict | Fail "the database refused a statement" | Fail "nothing of it was saved", `ROLLBACK` sent | nothing | yes, as a failure (R; finding 2) |
| 40001 / 40P01 at the statement | sent again, up to `tries`; then Fail "nothing was saved" | `ROLLBACK`, the outermost transaction from `Begin` again; after `tries`, Fail | nothing of the failed try | yes (S; R for 40001 inside) |
| connection lost | Fail "if it was a write nobody knows" | Fail "nothing of it was saved" (true: no `COMMIT` is ever in the same write as a statement) | nothing | yes (R, by `pg_terminate_backend`) |
| malformed answer (out of order, bad bytes, a value not UTF-8, rows over `maxBytes`, silent 30 s) | connection dropped; as "connection lost" | same | nothing | yes (S for the connection; read for the handler) |
| rows that don't fit the type | the *program's* `Fail` "the database's answer doesn't read: table.column: …" | same; `Sql.transaction` then takes back and commits the reads | nothing | yes ("fails only on a real database"); R, section 6 |

**`write` (a `save`)**

| Server | Outside a transaction | Inside one | Left in the database | Model allows |
|---|---|---|---|---|
| does it | `Ok ()`; one statement, or `BEGIN…COMMIT` for several steps | `Ok ()`; steps under `SAVEPOINT write` when there are several | the write (inside: once the transaction commits) | yes (R, S) |
| refused before sending (`refused`) | `Err clash`, nothing sent | same | nothing | yes, the model's `apply` gives the same clash (S) |
| refused by rows (`noRow` with no row, `atRows` with enough) | `Err clash`; several steps: `ROLLBACK TO SAVEPOINT body; COMMIT` | `Err clash`; several steps: `ROLLBACK TO SAVEPOINT write; RELEASE` travel with the next statement | nothing of the write; the rest of the transaction stands | yes (R: `D refused`, `D` absent; S) |
| refused by an error | Fail | Fail, `ROLLBACK` | nothing, of the write or the transaction | as a failure; the model may say saved or a clash (finding 2) (R) |
| error at the end of a lone statement (after `CommandComplete`) | Fail "refused a statement" | n/a | nothing | yes (R: deferred unique) |
| 40001 / 40P01 | sent again (one step), or the transaction of steps again | outermost transaction again | nothing of the failed try | yes (S) |
| connection lost at a step | one step: Fail "nobody knows"; several: Fail "nothing saved" | Fail "nothing saved" | one lone step: unknown; else nothing | yes (read; S for the connection) |
| connection lost at the `COMMIT` of several lone steps | Fail "nobody knows"; after a clash, "nothing saved" (right: `ROLLBACK TO SAVEPOINT body` is ahead of that `COMMIT`) | n/a | unknown; after a clash nothing | yes (read) |

**`mark`**

| Server | `Begin` | `Commit` | `TakeBack` | Model allows |
|---|---|---|---|---|
| answers | outermost: nothing sent (`BEGIN ISOLATION LEVEL SERIALIZABLE; SAVEPOINT body` wait for the first statement); nested: `SAVEPOINT nested` waits likewise | outermost: `COMMIT` (nothing if nothing was sent); nested: `RELEASE SAVEPOINT nested` | outermost: `ROLLBACK TO SAVEPOINT body; COMMIT`; nested: `ROLLBACK TO SAVEPOINT nested; RELEASE SAVEPOINT nested` | yes (R, S) |
| `COMMIT` answered `ROLLBACK` (the transaction was aborted) | | Fail "the server rolled the transaction back" | same | yes (read; the tag is as sql-commit.html says) |
| error at `COMMIT`, not a conflict | | Fail "nothing of it was saved" | same | yes (R: deferred unique, 23505 at `COMMIT`, count 0 after) |
| 40001 / 40P01 at `COMMIT` | | run again from `Begin`, no `ROLLBACK` sent (the server is idle) | run again: a refusal is believed only once its reads commit | yes for `Sql.transaction` (S); **no for marks by hand (finding 1)** |
| connection lost | found closed at `Begin`: Fail, nothing sent | Fail "nobody knows whether the transaction was saved", never run again | Fail "nothing of it was saved" (right) | yes (S for `Commit`; read for `TakeBack`) |
| unmatched | | Fail "never begun" (the model: nothing happens) | same | stricter than the model |
| program ends inside | Fail "ended inside a transaction", `ROLLBACK` | | | stricter (S) |

## 2. Running again

- **The handler's own state** is the `Sql.Live` value passed to the
  continuation: a run again starts from a fresh one (`depth = 1`,
  `begun = False`, `unsent` the opening, `again` with one try fewer).
  Nothing of the first try's `unsent` or `depth` survives. Read; and the
  scripted tests compare every byte sent on the second try.
- **The connection:** after a conflict at a statement the server is in a
  failed transaction and `rolledBack` sends `ROLLBACK`; after one at
  `COMMIT` it is idle and nothing is sent. Savepoints die with the
  transaction. If that `ROLLBACK` is itself lost, the second try's first
  write finds the connection closed and fails "nothing saved". Read.
- **The parser of answers:** an exchange ends only at `ReadyForQuery`,
  and any other ending (silence, disorder, bad bytes) drops the
  connection, so no bytes of a first try can be read as a second try's
  answer. Read, with `Postgres.Exchange`'s laws.
- **Saved twice?** The body is run again only after the server answered
  an error with code 40001 or 40P01, at a statement or at `COMMIT`; an
  error answer to `COMMIT` means not committed. A `COMMIT` with no answer
  is never run again. A lone statement is sent again only after such an
  error to that statement, which is its whole transaction ("close"
  meaning "commit if no error, or roll back if error", protocol-flow.html,
  "Extended Query"). I found no path that saves twice.
- **Outside effects twice?** Not through `Sql.transaction`. Yes through
  `Sql.mark` by hand: finding 1. What the program handles *between* the
  handler and the transaction is as it was at `Begin` (existing test);
  what is handled *outside* the handler is not rolled back (my probe),
  which only matters for marks by hand.

## 3. Savepoints

PostgreSQL's rules, from the manual: an older savepoint of the same name
is "inaccessible until newer identically-named savepoints are released",
and "releasing the newer savepoint … will cause the older one to again
become accessible" (sql-savepoint.html); `ROLLBACK TO SAVEPOINT` keeps
the savepoint and "implicitly destroys all savepoints that were
established after the named savepoint" (sql-rollback-to.html); "It is not
possible to release a savepoint when the transaction is in an aborted
state" (sql-release-savepoint.html).

- The handler uses three names: `body` once, `nested` once for each
  nested transaction, `write` for a write of several steps. `nested`
  savepoints are opened and closed strictly as a stack, and `write` is
  always closed (released, or rolled back to and released) before
  anything else is opened, in the order of the `unsent` queue. So the
  most recent savepoint of a name is always the right one. Read.
- **Ran (PostgreSQL 18.7), `savepoints`:** in one transaction: a write; a
  nested one that throws; a nested one kept; a two-step write that
  clashes at its second step; a nested one holding a nested one that
  throws, then a write; a nested one with a clashing write, a write and a
  throw; two more that throw in a row. Inside and after: `A;C;F`, which
  is what the model gives.
- **A statement into an aborted transaction?** No path: every error
  inside a transaction goes to `Sql.Live.stopped`, which either rolls the
  whole transaction back and runs again, or ends the handler. The
  handler never tries to recover from an error with `ROLLBACK TO
  SAVEPOINT`, and a clash is rows, not an error. The savepoint statements
  travel in the same write as the next statement; if that one errors, the
  server skips the rest and the transaction is aborted as a whole. Ran: a
  refusal inside a nested transaction ended the handler with nothing
  saved (`A2` absent afterwards).
- **A conflict inside a nested one** runs the outermost again: the same
  code path as any statement (read; no test of its own).

## 4. Serializable

- **Every statement is in a serializable transaction.** Transactions and
  lone writes of several steps say `BEGIN ISOLATION LEVEL SERIALIZABLE`.
  A lone `fetch` or one-step `save` relies on the start-up message's
  `default_transaction_isolation = serializable`. **Ran:** `show
  transaction_isolation` lone and inside a transaction: `serializable`
  both; and again after `alter role desk set default_transaction_isolation
  to 'read committed'` and the same on the database: still `serializable`
  both. Not checked: a connection pooler between the two, which may drop
  start-up settings; `Sql.verify` could ask `show transaction_isolation`
  once when it connects.
- **What the manual promises a reader:** "any data read from a permanent
  user table not be considered valid until the transaction which read it
  has successfully committed. This is true even for read-only
  transactions, except that data read within a *deferrable* read-only
  transaction is known to be valid as soon as it is read"
  (transaction-iso.html).
- **Does the handler hand out rows from a transaction that then fails?**
  Yes, to the transaction's body, as it must; the body can do nothing
  with them outside (its row), a refusal or `Fail` built from them is
  believed only after `ROLLBACK TO SAVEPOINT body; COMMIT` succeeds, and
  a returned value only after `COMMIT`. A lone `fetch`'s rows are handed
  over only at `ReadyForQuery`, after its transaction committed. So a
  program acts outside only on committed reads, **except by hand marks
  (finding 1)**, where I showed it acting on a read no serial order gives.
- Unique violations: the manual warns they can appear in serializable
  transactions "even after explicitly checking that the key isn't present"
  unless all writers check first. The library asks (`on conflict do
  nothing returning`, guard reads) and a 23505 that comes anyway is a
  Fail with nothing saved, not a `Sql.Clash`, as rule 8 wants.

## 5. The lost `COMMIT`

Paths that send a `COMMIT`: `Commit` at depth 1, `TakeBack` at depth 1,
and a lone write of several steps (with and without a clash). A lone
statement commits at `Sync`.

| Path | Lost before the answer | Right? |
|---|---|---|
| `Commit` | "nobody knows whether the transaction was saved", never again | yes (S) |
| `TakeBack` | "nothing of it was saved" | yes: the writes went back to the savepoint ahead of the `COMMIT` in the same write |
| lone write, several steps, no clash | "nobody knows" | yes |
| lone write, several steps, after a clash | "nothing of it was saved" | yes, as `TakeBack` |
| lone statement | "if it was a write nobody knows whether it was saved" | yes (R) |

No path reports it as saved, and none as not saved where a write could
have been. The one wrong "nothing was saved" is finding 3.

## 6. Reads that don't fit

Ran on PostgreSQL 18.7 with the `Courier` table of `Ability.sw`'s doc
against a live table changed under it:

| Live table | `Couriers.table.all.fetch` |
|---|---|
| empty | `Ok`, 0 rows |
| a null `id` | Fail "couriers.id: a null, and the type here is not an Option" |
| `id = -1` | Fail "couriers.id: a negative number, and the type here is Nat" |
| a null `name` | Fail "couriers.name: a null, …" |
| `id numeric` | Fail "expected bigint, and the column's type number is 1700" |
| `id text`, `id boolean` | Fail, type number 25, 16 |
| columns in another order | `Ok` (the select names its columns) |
| a column dropped, the table dropped | the handler's Fail, 42703, 42P01 (finding 2) |

Each is a `Fail` that names table and column and never the value; none
can be read as an empty answer, since the first row that doesn't fit
fails the whole read. These are the *program's* `Fail` (from
`Sql.Reading.fetch`), so a program that wraps a fetch in `Fail.toResult`
and treats `Err` as "none" would hide them; that is the author's own
choice and visible in the code. A value that isn't UTF-8 can't arrive
with `client_encoding = UTF8` asked for; if it did, the exchange ends out
of step and the connection is dropped (read).

## For SW-8017 (what is safe to run again after a loss)

- Safe, since no `COMMIT`, explicit or at `Sync`, was in the lost write:
  a connection found closed by the look before sending (`Gone`); a loss
  at any statement inside a transaction (`Sql.Live.send`, `steps`); a
  loss in the steps of a lone several-step write; a loss at a
  `TakeBack`'s or a clashed write's close.
- Not safe: a loss at `Commit`, at the `COMMIT` of a lone several-step
  write without a clash, and under any lone statement that isn't a read.
  A lone `ask` is a read by the ability's meaning, so it could be sent
  again, on trust item 5 for hand-written text.
- Running again after a reconnect resumes the same kept continuation, so
  finding 1 applies to it too, and more often.
- After a loss by silence (30 s) the server may still be running the
  statement and holding its locks when the second try arrives on a new
  connection. Not verified.
- Finding 2: the same "fail the request, keep the service" question
  arises for refused statements, where the connection is known good.

## Not checked

- A loss at `COMMIT` on a real server (only scripted, existing test);
  deadlock 40P01 on a real server; a conflict inside a nested transaction
  as a test of its own; `--js` and the other runners (probes ran on
  `run`'s default only).
- That each library statement means what the model says (trust item 1),
  `Sql.verify`, `add`, the lost-connection behaviour being changed in
  SW-8017.
- A pooler in front of the server; a hot standby.
- The compiler's check that a transaction body's row is closed.
