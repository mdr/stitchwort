# Serializable transactions that run again on a conflict: tried (SW-7966)

24 December 2026. D4203 says a proof about a transaction may assume it ran
alone, "and make it true: serializable, run again on a conflict". This is the
first time the re-running was tried: two connections against PostgreSQL 18.7
on this machine, first from Python, then from the session probe's Stitchwort
client ([SW-7860](SW-7860-postgres-session-probe.md)) with a transaction
handler added. Programs and captured output are in
[serializable-rerun/](serializable-rerun/). Quotes are from PostgreSQL's
current documentation (version 19), read today; sources at the end.

## The answer

**Yes, it works, and it is small.** A transaction is a handler over a body
that is a function; on a conflict the handler drops the rest of the body and
calls it again. The handler is 48 lines on the existing client, needed no
change to the wire or the connection code beyond the words of `BEGIN`, and
every scenario gave the right answer on its first run (`rerun.txt`). With
nobody else about it costs no extra round trip.

**But "serializable, run again on 40001" is not the whole rule.** Five things
must also hold, each found or confirmed by a run:

1. **A refusal must be committed before it is believed.** The body's reads
   count only once `COMMIT` succeeds, so a thrown refusal can't just roll
   back. The handler takes back the body's writes to a savepoint and commits
   the reads (rule 5).
2. **A unique-index clash reported as 23505 breaks the picture.** A
   transaction was told a code was taken by a row it could not see, and then
   committed: no order of the two transactions gives that. `insert … on
   conflict do nothing` gives a 40001 instead, and the second run sees the
   row. This changes typed-database.md's `Table.insert` (rule 8).
3. **A connection lost at `COMMIT` is unknown, and is never run again.** The
   client saw the same silence with the booking saved and with it lost; run
   again blindly it booked twice (rule 6).
4. **Everything that writes the tables must be Serializable**, single
   statements outside a transaction included. The promise is about "a set of
   Serializable transactions" only (rule 1).
5. **Conflicts are not only real ones.** Two bookings for *different* events,
   statements alternating, conflicted every single round on a small table,
   and only on the same event once the rows were far apart ("The cost").

One thing I expected and couldn't show: a refusal made *wrong* by rolling
back instead of committing. In the one case built for it Postgres took the
other transaction back anyway (scenario 8). The rule stays, on the
documentation's words.

## What `Sql.transaction` should do

Rules an implementer can follow. `Sql.rerunning` and `Sql.attempt` in
`rerun.sw` (part 5) do 2 to 7 and 9; the rest is stated from the runs.

1. **Level.** Every transaction opens with `BEGIN ISOLATION LEVEL
   SERIALIZABLE`, written in the `BEGIN` so a pool can't lose it. The
   connection's start-up settings also carry
   `default_transaction_isolation=serializable`, so that a statement outside
   a transaction is a Serializable transaction of one statement. *(The
   setting was used by the rival connection only; a lone statement meeting
   40001 was not tried: see the end.)*
2. **The body is a function with a closed row**: `() → {Sql, Fail, Throw r}
   a`. `Sql.transaction (tries := 3) body`. The compiler refuses a body that
   uses `State` or `IO` from outside (`closed-row.sw.txt`). A function typed
   `{Sql, Fail}` is accepted as a body. A *caller* whose own row has no
   `Throw` is refused, so the library needs a second entry point for
   transactions that never refuse.
3. **The handler reads every answer before the body does.** On SQLSTATE
   40001 or 40P01 (or a constraint's error, rule 8), at any statement, it
   does not resume the body: the rest of the body is dropped. So a body can't
   swallow the error and carry on, and needn't know the codes exist. If the block is still open and failed
   (ReadyForQuery says `E`), send `ROLLBACK`; then run the body again from
   its beginning, on the same connection, with a new `BEGIN`.
4. **A value leaves only when `COMMIT` is answered `COMMIT`.** A 40001 on
   `COMMIT` runs the body again; the server has already rolled back
   (ReadyForQuery says `I`), so no `ROLLBACK` is sent. The first run's value
   is discarded and never seen.
5. **A refusal leaves only when `COMMIT` is answered `COMMIT` too.** The
   handler opens a savepoint under the body (it travels with `BEGIN` and the
   first statement). When the body throws: `ROLLBACK TO SAVEPOINT`, then
   `COMMIT`. If that `COMMIT` is refused with 40001 the body runs again, and
   may then not refuse. Send the two in one write (the probe uses two).
6. **Never run again**: a `COMMIT` whose answer didn't come (a `Fail`,
   "nobody knows whether the transaction was saved", 08007); a `Fail` from
   the body; any other error than those of rules 3 and 8. A connection lost
   *before* `COMMIT` was sent saved nothing, and may be run again as a try
   (the session probe does so for a first statement only).
7. **A limit on tries**, the caller's number. At the limit: a `Fail` that
   says so; nothing was saved. A service should answer it 503, not 500.
8. **A clash is asked for, not caught.** Inside a transaction an insert that
   may clash is `insert … on conflict do nothing returning …`: no row back
   means taken, by a row this transaction can see. Not a savepoint and a
   caught 23505. A 23505 can arrive anyway: for an update, a plain insert or
   a deferred constraint at `COMMIT`, when the other transaction saved its
   row without looking first. So can an exclusion constraint's 23P01. The
   error doesn't say whether this transaction could see the row. So it takes
   the transaction back and runs the body again, which then sees the row; at
   most three runs end so, and the last is told as it is, with the
   constraint's name, since a row that was always there refuses every run.
   *(Changed on 25 Dec 2026: this rule said a `Fail` at once. The runs are
   in SW-8278 for `Sql.overPostgres`, and in SW-8333 for
   `Postgres.Connection.transaction`.)*
9. **A transaction inside a body joins the outer one** as a savepoint. A
   conflict inside it re-runs the *outermost* body: the outer handler sees
   the answer first and drops everything, the inner handler included. The
   inner one's tries are never used. It can't be otherwise: after a 40001,
   `ROLLBACK TO SAVEPOINT` is accepted and the next write fails again
   (scenario 9). A refusal thrown by the inner one takes back its own writes
   and can be caught by the outer body, which goes on.
10. **`for update` is not needed** inside these transactions, and does no
    harm: it moves the failure to the locking read. The documentation says
    to remove such locks "where no longer needed due to the protections
    automatically provided by Serializable transactions".
11. **Later, not needed first:** a body that only reads can run `READ ONLY
    DEFERRABLE`: it waits for a safe moment and then "without any risk of
    contributing to or being canceled by a serialization failure". In the
    run the report waited for the writer and was right first time.

## What a theorem may assume

When `Sql.transaction body` returns a value or throws a refusal, there is
an order of all the transactions saved so far, this one among them, in
which each ran alone: `body` read the state left by those before it, the
value or refusal is what that single run gave, and its writes (none, for a
refusal) are in the state the next one read. Runs that were taken back
count for nothing: they left nothing in the database, and nothing in the
program because the body's row is closed. So a theorem about the body as a
pure function of the state, and a rule every body keeps when it runs alone,
hold for the real history. The order is the server's: it need not be the
order the transactions began or committed in, so a theorem may not say
"after every earlier commit". When the transaction ends in a `Fail`,
nothing was saved, except for the "nobody knows" failure, where a theorem
may assume neither. **Trusted, not proved:** PostgreSQL's implementation of
Serializable ("guaranteed to produce the same effect as running them one at
a time in some order"); that every program writing these tables uses
Serializable (P9, now also about the level); that each statement means what
the model says (P4, P5, unchanged); the handler itself, 48 lines; rule 8,
without which a clash is an answer outside any order; and that the body
uses nothing the server doesn't roll back: sequence and identity numbers
skip, and `now()` is the transaction's own.

The pure model is small and is in `model.sw` (checked): `serial run start
saved` runs the saved bodies one after another; `serialKeeps` proves that a
rule every body keeps alone holds after any history, in any order; and
`neverOverbooked` is the last-seat rule by it. The model has no conflicts
in it at all, which is the point.

## The evidence

### Two connections, from Python (`two.py`, output `two.txt`)

A minimal wire client (`pgwire.py`) so that a statement can be sent without
waiting, and so the statement an error answers is known exactly.

| Scenario | Read Committed | Serializable | Where the failure arrived | Run again |
|---|---|---|---|---|
| 1. Two bookings of the last seat | **both booked** | one booked | the second `COMMIT` (both had written); or the loser's `insert`, when the winner had already committed | refuses: no seats left |
| 2. One code twice, each looks first, no constraint | **two holders** | one | the second `COMMIT` | refuses: taken |
| 2. The same with a unique index | 23505 on the waiting insert | 40001 on the waiting insert | the statement | refuses: taken |
| 3. Somebody stays on call (a rule across rows) | **nobody on call** | one stays | the second `COMMIT` | refuses |
| 4. A read-only report beside a receipt and a batch close | **report of a closed batch says 10, batch then holds 110** (also at Repeatable Read) | report 10, batch 10 | the *receipt's* `COMMIT`; or the report's second read, when the receipt had committed between its reads | the receipt goes into batch 2; or the report says 110 |
| 4. The report `read only deferrable` | | the report's first read waits for the receipt | no failure | not needed |
| 5. A deadlock | 40P01 | 40P01 | the waiting statement, after `deadlock_timeout` (1 s here) | both transfers saved |

With `for update` (scenarios 1 and 3): at Read Committed the second
connection waits at the lock, then sees the new state and refuses, with no
error at all. At Serializable it waits and then fails with 40001: on the
`select … for update` itself when the row it locks was changed ("could not
serialize access due to concurrent update"), or on its later insert when
the row was only locked.

**Where a 40001 arrives**, then: on any statement, a read included, or on
`COMMIT`. On a statement the block is left failed (`E`) and wants a
`ROLLBACK`; on `COMMIT` it is already gone (`I`). The documentation doesn't
say where; this is from the runs.

| More scenarios | What happened |
|---|---|
| 6. The connection lost at `COMMIT` | A relay swallowed `COMMIT`, or passed it on and hung up: the client saw "the connection closed" both times; the booking was lost in one and saved in the other. Run again blindly after the second: **two bookings for ada** |
| 8. A refusal on what was read, ended by `ROLLBACK`, by `COMMIT`, or by `ROLLBACK TO` and `COMMIT` | All three: the receipt's `COMMIT` then failed, so the refusal was right. Reads inside a rolled-back savepoint still count (the third). I could not make a plain `ROLLBACK` give a wrong refusal |
| 9. After 40001 on a statement, `ROLLBACK TO SAVEPOINT` and go on | Accepted; the read works; the next write is 40001 again; `COMMIT` answers `ROLLBACK` |
| 10. One code twice, a unique index, nobody looks first | A plain insert in a savepoint: 23505, and the transaction then **reads no such row, and commits**. With `on conflict do nothing`: 40001 ("concurrent update"), and the second run gets no row back and sees the holder |

### In Stitchwort (`rerun.sw`, output `rerun.txt`, messages `rerun-messages.txt`)

`rival.py` joins the program to the server, as relay.py did, and plays the
other connection: a comment in a statement makes it run a rival booking (a
Serializable transaction that counts and inserts) before that statement or
before the next `COMMIT`, or lose the `COMMIT`.

| Scenario | Result | What the messages show |
|---|---|---|
| Nobody else | returned 1 | 4 writes for 3 statements: `BEGIN`, `SAVEPOINT` and the first read in one |
| A conflict on a statement, one seat | **refused: no seats**; booked: rival | 40001 on the insert; `ROLLBACK`; the body again reads 1 taken and refuses; `ROLLBACK TO`, `COMMIT` |
| The same, two seats | returned 2; rival, ada | the value is the second run's (the first would have been 1) |
| A conflict at `COMMIT`, one seat and two | refused; and returned 2 | 40001 on `COMMIT`, no `ROLLBACK`, the body again |
| A conflict on every try | failed: "met a conflict on each of its 3 tries; nothing of it was saved"; three rivals, no ada | |
| A refusal after a write | refused: barred; nothing booked | `ROLLBACK TO SAVEPOINT s1`, `COMMIT` |
| The same, a rival at its `COMMIT` | refused: barred; rival | the `COMMIT` succeeded: the write taken back did not cause a failure |
| A transaction inside another, a conflict in the inner | returned 23; rival, ada, bob | the outer body ran twice from its start; ada is booked once |
| A refusal inside, caught outside | returned 101; ada only | the inner writes were taken back, the outer saved |
| `State` handled inside the body | returned 102 | the count is 1, not 2: the first run's state went with it |
| `State` outside, with the row left open (`Sql.rerunning` called directly) | returned 2, **and 2 confirmations sent** for one booking | what the closed row prevents |
| `State` or `IO` outside, the row closed | refused by the compiler, `E-ABILITY` | `closed-row.sw.txt` |
| The connection lost at `COMMIT`, twice | failed: "nobody knows whether the transaction was saved … (08007)", with ada booked once and not at all | not run again |

A refusal decided on a stale read is re-checked: in the first row the first
run had decided to book, and the second refused. The other direction (a
first run that refuses on a stale read) is what rule 5 covers: such a
refusal reaches the program only after its own `COMMIT`.

## The cost

**Round trips** (a write and its answer), from `rerun-messages.txt`:

| Case | Writes |
|---|---|
| No conflict, *n* statements | *n* + 1, as before: `BEGIN` and the savepoint ride with the first, `COMMIT` is one |
| A conflict on statement *k* | *k*, then `ROLLBACK`, then the whole body again |
| A conflict at `COMMIT` | *n* + 1, then the whole body again |
| A refusal | 2 more (`ROLLBACK TO`, `COMMIT`); 1 if sent together. Before, a refusal cost one `ROLLBACK` at the next statement |

What Serializable costs the server (its read tracking) was not measured.

**How often**, 200 rounds, two connections each booking one seat at one of
four events (42 rounds fell on the same event):

| Run | Conflicts | Body runs for 400 bookings | Statements sent |
|---|---|---|---|
| Read Committed, statements alternating | 0 | 400 | 2000 |
| Serializable, one body after the other | 0 | 400 | 2000 |
| Serializable, alternating, empty table, 4 events | **200: every round**, all at `COMMIT`; 158 on *different* events | 600 | 3200 |
| The same with 20,000 bookings over 4 events | 200, the same | 600 | 3200 |
| The same with 20,000 bookings over 2,000 events | 42: the same-event rounds only | 442 | 2252 |

Strict alternation is the worst case: each round's two transactions fully
overlap. No transaction needed a third run. The false conflicts come from
the grain of the tracking, which is pages and whole tables, not rows: the
documentation speaks of "page-level predicate locks", and says "a
sequential scan will always necessitate a relation-level predicate lock".
Which of these applied in each run I didn't find out. So a new service's
tests, on small tables, will see far more re-runs than production would,
and the limit on tries should not be tuned on them.

## Papers this touches

- database-approaches.md §3, P7: "An ability handler can re-run a
  transaction's function, since the transaction is a thunk **[guess]**" is
  now run. P7's test should name rules 5 and 8.
- postgres.md §5: "Retry on a serialisation failure … not in the first
  version" is overtaken by D4203; the table of how `work` ends gains the
  refusal's `COMMIT`.
- typed-database.md §2 B: the savepoint round `Table.insert` becomes `on
  conflict do nothing` inside a transaction (rule 8). Which column clashed
  no longer comes from the constraint's name: a table with two unique
  columns needs a read to say which. Not designed here.

## Not tried

- A lone statement outside a transaction meeting 40001, and
  `default_transaction_isolation` in the client's own start-up settings.
- A deadlock, and a statement that waits on a lock past the client's time
  limit, through the Stitchwort handler (40P01 is treated as 40001; the
  Python run shows the server's side only).
- A wait between tries. With two connections none was needed; under load a
  short random wait is usual.
- More than two connections, a pool, and prepared (two-phase) transactions,
  where the documentation warns progress may wait.
- A refusal made wrong by `ROLLBACK`: one construction, which Postgres
  caught. Rule 5 rests on the documentation.
- `on conflict do nothing` through the Stitchwort client's `Table.insert`,
  and exclusion constraints (23P01).
- Any timing. PostgreSQL 18.7 only; the quotes are from version 19's pages.

## Sources

`https://www.postgresql.org/docs/current/transaction-iso.html`:

- Read Committed: "two successive `SELECT` commands can see different data,
  even though they are within a single transaction".
- Serializable: "any concurrent execution of a set of Serializable
  transactions is guaranteed to produce the same effect as running them one
  at a time in some order."
- "When relying on Serializable transactions to prevent anomalies, it is
  important that any data read from a permanent user table not be
  considered valid until the transaction which read it has successfully
  committed. This is true even for read-only transactions, except that data
  read within a *deferrable* read-only transaction is known to be valid as
  soon as it is read … In all other cases applications must not depend on
  results read during a transaction that later aborted; instead, they
  should retry the transaction until it succeeds."
- "it is possible to see unique constraint violations caused by conflicts
  with overlapping Serializable transactions even after explicitly checking
  that the key isn't present before attempting to insert it. This can be
  avoided by making sure that *all* Serializable transactions that insert
  potentially conflicting keys explicitly check if they can do so first."
- "`INSERT` with an `ON CONFLICT DO NOTHING` clause may have insertion not
  proceed for a row due to the outcome of another transaction whose effects
  are not visible to the `INSERT` snapshot. Again, this is only the case in
  Read Committed mode."
- "It is important that an environment which uses this technique have a
  generalized way of handling serialization failures (which always return
  with an SQLSTATE value of '40001')".
- "Eliminate explicit locks, `SELECT FOR UPDATE`, and `SELECT FOR SHARE`
  where no longer needed due to the protections automatically provided by
  Serializable transactions."
- "A sequential scan will always necessitate a relation-level predicate
  lock. This can result in an increased rate of serialization failures."

`https://www.postgresql.org/docs/current/mvcc-serialization-failure-handling.html`:

- "It may also be advisable to retry deadlock failures. These have the
  SQLSTATE code `40P01`".
- Of 23505 and 23P01: "This is effectively a serialization failure, but the
  server will not detect it as such … While it's recommendable to just
  retry `serialization_failure` errors unconditionally, more care is needed
  when retrying these other error codes, since they might represent
  persistent error conditions".
- "It is important to retry the complete transaction, including all logic
  that decides which SQL to issue and/or which values to use. Therefore,
  PostgreSQL does not offer an automatic retry facility, since it cannot do
  so with any guarantee of correctness."
- "Transaction retry does not guarantee that the retried transaction will
  complete; multiple retries may be needed."

`https://www.postgresql.org/docs/current/sql-set-transaction.html`: a
Serializable, read-only, deferrable transaction "may block when first
acquiring its snapshot, after which it is able to run without the normal
overhead of a `SERIALIZABLE` transaction and without any risk of
contributing to or being canceled by a serialization failure."

`https://www.postgresql.org/docs/current/protocol-flow.html`, Termination:
"For either normal or abnormal termination, any open transaction is rolled
back, not committed."

`src/backend/storage/lmgr/README-SSI` in `github.com/postgres/postgres`, on
`master`: "predicate locks must survive a subtransaction rollback", which
scenario 8's third run agrees with.
