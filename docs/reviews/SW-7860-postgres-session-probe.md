# The Postgres conversation, written as a program (SW-7860)

24 December 2026. [postgres.md](../proposals/postgres.md)'s client over a
pretend network, with [typed-database.md](../proposals/typed-database.md)'s
layer and the lending desk of [SW-7851](SW-7851-typed-database-probe.md) on
top. In [postgres-session-probe/](postgres-session-probe/): `stitchwort test
session.sw` (19 tests, 2 theorems), and `local-helper-row.sw.txt`, a program
the compiler refuses and shouldn't.

**No byte has met a real Postgres.** The server is a pretend one, written
from the same documentation by the same author, so a misreading would be on
both sides. Sign-in is trust or a plain password. Protocol facts were read
today in PostgreSQL 19's documentation; pages are named in brackets and
listed at the end.

**In short.** The design holds. The desk's statements run through the bytes,
cut at every byte or not at all, and the desk serves HTTP with its database
on the same network. Lending a tool is four writes to the server, commit
included. Neither paper's shape changes, but twelve details do (seven in
postgres.md, five in typed-database.md), the weightiest about when a write
counts as saved.

## What worked as the papers say

- **One write a statement, read to ReadyForQuery.** After an error the
  server discards up to Sync and then sends exactly one ReadyForQuery
  [flow], so the client is never out of step.
- **`BEGIN` waits for the first statement** and travels with it. A
  transaction dropped before that sends nothing at all.
- **A transaction catches nothing.** A refusal thrown inside is rolled back
  by the next statement from outside it, or at the request's end.
- **`Net` twice in a row**: solved as in SW-7855. `Sql.overNet` takes a
  program that may use `Net` itself.
- **Proved** (`Talk.readyAgain`, minutes of work): after an error, whatever
  messages arrive before ReadyForQuery, the exchange ends there with the
  first error and the server's status. It is about decoded messages; a byte
  sequence that isn't one closes the connection instead.

## When something goes wrong outside

| What happens | The program gets | Kept |
|---|---|---|
| The server closed while the connection was idle | nothing: reconnected before sending | all |
| It hangs up on a table function's read, or on a transaction's first statement | nothing: sent again, once, on a new connection | all |
| It hangs up later in a transaction | a `Fail` | nothing |
| It hangs up on a write outside a transaction, or on `COMMIT` | a `Fail`: "nobody knows whether…" (08007) | either; both tested |
| Nonsense, or an unknown message type | a `Fail`, and the connection is closed | as for hanging up |
| Silence | the same, after 5 s | as for hanging up |
| A notice between any two messages | nothing; its code goes to the log | all |

**Reconnecting is safe** when nothing was sent, or when what was sent can't
have been saved: a read by the table functions, or a transaction whose
`COMMIT` wasn't sent, since an open transaction is rolled back when the
connection ends [flow §54.2.9]. **It is not safe** for a write outside a
transaction, which "might be committed before the disconnection is
recognized" [same], for `COMMIT`, or for SQL the program wrote itself.

## What must change in postgres.md

1. **§3: an answer counts only at ReadyForQuery.** Outside a block it is Sync
   that commits [flow §54.2.3], so CommandComplete isn't yet "saved", and an
   error can follow it (tested).
2. **§5: the transaction's mark carries its depth**: `within: (Nat, …)`,
   `step: (Nat, …)`. The paper guessed this. With a depth, a scope inside
   another is a savepoint, and one that is dropped takes back only its own
   writes (tested). Without it an inner `Begin` looks like a new transaction
   after a dropped one. Savepoints opened, and released, travel with the next
   statement and cost no round trip.
3. **§5: a connection lost inside a transaction must stay lost until the
   transaction ends.** If the program swallows the error, a handler that
   quietly reconnects would run the rest outside any transaction (tested).
4. **§5, rule 1 (an answer still owed when work is dropped) can't arise
   here.** The handler hears each exchange out before the program resumes, and
   whatever drops the handler drops its record too *(reasoned, not tested)*.
   A slow statement is the handler's own time limit: it closes the connection.
   So CancelRequest leaves the first version. A pool would bring it back.
5. **§5: `COMMIT` can fail without an error.** In a failed block the server
   answers it with the tag `ROLLBACK` [commit]. The client checks the block's
   status first and the tag after.
6. **§5: look before sending.** A `receive` with no wait, before a statement
   outside a transaction, finds a dead connection while reconnecting is still
   safe. With the look removed, the test for it fails.
7. **§3 and wire.sw: a limit on a message's length.** wire.sw answers `None`
   both for "wait for more" and for a length under 4, so it would wait for
   ever; and the bytes of an HTTP answer read as a message of over a gigabyte.
   The probe refuses unknown types and over-long messages at once, as libpq
   does [fe-protocol3.c].

## What must change in typed-database.md

1. **`Table.change` must be a transaction itself.** `for update` holds a row
   only until its transaction ends [locking], so outside one the lock is gone before the
   write. The paper says "in the enclosing transaction", and nothing makes
   there be one. As a scope of its own it costs no round trip inside another.
   The request must also say it locks; the earlier probe's `Find` couldn't.
2. **The fake accepts what Postgres refuses.** `/tools/99999999999999999999`
   is a 404 on the fake (by its code) and a 500 through the bytes, since a bigint stops at
   9223372036854775807 [numeric] (tested). A text holding a zero character
   would be another [character]. The fake should refuse both, and `find`
   answer `None` for a key no column can hold.
3. **A null in a filter** must be written `is null`: `= $1` with a null
   matches nothing [comparison], though the fake, by its code, finds the row.
4. **Cells need the column's type number** from RowDescription, so Describe
   goes with every statement, and there are more types than cells: `sum` of a
   bigint is `numeric` [aggregate], which the probe refuses by name (tested).
5. **A clash's column from its constraint** works through Postgres's usual
   names here (`tools_name_key`); `Schema.sw` must carry the pairs, as §2 says.

## Sizes

| Part | Lines | Without comments and blanks |
|---|---|---|
| 1. The wire | 149 | 111 |
| 2. One exchange, with the proofs | 86 | 66 |
| 3. The connection and its transactions | 270 | 210 |
| 4. The typed layer, statements and cells included | 335 | 227 |
| 5. The pretend server | 423 | 366 |
| 6. The desk | 138 | 93 |
| 7. Tests | 278 | 221 |

Parts 1 to 3 are 505 lines, against the paper's guess of 650 for protocol and
connection. The probe leaves out SCRAM, cancelling, and wire.sw's round-trip
proof. Two thirds of part 3 is about scopes and lost connections, which the
paper's size doesn't mention.

## What is needed first

**From the library:**

- `Net.connect` with a time limit, as http-client.md also asks.
- A scripted peer that answers what it hears. `Net.scripted`'s peers say their
  lines without waiting to be asked, so the look at an idle connection takes
  the next answer for news (tested; a `Waits` before each answer avoids it).
  The probe wrote its own server, a quarter of the file. The HTTP client could
  use such a peer too.
- Big-endian numbers to and from `Bytes`: ten lines, worth having in std.

**From the language:** nothing. One thing to fix: a handler that calls a
callback from a *local* helper can't go round a program that may run for ever,
such as a server (`E-PARTIAL`); the same call from the clause itself, or from
a top-level definition, is accepted. The message explains the rule but not
that way out.

**Next, before more design:** part 1 and 2 against a real server, for the one
thing this can't show. The statements to try first are `BEGIN` with another
statement before one Sync, and an insert between `SAVEPOINT` and `RELEASE` in
one write; the documentation allows both, and every transaction here relies
on them.

## Questions for Matt

None: no answer would change what comes next.

## Sources

`https://www.postgresql.org/docs/current/`: `protocol-flow.html` [flow],
`protocol-message-formats.html`, `protocol-error-fields.html`,
`sql-commit.html` [commit], `sql-savepoint.html`, `sql-rollback-to.html`,
`errcodes-appendix.html`, `datatype-numeric.html` [numeric],
`datatype-character.html` [character], `functions-aggregate.html`
[aggregate], `explicit-locking.html` [locking], `functions-comparison.html`
[comparison]. libpq: `src/interfaces/libpq/fe-protocol3.c` in
`github.com/postgres/postgres` (`VALID_LONG_MESSAGE_TYPE`), on `master`.
