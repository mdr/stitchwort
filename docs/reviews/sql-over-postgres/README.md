# `Sql.overPostgres`: transactions leave nothing behind, and resuming twice works (SW-7999)

`Sql.overPostgres` keeps the program's continuation from `Begin` until
the transaction ends, and resumes it again at a conflict. Two probes,
both against servers made in the program (no PostgreSQL needed):

- `steady.sw -- sql COUNT` runs COUNT transactions (a read, a write,
  `COMMIT`) through the handler against a server that answers from a
  table; `-- plain COUNT` does the same through
  `Postgres.Connection.transaction`, for comparison. `measure.sh
  STITCHWORT STD-DIR` runs both at 10,000 and 100,000 on `--native` and
  `--machine` under `/usr/bin/time -l`.
- `twice.sw` meets a conflict at `COMMIT` and runs again, with a `State`
  and `Sql.recording` handled between the handler and the transaction.

## Measured, 24 Dec 2026 (the batch 36 compiler, macOS on Apple silicon)

Greatest memory in use (maximum resident set size), and the time:

| Runner | Through | 10,000 | 100,000 |
|---|---|---|---|
| `run --native` | `Postgres.Connection.transaction` | 220 MB, 2.5 s | 227 MB, 21 s |
| `run --native` | `Sql.overPostgres` | 380 MB, 4.4 s | 341 MB, 59 s |
| `run --machine` | `Postgres.Connection.transaction` | 195 MB, 6.3 s | 197 MB, 81 s |
| `run --machine` | `Sql.overPostgres` | 198 MB, 8.9 s | 199 MB, 97 s |
| `build`, then the executable | `Sql.overPostgres` | not run | 22.5 MB, 19 s |

Ten times the transactions take no more memory on any runner: nothing
is left behind by a finished transaction. Most of `run`'s memory is the
compiler's own, as the built executable's 22.5 MB shows. Natively the
handler's runs stand some 120 to 160 MB above the connection's, at both
counts; what that is was not looked into. The one-run times were taken
with other work on the machine and are rough.

`twice.sw` printed the same line on `run --native`, `run --machine`,
`run --reference` and as a built executable:

```
declined: no seats left; before, begin, select who from seats, take back, after (0 unexpected)
```

`--js` was not run.

Since SW-8020 and SW-8332 the handler asks a new connection some questions
before it uses it, and the script takes those from the library's own tests
(`Sql.Tests.connected`). With them `twice.sw` prints that line again on the
first three runners (25 Dec 2026, the batch 61 compiler; SW-8373).

A script (`Net.expecting`) can't be used for the long run: it compares
everything a caller has sent so far with the script at every write, so
50,000 transactions did not finish in 280 s even through the connection
alone.

## A database outage under the service (SW-8017)

`outage.sh STITCHWORT DATA` runs `examples/accept/sql-service.sw -- serve`
against a throwaway PostgreSQL, stops the database, asks, starts it and
asks again; `outage-output.txt` is what it printed against PostgreSQL 18.7
on 24 Dec 2026. With the database stopped each request was a 500 within
5 ms (the connection is refused at once) and the service printed the
reason; after the start the next request connected again and was a 200 in
31 ms, with no restart of the service.

## A row that doesn't read (SW-8181)

A `bigint` column typed `Nat` can hold a negative number that another
program wrote. A read that meets it is a `Fail` made by the library's
`fetch`, not by the handler. The review of SW-8142 showed a transaction
whose body caught it and was then saved. Now `fetch` tells the handler
(`Sql.Mark.Spoil`), which rolls the transaction back and fails it whatever
the body does next. `refused.sh` ends with this case: read with pipes and
as SQL text, the body returning and refusing; `refused-output.txt` has what
it printed.

## Sessions that race (SW-8393)

`race.sh STITCHWORT [SEED] [ROUNDS]` (`task test:postgres-race`) runs four
sessions of `race.sw` against a throwaway PostgreSQL, each a process with a
handler of its own, that go for the same few keys. Each round's answers and
rows must be those of some order of its operations on the model
(`Sql.onModel`); a `Fail` is a fault. PostgreSQL 18.7, 25 Dec 2026, the
batch 62 compiler, on a machine busy with other work. 300 rounds of seed 1
take about 20 s with the build:

| The library, or the program | Failed | Rounds no order gives | 40001 | 23505 |
|---|---|---|---|---|
| as they are | 0 | 0 | 441 | 280 |
| as they are, 3,000 rounds of seed 8393 | 0 | 0 | 3,695 | 1,882 |
| a 23505 never run again | 83 | 0 | 354 | 83 |
| the rule before SW-8387: at most three runs where a table has a constraint of several columns | 40 | 0 | 370 | 175 |
| each operation outside a transaction, those that read first too | 0 | 24 | 360 | 249 |

The last three are what the run is for: each was made by hand to see that it
is found. The rule before SW-8387 is found only by the rounds that chase one
write (`genChase`), in which a session moves a place to the next free hall
while three others fill one hall after another; with rounds of one or two
rivals it went unseen in 2,000. No run ended `busy`, so the end of the ten
tries is not tested here.

Since SW-8540 the run also counts what became of each kind of operation, and
fails when one was never saved (`race-output.txt`: the fewest are 5 of 30 places
added to an empty hall and 5 of 40 codes set with a place added after). The other
programs here do a fixed list of operations, and their outputs show each.

## A column of a few words (SW-8454)

`words.sh STITCHWORT DATA` writes and reads a column whose type has a
`Spelling` through `Sql.overPostgres`, then puts words in the table that no
value has. `words-output.txt` is what it printed against PostgreSQL 18.6 on
25 Dec 2026: each word is read back, a null in a column that may hold one is
`None`, and an unknown word, one with another capital and the empty text are
failures that name the column and the word. A column that lost its `not null`
stops the program when it connects. The last part is seven checks as
PostgreSQL shows them, and the words `Sql.Schema.wordsOf` finds in each.
