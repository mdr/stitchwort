# A limit for each statement (SW-8332)

`Http.serve` gives the request in hand 8 s once it is asked to stop, and a
statement's answer was waited for up to 30 (`replyWithin`). So a stop during
a long write killed the service, and PostgreSQL then saved a write whose
client had no answer. `Sql.overPostgres` now tells the server, once on each
connection, to end a statement after 5 s (`statementWithin`).

`long.sh` runs `long.sw`, a service whose writes take as long as asked, on a
throwaway PostgreSQL (18.6 here). `output.txt` has what it printed with the
library from before the change and with the changed one.

| | before | after |
|---|---|---|
| a write of 7 s | 200, saved | 500 after 5.0 s, not saved |
| a stop 1 s into a write of 12 s | killed after 9 s, no answer, **saved** | ended by itself after 4.1 s, 500, not saved |
| the same in a transaction | killed, no answer, not saved | ended by itself after 4.1 s, 500, not saved |
| a stop during a `COMMIT` of 12 s | killed, no answer, saved | the same |
| the row held by another for 3 s | 200 after 2.5 s | the same |
| the row held by another for 7 s | 200 after 6.5 s | 500 after 5.0 s, not saved |
| a user whose own limit is 2 s, a write of 3 s | 500 after 2.0 s: `error 57014` | the same, and the log says whose limit it was |

- **A `COMMIT` isn't limited.** PostgreSQL doesn't count it, so a constraint
  checked there may take as long as it likes, and a stop may cut it off.
- **A wait for a lock ends as any long statement does.** The server gives
  57014 for both. It is not tried again: each try would hold up every other
  request for another 5 s. Nor is it `busy`: a row held for 5 s is no
  passing collision, but a person's open session or a migration.
- **A deadlock** is found after 1 s (`deadlock_timeout`'s default), so it should still be
  a conflict that is tried again, unless `statementWithin` is under that
  (not tried here).
- **A lower limit** of the role's or the database's stays: the statement
  that sets ours looks at it first.
