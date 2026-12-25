# The lower transaction and a row it can't see (SW-8333)

`Postgres.Connection.transaction`, which a program uses without `Sql`, ran
its body again only after 40001 and 40P01. `Sql.overPostgres` also does
after a 23505 or 23P01 (SW-8278, SW-8329). `lower.sh` runs the same races
through the lower one, on a throwaway PostgreSQL 18.6, `tries := 10`.
Printed [before](lower-before.txt) and [after](lower-after.txt) the change.

| The body, and the rival that saves a row in between | PostgreSQL | Before | After |
|---|---|---|---|
| looks, then sets a unique column | 23505 | `NotSaved` | run again, the body refuses |
| the same, the rival having looked first | 40001 | run again, the body refuses | the same |
| looks, then a plain insert | 23505 | `NotSaved` | run again, the body refuses |
| a plain insert without looking | 23505 | `NotSaved` | the same, after 3 runs |
| looks, then breaks an exclusion constraint | 23P01 | `NotSaved` | run again, the body refuses |
| looks, then sets a unique column checked at `COMMIT` | 23505 at `COMMIT` | `NotSaved` | run again, the body refuses |
| doesn't look, and the row was always there | 23505 | `NotSaved` | the same, after 3 runs |

**One rule.** `Postgres.Failure.verdict` says `Conflict`, `Clash` or `Stays`,
and `Postgres.Connection.worthAnother` that three runs in all may end in a
`Clash`. Both transactions use both.

**What the lower one can't know.** `Sql.overPostgres` knows of some writes
that they asked first if the value was taken; a 23505 is then surely a
conflict, and has all of `tries`. The lower one sees only text, so for it
every 23505 may stay, and has three runs.

**No wait.** `Sql.overPostgres` waits a random time from the third conflict
on. The lower one runs again at once: its row has no `Entropy`.
