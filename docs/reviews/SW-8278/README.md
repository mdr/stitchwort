# A write refused for a row its transaction can't see (SW-8278)

`clash.sh` runs `clash.sw`, one case at a time, on a throwaway PostgreSQL 18.6. In each case the program's transaction reads, a rival's connection saves a row, and the program writes. The rival's statement is run by the server itself inside the program's transaction, so there is no race: its row is always saved, and never seen. Printed [before](clash-before.txt) and [after](clash-after.txt) the change.

| The write | PostgreSQL | Before | After |
|---|---|---|---|
| `set` of a unique column, `change` of the row, `set` of the key | 23505 | Fail | run again, `Taken` |
| the same, the rival having looked for the value first | 40001 | run again, `Taken` | the same |
| an insert | 40001 | run again, `Taken` | the same |
| the row in the way there to be seen | none | `Taken`, asked first | the same |
| an update or an insert that refers to a row the rival deleted | 40001 | run again, `Missing` | the same |
| a delete or a new key of a row the rival now refers to | 40001 | run again, `StillUsed` | the same |
| an exclusion constraint accepted by name, the body looking first | 23P01 | Fail | run again, the body refuses |
| a unique column checked only at `COMMIT`, accepted by name | 23505 at `COMMIT` | Fail | run again, `Taken` |
| in a transaction inside another | 23505 | Fail | the outer one runs again, `Taken` |
| outside a transaction: a unique column, the key | 23505 | Fail | run again, `Taken` |
| outside a transaction: the exclusion constraint | 23P01 | Fail | the same |
| a new rival in every run | 23505 three times | Fail, at the first | Fail, "was tried 3 times" |
| a body that asks for a weaker isolation first | 25001 | Fail | the same |
| a clash that stays: the exclusion constraint | 23P01 | Fail, 1.7 and 2.2 ms | the same Fail after 3 runs, 6.4 and 6.0 ms |
| a clash that stays: a unique constraint of two columns, in a `set` | 23505 | Fail, 1.3 and 1.5 ms | the same Fail after 3 runs, 4.8 and 3.9 ms |
| a `set` that is saved | none | 6.6 and 8.6 ms | 7.9 and 8.1 ms |

**Since SW-8387 (25 Dec 2026)** a `set` asks about a unique constraint of several columns too, so the row for one of two columns no longer holds: with the row there to be seen the answer is `Taken`, asked first, and nothing is run again for it. The output files are from before that. Sessions that race for such a row are run in [sql-over-postgres](../sql-over-postgres/README.md), "Sessions that race".

The times are means of 300, in two runs of the script each, on a machine shared with other work. Nothing more is sent for a write that is saved.

SW-8230's `gap.sh` (inserts of a key that a rival takes and gives back), 2,000 each: no insert failed. The 40001s swing with the rival's speed, as they did there (19 to 776 in a transaction):

| | saved | `Taken` | failed | 40001s |
|---|---|---|---|---|
| alone, before | 1579 | 421 | 0 | 119 |
| alone, after | 1184, 1160 | 816, 840 | 0, 0 | 283, 217 |
| in a transaction, before | 1889 | 111 | 0 | 389 |
| in a transaction, after | 1776, 1829 | 224, 171 | 0, 0 | 713, 759 |

**Why the last try's error is told as it is.** Nothing in PostgreSQL's error says whether the row was there to be seen. A clash that stays is refused in every run, and its constraint's name is what helps; told as "busy" it would be asked again for ever. Only a write that asked first, and was told of no such row, is known to have met an unseen one.

**Why not stop at the second refusal by the same constraint.** It would save one run of a request that fails anyway, and would fail a request whose key two rivals took in turn, with a try left.

**Why a statement outside a transaction isn't sent again.** It had read nothing before, so the refusal is what it would have met just after the rival, and the row would refuse it again.

**Why foreign keys need nothing.** The write asks about the other row first, and the rival's own check of the foreign key reads the row the write changes, so each has read what the other wrote and PostgreSQL answers 40001. Not tried: a table that refers to itself, whose references aren't asked about, and a rival that isn't serializable.
