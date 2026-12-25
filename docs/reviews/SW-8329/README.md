# Waits and tries for a transaction that conflicts (SW-8329)

`Sql.overPostgres` ran a transaction that met a conflict again at once,
three times in all. It now tries ten times, and from the third conflict on
it waits a random time before the next: up to 2 ms, then 4, 8 and 16, at
most 78 ms in all, and half of that on average.

`contend.sh` runs two, four and eight copies that read one row and add one
to it, on a throwaway PostgreSQL. `waiting.sh` runs a service whose request
conflicts on every try, and times another request sent just after it.
`output.txt` has the numbers of the change and of the code before it,
`prototypes.txt` those of the settings tried on the way.

## What was measured

Requests that ran out of tries, and the median, the 99th in a hundred and
the longest time in ms. One run each unless two are given, on a busy
machine (load 9 to 16), so differences of a few in a hundred, and the
longest times, say little.

Idle for 20 ms on average between transactions, 200 a copy:

| Copies | 3 tries, no wait (before) | 10 tries, no wait | 10 tries, waits from the first conflict | 10 tries, waits from the third (chosen), two runs |
|---|---|---|---|---|
| 2 | 0 of 400; 6.7, 20, 37 | 0; 7.6, 19, 26 | 0; 7.2, 105, 254 | 0; 12.4, 36, 56 and 0; 5.7, 16, 19 |
| 4 | 62 of 800; 10.4, 30, 44 | 0; 11.7, 97, 510 | 2; 13.0, 120, 193 | 17; 20.3, 277, 1176 and 3; 8.8, 65, 165 |
| 8 | 617 of 1600; 17.7, 59, 119 | 215; 21.9, 105, 159 | 81; 22.4, 148, 178 | 247; 28.9, 188, 514 and 121; 16.1, 127, 137 |
| 4, rows of their own | 0 of 800; 7.5, 18, 20 | 0; 7.6, 16, 19 | 0; 7.0, 16, 25 | 0; 14.6, 63, 251 and 0; 6.2, 16, 21 |

The first of the two runs of the chosen setting shared the machine with a
release build, which its last row shows: no conflict, and twice the time.

Never idle, the hardest case: 200 a copy for the first and last columns,
300 for the middle one:

| Copies | 3 tries, no wait (before) | 10 tries, no wait | Chosen |
|---|---|---|---|
| 2 | 70 of 400 (18%) | 31 of 600 (5%) | 10 of 400 (3%) |
| 4 | 360 of 800 (45%) | 208 of 1200 (17%) | 66 of 800 (8%) |
| 8 | 928 of 1600 (58%) | 763 of 2400 (32%) | 284 of 1600 (18%) |

## What it says

- Most of the gain is from the tries. The waits help when copies are never
  idle, and perhaps with eight that are idle at times, where the two runs
  fall on either side of no wait. With four idle at times, ten tries with
  no wait lost nothing, and the chosen setting lost 17 and 3 of 800.
- Longer waits lose fewer (8 ms doubled up to 64: 7% with eight copies
  never idle), and so do 20 tries, but a request then takes up to 0.7 s.
- **A wait holds up the whole copy.** `Http.serve` takes one request at a
  time, so a request that doesn't touch the database waits as well. A
  `GET /ping` takes 2 to 3 ms alone. Sent just after a request that
  conflicts on every try, it took 44 to 61 ms with three tries, 191 to
  200 ms with ten and no waits, and 258 to 300 ms with the change. About
  18 ms of each try there is the test's own rival connecting.
- Hence short waits, and none for the first two conflicts, which is as far
  as two copies usually get.
- Without a conflict nothing is waited for and no random byte is drawn.

## Refusals that may stay, and lost connections

`tries` counts conflicts. Two cases stop at three runs, whatever it says.

A 23505 or 23P01 which may be a conflict with a row the transaction can't
see (SW-8278) is run again with no wait: the row in its way is saved
already. Three runs in all may end so, whatever `tries` says, since a
refusal that stays costs each of them: 7 to 9 ms in all, against 39 to 43
with ten. The same limit holds for a lost connection, since a server that
hangs costs `replyWithin` (30 s) each time.

SW-8278's `clash.sh` gives the same answers as before, but for ten tries
where every run meets a new rival. A refusal that stays took 6.8 ms (an
exclusion constraint) and 4.8 ms (a unique one), against 6.0 and 3.9 then,
with 900 errors for 300 transactions both times.

## Stopping

`Http.serve` gives the request in hand 8 s once asked to stop. The waits
come to 78 ms at most, and `Clock.pause` ends early at a stop. A service
asked to stop during such a request ended with status 0 after 390 ms, and
the request was answered.
