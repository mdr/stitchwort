# The guide's theatre on PostgreSQL (SW-8330)

The guide says that a hold which ends by the clock can be sold twice, transaction or not, and that giving up the old holds first prevents it ("Something that runs out", `docs/guide/examples/theatre.sw`). Here both designs run as a service: two copies, one throwaway PostgreSQL, and rounds of bookings and payments at the moment a hold runs out. **The section is right.** With requests that wait between reading the clock and using the database, the first design had more seats sold and held than there are in 43 rounds of 400, and in 27 of them it sold three seats of two. The second never did, in the same rounds.

Run it from the repo's root, with absolute paths:

```
nix shell --inputs-from . nixpkgs#postgresql nixpkgs#python3 -c \
  sh docs/reviews/SW-8330/rounds.sh STITCHWORT STD WORK [ROUNDS] [PAUSES] [SEED]
```

## What a round is

Two seats: one sold, the other held by Ada for a short while. She pays from 10 ms before her hold's end to 2 ms after. Three others book from 2 ms before it to 10 ms after. Who gets a hold pays, at once or when it is about to run out, by the toss of a coin; who doesn't books again when a hold made then would have run out. Each request goes to one of the two copies at random. The moments are aimed at what the section describes, alike for both designs.

The handlers are the example's text. `rounds.sh` changes two things in its copy: a hold lasts 150 ms, not ten minutes, and in half of the runs each request waits 0 to 20 ms before it uses the database, after reading the clock if it reads it. The wait stands for a busy copy or two machines' clocks, and it is the same in both designs.

## How it is counted

By the database. A trigger logs each change to `holds` and reads nothing, so it gives PostgreSQL no conflict of its own. After each round `replay.sql` puts the log in the order of PostgreSQL's own commit times and counts after every commit: the rows, the seats sold, and the seats sold or still held. "Still held" goes by the latest clock that a booking saved so far had read, so it counts too few rather than too many. The end of the replay must be what the table holds.

## What came out

400 rounds each, seed 1. They ran with three tries for a transaction, the default before SW-8329 made it ten, so the 503s are for three:

| | by the clock, no wait | holds given up, no wait | by the clock, waits | holds given up, waits |
|---|---|---|---|---|
| rounds with more than 2 sold and held | 0 | 0 | **43** | 0 |
| of these, more than 2 sold | 0 | 0 | **27** | 0 |
| most rows in the table | 4 | 2 | 4 | 2 |
| holds given up | 0 | 66 | 0 | 107 |
| bookings: 201 | 218 | 66 | 222 | 107 |
| 409 `full` | 2002 | 2268 | 1991 | 2191 |
| 503 `busy` | 36 | 0 | 24 | 0 |
| payments: 204 | 400 | 400 | 427 | 400 |
| 404 `no_hold` | 218 | 66 | 195 | 107 |
| 500 | 0 | 0 | 0 | 0 |
| conflicts PostgreSQL reported (40001) | 275 | 128 | 156 | 121 |

- **Without the wait the mistake wasn't seen**, in these 400 rounds or in 300 earlier ones aimed less well. Two copies on one machine read one clock, and little time passes between reading it and the transaction. So the columns without a wait don't tell the designs apart, and a load test on one machine would find nothing wrong with the first one. The earlier rounds, with the wait, caught it in 5 of 300.
- With the holds given up first, every round ended with both seats sold, and the table never held a third row: the rule that is proved.
- Every conflict was tried again or answered with a 503. The payment is a write of its own with no `busy`, so for it running out of tries would be a 500. That didn't happen here.

## What it doesn't show

Each copy answers one request at a time, so at most two transactions met. The clocks were one machine's. A hold lasted 150 ms.
