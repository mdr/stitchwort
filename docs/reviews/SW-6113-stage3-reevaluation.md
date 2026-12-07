# SW-6113: lazy natives stage 3, re-evaluated

Opus lane, 7 Dec 2026. Stage 3 of `docs/proposals/lazy-natives.md` §7 was
to give `match` generalisation's goal read-back the capped route (probe
`a4`, and day 5's `match` form). The ticket asked for it to be
re-evaluated first, since stages 1 and 2 had landed.

## Numbers (measured, release build, this branch's base f1b4f7810)

Stage 0 probes (`crates/bench/tests/check_work.rs`), steps after the
warm-up, budget 100,000 each:

| Probe | Steps |
|---|---:|
| setup (shared definitions only) | 2,852 |
| a1 (hypothesis as proof) | 4,386 |
| a3 (`Exists.elim`) | 7,574 |
| a4 (`match` on an ∃) | 7,017 |
| a8 (`Nat.leq 1 (unseen known) = True`) | 3,309 |
| a9 (`unseen known < k`) | 3,418 |

AoC 2026 day 5, `STITCHWORT_JOBS=2 stitchwort check Aoc.Year2026.Day05`
from `aoc/`, load about 3:

| Run | Wall |
|---|---:|
| `--no-cache` | 16.0 s |
| first run writing the cache | 14.9 s |
| cached | 0.09 s |

`--no-project-cache --timings`: 7.33 s of elaboration in all, 7.12 s and
221.6M steps of it `Proofs.part2Sum` (read-back 100,001 nodes). That is
SW-6122's site (the dictionary scan), not match generalisation.
`part2Members`, the site SW-6124 found (SW-6127, the scrutinee read-back),
was restated in 25f9bc88d and is now outside the twelve costliest declarations (each under 1.2 ms).

So the stage as specified, the goal side's capped route, has no measured
cost left to remove: a4 is at 7,017 steps, and day 5's cost is elsewhere.

## What was still slow in match generalisation

a4 stays cheap because its scrutinee `e` is a bare variable no hypothesis
mentions, so no hypothesis type is read. Day 5's first form (SW-6074's
second symptom) matched on `Set.memOfNotEmpty known ne`. A probe of that
form (a4b, in `check_work.rs` now) cost 45.2M steps and 1.74 s for one
`match`. The `let Witness v m := …` form costs the same.

A `sample` of it: 634 samples in `check_match`. 146 were in `blocker →
quote` and 488 in `generalised_now → read_type → quote_or_written →
quote`. The hypothesis `h: ∀ v m => unseen (…known…) < unseen known`
mentions `known`, so it isn't `untouched`, and its type is read unfolded
to look for the scrutinee. The count runs that read to the
2,000,000-node size limit, after which the type is read as written. It
happened twice: `blocker` handed over only the types it read unfolded.

## Change

`blocker` reads each variable's type with `read_type`, as the
generalisation does, and hands over the term with its as-written flag.
The reads are the same `quote` of the same value, so the result is the
same. The budget's too-large note ends as the later `read_type` left it.
a4b went from 45.2M to 25.2M steps (1.74 s to 0.96 s). Terms and hashes
are unchanged (`hash_stability` for `large-hypothesis`).

## Left, and a decision

The remaining 25.2M is the one unfolded read of `h`'s type. Removing it
means extending §4's capped route from the goal's calls to variable types:
a call that could hide the scrutinee gets a read capped at a multiple of
the scrutinee's size, and past the cap it is kept as written and reported
through `W-MATCH-UNCONFIRMED`. Below today's 2,000,000-node limit that
changes which hypotheses a `match` refines (a hypothesis the read would
have refined exactly becomes as written, with the warning), and so the
elaborated terms. It is a design change beyond the note, so it is
proposed, not built. No AoC day or std file is known to hit it today:
day 5 was restated around it.

Recommendation: close SW-6113 with this change, and file the
variable-type capped route as a backlog ticket, scheduled only if a real
`match` hits it.
