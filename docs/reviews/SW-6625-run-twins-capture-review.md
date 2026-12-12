# SW-6625 review: run twins in `match` arms and mutual local definitions

Commit ebe8c8d3d on `lane/SW-6625`. Reviewed by reading the diff
(`lift.rs`, `run_lets.rs`, `decl.rs`, CLI) and by running the lane's
release binary against main's on probe programs, native, `--machine` and
`--js`. Probes: `scratchpad/review-6625/q1.sw` … `q5.sw`, `ex.sw` (the
lane's example), and `p/` for `dev term --run`.

**Verdict: merge.** No probe gives a different result from main on any
backend. Every probe where routing applies was checked with
`dev term --run` to confirm the routing actually happens. There is nothing
to fix before merging. Two small notes and some performance misses follow.

## (1) Seeds for a `match` helper's `let` parameters

`capture_seeds` records, for each capture of the helper that is a `let`,
the `let`'s value with the helper's earlier parameters substituted in
(`replace` maps level `caps[p]` to `Var(j-1-p)`). `None` is recorded when
the value needs a capture that comes later in `caps`. `Router::leading`
seeds the run body's first `caps.len()` lambdas, and `find` shifts a seed
at position `p` by `depth - p`.

- **De Bruijn indices are correct.** `caps` is a dependency order, not a
  level order (`ordered[i]`). A value that needs a capture placed after it
  gets `missing`, so `None`. The index `j-1-p` uses the same convention as
  `run_body` (`k-1-p`). `replace` handles lambdas inside the value: probes
  `inLam`, `funLet`, `clause` and `gen` have lambda-valued `let`s, a
  lambda inside the arm, and type parameters among the captures, and they
  route and agree with main.
- **Is every call passed the `let` itself?** A `match` helper is called in
  only two ways:
  - by the frozen metavariable's spine, which passes `Var(level)` for a
    level below `base` (case-refined levels are not in the spine) and
    `extra` for a level at or above it;
  - by `admitted_match`'s re-made call, which also passes `Var(level)`.

  Users can't write `%`. A twin of the helper is reached only through
  `Router`, which copies the caller's capture arguments unchanged. Callers
  checked:
  - nested helpers (`nested`: `%match2` takes `t` and `u` from `%match1`'s
    parameters);
  - a helper inside a local definition's body, called from the local
    definition's re-created `let` and from its twin's parameter
    (`viaLocal`, and `outsideLocal` calling `viaLocal.lk` from outside);
  - a `match` inside a lambda inside an arm (`inLam`), and a clause lambda
    inside an arm (`clause`);
  - a `match` on the `let` itself (`onLet`: it refines to `Cons a rest`, so
    nothing is seeded);
  - a structurally recursive owner (`rec`) and a `decreasing` owner
    (`halve`).

  All agree with main on all three backends.
- **A caveat on the claim's scope.** `passable_lets` limits main's
  `run_body` invariant to `let`s below `base` whose type isn't erased.
  `capture_seeds` seeds every capture that is a `let`, including erased
  ones and, in principle, levels at or above `base` (passed as `extra`). An
  erased one is harmless. For one at or above `base`, the seed is right only
  if `extra` for that level is the `let`'s value. I couldn't make a `match`
  produce a `let` at or above `base`. Cheap hardening: skip seeds for
  `l >= d.base` in `capture_seeds`, so the claim matches `run_body`'s.
- **Shadowing.** `shadow` rebinds `n` and `t` inside the arm with the same
  spelling. `twoT` has three arms with `t`, two with the same value spelled
  the same way and one different. Routing picks the inner binder (or one of
  equal value), and the results agree. `same_term` compares indices, so
  equal spelling over different binders can't match.
- **dead_params (SW-6608).** `rt/src/dead_params.rs` runs while lowering,
  on run bodies *after* `route_run_twins`. So a parameter that only the
  routing reads counts as read and is never passed `Erased`. The
  `consume.rs` last-use analysis reads the callee's run body too, which
  affects only warnings and time charges.

## (2) Mutually recursive local definitions

`lets_used` collects the `let`s any member uses. Each member's twin takes
all of them, or makes no twin when one can't be expressed over that
member's captures (`missing`). Inside a group member's own run body, calls
of other members stay unrouted (`stay`). Inside a twin's run body, they are
routed to the other twins. `mut3` (three members, two `let`s, one depending
on a parameter only some members use) routes `a%run`, `b%run` and `c%run`
among themselves. `mutOut` calls each member from outside with its own
arguments. Both agree with main on all backends.

## (3) `@[tailrec]` twins

The twin is now marked tailrec only when the definition's kernel group is
itself alone. **No loop that main had is lost:**

- A group bigger than one means recursion through a lifted `match`. There,
  main marked the twin tailrec and `--js` refused it (the lane's new test,
  and SW-6607's finding 1).
- `q2.sw` mixes a direct self tail call with one through a `match`, so
  `go%run` calls itself directly and is unmarked on the lane. `walked
  3000000` gives `9003000` on main and lane on all three backends: JS
  still runs `go%run`'s direct self calls without growing the stack (a
  frame per call would overflow at 3M), and the machine and native reuse
  frames for every tail call.
- The original definition keeps its own mark.

## (4) `dev term --run`

Prints `own_run_body()` or `(the value)`. Fine. It's a dev tool, so the
guide needs nothing.

## Notes (none blocking)

1. **Seeds aren't validated the way twins are.** `route_run_twins` filters
   twins by state `Final` and by a `%run` path match. Seeds are filtered
   only by `within(path)`, and `find(|(h, _)| *h == helper)` takes the
   *first* seed for an id. `Decl::run_seeds` (like `run_twins` and
   `pending_run_bodies`) isn't rolled back by `rewind_globals`. So seeds
   from a lift whose definitions were later forgotten could name a reused
   `DefId`. I found no path that lifts with seeds and then rewinds before
   routing in the same declaration:
   - `plain_view_or_not` declares its twins in `plain.rs`, not through
     `lift`;
   - equation lemmas are proofs, for which `capture_seeds` returns early,
     and they are made after routing;
   - `glued` resets `Decl` per declaration.

   It's the same exposure main already has with `run_twins` and
   `pending_run_bodies`. Hardening: drop seeds whose helper isn't `Final`,
   or clear seeds for forgotten ids in `rewind_globals`. Worth a small
   ticket covering all three fields.
2. **The comment on `RunTwin::members` overstates it.** "The helpers of the
   local definition's mutually recursive group" is the whole lifting
   component (`ids`), which includes `match` helpers lifted out of the
   members (e.g. `go.%match1`). That is what makes `stay` keep
   `%match1 → go` unrouted. The code is right, but the comment could say
   "and the `match` helpers lifted out of them".

## Performance misses (correct, not faster; follow-up only)

- **A scrutinee variable the `let` depends on.** When the `match` is on a
  variable the `let` depends on (`chain`, `rec`), the twin's value is
  written over the pattern variable (`(0 ..< Succ k)…`) and the seed over
  the scrutinee (`(0 ..< n)…`). They don't match, so there is no routing.
- **A `let` the outer helper doesn't use.** If an outer helper doesn't use
  a `let` itself, it doesn't capture it, so a nested helper's local
  definitions can't be routed (`gen`: `%match2` has `k` but not `ys`, so
  `pick` recomputes).
- **Group members inside a lifted `match`.** Calls between group members
  from inside a member's lifted `match` stay unrouted, even when the
  `let`s are seeded (`mutMatch.ev.%match1` calls `od`, not `od%run`).
- **A `@[tailrec]` definition recursing through a `match`.** Once the loop
  is entered through the twin, each iteration goes `%match1 → go`, and
  `go` re-creates the `let` (same as main).

## Probes run (lane and main × native, `--machine`, `--js`)

| File | Cases | Result |
|---|---|---|
| ex.sw | the lane's example | same output; `List.map` 1,212 (lane) vs 61,610 (main) |
| q1.sw | onLet, nested, inLam, shadow, chain, rec, twoArms | `28 51 91 26 144 429 63`, all six runs |
| q2.sw | tailrec, direct + through-match, 3M deep | `9003000`, all six runs |
| q3.sw | decreasing owner, match inside a local def (+ outside call), 3-member mutual, mutual through a match | `412 173 79 62 85 337`, all six runs |
| q4.sw | clause lambda in an arm, an arm `let` built from the outer `let`, same name in three arms, a function `let` | `80 34 11 13 13 135`, all six runs |
| q5.sw | generic owner, nested match on a list | `3 1 a 0`, all six runs |

No cargo tests (review lane).
