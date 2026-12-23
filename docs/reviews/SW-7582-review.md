# SW-7582 review: code that may not finish, under a `State` handler

Independent review (Opus) of `lane/SW-7582` at `6d58399966`, 23 Dec 2026,
about 40 minutes. No code was changed. Compared: the lane's release build and
the baseline `468698c5c5`; "today" below is the baseline with handler removal
off, or the reference evaluator where it says so.

## Verdict

**Merge.** I found no wrong answer, crash, trap, or program that stops where it
used to finish. What I found is reach: five ordinary ways of writing the
same loop that stay on the runner at about 100 to 140 times the cost
(four of them measured), none of them
named in the log's "Not covered". They are no worse than before, so they
don't block; the log should say so, and at least findings 1 and 2 are worth
tickets.

## Findings

Instructions a step, native `--optimize`, (201,000 steps − 1,000) / 200,000,
on the lane's compiler. "Near twin" is the same program with the one change.

| # | What keeps the handler on the runner | Left | Near twin |
|---|---|---:|---:|
| 1 | a `forEach` or `map` callback that uses a variable of the loop | 38,615 | 392 (a literal in its place) |
| 2 | dropping the loop's result and returning a constant | 16,738 | 151 (result stored) |
| 3 | a runner of the program's own around `State.run`, for any row | 16,679 | 151 (written at the site) |
| 4 | a clause that resumes with a computed answer, `k (m + st) s` | 15,177 | 106 (`let v := m + st; k v s`) |
| 5 | one computation bound by a `let` and given to two sites | not measured | |

1. **Medium: a callback that captures a variable.** In
   `[i, i + 1].forEach (j => State.modify (a => (a + j * k) % 1009))`, with `k`
   a parameter of the loop, `forEach`'s callback isn't known inside its twin
   ("residual in Std.List.forEach: apply Local"), so the whole site is left.
   The same loop in code that finishes takes 296 a step. A walk
   that recurses in its callback, `[1, 2].forEach (j => walk (d - 1) (x + j))`,
   is left for the same reason; `forEach walk`, which captures nothing, is
   reached. The probe `foreach.sw` and the new test both use callbacks that
   capture nothing, so "`forEach` in each step" reads as wider than it is.
2. **Medium: a constant continuation.** `State.exec 0 (() => (let _ := spin 0 n; ()))`
   reports "residual: Global". From reading `T::bind`: the continuation
   `_ => ()` has been lifted to a constant whose value is a function; the
   `Expr::Global(f)` case wants a global with one parameter, so it falls
   through to `apply_direct`. Reading such a constant's closure in place looks
   like a small fix.
3. **Low: a wrapper for any row.** `def counted (prog: () → {State Nat | e} Nat):
   {e} Nat := let (st, x) := State.run 0 prog; …` is missed, and nothing reports
   it: `Reveal` reads a function called with its row as constants, but not one
   that passes its row on to such a function.
4. **Low: a computed answer.** `partial::jumps` takes an answer only if it is
   `simple`. The state beside it may be any total expression
   (`given_state`), and the answer could be bound by a `let` in the same way.
   Nothing reports this either.
5. **Low: `let p := () => spin 0 n`, then `State.exec 0 p` twice** ("apply
   Local"). It is safe: all of it stays on the runner.
6. **Low: two groups' requests get one name (no failure reachable today).**
   `view_tied` puts `R` before every rule of the view it is made from,
   including that view's own `L` to `REQUEST`. So inside group B entered from
   group A's body at A's row, a request of A's is also named `REQUEST`, and
   `T::request` would enter B's body with it: it checks the type `Rec`, not
   whose request it is. To get there, B's code must perform A's request,
   which takes a function value given to B. In what I tried (`iter viaIter 2 n`, and a
   non-recursive `once`), a recursive function for any row isn't a bare
   `Global` in its `pfix`, so the site was declined. Dropping rules
   whose `to` is `REQUEST` in `view_tied` would make it safe by itself.
7. **Low: `request`'s case for a catch inside the `pfix`** (`inside > 0`) was
   not reached by anything I wrote: each recursive call inside a catch was
   declined. If that is always so, it is untested code; the builder should
   name a program that reaches it or remove it.
8. **Information: declined sites are keyed by their code alone**
   (`"{conv}:{e:?}"`), while whether one is direct also depends on the closures
   bound around it. Two sites with the same text and slots, one direct and one
   not, would both be left. By reading only; safe.

## The builder's weak points

1. **All or nothing: held.** Tried: the caller passed to a recursive function
   for any row; an ability with a type parameter, at two types, nested; two
   states in both orders; handlers and computations in lists and records; a
   computation chosen by an `if`; a handler applied twice, or from a state that
   is itself partial; clauses that stop, resume twice, or run partial code
   first; failures crossing the site. Each is plain code or left whole.
   `operation` gives `None` for `REQUEST` too: no arm has that number.
2. **Step limit: held.** Eight programs (40 to 1,252 ticks) and five
   random ones, on the reference, the machine and native code: the same end and
   output at every limit where the run is short, about 100 evenly spread limits where
   it is longer (about 25 for one random program). They cover ticks in catches, `let`s, both branches, nested and
   mutual recursion and `forEach` callbacks. A program that prints and then
   never finishes prints the same two lines on `run` and the machine. Sites
   bound and run twice, or never, agree.
3. **State computed at the jump: no difference seen.** `given_state` refuses
   anything that ticks or builds a `Delay`, so what moves is total code.
4. **The small optimiser: held.** `Program::validate` (ticks and twin calls only
   as a `let`'s value or in tail position; slots not rebound in scope) passes on
   59 programs, 35 of them with ticking twins; release builds don't run it.
   Slot sharing copies no array: on five array loops
   (push, read then push, `get` and `put`, a pair holding the array, a
   catch a step) the new compiler makes 11 copies, the baseline 410.
5. **Depth: agreed, accept.** 900,000 deep finishes for five shapes natively and
   the three tried on the machine (`down`, `forEach` recursion, failures under
   one catch), in 1 to 2 s. Memory at 900,000: 70 to 92 MB natively for the small
   ones, 805 to 991 MB on the machine; a function with
   seven live variables and a list takes 1,486 MB natively. The baseline takes
   2 to 7 s at 30,000 for three of them and over 12 s for the
   large one. I didn't rerun the 1 and 2 million figures. A tail
   call under one catch runs 900,000 steps in no measurable memory.
6. **Size and build time: accept.** One run each, `--optimize`, same output:

   | Program | Build before, after | Executable |
   |---|---:|---:|
   | 100 loops, each with a handler | 5.59, 4.71 s | 10% smaller |
   | one loop with 30 catches | 1.73, 2.34 s | 1% smaller |
   | 160 sites in one function (left) | 4.53, 4.69 s | the same |
   | 80 functions calling each other (left, finding 2) | 8.27, 8.51 s | 1% larger |

   `foreach-state-fail`: 564 before, 577 now, with the optimised code the
   same, line for line, so it belongs with the other three. A loop that is
   left (finding 1) goes from 37,265 to 38,615, 3.6% up; I didn't find why.
7. **The new tests fail without the change, for the right reason.** With
   `STITCHWORT_DIRECT_PARTIAL=0` all four fail: "spin has no twin", "steps has no twin", "grow has no
   twin", "no handler twin that ticks".

## What was run

- `lower::the_library_s_determined_fields`: passed (31.7 s). The four new tests:
  passed. Native `n1::`: 20 passed.
- Random programs from `SW-7582-probes/gen5.py`: 213, all agreeing, 177 of
  them with a ticking twin. Each is one or two groups of two to four functions
  calling each other, over a number, pair, list, array or text state, with
  random nested bodies and varied clauses. All ran on the new machine; 183 also
  on `run` and native; 80 on `--optimize` and JavaScript; 50 on the reference.
  The last 163 were chosen for having a ticking twin.
- 43 programs by hand, all on the machine, 11 of them also on `run`, native,
  `--optimize`, JavaScript and the reference: all agree.

## Not checked

- `Partial` with `IO` in the handler's row beyond the lane's own test (left to
  the runner, stage 4).
- The step limit under JavaScript or `--optimize`. The program that prints and
  never finishes shows nothing on JavaScript in 6 s, before or after.
- Why code left on the runner is 3.6% slower; the builder's other figures.
- `MAX_VIEWS`, `MAX_TWINS` and the allowance running out part way.
