# Cost bounds through a `{Fail}` computation

Part of the [proving guide](../proving-guide.md).

You want `f.time input ≤ …` where `f` can fail. Its time function is the
cost of the steps before the failure, so it has the shape `1 + (p +
Effect.foldComp done (o rest => 0) (parseIds input))`: `p` is the cost of
producing the computation, and the fold adds what the program does only if
it finishes (`done`) and nothing if it stops at the failure. The std lemmas
(`Effect.foldCompStopAtMostBy`, `List.mapFailTimeLe`; the `{Fail}` section of
[syntax.md](../syntax.md#lemmas-about-fail-computations)) bound that fold. The
trouble is joining them to your function.

**Why you can't write the plumbing.** The lemmas are about `Effect.Comp op
res a`, with `op` and `res` generic. To state the middle equation yourself
you would write the row `Effect.Effects.Ops op res`, which is internal to
std (`E-STD-INTERNAL` where a program names it). And `f.failTime` takes
hidden implicit arguments (the row, the divergence, the result type): where
the elaborator can't infer them it silently picks the empty row, so the
statement you wrote means something else and the error shows up where you
use it. So don't restate anything: let the *equation about the real time
function* supply those pieces.

**The pattern: state a helper with holes, fill the holes in order.** Prove
the bound once as a local `let` whose parameters (`done`, `t`, `p`, …) are
the unknowns, with the cost equation as the first hypothesis. Then apply it
with `_` for each unknown and `byComputing` for the equation. This is
`solveAtMost` in `aoc/src/Aoc/Year2026/Day01/Proofs/Cost.sw`, shortened
(an excerpt, not checked as written here; the file checks):

```
let finish: ∀ (done: List ContainerId → Nat) (t p x l: Nat) =>
    t = 1 + (p + Effect.foldComp done (o rest => 0) (parseIds input))
    → p ≤ 73 * m + 66
    → (∀ (ids: List ContainerId) => done ids ≤ bound (ids.length + 0))
    → … → t ≤ x * 2131 + 1521 :=
  done t p x l eq parsed most … => …
finish _                      -- done: unknown, learnt from the equation
  (solve.time input)          -- t
  (parseIds.time input)       -- p
  (m * (m.log2 + 1)) …        -- x, l: the bound you chose
  byComputing                 -- the equation: this is what fixes `done`
  (parseIdsAtMost input)      -- p's bound, an earlier theorem
  (ids => …)                  -- each result's cost: now `done ids` is known
```

In order, and why:

1. **Name what you know and what you choose.** `t` and `p` are given
   outright (`solve.time input`, `parseIds.time input`), and so are the
   bound's pieces `x` and `l`, because you choose them. Only `done`, the
   per-result cost inside the fold, is written `_`.
2. **Put the equation first, and prove it with `byComputing`.** It is the
   only argument that mentions `done`, and both sides are computed from the
   real definitions, so comparing them tells the checker what `done` is. You never write the
   effect row or the implicit arguments; they come from `parseIds`'s own
   type.
3. **Then the bounds on the known pieces** (`parseIdsAtMost input`): their
   types don't depend on the unknowns.
4. **Last, the arguments about `done`**, as lambdas (`ids => …`). Their
   goals mention `done`, so they can only be checked once step 2 has set it.
   Inside the helper, `Effect.foldCompStopAtMostBy` turns that per-result
   bound into a bound on the fold, and a final `arithmetic` adds it up.

`parseIdsAtMost` uses the same shape with `total _ byComputing (mapped _ _
(List.mapFailTimeLe lines _ _) (line => …))`: `total`'s `_` is the cost of
the mapped lines, found by the equation, and `List.mapFailTimeLe`'s `_`s
(the per-line cost function) are found from it.

**The failure: "the goal still has unknowns".** If an argument that needs a
hole's value comes before the argument that fixes it, you get:

```
[E-ARITHMETIC] Error: `arithmetic` needs to know the goal
  │       arithmetic [part1AtMost ids, second])
  │ the goal still has unknowns the compiler hasn't worked out
  │ Note: give the missing arguments, or a type annotation, so the goal is
  │       known before `arithmetic`
```

(the code is `E-ARITHMETIC`, from `crates/elab/src/omega/`.) Moving the
equation hypothesis last in `finish`, and `byComputing` last in the call,
produces it (checked on `solveAtMost`, 2 Dec 2026): the `ids => …` lambda is then checked while `done` is
still `_`, and its `arithmetic` has no goal to read. The error points at the
`arithmetic`, not at the hole. To fix it, make the unknown's source come
earlier: put the equation hypothesis first in the helper's type (and
`byComputing` first among the arguments). If a lambda's goal is still not
known where it is written, give it a name with its type on a `let` first,
as `grows` does in `solveAtMost`.
