# Probes for SW-7582: a state handler around code that may not finish

Each loop runs under a handler whose row has `Partial`, in a `{Partial}`
function of its own (a handler straight inside `IO.print` in `main` is at
`main`'s row, with `IO`, and is not rewritten: SW-7642).

| File | What |
|---|---|
| `modify.sw` | `State` with `Partial`, through `modify` (as `../SW-7542-probes/state-partial.sw`) |
| `get-put.sw` | `get` and `put` in a helper that isn't partial |
| `catch-step.sw` | `{State, Fail, Partial}`: `Fail.toResult` on every step |
| `user-both.sw` | the same with a state-like and a failing ability of the program's own |
| `foreach.sw` | `forEach` over two elements in every step |
| `nested-and-deep.sw N D` | a handle site inside a `{Partial}` loop; a tail loop and a recursion that isn't a tail call, `D` deep |

Instructions a step are measured as in
`../../proposals/open-row-handlers/measure.sh` (native `--optimize`,
(201,000 steps − 1,000 steps) / 200,000); the figures are in the
performance log under SW-7582.

`gen4.py FROM TO DIR` writes random programs: `gen3.py`'s
(`../SW-7581-probes/`) with handlers written for any row and the loops made
recursion at `{Partial}`. `gen4check.py NEW BASE FROM TO DIR` runs each on
the new compiler (`run`, `--machine`, `--js`, native, native `--optimize`)
against the baseline with handler removal off, one at a time, and counts
the programs that got a twin that ticks.

`gen5.py FROM TO DIR` (the review's) writes programs of another shape: groups
of functions calling each other with random nested bodies, over five types of
state. `gen4check.py` runs them too.
