Probes for [../SW-7542-slow-state-loops.md](../SW-7542-slow-state-loops.md):
one loop a file, each run as `PROBE N`. `NAME-closed.sw` is `NAME.sw` with a
handler written for the closed row `{State Nat}` in place of std's.
`measure.sh STITCHWORT PROBE...` builds and prints instructions a step.

Added with the fix: `handler-inside` (a closed handler run inside a `State`
loop), `array-state` (an array in the state), `deep` (a recursion that isn't a
tail call, for the depth limit), and `caught-each-step` and `partly-applied`,
the two shapes the fix made slower (docs/performance/log.md, SW-7542).
