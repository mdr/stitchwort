Probes for [../open-row-handlers.md](../open-row-handlers.md). Each is the
code a stage of that design should produce, written by hand as Stitchwort
source, beside the program as it is written today in
[../../reviews/SW-7542-probes](../../reviews/SW-7542-probes/README.md).

`measure.sh STITCHWORT PROBE...` (a copy of SW-7542's) gives instructions a
step. `uf-one` is a whole benchmark: build it with `build --native --optimize`
and count instructions with `/usr/bin/time -l` at 100,000 and 200,000 nodes.

| Probe | Stands for | Today's partner |
|---|---|---|
| `uf-one` | `bench/compare/unionfind` with `State` and `Fail` as one ability at a closed row | `bench/compare/unionfind` |
| `one-ability` (in SW-7542's probes) | the same for the small loop | `state-fail` |
| `catch-one` | `State` outside, one catch around the loop: the catch as a handler that forwards `get` and `put` | `fail-inside-state` |
| `catch-step` | the same, caught once a step | `catch-step-today` |
| `io-out` | `State` with `IO`: the loop returns `Done`, or `Out` with what is left when it meets an `IO` operation | `state-io` |
| `io-plain` | not a stage: the state passed by hand in code at `{IO}`, which costs 746 a step today | |
| `two-one` | two states as one ability with a pair for its state | `two-states` |
| `user-both` | `state-fail` with a state-like and a failing ability of the program's own | `state-fail` |
| `user-state`, `user-fail` | one of the program's own, the other std's | `state-fail` |
| `partial-hand` | `State` with `Partial`: the state as an argument of the `{Partial}` loop | `state-partial` |
