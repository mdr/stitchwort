# Probes for SW-7538

The one experiment in [lean-benchmarks.md](../../proposals/lean-benchmarks.md) §3.1: a loop that
adds up `i * i % 7`, written plainly, with state, and with state and failure, in both languages.

- `loop.sw`: `plain`, `state` (`Std.State`), `checked` (`State` beside `Fail`).
- `lean/Loop.lean`: `plain`, `state` (`StateM`), `checked` (`StateT` over `Except`), `mut` (`for`
  with `let mut`).
- `measure.py RUNS N`: cycles and instructions of each mode, least of RUNS, a run of size 1 taken
  off.

```
stitchwort build --native --optimize loop.sw -o loop-sw     # a release build beside its runtime library
(cd lean && lake build)                                     # in `nix develop .#compare`
dev/quiet ask SW-N 5 && dev/quiet run SW-N -- python3 measure.py 3 20000000
```
