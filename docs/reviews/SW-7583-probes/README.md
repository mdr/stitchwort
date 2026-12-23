Probes for [../SW-7583-io-code.md](../SW-7583-io-code.md): one loop a file,
run as `PROBE N`. `measure.sh STITCHWORT PROBE...` builds each and prints
instructions a step.

- `tail-*`: a tail loop; `rec-*`: a recursion that isn't a tail call;
  `fold-*`, `foreach-*`, `map-*`: std's list functions with an `IO` step;
  `partial-*`: rows with `Partial`; `own-*`: a user's own ability.
- `-pure`, `-row` (the ability in the row, never used), `-never` (an
  operation behind a test that is never true), `-thousand`, `-every`.
- Stand-ins for a fix: `*-sunk` (what follows the print written in both
  branches), `fold-hand` (the fold at a fixed row), `partial-out` (partial
  code that stops at each print), `print-once` (the text built, then printed
  once).
- `pure-eager`, `pure-pair`, `pure-record`: no ability; a value only one branch
  reads. `state-pair`: the same in a `State` loop (SW-7591).
