# Probes for leaner-native-code.md §7 (SW-7501)

23 December 2026, Speedwell, `main` at `19a5807ecb`. The compiler with the switches is on
branch `lane/SW-7501-probe`, not for merging. The scripts name the lane's worktree and
scratch folder at their top; change those first.

- Switches, read when a program is built (use one `--cache-dir` for each):
  `SELF_TOKEN` holds letters: `b` a reuse copy's own next turn stays in the copy, `r` no
  reuse copies, `u` small results in slots. `SR_DEPTH` is `reuse.rs`'s `DEPTH` (0: copies only
  of functions that build the cell themselves), `SR_CONTEXT` is `opt.rs`'s `CONTEXT_SIZE`.
- `SMALL_RESULTS=1 stitchwort run --machine …` prints the counts. `count.py OUT GROUP..` runs
  the programs, `summ.py OUT` makes the table, kept in `counts.txt`. "Open" there is a cell
  just made, returned, and taken apart by the immediate caller; "passed-on" is one the caller
  hands to a function that only takes it apart. Cells kept in place and filled again count
  as made. The twenty days are every 3.55th of the 71 with an input, by date. `counts.txt`'s
  `fmt` row is a run that failed on a wrong path: `Fmt.Twin.main` on a 36 KB file as text has
  0.8 M cells, 6.2% open, and as a tree (10 KB) 0.3 M, 9.9%.
- `turn.py OUT` writes the loops that take a call's result apart; `run3.py` times them.
- `vb.py build|run VARIANTS PROGRAMS [ROUNDS]` builds and times whole programs.

Not run: clang, JavaScript, any test suite.
