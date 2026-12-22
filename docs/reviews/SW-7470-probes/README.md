# Probes for leaner-native-code.md (SW-7470)

Instruction counts are `/usr/bin/time -l`'s, least of two runs. They hold
steady under load; cycles move by about 3%.

**Where a program's instructions go**

- `trace.py EXE STDIN OUT WINDOWS WINDOW GAP_MS [ARGS]`: single-steps sampled
  stretches of a run through Apple's debugserver (about 600 steps a second).
  Windows are evenly spaced in time, not in instructions, so a phase that
  runs slowly is over-weighted.
- `split.py EXE TRACE TOTAL_G`: shares by function, bytecode instruction, part
  (from `build --native --pc-map`, saved as `EXE.pcmap.json`) and machine
  instruction, and the runtime's share by the compiled code that called it.
- `events.py`: how often each bytecode instruction ran, and its length.
  `kindtests.py`: the share that asks what kind a value is. `runtime.py`:
  the runtime's share split into making and freeing cells.

**What a change would save**

- `kinds.patch`: the compiler with switchable edits, on `259b449052`. **Not
  sound, not for merging:** it assumes what the runtime builds, and nothing
  checks it. `STITCHWORT_KINDS` holds letters, read as a program is built:
  - `k` no reference counting for values whose kind holds no reference, and no
    test where it surely does; `s` a two-way switch as compare and branch;
    `r` a reuse token isn't tested again; `e` fields of a cell about to be
    refilled aren't erased first
  - `f` a dying cell is freed by a short path of its own, into the cell cache
  - `n` every number is taken to be small, `w` constant words of a known kind
    aren't kept, `c` no limit checks: ceilings, not designs
  - `m` a match on a constructor with a computed field takes its arm
- `variants.py COMPILER PROGRAMS LETTERS [NAME=FILE.sw]`: builds, checks the
  output against `expected.txt` and counts. With SW-7460's emitter merged in
  and `STITCHWORT_NATIVE_C="clang -O1"` it gives the clang column.
- `disk-plain.sw`, `memory-game-plain.sw`: the programs as Lean's ports are.
  `disk-plain-unshared.sw`, `day9.py`, `memory-game-inlined.sw`,
  `const-fold-lent.sw`: one change each, said at the top.
