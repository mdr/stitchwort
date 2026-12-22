# Probes for natural-code-fast.md (SW-7482)

Instruction counts are `/usr/bin/time -l`'s, least of two runs, on `main` at
`626fdfea99`, the ordinary build. They hold steady under load.

- `m.sh NAME TARGET PROGRAM [ARGS]`: builds a `.sw` file or an AoC `main`,
  checks its output against `bench/compare/PROGRAM/expected.txt` and prints
  its instructions and peak memory. Needs `S` (a folder with a copy of the
  compiler and of the runtime library built with it) and `W` (the checkout).
  The compiler looks for its runtime library in the main checkout's
  `target/`, which a rebuild there replaces; `m.sh` points it at the copy
  with `STITCHWORT_RUNTIME`.
- `count.sh [CHECKOUT]`: how often the note's patterns occur in the program
  files of `aoc/`, `games/rogue` and `tools/fmt`. Rough: it reads lines, not
  syntax, and `tools/fmt` keeps proofs beside code.

**The ladders.** Each file changes one thing from the one before; the top of
each file says what.

- dijkstra: `dij-m0.sw` (2021 day 15 with the std and Aoc.Common code it calls
  copied in, proofs left out) to `dij-m5.sw`; the last step is
  `../SW-7456-probes/dijkstra-plain.sw`.
- disk: `gen_disk.py OUT` writes `disk-d0.sw` to `disk-d4.sw`, `disk-e2.sw`
  and `disk-f1.sw` from the day's source and `../SW-7470-probes/disk-plain.sw`;
  its top lists them.
- memory-game: `../SW-7470-probes/memory-game-inlined.sw`, then `mg-m2.sw`,
  then `../SW-7470-probes/memory-game-plain.sw`.
- `tomap.sw`: what `List.toMap` costs on 250,000 pairs in key order.

**Lean written our way** (`lean/`). Copy `bench/compare/lean` to a scratch
folder, add the two files to its `Compare/`, and to `lakefile.toml`:

    [[lean_exe]]
    name = "disk_natural"
    root = "Compare.DiskNatural"

    [[lean_exe]]
    name = "memory_game_natural"
    root = "Compare.MemoryGameNatural"

then `nix develop .#compare -c lake build disk_natural memory_game_natural`.

| G | natural | steps | plain | Lean | Lean our way |
|---|---:|---|---:|---:|---:|
| memory-game | 12.96 | inlined 12.14, m2 12.37 | 8.17 | 2.09 | 3.35 |
| disk | 28.05 | d0 28.03, d1 23.97, d2 18.97, d3 18.76, d4 17.50; e2 21.62, f1 26.57 | 17.46 | 6.21 | 7.73 |
| dijkstra | 9.40 | m0 8.59, m1 7.59, m2 7.10, m3 6.23, m4 5.55, m5 4.49 | 4.40 | 1.45 | |
| expressions | 29.86 | mechanical 25.66, specialised 25.38 | 9.49 | 6.58 | |
| scan | 15.35 | mechanical 12.24, specialised 10.18 | 3.39 | 6.57 | |

`tomap.sw`: 0.78 G, of which 0.33 G builds the list.

**What an intermediate list costs** (SW-7487). `list-cost.sh` builds
`list-cost.sw` and prints each variant's instructions an element, set-up taken
off: walk 92.6, sumBy 131.4, map-sum 275.3, map-map-fused 171.6, map-map-sum
439.6, filter-fused 177.9, filter-sum 253.4, own-fused 132.4, own 274.7,
fresh-fused 268.4, fresh-map-sum 395.0, map-fold 183.3, tolist-fold 459.3.
