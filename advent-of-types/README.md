# Advent of Types

Solutions to the "Advent of Types" type theory puzzles (one a day in
December 2026, from @typememetics), separate from Advent of Code (`aoc/`).
Each day implements what the puzzle asks and proves it.

    $ cd advent-of-types && stitchwort check && stitchwort audit

- Day 1 (`src/AdventOfTypes/Day01/`): `distribute: (a, Either b c) →
  Either (a, b) (a, c)` and its inverse, both compositions proved the
  identity. The law is that product distributes over sum,
  `a × (b + c) ≅ a × b + a × c`.
