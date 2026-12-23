# Probes for walker-copies.md (SW-7491)

23 December 2026, Speedwell, `main` at `58e0d067ac`, the ordinary build unless said.
`S` is a scratch folder as for [`../SW-7482-probes/m.sh`](../SW-7482-probes/README.md),
which builds each program there as `exe-NAME`; `W` is the checkout.

- `gen.py LADDER OUT`: disk and dijkstra with only their lists gone; its top says
  what each file is. LADDER holds `../SW-7482-probes/gen_disk.py`'s files.
  `disk-l3.sw` leaves one proof as `?` and counts down a fuel, which costs it a
  little; `build` accepts it with a warning.
- `cycles.py ROUNDS disk|dij|list`: runs the built programs turn about, and prints
  each one's least cycles and instructions.
- `bound.py OUT [KIND..]`, `bound-run.py ROUNDS`: loops of nine shapes and twelve
  widths, with a list and joined by hand. Build `bound.sw` as `S/exe-bound`.
- `reach.py [-v]`: the sites of `../SW-7487-sites.tsv` a copy would reach.
- `days.patch`: 2020 day 17 and 2021 day 12 with their lists joined by hand.

| | G cycles | | G instructions | |
|---|---:|---:|---:|---:|
| disk, natural | 5.849 | | 26.73 | |
| `disk-l1`, one walk of the map | 5.285 | -9.6% | 23.15 | -13.4% |
| `disk-l2`, and `replicate ++` joined | 5.170 | -11.6% | 22.40 | -16.2% |
| `disk-l3`, a stack of trees, `minBy` as it is | 5.995 | +2.4% | 27.68 | +3.5% |
| `disk-d1`, SW-7482's fold | 5.217 | -10.8% | 22.72 | -15.0% |
| dijkstra, natural | 1.659 | | 8.96 | |
| `dij-m0`, its library code copied in | 1.502 | | 8.14 | |
| `dij-l1`, from m0 | 1.538 | +2.4% on m0 | 8.34 | +2.4% |
| `dij-m2`, no dictionaries | 1.236 | | 6.83 | |
| `dij-l2`, from m2, two functions | 1.289 | +4.3% on m2 | 6.92 | +1.3% |
| `dij-l3`, from m2, one test an edge | 1.293 | +4.6% on m2 | 6.94 | +1.7% |
| `dij-l4`, from m2, one function | 1.264 | +0.2% on m2 | 6.69 | -2.0% |
| `dij-m3`, SW-7482's step, which also unrolls the directions | 1.099 | -11.1% on m2 | 5.99 | -12.2% |
| 2020 day 17 | 2.205 / 2.203 | 0% | 11.92 / 11.88 | -0.3% |
| 2021 day 12 | 1.246 / 1.192 | -4.3% | 6.26 / 5.98 | -4.5% |

Least of 4 at load 3; `disk-l3` and `dij-l4` in a second run at load 4, where the
programs in both runs gave the same percentages, except m2 (1.262, which l4's is
against); the days least of 3.

`list-cost.sw`, cycles and instructions an element: walk 11.8 / 90, sumBy 16.1 / 126,
map-sum 37.9 / 264, map-map-fused 20.7 / 164, map-map-sum 57.0 / 408, filter-fused
22.1 / 168, filter-sum 33.3 / 241, own-fused 16.2 / 126, own 37.8 / 264, fresh-fused
37.7 / 268, fresh-map-sum 53.0 / 376, map-fold 36.0 / 165, tolist-fold 96.5 / 456.

`bound.sw`, cycles saved an element walked by joining (minus: lost). The columns are the
values the consumer carries and, after the stroke, those the producer's function captures.

| shape | 0/0 | 0/4 | 2/2 | 4/0 | 4/4 | 6/0 | 6/2 | 6/4 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `map` | 19 | 28 | 22 | 19 | 27 | 20 | 24 | 27 |
| `mapcall` | 21 | 30 | 23 | 20 | 28 | 20 | 24 | 29 |
| `usecall` | 19 | 27 | 23 | 19 | 27 | 18 | 23 | 25 |
| `keep` | 12 | 20 | 15 | 12 | 19 | 12 | 15 | 20 |
| `keepcall` | 12 | 31 | 15 | 12 | 30 | 12 | 16 | 32 |
| `optin` | 18 | 27 | 21 | 18 | 26 | 18 | 21 | 25 |
| `opt` | -3 | -6 | -13 | -17 | -17 | -22 | -24 | -24 |
| `split` | 2 | 10 | 5 | 1 | 10 | 2 | 5 | -62 |
| `pair` | 6 | 13 | 5 | 2 | 9 | -2 | -2 | -66 |
| through clang: `map` | 17 | 20 | 19 | 18 | 20 | 16 | 17 | 17 |
| through clang: `keep` | 0 | 13 | 9 | 9 | 13 | 8 | 9 | 12 |
| through clang: `opt` | -5 | -9 | -9 | -10 | -15 | -15 | -19 | -22 |
| through clang: `split` | 1 | 3 | 5 | 0 | 4 | -1 | 4 | -42 |
