# Timing `build --optimize` (SW-7469)

`bench.py` builds the 18 comparison programs with `build --native` and `build
--optimize`, checks their output and times them. `results.json` is the run in
the [performance log](../../performance/log.md): for each program the load, then
cycles, instructions and user seconds of each build's fastest run.

```
export SW=…/target/release/stitchwort OUT=…     # `task build:base`'s build
python3 -I docs/reviews/SW-7469-probes/bench.py build
python3 -I docs/reviews/SW-7469-probes/bench.py run --runs 5
python3 -I docs/reviews/SW-7469-probes/bench.py table
```
