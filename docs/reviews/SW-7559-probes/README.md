Probes for [../SW-7559-floats-and-arrays.md](../SW-7559-floats-and-arrays.md).
Set `STITCHWORT` to a release compiler with its runtime library beside it, and
`OUT` to a folder to build in; use `nix develop .#compare`.

- `turn.py [NAME...]`: instructions and cycles a turn of small loops.
- `build.sh NAME [SCRIPT SUFFIX]`: builds a variant here, or a benchmark, with
  the C changed by `SCRIPT` before clang compiles it.
- `ladder.sh`: the document's steps, once built (suffixes `fl`, `trap`,
  `kinds`, `ceil`); the Lean programs are built with `lake build`.
- `inline_ops.py`: puts Float operations in line. `OPS=8:sub,3:mul,…` gives the
  program's operation numbers, which `oplist.py` lists for each function in the
  order of the source. `ELSE=trap` ends the other path, `FIELDS=7` takes a
  seven-field cell's fields as Floats.
- `fastloop.py`: the two loops written by hand (`LOOP=chain:…`, `reverse:…`).
- `ten.py`, `count_ops.py`: calls of the runtime's primitives, by operation, in
  each benchmark.

Variants: `n-map` (drift in place, no lists), `n-struct` (and the pairs as one
function), `n-args` (and body `i` as seven arguments); `f-swap` (`getOr` and
`set` for `swap`), `f-copy` (the copy made by a loop), `f-both`, `f-one` (and
the loops as one function each); `c-loop` (a loop for the fold).

| `n-body` | `n-map` | `n-struct`, `n-args` | `spectral-norm` |
|---|---|---|---|
| `8:sub,3:mul,24:add,26:sqrt,7:div` | `8:sub,3:mul,11:add,25:sqrt,7:div,12:size` | `8:sub,3:mul,11:add,12:sqrt,7:div` | `14:ofnat,15:div,17:mul,18:add` |
