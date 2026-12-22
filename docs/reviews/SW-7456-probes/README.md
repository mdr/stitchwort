# SW-7456 probes: splitting the gap to Lean by cause

The experiments behind [docs/proposals/native-gap.md](../../proposals/native-gap.md).
Nothing here is built or tested by the repository; outputs go to a scratch
folder (`$S` below). Run from the repository root. `$SW` is a release
`stitchwort` without the dev features, with its runtime library beside it
(`task build:base -- --out $S HEAD`).

| File | What it is |
|---|---|
| `count.sh` | runs a command N times under `/usr/bin/time -l` (macOS) and prints the least user time, instructions and cycles, with the load |
| `bt.c` | binary-trees by hand in C: `-DWIDE` (our layout or Lean's), `-DCHECKS` (our limit checks), `-DOWNED` (`check` owns or borrows) |
| `rbmap.c` | Lean's rbmap benchmark by hand in C: `-DWIDE`, `-DCHECKS` |
| `clif2c.py` | translates the Cranelift IR of named bodies in a `STITCHWORT_NATIVE_DUMP` listing to C, instruction for instruction |
| `bt_clif_driver.c`, `rbmap_clif_driver.c`, `const_fold_clif_driver.c` | a `main`, a context and the runtime helpers the translated bodies reach, in place of the runtime |
| `lean-padded.sh` | rebuilds one of the Lean ports from Lean's generated C with one constructor's cells padded to our size |
| `dijkstra-plain.sw` | 2021 day 15 written as the Lean port is (flat array, packed queue) |
| `switches.patch` | throwaway switches for `crates/native/src/n1.rs`: `SW7456_NOCHECKS=1` (no step, frame or error checks), `SW7456_NOPAC=1` (no return-address signing), read when a program is built. Never merge it |

## The same IR through clang

```
STITCHWORT_NATIVE_DUMP=1 $SW build --native bench/compare/binary-trees/main.sw -o $S/bt-ours 2> $S/bt.dump
python3 -I docs/reviews/SW-7456-probes/clif2c.py $S/bt.dump Main.Tree.make Main.Tree.check Main.checks 'Main.Tree.make.%54' > $S/bt_clif.c
nix shell nixpkgs#clang -c clang -O1 -w $S/bt_clif.c docs/reviews/SW-7456-probes/bt_clif_driver.c -o $S/bt-clif
docs/reviews/SW-7456-probes/count.sh -n 5 ours $S/bt-ours
docs/reviews/SW-7456-probes/count.sh -n 5 same-IR-clang $S/bt-clif

STITCHWORT_NATIVE_DUMP=1 $SW build --native bench/compare/rbmap/main.sw -o $S/rbmap-ours 2> $S/rb.dump
python3 -I docs/reviews/SW-7456-probes/clif2c.py $S/rb.dump Main.Tree.ins Main.balanceLeft Main.balanceRight Main.Tree.insert \
  Main.mkMap 'Main.Tree.ins[reuse]' 'Main.balanceLeft[reuse]' 'Main.balanceRight[reuse]' > $S/rb_clif.c
nix shell nixpkgs#clang -c clang -O1 -w $S/rb_clif.c docs/reviews/SW-7456-probes/rbmap_clif_driver.c -o $S/rb-clif
docs/reviews/SW-7456-probes/count.sh -n 5 same-IR-clang $S/rb-clif 2000000

STITCHWORT_NATIVE_DUMP=1 $SW build --native bench/compare/const-fold/main.sw -o $S/cf-ours 2> $S/cf.dump
python3 -I docs/reviews/SW-7456-probes/clif2c.py $S/cf.dump Main.mkExpr Main.appendAdd Main.appendMul Main.reassoc Main.constFolding \
  'Main.constFolding.%match1' 'Main.constFolding.%match2' Main.eval 'Main.mkExpr.%62' 'Main.appendAdd[cells]' \
  'Main.appendMul[cells]' 'Main.constFolding[reuse]' 'Main.mkExpr[reuse]' > $S/cf_clif.c
nix shell nixpkgs#clang -c clang -O1 -w $S/cf_clif.c docs/reviews/SW-7456-probes/const_fold_clif_driver.c -o $S/cf-clif
docs/reviews/SW-7456-probes/count.sh -n 5 same-IR-clang $S/cf-clif 20 5
```

The drivers' helper numbers (`ext_55` and so on) and context offsets are
those of the build at `aa6e7e59d2`. On another build a helper may have
another number: the link fails naming it, and the listing shows what it is
called with. Each program must print its `expected.txt`.

## The hand-written versions

```
cd docs/reviews/SW-7456-probes
nix shell nixpkgs#clang -c clang -O3 -DWIDE=1 -DCHECKS=1 -DOWNED=1 bt.c -o $S/btc-111    # our design
nix shell nixpkgs#clang -c clang -O3 -DWIDE=1 -DCHECKS=0 -DOWNED=1 bt.c -o $S/btc-101    # without the limits
nix shell nixpkgs#clang -c clang -O3 -DWIDE=0 -DCHECKS=0 -DOWNED=1 bt.c -o $S/btc-001    # and one-word values
nix shell nixpkgs#clang -c clang -O3 -DWIDE=0 -DCHECKS=0 -DOWNED=0 bt.c -o $S/btc-000    # Lean's design
nix shell nixpkgs#clang -c clang -O3 -DWIDE=1 -DCHECKS=1 rbmap.c -o $S/rbc-11            # likewise: 10, 00
./count.sh -n 5 model $S/btc-111 ; ./count.sh -n 5 model $S/rbc-11 2000000
```

With only variables in registers and helpers inlined (binary-trees; the
`static inline` helpers need `always_inline` first):

```
sed 's/static inline/__attribute__((always_inline)) static inline/' bt.c > $S/bt-ai.c
nix shell nixpkgs#clang nixpkgs#llvm -c sh -c "cd $S && clang -O1 -Xclang -disable-llvm-passes -emit-llvm -S bt-ai.c -o bt-ai.ll \
  && opt -passes=always-inline,mem2reg bt-ai.ll -o bt-m2r.bc && llc -O0 -filetype=obj bt-m2r.bc -o bt-m2r.o && clang bt-m2r.o -o btc-quick"
```

## Lean with our cell sizes, and the rest

```
task bench:compare:check -- binary-trees rbmap        # builds the Lean ports (lake build)
nix develop .#compare -c docs/reviews/SW-7456-probes/lean-padded.sh BinaryTrees binary_trees 1 2 0 40 $S/lean-bt-pad
nix develop .#compare -c docs/reviews/SW-7456-probes/lean-padded.sh Rbmap rbmap 1 3 2 96 $S/lean-rbmap-pad
docs/reviews/SW-7456-probes/count.sh lean bench/compare/lean/.lake/build/bin/rbmap 2000000
docs/reviews/SW-7456-probes/count.sh lean-136 $S/lean-rbmap-pad 2000000

$SW build --native docs/reviews/SW-7456-probes/dijkstra-plain.sw -o $S/dij-plain     # three W-ARRAY-COPY warnings; see the report
docs/reviews/SW-7456-probes/count.sh -i aoc/inputs/2021/day15.txt plain $S/dij-plain

# In a scratch checkout with switches.patch applied and rebuilt:
SW7456_NOCHECKS=1 $SW build --native bench/compare/binary-trees/main.sw -o $S/bt-nochecks
```
