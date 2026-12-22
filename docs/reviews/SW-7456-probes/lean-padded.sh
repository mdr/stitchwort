#!/usr/bin/env bash
# lean-padded.sh MODULE EXE TAG OBJS SCALARS PAD OUT
# Rebuilds one of bench/compare/lean's programs from Lean's own generated C
# with one constructor's cells made PAD bytes bigger, so Lean runs with
# Stitchwort's cell size and nothing else changed. Run after `lake build`,
# inside `nix develop .#compare`, from the repository root.
#   lean-padded.sh BinaryTrees binary_trees 1 2 0 40 /tmp/bt-pad    # node 24 -> 64 bytes
#   lean-padded.sh Rbmap rbmap 1 3 2 96 /tmp/rbmap-pad              # node 40 -> 136 bytes
set -euo pipefail
module=$1 exe=$2 tag=$3 objs=$4 scalars=$5 pad=$6 out=$7
build=bench/compare/lean/.lake/build
include=$(dirname "$(dirname "$(readlink -f "$(command -v lean)")")")/include
work=$(mktemp -d)
sed "s/lean_alloc_ctor($tag, $objs, $scalars)/lean_alloc_ctor($tag, $objs, $((scalars + pad)))/g" \
  "$build/ir/Compare/$module.c" > "$work/$module.c"
if cmp -s "$build/ir/Compare/$module.c" "$work/$module.c" && [ "$pad" != 0 ]; then
  echo "no lean_alloc_ctor($tag, $objs, $scalars) in $module.c" >&2; exit 1
fi
clang -c -o "$work/$module.o" "$work/$module.c" -I "$include" -fstack-clash-protection \
  -ffp-contract=off -fdata-sections -ffunction-sections -fvisibility=hidden \
  -Wno-unused-command-line-argument -O3 -DNDEBUG -DLEAN_EXPORTING
{ echo "\"$work/$module.o\""; tail -n +2 "$build/bin/$exe.rsp"; } > "$work/link.rsp"
MACOSX_DEPLOYMENT_TARGET=14.0 clang -o "$out" "@$work/link.rsp"
rm -r "$work"
