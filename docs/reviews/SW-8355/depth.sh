#!/usr/bin/env bash
# The steps of `… = 1 := byComputing` with a test inside the element of a
# test, 1 to 5 deep: `if (if 1 ∈ s then 1 else 2) ∈ s then 1 else 2`. `plain`
# doesn't use the fact, `used` has it by a name, `le` is `<= 5`, `range` a named
# range. Doubles for each level where `Decidable.elim` is made.
# Usage: depth.sh BINARY OUT [STD]
#   BINARY  the stitchwort to try; OUT  a scratch folder for the programs and
#   the check cache (one for each binary); STD  its library, if not the one it finds.
bin=$(realpath "$1") out=$2 std=$3
mkdir -p "$out" && cd "$out" && out=$PWD || exit 1

export STITCHWORT_JOBS=2
check() { nice -n 15 "$bin" check ${std:+--std-dir "$std"} --cache-dir "$out/cache" "$@"; }
for N in 10 50; do for d in 1 2 3 4 5; do
  p=1 q=1 r=1 u=1
  for ((i = 0; i < d; i++)); do
    p="(if $p ∈ s then 1 else 2)"
    q="(if h: $q ∈ s then (let k := h; 1) else 2)"
    r="(if $r <= 5 then 1 else 2)"
    u="(if h: $u ∈ 0 ..< $N then (let k := h; 1) else 2)"
  done
  head="import Std (Bool, List, Nat, Set)
def s: Set Nat := (0 ..< $N).toSet"
  printf '%s\ntheorem t: %s = 1 := byComputing\n' "$head" "$p" > plain-$N-$d.sw
  printf '%s\ntheorem t: %s = 1 := byComputing\n' "$head" "$q" > used-$N-$d.sw
  printf '%s\ntheorem t: %s = 1 := byComputing\n' "$head" "$r" > le-$N-$d.sw
  printf '%s\ntheorem t: %s = 1 := byComputing\n' "$head" "$u" > range-$N-$d.sw
done; done
for k in plain used le range; do for N in 10 50; do
  echo -n "$k, $N elements:"
  for d in 1 2 3 4 5; do
    check --timings=20 $k-$N-$d.sw 2>&1 | awk '/^declaration/ { on = 1 } on && $1 == "t" { printf " %s", $5; exit }'
  done
  echo
done; done
