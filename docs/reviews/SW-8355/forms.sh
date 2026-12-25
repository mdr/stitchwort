#!/usr/bin/env bash
# Proofs about one function, `if CONDITION then 1 else 2`, whose branch uses
# the condition's fact (`used`), or by a name (`named`), or not (`plain`), for a
# set, a list, a range and `<=`. Prints, for each, the theorems that fail. No
# proof should pass for `plain` and fail for `used`, or the other way round.
# Usage: forms.sh BINARY OUT [STD]
#   BINARY  the stitchwort to try; OUT  a scratch folder for the programs and
#   the check cache (one for each binary); STD  its library, if not the one it finds.
bin=$(realpath "$1") out=$2 std=$3
mkdir -p "$out" && cd "$out" && out=$PWD || exit 1

export STITCHWORT_JOBS=2
check() { nice -n 15 "$bin" check ${std:+--std-dir "$std"} --cache-dir "$out/cache" "$@"; }
for c in set list range le; do
case $c in
 set) T="(s: Set Nat)"; A="s"; C="m ∈ s"; N="m ∉ s"; B="s.contains m";;
 list) T="(s: List Nat)"; A="s"; C="m ∈ s"; N="m ∉ s"; B="s.contains m";;
 range) T="(s: Nat)"; A="s"; C="m ∈ 3 ..< s"; N="m ∉ 3 ..< s"; B="List.inRange m 3 s";;
 le) T="(s: Nat)"; A="s"; C="m <= s"; N="¬(m ≤ s)"; B="Nat.leq m s";;
esac
for w in plain used named; do
case $w in
 plain) d="if $C then 1 else 2";;
 used) d="if $C then (let k: $C := byFacts; 1) else 2";;
 named) d="if h: $C then (let k: $C := h; 1) else 2";;
esac
cat > $c-$w.sw <<E
import Std (Bool, Decidable, Eq, List, Nat, Set)
def x (m: Nat) $T: Nat := $d
theorem posCases ∀ (m: Nat) $T (h: $C): x m s = 1 := cases
theorem negCases ∀ (m: Nat) $T (h: $N): x m s = 2 := cases
theorem bothCases ∀ (m: Nat) $T: x m s ≤ 2 := cases
theorem posTest ∀ (m: Nat) $T (h: $B = True): x m s = 1 := rewrite h
theorem posUnfold ∀ (m: Nat) $T (h: $B = True): (y: Nat) → y = x m s → y = 1 := y e => rewrite e, h
theorem negTest ∀ (m: Nat) $T (h: $B = False): x m s = 2 := rewrite h
theorem byMatch ∀ (m: Nat) $T: x m s ≤ 2 := match c: $B with | True => byComputing | False => byComputing
theorem byMatchCases ∀ (m: Nat) $T: x m s ≤ 2 := match c: $B with | True => cases | False => cases
theorem byIf ∀ (m: Nat) $T: x m s ≤ 2 := if h: $C then cases else cases
theorem byIfUnnamed ∀ (m: Nat) $T: x m s ≤ 2 := if $C then cases else cases
theorem sameIf ∀ (m: Nat) $T: x m s = (if $C then 1 else 2) := byComputing
theorem sameIfNamed ∀ (m: Nat) $T: x m s = (if h: $C then 1 else 2) := byComputing
theorem sameTest ∀ (m: Nat) $T: x m s = (if $B then 1 else 2) := byComputing
theorem sameIfRewrite ∀ (m: Nat) $T (h: (if $C then 1 else 2) = 7): x m s = 7 := rewrite h
theorem sameIfFacts ∀ (m: Nat) $T (h: (if $C then 1 else 2) = 7): x m s = 7 := byFacts
theorem sameIfAt ∀ (m: Nat) $T (h: x m s = 7): (if $C then 1 else 2) = 7 := rewrite h
theorem sameIfAtFacts ∀ (m: Nat) $T (h: x m s = 7): (if $C then 1 else 2) = 7 := byFacts
theorem lemmaFacts ∀ (m: Nat) $T (h: $C): x m s = 1 := byFacts [posCases]
theorem lemmaRewrite ∀ (m: Nat) $T (h: $C): x m s + 1 = 2 := rewrite posCases
theorem elimLaw ∀ (m: Nat) $T: x m s = Decidable.elim (Bool.decTrue ($B)) (_ => 1) (_ => 2) := byComputing
theorem testLaw ∀ (m: Nat) $T: x m s = Bool.ifThenElse ($B) (_ => 1) (_ => 2) := byComputing
theorem fromResult ∀ (m: Nat) $T (h: x m s = 1): $C := cases
theorem fromResultMatch ∀ (m: Nat) $T (h: x m s = 1): $B = True := match c: $B with | True => byComputing | False => cases
theorem overArith ∀ (m: Nat) $T: x m s < 3 := arithmetic [bothCases m s]
E
# The same with the numbers' types written, so that nothing in a branch is
# still waiting for its type when the `if` is made.
sed 's/ then 1 else 2)/ then (1: Nat) else (2: Nat))/' $c-$w.sw > $c-$w-typed.sw
done; done
for c in set list range le; do for w in plain used named; do for t in "" -typed; do
  echo -n "$c $w$t: "
  check $c-$w$t.sw 2>&1 | awk '
    /^\[E-/ { want = 1 }
    want && match($0, /(theorem|def) [a-zA-Z]+/) { print substr($0, RSTART, RLENGTH); want = 0 }
    /^checked/ { print "all pass" }' | sed 's/theorem //' | sort -u | tr '\n' ' '
  echo
done; done; done
