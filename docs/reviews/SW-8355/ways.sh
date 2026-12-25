#!/usr/bin/env bash
# Every way a rule asks for a range's membership, of an unnamed condition's
# fact and of a named one's: both files should check.
# Usage: ways.sh BINARY OUT [STD]
#   BINARY  the stitchwort to try; OUT  a scratch folder for the programs and
#   the check cache (one for each binary); STD  its library, if not the one it finds.
bin=$(realpath "$1") out=$2 std=$3
mkdir -p "$out" && cd "$out" && out=$PWD || exit 1

export STITCHWORT_JOBS=2
check() { nice -n 15 "$bin" check ${std:+--std-dir "$std"} --cache-dir "$out/cache" "$@"; }
write() {
local H=$1
cat <<F
import Std (Bool, Int, List, Nat, auto, Eq)

def size (n a b: Nat): Nat := if n ∈ a ..< b then 1 else 2
theorem sizeIn ∀ (n a b: Nat) (h: n ∈ a ..< b): size n a b = 1 := Eq.cong (t => if t then 1 else 2) ((List.inRangeIff n a b).backward h)
def need (n: Nat) [auto h: n ∈ 3 ..< 9]: Nat := n
def needAny (n a b: Nat) [auto h: n ∈ a ..< b]: Nat := n
def needInt (n: Int) [auto h: n ∈ -3 ..< 9]: Nat := 1
def take [n: Nat] (h: n ∈ 3 ..< 9): Nat := n
def out (n: Nat) [auto h: n ∉ 3 ..< 9]: Nat := n

def byAuto (n: Nat): Nat := if $H n ∈ 3 ..< 9 then need n else 0
def byAutoAny (n a b: Nat): Nat := if $H n ∈ a ..< b then needAny n a b else 0
def byAutoInt (n: Int): Nat := if $H n ∈ -3 ..< 9 then needInt n else 0
def autoTerm (n: Nat) (use: n ∈ 3 ..< 9 → Nat): Nat := if $H n ∈ 3 ..< 9 then use (auto) else 0
def facts (n: Nat) (use: n ∈ 3 ..< 9 → Nat): Nat := if $H n ∈ 3 ..< 9 then use (byFacts) else 0
def factsInt (n: Int) (use: n ∈ -3 ..< 9 → Nat): Nat := if $H n ∈ -3 ..< 9 then use (byFacts) else 0
def arith (n: Nat) (use: n ∈ 3 ..< 9 → Nat): Nat := if $H n ∈ 3 ..< 9 then use (arithmetic) else 0
def bounds (n: Nat) (use: 3 ≤ n → n < 9 → Nat): Nat := if $H n ∈ 3 ..< 9 then use (arithmetic) (arithmetic) else 0
def outAuto (n: Nat): Nat := if $H n ∈ 3 ..< 9 then 0 else out n
def outNotIn (n: Nat): Nat := if $H n ∉ 3 ..< 9 then out n else 0
def inNotIn (n: Nat): Nat := if $H n ∉ 3 ..< 9 then 0 else 7
def both (n m: Nat): Nat := if $H n ∈ 3 ..< 9 ∧ m ≤ 4 then need n else 0
theorem premise ∀ (n: Nat) (other: size n 3 9 + 1 = 2): size n 3 9 + 1 = 2 := if $H n ∈ 3 ..< 9 then (rewrite sizeIn then byComputing) else other
theorem applied ∀ (n: Nat) (other: n < 3 ∨ 9 ≤ n → size n 3 9 = 1): size n 3 9 = 1 := if $H n ∈ 3 ..< 9 then sizeIn n 3 9 (byFacts) else other (arithmetic)
F
}
write "" > unnamed.sw
write "h:" > named.sw
check unnamed.sw
check named.sw
