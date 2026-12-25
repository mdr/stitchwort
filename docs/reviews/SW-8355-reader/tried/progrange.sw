-- Programs (not proofs) with a `match`, an asker, or recursion inside a branch under a long range.
import Std (Bool, Int, List, Nat, Set)
def needs (k: Nat) [auto h: k ≠ 0]: Nat := k
def small (n: Nat) [auto h: n ≤ 5]: Nat := n
def m1 (k: Nat): Nat :=
  if k ∈ 0 ..< 1000000 then
    (match k with
      | 0 => 1
      | Succ j => j)
  else 0
def m2 (k: Nat): Nat :=
  if k ∈ 1 ..< 1000000 then
    (match k with
      | 0 => 1
      | Succ j => needs (Succ j))
  else 0
def m3 (k: Nat) (xs: List Nat): Nat :=
  if k ∈ 0 ..< 1000000 then
    (match xs with
      | [] => k
      | [x, ..rest] => x)
  else 0
def m4 (k: Nat) (h: k ≤ 5): Nat :=
  if k ∈ 0 ..< 1000000 then
    (match k with
      | 0 => small 0
      | Succ j => small j)
  else 0
def m5 (k: Nat): Nat :=
  if k ∈ 0 ..< 1000000 then
    (match h: k with
      | 0 => 1
      | Succ j => j)
  else 0
def m6 (k: Nat): Nat := match k with
  | n if n ∈ 0 ..< 1000000 =>
    (match n with
      | 0 => 1
      | Succ j => j)
  | _ => 0
def down (k: Nat): Nat
    decreasing k
:=
  if k ∈ 1 ..< 1000000 then down (k - 1) else k
def m7 (k: Nat): Bool :=
  k ∈ 0 ..< 1000000
    && (match k with
      | 0 => True
      | Succ j => j > 3)
def m8 (k: Int): Nat :=
  if k ∈ 0 ..< 1000000 then
    (match k with
      | OfNat n => n
      | NegSucc n => 0)
  else 0
def m9 (k: Int): Nat := if k ∈ 0 ..< 1000000 then k.toNat else 0
def m10 (k: Nat): Nat := if k ∈ 0 ..< 1000000 then (let j := k + 1; needs j) else 0
theorem p1 ∀ (k: Nat): m1 k ≤ k + 1 :=
  if k ∈ 0 ..< 1000000 then
    (match k with
      | 0 => byComputing
      | Succ j => arithmetic)
  else byComputing
theorem p2 ∀ (k: Nat): k ≤ k + 1 :=
  if k ∈ 0 ..< 1000000 then
    (match k with
      | 0 => byComputing
      | Succ j => arithmetic)
  else arithmetic
theorem p3 ∀ (k: Nat): k ≤ k + 1 :=
  if k ∈ 0 ..< 1000000 then
    (match e: k + 1 with
      | 0 => cases
      | Succ j => arithmetic)
  else arithmetic
theorem p4 ∀ (k: Nat): m1 k ≤ k + 1 := match k with
  | j if j ∈ 0 ..< 1000000 =>
    (match j with
      | 0 => byComputing
      | Succ i => arithmetic)
  | _ => arithmetic
theorem p5 ∀ (k: Nat) (h: k = 3): m9 3 = 3 := if k ∈ 0 ..< 1000000 then (rewrite <- h then arithmetic) else byComputing
theorem p6 ∀ (k: Nat) (h: k = 3): k = 3 := if k ∈ 0 ..< 1000000 then (rewrite h) else h
