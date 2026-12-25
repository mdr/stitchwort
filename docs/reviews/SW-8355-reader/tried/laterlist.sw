-- Programs whose branches split on the collection or the element of the condition.
import Std (Bool, List, Map, Nat, Set)
def a1 (n: Nat) (xs: List Nat): Nat :=
  if n ∈ xs then
    (match xs with
      | [] => 0
      | [x, ..rest] => x)
  else 1
def a2 (n: Nat) (xs: List Nat): Nat :=
  if n ∉ xs then
    (match xs with
      | [] => 0
      | [x, ..rest] => x)
  else 1
def a3 (n: Nat) (xs: List Nat): Nat :=
  if n ∈ xs then
    (match n, xs with
      | 0, _ => 0
      | Succ k, [x, ..rest] if k ∈ rest => x
      | _, _ => 3)
  else 1
def a4 (n: Nat) (xs: List Nat): Nat := match xs with
  | [x, ..rest] if n ∈ rest =>
    (match rest with
      | [] => 0
      | [y, .._] => y)
  | [x, ..rest] => a4 n rest
  | [] => 0
def a5 (n: Nat) (s: Set Nat): Nat :=
  if n ∈ s then
    (match s.toList with
      | [] => 0
      | [x, ..rest] => if x ∈ s && x ∉ rest then x else n)
  else 1
theorem q1 ∀ (n: Nat) (xs: List Nat): a1 n xs = a1 n xs + 0 :=
  if n ∈ xs then
    (match xs with
      | [] => byComputing
      | [x, ..rest] => byComputing)
  else byComputing
theorem q2 ∀ (n: Nat) (xs: List Nat) (h: n ∈ xs): xs ≠ [] :=
  if n ∈ xs then (match xs with | [x, ..rest] => byComputing) else cases
