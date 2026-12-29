-- A case that a hypothesis rules out, where an arm with a condition comes
-- first: the checker fills in the case whole, condition and all, and the
-- function still has its equations and `induct` (SW-8976, after SW-9085).
import Std (Fin, List, Nat)

-- For `[]`, `ok` is `i < 0`.
def getUntil (stop: Nat): (xs: List Nat) → (i: Nat) → i < xs.length → Nat
  | [_, ..xs], Succ i, ok => getUntil stop xs i ok
  | _, i, _ if i == stop => 0
  | [x, .._], Zero, _ => x

theorem getUntilFits ∀ (stop: Nat) (xs: List Nat) (i: Nat) (ok: i < xs.length): getUntil stop xs i ok ≤ xs.sum :=
  match induct (getUntil stop xs i ok) with
    | eq1 x xs i ok ih => arithmetic [List.sumCons x xs]
    | eq2 xs i ok notArm1 guard => arithmetic
    | eq3 x xs ok notArm2 => arithmetic [List.sumCons x xs]

-- For `Zero`, `i` is a `Fin 0`, which has no value.
def walkTo: (n: Nat) → Fin n → List Nat → Nat
  | n, _, [x, .._] if x == n => 0
  | Succ n, i, [_, ..xs] => 1 + walkTo (Succ n) i xs
  | Succ _, _, [] => 0

theorem walkToFits ∀ (n: Nat) (i: Fin n) (xs: List Nat): walkTo n i xs ≤ xs.length := match induct (walkTo n i xs) with
  | eq1 n i x xs guard => arithmetic
  | eq2 n i x xs notArm1 ih => arithmetic
  | eq3 n i => arithmetic
