-- A case a hypothesis rules out needs no arm, and the function's `induct`
-- needs no case for it either: the checker proves that part of `f.induct`
-- as it fills in the missing arm of `f` (SW-9085).
import Std (List, Nat)

-- For `[]`, `ok` is `i < 0`, which computes to `False = True`.
def get: (xs: List a) → (i: Nat) → i < xs.length → a
  | [x, .._], Zero, _ => x
  | [_, ..xs], Succ i, ok => get xs i ok

theorem getOfZeros ∀ (xs: List Nat) (i: Nat) (ok: i < xs.length) (zeros: ∀ (y ∈ xs) => y = 0): get xs i ok = 0 :=
  match induct (get xs i ok) with
    | eq1 x xs ok => zeros x (Inl byComputing)
    | eq2 x xs i ok ih => ih (y inside => zeros y (Inr inside))

-- An equation of two different constructors of another type: for `Zero`,
-- `known` is `Zero = Succ k`.
def countDown: (n: Nat) → (k: Nat) → n = Succ k → Nat
  | Succ Zero, _, _ => 1
  | Succ (Succ n), _, _ => 1 + countDown (Succ n) n byComputing

theorem countDownCounts ∀ (n k: Nat) (known: n = Succ k): countDown n k known = n :=
  match induct (countDown n k known) with
    | eq1 k known => byComputing
    | eq2 n k known ih => rewrite ih then arithmetic
