-- Goals print `∀ (x ∈ a) => x ∈ b` as `a ⊆ b` (D3930), whichever way the
-- source wrote it, when `b` doesn't mention `x`.
import Std (Map, Set)

-- Written with `⊆`, bounded, and in full.
theorem written ∀ (a b: Set Nat): a ⊆ b := ?

theorem bounded ∀ (a b: Set Nat): ∀ (x ∈ a) => x ∈ b := ?

theorem long ∀ (a b: Set Nat): ∀ (x: Nat) => x ∈ a → x ∈ b := ?

-- `⊇` is stored, and shown, as `⊆`.
theorem superset ∀ (a b: Set Nat): a ⊇ b := ?

-- Lists, and a list in a map's keys.
theorem lists ∀ (xs ys: List Nat): xs ⊆ ys := ?

theorem mixed ∀ (xs: List Nat) (m: Map Nat Text): xs ⊆ m := ?

-- A hypothesis, and operands that need brackets or don't.
theorem hypothesis ∀ (xs ys: List Nat) (sub: xs ⊆ ys): xs ++ xs ⊆ ys := ?

theorem negated ∀ (xs ys: List Nat): ¬(xs ⊆ ys) ∨ ys ⊆ xs := ?

-- Not a subset: the body isn't a membership of the variable, or the
-- larger side mentions it.
theorem smaller ∀ (xs: List Nat): ∀ (x ∈ xs) => x ≤ x := ?

theorem mentions ∀ (xs: List Nat): ∀ (x ∈ xs) => x ∈ [x] := ?
