-- Goals print a bounded quantifier back as the bounded form (D3843),
-- whichever way the source wrote it: `∀ (x: Nat) => x ∈ xs → P` shows as
-- `∀ (x ∈ xs) => P`, as `∃ (x: Nat) => x ∈ xs ∧ P` shows as `∃ (x ∈ xs) => P`.
import Std (Map, Set)

-- A list, written bounded and written out.
theorem listBounded ∀ (xs: List Nat): ∀ (x ∈ xs) => x ≤ x := ?

theorem listLong ∀ (xs: List Nat): ∀ (x: Nat) => x ∈ xs → x ≤ x := ?

-- A set, and a map's keys.
theorem setBounded ∀ (s: Set Nat): ∀ (x ∈ s) => x ≤ x := ?

theorem setLong ∀ (s: Set Nat): ∀ (x: Nat) => x ∈ s → x ≤ x := ?

theorem mapBounded ∀ (m: Map Nat Text): ∀ (k ∈ m) => k ≤ k := ?

theorem mapLong ∀ (m: Map Nat Text): ∀ (k: Nat) => k ∈ m → k ≤ k := ?

-- An `∃`.
theorem existsBounded ∀ (xs: List Nat): ∃ (x ∈ xs) => x ≤ x := ?

theorem existsLong ∀ (xs: List Nat): ∃ (x: Nat) => x ∈ xs ∧ x ≤ x := ?

-- Nested: a later range mentions an earlier variable, and a group.
theorem nested ∀ (grid: List (List Nat)): ∀ (row ∈ grid) (cell ∈ row) => cell ≤ cell := ?

theorem grouped ∀ (xs: List Nat): ∀ (a b ∈ xs) => a ≤ b ∨ b ≤ a := ?

-- Ordinary binders stay as they are.
theorem mixed ∀ (xs: List Nat): ∀ (n: Nat) (x ∈ xs) => x + n ≥ n := ?

-- A named premise the rest uses doesn't fold.
theorem named ∀ (xs: List Nat): ∀ (x: Nat) (h: x ∈ xs) => h = h := ?
