-- The `arithmetic-redundant` lint stays quiet where an item isn't a plain
-- name in scope (an applied lemma, an expression: `arithmetic` can't build
-- those from scope), where the list is already plain `arithmetic`, and where
-- the `if h:` name belongs to `if-name-unused`, whose fix drops it.
import Std (Nat)

theorem fromLess ∀ (a b: Nat) (h: a < b): a ≤ b := arithmetic

theorem applied ∀ (a b: Nat) (ordered: a < b): a < b + 1 := arithmetic [fromLess a b ordered]

theorem expression ∀ (a b: Nat) (ordered: a < b): a ≤ b := arithmetic [Nat.zeroLe a]

theorem plain ∀ (a b: Nat) (ordered: a < b): a ≤ b := arithmetic

theorem named ∀ (a b: Nat): a < b ∨ b ≤ a := if h: a < b then Inl arithmetic [h] else Inr arithmetic [h]

-- A part of a proof written with a dot, and a function of one, aren't read
-- from scope as a record's proof fields are: the lint doesn't try without
-- them.
theorem partOfProof ∀ (a b c: Nat) (both: a ≤ b ∧ b ≤ c): a ≤ c := arithmetic [both.left, both.right]

theorem readTest ∀ (a b: Nat) (e: Nat.leq a b = True): a ≤ b + 1 := arithmetic [e.read]
