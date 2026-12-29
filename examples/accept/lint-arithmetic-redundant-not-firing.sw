-- The `arithmetic-redundant` lint stays quiet where the tactic needs what it
-- is given, where the list is already plain `arithmetic`, and where the `if
-- h:` name belongs to `if-name-unused`, whose fix drops it.
import Std (Nat)

theorem lemma ∀ (a b: Nat): a * b ≤ b * a := arithmetic [Nat.mulComm a b]

-- The proof of the first case doesn't use the lemma, that of the second does.
theorem neededInOneCase ∀ (a b: Nat) (known: a * b = b * a ∨ 0 ≤ a): a * b ≤ b * a :=
  cases known then arithmetic [Nat.mulComm a b]

theorem plain ∀ (a b: Nat) (ordered: a < b): a ≤ b := arithmetic

theorem named ∀ (a b: Nat): a < b ∨ b ≤ a := if h: a < b then Inl arithmetic [h] else Inr arithmetic [h]
