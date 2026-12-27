-- A law about any `Ord` states its result with that `Ord`'s own `<` and `≤`.
-- `arithmetic` reads them at a type that holds one number as it reads the ones
-- written in a statement.
import Std (Date, Duration, Instant, Nat, Ord, SafeNat)

theorem instants ∀ (a b: Instant): a ≤ b ∨ b ≤ a := match Ord.lessOrLe a b with
  | Inl first => Inl arithmetic [first]
  | Inr second => Inr arithmetic [second]

theorem dates ∀ (a b: Date): a ≤ b ∨ b ≤ a := match Ord.lessOrLe a b with
  | Inl first => Inl arithmetic [first]
  | Inr second => Inr arithmetic [second]

theorem lengths ∀ (a b: Duration): a ≤ b ∨ b ≤ a := match Ord.lessOrLe a b with
  | Inl first => Inl arithmetic
  | Inr second => Inr arithmetic

-- An order made from the number itself (`Ord.byKey`).
theorem safe ∀ (a b: SafeNat): a ≤ b ∨ b ≤ a := match Ord.lessOrLe a b with
  | Inl first => Inl arithmetic [first]
  | Inr second => Inr arithmetic [second]
