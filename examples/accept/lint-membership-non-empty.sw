-- expect-warning: L-MEMBERSHIP
-- `NonEmptyList.Mem x xs` is `x ∈ xs` too, the same term: the lint `membership`
-- (a hint) says so, and its fix writes it, `¬NonEmptyList.Mem x xs` as `x ∉ xs`.
-- A user's own `Mem` is left alone.
import Std (Nat, NonEmptyList)

theorem inNonEmpty ∀ (x: Nat) (xs: NonEmptyList Nat) (h: NonEmptyList.Mem x xs): NonEmptyList.Mem x xs := h

theorem notInNonEmpty ∀ (x: Nat) (xs: NonEmptyList Nat) (h: ¬NonEmptyList.Mem x xs): ¬NonEmptyList.Mem x xs := h

def Mem (x: Nat) (xs: NonEmptyList Nat): Prop := x = xs.head

theorem ownMem ∀ (x: Nat) (xs: NonEmptyList Nat) (h: Mem x xs): Mem x xs := h
