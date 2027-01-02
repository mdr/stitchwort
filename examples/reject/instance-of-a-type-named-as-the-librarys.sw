-- A program's type may have the name of one of the library's, `Date` here: the
-- instance that the compiler made for it is told as its own, not as the one of
-- `Std.Date` (SW-5489).
-- expect-error: E-REFL
import Std (Nat, Ord)

type Date = | Early | Late (day: Nat)

theorem same ∀ (order: Nat → Ord Date) (use: ∀ [a: Type] [auto o: Ord a] => a → Nat) (date: Date):
    use [o := order 0] date = use date :=
  byComputing
