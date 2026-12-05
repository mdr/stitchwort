-- Bounded quantifiers over a `NonEmptyList` (SW-6018): `x ∈ xs` on one is
-- `NonEmptyList.Mem x xs`, so `∀ (x ∈ xs) => P` is `∀ (x: _) =>
-- NonEmptyList.Mem x xs → P`, with no `toList` in between.
import Std (NonEmptyList)

def AllPositive (xs: NonEmptyList Nat): Prop := ∀ (x ∈ xs) => x > 0

-- A proof takes the variable, then its membership, as over a list.
theorem memSelf ∀ (xs: NonEmptyList Nat): ∀ (x ∈ xs) => x ∈ xs := x mem => mem

-- `∃` is proved by the witness, its membership, then the rest.
theorem headWitness ∀ (xs: NonEmptyList Nat): ∃ (x ∈ xs) => x = xs.head :=
  (xs.head, NonEmptyList.headMem xs, byComputing)

-- Sums agree when the functions agree on the elements.
theorem sumAgree ∀ (xs: NonEmptyList Nat) (f g: Nat → Nat) (agree: ∀ (x ∈ xs) => f x = g x): xs.sumBy f = xs.sumBy g :=
  NonEmptyList.sumByCongMem xs f g agree

-- Where a `Bool` is expected it is decided, by `NonEmptyList.decMem`.
def hasSeven (xs: NonEmptyList Nat): Bool := 7 ∈ xs

test "NonEmptyList membership as a test" := hasSeven { head = 1, tail = [7] } ∧ ¬(hasSeven { head = 1, tail = [2] })

theorem decided: if h: 2 ∈ ({ head = 1, tail = [2] }: NonEmptyList Nat) then True else False := byComputing
