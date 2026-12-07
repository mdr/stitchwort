-- A `Vec` in a goal prints in brackets, its lengths hidden: `VCons x (VCons
-- y v)` is `[x, y, ..v]`, and `VNil` is `[]`.
import Std (Nat, NonEmptyList, Option, Vec)

theorem twoMore ∀ (x y: Nat) (v: Vec Nat n): VCons x (VCons y v) = VCons y (VCons x v) := ?

theorem closed: (VCons 1 (VCons 2 VNil): Vec Nat 2) = [2, 1] := ?

-- A `Vec.append` prints as the spreads that build it; one whose left side is
-- itself a chain or an append is a different term from the flat spreads, and
-- keeps its call.
theorem appended ∀ (u v: Vec Nat n): Vec.append u v = Vec.append v u := ?

theorem leftNested ∀ (u v: Vec Nat 2): Vec.append (Vec.append u v) v = Vec.append u (Vec.append v v) := ?

-- Brackets on the left of `=` or `≠` carry their type, which nothing else
-- there fixes: bare, they would read back as a `List`. A `NonEmptyList` is
-- the same.
theorem differs ∀ (x: Nat) (v: Vec Nat n): VCons x v ≠ VCons (x + 1) v := ?

theorem nonEmpty ∀ (x: Nat) (xs: List Nat): ([x, ..xs]: NonEmptyList Nat) = [x, ..xs] := ?

-- Inside the left side, brackets in a part whose type the side's type fixes
-- (a constructor's field, a tuple's part, a list's item) put the equation's
-- type on the whole side; the right side still takes its type from the left.
theorem someVec ∀ (x: Nat) (v: Vec Nat n): Some (VCons x v) = Some (VCons x v) := ?

theorem tuplePart ∀ (x y: Nat) (v: Vec Nat n): (VCons x v, y) = (VCons x v, y) := ?

theorem listOfVecs ∀ (x: Nat) (v: Vec Nat n): [VCons x v] = [VCons x v] := ?

-- Passed to a parameter of a type of its own, `Option a` here, brackets carry
-- their type's head with holes for the rest; passed to a `Vec` parameter, or
-- before a projection's dot, they are a call's argument.
theorem generic ∀ (x: Nat) (v: Vec Nat n): Option.isSome (Some (VCons x v)) = Option.isSome (Some v) := ?

theorem vecParameter ∀ (x: Nat) (v: Vec Nat n): Vec.length (VCons x v) = n + 1 := ?

theorem projected ∀ (x: Nat) (xs: List Nat): ({ head = x, tail = xs }: NonEmptyList Nat).head = x := ?
