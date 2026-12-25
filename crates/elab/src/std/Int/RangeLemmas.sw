--| The facts about ranges over `Int` (`Int/Range.sw`): membership and length.
-- `arithmetic` and `auto` read a membership `x ∈ a ..< b` with these, so a
-- program that writes a range and uses either loads this file.

--| `z.toNat` is `z` when `z` isn't negative, and 0 when it is.
theorem Int.toNatCases ∀ (z: Int): (Nat.toInt (Int.toNat z) = z) ∨ ((z < 0) ∧ (Int.toNat z = 0)) := match z with
  | OfNat k => Inl byComputing
  | NegSucc k => Inr (Both byComputing byComputing)

--| The run `Int.rangeFrom c s` holds the integers from `s` up to, not
--| including, `s + c`.
theorem Int.memRangeFrom ∀ (x: Int) (c: Nat) (s: Int) (h: x ∈ Int.rangeFrom c s): s ≤ x < s + c.toInt := match c, h with
  | Zero, h => h.impossible
  | Succ c, Inl q => arithmetic
  | Succ c, Inr m => arithmetic [Int.memRangeFrom x c (s + 1) m]

--| Every integer from `s` up to, not including, `s + c` is in the run
--| `Int.rangeFrom c s`.
theorem Int.memRangeFromOf ∀ (x: Int) (c: Nat) (s: Int) (h: s ≤ x < s + c.toInt): x ∈ Int.rangeFrom c s := match c with
  | Zero => Void.impossible (arithmetic [h.left, h.right])
  | Succ c => if x ≤ s then Inl (arithmetic [h.left]) else Inr (Int.memRangeFromOf x c (s + 1) (arithmetic [h.right]))

--| `x ∈ Int.range a b` gives `a ≤ x < b`; for `arithmetic` and `auto`, which
--| take a hypothesis `x ∈ a ..< b` apart into `a ≤ x` and `x < b` with it.
--| [`Int.memRange`] has both directions as one `↔`.
theorem Int.memRangeBounds ∀ (x a b: Int) (m: x ∈ Int.range a b): a ≤ x < b :=
  let (low, high) := Int.memRangeFrom x (b - a).toNat a m
  match Int.toNatCases (b - a) with
    | Inl back => arithmetic
    | Inr (Both _ zero) => arithmetic

--| `a ≤ x < b` gives `x ∈ Int.range a b`; for `arithmetic` and `auto`, which prove a goal
--| `x ∈ a ..< b` from the two bounds with it.
theorem Int.memRangeOf ∀ (x a b: Int) (h: a ≤ x < b): x ∈ Int.range a b :=
  let width := Int.toIntToNat (b - a) (arithmetic [h.left, h.right])
  Int.memRangeFromOf x (b - a).toNat a (arithmetic [h.left, h.right])

--| `x` is in `a ..< b` exactly when `a ≤ x < b`.
theorem Int.memRange ∀ (x a b: Int): x ∈ Int.range a b ↔ (a ≤ x < b) :=
  { forward = Int.memRangeBounds x a b, backward = Int.memRangeOf x a b }

--| The test `x in from ..< until` is `True` exactly when `x` is in the range.
theorem Int.inRangeIff ∀ (x from until: Int): Int.inRange x from until ↔ x ∈ Int.range from until := {
  forward = h => Int.memRangeOf x from until (Iff.forward (Int.inRangeReads x from until) h),
  backward = m => Iff.backward (Int.inRangeReads x from until) (Int.memRangeBounds x from until m)
}

--| Decides `x ∈ from ..< until` by the two comparisons of [`Int.inRange`]: what
--| `if x ∈ from ..< until` tests on `Int` ends, however long the range is.
def Int.decInRange (x from until: Int): Decidable (List.Mem x (Int.range from until)) := {
  holds = Int.inRange x from until,
  sound = (Int.inRangeIff x from until).forward,
  complete = (Int.inRangeIff x from until).backward
}

--| `Int.rangeFrom c s` has `c` integers.
theorem Int.lengthRangeFrom ∀ (c: Nat) (s: Int): List.length (Int.rangeFrom c s) = c := match c with
  | Zero => byComputing
  | Succ c => Eq.cong Succ (Int.lengthRangeFrom c (s + 1))

--| `a ..< b` has `b - a` integers, or none when `b ≤ a`.
theorem Int.lengthRange ∀ (a b: Int): List.length (Int.range a b) = (b - a).toNat := Int.lengthRangeFrom (b - a).toNat a

--| The run `Int.rangeFrom c s` has no repeats: each integer is below the ones after it.
theorem Int.distinctRangeFrom ∀ (c: Nat) (s: Int): List.Distinct (Int.rangeFrom c s) := match c with
  | Zero => Trivial
  | Succ c =>
    Both (m => Void.impossible (arithmetic [Int.memRangeFrom s c (s + 1) m])) (Int.distinctRangeFrom c (s + 1))

--| `a ..< b` has no repeats.
theorem Int.distinctRange ∀ (a b: Int): List.Distinct (Int.range a b) := Int.distinctRangeFrom (b - a).toNat a
