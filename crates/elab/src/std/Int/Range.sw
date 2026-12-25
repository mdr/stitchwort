--| Ranges over `Int`: `a ..< b` and `a ..= b` with `Int` ends. Their facts
--| are in `Int/RangeLemmas.sw`.
-- Every program that writes a range loads this file (which of `List.range`
-- and `Int.range` a range is depends on its ends' type, known only once it
-- is elaborated), so it needs only the core and `Bool`'s readings; the
-- lemmas, which need `arithmetic`, are loaded with it.

--| `count` integers counting up from `start`: `Int.rangeFrom 3 (-1)` is `[-1, 0, 1]`.
@[noReceiver]
def Int.rangeFrom (count: Nat) (start: Int): List Int := match count with
  | Zero => []
  | Succ n => [start, ..Int.rangeFrom n (start + 1)]

--| The integers from `from` up to, not including, `until`: `Int.range (-2) 1` is
--| `[-2, -1, 0]`. Empty when `until ≤ from`. It is written `from ..< until`, and
--| `from ..= last` is `Int.range from (last + 1)`. Its facts are [`Int.memRange`]
--| and [`Int.lengthRange`]; recursion and induction go through [`Int.rangeFrom`],
--| which this unfolds to.
def Int.range (from until: Int): List Int := Int.rangeFrom (until - from).toNat from
test "Int.range" :=
  Int.range (-2) 1 == [-2, -1, 0] ∧ Int.range 3 3 == [] ∧ Int.range 5 1 == [] ∧ Int.range (-1) 0 == [-1]

--| Whether `x` is in `from ..< until`, by two comparisons. `x in from ..< until` as a `Bool`
--| on `Int` ends is this call, so the test costs the same however long the range is
--| ([`Int.inRangeIff`] ties it to the membership).
def Int.inRange (x from until: Int): Bool := from <= x && x < until
test "Int.inRange" :=
  Int.inRange (-1) (-3) 2 && !(Int.inRange 2 (-3) 2) && !(Int.inRange (-4) (-3) 2) && !(Int.inRange 0 5 1)

--| `Int.inRange x from until` reads as the two bounds, `from ≤ x < until`
--| ([`Int.inRangeIff`] says it as membership in the range).
@[reading]
theorem Int.inRangeReads ∀ (x from until: Int): Int.inRange x from until ↔ (from ≤ x < until) :=
  Bool.andReads (from <= x) (x < until)

--| `Int.inRange x from until` is `False` exactly when `x` is outside the bounds.
@[reading]
theorem Int.inRangeReadsFalse ∀ (x from until: Int): Int.inRange x from until = False ↔ ¬(from ≤ x < until) :=
  match c: Int.inRange x from until with
    | True => {
      forward = h => (Bool.trueNotFalse h).impossible,
      backward = no => Void.impossible (no (Iff.forward (Int.inRangeReads x from until) c))
    }
    | False => {
      forward = h b =>
        Void.impossible (Bool.falseNotTrue (Eq.trans c.flipped (Iff.backward (Int.inRangeReads x from until) b))),
      backward = no => byComputing
    }
