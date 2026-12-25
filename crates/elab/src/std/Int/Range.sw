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

--| The test `x in from ..< until` is `True` exactly when `x` is in the range.
-- By hand, with the core's facts alone: what a program that writes a range
-- loads has no `arithmetic` (above). The run of `c` integers from `s` holds
-- `s ≤ x < s + c`, by induction on `c`; and with `from ≤ x`, adding the
-- width `(until - from).toNat` to `from` gives the same test as `until`,
-- whether or not `until` is below `from`.
theorem Int.inRangeIff ∀ (x from until: Int): Int.inRange x from until ↔ x ∈ Int.range from until :=
  theorem natAntisym ∀ (m n: Nat) (low: m ≤ n) (high: n ≤ m): m = n := match m, n with
    | Zero, Zero => byComputing
    | Succ m, Succ n => Eq.cong Succ (natAntisym m n low high)
  theorem refl ∀ (a: Int): a ≤ a := match a with | OfNat n | NegSucc n => Nat.leRefl n
  theorem trans ∀ (a b c: Int) (low: a ≤ b) (high: b ≤ c): a ≤ c := match a, b, c with
    | OfNat m, OfNat n, OfNat k => Nat.leTrans m n k low high
    | NegSucc _, _, OfNat _ => byComputing
    | NegSucc m, NegSucc n, NegSucc k => Nat.leTrans k n m high low
  theorem antisym ∀ (a b: Int) (low: a ≤ b) (high: b ≤ a): b = a := match a, b with
    | OfNat m, OfNat n => Eq.cong OfNat (natAntisym n m high low)
    | NegSucc m, NegSucc n => Eq.cong NegSucc (natAntisym n m low high)
  theorem fromNext ∀ (a b: Int): Int.leq (a + 1) b = Int.less a b := match a, b with
    | OfNat n, OfNat m => Eq.cong (.leq m) (Nat.addComm n 1)
    | OfNat _, NegSucc _ => byComputing
    | NegSucc Zero, OfNat _ => byComputing
    | NegSucc Zero, NegSucc _ => byComputing
    | NegSucc (Succ _), OfNat _ => byComputing
    | NegSucc (Succ _), NegSucc _ => byComputing
  theorem belowNext ∀ (a: Int): a ≤ a + 1 := match a with
    | OfNat n => Eq.trans (Eq.cong (Nat.leq n) (Nat.addComm n 1)) (Nat.leSucc n)
    | NegSucc Zero => byComputing
    | NegSucc (Succ n) => Nat.leSucc n
  theorem addNext ∀ (a: Int) (c: Nat): (a + 1) + c.toInt = a + (Succ c).toInt := Int.addAssoc a 1 c.toInt
  theorem belowSum ∀ (a: Int) (c: Nat): a ≤ a + c.toInt := match c with
    | Zero => rewrite Int.addZero a then refl a
    | Succ c => rewrite <- addNext a c then trans a (a + 1) (a + 1 + c.toInt) (belowNext a) (belowSum (a + 1) c)
  theorem inRun ∀ (y: Int) (c: Nat) (s: Int): y ∈ Int.rangeFrom c s ↔ (s ≤ y < s + c.toInt) := match c with
    | Zero => {
      forward = .impossible,
      backward = both =>
        let below: Int.less y s = True := rewrite <- Int.addZero s then both.right
        Void.impossible (Bool.falseNotTrue (Eq.trans (Eq.flipped ((Int.lessReadsFalse y s).backward both.left)) below))
    }
    | Succ c =>
      let rest := inRun y c (s + 1)
      {
        forward = match
          | Inl same =>
            rewrite same then
              Both
                (refl y)
                (Eq.trans (fromNext y (y + (Succ c).toInt)).flipped (rewrite <- addNext y c then belowSum (y + 1) c))
          | Inr later =>
            let both := rest.forward later
            Both (trans s (s + 1) y (belowNext s) both.left) (rewrite <- addNext s c then both.right),
        backward = both =>
          match e: Int.less s y with
            | True => Inr (rest.backward (Both (Eq.trans (fromNext s y) e) (rewrite addNext s c then both.right)))
            | False => Inl (antisym s y both.left ((Int.lessReadsFalse s y).forward e)).flipped
      }
  theorem addWidth ∀ (a b: Int): a + (b - a) = b := calc a + (b - a)
    _ = (b - a) + a := Int.addComm a (b - a)
    _ = b + (Int.neg a + a) := Int.addAssoc b (Int.neg a) a
    _ = b + (a + Int.neg a) := Eq.cong (t => b + t) (Int.addComm (Int.neg a) a)
    _ = b + 0 := Eq.cong (t => b + t) (Int.addNeg a)
    _ = b := Int.addZero b
  theorem belowByNegative ∀ (a b: Int) (k: Nat) (gap: a + NegSucc k = b): b ≤ a :=
    let back: b + (Succ k).toInt = a := calc b + (Succ k).toInt
      _ = (a + NegSucc k) + (Succ k).toInt := Eq.cong (t => t + (Succ k).toInt) gap.flipped
      _ = a + (NegSucc k + (Succ k).toInt) := Int.addAssoc a (NegSucc k) (Succ k).toInt
      _ = a + 0 := Eq.cong (t => a + t) (Int.subNatNatSelf (Succ k))
      _ = a := Int.addZero a
    Eq.trans (Eq.cong (Int.leq b) back.flipped) (belowSum b (Succ k))
  theorem sameEnd ∀ (y a b: Int) (low: a ≤ y): Int.less y (a + (b - a).toNat.toInt) = Int.less y b :=
    let end := addWidth a b
    match gap: b - a, end with
      | OfNat k, end => Eq.cong (Int.less y) end
      | NegSucc k, end =>
        let none := (Int.lessReadsFalse y b).backward (trans b a y (belowByNegative a b k end) low)
        calc Int.less y (a + 0)
          _ = Int.less y a := Eq.cong (Int.less y) (Int.addZero a)
          _ = False := (Int.lessReadsFalse y a).backward low
          _ = Int.less y b := none.flipped
  let run := inRun x (until - from).toNat from
  let reads := Int.inRangeReads x from until
  {
    forward = h =>
      let both := reads.forward h
      run.backward (Both both.left (Eq.trans (sameEnd x from until both.left) both.right)),
    backward = m =>
      let both := run.forward m
      reads.backward (Both both.left (Eq.trans (sameEnd x from until both.left).flipped both.right))
  }

--| Decides `x ∈ from ..< until` by the two comparisons of [`Int.inRange`]: what
--| `if x ∈ from ..< until` tests on `Int` ends, however long the range is.
def Int.decInRange (x from until: Int): Decidable (x ∈ Int.range from until) := {
  holds = Int.inRange x from until,
  sound = (Int.inRangeIff x from until).forward,
  complete = (Int.inRangeIff x from until).backward
}
