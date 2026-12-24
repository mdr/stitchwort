--| Decimal digits of a `Nat`: `Nat.digits` and `Nat.fromDigits`, the lemmas
--| about them, and the digit values of characters.
-- This file was the prelude's digit block.

--| `n / 10 < n` once `n` has two digits.
theorem Nat.divTenLess ∀ (n: Nat) (h: 9 < n): Succ (n / 10) ≤ n := match n with
  | Succ n =>
    Nat.divLeOfLtMul
      (Succ n)
      n
      10
      (Nat.leTrans n
        (n * 10)
        (8 + n * 10)
        (Nat.leCongRight n (n + n * 9) (n * 10) algebra (Nat.leAddRight n (n * 9)))
        (Nat.leAddLeft 8 (n * 10)))

--| The decimal digits of `n`, most significant first, in front of `acc`.
@[tailrec]
def Nat.digitsAcc (n: Nat) (acc: List Nat): List Nat
    decreasing n
:=
  if n < 10 then [n, ..acc] else Nat.digitsAcc (n / 10) [n % 10, ..acc]

--| The number whose decimal digits these are, most significant first. Digits
--| above 9 carry into their neighbours: it is `Nat.digits`'s inverse only on
--| real digit lists.
def Nat.fromDigits (digits: List Nat): Nat := List.foldLeft digits 0 (acc digit => acc * 10 + digit)

--| `Nat.fromDigits` starting from `a` instead of 0: `a` is shifted left past
--| every digit.
theorem Nat.fromDigitsFrom ∀ (a: Nat) (ds: List Nat):
    List.foldLeft ds a (acc d => acc * 10 + d) = a * Nat.pow 10 (List.length ds) + Nat.fromDigits ds :=
  match ds with
    | [] => algebra
    | [d, ..ds] => algebra [Nat.fromDigitsFrom (a * 10 + d) ds, Nat.fromDigitsFrom d ds]

--| The first digit counts 10^n, for the n digits after it.
theorem Nat.fromDigitsCons ∀ (d: Nat) (ds: List Nat):
    Nat.fromDigits [d, ..ds] = d * Nat.pow 10 (List.length ds) + Nat.fromDigits ds :=
  Nat.fromDigitsFrom d ds

--| One step of `Nat.digitsAcc`, for a number with one digit and for one with more.
theorem Nat.digitsAccSmall ∀ (n: Nat) (acc: List Nat) (h: n ≤ 9): Nat.digitsAcc n acc = [n, ..acc] :=
  rewrite Nat.digitsAcc.unfold n acc, h

theorem Nat.digitsAccBig ∀ (n: Nat) (acc: List Nat)
    (h: 9 < n):
    Nat.digitsAcc n acc = Nat.digitsAcc (n / 10) [n % 10, ..acc] :=
  rewrite Nat.digitsAcc.unfold n acc, h.leqFalse

theorem Nat.digitsAccNonEmpty ∀ (n: Nat) (acc: List Nat): 1 ≤ List.length (Nat.digitsAcc n acc)
    decreasing n
:=
  match e: Nat.leq n 9 with
    | True => rewrite Nat.digitsAccSmall n acc e
    | False => rewrite Nat.digitsAccBig n acc e.read then Nat.digitsAccNonEmpty (n / 10) [n % 10, ..acc]

theorem Nat.digitsAccNotNil ∀ (n: Nat) (acc: List Nat): Nat.digitsAcc n acc ≠ [] := nil =>
  let same := Nat.digitsAccNonEmpty n acc
  let empty := rewrite nil at same then same
  arithmetic

--| Decimal digits, most significant first: `(Nat.digits 1205).toList` is `[1, 2, 0, 5]`
--| and `(Nat.digits 0).toList` is `[0]`. There is always a digit, so the list is a
--| `NonEmptyList` ([`Nat.digitsToList`] says it is `Nat.digitsAcc n []`).
--| `Nat.fromDigits` undoes it ([`Nat.fromDigitsDigits`]), and each is a digit ([`Nat.digitsDigits`]).
def Nat.digits (n: Nat): NonEmptyList Nat := List.toNonEmpty (Nat.digitsAcc n []) [nonEmpty := Nat.digitsAccNotNil n []]

theorem Nat.digitsToList ∀ (n: Nat): (Nat.digits n).toList = Nat.digitsAcc n [] :=
  List.toNonEmptyToList (Nat.digitsAcc n []) [nonEmpty := Nat.digitsAccNotNil n []]

--| How many decimal digits `n` has: 1 from 0 to 9, 2 from 10 to 99, and so on. It is
--| `(Nat.digits n).length` ([`Nat.digitCountLength`]); written through `Nat.digitsAcc`
--| so that it stays a plain number in proofs, not the `Succ` that the length of a
--| `NonEmptyList` computes to.
def Nat.digitCount (n: Nat): Nat := List.length (Nat.digitsAcc n [])

theorem Nat.digitCountLength ∀ (n: Nat): Nat.digitCount n = List.length (Nat.digits n).toList :=
  Eq.flipped (Eq.cong List.length (Nat.digitsToList n))

--| A fact about `Nat.digitsAcc n []` is one about `(Nat.digits n).toList`. (`rewrite` can't
--| do it: it sees `toList` computed.)
theorem Nat.digitsAs ∀ (n: Nat) (motive: List Nat → Prop) (fact: motive (Nat.digitsAcc n [])):
    motive (Nat.digits n).toList :=
  Eq.subst motive (Nat.digitsToList n).flipped fact

--| `n` has few enough digits: `n < 10 ^ (number of digits)`.
theorem Nat.digitsAccBound ∀ (n: Nat) (acc: List Nat):
    Succ n * Nat.pow 10 (List.length acc) ≤ Nat.pow 10 (List.length (Nat.digitsAcc n acc))
    decreasing n
:=
  match e: Nat.leq n 9 with
    | True =>
      rewrite Nat.digitsAccSmall n acc e then
        Nat.leCongRight
          (Succ n * Nat.pow 10 (List.length acc))
          (10 * Nat.pow 10 (List.length acc))
          (Nat.pow 10 (List.length acc) * 10)
          algebra
          (Nat.leMulRight (Succ n) 10 (Nat.pow 10 (List.length acc)) e)
    | False =>
      rewrite Nat.digitsAccBig n acc e.read then
        Nat.leTrans
          (Succ n * Nat.pow 10 (List.length acc))
          ((Succ (n / 10) * 10) * Nat.pow 10 (List.length acc))
          (Nat.pow 10 (List.length (Nat.digitsAcc (n / 10) [n % 10, ..acc])))
          (Nat.leMulRight
            (Succ n)
            (Succ (n / 10) * 10)
            (Nat.pow 10 (List.length acc))
            (Nat.divFuelBound n n 10 (Nat.succNotZero 9) (Nat.leRefl n)))
          (Nat.leCongLeft
            (Succ (n / 10) * (Nat.pow 10 (List.length acc) * 10))
            ((Succ (n / 10) * 10) * Nat.pow 10 (List.length acc))
            (Nat.pow 10 (List.length (Nat.digitsAcc (n / 10) [n % 10, ..acc])))
            algebra
            (Nat.digitsAccBound (n / 10) [n % 10, ..acc]))

theorem Nat.ltPowTenDigits ∀ (hi: Nat): hi < Nat.pow 10 (Nat.digitCount hi) :=
  Nat.leCongLeft (Succ hi * 1) (Succ hi) (Nat.pow 10 (Nat.digitCount hi)) algebra (Nat.digitsAccBound hi [])

--| Every element is a decimal digit.
def Nat.Digits: (digits: List Nat) → Prop
  | [] => Unit
  | [digit, ..digits] => (digit < 10) ∧ (Nat.Digits digits)

theorem Or.andWith ∀ [p q r: Prop] (hr: r) (h: p ∨ q): p ∨ (q ∧ r) := match h with
  | Inl a => Inl a
  | Inr b => Inr (Both b hr)

--| [`Nat.fromDigitsCons`], with the power written for another list of the
--| same length.
theorem Nat.fromDigitsConsLen ∀ (d: Nat) (s r: List Nat)
    (hl: List.length s = List.length r):
    Nat.fromDigits [d, ..s] = d * Nat.pow 10 (List.length r) + Nat.fromDigits s :=
  Eq.trans (Nat.fromDigitsCons d s) (Eq.cong (n => d * Nat.pow 10 n + Nat.fromDigits s) hl)

--| n digits make a number below 10^n.
theorem Nat.fromDigitsBound ∀ (s: List Nat) (h: Nat.Digits s): Nat.fromDigits s < Nat.pow 10 (List.length s) :=
  match s, h with
    | [], h => byComputing
    | [d, ..s], Both hd hs =>
      Nat.ltCongLeft
        (d * Nat.pow 10 (List.length s) + Nat.fromDigits s)
        (Nat.fromDigits [d, ..s])
        (Nat.pow 10 (List.length s) * 10)
        (Nat.fromDigitsCons d s).flipped
        (Nat.leTrans
          (Succ (d * Nat.pow 10 (List.length s) + Nat.fromDigits s))
          (d * Nat.pow 10 (List.length s) + Nat.pow 10 (List.length s))
          (Nat.pow 10 (List.length s) * 10)
          (Nat.ltAddCong
            (d * Nat.pow 10 (List.length s))
            (Nat.fromDigits s)
            (Nat.pow 10 (List.length s))
            (Nat.fromDigitsBound s hs))
          (Nat.leCongRight
            (d * Nat.pow 10 (List.length s) + Nat.pow 10 (List.length s))
            (10 * Nat.pow 10 (List.length s))
            (Nat.pow 10 (List.length s) * 10)
            algebra
            (Nat.nextMultipleLe d 10 (Nat.pow 10 (List.length s)) hd)))

--| Equal-length numbers: a smaller first digit gives a smaller number.
theorem Nat.fromDigitsHeadLess ∀ (y t: Nat) (s r: List Nat)
    (hl: List.length s = List.length r)
    (hd: Nat.Digits s)
    (h: y < t):
    Nat.fromDigits [y, ..s] ≤ Nat.fromDigits [t, ..r] :=
  Nat.leCongLeft
    (y * Nat.pow 10 (List.length r) + Nat.fromDigits s)
    (Nat.fromDigits [y, ..s])
    (Nat.fromDigits [t, ..r])
    (Nat.fromDigitsConsLen y s r hl).flipped
    (Nat.leCongRight
      (y * Nat.pow 10 (List.length r) + Nat.fromDigits s)
      (t * Nat.pow 10 (List.length r) + Nat.fromDigits r)
      (Nat.fromDigits [t, ..r])
      (Nat.fromDigitsCons t r).flipped
      (Nat.headLessArith y t
        (Nat.pow 10 (List.length r))
        (Nat.fromDigits s)
        (Nat.fromDigits r)
        (Nat.ltCongRight
          (Nat.fromDigits s)
          (Nat.pow 10 (List.length s))
          (Nat.pow 10 (List.length r))
          (Eq.cong (n => Nat.pow 10 n) hl)
          (Nat.fromDigitsBound s hd))
        h))

--| Equal-length numbers with the same first digit: the rest decides.
theorem Nat.fromDigitsConsLe ∀ (c: Nat) (s r: List Nat)
    (hl: List.length s = List.length r)
    (h: Nat.fromDigits s ≤ Nat.fromDigits r):
    Nat.fromDigits [c, ..s] ≤ Nat.fromDigits [c, ..r] :=
  Nat.leCongLeft
    (c * Nat.pow 10 (List.length r) + Nat.fromDigits s)
    (Nat.fromDigits [c, ..s])
    (Nat.fromDigits [c, ..r])
    (Nat.fromDigitsConsLen c s r hl).flipped
    (Nat.leCongRight
      (c * Nat.pow 10 (List.length r) + Nat.fromDigits s)
      (c * Nat.pow 10 (List.length r) + Nat.fromDigits r)
      (Nat.fromDigits [c, ..r])
      (Nat.fromDigitsCons c r).flipped
      (Nat.leAddCong (c * Nat.pow 10 (List.length r)) (Nat.fromDigits s) (Nat.fromDigits r) h))

-- `Nat.digits` and `Nat.fromDigits` undo each other; the digits are digits,
-- the first is not 0 (for n >= 1), and there are k of them for 10^(k-1) <=
-- n < 10^k; digits shifted left by more digits are the digit lists appended
-- (`Nat.digitsShift`).

--| The digits of `n` in front of `acc` are its digits, then `acc`.
-- Each is a proof by the same measure as `Nat.digitsAcc`, and the accumulator
-- is just appended.
theorem Nat.digitsAccAppend ∀ (n: Nat) (acc: List Nat): Nat.digitsAcc n acc = List.append (Nat.digitsAcc n []) acc
    decreasing n
:=
  match e: Nat.leq n 9 with
    | True =>
      Eq.trans (Nat.digitsAccSmall n acc e) (Eq.flipped (Eq.cong (l => List.append l acc) (Nat.digitsAccSmall n [] e)))
    | False =>
      calc n.digitsAcc acc
        _ = (n / 10).digitsAcc [n % 10, ..acc] := Nat.digitsAccBig n acc e.read
        _ = (n / 10).digitsAcc [] ++ [n % 10, ..acc] := Nat.digitsAccAppend (n / 10) [n % 10, ..acc]
        _ = n.digitsAcc [] ++ acc :=
          Eq.flipped
            (Eq.trans
              (Eq.cong
                (l => List.append l acc)
                (Eq.trans (Nat.digitsAccBig n [] e.read) (Nat.digitsAccAppend (n / 10) [n % 10])))
              (List.appendAssoc (Nat.digitsAcc (n / 10) []) [n % 10] acc))

theorem Nat.digitsAccDigits ∀ (n: Nat) (acc: List Nat) (ha: Nat.Digits acc): Nat.Digits (Nat.digitsAcc n acc)
    decreasing n
:=
  match e: Nat.leq n 9 with
    | True => rewrite Nat.digitsAccSmall n acc e then Both e ha
    | False =>
      rewrite Nat.digitsAccBig n acc e.read then Nat.digitsAccDigits (n / 10) [n % 10, ..acc] (Both (Nat.modLt n 10) ha)

theorem Nat.digitsDigits ∀ (n: Nat): Nat.Digits (Nat.digits n).toList :=
  Nat.digitsAs n (l => Nat.Digits l) (Nat.digitsAccDigits n [] Trivial)

--| a * (10^k * 10) + (b * 10^k + r) = (a * 10 + b) * 10^k + r
theorem Nat.shiftDigitArith ∀ (a b p r: Nat): a * (p * 10) + (b * p + r) = (a * 10 + b) * p + r := algebra

theorem Nat.fromDigitsAcc ∀ (n: Nat) (acc: List Nat):
    Nat.fromDigits (Nat.digitsAcc n acc) = n * Nat.pow 10 (List.length acc) + Nat.fromDigits acc
    decreasing n
:=
  match e: Nat.leq n 9 with
    | True => Eq.trans (Eq.cong Nat.fromDigits (Nat.digitsAccSmall n acc e)) (Nat.fromDigitsCons n acc)
    | False =>
      calc Nat.fromDigits (n.digitsAcc acc)
        _ = Nat.fromDigits ((n / 10).digitsAcc [n % 10, ..acc]) :=
          Eq.cong Nat.fromDigits (Nat.digitsAccBig n acc e.read)
        _ = n / 10 * (Nat.pow 10 (List.length acc) * 10) + Nat.fromDigits [n % 10, ..acc] :=
          Nat.fromDigitsAcc (n / 10) [n % 10, ..acc]
        _ = n / 10 * (Nat.pow 10 (List.length acc) * 10)
            + (n % 10 * Nat.pow 10 (List.length acc) + Nat.fromDigits acc) :=
          Eq.cong (t => (n / 10) * Nat.pow 10 (Succ (List.length acc)) + t) (Nat.fromDigitsCons (n % 10) acc)
        _ = (n / 10 * 10 + (n % 10)) * Nat.pow 10 (List.length acc) + Nat.fromDigits acc :=
          Nat.shiftDigitArith (n / 10) (n % 10) (Nat.pow 10 (List.length acc)) (Nat.fromDigits acc)
        _ = n * Nat.pow 10 (List.length acc) + Nat.fromDigits acc :=
          Eq.cong (t => t * Nat.pow 10 (List.length acc) + Nat.fromDigits acc) (Nat.divModEq n 10).flipped

theorem Nat.fromDigitsDigitsAcc ∀ (n: Nat): Nat.fromDigits (Nat.digitsAcc n []) = n :=
  rewrite Nat.fromDigitsAcc n [] then algebra

theorem Nat.fromDigitsDigits ∀ (n: Nat): Nat.fromDigits (Nat.digits n).toList = n :=
  Nat.digitsAs n (l => Nat.fromDigits l = n) (Nat.fromDigitsDigitsAcc n)

theorem Nat.digitsAccHead ∀ (n: Nat) (acc: List Nat) (hn: 1 ≤ n): 1 ≤ List.headOr (Nat.digitsAcc n acc) 0
    decreasing n
:=
  match e: Nat.leq n 9 with
    | True => rewrite Nat.digitsAccSmall n acc e then hn
    | False =>
      rewrite Nat.digitsAccBig n acc e.read then
        Nat.digitsAccHead (n / 10) [n % 10, ..acc] (Nat.leDivOfMulLe 1 n 10 e.read)

theorem Nat.digitsHead ∀ (n: Nat) (hn: 1 ≤ n): 1 ≤ List.headOr (Nat.digits n).toList 0 :=
  Nat.digitsAs n (l => 1 ≤ List.headOr l 0) (Nat.digitsAccHead n [] hn)

theorem Nat.digitsNonEmpty ∀ (n: Nat): 1 ≤ Nat.digitCount n := Nat.digitsAccNonEmpty n []

--| Every number has at least one digit.
theorem Nat.digitCountPos ∀ (n: Nat): 0 < Nat.digitCount n := Nat.digitsNonEmpty n

theorem Nat.digitCountExample: Nat.digitCount 1205 = 4 := byComputing

theorem Nat.digitsSnoc ∀ (a d: Nat)
    (ha: 1 ≤ a)
    (hd: d < 10):
    (Nat.digits (a * 10 + d)).toList = List.append (Nat.digits a).toList [d] :=
  calc (a * 10 + d).digits.toList
    _ = (a * 10 + d).digitsAcc [] := Nat.digitsToList (a * 10 + d)
    _ = ((a * 10 + d) / 10).digitsAcc [(a * 10 + d) % 10] :=
      Nat.digitsAccBig
        (a * 10 + d)
        []
        (Nat.leTrans 10 (a * 10) (a * 10 + d) (Nat.leMulRight 1 a 10 ha) (Nat.leAddRight (a * 10) d))
    _ = a.digitsAcc [(a * 10 + d) % 10] :=
      (Eq.cong
        (t => Nat.digitsAcc t [(a * 10 + d) % 10])
        (calc (a * 10 + d) / 10
          _ = (d + (a * 10)) / 10 := Eq.cong (t => t / 10) (algebra: a * 10 + d = d + a * 10)
          _ = d / 10 + a := Nat.divAddMul d a 10
          _ = a := Eq.cong (t => t + a) (Nat.divSmall d 10 hd)))
    _ = a.digitsAcc [d] :=
      (Eq.cong
        (t => Nat.digitsAcc a [t])
        (calc (a * 10 + d) % 10
          _ = (d + (a * 10)) % 10 := Eq.cong (t => t % 10) (algebra: a * 10 + d = d + a * 10)
          _ = d % 10 := Nat.modAddMul d a 10
          _ = d := Nat.modSmall d 10 hd))
    _ = a.digitsAcc [] ++ [d] := Nat.digitsAccAppend a [d]
    _ = a.digits.toList ++ [d] := Eq.flipped (Eq.cong (l => List.append l [d]) (Nat.digitsToList a))

theorem Nat.digitsShift ∀ (ds: List Nat) (a: Nat)
    (ha: 1 ≤ a)
    (h: Nat.Digits ds):
    (Nat.digits (a * Nat.pow 10 (List.length ds) + Nat.fromDigits ds)).toList = List.append (Nat.digits a).toList ds :=
  match ds, h with
    | [], hd =>
      Eq.trans
        (Eq.cong (n => (Nat.digits n).toList) (algebra: a * 1 + 0 = a))
        (Eq.flipped (List.appendNil (Nat.digits a).toList))
    | [d, ..ds], Both hd hds =>
      calc (a * (Nat.pow 10 (List.length ds) * 10) + Nat.fromDigits [d, ..ds]).digits.toList
        _ = ((a * 10 + d) * Nat.pow 10 (List.length ds) + Nat.fromDigits ds).digits.toList :=
          Eq.cong
            (n => (Nat.digits n).toList)
            (Eq.trans
              (Eq.cong (t => a * (Nat.pow 10 (List.length ds) * 10) + t) (Nat.fromDigitsCons d ds))
              (Nat.shiftDigitArith a d (Nat.pow 10 (List.length ds)) (Nat.fromDigits ds)))
        _ = (a * 10 + d).digits.toList ++ ds :=
          Nat.digitsShift ds
            (a * 10 + d)
            (Nat.leTrans 1 a
              (a * 10 + d)
              ha
              (Nat.leTrans a (a * 10) (a * 10 + d) (Nat.leMulPos a 10 byComputing) (Nat.leAddRight (a * 10) d)))
            hds
        _ = (a.digits.toList ++ [d]) ++ ds := Eq.cong (l => List.append l ds) (Nat.digitsSnoc a d ha hd)
        _ = a.digits.toList ++ [d, ..ds] := List.appendAssoc (Nat.digits a).toList [d] ds

theorem Nat.fromDigitsAppend ∀ (xs ys: List Nat):
    Nat.fromDigits (List.append xs ys) = Nat.fromDigits xs * Nat.pow 10 (List.length ys) + Nat.fromDigits ys :=
  Eq.trans (List.foldLeftAppend xs 0 ys (acc d => acc * 10 + d)) (Nat.fromDigitsFrom (Nat.fromDigits xs) ys)

theorem Nat.digitsTake ∀ (k: Nat) (xs: List Nat) (h: Nat.Digits xs): Nat.Digits (List.take xs k) := match k, xs, h with
  | Zero, xs, h => Trivial
  | Succ k, [], h => Trivial
  | Succ k, [x, ..xs], Both hx hs => Both hx (Nat.digitsTake k xs hs)

theorem Nat.digitsDrop ∀ (k: Nat) (xs: List Nat) (h: Nat.Digits xs): Nat.Digits (List.drop xs k) := match k, xs, h with
  | Zero, xs, h => h
  | Succ k, [], h => Trivial
  | Succ k, [x, ..xs], Both hx hs => Nat.digitsDrop k xs hs

theorem Nat.fromDigitsHeadBound ∀ (l: List Nat)
    (h: 1 ≤ List.headOr l 0):
    Nat.pow 10 (List.length l - 1) ≤ Nat.fromDigits l :=
  match l with
    | [d, ..s] =>
      Nat.leCongRight
        (Nat.pow 10 (List.length s))
        (d * Nat.pow 10 (List.length s) + Nat.fromDigits s)
        (Nat.fromDigits [d, ..s])
        (Nat.fromDigitsCons d s).flipped
        (Nat.leTrans
          (Nat.pow 10 (List.length s))
          (d * Nat.pow 10 (List.length s))
          (d * Nat.pow 10 (List.length s) + Nat.fromDigits s)
          (Nat.leCongLeft
            (1 * Nat.pow 10 (List.length s))
            (Nat.pow 10 (List.length s))
            (d * Nat.pow 10 (List.length s))
            algebra
            (Nat.leMulRight 1 d (Nat.pow 10 (List.length s)) h))
          (Nat.leAddRight (d * Nat.pow 10 (List.length s)) (Nat.fromDigits s)))

theorem Nat.powTenLt ∀ (a c x: Nat) (h1: Nat.pow 10 a ≤ x) (h2: x < Nat.pow 10 c): a < c :=
  Bool.inspect (Nat.leq (Succ a) c) (u => u = True) (t => byComputing) (f =>
    Void.impossible
      (Nat.lessIrrefl x
        (Nat.leTrans
          (Succ x)
          (Nat.pow 10 c)
          x
          h2
          (Nat.leTrans (Nat.pow 10 c) (Nat.pow 10 a) x (Nat.powMono 9 c a f.read) h1))))

theorem Nat.digitsLength ∀ (j b: Nat) (h1: Nat.pow 10 j ≤ b) (h2: b < Nat.pow 10 (Succ j)): Nat.digitCount b = Succ j :=
  Nat.leAntisym
    (Nat.digitCount b)
    (Succ j)
    (Nat.predLeSucc
      (Nat.digitCount b)
      j
      (Nat.powTenLt
        (Nat.digitCount b - 1)
        (Succ j)
        b
        (Nat.leCongRight
          (Nat.pow 10 (Nat.digitCount b - 1))
          (Nat.fromDigits (Nat.digitsAcc b []))
          b
          (Nat.fromDigitsDigitsAcc b)
          (Nat.fromDigitsHeadBound
            (Nat.digitsAcc b [])
            (Nat.digitsAccHead b [] (Nat.leTrans 1 (Nat.pow 10 j) b (Nat.powSuccPos 9 j) h1))))
        h2))
    (Nat.powTenLt j (Nat.digitCount b) b h1 (Nat.ltPowTenDigits b))

--| A number below 10^m (m >= 1) has at most m digits.
theorem Nat.digitsLengthLe ∀ (x m: Nat) (hm: 1 ≤ m) (h: x < Nat.pow 10 m): Nat.digitCount x ≤ m := match x, m with
  | Zero, Succ j => byComputing
  | Succ y, Succ j =>
    Nat.predLeSucc
      (Nat.digitCount (Succ y))
      j
      (Nat.powTenLt
        (Nat.digitCount (Succ y) - 1)
        (Succ j)
        (Succ y)
        (Nat.leCongRight
          (Nat.pow 10 (Nat.digitCount (Succ y) - 1))
          (Nat.fromDigits (Nat.digitsAcc (Succ y) []))
          (Succ y)
          (Nat.fromDigitsDigitsAcc (Succ y))
          (Nat.fromDigitsHeadBound (Nat.digitsAcc (Succ y) []) (Nat.digitsAccHead (Succ y) [] byComputing)))
        h)

--| A bigger number has at least as many digits.
theorem Nat.digitsLengthMono ∀ (x y: Nat) (h: x ≤ y): Nat.digitCount x ≤ Nat.digitCount y :=
  Nat.digitsLengthLe x
    (Nat.digitCount y)
    (Nat.digitsNonEmpty y)
    (Nat.leTrans (Succ x) (Succ y) (Nat.pow 10 (Nat.digitCount y)) h (Nat.ltPowTenDigits y))

theorem Nat.digitsLengthMonoExample: Nat.digitCount 99 ≤ Nat.digitCount 100 := Nat.digitsLengthMono 99 100 byComputing

--| The option is nothing, or a decimal digit, below 10: what `Char.digitValue`
--| gives (so `Char.toDigit` loses nothing).
def Option.IsDigit: (digit: Option Nat) → Prop
  | None => Unit
  | Some n => n < 10

theorem Char.digitValueDigit ∀ (c: Char): Option.IsDigit (Char.digitValue c) :=
  Bool.inspect
    (Nat.leq 48 (Char.toNat c))
    (b =>
      Option.IsDigit
        (Bool.ifThenElse b
          (u => Bool.ifThenElse (Nat.leq (Char.toNat c) 57) (u => Some (Char.toNat c - 48)) (u => None))
          (u => None)))
    (e1 =>
      Bool.inspect
        (Nat.leq (Char.toNat c) 57)
        (b => Option.IsDigit (Bool.ifThenElse b (u => Some (Char.toNat c - 48)) (u => None)))
        (e2 => Nat.subLtAdd (Char.toNat c) 48 10 e1 e2)
        (e2 => Trivial))
    (e1 => Trivial)

theorem Nat.digitsZero: (Nat.digits 0).toList = [0] := byComputing

theorem Nat.digitsExample: (Nat.digits 1205).toList = [1, 2, 0, 5] := byComputing

theorem Nat.fromDigitsExample: Nat.fromDigits [1, 2, 0, 5] = 1205 := byComputing

theorem Nat.digitsSeven: (Nat.digits 7).toList = [7] := byComputing

theorem Nat.digitsTen: (Nat.digits 10).toList = [1, 0] := byComputing

theorem Nat.fromDigitsNil: Nat.fromDigits [] = 0 := byComputing

theorem Nat.digitsRoundTrip: Nat.fromDigits (Nat.digits 9876543210).toList = 9876543210 := byComputing

--| Digit characters read back as their digits.
theorem Char.digitValueChar ∀ (d: Nat) (h: d ≤ 9): Char.digitValue (Nat.digitChar d) = Some d := match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
  | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

theorem Char.digitsOntoValues ∀ (f n: Nat) (acc: List Char)
    (h: n < f):
    List.filterMap (Nat.digitsOnto f n acc) Char.digitValue = Nat.digitsAcc n (List.filterMap acc Char.digitValue) :=
  match f with
    | Succ f =>
      match e: Nat.leq n 9 with
        | True => rewrite Nat.digitsAccSmall n (List.filterMap acc Char.digitValue) e, Char.digitValueChar n e
        | False =>
          rewrite Nat.digitsAccBig n (List.filterMap acc Char.digitValue) e.read then
            calc List.filterMap (Nat.digitsOnto f (n / 10) [Nat.digitChar (n % 10), ..acc]) Char.digitValue
              _ = Nat.digitsAcc (n / 10) (List.filterMap [Nat.digitChar (n % 10), ..acc] Char.digitValue) :=
                Char.digitsOntoValues f
                  (n / 10)
                  [Nat.digitChar (n % 10), ..acc]
                  (Nat.leTrans (Succ (n / 10)) n f (Nat.divTenLess n e.read) h)
              _ = Nat.digitsAcc (n / 10) [n % 10, ..List.filterMap acc Char.digitValue] :=
                rewrite Char.digitValueChar (n % 10) (Nat.modLt n 10)

--| A number written in decimal reads back as its digits.
theorem Char.toTextDigits ∀ (n: Nat):
    List.filterMap (Text.toList (Nat.toText n)) Char.digitValue = (Nat.digits n).toList :=
  Nat.digitsAs n
    (l => List.filterMap (Text.toList (Nat.toText n)) Char.digitValue = l)
    (Char.digitsOntoValues (Succ n) n [] (Nat.leRefl n))

--| `Nat.toText` writes the digits' characters: `Nat.digitsOnto` is
--| `Nat.digitsAcc` with each digit turned into its character.
theorem Char.digitsOntoMap ∀ (f n: Nat) (acc: List Nat)
    (h: n < f):
    Nat.digitsOnto f n (List.map acc Nat.digitChar) = List.map (Nat.digitsAcc n acc) Nat.digitChar :=
  match f with
    | Succ f =>
      match e: Nat.leq n 9 with
        | True => rewrite Nat.digitsAccSmall n acc e
        | False =>
          rewrite Nat.digitsAccBig n acc e.read then
            Char.digitsOntoMap f (n / 10) [n % 10, ..acc] (Nat.leTrans (Succ (n / 10)) n f (Nat.divTenLess n e.read) h)

theorem Char.toTextMap ∀ (n: Nat): Text.toList (Nat.toText n) = List.map (Nat.digits n).toList Nat.digitChar :=
  Nat.digitsAs n
    (l => Text.toList (Nat.toText n) = List.map l Nat.digitChar)
    (Char.digitsOntoMap (Succ n) n [] (Nat.leRefl n))

--| Reading digit characters: each digit shifts the accumulator left, so
--| `acc` ends up shifted past every digit.
theorem Text.readDigitsMap ∀ (acc: Nat) (ds: List Nat)
    (h: Nat.Digits ds):
    Text.readDigits acc (List.map ds Nat.digitChar) = Some (acc * Nat.pow 10 (List.length ds) + Nat.fromDigits ds) :=
  match ds, h with
    | [], h => Eq.cong Some (Nat.fromDigitsFrom acc [])
    | [d, ..ds], Both hd hs =>
      calc Text.readDigits acc (List.map [d, ..ds] Nat.digitChar)
        -- the first character is the digit `d`
        _ = Text.readDigits (acc * 10 + d) (List.map ds Nat.digitChar) := rewrite Char.digitValueChar d hd
        _ = Some ((acc * 10 + d) * Nat.pow 10 (List.length ds) + Nat.fromDigits ds) :=
          Text.readDigitsMap (acc * 10 + d) ds hs
        -- the same fold, started from `acc`
        _ = Some (acc * Nat.pow 10 (List.length [d, ..ds]) + Nat.fromDigits [d, ..ds]) :=
          Eq.cong Some (Eq.trans (Eq.flipped (Nat.fromDigitsFrom (acc * 10 + d) ds)) (Nat.fromDigitsFrom acc [d, ..ds]))

--| A non-empty list of digits, written out, reads back as its number.
theorem Text.toNatMap ∀ (ds: List Nat)
    (hl: 1 ≤ List.length ds)
    (h: Nat.Digits ds):
    Text.toNat (MkText (List.map ds Nat.digitChar)) = Some (Nat.fromDigits ds) :=
  match ds with
    | [d, ..ds] =>
      calc Text.toNat (MkText (List.map [d, ..ds] Nat.digitChar))
        _ = Text.readDigits 0 (List.map [d, ..ds] Nat.digitChar) := byComputing
        _ = Some (0 * Nat.pow 10 (List.length [d, ..ds]) + Nat.fromDigits [d, ..ds]) := Text.readDigitsMap 0 [d, ..ds] h
        _ = Some (Nat.fromDigits [d, ..ds]) := byComputing

--| Writing a number in decimal and reading it back gives the number (`0` too:
--| it is written "0").
theorem Text.toNatToText ∀ (n: Nat): Text.toNat (Nat.toText n) = Some n := calc Text.toNat (Nat.toText n)
  _ = Text.toNat (MkText (List.map (Nat.digits n).toList Nat.digitChar)) :=
    Eq.cong (l => Text.toNat (MkText l)) (Char.toTextMap n)
  _ = Some (Nat.fromDigits (Nat.digits n).toList) :=
    Text.toNatMap (Nat.digits n).toList byComputing (Nat.digitsDigits n)
  _ = Some n := Eq.cong Some (Nat.fromDigitsDigits n)

--| A number's text has as many characters as the number has digits.
theorem Nat.toTextLength ∀ (n: Nat): (Nat.toText n).length = Nat.digitCount n := calc (Nat.toText n).length
  _ = (List.map (Nat.digits n).toList Nat.digitChar).length := Eq.cong List.length (Char.toTextMap n)
  _ = (Nat.digits n).length := List.lengthMap (Nat.digits n).toList Nat.digitChar
  _ = Nat.digitCount n := (Nat.digitCountLength n).flipped

--| A digit's character is not the minus sign.
theorem Nat.digitCharNotMinus ∀ (d: Nat) (h: d ≤ 9): Nat.equal (Nat.digitChar d).toNat 45 = False := match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
  | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| A text that starts with a digit and reads as a `Nat` reads as that `Int`.
theorem Text.toIntOfDigit ∀ (text: Text) (n d: Nat) (rest: List Char)
    (digit: d ≤ 9)
    (starts: text.toList = [Nat.digitChar d, ..rest])
    (reads: text.toNat = Some n):
    text.toInt = Some (OfNat n) :=
  match text with
    | MkText chars =>
      let readsDigits: (MkText [Nat.digitChar d, ..rest]).toNat = Some n := rewrite <- starts then reads
      rewrite starts, Nat.digitCharNotMinus d digit, readsDigits

--| A text that spells one or more digits and reads as a `Nat` reads as that `Int`.
theorem Text.toIntOfDigits ∀ (text: Text) (n: Nat) (digits: List Nat)
    (nonEmpty: 1 ≤ digits.length)
    (all: Nat.Digits digits)
    (spelt: text.toList = digits.map Nat.digitChar)
    (reads: text.toNat = Some n):
    text.toInt = Some (OfNat n) :=
  match digits, all with
    | [d, ..more], Both small _ => Text.toIntOfDigit text n d (more.map Nat.digitChar) (arithmetic) spelt reads

--| Writing an integer in decimal and reading it back gives the integer.
theorem Text.toIntToText ∀ (x: Int): Text.toInt (Int.toText x) = Some x := match x with
  | NegSucc n => rewrite Text.fromToList (Nat.toText (Succ n)), Text.toNatToText (Succ n)
  | OfNat n =>
    Text.toIntOfDigits
      (Nat.toText n)
      n
      (Nat.digits n).toList
      (rewrite <- Nat.digitCountLength n then Nat.digitsNonEmpty n)
      (Nat.digitsDigits n)
      (Char.toTextMap n)
      (Text.toNatToText n)

-- A number's digits split at a place: the digits of the quotient by a power
-- of ten, then the low digits.

--| The last `count` digits of `n`, the most significant first, with zeros
--| in front where `n` has fewer: `Nat.lowDigits 3 1205` is `[2, 0, 5]` and
--| `Nat.lowDigits 3 7` is `[0, 0, 7]`. They are the digits of
--| `n % 10 ^ count`, padded with zeros to `count` ([`Nat.lowDigitsMod`],
--| [`Nat.lowDigitsOfSmall`]).
def Nat.lowDigits: (count: Nat) → (n: Nat) → List Nat
  | Zero, _ => []
  | Succ count, n => Nat.lowDigits count (n / 10) ++ [n % 10]

--| There are `count` low digits, whatever the number.
theorem Nat.lengthLowDigits ∀ (count n: Nat): (Nat.lowDigits count n).length = count := match count with
  | Zero => byComputing
  | Succ count =>
    arithmetic [List.lengthAppend (Nat.lowDigits count (n / 10)) [n % 10], Nat.lengthLowDigits count (n / 10)]

--| The quotient by `10 ^ (k + 1)` is the quotient by `10 ^ k` of a tenth.
theorem Nat.divPowTenSucc ∀ (n k: Nat): n / Nat.pow 10 (Succ k) = n / 10 / Nat.pow 10 k :=
  let power := Nat.pow 10 k
  let positive := Nat.nonzeroOfPos power (Nat.powSuccPos 9 k)
  Nat.divUnique n
    (Nat.pow 10 (Succ k))
    (n / 10 / power)
    (n / 10 % power * 10 + n % 10)
    (arithmetic [Nat.modLess (n / 10) power positive, Nat.modLess n 10 (Nat.succNotZero 9)])
    (calc n
      _ = n / 10 * 10 + (n % 10) := Nat.divModEq n 10
      _ = (n / 10 / Nat.pow 10 k * Nat.pow 10 k + (n / 10 % Nat.pow 10 k)) * 10 + (n % 10) :=
        Eq.cong (tenth => tenth * 10 + n % 10) (Nat.divModEq (n / 10) power)
      _ = n / 10 / Nat.pow 10 k * (Nat.pow 10 k * 10) + (n / 10 % Nat.pow 10 k * 10 + (n % 10)) := algebra)

--| The remainder by `10 ^ (k + 1)`: the remainder of a tenth by `10 ^ k`,
--| times ten, and the last digit.
theorem Nat.modPowTenSucc ∀ (n k: Nat): n % Nat.pow 10 (Succ k) = n / 10 % Nat.pow 10 k * 10 + n % 10 :=
  let power := Nat.pow 10 k
  let positive := Nat.nonzeroOfPos power (Nat.powSuccPos 9 k)
  Nat.modUnique n
    (Nat.pow 10 (Succ k))
    (n / 10 / power)
    (n / 10 % power * 10 + n % 10)
    (arithmetic [Nat.modLess (n / 10) power positive, Nat.modLess n 10 (Nat.succNotZero 9)])
    (calc n
      _ = n / 10 * 10 + (n % 10) := Nat.divModEq n 10
      _ = (n / 10 / Nat.pow 10 k * Nat.pow 10 k + (n / 10 % Nat.pow 10 k)) * 10 + (n % 10) :=
        Eq.cong (tenth => tenth * 10 + n % 10) (Nat.divModEq (n / 10) power)
      _ = n / 10 / Nat.pow 10 k * (Nat.pow 10 k * 10) + (n / 10 % Nat.pow 10 k * 10 + (n % 10)) := algebra)

--| A number over 9 has one more digit than its tenth.
theorem Nat.digitCountBig ∀ (n: Nat) (big: 9 < n): Nat.digitCount n = Succ (Nat.digitCount (n / 10)) :=
  calc Nat.digitCount n
    _ = (Nat.digitsAcc (n / 10) [n % 10]).length := Eq.cong List.length (Nat.digitsAccBig n [] big)
    _ = (List.append (Nat.digitsAcc (n / 10) []) [n % 10]).length :=
      Eq.cong List.length (Nat.digitsAccAppend (n / 10) [n % 10])
    _ = Succ (Nat.digitCount (n / 10)) := arithmetic [List.lengthAppend (Nat.digitsAcc (n / 10) []) [n % 10]]

--| A number's digits, split `places` from the end: the digits of its
--| quotient by `10 ^ places`, then its low digits ([`Nat.lowDigits`]). It
--| needs more digits than `places`: 7 split two from the end would be the
--| digits of 0, `[0]`, and then `[0, 7]`. By induction on `places`: a number
--| with over one digit is its tenth's digits and its last
--| ([`Nat.digitsAccBig`]), and the tenth splits one place sooner.
theorem Nat.digitsSplit ∀ (places n: Nat)
    (within: places < Nat.digitCount n):
    Nat.digitsAcc n [] = Nat.digitsAcc (n / Nat.pow 10 places) [] ++ Nat.lowDigits places n :=
  match places with
    | Zero => rewrite Nat.divOne n, List.appendNil (Nat.digitsAcc n [])
    | Succ k =>
      match small: Nat.leq n 9 with
        | True =>
          let one: Nat.digitCount n = 1 := Eq.cong List.length (Nat.digitsAccSmall n [] small)
          arithmetic
        | False =>
          let big: 9 < n := arithmetic
          let tenth: k < Nat.digitCount (n / 10) := arithmetic [Nat.digitCountBig n big]
          calc Nat.digitsAcc n []
            _ = Nat.digitsAcc (n / 10) [n % 10] := Nat.digitsAccBig n [] big
            _ = Nat.digitsAcc (n / 10) [] ++ [n % 10] := Nat.digitsAccAppend (n / 10) [n % 10]
            _ = (Nat.digitsAcc (n / 10 / Nat.pow 10 k) [] ++ Nat.lowDigits k (n / 10)) ++ [n % 10] :=
              Eq.cong (front => front ++ [n % 10]) (Nat.digitsSplit k (n / 10) tenth)
            _ = Nat.digitsAcc (n / 10 / Nat.pow 10 k) [] ++ (Nat.lowDigits k (n / 10) ++ [n % 10]) :=
              List.appendAssoc (Nat.digitsAcc (n / 10 / Nat.pow 10 k) []) (Nat.lowDigits k (n / 10)) [n % 10]
            _ = Nat.digitsAcc (n / Nat.pow 10 (Succ k)) [] ++ Nat.lowDigits (Succ k) n := rewrite Nat.divPowTenSucc n k

--| A number's text, split `places` from the end: the text of its quotient by
--| `10 ^ places`, then its low digits as characters, the digits of
--| `n % 10 ^ places` padded with zeros to `places`. `"1205"` two from the
--| end is `"12"` and `"05"`. The text must be longer than `places`
--| ([`Nat.digitsSplit`] says why). [`Nat.toTextSplitPadded`] says it with the
--| remainder's own text.
theorem Nat.toTextSplit ∀ (places n: Nat)
    (within: places < n.toText.length):
    n.toText.toList = (n / Nat.pow 10 places).toText.toList ++ (Nat.lowDigits places n).map Nat.digitChar :=
  let quotient := n / Nat.pow 10 places
  let digits: places < Nat.digitCount n := arithmetic [Nat.toTextLength n]
  calc n.toText.toList
    _ = List.map (Nat.digits n).toList Nat.digitChar := Char.toTextMap n
    _ = List.map (Nat.digitsAcc n []) Nat.digitChar := Eq.cong (ds => List.map ds Nat.digitChar) (Nat.digitsToList n)
    _ = List.map (Nat.digitsAcc quotient [] ++ Nat.lowDigits places n) Nat.digitChar :=
      Eq.cong (ds => List.map ds Nat.digitChar) (Nat.digitsSplit places n digits)
    _ = List.map (Nat.digitsAcc quotient []) Nat.digitChar ++ (Nat.lowDigits places n).map Nat.digitChar :=
      List.mapAppend (Nat.digitsAcc quotient []) (Nat.lowDigits places n) Nat.digitChar
    _ = quotient.toText.toList ++ (Nat.lowDigits places n).map Nat.digitChar :=
      rewrite Char.toTextMap quotient, Nat.digitsToList quotient

--| Every number leaves nothing over 1.
theorem Nat.modOne ∀ (n: Nat): n % 1 = 0 := Nat.modUnique n 1 n 0 byComputing arithmetic

--| A digit's character is `0`, after a number that is 0, exactly when the
--| two together are 0.
theorem Nat.digitCharZero ∀ (a b: Nat) (digit: b ≤ 9): ((a == 0) && (Nat.digitChar b == '0')) = (a * 10 + b == 0) :=
  match a with
    | Zero =>
      match b with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ b))))))))) => cases
    | Succ a => byComputing

--| A one-character list is all `0` when the character is.
theorem Nat.allZeroSingle ∀ (char: Char): [char].all (== '0') = (char == '0') := match is: char == '0' with
  | True => byComputing
  | False => byComputing

--| A number's low digits are all `0` exactly when it is a multiple of that
--| power of ten: the test that needs no power worked out. By induction on
--| `places`: the last digit is 0 and the tenth's low digits are, which is
--| the remainder by the next power ([`Nat.modPowTenSucc`]) being 0.
theorem Nat.lowDigitsAllZero ∀ (places n: Nat):
    ((Nat.lowDigits places n).map Nat.digitChar).all (== '0') = (n % Nat.pow 10 places == 0) :=
  match places with
    | Zero => rewrite Nat.modOne n
    | Succ k =>
      let last: n % 10 ≤ 9 := arithmetic [Nat.modLess n 10 (Nat.succNotZero 9)]
      calc ((Nat.lowDigits (Succ k) n).map Nat.digitChar).all (== '0')
        _ = ((Nat.lowDigits k (n / 10)).map Nat.digitChar ++ [Nat.digitChar (n % 10)]).all (== '0') :=
          Eq.cong (chars => List.all chars (== '0')) (List.mapAppend (Nat.lowDigits k (n / 10)) [n % 10] Nat.digitChar)
        _ = (((Nat.lowDigits k (n / 10)).map Nat.digitChar).all (== '0') && [Nat.digitChar (n % 10)].all (== '0')) :=
          List.allAppendAnd ((Nat.lowDigits k (n / 10)).map Nat.digitChar) [Nat.digitChar (n % 10)] (== '0')
        _ = ((n / 10 % Nat.pow 10 k == 0) && (Nat.digitChar (n % 10) == '0')) :=
          rewrite Nat.lowDigitsAllZero k (n / 10), Nat.allZeroSingle (Nat.digitChar (n % 10))
        _ = (n / 10 % Nat.pow 10 k * 10 + n % 10 == 0) := Nat.digitCharZero (n / 10 % Nat.pow 10 k) (n % 10) last
        _ = (n % Nat.pow 10 (Succ k) == 0) := rewrite Nat.modPowTenSucc n k

--| `Nat.lowDigits 3 1205` is `[2, 0, 5]`, and a short number is padded.
theorem Nat.lowDigitsExample: Nat.lowDigits 3 1205 = [2, 0, 5] ∧ Nat.lowDigits 3 7 = [0, 0, 7] :=
  Both byComputing byComputing

--| [`Nat.toTextSplit`] as `List.splitAt` gives it: the characters of a
--| number's text, split `places` from the end, are those of its quotient
--| by `10 ^ places` and its low digits.
theorem Nat.toTextSplitAt ∀ (places n: Nat)
    (within: places < n.toText.length):
    n.toText.toList.splitAt (n.toText.length - places)
      = MkPair (n / Nat.pow 10 places).toText.toList ((Nat.lowDigits places n).map Nat.digitChar) :=
  let front := (n / Nat.pow 10 places).toText.toList
  let back := (Nat.lowDigits places n).map Nat.digitChar
  let cut := n.toText.length - places
  let split := Nat.toTextSplit places n within
  let frontLength: front.length = cut :=
    arithmetic [
      Eq.cong List.length split,
      List.lengthAppend front back,
      List.lengthMap (Nat.lowDigits places n) Nat.digitChar,
      Nat.lengthLowDigits places n
    ]
  calc n.toText.toList.splitAt cut
    _ = MkPair (List.take (front ++ back) cut) (List.drop (front ++ back) cut) :=
      Eq.cong (chars => MkPair (List.take chars cut) (List.drop chars cut)) split
    _ = MkPair front back :=
      rewrite List.takeAppendLength front back cut frontLength, List.dropAppendLength front back cut frontLength

--| The low digits of 0 are zeros.
theorem Nat.lowDigitsZero ∀ (count: Nat): Nat.lowDigits count 0 = List.replicate count 0 := match count with
  | Zero => byComputing
  | Succ k =>
    calc Nat.lowDigits (Succ k) 0
      _ = Nat.lowDigits k 0 ++ [0] := byComputing
      _ = List.replicate k 0 ++ List.replicate 1 0 := rewrite Nat.lowDigitsZero k
      _ = List.replicate (k + 1) 0 := (List.replicateAdd 0 k 1).flipped
      _ = List.replicate (Succ k) 0 := rewrite Nat.addOne k

--| The low digits are those of the remainder by that power of ten: nothing
--| above them matters.
theorem Nat.lowDigitsMod ∀ (count n: Nat): Nat.lowDigits count (n % Nat.pow 10 count) = Nat.lowDigits count n :=
  match count with
    | Zero => byComputing
    | Succ k =>
      let tenth := n / 10 % Nat.pow 10 k
      let last: n % 10 < 10 := Nat.modLess n 10 (Nat.succNotZero 9)
      let front: (tenth * 10 + n % 10) / 10 = tenth :=
        Nat.divUnique (tenth * 10 + n % 10) 10 tenth (n % 10) last byComputing
      let back: (tenth * 10 + n % 10) % 10 = n % 10 :=
        Nat.modUnique (tenth * 10 + n % 10) 10 tenth (n % 10) last byComputing
      rewrite Nat.modPowTenSucc n k, back, front, Nat.lowDigitsMod k (n / 10)

--| The low digits of a number with no more than `count` digits are its
--| digits, with zeros in front to `count`. There must be a place for the
--| digit of 0.
theorem Nat.lowDigitsOfSmall ∀ (count n: Nat)
    (some: 0 < count)
    (small: n < Nat.pow 10 count):
    Nat.lowDigits count n = List.replicate (count - Nat.digitCount n) 0 ++ Nat.digitsAcc n [] :=
  match count with
    | Succ k =>
      match single: Nat.leq n 9 with
        | True =>
          let tenth: n / 10 = 0 := Nat.divUnique n 10 0 n arithmetic byComputing
          let last: n % 10 = n := Nat.modUnique n 10 0 n arithmetic byComputing
          let digits: Nat.digitsAcc n [] = [n] := Nat.digitsAccSmall n [] single
          let one: Nat.digitCount n = 1 := Eq.cong List.length digits
          calc Nat.lowDigits (Succ k) n
            _ = Nat.lowDigits k (n / 10) ++ [n % 10] := byComputing
            _ = List.replicate k 0 ++ [n] := rewrite last, tenth, Nat.lowDigitsZero k
            _ = List.replicate (Succ k - Nat.digitCount n) 0 ++ Nat.digitsAcc n [] := rewrite one, digits
        | False =>
          let big: 9 < n := arithmetic
          let tenthSmall: n / 10 < Nat.pow 10 k := arithmetic [Nat.divModEq n 10]
          let more: 0 < k := match k with
            | Zero => arithmetic
            | Succ _ => byComputing
          let zeros := List.replicate (k - Nat.digitCount (n / 10)) 0
          calc Nat.lowDigits (Succ k) n
            _ = Nat.lowDigits k (n / 10) ++ [n % 10] := byComputing
            _ = (zeros ++ Nat.digitsAcc (n / 10) []) ++ [n % 10] :=
              Eq.cong (front => front ++ [n % 10]) (Nat.lowDigitsOfSmall k (n / 10) more tenthSmall)
            _ = zeros ++ (Nat.digitsAcc (n / 10) [] ++ [n % 10]) :=
              List.appendAssoc zeros (Nat.digitsAcc (n / 10) []) [n % 10]
            _ = zeros ++ Nat.digitsAcc n [] :=
              Eq.cong
                (digits => zeros ++ digits)
                (Eq.trans (Nat.digitsAccBig n [] big) (Nat.digitsAccAppend (n / 10) [n % 10])).flipped
            _ = List.replicate (Succ k - Nat.digitCount n) 0 ++ Nat.digitsAcc n [] := rewrite Nat.digitCountBig n big

--| A number's text split `places` from the end, in texts alone: the text of
--| its quotient by `10 ^ places`, then the text of its remainder with `0`s
--| in front to `places` characters. `"1205"` two from the end is `"12"` and
--| `"0" ++ "5"`. For no places at all the second part is empty, and the
--| text of the remainder, `"0"`, isn't, so there is at least one place;
--| [`Nat.toTextSplit`] needs no such condition.
theorem Nat.toTextSplitPadded ∀ (places n: Nat)
    (some: 0 < places)
    (within: places < n.toText.length):
    n.toText.toList
      = (n / Nat.pow 10 places).toText.toList
        ++ (List.replicate (places - (n % Nat.pow 10 places).toText.length) '0'
          ++ (n % Nat.pow 10 places).toText.toList) :=
  let rest := n % Nat.pow 10 places
  let small: rest < Nat.pow 10 places :=
    Nat.modLess n (Nat.pow 10 places) (Nat.nonzeroOfPos (Nat.pow 10 places) (Nat.powSuccPos 9 places))
  let zeros := List.replicate (places - Nat.digitCount rest) 0
  let low: (Nat.lowDigits places n).map Nat.digitChar
    = List.replicate (places - rest.toText.length) '0' ++ rest.toText.toList :=
    calc (Nat.lowDigits places n).map Nat.digitChar
      _ = (Nat.lowDigits places rest).map Nat.digitChar := rewrite Nat.lowDigitsMod places n
      _ = (zeros ++ Nat.digitsAcc rest []).map Nat.digitChar :=
        Eq.cong (digits => List.map digits Nat.digitChar) (Nat.lowDigitsOfSmall places rest some small)
      _ = zeros.map Nat.digitChar ++ (Nat.digitsAcc rest []).map Nat.digitChar :=
        List.mapAppend zeros (Nat.digitsAcc rest []) Nat.digitChar
      _ = List.replicate (places - rest.toText.length) '0' ++ rest.toText.toList :=
        rewrite List.mapReplicate (places - Nat.digitCount rest) 0 Nat.digitChar,
            Nat.toTextLength rest,
            Char.toTextMap rest,
            Nat.digitsToList rest
  Eq.trans (Nat.toTextSplit places n within) (Eq.cong (back => (n / Nat.pow 10 places).toText.toList ++ back) low)
