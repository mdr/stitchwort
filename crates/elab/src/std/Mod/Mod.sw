--| `Mod n`: the numbers 0 to n - 1, where adding and multiplying wrap around,
--| as on a clock (`+` and `*` through the `Add` and `Mul` instances below).
--| For positions in a `Vec`, use `Fin n`: it has no arithmetic, so `i + 1` at
--| the last position can't silently wrap. `Fin.toMod` and `Mod.toFin` convert.
--|
--| `Mod 0` has one value, 0, so that every `Mod n` has a zero: the numbers are
--| those below `Mod.size n`, which is `n` except that `Mod.size 0` is 1.
--|
--| `Mod.ofNat` is the one place a value is wrapped: `add`, `mul`, `neg` and `sub` each do one
--| `%` through it, and its range proof is [`Nat.modLt`], which costs nothing at run time.

--| A number modulo n: its `value` is below `Mod.size n`, and `+` and `*` wrap around.
type Mod (n: Nat) = { value: Nat, isLt: value < Mod.size n }

--| How many numbers a `Mod n` has.
def Mod.size (n: Nat): Nat := Succ (n - 1)

-- The proof `auto` finds for `Succ k != 0`, for the lemmas about `x % Mod.size n`
-- that need it (`Nat.modLt`).
theorem Mod.sizeNeZero ∀ (n: Nat): Mod.size n ≠ 0 := Nat.equalFalse (Mod.size n) 0 byComputing

--| Two numbers with the same value are equal: their proofs are too.
theorem Mod.mkExt ∀ (n a b: Nat)
    (p: a < Mod.size n)
    (e: a = b)
    (q: b < Mod.size n):
    ({ value = a, isLt = p }: Mod n) = { value = b, isLt = q } :=
  let ext :=
    J
      (b' e' => ∀ (q': b' < Mod.size n) => ({ value = a, isLt = p }: Mod n) = { value = b', isLt = q' })
      (q' =>
        J
          (r e'' => ({ value = a, isLt = p }: Mod n) = { value = a, isLt = r })
          byComputing
          (Bool.uniqueEq (Nat.leq (Succ a) (Mod.size n)) True p q'))
      e
  ext q

theorem Mod.ext ∀ (i j: Mod n) (e: i.value = j.value): i = j := match i, j with
  | { value = a, isLt = p }, { value = b, isLt = q } => Mod.mkExt n a b p e q

--| `x` wrapped into range: `(Mod.ofNat 150: Mod 100)` is 50.
def Mod.ofNat [n: Nat] (x: Nat): Mod n :=
  let size := Mod.size n
  { value = x % size, isLt = Nat.modLt x size [ok := Mod.sizeNeZero n] }

theorem Mod.valueOfNat ∀ [n: Nat] (x: Nat): (Mod.ofNat x: Mod n).value = x % Mod.size n := byComputing

--| `x` wrapped into range, Euclidean: `(Mod.ofInt (-1): Mod 100)` is 99.
def Mod.ofInt [n: Nat] (x: Int): Mod n := Mod.ofNat (Int.modNat x (Mod.size n))

theorem Mod.valueOfInt ∀ [n: Nat] (x: Int): (Mod.ofInt x: Mod n).value = Int.modNat x (Mod.size n) :=
  Eq.trans
    (Mod.valueOfNat (Int.modNat x (Mod.size n)))
    (Nat.modSmall (Int.modNat x (Mod.size n)) (Mod.size n) (Int.modNatLt x (Mod.size n) [ok := Mod.sizeNeZero n]))

--| The number as an `Int`.
def Mod.toInt (i: Mod n): Int := Nat.toInt i.value

--| Whether this is 0.
def Mod.isZero (i: Mod n): Bool := i.value == 0

--| Move up by k: `i + k`, wrapping around.
def Mod.addNat [n: Nat] (i: Mod n) (k: Nat): Mod n := Mod.ofInt (i.toInt + k.toInt)

--| Move down by k: `i - k`, wrapping around.
def Mod.subNat [n: Nat] (i: Mod n) (k: Nat): Mod n := Mod.ofInt (i.toInt - k.toInt)

theorem Mod.addNatOfInt ∀ [n: Nat] (i: Mod n) (k: Nat): Mod.addNat i k = Mod.ofInt (i.toInt + k.toInt) := byComputing
theorem Mod.subNatOfInt ∀ [n: Nat] (i: Mod n) (k: Nat): Mod.subNat i k = Mod.ofInt (i.toInt - k.toInt) := byComputing

--| The number is below the size, so wrapping it changes nothing.
theorem Mod.valueOfNatValue ∀ [n: Nat] (i: Mod n): (Mod.ofNat i.value: Mod n).value = i.value :=
  Eq.trans (Mod.valueOfNat i.value) (Nat.modSmall i.value (Mod.size n) i.isLt)

theorem Mod.ofNatValue ∀ [n: Nat] (i: Mod n): Mod.ofNat i.value = i :=
  Mod.ext (Mod.ofNat i.value) i (Mod.valueOfNatValue i)

--| `i + j`, wrapping around: in `Mod 100`, 60 + 50 is 10.
def Mod.add (i j: Mod n): Mod n := Mod.ofNat (i.value + j.value)

--| `i * j`, wrapping around: in `Mod 100`, 20 * 7 is 40.
def Mod.mul (i j: Mod n): Mod n := Mod.ofNat (i.value * j.value)

--| `-i`, wrapping around: the number that adds to `i` to give 0 (in `Mod 100`, `-1` is 99).
def Mod.neg (i: Mod n): Mod n := Mod.ofNat (Mod.size n - i.value)

--| `i` minus `j`, wrapping: `Mod.sub 5 7` is 98 in `Mod 100`, where `Nat`'s `5 - 7` is 0.
--| Written `i.sub j`.
def Mod.sub (i j: Mod n): Mod n := Mod.ofNat (i.value + (Mod.size n - j.value))

theorem Mod.valueAdd ∀ [n: Nat] (i j: Mod n): (Mod.add i j).value = (i.value + j.value) % Mod.size n :=
  Mod.valueOfNat (i.value + j.value)

theorem Mod.valueMul ∀ [n: Nat] (i j: Mod n): (Mod.mul i j).value = (i.value * j.value) % Mod.size n :=
  Mod.valueOfNat (i.value * j.value)

theorem Mod.valueNeg ∀ [n: Nat] (i: Mod n): (Mod.neg i).value = (Mod.size n - i.value) % Mod.size n :=
  Mod.valueOfNat (Mod.size n - i.value)

theorem Mod.valueSub ∀ [n: Nat] (i j: Mod n): (Mod.sub i j).value = (i.value + (Mod.size n - j.value)) % Mod.size n :=
  Mod.valueOfNat (i.value + (Mod.size n - j.value))

--| Subtracting is adding the negation.
theorem Mod.subEq ∀ [n: Nat] (i j: Mod n): Mod.sub i j = Mod.add i (Mod.neg j) :=
  Mod.ext
    (Mod.sub i j)
    (Mod.add i (Mod.neg j))
    (calc (i.sub j).value
      _ = (i.value + (Mod.size n - j.value)) % Mod.size n := Mod.valueSub i j
      _ = (i.value + ((Mod.size n - j.value) % Mod.size n)) % Mod.size n :=
        Eq.flipped (Nat.addModMod i.value (Mod.size n - j.value) (Mod.size n))
      _ = (i.value + j.neg.value) % Mod.size n :=
        Eq.cong (t => (i.value + t) % Mod.size n) (Eq.flipped (Mod.valueNeg j))
      _ = (i.add j.neg).value := Eq.flipped (Mod.valueAdd i (Mod.neg j)))

--| Subtracting a number from itself gives 0.
theorem Mod.subSelf ∀ [n: Nat] (i: Mod n): Mod.sub i i = Mod.zero :=
  Mod.ext
    (Mod.sub i i)
    Mod.zero
    (calc (i.sub i).value
      _ = (i.value + (Mod.size n - i.value)) % Mod.size n := Mod.valueSub i i
      _ = Mod.size n % Mod.size n :=
        Eq.cong (t => t % Mod.size n) (Nat.addSubCancel i.value (Mod.size n) (Nat.lessLe i.value (Mod.size n) i.isLt))
      _ = 0 := Nat.modSelf (Mod.size n))

--| `i + neg i` is 0.
theorem Mod.addNeg ∀ [n: Nat] (i: Mod n): Mod.add i (Mod.neg i) = Mod.zero :=
  Eq.trans (Eq.flipped (Mod.subEq i i)) (Mod.subSelf i)

--| The number 0 modulo n.
def Mod.zero [n: Nat]: Mod n := { value = 0, isLt = byComputing }

theorem Mod.zeroAdd ∀ [n: Nat] (i: Mod n): Mod.add Mod.zero i = i :=
  Mod.ext (Mod.add Mod.zero i) i (Eq.trans (Mod.valueAdd Mod.zero i) (Nat.modSmall i.value (Mod.size n) i.isLt))

theorem Mod.addComm ∀ [n: Nat] (i j: Mod n): Mod.add i j = Mod.add j i :=
  Mod.ext
    (Mod.add i j)
    (Mod.add j i)
    (calc (i.add j).value
      _ = (i.value + j.value) % Mod.size n := Mod.valueAdd i j
      _ = (j.value + i.value) % Mod.size n := Eq.cong (t => t % Mod.size n) (Nat.addComm i.value j.value)
      _ = (j.add i).value := (Mod.valueAdd j i).flipped)

theorem Mod.addAssoc ∀ [n: Nat] (i j k: Mod n): Mod.add (Mod.add i j) k = Mod.add i (Mod.add j k) :=
  Mod.ext
    (Mod.add (Mod.add i j) k)
    (Mod.add i (Mod.add j k))
    (calc ((i.add j).add k).value
      _ = ((i.add j).value + k.value) % Mod.size n := Mod.valueAdd (Mod.add i j) k
      _ = ((i.value + j.value) % Mod.size n + k.value) % Mod.size n :=
        Eq.cong (t => (t + k.value) % Mod.size n) (Mod.valueAdd i j)
      _ = (i.value + j.value + k.value) % Mod.size n := Nat.modAddMod (i.value + j.value) k.value (Mod.size n)
      _ = (i.value + (j.value + k.value)) % Mod.size n :=
        Eq.cong (t => t % Mod.size n) (Nat.addAssoc i.value j.value k.value)
      _ = (i.value + ((j.value + k.value) % Mod.size n)) % Mod.size n :=
        Eq.flipped (Nat.addModMod i.value (j.value + k.value) (Mod.size n))
      _ = (i.value + (j.add k).value) % Mod.size n :=
        Eq.cong (t => (i.value + t) % Mod.size n) (Mod.valueAdd j k).flipped
      _ = (i.add (j.add k)).value := Eq.flipped (Mod.valueAdd i (Mod.add j k)))

--| 1, which in `Mod 1` is 0.
def Mod.one [n: Nat]: Mod n := Mod.ofNat 1

theorem Mod.oneMul ∀ [n: Nat] (i: Mod n): Mod.mul Mod.one i = i :=
  Mod.ext
    (Mod.mul Mod.one i)
    i
    (calc (Mod.one.mul i).value
      _ = Mod.one.value * i.value % Mod.size n := Mod.valueMul Mod.one i
      _ = 1 % Mod.size n * i.value % Mod.size n := Eq.cong (t => (t * i.value) % Mod.size n) (Mod.valueOfNat 1)
      _ = i.value % Mod.size n := Nat.modMulMod 1 i.value (Mod.size n)
      _ = i.value % Mod.size n := Eq.cong (t => t % Mod.size n) (Nat.oneMul i.value)
      _ = i.value := Nat.modSmall i.value (Mod.size n) i.isLt)

theorem Mod.mulOne ∀ [n: Nat] (i: Mod n): Mod.mul i Mod.one = i :=
  Mod.ext
    (Mod.mul i Mod.one)
    i
    (calc (i.mul Mod.one).value
      _ = i.value * Mod.one.value % Mod.size n := Mod.valueMul i Mod.one
      _ = i.value * (1 % Mod.size n) % Mod.size n := Eq.cong (t => (i.value * t) % Mod.size n) (Mod.valueOfNat 1)
      _ = i.value * 1 % Mod.size n := Nat.mulModMod i.value 1 (Mod.size n)
      _ = i.value % Mod.size n := Eq.cong (t => t % Mod.size n) (Nat.mulOne i.value)
      _ = i.value := Nat.modSmall i.value (Mod.size n) i.isLt)

theorem Mod.mulAssoc ∀ [n: Nat] (i j k: Mod n): Mod.mul (Mod.mul i j) k = Mod.mul i (Mod.mul j k) :=
  Mod.ext
    (Mod.mul (Mod.mul i j) k)
    (Mod.mul i (Mod.mul j k))
    (calc ((i.mul j).mul k).value
      _ = (i.mul j).value * k.value % Mod.size n := Mod.valueMul (Mod.mul i j) k
      _ = i.value * j.value % Mod.size n * k.value % Mod.size n :=
        Eq.cong (t => (t * k.value) % Mod.size n) (Mod.valueMul i j)
      _ = i.value * j.value * k.value % Mod.size n := Nat.modMulMod (i.value * j.value) k.value (Mod.size n)
      _ = i.value * (j.value * k.value) % Mod.size n :=
        Eq.cong (t => t % Mod.size n) (Nat.mulAssoc i.value j.value k.value)
      _ = i.value * (j.value * k.value % Mod.size n) % Mod.size n :=
        Eq.flipped (Nat.mulModMod i.value (j.value * k.value) (Mod.size n))
      _ = i.value * (j.mul k).value % Mod.size n := Eq.cong (t => (i.value * t) % Mod.size n) (Mod.valueMul j k).flipped
      _ = (i.mul (j.mul k)).value := Eq.flipped (Mod.valueMul i (Mod.mul j k)))

--| `+` on numbers modulo n, wrapping around (`Mod.add`).
instance Mod.instAdd [n: Nat]: Add (Mod n) :=
  { zero = Mod.zero, add = Mod.add, zeroAdd = Mod.zeroAdd, assoc = Mod.addAssoc, comm = Mod.addComm }

--| `*` on numbers modulo n, wrapping around (`Mod.mul`).
instance Mod.instMul [n: Nat]: Mul (Mod n) :=
  { one = Mod.one, mul = Mod.mul, oneMul = Mod.oneMul, mulOne = Mod.mulOne, assoc = Mod.mulAssoc }

theorem Mod.addZero ∀ [n: Nat] (i: Mod n): Mod.add i Mod.zero = i := Eq.trans (Mod.addComm i Mod.zero) (Mod.zeroAdd i)

--| Subtracting what was added gives back the start, wrapping or not.
theorem Mod.addSub ∀ [n: Nat] (i j: Mod n): Mod.sub (Mod.add i j) j = i :=
  Eq.trans
    (Mod.subEq (Mod.add i j) j)
    (Eq.trans (Mod.addAssoc i j (Mod.neg j)) (Eq.trans (Eq.cong (t => Mod.add i t) (Mod.addNeg j)) (Mod.addZero i)))

--| `-` on numbers modulo n, wrapping around (`Mod.sub`): `(Mod.ofNat 5: Mod 100) - Mod.ofNat 7` is 98.
instance Mod.instSub [n: Nat]: Sub (Mod n) := { add = Mod.instAdd, sub = Mod.sub, addSub = Mod.addSub }

--| Prefix `-` on numbers modulo n, wrapping around (`Mod.neg`).
instance Mod.instNeg [n: Nat]: Neg (Mod n) := { sub = Mod.instSub, neg = Mod.neg, addNeg = Mod.addNeg }

--| The number itself: `"${(Mod.ofNat 50: Mod 100)}"` is `50`.
instance Mod.instShow: Show (Mod n) := Show.fromText (i => Nat.toText i.value)

--| `==` on numbers: equal exactly when their values are.
-- Written by hand: a derived `DecEq` is only for proofs of `<=` (as in `Dial`),
-- not `<`.
instance Mod.instDecEq [n: Nat]: DecEq (Mod n) := {
  decide = i j =>
    if h: i.value = j.value then Decidable.yes (Mod.ext i j h) else Decidable.no (e => h (Eq.cong (.value) e))
}

--| Numbers in order of their values (not of their clock positions: 99 comes
--| after 0 even though `99 + 1` is 0).
instance Mod.instOrd [n: Nat]: Ord (Mod n) := Ord.byKey ((i: Mod n) => i.value) Mod.ext

-- Conversions with `Fin`, the type of positions in a `Vec`.

--| A number below n is below `Mod.size n`.
theorem Mod.ltSize ∀ (n x: Nat) (h: x < n): x < Mod.size n := match n with | Succ n => h

--| A position as a number modulo n (the same number).
def Fin.toMod (i: Fin n): Mod n := { value = Fin.toNat i, isLt = Mod.ltSize n (Fin.toNat i) (Fin.toNatLt i) }

--| A number modulo n as a position, when there is one (`n` isn't 0).
def Mod.toFin [auto ok: n ≠ 0] (i: Mod n): Fin n := Fin.ofNatLt n i.value (Mod.ltOfNeZero n i.value ok i.isLt)

theorem Mod.ltOfNeZero ∀ (n x: Nat) (ok: n ≠ 0) (h: x < Mod.size n): x < n := match n with
  | Zero => (ok byComputing).impossible
  | Succ n => h

theorem Mod.valueToMod ∀ (i: Fin n): (Fin.toMod i).value = Fin.toNat i := byComputing

theorem Mod.toNatToFin ∀ [n: Nat] [auto ok: n ≠ 0] (i: Mod n): Fin.toNat (Mod.toFin i) = i.value :=
  Fin.toNatOfNatLt n i.value (Mod.ltOfNeZero n i.value ok i.isLt)

theorem Mod.toModToFin ∀ [n: Nat] [auto ok: n ≠ 0] (i: Mod n): Fin.toMod (Mod.toFin i) = i :=
  Mod.ext (Fin.toMod (Mod.toFin i)) i (Mod.toNatToFin i)

-- Laws for `addNat`, `subNat` and `neg`: moving by 0, moving twice, moving
-- there and back, and `neg` as a mirror (`neg (i.subNat k) = (neg i).addNat k`:
-- turning left from `i` is turning right from its mirror image, mirrored).
-- Each is proved through `Mod.ofInt`, by way of the `Int`: wrapping before
-- adding or negating changes nothing, because adding a multiple of the size,
-- positive or negative, keeps the remainder.

--| `Mod.ofInt` after `Mod.toInt` changes nothing; wrapping before adding or
--| negating changes nothing either.
theorem Mod.ofIntToInt ∀ [n: Nat] (i: Mod n): Mod.ofInt i.toInt = i :=
  Mod.ext (Mod.ofInt i.toInt) i (Eq.trans (Mod.valueOfInt i.toInt) (Nat.modSmall i.value (Mod.size n) i.isLt))

theorem Mod.toIntOfInt ∀ [n: Nat] (x: Int): (Mod.ofInt x: Mod n).toInt = Nat.toInt (Int.modNat x (Mod.size n)) :=
  Eq.cong Nat.toInt (Mod.valueOfInt x)

theorem Mod.ofIntAdd ∀ [n: Nat] (x y: Int):
    (Mod.ofInt (Int.add (Mod.ofInt x: Mod n).toInt y): Mod n) = Mod.ofInt (Int.add x y) :=
  Mod.ext
    (Mod.ofInt (Int.add (Mod.ofInt x: Mod n).toInt y))
    (Mod.ofInt (Int.add x y))
    (calc (Mod.ofInt ((Mod.ofInt x).toInt + y)).value
      _ = ((Mod.ofInt x).toInt + y).modNat (Mod.size n) := Mod.valueOfInt (Int.add (Mod.ofInt x: Mod n).toInt y)
      _ = ((x.modNat (Mod.size n)).toInt + y).modNat (Mod.size n) :=
        Eq.cong (t => Int.modNat (Int.add t y) (Mod.size n)) (Mod.toIntOfInt x)
      _ = (x + y).modNat (Mod.size n) := Int.modNatModAdd x y (Mod.size n) [ok := Mod.sizeNeZero n]
      _ = (Mod.ofInt (x + y)).value := Eq.flipped (Mod.valueOfInt (Int.add x y)))

theorem Mod.ofIntNeg ∀ [n: Nat] (x: Int):
    (Mod.ofInt (Int.neg (Mod.ofInt x: Mod n).toInt): Mod n) = Mod.ofInt (Int.neg x) :=
  Mod.ext
    (Mod.ofInt (Int.neg (Mod.ofInt x: Mod n).toInt))
    (Mod.ofInt (Int.neg x))
    (calc (Mod.ofInt (-(Mod.ofInt x).toInt)).value
      _ = (-(Mod.ofInt x).toInt).modNat (Mod.size n) := Mod.valueOfInt (Int.neg (Mod.ofInt x: Mod n).toInt)
      _ = (-(x.modNat (Mod.size n)).toInt).modNat (Mod.size n) :=
        Eq.cong (t => Int.modNat (Int.neg t) (Mod.size n)) (Mod.toIntOfInt x)
      _ = (-x).modNat (Mod.size n) := Int.modNatModNeg x (Mod.size n) [ok := Mod.sizeNeZero n]
      _ = (Mod.ofInt (-x)).value := Eq.flipped (Mod.valueOfInt (Int.neg x)))

--| `Mod.neg` is `-` on the `Int`, wrapped.
theorem Mod.subModEq ∀ (m v: Nat) (h: v < Succ m): (Succ m - v) % Succ m = Int.modNat (Int.neg (OfNat v)) (Succ m) :=
  match v with
    | Zero => Eq.trans (Nat.modSelf (Succ m)) (Eq.flipped (Nat.modSmall 0 (Succ m) h))
    | Succ w =>
      Eq.trans
        (Nat.modSmall (m - w) (Succ m) (Nat.subLe m w))
        (Eq.cong (t => m - t) (Eq.flipped (Nat.modSmall w (Succ m) arithmetic)))

theorem Mod.negOfInt ∀ [n: Nat] (i: Mod n): Mod.neg i = Mod.ofInt (Int.neg i.toInt) :=
  Mod.ext
    (Mod.neg i)
    (Mod.ofInt (Int.neg i.toInt))
    (calc i.neg.value
      _ = (Mod.size n - i.value) % Mod.size n := Mod.valueNeg i
      _ = (-i.value.toInt).modNat (Succ (n - 1)) := Mod.subModEq (n - 1) i.value i.isLt
      _ = (Mod.ofInt (-i.toInt)).value := Eq.flipped (Mod.valueOfInt (Int.neg i.toInt)))

-- The laws of moving up and down.

--| Moving up by 0 changes nothing.
theorem Mod.addNatZero ∀ [n: Nat] (i: Mod n): i.addNat 0 = i :=
  Eq.trans (Eq.cong (t => (Mod.ofInt t: Mod n)) (Int.addZero i.toInt)) (Mod.ofIntToInt i)

theorem Mod.subNatZero ∀ [n: Nat] (i: Mod n): i.subNat 0 = i :=
  Eq.trans (Eq.cong (t => (Mod.ofInt t: Mod n)) (Int.addZero i.toInt)) (Mod.ofIntToInt i)

theorem Mod.addNatAddNat ∀ [n: Nat] (i: Mod n) (j k: Nat): (i.addNat j).addNat k = i.addNat (j + k) :=
  Eq.trans
    (Mod.ofIntAdd (Int.add i.toInt j.toInt) k.toInt)
    (Eq.cong (t => (Mod.ofInt t: Mod n)) (Int.addAssoc i.toInt j.toInt k.toInt))

theorem Mod.subNatSubNat ∀ [n: Nat] (i: Mod n) (j k: Nat): (i.subNat j).subNat k = i.subNat (j + k) :=
  Eq.trans
    (Mod.ofIntAdd (Int.sub i.toInt j.toInt) (Int.neg k.toInt))
    (Eq.cong
      (t => (Mod.ofInt t: Mod n))
      (Eq.trans
        (Int.addAssoc i.toInt (Int.neg j.toInt) (Int.neg k.toInt))
        (Eq.cong (Int.add i.toInt) (Int.negAdd j.toInt k.toInt).flipped)))

theorem Mod.addNatSubNat ∀ [n: Nat] (i: Mod n) (k: Nat): (i.addNat k).subNat k = i := calc Mod.ofInt
  ((Mod.ofInt (i.toInt + k.toInt)).toInt + (-k.toInt))
  _ = Mod.ofInt (i.toInt + k.toInt + (-k.toInt)) := Mod.ofIntAdd (Int.add i.toInt k.toInt) (Int.neg k.toInt)
  _ = Mod.ofInt i.toInt := Eq.cong (t => (Mod.ofInt t: Mod n)) (Int.addAddNeg i.toInt k.toInt)
  _ = i := Mod.ofIntToInt i

theorem Mod.subNatAddNat ∀ [n: Nat] (i: Mod n) (k: Nat): (i.subNat k).addNat k = i := calc Mod.ofInt
  ((Mod.ofInt (i.toInt - k.toInt)).toInt + k.toInt)
  _ = Mod.ofInt (i.toInt - k.toInt + k.toInt) := Mod.ofIntAdd (Int.sub i.toInt k.toInt) k.toInt
  _ = Mod.ofInt i.toInt := Eq.cong (t => (Mod.ofInt t: Mod n)) (Int.addNegAdd i.toInt k.toInt)
  _ = i := Mod.ofIntToInt i

theorem Mod.negZero [n: Nat]: Mod.neg (Mod.zero: Mod n) = Mod.zero :=
  Mod.ext (Mod.neg (Mod.zero: Mod n)) Mod.zero (Eq.trans (Mod.valueNeg (Mod.zero: Mod n)) (Nat.modSelf (Mod.size n)))

theorem Mod.negNeg ∀ [n: Nat] (i: Mod n): Mod.neg (Mod.neg i) = i := calc Mod.neg (Mod.neg i)
  _ = Mod.ofInt (Int.neg (Mod.neg i).toInt) := Mod.negOfInt (Mod.neg i)
  _ = Mod.ofInt (Int.neg (Mod.ofInt (Int.neg i.toInt): Mod n).toInt) :=
    Eq.cong (j => (Mod.ofInt (Int.neg (Mod.toInt j)): Mod n)) (Mod.negOfInt i)
  _ = Mod.ofInt (Int.neg (Int.neg i.toInt)) := Mod.ofIntNeg (Int.neg i.toInt)
  _ = Mod.ofInt i.toInt := Eq.cong (t => (Mod.ofInt t: Mod n)) (Int.negNeg i.toInt)
  _ = i := Mod.ofIntToInt i

--| Turning back is the mirror image of turning forward.
theorem Mod.negSubNat ∀ [n: Nat] (i: Mod n) (k: Nat): Mod.neg (i.subNat k) = (Mod.neg i).addNat k := calc Mod.neg
  (i.subNat k)
  _ = Mod.ofInt (Int.neg (i.subNat k).toInt) := Mod.negOfInt (i.subNat k)
  _ = Mod.ofInt (Int.neg (Int.sub i.toInt k.toInt)) := Mod.ofIntNeg (Int.sub i.toInt k.toInt)
  _ = Mod.ofInt (Int.add (Int.neg i.toInt) (Int.neg (Int.neg k.toInt))) :=
    Eq.cong (t => (Mod.ofInt t: Mod n)) (Int.negAdd i.toInt (Int.neg k.toInt))
  _ = Mod.ofInt (Int.add (Int.neg i.toInt) k.toInt) :=
    Eq.cong (t => (Mod.ofInt (Int.add (Int.neg i.toInt) t): Mod n)) (Int.negNeg k.toInt)
  _ = Mod.ofInt (Int.add (Mod.ofInt (Int.neg i.toInt): Mod n).toInt k.toInt) :=
    Eq.flipped (Mod.ofIntAdd (Int.neg i.toInt) k.toInt)
  _ = (Mod.neg i).addNat k := Eq.cong (j => Mod.addNat j k) (Mod.negOfInt i).flipped

theorem Mod.negAddNat ∀ [n: Nat] (i: Mod n) (k: Nat): Mod.neg (i.addNat k) = (Mod.neg i).subNat k := calc Mod.neg
  (i.addNat k)
  _ = Mod.ofInt (Int.neg (i.addNat k).toInt) := Mod.negOfInt (i.addNat k)
  _ = Mod.ofInt (Int.neg (Int.add i.toInt k.toInt)) := Mod.ofIntNeg (Int.add i.toInt k.toInt)
  _ = Mod.ofInt (Int.add (Int.neg i.toInt) (Int.neg k.toInt)) :=
    Eq.cong (t => (Mod.ofInt t: Mod n)) (Int.negAdd i.toInt k.toInt)
  _ = Mod.ofInt (Int.add (Mod.ofInt (Int.neg i.toInt): Mod n).toInt (Int.neg k.toInt)) :=
    Eq.flipped (Mod.ofIntAdd (Int.neg i.toInt) (Int.neg k.toInt))
  _ = (Mod.neg i).subNat k := Eq.cong (j => Mod.subNat j k) (Mod.negOfInt i).flipped

-- Powers and inverses.

--| `base` to the power `exponent`, by repeated squaring: one squaring per bit of
--| the exponent, each reduced mod n, so a 30-bit exponent is about 60
--| multiplications of small numbers, never a huge intermediate as `Nat.pow` would
--| build. `Mod.pow x 0` is 1.
def Mod.pow [n: Nat] (base: Mod n) (exponent: Nat): Mod n
    decreasing exponent
:=
  if some: Nat.leq exponent 0 = False then
    let half := Mod.pow (Mod.mul base base) (exponent / 2) [decreasing := Nat.halfLess exponent some]
    if exponent % 2 == 1 then Mod.mul base half else half
  else Mod.one

theorem Mod.powZero ∀ [n: Nat] (base: Mod n): Mod.pow base 0 = Mod.one := rewrite Mod.pow.unfold base 0

-- The ring laws `CommutativeRing` asks for, here with the instance, which
-- must be in this file or the interface's: the rest are in Mod/Ring.sw.

--| Multiplying modulo n commutes (Lean's `mul_comm`).
theorem Mod.mulComm ∀ [n: Nat] (i j: Mod n): i * j = j * i :=
  Mod.ext
    (i * j)
    (j * i)
    (calc (i.mul j).value
      _ = (i.value * j.value) % Mod.size n := Mod.valueMul i j
      _ = (j.value * i.value) % Mod.size n := Eq.cong (t => t % Mod.size n) (Nat.mulComm i.value j.value)
      _ = (j.mul i).value := (Mod.valueMul j i).flipped)

--| Multiplying distributes over adding, from the left (Lean's `mul_add`).
theorem Mod.mulAdd ∀ [n: Nat] (i j k: Mod n): i * (j + k) = i * j + i * k :=
  Mod.ext
    (i * (j + k))
    (i * j + i * k)
    (calc (i.mul (j.add k)).value
      _ = (i.value * (j.add k).value) % Mod.size n := Mod.valueMul i (Mod.add j k)
      _ = (i.value * ((j.value + k.value) % Mod.size n)) % Mod.size n :=
        Eq.cong (t => (i.value * t) % Mod.size n) (Mod.valueAdd j k)
      _ = (i.value * (j.value + k.value)) % Mod.size n := Nat.mulModMod i.value (j.value + k.value) (Mod.size n)
      _ = (i.value * j.value + i.value * k.value) % Mod.size n :=
        Eq.cong (t => t % Mod.size n) (Nat.mulDistribLeft i.value j.value k.value)
      _ = ((i.value * j.value) % Mod.size n + i.value * k.value) % Mod.size n :=
        Eq.flipped (Nat.modAddMod (i.value * j.value) (i.value * k.value) (Mod.size n))
      _ = ((i.value * j.value) % Mod.size n + (i.value * k.value) % Mod.size n) % Mod.size n :=
        Eq.flipped (Nat.addModMod ((i.value * j.value) % Mod.size n) (i.value * k.value) (Mod.size n))
      _ = ((i.mul j).value + (i.value * k.value) % Mod.size n) % Mod.size n :=
        Eq.cong (t => (t + (i.value * k.value) % Mod.size n) % Mod.size n) (Mod.valueMul i j).flipped
      _ = ((i.mul j).value + (i.mul k).value) % Mod.size n :=
        Eq.cong (t => ((i.mul j).value + t) % Mod.size n) (Mod.valueMul i k).flipped
      _ = ((i.mul j).add (i.mul k)).value := Eq.flipped (Mod.valueAdd (Mod.mul i j) (Mod.mul i k)))

--| Wrapping a sum is adding the wrapped numbers (Lean's `Nat.cast_add`).
theorem Mod.ofNatAdd ∀ [n: Nat] (x y: Nat): (Mod.ofNat (x + y): Mod n) = Mod.ofNat x + Mod.ofNat y :=
  Mod.ext
    (Mod.ofNat (x + y))
    (Mod.ofNat x + Mod.ofNat y)
    (Eq.flipped
      (calc ((Mod.ofNat x: Mod n).add (Mod.ofNat y)).value
        _ = ((Mod.ofNat x: Mod n).value + (Mod.ofNat y: Mod n).value) % Mod.size n :=
          Mod.valueAdd (Mod.ofNat x: Mod n) (Mod.ofNat y)
        _ = (x % Mod.size n + y % Mod.size n) % Mod.size n := byComputing
        _ = (x + y % Mod.size n) % Mod.size n := Nat.modAddMod x (y % Mod.size n) (Mod.size n)
        _ = (x + y) % Mod.size n := Nat.addModMod x y (Mod.size n)
        _ = (Mod.ofNat (x + y): Mod n).value := byComputing))

--| One step of the repeated squaring, for a positive exponent.
theorem Mod.powHalves ∀ [n: Nat]
    (base: Mod n) (e: Nat)
    (some: Nat.leq e 0 = False):
    Mod.pow base e
      = (if e % 2 == 1 then Mod.mul base (Mod.pow (Mod.mul base base) (e / 2))
         else Mod.pow (Mod.mul base base) (e / 2)) :=
  rewrite Mod.pow.unfold base e, some

--| An even power is a power of the square.
theorem Mod.powEven ∀ [n: Nat]
    (base: Mod n) (e: Nat)
    (even: e % 2 = 0):
    Mod.pow base e = Mod.pow (Mod.mul base base) (e / 2) :=
  match some: Nat.leq e 0 with
    | True =>
      rewrite (arithmetic [some.read]: e = 0) then Eq.trans (Mod.powZero base) (Mod.powZero (Mod.mul base base)).flipped
    | False => rewrite Mod.powHalves base e some, even

--| An odd power is the base times a power of the square.
theorem Mod.powOdd ∀ [n: Nat]
    (base: Mod n) (e: Nat)
    (odd: e % 2 = 1):
    Mod.pow base e = Mod.mul base (Mod.pow (Mod.mul base base) (e / 2)) :=
  match some: Nat.leq e 0 with
    | True => Void.impossible (arithmetic [odd, some.read])
    | False => rewrite Mod.powHalves base e some, odd

--| [`Mod.powSucc`] with the exponent written `Succ e`.
-- By strong induction on `e`. An even `e` makes `Succ e` odd, and both sides
-- are the base times a power of the square. An odd `e` makes `Succ e` even:
-- the induction at the square peels one `base * base`, which reassociates.
theorem Mod.powSuccStep ∀ [n: Nat] (base: Mod n) (e: Nat): Mod.pow base (Succ e) = Mod.mul base (Mod.pow base e)
    decreasing e
:=
  let split: e = e / 2 * 2 + e % 2 := Nat.divModEq e 2
  match parity: e % 2 with
    | Zero =>
      let shape: Succ e = e / 2 * 2 + 1 := arithmetic [split, parity]
      let odd: Succ e % 2 = 1 := Nat.modUnique (Succ e) 2 (e / 2) 1 byComputing shape
      let halved: Succ e / 2 = e / 2 := Nat.divUnique (Succ e) 2 (e / 2) 1 byComputing shape
      calc Mod.pow base (Succ e)
        _ = base.mul (Mod.pow (base.mul base) (Succ e / 2)) := Mod.powOdd base (Succ e) odd
        _ = base.mul (Mod.pow (base.mul base) (e / 2)) :=
          Eq.cong (t => Mod.mul base (Mod.pow (Mod.mul base base) t)) halved
        _ = base.mul (Mod.pow base e) := Eq.cong (t => Mod.mul base t) (Mod.powEven base e parity).flipped
    | Succ rest =>
      let below: e % 2 < 2 := Nat.modLt e 2
      let one: e % 2 = 1 := arithmetic [below, parity]
      let shape: Succ e = Succ (e / 2) * 2 + 0 := arithmetic [split, one]
      let even: Succ e % 2 = 0 := Nat.modUnique (Succ e) 2 (Succ (e / 2)) 0 byComputing shape
      let halved: Succ e / 2 = Succ (e / 2) := Nat.divUnique (Succ e) 2 (Succ (e / 2)) 0 byComputing shape
      let some: Nat.leq e 0 = False := Nat.leqFalseOfLess 0 e (arithmetic [split, one])
      let step := Mod.powSuccStep (Mod.mul base base) (e / 2) [decreasing := Nat.halfLess e some]
      calc Mod.pow base (Succ e)
        _ = Mod.pow (base.mul base) (Succ e / 2) := Mod.powEven base (Succ e) even
        _ = Mod.pow (base.mul base) (Succ (e / 2)) := Eq.cong (t => Mod.pow (Mod.mul base base) t) halved
        _ = (base.mul base).mul (Mod.pow (base.mul base) (e / 2)) := step
        _ = base.mul (base.mul (Mod.pow (base.mul base) (e / 2))) :=
          Mod.mulAssoc base base (Mod.pow (Mod.mul base base) (e / 2))
        _ = base.mul (Mod.pow base e) := Eq.cong (t => Mod.mul base t) (Mod.powOdd base e one).flipped

--| Wrapping zero is zero.
theorem Mod.ofNatZero ∀ [n: Nat]: (Mod.ofNat 0: Mod n) = Mod.zero := Mod.ext (Mod.ofNat 0) Mod.zero byComputing

--| `Mod n` is a commutative ring, so `algebra` works on it.
instance Mod.instCommutativeRing [n: Nat]: CommutativeRing (Mod n) := {
  neg = Mod.instNeg,
  mul = Mod.instMul,
  mulComm = Mod.mulComm,
  mulAdd = Mod.mulAdd,
  ofNat = Mod.ofNat,
  ofNatZero = Mod.ofNatZero,
  ofNatSucc = k => Mod.ofNatAdd k 1,
  pow = Mod.pow,
  powZero = Mod.powZero,
  powSucc = Mod.powSuccStep
}

test "Mod n's instance: whole numbers wrap and powers compute" :=
  (CommutativeRing.ofNat 12: Mod 10) == Mod.ofNat 2 ∧ CommutativeRing.pow (Mod.ofNat 3: Mod 10) 4 == Mod.one

--| The multiplicative inverse, if there is one: `Mod.inv i` is `Some j` with
--| `i * j = 1` exactly when `i` and `n` have no common factor, so every nonzero
--| number has one when `n` is prime, and `None` otherwise (`Mod.inv (2: Mod 17)` is
--| `Some 9`; 2 has none in `Mod 4`). By the extended Euclidean algorithm
--| ([`Nat.extendedGcd`]), which works for any n and takes O(log n) steps.
def Mod.inv [n: Nat] (i: Mod n): Option (Mod n) :=
  let bezout := Nat.extendedGcd i.value (Mod.size n)
  if bezout.gcd == 1 then Some (Mod.ofInt bezout.left) else None

test "mod: ofNat wraps" := (Mod.ofNat 150: Mod 100).value == 50
test "mod: ofInt wraps below zero" := (Mod.ofInt (-1): Mod 100).value == 99
test "mod: ofInt wraps far below zero" := (Mod.ofInt (-205): Mod 100).value == 95
test "mod: + wraps" := ((Mod.ofNat 99: Mod 100) + Mod.ofNat 1).value == 0
test "mod: + is exact below the size" := ((Mod.ofNat 50: Mod 100) + Mod.ofNat 60).value == 10
test "mod: * wraps" := ((Mod.ofNat 30: Mod 100) * Mod.ofNat 7).value == 10
test "mod: sub wraps" := (Mod.sub (Mod.ofNat 5: Mod 100) (Mod.ofNat 7)).value == 98
test "mod: neg" := (Mod.neg (Mod.ofNat 30: Mod 100)).value == 70
test "mod: neg 0 is 0" := (Mod.neg (Mod.ofNat 0: Mod 100)).value == 0
test "mod: Mod 0 has only 0" := (Mod.ofNat 5: Mod 0).value == 0 ∧ ((Mod.ofNat 3: Mod 0) + Mod.ofNat 4).value == 0
test "mod: Mod 1 has only 0" := ((Mod.ofNat 1: Mod 1) * Mod.ofNat 1).value == 0
test "mod: == by value" := (Mod.ofNat 150: Mod 100) == Mod.ofNat 50
test "mod: != different" := (Mod.ofNat 50: Mod 100) ≠ Mod.ofNat 51
test "mod: < by value" := (Mod.ofNat 3: Mod 100) < Mod.ofNat 4 ∧ (Mod.ofNat 4: Mod 100) ≤ Mod.ofNat 4
test "mod: show" := "${(Mod.ofNat 150: Mod 100)}" == "50"
test "mod: toInt" := Mod.toInt (Mod.ofNat 150: Mod 100) == 50
test "mod: Fin.toMod" := (Fin.toMod (Fin.ofNat 4: Fin 5)).value == 4
test "mod: Mod.toFin" := Fin.toNat (Mod.toFin (Mod.ofNat 4: Mod 5)) == 4
test "mod: subNat wraps" := ((Mod.ofNat 50: Mod 100).subNat 68).value == 82
test "mod: addNat wraps" := ((Mod.ofNat 99: Mod 100).addNat 1).value == 0 ∧ ((Mod.ofNat 99: Mod 100).addNat 1).isZero
test "mod: isZero" := (Mod.ofNat 5: Mod 100).isZero == False
test "mod: addNat twice" := ((Mod.ofNat 90: Mod 100).addNat 7).addNat 8 == (Mod.ofNat 90: Mod 100).addNat 15
test "mod: subNat then addNat" := (((Mod.ofNat 3: Mod 100).subNat 250).addNat 250).value == 3
test "mod: neg is a mirror" :=
  Mod.neg ((Mod.ofNat 10: Mod 100).subNat 30) == (Mod.neg (Mod.ofNat 10: Mod 100)).addNat 30
test "mod: neg (neg i)" := Mod.neg (Mod.neg (Mod.ofNat 30: Mod 100)) == Mod.ofNat 30
test "mod: - wraps" := (Mod.ofNat 5: Mod 100) - Mod.ofNat 7 == Mod.ofNat 98
test "mod: - exact" := (Mod.ofNat 50: Mod 100) - Mod.ofNat 7 == Mod.ofNat 43
test "mod: prefix -" := -(Mod.ofNat 30: Mod 100) == Mod.ofNat 70 ∧ -(Mod.ofNat 0: Mod 100) == Mod.ofNat 0
test "mod: - in a prime field" := (Mod.ofNat 3: Mod 998244353) - Mod.ofNat 5 == Mod.ofNat 998244351
test "mod: pow" := Mod.pow (Mod.ofNat 3: Mod 100) 4 == Mod.ofNat 81 ∧ Mod.pow (Mod.ofNat 3: Mod 100) 5 == Mod.ofNat 43
test "mod: pow 0 and 1" :=
  Mod.pow (Mod.ofNat 7: Mod 100) 0 == Mod.ofNat 1 ∧ Mod.pow (Mod.ofNat 7: Mod 100) 1 == Mod.ofNat 7
test "mod: pow in Mod 1" := Mod.pow (Mod.ofNat 0: Mod 1) 5 == Mod.ofNat 0
test "mod: pow, Fermat" := Mod.pow (Mod.ofNat 3: Mod 998244353) 998244352 == Mod.ofNat 1
test "mod: pow, 3 is a non-residue" := Mod.pow (Mod.ofNat 3: Mod 998244353) ((998244353 - 1) / 2) ≠ Mod.ofNat 1
test "mod: pow, 2 ^ 30" := Mod.pow (Mod.ofNat 2: Mod 998244353) 30 == Mod.ofNat (1073741824 % 998244353)
test "mod: inv" := Mod.inv (Mod.ofNat 2: Mod 17) == Some (Mod.ofNat 9)
test "mod: inv times self is one" :=
  (match Mod.inv (Mod.ofNat 12345: Mod 998244353) with
    | None => False
    | Some j => j * Mod.ofNat 12345 == Mod.ofNat 1)
test "mod: inv of 2 mod 998244353" := Mod.inv (Mod.ofNat 2: Mod 998244353) == Some (Mod.ofNat 499122177)
test "mod: inv of 0 and of non-coprime" :=
  Mod.inv (Mod.ofNat 0: Mod 17) == None ∧ Mod.inv (Mod.ofNat 2: Mod 4) == None ∧ Mod.inv (Mod.ofNat 6: Mod 15) == None
test "mod: inv in a composite modulus" := Mod.inv (Mod.ofNat 7: Mod 15) == Some (Mod.ofNat 13)
