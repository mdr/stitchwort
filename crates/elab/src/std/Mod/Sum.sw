--| Sums of `Mod n` values that multiply: a factor common to every term comes
--| out of the sum ([`Mod.sumByMulLeft`], [`Mod.sumByMulRight`]). The lemmas
--| that only add hold for any [`Add`] and are in std/List/RangeSums.sw and
--| beside `List.sumByAdd` (linearity), `List.sumByZero` and `List.sumBySwap`.
--| Then the roots-of-unity filter: for `w` with `w ^ (2 ^ m) = -1`, the sum
--| of `w ^ (j * k)` over `0 ..< 2 ^ (m + 1)` is `2 ^ (m + 1)` when that
--| divides `k` ([`Mod.sumPowRootDivides`]) and 0 when not
--| ([`Mod.sumPowRootApart`]).
-- Only ring laws are used (distributivity, commutativity, `x * 0 = 0`,
-- `x + -x = 0`, the laws of `Mod.pow`, `Mod.ofNat` respecting `+`), so these
-- move unchanged to a commutative-ring interface
-- (docs/proposals/ring-algebra.md §7).

--| Multiplying every term by `c` multiplies the sum by `c`.
theorem Mod.sumByMulLeft ∀ [n: Nat] (xs: List a) (c: Mod n) (f: a → Mod n): xs.sumBy (x => c * f x) = c * xs.sumBy f :=
  match xs with
    | [] => (Mod.mulZero c).flipped
    | [x, ..xs] =>
      calc [x, ..xs].sumBy (y => c * f y)
        _ = c * f x + xs.sumBy (y => c * f y) := List.sumByCons xs x (y => c * f y)
        _ = c * f x + c * xs.sumBy f := Eq.cong (t => c * f x + t) (Mod.sumByMulLeft xs c f)
        _ = c * (f x + xs.sumBy f) := (Mod.mulAdd c (f x) (xs.sumBy f)).flipped
        _ = c * [x, ..xs].sumBy f := Eq.cong (t => c * t) (List.sumByCons xs x f).flipped

--| Multiplying every term by `c` on the right multiplies the sum by `c`.
theorem Mod.sumByMulRight ∀ [n: Nat] (xs: List a) (c: Mod n) (f: a → Mod n): xs.sumBy (x => f x * c) = xs.sumBy f * c :=
  calc xs.sumBy (x => f x * c)
    _ = xs.sumBy (x => c * f x) := List.sumByCong xs _ _ (x => Mod.mulComm (f x) c)
    _ = c * xs.sumBy f := Mod.sumByMulLeft xs c f
    _ = xs.sumBy f * c := Mod.mulComm c (xs.sumBy f)

-- The roots-of-unity filter ---------------------------------------------------

--| The sum of `w ^ (j * k)` over `0 ..< 2 ^ (m + 1)`, when `w ^ (2 ^ m)` is
--| -1, is the sum over the first half, `a`, plus `(-1) ^ k * a`: the second
--| half's terms are the first half's times `w ^ (2 ^ m * k)`.
theorem Mod.sumPowRootHalves ∀ [n: Nat]
    (w: Mod n) (m k: Nat)
    (half: Mod.pow w (Nat.pow 2 m) = -Mod.one):
    (0 ..< Nat.pow 2 (m + 1)).sumBy (j => Mod.pow w (j * k))
      = (0 ..< Nat.pow 2 m).sumBy (j => Mod.pow w (j * k))
        + Mod.pow (-Mod.one) k * (0 ..< Nat.pow 2 m).sumBy (j => Mod.pow w (j * k)) :=
  let h := Nat.pow 2 m
  let g := (j: Nat) => Mod.pow w (j * k)
  calc (0 ..< Nat.pow 2 (m + 1)).sumBy g
    _ = (0 ..< 2 * h).sumBy g := Eq.cong (t => (0 ..< t).sumBy g) (Nat.powSucc 2 m)
    _ = (0 ..< h).sumBy g + (0 ..< h).sumBy (j => g (h + j)) := List.sumByRangeHalves g h
    _ = (0 ..< h).sumBy g + (0 ..< h).sumBy (j => Mod.pow w (h * k) * g j) :=
      Eq.cong
        (t => (0 ..< h).sumBy g + t)
        (List.sumByCong (0 ..< h) _ _ (j =>
          Eq.trans (Eq.cong (Mod.pow w) (algebra: (h + j) * k = h * k + j * k)) (Mod.powAdd w (h * k) (j * k))))
    _ = (0 ..< h).sumBy g + Mod.pow w (h * k) * (0 ..< h).sumBy g :=
      Eq.cong (t => (0 ..< h).sumBy g + t) (Mod.sumByMulLeft (0 ..< h) (Mod.pow w (h * k)) g)
    _ = (0 ..< h).sumBy g + Mod.pow (-Mod.one) k * (0 ..< h).sumBy g :=
      Eq.cong
        (t => (0 ..< h).sumBy g + t * (0 ..< h).sumBy g)
        (Eq.trans (Mod.powMul w h k) (Eq.cong (b => Mod.pow b k) half))

--| [`Mod.sumPowRootHalves`] for an even `k`: the two halves are equal.
theorem Mod.sumPowRootEven ∀ [n: Nat]
    (w: Mod n) (m q: Nat)
    (half: Mod.pow w (Nat.pow 2 m) = -Mod.one):
    (0 ..< Nat.pow 2 (m + 1)).sumBy (j => Mod.pow w (j * (2 * q)))
      = (0 ..< Nat.pow 2 m).sumBy (j => Mod.pow w (j * (2 * q)))
        + (0 ..< Nat.pow 2 m).sumBy (j => Mod.pow w (j * (2 * q))) :=
  let a := (0 ..< Nat.pow 2 m).sumBy (j => Mod.pow w (j * (2 * q)))
  Eq.trans
    (Mod.sumPowRootHalves w m (2 * q) half)
    (Eq.cong (t => a + t) (Eq.trans (Eq.cong (t => t * a) (Mod.negOnePowEven q)) (Mod.oneMul a)))

--| [`Mod.sumPowRootHalves`] for an odd `k`: the halves cancel.
theorem Mod.sumPowRootOdd ∀ [n: Nat]
    (w: Mod n) (m q: Nat)
    (half: Mod.pow w (Nat.pow 2 m) = -Mod.one):
    (0 ..< Nat.pow 2 (m + 1)).sumBy (j => Mod.pow w (j * (2 * q + 1))) = Mod.zero :=
  let a := (0 ..< Nat.pow 2 m).sumBy (j => Mod.pow w (j * (2 * q + 1)))
  calc (0 ..< Nat.pow 2 (m + 1)).sumBy (j => Mod.pow w (j * (2 * q + 1)))
    _ = a + Mod.pow (-Mod.one) (2 * q + 1) * a := Mod.sumPowRootHalves w m (2 * q + 1) half
    _ = a + -Mod.one * a := Eq.cong (t => a + t * a) (Mod.negOnePowOdd q)
    _ = a + a * -Mod.one := Eq.cong (t => a + t) (Mod.mulComm (-Mod.one) a)
    _ = a + -(a * Mod.one) := Eq.cong (t => a + t) (Mod.mulNeg a Mod.one)
    _ = a + -a := Eq.cong (t => a + -t) (Mod.mulOne a)
    _ = Mod.zero := Mod.addNeg a

--| The square of a `w` with `w ^ (2 ^ (m + 1))` equal to -1 has its
--| `2 ^ m`th power -1.
theorem Mod.powSquareHalf ∀ [n: Nat]
    (w: Mod n) (m: Nat)
    (half: Mod.pow w (Nat.pow 2 (m + 1)) = -Mod.one):
    Mod.pow (Mod.pow w 2) (Nat.pow 2 m) = -Mod.one :=
  calc Mod.pow (Mod.pow w 2) (Nat.pow 2 m)
    _ = Mod.pow w (2 * Nat.pow 2 m) := (Mod.powMul w 2 (Nat.pow 2 m)).flipped
    _ = Mod.pow w (Nat.pow 2 (m + 1)) := Eq.cong (Mod.pow w) (Nat.powSucc 2 m).flipped
    _ = -Mod.one := half

--| A sum of `w ^ (j * (2 * q))` is one of `(w ^ 2) ^ (j * q)`.
theorem Mod.sumPowSquare ∀ [n: Nat]
    (w: Mod n) (h q: Nat):
    (0 ..< h).sumBy (j => Mod.pow w (j * (2 * q))) = (0 ..< h).sumBy (j => Mod.pow (Mod.pow w 2) (j * q)) :=
  List.sumByCong (0 ..< h) _ _ (j =>
    Eq.trans (Eq.cong (Mod.pow w) (algebra: j * (2 * q) = 2 * (j * q))) (Mod.powMul w 2 (j * q)))

--| The sum over the one number `0` of `w ^ (j * k)` is 1.
theorem Mod.sumPowRootOne ∀ [n: Nat]
    (w: Mod n) (k: Nat):
    (0 ..< Nat.pow 2 0).sumBy (j => Mod.pow w (j * k)) = Mod.one :=
  calc [0].sumBy (j => Mod.pow w (j * k))
    _ = Mod.pow w (0 * k) + [].sumBy (j => Mod.pow w (j * k)) := List.sumByCons [] 0 (j => Mod.pow w (j * k))
    _ = Mod.pow w 0 + Mod.zero := Eq.cong (e => Mod.pow w e + Mod.zero) (arithmetic: 0 * k = 0)
    _ = Mod.pow w 0 := Mod.addZero (Mod.pow w 0)
    _ = Mod.one := Mod.powZero w

--| [`Mod.sumPowRootDivides`] with `k` written as a multiple of `2 ^ (m + 1)`.
theorem Mod.sumPowRootMultiple ∀ [n: Nat]
    (w: Mod n) (m t: Nat)
    (half: Mod.pow w (Nat.pow 2 m) = -Mod.one):
    (0 ..< Nat.pow 2 (m + 1)).sumBy (j => Mod.pow w (j * (2 * (t * Nat.pow 2 m)))) = Mod.ofNat (Nat.pow 2 (m + 1)) :=
  let q := t * Nat.pow 2 m
  let a := (0 ..< Nat.pow 2 m).sumBy (j => Mod.pow w (j * (2 * q)))
  let first: a = Mod.ofNat (Nat.pow 2 m) := match m with
    | Zero => Mod.sumPowRootOne w (2 * q)
    | Succ m =>
      calc a
        _ = (0 ..< Nat.pow 2 (m + 1)).sumBy (j => Mod.pow (Mod.pow w 2) (j * q)) :=
          Mod.sumPowSquare w (Nat.pow 2 (m + 1)) q
        _ = (0 ..< Nat.pow 2 (m + 1)).sumBy (j => Mod.pow (Mod.pow w 2) (j * (2 * (t * Nat.pow 2 m)))) :=
          List.sumByCong (0 ..< Nat.pow 2 (m + 1)) _ _ (j =>
            Eq.cong
              (e => Mod.pow (Mod.pow w 2) (j * e))
              (Eq.trans
                (Eq.cong (x => t * x) (Nat.powSucc 2 m))
                (algebra: t * (2 * Nat.pow 2 m) = 2 * (t * Nat.pow 2 m))))
        _ = Mod.ofNat (Nat.pow 2 (m + 1)) := Mod.sumPowRootMultiple (Mod.pow w 2) m t (Mod.powSquareHalf w m half)
  calc (0 ..< Nat.pow 2 (m + 1)).sumBy (j => Mod.pow w (j * (2 * q)))
    _ = a + a := Mod.sumPowRootEven w m q half
    _ = Mod.ofNat (Nat.pow 2 m) + Mod.ofNat (Nat.pow 2 m) := Eq.cong (x => x + x) first
    _ = Mod.ofNat (Nat.pow 2 m + Nat.pow 2 m) := (Mod.ofNatAdd (Nat.pow 2 m) (Nat.pow 2 m)).flipped
    _ = Mod.ofNat (Nat.pow 2 (m + 1)) :=
      Eq.cong Mod.ofNat (Eq.trans (algebra: Nat.pow 2 m + Nat.pow 2 m = 2 * Nat.pow 2 m) (Nat.powSucc 2 m).flipped)

--| The roots-of-unity filter, when `2 ^ (m + 1)` divides `k`: for `w` whose
--| `2 ^ m`th power is -1, the sum of `w ^ (j * k)` over `0 ..< 2 ^ (m + 1)`
--| is `2 ^ (m + 1)`, every term being 1.
--|
--| Proof idea: by induction on `m` ([`Mod.sumPowRootMultiple`]). `k` is even,
--| so the two halves of the range have equal sums, and the first half is the
--| same sum for `w ^ 2`, whose `2 ^ (m - 1)`th power is -1, at `k / 2`.
theorem Mod.sumPowRootDivides ∀ [n: Nat]
    (w: Mod n) (m k: Nat)
    (half: Mod.pow w (Nat.pow 2 m) = -Mod.one)
    (divides: Nat.divides (Nat.pow 2 (m + 1)) k = True):
    (0 ..< Nat.pow 2 (m + 1)).sumBy (j => Mod.pow w (j * k)) = Mod.ofNat (Nat.pow 2 (m + 1)) :=
  let (t, multiple) := Iff.forward (Nat.dividesIff (Nat.pow 2 (m + 1)) k) divides
  let even: k = 2 * (t * Nat.pow 2 m) :=
    Eq.trans multiple
      (Eq.trans (Eq.cong (x => t * x) (Nat.powSucc 2 m)) (algebra: t * (2 * Nat.pow 2 m) = 2 * (t * Nat.pow 2 m)))
  rewrite even then Mod.sumPowRootMultiple w m t half

--| The roots-of-unity filter, when `2 ^ (m + 1)` doesn't divide `k`: for `w`
--| whose `2 ^ m`th power is -1, the sum of `w ^ (j * k)` over
--| `0 ..< 2 ^ (m + 1)` is 0.
--|
--| Proof idea: by induction on `m`. For an odd `k` the two halves of the
--| range cancel ([`Mod.sumPowRootOdd`]). For an even `k` they are equal, and
--| the first half is the same sum for `w ^ 2` at `k / 2`, which `2 ^ m`
--| doesn't divide; at `m = 0`, `k` can't be even.
theorem Mod.sumPowRootApart ∀ [n: Nat]
    (w: Mod n) (m k: Nat)
    (half: Mod.pow w (Nat.pow 2 m) = -Mod.one)
    (apart: Nat.divides (Nat.pow 2 (m + 1)) k = False):
    (0 ..< Nat.pow 2 (m + 1)).sumBy (j => Mod.pow w (j * k)) = Mod.zero :=
  let q := k / 2
  let split := Nat.divModEq k 2
  let below := Nat.modLess k 2 (Nat.succNotZero 1)
  match parity: k % 2 with
    | Succ Zero =>
      let odd: k = 2 * q + 1 := arithmetic [split, parity]
      rewrite odd then Mod.sumPowRootOdd w m q half
    | Succ (Succ more) => Void.impossible (arithmetic [below, parity])
    | Zero =>
      let even: k = 2 * q := arithmetic [split, parity]
      match m with
        | Zero =>
          Void.impossible
            (Bool.falseNotTrue
              (Eq.trans apart.flipped
                (Iff.backward (Nat.dividesIff (Nat.pow 2 (0 + 1)) k) (Witness q (arithmetic [even])))))
        | Succ m =>
          let apartHalf: Nat.divides (Nat.pow 2 (m + 1)) q = False := match d: Nat.divides (Nat.pow 2 (m + 1)) q with
            | False => byComputing
            | True =>
              let (s, multiple) := Iff.forward (Nat.dividesIff (Nat.pow 2 (m + 1)) q) d
              Void.impossible
                (Bool.falseNotTrue
                  (Eq.trans apart.flipped
                    (Iff.backward
                      (Nat.dividesIff (Nat.pow 2 (Succ m + 1)) k)
                      (Witness s
                        (calc k
                          _ = 2 * (s * Nat.pow 2 (m + 1)) := Eq.trans even (Eq.cong (x => 2 * x) multiple)
                          _ = s * (2 * Nat.pow 2 (m + 1)) := algebra
                          _ = s * Nat.pow 2 (Succ m + 1) := Eq.cong (x => s * x) (Nat.powSucc 2 (m + 1)).flipped)))))
          let a := (0 ..< Nat.pow 2 (Succ m)).sumBy (j => Mod.pow w (j * (2 * q)))
          let first: a = Mod.zero :=
            Eq.trans
              (Mod.sumPowSquare w (Nat.pow 2 (m + 1)) q)
              (Mod.sumPowRootApart (Mod.pow w 2) m q (Mod.powSquareHalf w m half) apartHalf)
          calc (0 ..< Nat.pow 2 (Succ m + 1)).sumBy (j => Mod.pow w (j * k))
            _ = (0 ..< Nat.pow 2 (Succ m + 1)).sumBy (j => Mod.pow w (j * (2 * q))) := rewrite <- even
            _ = a + a := Mod.sumPowRootEven w (Succ m) q half
            _ = Mod.zero + Mod.zero := Eq.cong (x => x + x) first
            _ = Mod.zero := Mod.zeroAdd Mod.zero

test "Mod.sumByMulLeft" :=
  let c: Mod 7 := Mod.ofNat 3
  let f := (j: Nat) => (Mod.ofNat (j * j): Mod 7)
  (0 ..< 9).sumBy (j => c * f j) == c * (0 ..< 9).sumBy f ∧ (0 ..< 9).sumBy (j => f j * c) == (0 ..< 9).sumBy f * c

test "Mod.sumPowRootDivides and Mod.sumPowRootApart" :=
  -- 4 has order 4 modulo 17 (4 ^ 2 = 16 = -1), so it is the w for m = 1.
  let w: Mod 17 := Mod.ofNat 4
  (0 ..< 9).all (k => (0 ..< 4).sumBy (j => Mod.pow w (j * k)) == (if k % 4 == 0 then Mod.ofNat 4 else Mod.zero))
