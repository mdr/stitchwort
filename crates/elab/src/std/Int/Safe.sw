--| Whole numbers a JavaScript `number` holds exactly. At the JS boundary a
--| `SafeNat` or `SafeInt` is a `number`, where a `Nat` or `Int` is a `bigint`:
--| decoding checks that the input is a whole number within the bounds, and the
--| type says the same bounds hold of every value the function returns, so
--| encoding is exact. Inside Stitchwort they are ordinary records, so
--| `n.value` is the `Nat` or `Int`.
--|
--| The bounds are 2^53 - 1, the largest integer JS represents exactly (and
--| `Number.MAX_SAFE_INTEGER`), and its negation.
-- (SW-337)
-- The JS runtime's codec checks exactly these bounds, and is used only for
-- these exact declarations (by content hash): change one, and update
-- `SAFE_NAT_HASH` and `SAFE_INT_HASH` in `crates/rt/src/natives.rs` with the
-- codec.

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| A `Nat` of at most 2^53 - 1, which a JavaScript `number` holds exactly.
type SafeNat = { value: Nat, fits: value ≤ 9007199254740991 }

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| An `Int` from -(2^53 - 1) to 2^53 - 1, which a JavaScript `number` holds exactly.
type SafeInt = { value: Int, fits: Int.natAbs value ≤ 9007199254740991 }

--| `Some` of the number as a `SafeNat`, if it is small enough.
def SafeNat.ofNat (n: Nat): Option SafeNat := if h: n ≤ 9007199254740991 then Some { value = n, fits = h } else None

--| `Some` of the number as a `SafeInt`, if it is within the bounds.
def SafeInt.ofInt (n: Int): Option SafeInt :=
  if h: Int.natAbs n ≤ 9007199254740991 then Some { value = n, fits = h } else None

--| Two numbers with the same value are equal: their `fits` proofs are too,
--| being proofs that a `Bool` is `True` ([`Bool.uniqueEq`]).
theorem SafeNat.mkExt ∀ (a b: Nat)
    (p: a ≤ 9007199254740991)
    (e: a = b)
    (q: b ≤ 9007199254740991):
    ({ value = a, fits = p }: SafeNat) = { value = b, fits = q } :=
  let ext :=
    J
      (b' e' => ∀ (q': b' ≤ 9007199254740991) => ({ value = a, fits = p }: SafeNat) = { value = b', fits = q' })
      (q' =>
        J
          (r e'' => ({ value = a, fits = p }: SafeNat) = { value = a, fits = r })
          byComputing
          (Bool.uniqueEq (Nat.leq a 9007199254740991) True p q'))
      e
  ext q

theorem SafeNat.ext ∀ (i j: SafeNat) (e: i.value = j.value): i = j := match i, j with
  | { value = a, fits = p }, { value = b, fits = q } => SafeNat.mkExt a b p e q

theorem SafeInt.mkExt ∀ (a b: Int)
    (p: Int.natAbs a ≤ 9007199254740991)
    (e: a = b)
    (q: Int.natAbs b ≤ 9007199254740991):
    ({ value = a, fits = p }: SafeInt) = { value = b, fits = q } :=
  let ext :=
    J
      (b' e' =>
        ∀ (q': Int.natAbs b' ≤ 9007199254740991) => ({ value = a, fits = p }: SafeInt) = { value = b', fits = q' })
      (q' =>
        J
          (r e'' => ({ value = a, fits = p }: SafeInt) = { value = a, fits = r })
          byComputing
          (Bool.uniqueEq (Nat.leq (Int.natAbs a) 9007199254740991) True p q'))
      e
  ext q

theorem SafeInt.ext ∀ (i j: SafeInt) (e: i.value = j.value): i = j := match i, j with
  | { value = a, fits = p }, { value = b, fits = q } => SafeInt.mkExt a b p e q

--| The number as a `Nat`.
def SafeNat.toNat (n: SafeNat): Nat := n.value

--| The number as an `Int`.
def SafeInt.toInt (n: SafeInt): Int := n.value

--| `==` on numbers: equal exactly when their values are.
instance SafeNat.instDecEq: DecEq SafeNat := {
  decide = i j =>
    if h: i.value = j.value then Decidable.yes (SafeNat.ext i j h) else Decidable.no (e => h (Eq.cong (.value) e))
}

instance SafeInt.instDecEq: DecEq SafeInt := {
  decide = i j =>
    if h: i.value = j.value then Decidable.yes (SafeInt.ext i j h) else Decidable.no (e => h (Eq.cong (.value) e))
}

--| In order of their values.
instance SafeNat.instOrd: Ord SafeNat := Ord.byKey (.value) SafeNat.ext

instance SafeInt.instOrd: Ord SafeInt := Ord.byKey (.value) SafeInt.ext

--| The number itself: `"${n}"` is `5`.
instance SafeNat.instShow: Show SafeNat := Show.fromText (i => Nat.toText i.value)

instance SafeInt.instShow: Show SafeInt := Show.fromText (i => Int.toText i.value)

-- Arithmetic that stays within the bound

--| A number with a proved bound of its own, as a `SafeNat`, with no
--| `Option`: `SafeNat.ofBounded weight.grams weight.ok.right` for a weight
--| proved to be at most 30,000. The bound `k` is read from the proof, and
--| that it is at most 2^53 - 1 is found by computing it.
def SafeNat.ofBounded [k: Nat] (n: Nat) (bounded: n ≤ k) [auto small: k ≤ 9007199254740991]: SafeNat :=
  { value = n, fits = arithmetic }

--| The number, or 2^53 - 1 if it is over that: for a count, which no program
--| takes so far, with nothing to prove and no `Option`:
--| `{ found = SafeNat.capped rows.length }`. Where a number over the bound can
--| come, and must not be told as another, use [`SafeNat.ofNat`].
def SafeNat.capped (n: Nat): SafeNat := (SafeNat.ofNat n).getOr 9007199254740991

--| `Some` of the sum, or `None` if it is over 2^53 - 1.
def SafeNat.add (a b: SafeNat): Option SafeNat := SafeNat.ofNat (a.value + b.value)

--| `Some` of the product, or `None` if it is over 2^53 - 1.
def SafeNat.mul (a b: SafeNat): Option SafeNat := SafeNat.ofNat (a.value * b.value)

--| `Some` of `a` less `b`, or `None` if `b` is the larger: where `Nat`'s `-`
--| would stop at 0, this says there is no answer.
def SafeNat.sub (a b: SafeNat): Option SafeNat :=
  if b.value ≤ a.value then Some { value = a.value - b.value, fits = arithmetic } else None

--| `Some` of the numbers' total, or `None` if it is over 2^53 - 1; the total
--| of none is 0. Only the total is checked, so the order doesn't matter.
def SafeNat.sum (numbers: List SafeNat): Option SafeNat := SafeNat.ofNat (numbers.map (.value) |> .sum)

test "SafeNat.add, mul and sub" :=
  (5: SafeNat).add 7 == Some 12
    ∧ (9007199254740991: SafeNat).add 1 == None
    ∧ (3: SafeNat).mul 4 == Some 12
    ∧ (94906266: SafeNat).mul 94906266 == None
    ∧ (7: SafeNat).sub 5 == Some 2
    ∧ (5: SafeNat).sub 7 == None
test "SafeNat.sum" :=
  SafeNat.sum [1, 2, 3] == Some 6 ∧ SafeNat.sum [] == Some 0 ∧ SafeNat.sum [9007199254740991, 1] == None
test "SafeNat.capped" :=
  SafeNat.capped [1, 2, 3].length == 3
    ∧ SafeNat.capped 9007199254740991 == 9007199254740991
    ∧ SafeNat.capped 9007199254740992 == 9007199254740991
test "SafeNat.ofBounded" :=
  def light (grams: Nat): Option SafeNat := if small: grams ≤ 30000 then Some (SafeNat.ofBounded grams small) else None
  light 1200 == Some 1200 ∧ light 30001 == None
test "SafeNat's order is its values'" := (5: SafeNat) < 7 ∧ (7: SafeNat) ≤ 7 ∧ Ord.max (5: SafeNat) 7 == 7

--| A number within the bound is `Some`, of itself.
theorem SafeNat.ofNatFits ∀ (n: Nat) (fits: n ≤ 9007199254740991): SafeNat.ofNat n = Some { value = n, fits } :=
  SafeNat.ofNat.eq.ifTrue n fits

--| A number over the bound is `None`.
theorem SafeNat.ofNatNone ∀ (n: Nat) (over: 9007199254740991 < n): SafeNat.ofNat n = None :=
  SafeNat.ofNat.eq.ifFalse n arithmetic

--| What `SafeNat.ofNat` found is the number it was given.
theorem SafeNat.ofNatSome ∀ (n: Nat) (safe: SafeNat) (found: SafeNat.ofNat n = Some safe): safe.value = n :=
  if fits: n ≤ 9007199254740991 then
    let same := rewrite SafeNat.ofNatFits n fits at found then Option.someInjective found
    rewrite <- same
  else
    let none := rewrite SafeNat.ofNat.eq.ifFalse n fits at found then found
    Void.impossible (Option.noneNotSome safe none)

--| [`SafeNat.capped`] is the number itself, up to the bound.
theorem SafeNat.cappedFits ∀ (n: Nat) (fits: n ≤ 9007199254740991): (SafeNat.capped n).value = n :=
  rewrite SafeNat.ofNatFits n fits

--| [`SafeNat.capped`] of a number over the bound is the bound.
theorem SafeNat.cappedOver ∀ (n: Nat) (over: 9007199254740991 < n): (SafeNat.capped n).value = 9007199254740991 :=
  rewrite SafeNat.ofNatNone n over

--| A number with a bound of its own is the `SafeNat` that `SafeNat.ofNat`
--| finds.
theorem SafeNat.ofNatOfBounded ∀ [k: Nat] (n: Nat)
    (bounded: n ≤ k)
    (small: k ≤ 9007199254740991):
    SafeNat.ofNat n = Some (SafeNat.ofBounded n bounded [small := small]) :=
  let fits: n ≤ 9007199254740991 := arithmetic
  rewrite SafeNat.ofNatFits n fits then
    Eq.cong Some (SafeNat.ext { value = n, fits } (SafeNat.ofBounded n bounded [small := small]) byComputing)

--| A sum within the bound is `Some`, of the sum.
theorem SafeNat.addFits ∀ (a b: SafeNat)
    (fits: a.value + b.value ≤ 9007199254740991):
    a.add b = Some { value = a.value + b.value, fits } :=
  SafeNat.ofNatFits (a.value + b.value) fits

--| A sum over the bound is `None`.
theorem SafeNat.addNone ∀ (a b: SafeNat) (over: 9007199254740991 < a.value + b.value): a.add b = None :=
  SafeNat.ofNatNone (a.value + b.value) over

--| What `SafeNat.add` found is the sum.
theorem SafeNat.addSome ∀ (a b sum: SafeNat) (found: a.add b = Some sum): sum.value = a.value + b.value :=
  SafeNat.ofNatSome (a.value + b.value) sum found

--| A product within the bound is `Some`, of the product.
theorem SafeNat.mulFits ∀ (a b: SafeNat)
    (fits: a.value * b.value ≤ 9007199254740991):
    a.mul b = Some { value = a.value * b.value, fits } :=
  SafeNat.ofNatFits (a.value * b.value) fits

--| A product over the bound is `None`.
theorem SafeNat.mulNone ∀ (a b: SafeNat) (over: 9007199254740991 < a.value * b.value): a.mul b = None :=
  SafeNat.ofNatNone (a.value * b.value) over

--| What `SafeNat.mul` found is the product.
theorem SafeNat.mulSome ∀ (a b product: SafeNat) (found: a.mul b = Some product): product.value = a.value * b.value :=
  SafeNat.ofNatSome (a.value * b.value) product found

--| Taking away no more than there is gives `Some`, of the difference.
theorem SafeNat.subFits ∀ (a b: SafeNat)
    (enough: b.value ≤ a.value):
    (a.sub b).map (.value) = Some (a.value - b.value) :=
  rewrite enough

--| Taking away more than there is gives `None`.
theorem SafeNat.subNone ∀ (a b: SafeNat) (short: a.value < b.value): a.sub b = None :=
  rewrite (arithmetic: Nat.leq b.value a.value = False)

--| What `SafeNat.sub` found, with what was taken away added back, is the
--| first number; so nothing was cut off at 0.
theorem SafeNat.subSome ∀ (a b rest: SafeNat) (found: a.sub b = Some rest): rest.value + b.value = a.value :=
  if enough: b.value ≤ a.value then
    let value: (a.sub b).map (.value) = Some rest.value := rewrite found
    let same := rewrite SafeNat.subFits a b enough at value then Option.someInjective value
    arithmetic
  else
    let none := rewrite SafeNat.subNone a b arithmetic at found then found
    Void.impossible (Option.noneNotSome rest none)

--| A total within the bound is `Some`, of the total.
theorem SafeNat.sumFits ∀ (numbers: List SafeNat)
    (fits: List.sum (numbers.map (.value)) ≤ 9007199254740991):
    SafeNat.sum numbers = Some { value = List.sum (numbers.map (.value)), fits } :=
  SafeNat.ofNatFits (List.sum (numbers.map (.value))) fits

--| A total over the bound is `None`.
theorem SafeNat.sumNone ∀ (numbers: List SafeNat)
    (over: 9007199254740991 < List.sum (numbers.map (.value))):
    SafeNat.sum numbers = None :=
  SafeNat.ofNatNone (List.sum (numbers.map (.value))) over

--| What `SafeNat.sum` found is the total.
theorem SafeNat.sumSome ∀ (numbers: List SafeNat) (total: SafeNat)
    (found: SafeNat.sum numbers = Some total):
    total.value = List.sum (numbers.map (.value)) :=
  SafeNat.ofNatSome (List.sum (numbers.map (.value))) total found

--| The value of the `SafeNat` made from a number within the bound.
theorem SafeNat.ofNatValue ∀ (n: Nat) (fits: n ≤ 9007199254740991): (SafeNat.ofNat n).map (.value) = Some n :=
  rewrite SafeNat.ofNatFits n fits

--| A `SafeNat`'s value makes the same `SafeNat` again.
theorem SafeNat.ofNatOfValue ∀ (number: SafeNat): SafeNat.ofNat number.value = Some number := match number with
  | { value, fits } => SafeNat.ofNatFits value fits

--| A number within the bounds is a `SafeInt`, with that value.
theorem SafeInt.ofIntFits ∀ (n: Int)
    (fits: Int.natAbs n ≤ 9007199254740991):
    SafeInt.ofInt n = Some { value = n, fits } :=
  rewrite SafeInt.ofInt.eq.ifTrue n fits

--| The value of the `SafeInt` made from a number within the bounds.
theorem SafeInt.ofIntValue ∀ (n: Int)
    (fits: Int.natAbs n ≤ 9007199254740991):
    (SafeInt.ofInt n).map (.value) = Some n :=
  rewrite SafeInt.ofIntFits n fits

--| A `SafeInt`'s value makes the same `SafeInt` again.
theorem SafeInt.ofIntOfValue ∀ (number: SafeInt): SafeInt.ofInt number.value = Some number := match number with
  | { value, fits } => SafeInt.ofIntFits value fits
