--| The loops that count binary digits and their proofs, shared by
--| [`Nat.bitLength`] and `Float.Model.bitLength`: one halving at a time, and
--| splitting at powers of 2. A file of their own, so that `Float` doesn't load
--| Nat/Bits.sw with them.

--| Regrouping `(q * d + s) * 2 + t`, for dividing by 2 and then by `d`.
theorem Nat.regroupHalf ∀ (q d s t: Nat): (q * d + s) * 2 + t = q * (d * 2) + (s * 2 + t) := algebra

--| Halving and then dividing by `2 ^ k` is dividing by `2 ^ (k + 1)`.
theorem Nat.halfDivPow ∀ (n k: Nat): n / 2 / Nat.pow 2 k = n / Nat.pow 2 (Succ k) :=
  let power := Nat.pow 2 k
  let positive := Nat.nonzeroOfPos power (Nat.powSuccPos 1 k)
  Eq.flipped
    (Nat.divUnique n
      (Nat.pow 2 (Succ k))
      (n / 2 / power)
      (n / 2 % power * 2 + n % 2)
      (arithmetic [Nat.modLess (n / 2) power positive, Nat.modLess n 2 (Nat.succNotZero 1)])
      (calc n
        _ = n / 2 * 2 + (n % 2) := Nat.divModEq n 2
        _ = (n / 2 / Nat.pow 2 k * Nat.pow 2 k + (n / 2 % Nat.pow 2 k)) * 2 + (n % 2) :=
          Eq.cong (half => half * 2 + n % 2) (Nat.divModEq (n / 2) power)
        _ = n / 2 / Nat.pow 2 k * (Nat.pow 2 k * 2) + (n / 2 % Nat.pow 2 k * 2 + (n % 2)) :=
          Nat.regroupHalf (n / 2 / power) power (n / 2 % power) (n % 2)))

--| The number of binary digits of `n`, one halving at a time: what
--| [`Nat.bitLength`] means ([`Nat.bitLengthEqSlow`]), and how it computes a
--| number of at most 64 bits.
def Nat.bitLengthSlow (n: Nat): Nat
    decreasing n
:=
  if n ≤ 0 then 0 else Succ (Nat.bitLengthSlow (n / 2))

--| The number of binary digits of `n` (0 for 0), one halving at a time, for
--| at most `fuel` halvings.
def Nat.bitLengthFuel: (fuel: Nat) → (n: Nat) → Nat
  | Zero, _ => 0
  | Succ fuel, n => if Nat.equal n 0 then 0 else Succ (Nat.bitLengthFuel fuel (Nat.divFuel n n 2))

--| The number of binary digits of `n`, given `powers`, which are 2^width,
--| 2^(width / 2), …, 2^1: at each, the top part of `n` is split off if it
--| has one. For `n < 2^(2 × width)`, one step per power; a longer `n` is still
--| counted right, a bit at a time above that ([`Nat.bitLengthByEq`]).
@[noReceiver]
def Nat.bitLengthBy: (powers: List Nat) → (width: Nat) → (n: Nat) → Nat
  | [], _, n => Nat.bitLengthFuel n n
  | [p, ..rest], width, n =>
    let high: Nat := Nat.divFuel n n p
    if Nat.equal high 0 then Nat.bitLengthBy rest (Nat.divFuel width width 2) n
    else width + Nat.bitLengthBy rest (Nat.divFuel width width 2) high

--| A halving count splits at any width: if `n` has a part above its low `width`
--| bits, its length is `width` more than that part's.
theorem Nat.bitLengthSlowHigh ∀ (width n: Nat)
    (high: 0 < n / Nat.pow 2 width):
    Nat.bitLengthSlow n = width + Nat.bitLengthSlow (n / Nat.pow 2 width) :=
  match width with
    | Zero => rewrite Nat.divOne n then arithmetic
    | Succ width =>
      let halved: n / 2 / Nat.pow 2 width = n / Nat.pow 2 (Succ width) := Nat.halfDivPow n width
      let positive: 0 < n := match n with
        | Succ _ => arithmetic
      let rest := Nat.bitLengthSlowHigh width (n / 2) (rewrite halved then high)
      rewrite Nat.bitLengthSlow.unfold n, positive.leqFalse, rest, halved then arithmetic

--| [`Nat.bitLengthFuel`] with enough fuel is the halving count.
theorem Nat.bitLengthFuelEq ∀ (fuel n: Nat) (h: n < Nat.pow 2 fuel): Nat.bitLengthFuel fuel n = Nat.bitLengthSlow n :=
  match fuel with
    | Zero => rewrite (arithmetic: n = 0)
    | Succ fuel =>
      match z: Nat.equal n 0 with
        | True => rewrite z.read
        | False =>
          let positive: 0 < n := arithmetic [Nat.equalFalse n 0 z]
          let halved: n / 2 < Nat.pow 2 fuel :=
            Nat.divLtOfLtMul n 2 (Nat.pow 2 fuel) (rewrite <- Nat.powSucc 2 fuel then h)
          rewrite Nat.bitLengthSlow.unfold n, positive.leqFalse, Nat.bitLengthFuelEq fuel (n / 2) halved

--| `powers` are `2 ^ width`, `2 ^ (width / 2)`, …, as [`Nat.bitLengthBy`] needs them.
@[tailrec]
@[noReceiver]
def Nat.powersFit: (powers: List Nat) → (width: Nat) → Bool
  | [], _ => True
  | [p, ..rest], width => Nat.equal p (Nat.pow 2 width) ∧ Nat.powersFit rest (width / 2)

--| Splitting at powers of 2 counts as halving does.
theorem Nat.bitLengthByEq ∀ (powers: List Nat) (width n: Nat)
    (fit: Nat.powersFit powers width = True):
    Nat.bitLengthBy powers width n = Nat.bitLengthSlow n :=
  match powers with
    | [] => Nat.bitLengthFuelEq n n (Nat.ltPowTwo n)
    | [p, ..rest] =>
      let Both powFit restFit := fit
      let isPower: p = Nat.pow 2 width := powFit.read
      match z: Nat.equal (n / p) 0 with
        | True => Nat.bitLengthByEq rest (width / 2) n restFit
        | False =>
          let high: 0 < n / Nat.pow 2 width := rewrite <- isPower then (arithmetic [Nat.equalFalse (n / p) 0 z])
          rewrite Nat.bitLengthByEq rest (width / 2) (n / p) restFit, isPower, <- Nat.bitLengthSlowHigh width n high
