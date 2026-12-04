--| Roots of polynomials over `Mod p`, with a polynomial written as its list of
--| coefficients, highest power first, and evaluated by Horner's rule
--| ([`Mod.evalPoly`]). Lagrange's bound ([`Mod.rootsBound`]): a polynomial of
--| degree `d` has at most `d` roots in a prime modulus. From it, `x ^ e = 1`
--| has at most `e` roots ([`Mod.powRootsBound`]), and an odd prime has a
--| number whose power `(p - 1) / 2` is -1 ([`Mod.existsPowHalfNegOne`]).
-- No polynomial type: Lagrange's bound needs only evaluation and division by
-- `x - a`, and a real polynomial type would need a normal form and the ring
-- operations (docs/proposals/number-theory.md, §4).

--| The value at `x` of the polynomial with these coefficients, highest power first (Horner's rule).
def Mod.evalPoly [n: Nat] (x: Mod n) (coefficients: List (Mod n)): Mod n :=
  coefficients.foldLeft Mod.zero (sum c => sum * x + c)

test "Mod.evalPoly" :=
  -- 2x² + 3x + 4 at x = 5 is 69, which is 6 modulo 7.
  Mod.evalPoly (Mod.ofNat 5: Mod 7) [Mod.ofNat 2, Mod.ofNat 3, Mod.ofNat 4] == Mod.ofNat 6
    ∧ Mod.evalPoly (Mod.ofNat 5: Mod 7) [] == Mod.zero

--| Dividing by `x - a` (synthetic division): `Mod.divideRoot a lead rest` is
--| the quotient of `[lead, ..rest]`, as long as `rest`, with the same leading
--| coefficient ([`Mod.evalPolyDivide`]). Its coefficients are the Horner sums
--| at `a` along the way, `acc` being the sum so far; the last sum, the
--| remainder, is the value at `a`.
def Mod.divideRoot [n: Nat] (a acc: Mod n) (coefficients: List (Mod n)): List (Mod n) := match coefficients with
  | [] => []
  | [c, ..rest] => [acc, ..Mod.divideRoot a (acc * a + c) rest]

test "Mod.divideRoot" :=
  -- x² - 1 is (x - 1) * (x + 1).
  Mod.divideRoot (Mod.one: Mod 7) Mod.one [Mod.zero, -Mod.one] == [Mod.one, Mod.one]

theorem Mod.lengthDivideRoot ∀ [n: Nat]
    (a acc: Mod n)
    (coefficients: List (Mod n)):
    List.length (Mod.divideRoot a acc coefficients) = List.length coefficients :=
  match coefficients with
    | [] => byComputing
    | [c, ..rest] => Eq.cong Succ (Mod.lengthDivideRoot a (acc * a + c) rest)

--| The ring identity behind one step of [`Mod.evalDivideRoot`].
theorem Mod.hornerStep ∀ [n: Nat]
    (x a w v c: Mod n):
    ((x + -a) * w + v) * x + c = (x + -a) * (w * x + v) + (v * a + c) :=
  let cancel: (x + -a) * v + (v * a + c) = v * x + c := calc (x + -a) * v + (v * a + c)
    _ = ((x + -a) * v + v * a) + c := Eq.flipped (Mod.addAssoc ((x + -a) * v) (v * a) c)
    _ = ((x * v + -a * v) + v * a) + c := Eq.cong (t => (t + v * a) + c) (Mod.addMul x (-a) v)
    _ = ((x * v + -(v * a)) + v * a) + c :=
      Eq.cong (t => ((x * v + t) + v * a) + c) (Eq.trans (Mod.mulComm (-a) v) (Mod.mulNeg v a))
    _ = (x * v + (-(v * a) + v * a)) + c := Eq.cong (t => t + c) (Mod.addAssoc (x * v) (-(v * a)) (v * a))
    _ = (x * v + Mod.zero) + c :=
      Eq.cong (t => (x * v + t) + c) (Eq.trans (Mod.addComm (-(v * a)) (v * a)) (Mod.addNeg (v * a)))
    _ = v * x + c := Eq.cong (t => t + c) (Eq.trans (Mod.addZero (x * v)) (Mod.mulComm x v))
  Eq.flipped
    (calc (x + -a) * (w * x + v) + (v * a + c)
      _ = ((x + -a) * (w * x) + (x + -a) * v) + (v * a + c) :=
        Eq.cong (t => t + (v * a + c)) (Mod.mulAdd (x + -a) (w * x) v)
      _ = (x + -a) * (w * x) + ((x + -a) * v + (v * a + c)) :=
        Mod.addAssoc ((x + -a) * (w * x)) ((x + -a) * v) (v * a + c)
      _ = (x + -a) * (w * x) + (v * x + c) := Eq.cong (t => (x + -a) * (w * x) + t) cancel
      _ = ((x + -a) * w) * x + (v * x + c) := Eq.cong (t => t + (v * x + c)) (Mod.mulAssoc (x + -a) w x).flipped
      _ = (((x + -a) * w) * x + v * x) + c := Eq.flipped (Mod.addAssoc (((x + -a) * w) * x) (v * x) c)
      _ = ((x + -a) * w + v) * x + c := Eq.cong (t => t + c) (Mod.addMul ((x + -a) * w) v x).flipped)

--| The division identity, for Horner sums part way through: if the sum at
--| `x` so far is `(x - a) * w + v`, with `w` the quotient's sum at `x` and `v`
--| the sum at `a`, that stays so to the end.
theorem Mod.evalDivideRoot ∀ [n: Nat]
    (x a w v: Mod n)
    (coefficients: List (Mod n)):
    coefficients.foldLeft ((x + -a) * w + v) (sum c => sum * x + c)
      = (x + -a) * (Mod.divideRoot a v coefficients).foldLeft w (sum c => sum * x + c)
        + coefficients.foldLeft v (sum c => sum * a + c) :=
  match coefficients with
    | [] => byComputing
    | [c, ..rest] => rewrite Mod.hornerStep x a w v c then Mod.evalDivideRoot x a (w * x + v) (v * a + c) rest

--| A polynomial of degree 0 is the constant `lead`.
theorem Mod.evalPolyConstant ∀ [n: Nat] (x lead: Mod n): x.evalPoly [lead] = lead := calc x.evalPoly [lead]
  _ = Mod.zero * x + lead := byComputing
  _ = Mod.zero + lead := Eq.cong (t => t + lead) (Mod.zeroMul x)
  _ = lead := Mod.zeroAdd lead

--| A polynomial is `x - a` times its quotient plus its value at `a`: by
--| [`Mod.evalDivideRoot`], started with the quotient's sum 0 and both sums
--| at `lead`.
theorem Mod.evalPolyDivide ∀ [n: Nat]
    (x a lead: Mod n)
    (rest: List (Mod n)):
    x.evalPoly [lead, ..rest] = (x + -a) * x.evalPoly (Mod.divideRoot a lead rest) + a.evalPoly [lead, ..rest] :=
  let start: Mod.zero * x + lead = (x + -a) * Mod.zero + lead := calc Mod.zero * x + lead
    _ = lead := Mod.evalPolyConstant x lead
    _ = Mod.zero + lead := Eq.flipped (Mod.zeroAdd lead)
    _ = (x + -a) * Mod.zero + lead := Eq.cong (t => t + lead) (Mod.mulZero (x + -a)).flipped
  calc x.evalPoly [lead, ..rest]
    _ = rest.foldLeft (Mod.zero * x + lead) (sum c => sum * x + c) := byComputing
    _ = rest.foldLeft ((x + -a) * Mod.zero + lead) (sum c => sum * x + c) :=
      Eq.cong (t => rest.foldLeft t (sum c => sum * x + c)) start
    _ = (x + -a) * x.evalPoly (Mod.divideRoot a lead rest) + rest.foldLeft lead (sum c => sum * a + c) :=
      Mod.evalDivideRoot x a Mod.zero lead rest
    _ = (x + -a) * x.evalPoly (Mod.divideRoot a lead rest)
        + rest.foldLeft (Mod.zero * a + lead) (sum c => sum * a + c) :=
      Eq.cong
        (t => (x + -a) * x.evalPoly (Mod.divideRoot a lead rest) + rest.foldLeft t (sum c => sum * a + c))
        (Mod.evalPolyConstant a lead).flipped
    _ = (x + -a) * x.evalPoly (Mod.divideRoot a lead rest) + a.evalPoly [lead, ..rest] := byComputing

--| Lagrange: a polynomial of degree `d` over a prime field has at most `d` roots.
--| The polynomial is `lead` then `rest`, so its degree is `rest.length`, and
--| `lead` other than 0 says so (Mathlib's `Polynomial.card_roots'`). By
--| induction on the roots: the first root `a` divides out
--| ([`Mod.evalPolyDivide`]), and every other root `b` is a root of the
--| quotient, since `(b - a) * q(b)` is 0 and `b - a` isn't ([`Mod.mulEqZero`]).
theorem Mod.rootsBound ∀ [p: Nat]
    (prime: Nat.Prime p)
    (lead: Mod p)
    (rest roots: List (Mod p))
    (nonzero: lead ≠ Mod.zero)
    (distinct: List.Distinct roots)
    (isRoot: ∀ (r ∈ roots) => r.evalPoly [lead, ..rest] = Mod.zero):
    roots.length ≤ rest.length :=
  match roots, distinct with
    | [], _ => Nat.zeroLe rest.length
    | [a, ..others], Both out apart =>
      let atA: a.evalPoly [lead, ..rest] = Mod.zero := isRoot a (Inl byComputing)
      match rest with
        | [] => Void.impossible (nonzero (Eq.trans (Mod.evalPolyConstant a lead).flipped atA))
        | [c, ..tail] =>
          let quotient: List (Mod p) := [lead, ..Mod.divideRoot a (lead * a + c) tail]
          let onQuotient: ∀ (b ∈ others) => b.evalPoly quotient = Mod.zero := b member =>
            let product: (b + -a) * b.evalPoly quotient = Mod.zero := calc (b + -a) * b.evalPoly quotient
              _ = (b + -a) * b.evalPoly quotient + Mod.zero := Eq.flipped (Mod.addZero ((b + -a) * b.evalPoly quotient))
              _ = (b + -a) * b.evalPoly quotient + a.evalPoly [lead, c, ..tail] :=
                Eq.cong (t => (b + -a) * b.evalPoly quotient + t) atA.flipped
              _ = b.evalPoly [lead, c, ..tail] := Eq.flipped (Mod.evalPolyDivide b a lead [c, ..tail])
              _ = Mod.zero := isRoot b (Inr member)
            match Mod.mulEqZero prime (b + -a) (b.evalPoly quotient) product with
              | Inl same =>
                let back: b = a := Eq.trans (Mod.eqNegOfAddEqZero b (-a) same) (Mod.negNeg a)
                Void.impossible (out (rewrite back at member))
              | Inr zero => zero
          let below := Mod.rootsBound prime lead (Mod.divideRoot a (lead * a + c) tail) others nonzero apart onQuotient
          arithmetic [below, Mod.lengthDivideRoot a (lead * a + c) tail]

--| Horner's rule over `k` zero coefficients multiplies the sum so far by `x ^ k`.
theorem Mod.foldLeftZeros ∀ [n: Nat]
    (x acc: Mod n) (k: Nat):
    (List.replicate k Mod.zero).foldLeft acc (sum c => sum * x + c) = acc * Mod.pow x k :=
  match k with
    | Zero =>
      calc acc
        _ = acc * Mod.one := Eq.flipped (Mod.mulOne acc)
        _ = acc * Mod.pow x 0 := Eq.cong (t => acc * t) (Mod.powZero x).flipped
    | Succ k =>
      calc (List.replicate k Mod.zero).foldLeft (acc * x + Mod.zero) (sum c => sum * x + c)
        _ = (acc * x + Mod.zero) * Mod.pow x k := Mod.foldLeftZeros x (acc * x + Mod.zero) k
        _ = (acc * x) * Mod.pow x k := Eq.cong (t => t * Mod.pow x k) (Mod.addZero (acc * x))
        _ = acc * (x * Mod.pow x k) := Mod.mulAssoc acc x (Mod.pow x k)
        _ = acc * Mod.pow x (Succ k) := Eq.cong (t => acc * t) (Mod.powSuccStep x k).flipped

--| `x ^ e - 1` as coefficients: `1`, then `e - 1` zeros, then `-1`.
theorem Mod.evalPowSubOne ∀ [n: Nat]
    (x: Mod n) (k: Nat):
    x.evalPoly [Mod.one, ..(List.replicate k Mod.zero ++ [-Mod.one])] = Mod.pow x (Succ k) + -Mod.one :=
  let f := (sum c: Mod n) => sum * x + c
  calc x.evalPoly [Mod.one, ..(List.replicate k Mod.zero ++ [-Mod.one])]
    _ = (List.replicate k Mod.zero ++ [-Mod.one]).foldLeft (Mod.zero * x + Mod.one) f := byComputing
    _ = (List.replicate k Mod.zero ++ [-Mod.one]).foldLeft Mod.one f :=
      Eq.cong (t => (List.replicate k Mod.zero ++ [-Mod.one]).foldLeft t f) (Mod.evalPolyConstant x Mod.one)
    _ = [-Mod.one].foldLeft ((List.replicate k Mod.zero).foldLeft Mod.one f) f :=
      List.foldLeftAppend (List.replicate k Mod.zero) Mod.one [-Mod.one] f
    _ = (Mod.one * Mod.pow x k) * x + -Mod.one := Eq.cong (t => t * x + -Mod.one) (Mod.foldLeftZeros x Mod.one k)
    _ = Mod.pow x k * x + -Mod.one := Eq.cong (t => t * x + -Mod.one) (Mod.oneMul (Mod.pow x k))
    _ = x * Mod.pow x k + -Mod.one := Eq.cong (t => t + -Mod.one) (Mod.mulComm (Mod.pow x k) x)
    _ = Mod.pow x (Succ k) + -Mod.one := Eq.cong (t => t + -Mod.one) (Mod.powSuccStep x k).flipped

--| `x ^ e = 1` has at most `e` roots in a prime modulus, for `e` at least 1
--| (Mathlib's `Polynomial.card_nthRoots`): they are roots of `x ^ e - 1`
--| ([`Mod.evalPowSubOne`]), so [`Mod.rootsBound`].
theorem Mod.powRootsBound ∀ [p: Nat]
    (prime: Nat.Prime p) (e: Nat)
    (roots: List (Mod p))
    (positive: 1 ≤ e)
    (distinct: List.Distinct roots)
    (isRoot: ∀ (r ∈ roots) => Mod.pow r e = Mod.one):
    roots.length ≤ e :=
  match e with
    | Succ k =>
      let rest := List.replicate k Mod.zero ++ [-Mod.one]
      let allRoots: ∀ (r ∈ roots) => r.evalPoly [Mod.one, ..rest] = Mod.zero := r member =>
        calc r.evalPoly [Mod.one, ..rest]
          _ = Mod.pow r (Succ k) + -Mod.one := Mod.evalPowSubOne r k
          _ = Mod.one + -Mod.one := Eq.cong (t => t + -Mod.one) (isRoot r member)
          _ = Mod.zero := Mod.addNeg Mod.one
      let bound := Mod.rootsBound prime Mod.one rest roots (Mod.oneNeZero prime) distinct allRoots
      arithmetic [bound, List.lengthAppend (List.replicate k Mod.zero) [-Mod.one], List.lengthReplicate Mod.zero k]

--| An odd prime `p` has a number `g` from 2 to `p - 1` whose power
--| `(p - 1) / 2` is -1: a number that isn't a square (Mathlib's
--| `FiniteField.exists_nonsquare` with `ZMod.euler_criterion`), stated with
--| the power. The `p - 1` numbers other than 0 can't all be roots of
--| `x ^ ((p - 1) / 2) = 1` ([`Mod.powRootsBound`]), so a search finds one that
--| isn't. Its square is 1 by Fermat ([`Mod.powPrimeSubOne`]), so it is -1
--| ([`Mod.squareEqOne`]).
theorem Mod.existsPowHalfNegOne ∀ [p: Nat]
    (prime: Nat.Prime p)
    (odd: p ≠ 2):
    ∃ (g: Nat) => 2 ≤ g ∧ g < p ∧ Mod.pow (Mod.ofNat g: Mod p) ((p - 1) / 2) = -Mod.one :=
  let half := (p - 1) / 2
  let notEven: p % 2 ≠ 0 := even =>
    let divides: Nat.divides 2 p = True := rewrite Nat.dividesMod 2 p, even
    match prime.right 2 divides with
      | Inl one => arithmetic [one]
      | Inr two => odd two.flipped
  let halves: half + half = p - 1 := arithmetic [prime.left, notEven]
  let lengthNonzeros: List.length (Mod.nonzeros: List (Mod p)) = p - 1 := rewrite Mod.lengthNonzeros
  match found: (Mod.nonzeros: List (Mod p)).find ((g: Mod p) => Mod.pow g half != Mod.one) with
    | None =>
      let all: ∀ (r ∈ Mod.nonzeros) => Mod.pow r half = Mod.one := r member =>
        match differs: Mod.pow r half != Mod.one with
          | True =>
            Void.impossible
              (List.findNoneNotMem Mod.nonzeros ((g: Mod p) => Mod.pow g half != Mod.one) r differs member found)
          | False => DecEq.neFalse (Mod.pow r half) Mod.one differs
      let bound :=
        Mod.powRootsBound prime half Mod.nonzeros (arithmetic [prime.left, odd, halves]) Mod.distinctNonzeros all
      Void.impossible (arithmetic [bound, lengthNonzeros, halves, prime.left, odd])
    | Some g =>
      let (passes, member) := List.findSome Mod.nonzeros ((g: Mod p) => Mod.pow g half != Mod.one) g found
      let notOne: Mod.pow g half ≠ Mod.one := DecEq.neTrue passes
      let nonzero: g ≠ Mod.zero := (Mod.memNonzeros g).forward member
      let square: Mod.pow g half * Mod.pow g half = Mod.one := calc Mod.pow g half * Mod.pow g half
        _ = Mod.pow g (half + half) := Eq.flipped (Mod.powAdd g half half)
        _ = Mod.pow g (p - 1) := Eq.cong (t => Mod.pow g t) halves
        _ = Mod.one := Mod.powPrimeSubOne prime g nonzero
      let negOne: Mod.pow g half = -Mod.one := match Mod.squareEqOne prime (Mod.pow g half) square with
        | Inl one => Void.impossible (notOne one)
        | Inr neg => neg
      let oneValue: (Mod.one: Mod p).value = 1 := calc (Mod.one: Mod p).value
        _ = 1 % Mod.size p := Mod.valueOfNat 1
        _ = 1 := Nat.modSmall 1 (Mod.size p) (arithmetic [prime.left])
      let notOneValue: g.value ≠ 1 := isOne =>
        notOne (rewrite Mod.ext g Mod.one (Eq.trans isOne oneValue.flipped) then Mod.onePow half)
      let below: g.value < p := rewrite <- Mod.sizePrime prime then g.isLt
      (g.value, arithmetic [Mod.valueNeZero g nonzero, notOneValue], below, rewrite Mod.ofNatValue g then negOne)
