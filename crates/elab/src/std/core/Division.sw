--| [`Nat.div`] and [`Nat.mod`], and the order lemmas (`leTrans`,
--| `lessTrans`) that `calc` and the `Ord` laws use.
-- Loaded with the core: `Nat.div`/`mod` are operators' meanings, and
-- `Nat.leTrans` and `Nat.lessTrans` are registry built-ins for `calc`
-- (docs/proposals/prelude-slim.md §2.1).

-- Division

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| Counts how many times `divisor` fits into `n`, using `fuel` to stay structurally
--| recursive (`n` is always enough fuel when `divisor` isn't zero). It's 0 when
--| `divisor` is 0.
def Nat.divFuel: (fuel: Nat) → (n: Nat) → (divisor: Nat) → Nat
  | Zero, _, _ => 0
  | Succ fuel, n, divisor => Nat.divStep (Nat.leq divisor n) fuel n divisor

--| One step of [`Nat.divFuel`], given whether `divisor` fits into `n`: if it
--| does, one more than the count for `n - divisor`. Goals show a step as the
--| `/` it comes from.
-- The comparison is an argument, rather than `divFuel` writing
-- `if … then Succ (…) else 0`, so that a step whose comparison can't be
-- decided (`n` has an unknown part) is one call stuck on it,
-- `Nat.divStep (d <= n) …`, not an `if` holding the next step in its
-- branch. Since `x + 12345` computes to 12345 `Succ`s around `x`, the `if`
-- put 12345 nested steps into the normal form of `(x + 12345) / d`, a term
-- growing with the square of the constant (docs/proposals/division.md).
-- A zero divisor always fits, and counts as fitting no times, which makes
-- `n / 0 = 0`. The test is in the step, after the comparison, so that `0 / d`
-- is 0 and a stuck `n / d` is still one stuck comparison.
@[noReceiver]
def Nat.divStep: (fits: Bool) → (fuel: Nat) → (n: Nat) → (divisor: Nat) → Nat
  | False, _, _, _ => 0
  | True, _, _, Zero => 0
  | True, fuel, n, Succ divisor => Succ (Nat.divFuel fuel (n - Succ divisor) (Succ divisor))

--| `n / divisor`, rounded down: `17 / 5` is 3. Dividing by 0 gives 0, as in
--| Lean: `n / 0 = 0`, so that `n = (n / d) * d + n % d` holds for every `d`.
--| Lemmas that need a divisor that isn't 0 (`Nat.modLt`) take it as a hypothesis.
def Nat.div (n divisor: Nat): Nat := Nat.divFuel n n divisor

--| `n % divisor`, the remainder of `n / divisor`: `17 % 5` is 2. The
--| remainder of dividing by 0 is the number itself: `n % 0 = n`.
-- The quotient goes on the left: `*` recurses on its left argument, so
-- `(n / divisor) * 100` stays put while checking, where `100 * (n / divisor)` would
-- unfold into a hundred additions.
def Nat.mod (n divisor: Nat): Nat := n - (n / divisor) * divisor

theorem Nat.leSucc ∀ (n: Nat): n ≤ Succ n := match n with
  | Zero => byComputing
  | Succ n => Nat.leSucc n

theorem Nat.leTrans ∀ (a b c: Nat) (h1: a ≤ b) (h2: b ≤ c): a ≤ c := match a, b, c with
  | Zero, b, c => byComputing
  | Succ a, Succ b, Succ c => Nat.leTrans a b c h1 h2

theorem Nat.leRefl ∀ (n: Nat): n ≤ n := match n with
  | Zero => byComputing
  | Succ n => Nat.leRefl n

theorem Nat.lessLe ∀ (m n: Nat) (h: m < n): m ≤ n := Nat.leTrans m (Succ m) n (Nat.leSucc m) h

theorem Nat.lessTrans ∀ (m n p: Nat) (h1: m < n) (h2: n < p): m < p := Nat.leTrans (Succ m) n p h1 (Nat.lessLe n p h2)

--| A bound on either side of a sum bounds the sum. These are the steps of the
--| proofs generated for a nested type's `T.size` (an element of a list in a
--| node is smaller than the node).
theorem Nat.leAddOfLeLeft ∀ (a b c: Nat) (h: a ≤ b): a ≤ b + c := match a, b with
  | Zero, b => byComputing
  | Succ a, Succ b => Nat.leAddOfLeLeft a b c h

theorem Nat.leAddOfLeRight ∀ (a b c: Nat) (h: a ≤ c): a ≤ b + c := match b with
  | Zero => h
  | Succ b => Nat.leTrans a (b + c) (Succ (b + c)) (Nat.leAddOfLeRight a b c h) (Nat.leSucc (b + c))

-- Lexicographic order on pairs of numbers

--| `(a1, a2)` comes before `(b1, b2)`: the first number is smaller, or it's the
--| same and the second is smaller. A recursive call of a definition with
--| `decreasing (m1, m2)` needs this of its arguments' measures and the
--| parameters': written `Nat.LexLess.First h` or `Nat.LexLess.Second byComputing h`, or
--| found by `arithmetic` or `auto`.
-- (docs/proposals/well-founded-recursion.md, stage 3d)
-- (Constructors rather than lemmas: a lemma would take the numbers as
-- arguments, and `stitchwort test` would compute them, an inner recursive
-- call's result among them.)
type Nat.LexLess (a1: Nat) (a2: Nat) (b1: Nat) (b2: Nat): Prop =
  | First (first: a1 < b1)
  | Second (same: a1 = b1) (second: a2 < b2)

--| When the first number didn't get smaller, it stayed the same, so it's still
--| below the first fuel; and the second got smaller.
-- The fuel `decreasing (m1, m2)` compiles to takes these steps.
theorem Nat.lexKeepsFirst ∀ (a1 a2 b1 b2 k: Nat) (lex: Nat.LexLess a1 a2 b1 b2) (no: ¬(a1 < b1)) (h: b1 < k): a1 < k :=
  match lex with
    | Nat.LexLess.First first => (no first).impossible
    | Nat.LexLess.Second same second => J (z q => z < k) h same.flipped

theorem Nat.lexSecondLess ∀ (a1 a2 b1 b2 k: Nat)
    (lex: Nat.LexLess a1 a2 b1 b2)
    (no: ¬(a1 < b1))
    (h: b2 < Succ k):
    a2 < k :=
  match lex with
    | Nat.LexLess.First first => (no first).impossible
    | Nat.LexLess.Second same second => Nat.leTrans (Succ a2) b2 k second h

--| `Nat.LexLess` chains: before something that is before a third is before
--| the third.
theorem Nat.lexLessTrans ∀ [a1 a2 b1 b2 c1 c2: Nat]
    (first: Nat.LexLess a1 a2 b1 b2)
    (second: Nat.LexLess b1 b2 c1 c2):
    Nat.LexLess a1 a2 c1 c2 :=
  match first, second with
    | Nat.LexLess.First less, Nat.LexLess.First more =>
      Nat.LexLess.First (Nat.leTrans (Succ a1) b1 c1 less (Nat.leTrans b1 (Succ b1) c1 (Nat.leSucc b1) more))
    | Nat.LexLess.First less, Nat.LexLess.Second same more => Nat.LexLess.First (J (z q => a1 < z) less same)
    | Nat.LexLess.Second same less, Nat.LexLess.First more => Nat.LexLess.First (J (z q => z < c1) more same.flipped)
    | Nat.LexLess.Second same less, Nat.LexLess.Second same2 more =>
      Nat.LexLess.Second
        (Eq.trans same same2)
        (Nat.leTrans (Succ a2) b2 c2 less (Nat.leTrans b2 (Succ b2) c2 (Nat.leSucc b2) more))

--| `(a1, a2, a3)` comes before `(b1, b2, b3)`: the first number is smaller; or
--| it's the same and the second is smaller; or the first two are the same and
--| the third is smaller. A recursive call of a definition with `decreasing
--| (m1, m2, m3)` needs this of its arguments' measures and the parameters':
--| written `Nat.LexLess3.First h`, `Nat.LexLess3.Second byComputing h` or
--| `Nat.LexLess3.Third byComputing byComputing h`, or found by `arithmetic`
--| or `auto`.
type Nat.LexLess3 (a1: Nat) (a2: Nat) (a3: Nat) (b1: Nat) (b2: Nat) (b3: Nat): Prop =
  | First (first: a1 < b1)
  | Second (same: a1 = b1) (second: a2 < b2)
  | Third (same1: a1 = b1) (same2: a2 = b2) (third: a3 < b3)

--| When the first number didn't get smaller, it stayed the same, so it's still
--| below the first fuel.
-- The fuel `decreasing (m1, m2, m3)` compiles to takes these steps.
theorem Nat.lex3KeepsFirst ∀ (a1 a2 a3 b1 b2 b3 k: Nat)
    (lex: Nat.LexLess3 a1 a2 a3 b1 b2 b3)
    (no: ¬(a1 < b1))
    (h: b1 < k):
    a1 < k :=
  match lex with
    | Nat.LexLess3.First first => (no first).impossible
    | Nat.LexLess3.Second same second => J (z q => z < k) h same.flipped
    | Nat.LexLess3.Third same1 same2 third => J (z q => z < k) h same1.flipped

--| When the first number didn't get smaller, the other two come before the
--| others' as a pair.
theorem Nat.lex3Rest ∀ (a1 a2 a3 b1 b2 b3: Nat)
    (lex: Nat.LexLess3 a1 a2 a3 b1 b2 b3)
    (no: ¬(a1 < b1)):
    Nat.LexLess a2 a3 b2 b3 :=
  match lex with
    | Nat.LexLess3.First first => (no first).impossible
    | Nat.LexLess3.Second same second => Nat.LexLess.First second
    | Nat.LexLess3.Third same1 same2 third => Nat.LexLess.Second same2 third

--| `(a1, a2, a3, a4)` comes before `(b1, b2, b3, b4)`: the first number that
--| differs is smaller. A recursive call of a definition with `decreasing (m1,
--| m2, m3, m4)` needs this of its arguments' measures and the parameters':
--| written `Nat.LexLess4.First h`, `Nat.LexLess4.Second byComputing h`,
--| `Nat.LexLess4.Third byComputing byComputing h` or `Nat.LexLess4.Fourth
--| byComputing byComputing byComputing h`, or found by `arithmetic` or `auto`.
type Nat.LexLess4 (a1: Nat) (a2: Nat) (a3: Nat) (a4: Nat) (b1: Nat) (b2: Nat) (b3: Nat) (b4: Nat): Prop =
  | First (first: a1 < b1)
  | Second (same: a1 = b1) (second: a2 < b2)
  | Third (same1: a1 = b1) (same2: a2 = b2) (third: a3 < b3)
  | Fourth (same1: a1 = b1) (same2: a2 = b2) (same3: a3 = b3) (fourth: a4 < b4)

--| When the first number didn't get smaller, it stayed the same, so it's still
--| below the first fuel.
theorem Nat.lex4KeepsFirst ∀ (a1 a2 a3 a4 b1 b2 b3 b4 k: Nat)
    (lex: Nat.LexLess4 a1 a2 a3 a4 b1 b2 b3 b4)
    (no: ¬(a1 < b1))
    (h: b1 < k):
    a1 < k :=
  match lex with
    | Nat.LexLess4.First first => (no first).impossible
    | Nat.LexLess4.Second same second => J (z q => z < k) h same.flipped
    | Nat.LexLess4.Third same1 same2 third => J (z q => z < k) h same1.flipped
    | Nat.LexLess4.Fourth same1 same2 same3 fourth => J (z q => z < k) h same1.flipped

--| When the first number didn't get smaller, the other three come before the
--| others' as a triple.
theorem Nat.lex4Rest ∀ (a1 a2 a3 a4 b1 b2 b3 b4: Nat)
    (lex: Nat.LexLess4 a1 a2 a3 a4 b1 b2 b3 b4)
    (no: ¬(a1 < b1)):
    Nat.LexLess3 a2 a3 a4 b2 b3 b4 :=
  match lex with
    | Nat.LexLess4.First first => (no first).impossible
    | Nat.LexLess4.Second same second => Nat.LexLess3.First second
    | Nat.LexLess4.Third same1 same2 third => Nat.LexLess3.Second same2 third
    | Nat.LexLess4.Fourth same1 same2 same3 fourth => Nat.LexLess3.Third same2 same3 fourth
