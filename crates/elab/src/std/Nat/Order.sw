--| Small facts about `≤`, `<`, `-`, `Nat.absDiff` and powers of two, each one
--| step from `arithmetic`. A file of its own: they need only `Nat/Arith.sw`,
--| so a program that uses one doesn't check `Nat/Bits.sw` or `Nat/Scaling.sw`.

--| Every number is below its power of two.
theorem Nat.ltPowTwo ∀ (n: Nat): n < Nat.pow 2 n := match n with
  | Zero => byComputing
  | Succ n => arithmetic [Nat.ltPowTwo n]

--| `Nat.absDiff a b` is the sum of the two differences, `(a - b) + (b - a)`.
theorem Nat.absDiffDef ∀ (a b: Nat): Nat.absDiff a b = (a - b) + (b - a) := byComputing

--| Two equal halves: `x + y = z + z` and `x + y ≤ w + w` give `z ≤ w`.
theorem Nat.halfLe ∀ (x y z w: Nat) (e: x + y = z + z) (h: x + y ≤ w + w): z ≤ w := arithmetic

--| Two equal halves: `x + y = z + z` and `w + w ≤ x + y`, strictly, give `w < z`.
theorem Nat.halfLess ∀ (x y z w: Nat) (e: x + y = z + z) (h: w + w ≤ x + y) (ne: w + w ≠ x + y): w < z := arithmetic

--| A midpoint bound: `a ≤ h` and `a ≤ p - h` with `h < p` give `a + a ≤ p`.
theorem Nat.halfSpacing ∀ (a h p: Nat) (x: a ≤ h) (y: a ≤ p - h) (hp: h < p): a + a ≤ p := arithmetic

--| An order contradiction: `x ≤ t1`, `t2 < x` and `t1 ≤ t2` cannot all hold.
theorem Nat.orderAbsurd ∀ (x t1 t2: Nat) (a: x ≤ t1) (b: t2 < x) (le: t1 ≤ t2): Void := arithmetic

--| An order contradiction between `o`, `u` and `um`.
theorem Nat.capAbsurd ∀ (o u um: Nat) (a: 1 * o ≤ u * 1) (hu: u ≤ um) (hm: um < o): Void := arithmetic

--| An order contradiction in the overflow bound.
theorem Nat.overflowAbsurd ∀ (o x b: Nat) (eb: b = x * 1) (h1: 1 * o ≤ b) (h2: x < o): Void := arithmetic

--| `a ≤ b` and `b < a` cannot both hold.
theorem Nat.leLessAbsurd ∀ (a b: Nat) (x: a ≤ b) (y: b < a): Void := arithmetic

--| Transitivity of `≤` followed by `<`.
theorem Nat.leLessTrans ∀ (a b c: Nat) (x: a ≤ b) (y: b < c): a < c := arithmetic

--| From `a < b` and `b ≤ c`, `a ≤ c`.
theorem Nat.leOfLessLe ∀ (a b c: Nat) (x: a < b) (y: b ≤ c): a ≤ c := arithmetic

--| Every natural is zero or positive.
theorem Nat.zeroOrPos ∀ (m: Nat): (m = 0) ∨ (0 < m) := match m with
  | Zero => Inl byComputing
  | Succ k => Inr byComputing

--| A positive natural is nonzero.
theorem Nat.posNonzero ∀ (n: Nat) (h: 0 < n): n ≠ 0 := arithmetic

--| An `if` with a true condition takes its then branch.
theorem Nat.ifTrue ∀ (c: Bool) (x y: Nat) (h: c = True): (if c then x else y) = x := rewrite h

--| An `if` with a false condition takes its else branch.
theorem Nat.ifFalse ∀ (c: Bool) (x y: Nat) (h: c = False): (if c then x else y) = y := rewrite h

--| Adding back a subtracted part when `v ≤ u`.
theorem Nat.subAddBack ∀ (u v: Nat) (c: v ≤ u): u - v + 1 * v = 1 * u := arithmetic

--| `u - v ≤ v` when `u ≤ v + v`.
theorem Nat.subLeOf ∀ (u v: Nat) (h: u ≤ v + v): u - v ≤ v := arithmetic

--| `a + 52 < b` gives `53 + a ≤ b`.
theorem Nat.succLeOf ∀ (a b: Nat) (h: a + 52 < b): 53 + a ≤ b := arithmetic

--| A number that is both at least and at most `9218868437227405312` (the bit
--| pattern of a double infinity) is that number.
theorem Nat.atInfinity ∀ (r: Nat) (c: 9218868437227405312 ≤ r) (b: r ≤ 9218868437227405312): r = 9218868437227405312 :=
  arithmetic

--| `2^53 = 9007199254740992`.
theorem Nat.pow53: 9007199254740992 = Nat.pow 2 53 := byComputing

--| `2^n < 2^(n + 1)`.
theorem Nat.powLtDouble ∀ (n: Nat): Nat.pow 2 n < Nat.pow 2 (Succ n) := arithmetic [Nat.powSucc 2 n, Nat.powSuccPos 1 n]

--| Splitting a power of two: `2^b = 2^(b - a) * 2^a` for `a ≤ b`.
theorem Nat.powSplit ∀ (a b: Nat) (h: a ≤ b): Nat.pow 2 b = Nat.pow 2 (b - a) * Nat.pow 2 a :=
  Eq.trans (Eq.cong (Nat.pow 2) (arithmetic: b = (b - a) + a)) (Nat.powAdd 2 (b - a) a)

--| A strict inequality of powers of two reflects to the exponents.
theorem Nat.powLessReflect ∀ (a b: Nat) (h: Nat.pow 2 a < Nat.pow 2 b): a < b := match c: Nat.leq b a with
  | True => Void.impossible (arithmetic [Nat.powMono 1 b a (arithmetic)])
  | False => arithmetic

--| The distance below: `Nat.absDiff a (a + h) = h`.
theorem Nat.absDiffBelow ∀ (t a h: Nat) (split: t = a + h): Nat.absDiff a t = h :=
  rewrite Nat.absDiffDef a t then arithmetic

--| The distance above: `Nat.absDiff (a + p) (a + h) = p - h`.
theorem Nat.absDiffAbove ∀ (t a h p: Nat) (split: t = a + h) (hp: h < p): Nat.absDiff (a + p) t = p - h :=
  rewrite Nat.absDiffDef (a + p) t then arithmetic
