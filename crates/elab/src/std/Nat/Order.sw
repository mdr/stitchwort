--| Small facts about `≤`, `<`, `Nat.absDiff` and powers of two, each a step or
--| two from `arithmetic`. A file of its own: they need only `Nat/Arith.sw`, so
--| a program that uses one doesn't check `Nat/Bits.sw` or `Nat/Scaling.sw`.

--| Every number is below its power of two.
theorem Nat.ltPowTwo ∀ (n: Nat): n < Nat.pow 2 n := match n with
  | Zero => byComputing
  | Succ n => arithmetic [Nat.ltPowTwo n]

--| `Nat.absDiff a b` is the sum of the two differences, `(a - b) + (b - a)`.
theorem Nat.absDiffDef ∀ (a b: Nat): Nat.absDiff a b = (a - b) + (b - a) := byComputing

--| Transitivity of `≤` followed by `<`.
theorem Nat.leLessTrans ∀ (a b c: Nat) (x: a ≤ b) (y: b < c): a < c := arithmetic

--| Every natural is zero or positive.
theorem Nat.zeroOrPos ∀ (m: Nat): (m = 0) ∨ (0 < m) := match m with
  | Zero => Inl byComputing
  | Succ k => Inr byComputing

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
