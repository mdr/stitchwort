--| How many calls `Int`'s arithmetic and tests make (docs/syntax.md, "Time
--| functions"): each is a constant, whatever the integers' sizes. Comparing
--| two integers is [`Int.compareTimeAtMost`].
-- A file of its own, so that programs that never name a time function
-- don't check these.

--| Negating an integer is one call.
theorem Int.negTimeIs ∀ (x: Int): Int.neg.time x = 1 := match x with
  | OfNat Zero => byComputing
  | OfNat (Succ n) => byComputing
  | NegSucc n => byComputing

--| `Int.subNatNatFrom`, the step of `Int.subNatNat` that picks the sign,
--| takes at most 4 calls.
theorem Int.subNatNatFromTimeAtMost ∀ (m n diff: Nat): Int.subNatNatFrom.time m n diff ≤ 4 := match diff with
  | Zero => byComputing
  | Succ k => byComputing

--| Adding two integers takes at most 7 calls: the most is for a
--| non-negative and a negative, which subtract ([`Int.subNatNatFromTimeAtMost`]).
theorem Int.addTimeAtMost ∀ (x y: Int): Int.add.time x y ≤ 7 := match x, y with
  | OfNat m, OfNat n => byComputing
  | OfNat m, NegSucc n => arithmetic [Int.subNatNatFromTimeAtMost m (Succ n) (Succ n - m)]
  | NegSucc m, OfNat n => arithmetic [Int.subNatNatFromTimeAtMost n (Succ m) (Succ m - n)]
  | NegSucc m, NegSucc n => byComputing

--| Multiplying two integers takes at most 7 calls: the most is for a
--| non-negative and a negative, which negate the product.
theorem Int.mulTimeAtMost ∀ (x y: Int): Int.mul.time x y ≤ 7 := match x, y with
  | OfNat m, OfNat n => byComputing
  | OfNat m, NegSucc n => arithmetic [Int.negTimeIs (OfNat (m * Succ n))]
  | NegSucc m, OfNat n => arithmetic [Int.negTimeIs (OfNat (Succ m * n))]
  | NegSucc m, NegSucc n => byComputing

--| Deciding whether two integers are equal (`==`, `Int.decEq`) takes at
--| most 2 calls: its own, and deciding it for two numbers.
theorem Int.decEqTimeAtMost ∀ (x y: Int): Int.decEq.time x y ≤ 2 := match x, y with
  | OfNat m, OfNat n => byComputing
  | OfNat m, NegSucc n => byComputing
  | NegSucc m, OfNat n => byComputing
  | NegSucc m, NegSucc n => byComputing

--| Testing whether one integer is below another (`<` and `>`, `Int.less`)
--| takes at most 2 calls: its own, and comparing two numbers.
theorem Int.lessTimeAtMost ∀ (x y: Int): Int.less.time x y ≤ 2 := match x, y with
  | OfNat m, OfNat n => byComputing
  | OfNat m, NegSucc n => byComputing
  | NegSucc m, OfNat n => byComputing
  | NegSucc m, NegSucc n => byComputing
