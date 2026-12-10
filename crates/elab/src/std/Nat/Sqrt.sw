--| The integer square root: `Nat.sqrt` rounds down, `Nat.isSquare` tells whether
--| the root is exact. Defined by the binary search of `Nat.partitionPoint`
--| (about `log2 n` squarings), and specified by `Nat.sqrtSquareLe` and
--| `Nat.ltSqrtSucc`, which pin it down (`Nat.sqrtUnique`). `Nat.triangleRoot`
--| uses it to invert triangle numbers.
-- A leaf file: it uses `arithmetic`, so nothing that loads early may import it.

--| The numbers whose square is at most `n`: the search's test.
def Nat.sqrtTest (n k: Nat): Bool := Nat.leq (k * k) n

--| The greatest `r` with `r * r ≤ n`, rounded down: `Nat.sqrt 15` is 3 and
--| `Nat.sqrt 16` is 4. It is the last number at which the test "its square is
--| at most `n`" holds, found by halving `0` up to `n + 1`.
def Nat.sqrt (n: Nat): Nat := Nat.partitionPoint 0 (n + 1) (Nat.sqrtTest n) - 1

--| Whether `n` is a perfect square, `k * k` for some `k`: `Nat.isSquare 16` is
--| `True` and `Nat.isSquare 17` is `False`.
def Nat.isSquare (n: Nat): Bool := Nat.sqrt n * Nat.sqrt n == n

test "Nat.sqrt of small numbers" :=
  Nat.sqrt 0 == 0
    ∧ Nat.sqrt 1 == 1
    ∧ Nat.sqrt 2 == 1
    ∧ Nat.sqrt 3 == 1
    ∧ Nat.sqrt 4 == 2
    ∧ Nat.sqrt 15 == 3
    ∧ Nat.sqrt 16 == 4
    ∧ Nat.sqrt 17 == 4
test "Nat.sqrt of large numbers" :=
  Nat.sqrt 1000000000000 == 1000000
    ∧ Nat.sqrt 999999999999 == 999999
    ∧ Nat.sqrt (Nat.pow 10 40) == Nat.pow 10 20
    ∧ Nat.sqrt (Nat.pow 10 40 - 1) == Nat.pow 10 20 - 1
test "Nat.isSquare" :=
  Nat.isSquare 0
    ∧ Nat.isSquare 1
    ∧ Nat.isSquare 4
    ∧ Nat.isSquare 16
    ∧ Nat.isSquare 1000000000000
    ∧ !(Nat.isSquare 2)
    ∧ !(Nat.isSquare 3)
    ∧ !(Nat.isSquare 15)
    ∧ !(Nat.isSquare 17)
    ∧ !(Nat.isSquare 999999999999)

--| A smaller number has the smaller square.
theorem Nat.squareMono ∀ (a b: Nat) (h: a ≤ b): a * a ≤ b * b :=
  arithmetic [Nat.leMulRight a b a h, Nat.leMulRight a b b h]

--| The search's test holds at 0.
theorem Nat.sqrtTestZero ∀ (n: Nat): Nat.sqrtTest n 0 = True := byComputing

--| The facts about the search's answer `found`: it is at least 1 (0 squared is
--| at most `n`), the number before it passes the test, and it is `n + 1` or
--| fails the test itself.
theorem Nat.sqrtSearch ∀ (n: Nat):
    (1 ≤ Nat.partitionPoint 0 (n + 1) (Nat.sqrtTest n))
      ∧ (Nat.sqrtTest n (Nat.partitionPoint 0 (n + 1) (Nat.sqrtTest n) - 1) = True)
      ∧ ((Nat.partitionPoint 0 (n + 1) (Nat.sqrtTest n) = n + 1)
        ∨ (Nat.sqrtTest n (Nat.partitionPoint 0 (n + 1) (Nat.sqrtTest n)) = False)) :=
  let (Both above (Both below (Both before after))) :=
    Nat.partitionPointBounds 0 (n + 1) (Nat.sqrtTest n) (arithmetic [])
  let found := Nat.partitionPoint 0 (n + 1) (Nat.sqrtTest n)
  let positive: 1 ≤ found := match isOne: Nat.leq 1 found with
    | True => isOne.read
    | False =>
      let zero: found = 0 := arithmetic [Nat.leqFalse 1 found isOne]
      match after with
        | Inl top => Void.impossible (arithmetic [top, zero])
        | Inr fails =>
          Void.impossible (Bool.falseNotTrue (Eq.trans (rewrite zero at fails).flipped (Nat.sqrtTestZero n)))
  Both positive
    (Both
      (match before with
        | Inl zero => Void.impossible (arithmetic [zero, positive])
        | Inr holds => holds)
      after)

--| `Nat.sqrt` is one below the search's answer.
theorem Nat.sqrtSucc ∀ (n: Nat): Nat.sqrt n + 1 = Nat.partitionPoint 0 (n + 1) (Nat.sqrtTest n) :=
  arithmetic [(Nat.sqrtSearch n).left]

--| The root's square is at most `n`.
theorem Nat.sqrtSquareLe ∀ (n: Nat): Nat.sqrt n * Nat.sqrt n ≤ n := (Nat.sqrtSearch n).right.left.read

--| `n` is below the square of the next number after the root.
theorem Nat.ltSqrtSucc ∀ (n: Nat): n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) :=
  rewrite Nat.sqrtSucc n then
    match (Nat.sqrtSearch n).right.right with
      | Inl top => rewrite top then arithmetic []
      | Inr fails => Nat.leqFalse _ n fails

--| Any `r` with `r * r ≤ n < (r + 1) * (r + 1)` is `Nat.sqrt n`: the two
--| bounds leave room for only one root. A smaller `r` has `r + 1` at most the
--| root, whose square is at most `n`; a larger one has the root plus one at
--| most `r`, whose square is at most `n` too.
theorem Nat.sqrtUnique ∀ (n r: Nat) (low: r * r ≤ n) (high: n < (r + 1) * (r + 1)): r = Nat.sqrt n :=
  match smaller: Nat.leq (Succ r) (Nat.sqrt n) with
    | True => Void.impossible (arithmetic [Nat.squareMono (r + 1) (Nat.sqrt n) smaller.read, Nat.sqrtSquareLe n, high])
    | False =>
      match larger: Nat.leq (Succ (Nat.sqrt n)) r with
        | True => Void.impossible (arithmetic [Nat.squareMono (Nat.sqrt n + 1) r larger.read, Nat.ltSqrtSucc n, low])
        | False => arithmetic [Nat.leqFalse (Succ r) (Nat.sqrt n) smaller, Nat.leqFalse (Succ (Nat.sqrt n)) r larger]

--| A number whose square is at most `n` is at most `Nat.sqrt n`.
theorem Nat.leSqrt ∀ (n k: Nat) (square: k * k ≤ n): k ≤ Nat.sqrt n := match larger: Nat.leq (Succ (Nat.sqrt n)) k with
  | True => Void.impossible (arithmetic [Nat.squareMono (Nat.sqrt n + 1) k larger.read, Nat.ltSqrtSucc n, square])
  | False => arithmetic [Nat.leqFalse (Succ (Nat.sqrt n)) k larger]

--| A number whose square is above `n` is above `Nat.sqrt n`.
theorem Nat.sqrtLt ∀ (n k: Nat) (above: n < k * k): Nat.sqrt n < k := match within: Nat.leq k (Nat.sqrt n) with
  | True => Void.impossible (arithmetic [Nat.squareMono k (Nat.sqrt n) within.read, Nat.sqrtSquareLe n, above])
  | False => arithmetic [Nat.leqFalse k (Nat.sqrt n) within]

--| The root of a square is the number squared.
theorem Nat.sqrtMul ∀ (k: Nat): Nat.sqrt (k * k) = k :=
  (Nat.sqrtUnique (k * k) k (Nat.leRefl (k * k)) (arithmetic [Nat.mulSucc k k])).flipped

--| When `Nat.isSquare n` holds, `Nat.sqrt n` squares to `n`.
theorem Nat.isSquareWitness ∀ (n: Nat) (square: Nat.isSquare n = True): Nat.sqrt n * Nat.sqrt n = n :=
  Nat.equalSound _ _ (Eq.trans (Nat.eqIsEqual (Nat.sqrt n * Nat.sqrt n) n).flipped square)

--| `Nat.isSquare` decides whether some `k` has `k * k = n`.
theorem Nat.isSquareIff ∀ (n: Nat): Nat.isSquare n = True ↔ ∃ (k: Nat) => k * k = n := {
  forward = square => Witness (Nat.sqrt n) (Nat.isSquareWitness n square),
  backward = has =>
    Exists.elim has (k root =>
      let rooted: Nat.sqrt n = k := rewrite root.flipped then Nat.sqrtMul k
      Eq.trans (Nat.eqIsEqual (Nat.sqrt n * Nat.sqrt n) n) (rewrite rooted, root then Nat.equalRefl n))
}

--| `3 * k` is at most `k * k + 2`: the gap is `(k - 1) * (k - 2)`, which is
--| never negative, and is 0 at `k = 1` and `k = 2`.
theorem Nat.threeMulLeSquareAddTwo ∀ (k: Nat): 3 * k ≤ k * k + 2 :=
  if big: 3 ≤ k then arithmetic [Nat.leMulRight 3 k k big]
  else if two: 2 ≤ k then arithmetic [Nat.leMulRight 2 k k two, big]
  else if one: 1 ≤ k then arithmetic [Nat.leMulRight 1 k k one, two]
  else arithmetic [one]

--| The triangle root: the greatest `k` whose triangle number `k * (k + 1) / 2`
--| is at most `n`, so `Nat.triangleRoot 5` is 2 (3 ≤ 5 < 6) and
--| `Nat.triangleRoot 6` is 3. It is the quadratic formula's root of
--| `k * (k + 1) / 2 = n`, `(√(8n + 1) - 1) / 2`, rounded down; specified by
--| `Nat.triangleRootLe` and `Nat.triangleRootOf`.
def Nat.triangleRoot (n: Nat): Nat := (Nat.sqrt (8 * n + 1) - 1) / 2

test "Nat.triangleRoot" :=
  Nat.triangleRoot 0 == 0
    ∧ Nat.triangleRoot 1 == 1
    ∧ Nat.triangleRoot 2 == 1
    ∧ Nat.triangleRoot 3 == 2
    ∧ Nat.triangleRoot 5 == 2
    ∧ Nat.triangleRoot 6 == 3
    ∧ Nat.triangleRoot 9 == 3
    ∧ Nat.triangleRoot 10 == 4
    ∧ Nat.triangleRoot 5000050000 == 100000
    ∧ Nat.triangleRoot 5000049999 == 99999

--| Halving a root of at most `8 * n + 1`, less one, gives a `k` whose
--| triangle number is at most `n`, doubled to stay in whole numbers: from
--| `root * root ≤ 8 * n + 1` and `k * 2 ≤ root - 1`, `k * k + k ≤ 2 * n`.
--| `Nat.triangleRootLe` applies it to `Nat.sqrt (8 * n + 1)`.
theorem Nat.halfRootTriangleLe ∀ (n root k: Nat)
    (below: root * root ≤ 8 * n + 1)
    (halved: k * 2 ≤ root - 1):
    k * k + k ≤ 2 * n :=
  if some: 1 ≤ root then
    let squared := Nat.squareMono (2 * k + 1) root (arithmetic [halved, some])
    let expanded: (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := algebra []
    arithmetic [squared, expanded, below]
  else
    let none: k = 0 := arithmetic [halved, some]
    rewrite none then arithmetic []

--| The triangle root's triangle number is at most `n`, doubled:
--| `k * k + k ≤ 2 * n` for `k = Nat.triangleRoot n`.
theorem Nat.triangleRootLe ∀ (n: Nat): Nat.triangleRoot n * Nat.triangleRoot n + Nat.triangleRoot n ≤ 2 * n :=
  Nat.halfRootTriangleLe n
    (Nat.sqrt (8 * n + 1))
    (Nat.triangleRoot n)
    (Nat.sqrtSquareLe (8 * n + 1))
    (Nat.divMulLe (Nat.sqrt (8 * n + 1) - 1) 2)

--| `Nat.triangleRoot` inverts triangle numbers: a number `within` past the
--| `k`-th triangle number, and short of the next (`within ≤ k`), has root `k`.
--| Doubled to stay in whole numbers, `n` is `within` past it when
--| `2 * n = k * (k + 1) + 2 * within`. Then `8 * n + 1` lies between the
--| squares of `2 * k + 1` and `2 * k + 3`, so its root, less one and halved,
--| is `k`.
theorem Nat.triangleRootOf ∀ (n k within: Nat)
    (twice: 2 * n = k * (k + 1) + 2 * within)
    (inside: within ≤ k):
    Nat.triangleRoot n = k :=
  let square: (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := algebra []
  let next: (2 * k + 3) * (2 * k + 3) = 4 * (k * (k + 1)) + 8 * k + 9 := algebra []
  let low := Nat.leSqrt (8 * n + 1) (2 * k + 1) (arithmetic [square, twice])
  let high := Nat.sqrtLt (8 * n + 1) (2 * k + 3) (arithmetic [next, twice, inside])
  Nat.divUnique
    (Nat.sqrt (8 * n + 1) - 1)
    2
    k
    (Nat.sqrt (8 * n + 1) - 1 - 2 * k)
    (arithmetic [low, high])
    (arithmetic [low])

--| A count that grows by `k + 1` at step `k` (0, 1, 3, 6, … more than it
--| started) has added the `steps`-th triangle number after `steps` steps;
--| doubled to stay in whole numbers, `2 * f steps = 2 * f 0 + steps * (steps + 1)`.
theorem Nat.growsBySuccTwice ∀ (f: Nat → Nat)
    (grows: ∀ (k: Nat) => f (Succ k) = f k + Succ k) (steps: Nat):
    2 * f steps = 2 * f 0 + steps * (steps + 1) :=
  match steps with
    | Zero => arithmetic []
    | Succ before =>
      let expanded: Succ before * (Succ before + 1) = before * (before + 1) + 2 * before + 2 := algebra []
      arithmetic [Nat.growsBySuccTwice f grows before, grows before, expanded]
