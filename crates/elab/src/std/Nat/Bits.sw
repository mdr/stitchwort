--| Bitwise operations on `Nat`: shifting right and left, testing a bit, and
--| XOR, AND and OR, with the lemmas that relate them to division by powers
--| of 2 and to each bit.

--| `n` shifted right by `count` bits: `n / 2 ^ count` ([`Nat.shiftRightDiv`]),
--| in at most one step per bit of `n`.
@[tailrec]
def Nat.shiftRight: (n: Nat) → (count: Nat) → Nat
  | Zero, _ => 0
  | Succ n, Zero => Succ n
  | Succ n, Succ count => Nat.shiftRight (Succ n / 2) count

theorem Nat.shiftRightNone ∀ (n: Nat): Nat.shiftRight n 0 = n := match n with | Zero | Succ _ => byComputing

theorem Nat.shiftRightSucc ∀ (n count: Nat): Nat.shiftRight n (Succ count) = Nat.shiftRight (n / 2) count :=
  match n with | Zero | Succ _ => byComputing

theorem Nat.shiftRightDiv ∀ (n count: Nat): Nat.shiftRight n count = n / Nat.pow 2 count := match count with
  | Zero => rewrite Nat.shiftRightNone n then Eq.flipped (Nat.divOne n)
  | Succ count => rewrite Nat.shiftRightSucc n count, Nat.shiftRightDiv (n / 2) count then Nat.halfDivPow n count

--| [`Nat.bitLength`] of a long `n`: squares `power`, which is `2 ^ width`, until
--| it passes `n`, keeping the earlier ones, then splits `n` at each of them
--| ([`Nat.bitLengthBy`]). Starts at `width` 1, `power` 2 and no `powers`.
@[tailrec]
def Nat.bitLengthSquaring: (fuel: Nat) → (n: Nat) → (width: Nat) → (power: Nat) → (powers: List Nat) → Nat
  | Zero, n, width, _, powers => Nat.bitLengthBy powers (width / 2) n
  | Succ fuel, n, width, power, powers =>
    if power ≤ n then Nat.bitLengthSquaring fuel n (width * 2) (power * power) [power, ..powers]
    else Nat.bitLengthBy powers (width / 2) n

--| The number of binary digits of `n`, 0 for 0: the number of halvings it takes
--| to reach 0 ([`Nat.bitLengthSome`]). It is the smallest `k` with `n < 2 ^ k`
--| ([`Nat.ltPowBitLength`], [`Nat.bitLengthLeOfLt`]), so `Nat.bitLength 255` is 8 and
--| `Nat.bitLength 256` is 9. A number of at most 64 bits is halved, a step per
--| bit; a longer one is split at powers of 2, a few steps for each doubling of
--| its length.
-- Split on the size first, so that for an unknown `n` it stays a call.
def Nat.bitLength (n: Nat): Nat := Nat.bitLengthWhen (Nat.leq n 18446744073709551615) n

--| [`Nat.bitLength`], given whether `n` is below `2 ^ 64`.
@[noReceiver]
def Nat.bitLengthWhen: (small: Bool) → (n: Nat) → Nat
  | True, n => Nat.bitLengthSlow n
  | False, n => Nat.bitLengthSquaring (fuel := 64) n (width := 1) (power := 2) []

--| Every `fuel` gives the halving count, so long as `power` and `powers` are the
--| powers of 2 that `width` says they are.
--|
--| Proof idea: by induction on `fuel`; where the fuel runs out, or `power` passes
--| `n`, [`Nat.bitLengthByEq`] finishes, and each squaring keeps the powers' shape.
theorem Nat.bitLengthSquaringEq ∀ (fuel n width power: Nat) (powers: List Nat)
    (isPower: power = Nat.pow 2 width)
    (fit: Nat.powersFit powers (width / 2) = True):
    Nat.bitLengthSquaring fuel n width power powers = Nat.bitLengthSlow n :=
  match fuel with
    | Zero => Nat.bitLengthByEq powers (width / 2) n fit
    | Succ fuel =>
      match passed: Nat.leq power n with
        | False => Nat.bitLengthByEq powers (width / 2) n fit
        | True =>
          let doubled: width * 2 / 2 = width := arithmetic
          let squared: power * power = Nat.pow 2 (width * 2) :=
            rewrite isPower, (arithmetic: width * 2 = width + width), Nat.powAdd 2 width width
          let kept: Nat.powersFit [power, ..powers] (width * 2 / 2) = True := rewrite doubled then Both isPower fit
          Nat.bitLengthSquaringEq fuel n (width * 2) (power * power) [power, ..powers] squared kept

theorem Nat.bitLengthEqSlow ∀ (n: Nat): Nat.bitLength n = Nat.bitLengthSlow n :=
  match small: Nat.leq n 18446744073709551615 with
    | True => byComputing
    | False => Nat.bitLengthSquaringEq 64 n 1 2 [] byComputing byComputing

theorem Nat.bitLengthZero ∀ (n: Nat) (none: n ≤ 0): Nat.bitLength n = 0 :=
  rewrite Nat.bitLengthEqSlow n, Nat.bitLengthSlow.unfold n, none

theorem Nat.bitLengthSome ∀ (n: Nat) (some: 0 < n): Nat.bitLength n = Succ (Nat.bitLength (n / 2)) :=
  rewrite Nat.bitLengthEqSlow n, Nat.bitLengthEqSlow (n / 2), Nat.bitLengthSlow.unfold n, some.leqFalse

--| A number is below 2 to its own bit length.
theorem Nat.ltPowBitLength ∀ (n: Nat): n < Nat.pow 2 (Nat.bitLength n)
    decreasing n
:=
  match some: Nat.leq n 0 with
    | True => rewrite Nat.bitLengthZero n some, (arithmetic: n = 0)
    | False =>
      rewrite Nat.bitLengthSome n some.read then
        arithmetic [
          Nat.ltPowBitLength (n / 2),
          Nat.powSucc 2 (Nat.bitLength (n / 2)),
          Nat.divModEq n 2,
          Nat.modLess n 2 (Nat.succNotZero 1)
        ]

--| A number below `2 ^ k` has a bit length of at most `k`.
theorem Nat.bitLengthLeOfLt ∀ (n k: Nat) (h: n < Nat.pow 2 k): Nat.bitLength n ≤ k
    decreasing n
:=
  match some: Nat.leq n 0 with
    | True => rewrite Nat.bitLengthZero n some then arithmetic
    | False =>
      match k with
        | Zero => arithmetic [Nat.leqFalse n 0 some]
        | Succ k =>
          rewrite Nat.bitLengthSome n some.read then
            arithmetic [
              Nat.bitLengthLeOfLt
                (n / 2)
                k
                (arithmetic [Nat.powSucc 2 k, Nat.divModEq n 2, Nat.modLess n 2 (Nat.succNotZero 1)])
            ]

--| A positive number is at least 2 to one less than its bit length.
theorem Nat.powBitLengthLe ∀ (n: Nat) (positive: 0 < n): Nat.pow 2 (Nat.bitLength n - 1) ≤ n
    decreasing n
:=
  rewrite Nat.bitLengthSome n positive then
    match half: Nat.leq (n / 2) 0 with
      | True => rewrite Nat.bitLengthZero (n / 2) half then arithmetic
      | False =>
        let below := Nat.powBitLengthLe (n / 2) (Nat.leqFalse (n / 2) 0 half)
        let split := Nat.bitLengthSome (n / 2) half.read
        let step := Nat.powSucc 2 (Nat.bitLength (n / 2 / 2))
        rewrite split at below then rewrite split then arithmetic [Nat.divModEq n 2]

test "Nat.bitLength" :=
  Nat.bitLength 0 == 0
    ∧ Nat.bitLength 1 == 1
    ∧ Nat.bitLength 2 == 2
    ∧ Nat.bitLength 3 == 2
    ∧ Nat.bitLength 4 == 3
    ∧ Nat.bitLength 255 == 8
    ∧ Nat.bitLength 256 == 9
    ∧ Nat.bitLength (Nat.pow 2 64 - 1) == 64
    ∧ Nat.bitLength (Nat.pow 2 64) == 65
    ∧ Nat.bitLength (Nat.pow 2 10000) == 10001
    ∧ Nat.bitLength (Nat.pow 2 100000 - 1) == 100000
    ∧ Nat.bitLength (Nat.pow 2 100000) == 100001
    ∧ Nat.bitLength (Nat.pow 2 100000 + 1) == 100001
    ∧ Nat.log2 (Nat.pow 2 100000) == 100000

--| The smallest `k` with `n ≤ 2 ^ k` ([`Nat.lePowCeilLog2`], [`Nat.ceilLog2LeOfLe`]),
--| the number of levels of a binary tree with `n` leaves: 0 for 0 and 1, and 3 for 5 to 8.
def Nat.ceilLog2 (n: Nat): Nat := Nat.bitLength (n - 1)

--| A number is at most 2 to its ceiling log.
theorem Nat.lePowCeilLog2 ∀ (n: Nat): n ≤ Nat.pow 2 (Nat.ceilLog2 n) := arithmetic [Nat.ltPowBitLength (n - 1)]

--| The ceiling log is the smallest exponent: if `n ≤ 2 ^ k` then `Nat.ceilLog2 n ≤ k`.
theorem Nat.ceilLog2LeOfLe ∀ (n k: Nat) (h: n ≤ Nat.pow 2 k): Nat.ceilLog2 n ≤ k :=
  Nat.bitLengthLeOfLt (n - 1) k (arithmetic [Nat.powSuccPos 1 k])

test "Nat.ceilLog2" :=
  Nat.ceilLog2 0 == 0
    ∧ Nat.ceilLog2 1 == 0
    ∧ Nat.ceilLog2 2 == 1
    ∧ Nat.ceilLog2 3 == 2
    ∧ Nat.ceilLog2 4 == 2
    ∧ Nat.ceilLog2 5 == 3
    ∧ Nat.ceilLog2 (Nat.pow 2 64) == 64
    ∧ Nat.ceilLog2 (Nat.pow 2 64 + 1) == 65

--| The smallest power of 2 that is at least `n`, with 0 going to 1 (the size an
--| FFT pads its input to): `Nat.nextPowerOfTwo 40000` is 65536, and a power of 2
--| stays itself.
def Nat.nextPowerOfTwo (n: Nat): Nat := Nat.pow 2 (Nat.ceilLog2 n)

--| The next power of 2 is at least `n`.
theorem Nat.leNextPowerOfTwo ∀ (n: Nat): n ≤ Nat.nextPowerOfTwo n := Nat.lePowCeilLog2 n

test "Nat.nextPowerOfTwo" :=
  Nat.nextPowerOfTwo 0 == 1
    ∧ Nat.nextPowerOfTwo 1 == 1
    ∧ Nat.nextPowerOfTwo 2 == 2
    ∧ Nat.nextPowerOfTwo 3 == 4
    ∧ Nat.nextPowerOfTwo 4 == 4
    ∧ Nat.nextPowerOfTwo 5 == 8
    ∧ Nat.nextPowerOfTwo 40000 == 65536
    ∧ Nat.nextPowerOfTwo 65536 == 65536
    ∧ Nat.nextPowerOfTwo 65537 == 131072

--| The bits of `n` reversed onto the end of `acc`, one `width` step at a time: the
--| accumulator form of `Nat.reverseBits`, linear in `width`.
def Nat.reverseBitsOnto: (width: Nat) → (n: Nat) → (acc: Nat) → Nat
  | Zero, _, acc => acc
  | Succ width, n, acc => Nat.reverseBitsOnto width (n / 2) (acc * 2 + n % 2)

--| The low `width` bits of `n` in reverse order, as a number below `2 ^ width`:
--| the first bit becomes the last. `Nat.reverseBits 3 1` is 4 (`001` to `100`),
--| `Nat.reverseBits 3 6` is 3 (`110` to `011`), and bits of `n` from `width` up are dropped.
--| It is the reordering at the start of an in-place FFT.
def Nat.reverseBits (width n: Nat): Nat := Nat.reverseBitsOnto width n 0

theorem Nat.reverseBitsZero ∀ (n: Nat): Nat.reverseBits 0 n = 0 := byComputing

--| An accumulator only shifts the result up by `width` places.
theorem Nat.reverseBitsOntoAcc ∀ (width n acc: Nat):
    Nat.reverseBitsOnto width n acc = acc * Nat.pow 2 width + Nat.reverseBitsOnto width n 0 :=
  match width with
    | Zero => arithmetic
    | Succ width =>
      algebra [
        Nat.reverseBitsOntoAcc width (n / 2) (acc * 2 + n % 2),
        Nat.reverseBitsOntoAcc width (n / 2) (n % 2),
        Nat.powSucc 2 width
      ]

theorem Nat.reverseBitsSucc ∀ (width n: Nat):
    Nat.reverseBits (Succ width) n = n % 2 * Nat.pow 2 width + Nat.reverseBits width (n / 2) :=
  arithmetic [Nat.reverseBitsOntoAcc width (n / 2) (n % 2)]

--| Reversing an even number in one more bit: the low 0 goes to the top and
--| adds nothing.
theorem Nat.reverseBitsDouble ∀ (width n: Nat): Nat.reverseBits (width + 1) (2 * n) = Nat.reverseBits width n :=
  let (quotient, remainder) := Nat.divModAddMulSmall 2 n 0 arithmetic
  let regroup: 2 * n = 0 + n * 2 := algebra
  rewrite Nat.reverseBitsSucc width (2 * n), regroup, remainder, quotient then arithmetic

--| Reversing an odd number in one more bit: the low 1 goes to the top, where
--| it is worth `2 ^ width`.
theorem Nat.reverseBitsDoubleSucc ∀ (width n: Nat):
    Nat.reverseBits (width + 1) (2 * n + 1) = Nat.pow 2 width + Nat.reverseBits width n :=
  let (quotient, remainder) := Nat.divModAddMulSmall 2 n 1 arithmetic
  let regroup: 2 * n + 1 = 1 + n * 2 := algebra
  rewrite Nat.reverseBitsSucc width (2 * n + 1), regroup, remainder, quotient then arithmetic

--| Reversing `width` bits always gives a number of `width` bits, whatever the size
--| of `n`: `Nat.reverseBits 3 n < 8`. Use it to show that a reversed index is in
--| bounds for a table of `2 ^ width` entries.
--|
--| Proof idea: by induction on `width`; the lowest bit of `n` is 0 or 1 and goes to
--| the top, above the reversed rest, which is below `2 ^ (width - 1)`.
theorem Nat.reverseBitsBelow ∀ (width n: Nat): Nat.reverseBits width n < Nat.pow 2 width := match width with
  | Zero => byComputing
  | Succ rest =>
    let lower := Nat.reverseBitsBelow rest (n / 2)
    let bit: n % 2 < 2 := Nat.modLess n 2 (two => cases)
    rewrite Nat.reverseBitsSucc rest n, Nat.powSucc 2 rest then
      match bitIs: n % 2 with
        | Zero => arithmetic
        | Succ Zero => arithmetic

--| Reversing a number made of `high` bits, `upper`, above `low` bits, `lower`,
--| puts the low bits, reversed, on top of the high bits, reversed. The two parts
--| trade places: `Nat.reverseBits (2 + 1) (1 * 2 + 1)` is
--| `Nat.reverseBits 1 1 * 4 + Nat.reverseBits 2 1`, which is 6. `lower` must fit
--| in `low` bits; `upper` may be any size, and its bits from `high` up are
--| dropped.
--|
--| Proof idea: by induction on `low`, peeling the lowest bit, which `reverseBits`
--| moves to the top.
theorem Nat.reverseBitsAppend ∀ (high low upper lower: Nat)
    (below: lower < Nat.pow 2 low):
    Nat.reverseBits (high + low) (upper * Nat.pow 2 low + lower)
      = Nat.reverseBits low lower * Nat.pow 2 high + Nat.reverseBits high upper :=
  match low with
    | Zero =>
      let empty: lower = 0 := arithmetic
      let times: upper * 1 = upper := arithmetic
      rewrite empty, times then arithmetic
    | Succ rest =>
      let power := Nat.pow 2 rest
      let whole: upper * Nat.pow 2 (Succ rest) + lower = lower + upper * power * 2 :=
        rewrite Nat.powSucc 2 rest then algebra
      let halfBelow: lower / 2 < power := Nat.divLtOfLtMul lower 2 power (rewrite <- Nat.powSucc 2 rest then below)
      let inner := Nat.reverseBitsAppend high rest upper (lower / 2) halfBelow
      let swapped: lower / 2 + upper * power = upper * power + lower / 2 := algebra
      rewrite Nat.reverseBitsSucc (high + rest) (upper * Nat.pow 2 (Succ rest) + lower),
          whole,
          Nat.modAddMul lower (upper * power) 2,
          Nat.divAddMul lower (upper * power) 2,
          swapped,
          inner,
          Nat.reverseBitsSucc rest lower,
          Nat.powAdd 2 high rest then
        algebra

--| Bit reversal undoes itself on numbers of `width` bits, so it is a permutation
--| of the numbers below `2 ^ width`. `n` must fit: `Nat.reverseBits 3` drops the
--| bits of 8 from the fourth up, so reversing it twice gives 0.
--|
--| Proof idea: split off the lowest bit with [`Nat.reverseBitsAppend`] one way,
--| then the reversed rest the other way, and use induction on the rest.
theorem Nat.reverseBitsReverseBits ∀ (width n: Nat)
    (below: n < Nat.pow 2 width):
    Nat.reverseBits width (Nat.reverseBits width n) = n :=
  match width with
    | Zero => arithmetic
    | Succ rest =>
      let othersBelow: n / 2 < Nat.pow 2 rest :=
        Nat.divLtOfLtMul n 2 (Nat.pow 2 rest) (rewrite <- Nat.powSucc 2 rest then below)
      let split :=
        Nat.reverseBitsAppend 1 rest (n % 2) (Nat.reverseBits rest (n / 2)) (Nat.reverseBitsBelow rest (n / 2))
      let widths: 1 + rest = Succ rest := arithmetic
      let oneBit: Nat.reverseBits 1 (n % 2) = n % 2 :=
        rewrite Nat.reverseBitsSucc 0 (n % 2), Nat.modMod n 2 then arithmetic
      rewrite Nat.reverseBitsSucc rest n,
          (rewrite widths at split then split),
          Nat.reverseBitsReverseBits rest (n / 2) othersBelow,
          oneBit then
        arithmetic [Nat.divModEq n 2]

test "Nat.reverseBits" :=
  Nat.reverseBits 3 1 == 4
    ∧ Nat.reverseBits 3 4 == 1
    ∧ Nat.reverseBits 3 6 == 3
    ∧ Nat.reverseBits 3 5 == 5
    ∧ Nat.reverseBits 3 8 == 0
    ∧ Nat.reverseBits 4 1 == 8
    ∧ Nat.reverseBits 4 11 == 13
    ∧ Nat.reverseBits 0 7 == 0
    ∧ Nat.reverseBits 1 1 == 1
    ∧ Nat.reverseBits 16 1 == 32768

--| A larger number has at least as many binary digits.
theorem Nat.bitLengthMono ∀ (a b: Nat) (h: a ≤ b): Nat.bitLength a ≤ Nat.bitLength b :=
  Nat.bitLengthLeOfLt a (Nat.bitLength b) (arithmetic [Nat.ltPowBitLength b])

--| The base-2 logarithm, rounded down: the largest `k` with `2 ^ k ≤ n`, and
--| 0 for 0. `Nat.log2 8` and `Nat.log2 15` are 3. Written `n.log2` in a cost
--| bound such as `O(n * n.log2)` (std/Cost).
def Nat.log2 (n: Nat): Nat := Nat.bitLength n - 1

--| The logarithm never shrinks as its argument grows, so it can be a
--| bound under `Cost.comp`.
theorem Nat.log2Mono ∀ (a b: Nat) (h: a ≤ b): Nat.log2 a ≤ Nat.log2 b :=
  let more := Nat.bitLengthMono a b h
  (arithmetic: Nat.bitLength a - 1 ≤ Nat.bitLength b - 1)

--| One more adds at most one to the logarithm.
theorem Nat.log2Succ ∀ (n: Nat): Nat.log2 (n + 1) ≤ Nat.log2 n + 1 :=
  let double: Nat.pow 2 (Nat.bitLength n + 1) = Nat.pow 2 (Nat.bitLength n) * 2 := byComputing
  let bits := Nat.bitLengthLeOfLt (n + 1) (Nat.bitLength n + 1) (arithmetic [Nat.ltPowBitLength n])
  (arithmetic: Nat.bitLength (n + 1) - 1 ≤ Nat.bitLength n - 1 + 1)

--| `n * (n.log2 + 1)`, the `n log n` of a cost bound, never shrinks as `n`
--| grows: a bound in a smaller size is one in a larger.
theorem Nat.mulLog2Mono ∀ (a b: Nat) (h: a ≤ b): a * (a.log2 + 1) ≤ b * (b.log2 + 1) :=
  let logs := Nat.log2Mono a b h
  let left := Nat.leMulRight a b (a.log2 + 1) h
  let right := Nat.leMulRight (a.log2 + 1) (b.log2 + 1) b (arithmetic)
  let swapA: (a.log2 + 1) * b = b * (a.log2 + 1) := algebra
  let swapB: (b.log2 + 1) * b = b * (b.log2 + 1) := algebra
  arithmetic

--| The logarithm is at most `n * (n.log2 + 1)`, the `n log n` of a cost
--| bound: both are 0 at 0.
theorem Nat.log2LeMulLog2 ∀ (n: Nat): n.log2 ≤ n * (n.log2 + 1) := match n with
  | 0 => arithmetic
  | Succ k =>
    let once := Nat.leMulRight 1 (k + 1) (Nat.log2 (k + 1) + 1) (arithmetic)
    arithmetic

--| `n * (n.log2 + 1)` is in `O(n * n.log2)`: it is at most twice
--| `n * n.log2`, plus one for the sizes 0 and 1, where `n.log2` is 0. The
--| `+ 1` only guards that, so a cost bound may be stated as `n * n.log2`.
--|
--| From 2 on, `n.log2 ≥ 1` (`2 ^ 1 ≤ n`), so `n ≤ n * n.log2`.
theorem Nat.mulLog2SuccLe ∀ (n: Nat): n * (n.log2 + 1) ≤ 2 * (n * n.log2) + 1 := match c: n ≤ 1 with
  | True =>
    match n with
      | 0 => arithmetic
      | 1 => byComputing
      | Succ (Succ k) => arithmetic
  | False =>
    let one: 1 ≤ Nat.log2 n := Nat.leLog2OfPowLe 1 n (arithmetic)
    let linear := Nat.leMulRight 1 (Nat.log2 n) n one
    let spread: n * (n.log2 + 1) = n * n.log2 + n := algebra
    let swap: n.log2 * n = n * n.log2 := algebra
    arithmetic

--| The same for a square: `n * n * (n.log2 + 1)` is at most twice `n * n *
--| n.log2`, plus one, so a bound for `n * n` steps of O(log n) each may be
--| stated as `n * n * n.log2`.
theorem Nat.squareLog2SuccLe ∀ (n: Nat): n * n * (n.log2 + 1) ≤ 2 * (n * n * n.log2) + 1 := match c: n ≤ 1 with
  | True =>
    match n with
      | 0 => arithmetic
      | 1 => byComputing
      | Succ (Succ k) => arithmetic
  | False =>
    let one: 1 ≤ Nat.log2 n := Nat.leLog2OfPowLe 1 n (arithmetic)
    let linear := Nat.leMulRight 1 (Nat.log2 n) (n * n) one
    let spread: n * n * (n.log2 + 1) = n * n * n.log2 + n * n := algebra
    let swap: n.log2 * (n * n) = n * n * n.log2 := algebra
    arithmetic

--| One more item adds at most a constant factor to `n * (n.log2 + 1)`, so a
--| bound in `n + 1` is one in `n`.
theorem Nat.mulLog2Succ ∀ (n: Nat): (n + 1) * (Nat.log2 (n + 1) + 1) ≤ 3 * (n * (n.log2 + 1)) + 2 :=
  let general: ∀ (a b: Nat) => a ≤ b + 1 → b ≤ n * (b + 1) → (n + 1) * (a + 1) ≤ 3 * (n * (b + 1)) + 2 :=
    a b grows small =>
      let wider := Nat.leMulRight (a + 1) (b + 2) (n + 1) (arithmetic)
      let swap: (a + 1) * (n + 1) = (n + 1) * (a + 1) := algebra
      let spread: (b + 2) * (n + 1) = n * (b + 1) + n + b + 2 := algebra
      let linear := Nat.leMulRight 1 (b + 1) n (arithmetic)
      let order: (b + 1) * n = n * (b + 1) := algebra
      arithmetic
  general (Nat.log2 (n + 1)) n.log2 (Nat.log2Succ n) (Nat.log2LeMulLog2 n)

--| A power of two at most `n` has its exponent at most `n.log2`.
theorem Nat.leLog2OfPowLe ∀ (e n: Nat) (h: Nat.pow 2 e ≤ n): e ≤ Nat.log2 n :=
  let below := Nat.ltPowBitLength n
  match c: Nat.bitLength n ≤ e with
    | True => arithmetic [Nat.powMono 1 (Nat.bitLength n) e c]
    | False => (arithmetic: e ≤ Nat.bitLength n - 1)

--| `log2` undoes a power of two.
theorem Nat.log2PowTwo ∀ (e: Nat): Nat.log2 (Nat.pow 2 e) = e :=
  let atLeast := Nat.leLog2OfPowLe e (Nat.pow 2 e) arithmetic
  let below: Nat.pow 2 e < Nat.pow 2 (e + 1) := arithmetic [Nat.powSuccPos 1 e]
  let atMost := Nat.bitLengthLeOfLt (Nat.pow 2 e) (e + 1) below
  (arithmetic: Nat.bitLength (Nat.pow 2 e) - 1 = e)

test "Nat.log2" :=
  Nat.log2 0 == 0 ∧ Nat.log2 1 == 0 ∧ Nat.log2 2 == 1 ∧ Nat.log2 7 == 2 ∧ Nat.log2 8 == 3 ∧ Nat.log2 1024 == 10

--| Bit `i` of `n`, counting from 0 for the lowest: whether `n / 2 ^ i` is odd.
def Nat.testBit (n i: Nat): Bool := Nat.shiftRight n i % 2 == 1

theorem Nat.testBitDiv ∀ (n i: Nat): Nat.testBit n i = (n / Nat.pow 2 i % 2 == 1) :=
  Eq.cong (shifted => shifted % 2 == 1) (Nat.shiftRightDiv n i)

theorem Nat.testBitSucc ∀ (n i: Nat): Nat.testBit n (Succ i) = Nat.testBit (n / 2) i :=
  Eq.cong (shifted => shifted % 2 == 1) (Nat.shiftRightSucc n i)

--| The bitwise exclusive or: each bit of `Nat.xor m n` is set when exactly
--| one of `m` and `n` has it set ([`Nat.testBitXor`]).
def Nat.xor (m n: Nat): Nat
    decreasing m + n
:=
  if m + n ≤ 0 then 0 else (m + n) % 2 + Nat.xor (m / 2) (n / 2) * 2

theorem Nat.xorZero ∀ (m n: Nat) (none: m + n ≤ 0): Nat.xor m n = 0 := rewrite Nat.xor.unfold m n, none

theorem Nat.xorSome ∀ (m n: Nat) (some: 0 < m + n): Nat.xor m n = (m + n) % 2 + Nat.xor (m / 2) (n / 2) * 2 :=
  rewrite Nat.xor.unfold m n, some.leqFalse

--| The lowest bit, and the rest.
theorem Nat.xorMod ∀ (m n: Nat): Nat.xor m n % 2 = (m + n) % 2 := match some: Nat.leq (m + n) 0 with
  | False =>
    rewrite Nat.xorSome m n some.read, Nat.modAddMul ((m + n) % 2) (Nat.xor (m / 2) (n / 2)) 2 then Nat.modMod (m + n) 2
  | True => rewrite Nat.xorZero m n some, (arithmetic: m + n = 0)

theorem Nat.xorDiv ∀ (m n: Nat): Nat.xor m n / 2 = Nat.xor (m / 2) (n / 2) := match some: Nat.leq (m + n) 0 with
  | False =>
    rewrite Nat.xorSome m n some.read,
        Nat.divAddMul ((m + n) % 2) (Nat.xor (m / 2) (n / 2)) 2,
        Nat.divSmall ((m + n) % 2) 2 (Nat.modLess (m + n) 2 (Nat.succNotZero 1))
  | True => rewrite Nat.xorZero m n some, (arithmetic: m = 0), (arithmetic: n = 0)

--| Whether the sum of two bits is odd is their exclusive or.
theorem Nat.oddSumBits ∀ (m n: Nat)
    (small: m < 2)
    (alsoSmall: n < 2):
    ((m + n) % 2 == 1) = Bool.xor (m == 1) (n == 1) :=
  match m, n with | Zero | Succ Zero, Zero | Succ Zero => byComputing

theorem Nat.oddSum ∀ (m n: Nat): ((m + n) % 2 == 1) = Bool.xor (m % 2 == 1) (n % 2 == 1) :=
  rewrite Eq.flipped (Nat.addModMod m n 2), Eq.flipped (Nat.modAddMod m (n % 2) 2) then
    Nat.oddSumBits (m % 2) (n % 2) (Nat.modLess m 2 (Nat.succNotZero 1)) (Nat.modLess n 2 (Nat.succNotZero 1))

--| Each bit of `Nat.xor m n` is the exclusive or of the bits of `m` and `n`.
theorem Nat.testBitXor ∀ (i m n: Nat): Nat.testBit (Nat.xor m n) i = Bool.xor (Nat.testBit m i) (Nat.testBit n i) :=
  match i with
    | Zero =>
      rewrite Nat.shiftRightNone (Nat.xor m n), Nat.shiftRightNone m, Nat.shiftRightNone n, Nat.xorMod m n then
        Nat.oddSum m n
    | Succ i =>
      rewrite Nat.testBitSucc (Nat.xor m n) i, Nat.xorDiv m n, Nat.testBitSucc m i, Nat.testBitSucc n i then
        Nat.testBitXor i (m / 2) (n / 2)

--| Two remainders by 2 that are odd together are equal.
theorem Nat.bitsEqual ∀ (m n: Nat) (small: m < 2) (alsoSmall: n < 2) (same: (m == 1) = (n == 1)): m = n :=
  match m, n with
    | Zero, Zero => byComputing
    | Succ Zero, Succ Zero => byComputing
    | Zero, Succ Zero => cases

--| Numbers with the same bits are equal.
theorem Nat.eqOfTestBit ∀ (m n: Nat) (same: ∀ (i: Nat) => Nat.testBit m i = Nat.testBit n i): m = n
    decreasing m + n
:=
  match some: Nat.leq (m + n) 0 with
    | True => arithmetic
    | False =>
      let low :=
        Nat.bitsEqual
          (m % 2)
          (n % 2)
          (Nat.modLess m 2 (Nat.succNotZero 1))
          (Nat.modLess n 2 (Nat.succNotZero 1))
          (rewrite Nat.shiftRightNone m, Nat.shiftRightNone n at same 0)
      let high := Nat.eqOfTestBit (m / 2) (n / 2) (i =>
        calc Nat.testBit (m / 2) i
          _ = Nat.testBit m (Succ i) := (Nat.testBitSucc m i).flipped
          _ = Nat.testBit n (Succ i) := same (Succ i)
          _ = Nat.testBit (n / 2) i := Nat.testBitSucc n i)

      arithmetic [Nat.divModEq m 2, Nat.divModEq n 2]

theorem Nat.xorExample: Nat.xor 2024 43690 = 44354 := byComputing

--| Whether the product, and the sum plus the product, of two bits is odd:
--| their `and` and their `or`.
theorem Nat.oddProductBits ∀ (m n: Nat) (small: m < 2) (alsoSmall: n < 2): (m * n % 2 == 1) = (m == 1 ∧ n == 1) :=
  match m, n with | Zero | Succ Zero, Zero | Succ Zero => byComputing

theorem Nat.oddEitherBits ∀ (m n: Nat)
    (small: m < 2)
    (alsoSmall: n < 2):
    ((m + n + m * n) % 2 == 1) = (m == 1 ∨ n == 1) :=
  match m, n with | Zero | Succ Zero, Zero | Succ Zero => byComputing

theorem Nat.oddProduct ∀ (m n: Nat): (m * n % 2 == 1) = (m % 2 == 1 ∧ n % 2 == 1) :=
  rewrite Eq.flipped (Nat.mulModMod m n 2), Eq.flipped (Nat.modMulMod m (n % 2) 2) then
    Nat.oddProductBits (m % 2) (n % 2) (Nat.modLess m 2 (Nat.succNotZero 1)) (Nat.modLess n 2 (Nat.succNotZero 1))

theorem Nat.oddEither ∀ (m n: Nat): ((m % 2 + n % 2 + m % 2 * (n % 2)) % 2 == 1) = (m % 2 == 1 ∨ n % 2 == 1) :=
  Nat.oddEitherBits (m % 2) (n % 2) (Nat.modLess m 2 (Nat.succNotZero 1)) (Nat.modLess n 2 (Nat.succNotZero 1))

theorem Nat.bitTimesBit ∀ (m n: Nat) (small: m < 2) (alsoSmall: n < 2): m * n = m * n % 2 := match m, n with
  | Zero | Succ Zero, Zero | Succ Zero => byComputing

--| The lowest bit of a product is the product of the lowest bits.
theorem Nat.mulLowBits ∀ (m n: Nat): m % 2 * (n % 2) = m * n % 2 :=
  rewrite Eq.flipped (Nat.modMulMod m n 2), Eq.flipped (Nat.mulModMod (m % 2) n 2) then
    Nat.bitTimesBit (m % 2) (n % 2) (Nat.modLess m 2 (Nat.succNotZero 1)) (Nat.modLess n 2 (Nat.succNotZero 1))

--| The bitwise and: each bit of `Nat.and m n` is set when both `m` and `n`
--| have it set ([`Nat.testBitAnd`]).
def Nat.and (m n: Nat): Nat
    decreasing m + n
:=
  if m + n ≤ 0 then 0 else m % 2 * (n % 2) + Nat.and (m / 2) (n / 2) * 2

theorem Nat.andZero ∀ (m n: Nat) (none: m + n ≤ 0): Nat.and m n = 0 := rewrite Nat.and.unfold m n, none

theorem Nat.andSome ∀ (m n: Nat) (some: 0 < m + n): Nat.and m n = m * n % 2 + Nat.and (m / 2) (n / 2) * 2 :=
  rewrite Nat.and.unfold m n, some.leqFalse, Nat.mulLowBits m n

theorem Nat.andMod ∀ (m n: Nat): Nat.and m n % 2 = m * n % 2 := match some: Nat.leq (m + n) 0 with
  | False =>
    rewrite Nat.andSome m n some.read, Nat.modAddMul (m * n % 2) (Nat.and (m / 2) (n / 2)) 2 then Nat.modMod (m * n) 2
  | True => rewrite Nat.andZero m n some, (arithmetic: m = 0)

theorem Nat.andDiv ∀ (m n: Nat): Nat.and m n / 2 = Nat.and (m / 2) (n / 2) := match some: Nat.leq (m + n) 0 with
  | False =>
    rewrite Nat.andSome m n some.read,
        Nat.divAddMul (m * n % 2) (Nat.and (m / 2) (n / 2)) 2,
        Nat.divSmall (m * n % 2) 2 (Nat.modLess (m * n) 2 (Nat.succNotZero 1))
  | True => rewrite Nat.andZero m n some, (arithmetic: m = 0), (arithmetic: n = 0)

theorem Nat.testBitAnd ∀ (i m n: Nat): Nat.testBit (Nat.and m n) i = (Nat.testBit m i ∧ Nat.testBit n i) := match i with
  | Zero =>
    rewrite Nat.shiftRightNone (Nat.and m n), Nat.shiftRightNone m, Nat.shiftRightNone n, Nat.andMod m n then
      Nat.oddProduct m n
  | Succ i =>
    rewrite Nat.testBitSucc (Nat.and m n) i, Nat.andDiv m n, Nat.testBitSucc m i, Nat.testBitSucc n i then
      Nat.testBitAnd i (m / 2) (n / 2)

--| The bitwise or: each bit of `Nat.or m n` is set when `m` or `n` has it
--| set ([`Nat.testBitOr`]).
def Nat.or (m n: Nat): Nat
    decreasing m + n
:=
  if m + n ≤ 0 then 0 else (m % 2 + n % 2 + m % 2 * (n % 2)) % 2 + Nat.or (m / 2) (n / 2) * 2

theorem Nat.orZero ∀ (m n: Nat) (none: m + n ≤ 0): Nat.or m n = 0 := rewrite Nat.or.unfold m n, none

theorem Nat.orSome ∀ (m n: Nat)
    (some: 0 < m + n):
    Nat.or m n = (m % 2 + n % 2 + m % 2 * (n % 2)) % 2 + Nat.or (m / 2) (n / 2) * 2 :=
  rewrite Nat.or.unfold m n, some.leqFalse

theorem Nat.orMod ∀ (m n: Nat): Nat.or m n % 2 = (m % 2 + n % 2 + m % 2 * (n % 2)) % 2 :=
  match some: Nat.leq (m + n) 0 with
    | False =>
      rewrite Nat.orSome m n some.read,
          Nat.modAddMul ((m % 2 + n % 2 + m % 2 * (n % 2)) % 2) (Nat.or (m / 2) (n / 2)) 2 then
        Nat.modMod (m % 2 + n % 2 + m % 2 * (n % 2)) 2
    | True => rewrite Nat.orZero m n some, (arithmetic: m = 0), (arithmetic: n = 0)

theorem Nat.orDiv ∀ (m n: Nat): Nat.or m n / 2 = Nat.or (m / 2) (n / 2) := match some: Nat.leq (m + n) 0 with
  | False =>
    rewrite Nat.orSome m n some.read,
        Nat.divAddMul ((m % 2 + n % 2 + m % 2 * (n % 2)) % 2) (Nat.or (m / 2) (n / 2)) 2,
        Nat.divSmall
          ((m % 2 + n % 2 + m % 2 * (n % 2)) % 2)
          2
          (Nat.modLess (m % 2 + n % 2 + m % 2 * (n % 2)) 2 (Nat.succNotZero 1))
  | True => rewrite Nat.orZero m n some, (arithmetic: m = 0), (arithmetic: n = 0)

theorem Nat.testBitOr ∀ (i m n: Nat): Nat.testBit (Nat.or m n) i = (Nat.testBit m i ∨ Nat.testBit n i) := match i with
  | Zero =>
    rewrite Nat.shiftRightNone (Nat.or m n), Nat.shiftRightNone m, Nat.shiftRightNone n, Nat.orMod m n then
      Nat.oddEither m n
  | Succ i =>
    rewrite Nat.testBitSucc (Nat.or m n) i, Nat.orDiv m n, Nat.testBitSucc m i, Nat.testBitSucc n i then
      Nat.testBitOr i (m / 2) (n / 2)

--| Regrouping `n * 2 * p`, for shifting left one bit and then `count` more.
theorem Nat.regroupDouble ∀ (n p: Nat): n * 2 * p = n * (p * 2) := algebra

--| `n` shifted left by `count` bits: `n * 2 ^ count` ([`Nat.shiftLeftMul`]).
@[tailrec]
def Nat.shiftLeft: (n: Nat) → (count: Nat) → Nat
  | n, Zero => n
  | n, Succ count => Nat.shiftLeft (n * 2) count

theorem Nat.shiftLeftMul ∀ (n count: Nat): Nat.shiftLeft n count = n * Nat.pow 2 count := match count with
  | Zero => (Nat.mulOne n).flipped
  | Succ count => rewrite Nat.shiftLeftMul (n * 2) count then Nat.regroupDouble n (Nat.pow 2 count)

--| Shifting left and then right by as many bits gives the number back.
theorem Nat.shiftRightShiftLeft ∀ (n count: Nat): Nat.shiftRight (Nat.shiftLeft n count) count = n :=
  rewrite Nat.shiftRightDiv (Nat.shiftLeft n count) count, Nat.shiftLeftMul n count then
    Nat.divUnique
      (n * Nat.pow 2 count)
      (Nat.pow 2 count)
      n
      0
      (Nat.powSuccPos 1 count)
      (Eq.flipped (Nat.addZero (n * Nat.pow 2 count)))

theorem Nat.andExample: Nat.and 12 10 = 8 := byComputing

theorem Nat.orExample: Nat.or 12 10 = 14 := byComputing

theorem Nat.shiftLeftExample: Nat.shiftLeft 3 4 = 48 := byComputing

--| The remainder by `2 ^ (k + 1)`: the remainder of half by `2 ^ k`, doubled,
--| and the lowest bit.
theorem Nat.modPowSucc ∀ (n k: Nat): n % Nat.pow 2 (Succ k) = n / 2 % Nat.pow 2 k * 2 + n % 2 :=
  let power := Nat.pow 2 k
  let positive := Nat.nonzeroOfPos power (Nat.powSuccPos 1 k)
  Nat.modUnique n
    (Nat.pow 2 (Succ k))
    (n / 2 / power)
    (n / 2 % power * 2 + n % 2)
    (arithmetic [Nat.modLess (n / 2) power positive, Nat.modLess n 2 (Nat.succNotZero 1)])
    (calc n
      _ = n / 2 * 2 + (n % 2) := Nat.divModEq n 2
      _ = (n / 2 / Nat.pow 2 k * Nat.pow 2 k + (n / 2 % Nat.pow 2 k)) * 2 + (n % 2) :=
        Eq.cong (half => half * 2 + n % 2) (Nat.divModEq (n / 2) power)
      _ = n / 2 / Nat.pow 2 k * (Nat.pow 2 k * 2) + (n / 2 % Nat.pow 2 k * 2 + (n % 2)) :=
        Nat.regroupHalf (n / 2 / power) power (n / 2 % power) (n % 2))

--| Two numbers with the same bits above the lowest, and the same lowest bit.
theorem Nat.xorSameHalves ∀ (whole other high wholeBit otherBit: Nat)
    (wholeSplit: whole = high * 2 + wholeBit)
    (otherSplit: other = high * 2 + otherBit)
    (same: wholeBit = otherBit):
    whole = other :=
  arithmetic

--| Adding two numbers' low bits as a whole number keeps the parity of their
--| sum.
theorem Nat.xorSumParity ∀ (lowX lowY highX highY x y: Nat)
    (splitX: lowX = highX * 2 + x % 2)
    (splitY: lowY = highY * 2 + y % 2):
    (lowX + lowY) % 2 = (x + y) % 2 :=
  arithmetic [
    Nat.divModEq x 2,
    Nat.divModEq y 2,
    Nat.divModEq (lowX + lowY) 2,
    Nat.divModEq (x + y) 2,
    Nat.modLess x 2 (Nat.succNotZero 1),
    Nat.modLess y 2 (Nat.succNotZero 1),
    Nat.modLess (lowX + lowY) 2 (Nat.succNotZero 1),
    Nat.modLess (x + y) 2 (Nat.succNotZero 1)
  ]

--| The low `k` bits of an XOR are the XOR of the low `k` bits.
theorem Nat.xorModPow ∀ (k x y: Nat): Nat.xor x y % Nat.pow 2 k = Nat.xor (x % Nat.pow 2 k) (y % Nat.pow 2 k) :=
  match k with
    | Zero =>
      rewrite (arithmetic: x % 1 = 0), (arithmetic: y % 1 = 0), Nat.xorZero 0 0 byComputing then
        (arithmetic: Nat.xor x y % 1 = 0)
    | Succ k =>
      let lowX := x % Nat.pow 2 (Succ k)
      let lowY := y % Nat.pow 2 (Succ k)
      let splitX := Nat.modPowSucc x k
      let splitY := Nat.modPowSucc y k
      let halfX: lowX / 2 = x / 2 % Nat.pow 2 k := arithmetic
      let halfY: lowY / 2 = y / 2 % Nat.pow 2 k := arithmetic
      let highs: Nat.xor x y / 2 % Nat.pow 2 k = Nat.xor (x / 2 % Nat.pow 2 k) (y / 2 % Nat.pow 2 k) :=
        Eq.trans (Eq.cong (half => half % Nat.pow 2 k) (Nat.xorDiv x y)) (Nat.xorModPow k (x / 2) (y / 2))
      let lowHighs: Nat.xor lowX lowY / 2 = Nat.xor (x / 2 % Nat.pow 2 k) (y / 2 % Nat.pow 2 k) :=
        Eq.trans (Nat.xorDiv lowX lowY) (rewrite halfX, halfY)
      let whole := Eq.trans (Nat.modPowSucc (Nat.xor x y) k) (Eq.cong (high => high * 2 + Nat.xor x y % 2) highs)
      let low :=
        Eq.trans (Nat.divModEq (Nat.xor lowX lowY) 2) (Eq.cong (high => high * 2 + Nat.xor lowX lowY % 2) lowHighs)
      let parity := calc x.xor y % 2
        _ = (x + y) % 2 := Nat.xorMod x y
        _ = (x % (Nat.pow 2 k * 2) + (y % (Nat.pow 2 k * 2))) % 2 :=
          Eq.flipped (Nat.xorSumParity lowX lowY (x / 2 % Nat.pow 2 k) (y / 2 % Nat.pow 2 k) x y splitX splitY)
        _ = (x % (Nat.pow 2 k * 2)).xor (y % (Nat.pow 2 k * 2)) % 2 := (Nat.xorMod lowX lowY).flipped
      Nat.xorSameHalves
        (Nat.xor x y % Nat.pow 2 (Succ k))
        (Nat.xor lowX lowY)
        (Nat.xor (x / 2 % Nat.pow 2 k) (y / 2 % Nat.pow 2 k))
        (Nat.xor x y % 2)
        (Nat.xor lowX lowY % 2)
        whole
        low
        parity

--| The XOR of two numbers below `2 ^ k` is below it.
theorem Nat.xorBelow ∀ (k x y: Nat) (smallX: x < Nat.pow 2 k) (smallY: y < Nat.pow 2 k): Nat.xor x y < Nat.pow 2 k :=
  let positive := Nat.nonzeroOfPos (Nat.pow 2 k) (Nat.powSuccPos 1 k)
  let kept := Nat.xorModPow k x y
  rewrite Nat.modSmall x (Nat.pow 2 k) smallX, Nat.modSmall y (Nat.pow 2 k) smallY at kept then
    rewrite Eq.flipped kept then Nat.modLess (Nat.xor x y) (Nat.pow 2 k) positive

--| Binary numbers written as their bits, the most significant first, `True`
--| for a 1: `Nat.fromBits [True, False, True]` is 5. As `Nat.fromDigits` reads
--| decimal digits.
def Nat.fromBits (bits: List Bool): Nat := List.foldLeft bits 0 (acc bit => acc * 2 + Bool.toNat bit)

theorem Nat.fromBitsExample: Nat.fromBits [True, False, True, True] = 11 := byComputing

--| `Nat.fromBits` starting from `a` instead of 0: `a` is shifted left past
--| every bit.
theorem Nat.fromBitsFrom ∀ (a: Nat) (bits: List Bool):
    List.foldLeft bits a (acc bit => acc * 2 + Bool.toNat bit) = a * Nat.pow 2 (List.length bits) + Nat.fromBits bits :=
  match bits with
    | [] => algebra
    | [bit, ..rest] =>
      algebra [Nat.fromBitsFrom (a * 2 + Bool.toNat bit) rest, Nat.fromBitsFrom (0 * 2 + Bool.toNat bit) rest]

--| The first bit counts 2^n, for the n bits after it.
theorem Nat.fromBitsCons ∀ (bit: Bool) (rest: List Bool):
    Nat.fromBits [bit, ..rest] = Bool.toNat bit * Nat.pow 2 (List.length rest) + Nat.fromBits rest :=
  rewrite Nat.fromBitsFrom (0 * 2 + Bool.toNat bit) rest then algebra

--| A number and its bits flipped add up to all 1s, `2^n - 1` for n bits.
theorem Nat.fromBitsFlipped ∀ (bits: List Bool):
    Nat.fromBits bits + Nat.fromBits (List.map bits Bool.not) + 1 = Nat.pow 2 (List.length bits) :=
  match bits with
    | [] => byComputing
    | [bit, ..rest] =>
      rewrite Nat.fromBitsCons bit rest,
          Nat.fromBitsCons (Bool.not bit) (List.map rest Bool.not),
          List.lengthMap rest Bool.not then
        match bit with
          | True | False => arithmetic [Nat.fromBitsFlipped rest]

--| Every bit string reads as less than `2 ^ n`, for its `n` bits.
--| `Nat.fromBitsBelow [a, b, c, d]` is `Nat.fromBits [a, b, c, d] < 16`.
theorem Nat.fromBitsBelow ∀ (bits: List Bool): Nat.fromBits bits < Nat.pow 2 (List.length bits) :=
  arithmetic [Nat.fromBitsFlipped bits]

--| Joining two bit strings: the first one's number is shifted left past the
--| second one's bits. Use it to split a field, such as a row and a column
--| written as one number.
theorem Nat.fromBitsAppend ∀ (high low: List Bool):
    Nat.fromBits (high ++ low) = Nat.fromBits high * Nat.pow 2 (List.length low) + Nat.fromBits low :=
  Eq.trans
    (List.foldLeftAppend high 0 low (acc bit => acc * 2 + Bool.toNat bit))
    (Nat.fromBitsFrom (Nat.fromBits high) low)

--| A bit after the others doubles their number and adds itself.
theorem Nat.fromBitsSnoc ∀ (bits: List Bool) (bit: Bool):
    Nat.fromBits (bits ++ [bit]) = Nat.fromBits bits * 2 + Bool.toNat bit :=
  rewrite List.foldLeftAppend bits 0 [bit] (acc bit => acc * 2 + Bool.toNat bit)

--| A number written in `width` bits, the most significant first, `True` for
--| a 1, and cut off at the low `width` bits if it doesn't fit: the last bit
--| says whether it is odd, and the bits before it are its half.
--| `Nat.toBits 4 5` is `[False, True, False, True]`. The inverse of
--| [`Nat.fromBits`] ([`Nat.fromBitsToBits`], [`Nat.toBitsFromBits`]).
def Nat.toBits: (width: Nat) → (n: Nat) → List Bool
  | 0, _ => []
  | Succ width, n => Nat.toBits width (n / 2) ++ [n % 2 == 1]

theorem Nat.toBitsExample: Nat.toBits 4 5 = [False, True, False, True] := byComputing

--| `Nat.toBits width n` is `width` bits long.
theorem Nat.toBitsLength ∀ (width n: Nat): List.length (Nat.toBits width n) = width := match width with
  | 0 => byComputing
  | Succ width => rewrite List.lengthSnoc (Nat.toBits width (n / 2)) (n % 2 == 1), Nat.toBitsLength width (n / 2)

--| The last bit of a number is whether it is odd.
theorem Nat.parityBit ∀ (n: Nat): Bool.toNat (n % 2 == 1) = n % 2 :=
  let below := Nat.modLess n 2 (arithmetic)
  match e: n % 2 with
    | 0 | 1 => byComputing
    | Succ (Succ k) => arithmetic

--| A number that fits in `width` bits is read back from them:
--| `Nat.fromBits (Nat.toBits width n) = n` when `n < 2 ^ width`.
theorem Nat.fromBitsToBits ∀ (width n: Nat) (small: n < Nat.pow 2 width): Nat.fromBits (Nat.toBits width n) = n :=
  match width with
    | 0 => arithmetic
    | Succ width =>
      let split := Nat.divModEq n 2
      let half := Nat.fromBitsToBits width (n / 2) (arithmetic [Nat.powSucc 2 width])
      rewrite Nat.fromBitsSnoc (Nat.toBits width (n / 2)) (n % 2 == 1), half, Nat.parityBit n then arithmetic

--| Doubling a number and adding a bit: half of the result is the number.
theorem Nat.halfOfDoubleBit ∀ (acc: Nat) (bit: Bool): (acc * 2 + Bool.toNat bit) / 2 = acc :=
  let split := Nat.divModEq (acc * 2 + Bool.toNat bit) 2
  let below := Nat.modLess (acc * 2 + Bool.toNat bit) 2 (arithmetic)
  match bit with | True | False => arithmetic

--| Doubling a number and adding a bit: the result is odd exactly when the
--| bit is 1.
theorem Nat.parityOfDoubleBit ∀ (acc: Nat) (bit: Bool): ((acc * 2 + Bool.toNat bit) % 2 == 1) = bit :=
  let split := Nat.divModEq (acc * 2 + Bool.toNat bit) 2
  let below := Nat.modLess (acc * 2 + Bool.toNat bit) 2 (arithmetic)
  match bit with
    | True =>
      let odd: (acc * 2 + 1) % 2 = 1 := arithmetic
      rewrite odd
    | False =>
      let even: (acc * 2 + 0) % 2 = 0 := arithmetic
      rewrite even

--| Reading bits after a number `acc`, then writing the result in as many
--| more bits, gives `acc`'s `k` bits and then those bits.
theorem Nat.toBitsFold ∀ (k acc: Nat) (bits: List Bool):
    Nat.toBits (k + List.length bits) (List.foldLeft bits acc (acc bit => acc * 2 + Bool.toNat bit))
      = Nat.toBits k acc ++ bits :=
  match bits with
    | [] => rewrite Nat.addZero k, List.appendNil (Nat.toBits k acc)
    | [bit, ..rest] =>
      let more := Nat.toBitsFold (Succ k) (acc * 2 + Bool.toNat bit) rest
      let step: Nat.toBits (Succ k) (acc * 2 + Bool.toNat bit) ++ rest = Nat.toBits k acc ++ [bit, ..rest] :=
        rewrite Nat.parityOfDoubleBit acc bit,
            Nat.halfOfDoubleBit acc bit,
            List.appendAssoc (Nat.toBits k acc) [bit] rest
      Eq.trans more step

--| Any bits are the number they read as, written in as many bits:
--| `Nat.toBits bits.length (Nat.fromBits bits) = bits`.
theorem Nat.toBitsFromBits ∀ (bits: List Bool): Nat.toBits (List.length bits) (Nat.fromBits bits) = bits :=
  Nat.toBitsFold 0 0 bits

--| The last bit of an `and` is the `and` of the last bits.
theorem Nat.lastBitAnd ∀ (m n: Nat): (Nat.and m n % 2 == 1) = (m % 2 == 1 ∧ n % 2 == 1) :=
  rewrite Nat.andMod m n then Nat.oddProduct m n

--| The last bit of an `or` is the `or` of the last bits.
theorem Nat.lastBitOr ∀ (m n: Nat): (Nat.or m n % 2 == 1) = (m % 2 == 1 ∨ n % 2 == 1) :=
  rewrite Nat.orMod m n then Nat.oddEither m n

--| The last bit of an `xor` is the `xor` of the last bits.
theorem Nat.lastBitXor ∀ (m n: Nat): (Nat.xor m n % 2 == 1) = Bool.xor (m % 2 == 1) (n % 2 == 1) :=
  rewrite Nat.xorMod m n then Nat.oddSum m n

--| The `width` low bits of `Nat.and m n` are the bits of `m` and `n` zipped
--| with `∧`. Any `width` will do: `Nat.toBits` keeps the low bits of each
--| number, and so does the `and`.
theorem Nat.toBitsAnd ∀ (width m n: Nat):
    Nat.toBits width (Nat.and m n) = List.zipWith (Nat.toBits width m) (Nat.toBits width n) (a b => a ∧ b) :=
  match width with
    | 0 => byComputing
    | Succ width =>
      rewrite Nat.lastBitAnd m n, Nat.andDiv m n, Nat.toBitsAnd width (m / 2) (n / 2) then
        Eq.flipped
          (List.zipWithSnoc
            (a b => a ∧ b)
            (m % 2 == 1)
            (n % 2 == 1)
            (Nat.toBits width (m / 2))
            (Nat.toBits width (n / 2))
            (rewrite Nat.toBitsLength width (m / 2), Nat.toBitsLength width (n / 2)))

--| The `width` low bits of `Nat.or m n` are the bits of `m` and `n` zipped
--| with `∨`, for any `width`.
theorem Nat.toBitsOr ∀ (width m n: Nat):
    Nat.toBits width (Nat.or m n) = List.zipWith (Nat.toBits width m) (Nat.toBits width n) (a b => a ∨ b) :=
  match width with
    | 0 => byComputing
    | Succ width =>
      rewrite Nat.lastBitOr m n, Nat.orDiv m n, Nat.toBitsOr width (m / 2) (n / 2) then
        Eq.flipped
          (List.zipWithSnoc
            (a b => a ∨ b)
            (m % 2 == 1)
            (n % 2 == 1)
            (Nat.toBits width (m / 2))
            (Nat.toBits width (n / 2))
            (rewrite Nat.toBitsLength width (m / 2), Nat.toBitsLength width (n / 2)))

--| The `width` low bits of `Nat.xor m n` are the bits of `m` and `n` zipped
--| with `Bool.xor`, for any `width`.
theorem Nat.toBitsXor ∀ (width m n: Nat):
    Nat.toBits width (Nat.xor m n) = List.zipWith (Nat.toBits width m) (Nat.toBits width n) Bool.xor :=
  match width with
    | 0 => byComputing
    | Succ width =>
      rewrite Nat.lastBitXor m n, Nat.xorDiv m n, Nat.toBitsXor width (m / 2) (n / 2) then
        Eq.flipped
          (List.zipWithSnoc Bool.xor
            (m % 2 == 1)
            (n % 2 == 1)
            (Nat.toBits width (m / 2))
            (Nat.toBits width (n / 2))
            (rewrite Nat.toBitsLength width (m / 2), Nat.toBitsLength width (n / 2)))

theorem Nat.lowBitAnd ∀ (m n: Nat): m * n % 2 ≤ n % 2 :=
  let below := Nat.modLess n 2 (Nat.succNotZero 1)
  rewrite Eq.flipped (Nat.mulModMod m n 2) then
    match e: n % 2 with
      | 0 => rewrite Nat.mulZero m then arithmetic
      | 1 => rewrite Nat.mulOne m then arithmetic [Nat.modLess m 2 (Nat.succNotZero 1)]
      | Succ (Succ k) => Void.impossible arithmetic

theorem Nat.lowBitAndLeft ∀ (m n: Nat): m * n % 2 ≤ m % 2 := rewrite Nat.mulComm m n then Nat.lowBitAnd n m

--| An `and` is at most its right argument.
theorem Nat.andLeRight ∀ (m n: Nat): Nat.and m n ≤ n
    decreasing m + n
:=
  match some: Nat.leq (m + n) 0 with
    | True => rewrite Nat.andZero m n some then arithmetic
    | False =>
      rewrite Nat.andSome m n some.read then
        arithmetic [Nat.andLeRight (m / 2) (n / 2), Nat.divModEq n 2, Nat.lowBitAnd m n]

--| An `and` is at most its left argument.
theorem Nat.andLeLeft ∀ (m n: Nat): Nat.and m n ≤ m
    decreasing m + n
:=
  match some: Nat.leq (m + n) 0 with
    | True => rewrite Nat.andZero m n some then arithmetic
    | False =>
      rewrite Nat.andSome m n some.read then
        arithmetic [Nat.andLeLeft (m / 2) (n / 2), Nat.divModEq m 2, Nat.lowBitAndLeft m n]

--| Two numbers below `2 ^ k` have an `or` below `2 ^ k`.
theorem Nat.orBelow ∀ (k m n: Nat) (smallM: m < Nat.pow 2 k) (smallN: n < Nat.pow 2 k): Nat.or m n < Nat.pow 2 k :=
  match k with
    | 0 => rewrite (arithmetic: m = 0), (arithmetic: n = 0)
    | Succ k =>
      let power := Nat.powSucc 2 k
      let half := Nat.orBelow k (m / 2) (n / 2) (arithmetic) (arithmetic)
      arithmetic [Nat.divModEq (Nat.or m n) 2, Nat.orDiv m n, Nat.modLess (Nat.or m n) 2 (Nat.succNotZero 1)]
