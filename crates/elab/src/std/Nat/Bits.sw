--| Bitwise operations on `Nat`: shifting right and left, testing a bit, and
--| XOR, AND and OR, with the lemmas that relate them to division by powers
--| of 2 and to each bit.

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

--| The number of binary digits of `n`, 0 for 0: the number of halvings it takes
--| to reach 0 ([`Nat.bitLengthSome`]). It is the smallest `k` with `n < 2 ^ k`
--| ([`Nat.ltPowBitLength`], [`Nat.bitLengthLeOfLt`]), so `Nat.bitLength 255` is 8 and
--| `Nat.bitLength 256` is 9. One step per bit, so about 10,000 steps for a number
--| of 3,000 decimal digits.
def Nat.bitLength (n: Nat): Nat
    decreasing n
:=
  if n ≤ 0 then 0 else Succ (Nat.bitLength (n / 2))

theorem Nat.bitLengthZero ∀ (n: Nat) (none: n ≤ 0): Nat.bitLength n = 0 := rewrite Nat.bitLength.unfold n, none

theorem Nat.bitLengthSome ∀ (n: Nat) (some: 0 < n): Nat.bitLength n = Succ (Nat.bitLength (n / 2)) :=
  rewrite Nat.bitLength.unfold n, some.leqFalse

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

--| Every number is below its power of two.
theorem Nat.ltPowTwo ∀ (n: Nat): n < Nat.pow 2 n := match n with
  | Zero => byComputing
  | Succ n => arithmetic [Nat.ltPowTwo n]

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

--| The bitwise and: each bit of `Nat.and m n` is set when both `m` and `n`
--| have it set ([`Nat.testBitAnd`]).
def Nat.and (m n: Nat): Nat
    decreasing m + n
:=
  if m + n ≤ 0 then 0 else m * n % 2 + Nat.and (m / 2) (n / 2) * 2

theorem Nat.andZero ∀ (m n: Nat) (none: m + n ≤ 0): Nat.and m n = 0 := rewrite Nat.and.unfold m n, none

theorem Nat.andSome ∀ (m n: Nat) (some: 0 < m + n): Nat.and m n = m * n % 2 + Nat.and (m / 2) (n / 2) * 2 :=
  rewrite Nat.and.unfold m n, some.leqFalse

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

--| `Nat.absDiff a b` is the sum of the two differences, `(a - b) + (b - a)`.
theorem Nat.absDiffDef ∀ (a b: Nat): Nat.absDiff a b = (a - b) + (b - a) := byComputing

--| Multiplying a strict inequality on the right by a positive number keeps it.
theorem Nat.mulLtRight ∀ (a c d: Nat) (h: a < c) (pos: 0 < d): a * d < c * d :=
  arithmetic [Nat.leMulRight (Succ a) c d h, (algebra: Succ a * d = a * d + d)]

--| Two equal halves: `x + y = z + z` and `x + y ≤ w + w` give `z ≤ w`.
theorem Nat.halfLe ∀ (x y z w: Nat) (e: x + y = z + z) (h: x + y ≤ w + w): z ≤ w := arithmetic

--| Two equal halves: `x + y = z + z` and `w + w ≤ x + y`, strictly, give `w < z`.
theorem Nat.halfLess ∀ (x y z w: Nat) (e: x + y = z + z) (h: w + w ≤ x + y) (ne: w + w ≠ x + y): w < z := arithmetic

--| No number is strictly below itself.
theorem Nat.notLessSelf ∀ (n: Nat) (h: n < n): Void := arithmetic

--| Multiplying a strict inequality on the left by a positive number keeps it.
theorem Nat.mulLtLeft ∀ (a c d: Nat) (h: a < c) (pos: 0 < d): d * a < d * c :=
  rewrite Nat.mulComm d a, Nat.mulComm d c then Nat.mulLtRight a c d h pos

--| Multiplying an inequality on the left keeps it.
theorem Nat.mulLeLeft ∀ (a c d: Nat) (h: a ≤ c): d * a ≤ d * c :=
  rewrite Nat.mulComm d a, Nat.mulComm d c then Nat.leMulRight a c d h

--| Cancelling a positive factor on the right of `≤`.
theorem Nat.cancelLe ∀ (a b c: Nat) (pos: 0 < c) (h: a * c ≤ b * c): a ≤ b := match k: Nat.leq a b with
  | True => arithmetic
  | False => Void.impossible (arithmetic [Nat.mulLtRight b a c (arithmetic) pos])

--| Cancelling a positive factor on the right of `<`.
theorem Nat.cancelLess ∀ (a b c: Nat) (h: a * c < b * c): a < b := match k: Nat.leq b a with
  | True => Void.impossible (arithmetic [Nat.leMulRight b a c (arithmetic)])
  | False => arithmetic

--| Scaling both sides of a difference by `c`, when `a ≤ b`.
theorem Nat.absDiffMulLe ∀ (a b c: Nat) (k: a ≤ b): Nat.absDiff a b * c = Nat.absDiff (a * c) (b * c) :=
  rewrite Nat.absDiffOfLe a b k, Nat.absDiffOfLe (a * c) (b * c) (Nat.leMulRight a b c k) then
    arithmetic [
      (Eq.trans
        (Eq.cong (x => x * c) (arithmetic: b = a + (b - a)))
        (algebra: (a + (b - a)) * c = a * c + (b - a) * c): b * c = a * c + (b - a) * c)
    ]

--| Scaling both sides of a difference by `c`.
theorem Nat.absDiffMul ∀ (a b c: Nat): Nat.absDiff a b * c = Nat.absDiff (a * c) (b * c) := match k: Nat.leq a b with
  | True => Nat.absDiffMulLe a b c (arithmetic)
  | False => rewrite Nat.absDiffComm a b, Nat.absDiffComm (a * c) (b * c) then Nat.absDiffMulLe b a c (arithmetic)

--| Comparing two fractions with equal cross-products, from a lower bound.
theorem Nat.scaleLe ∀ (x t1 d1 t2 d2: Nat) (p1: 0 < d1) (e: t1 * d2 = t2 * d1) (h: d1 * x ≤ t1): d2 * x ≤ t2 :=
  Nat.cancelLe (d2 * x) t2 d1 p1 (arithmetic [Nat.leMulRight (d1 * x) t1 d2 h, (algebra: d1 * x * d2 = d2 * x * d1)])

--| Comparing two fractions with equal cross-products, from a strict bound.
theorem Nat.scaleLess ∀ (x t1 d1 t2 d2: Nat) (p2: 0 < d2) (e: t1 * d2 = t2 * d1) (h: t1 < d1 * x): t2 < d2 * x :=
  Nat.cancelLess t2 (d2 * x) d1 (arithmetic [Nat.mulLtRight t1 (d1 * x) d2 h p2, (algebra: d1 * x * d2 = d2 * x * d1)])

--| Scaling a distance by equal denominators keeps the cross-multiplied distances equal.
theorem Nat.distScale ∀ (u t1 d1 t2 d2: Nat)
    (e: t1 * d2 = t2 * d1):
    Nat.absDiff (u * d1) t1 * d2 = Nat.absDiff (u * d2) t2 * d1 :=
  rewrite Nat.absDiffMul (u * d1) t1 d2, Nat.absDiffMul (u * d2) t2 d1, e, (algebra: u * d1 * d2 = u * d2 * d1)

--| Transferring `≤` across equal fractions.
theorem Nat.leAcross ∀ (a b c d k1 k2: Nat)
    (p1: 0 < k1)
    (ea: a * k2 = c * k1)
    (eb: b * k2 = d * k1)
    (h: a ≤ b):
    c ≤ d :=
  Nat.cancelLe c d k1 p1 (arithmetic [Nat.leMulRight a b k2 h])

--| Transferring `=` across equal fractions.
theorem Nat.eqAcross ∀ (a b c d k1 k2: Nat)
    (p2: 0 < k2)
    (ea: a * k2 = c * k1)
    (eb: b * k2 = d * k1)
    (h: c = d):
    a = b :=
  arithmetic [
    Nat.cancelLe a b k2 p2 (arithmetic [Eq.cong (x => x * k1) h]),
    Nat.cancelLe b a k2 p2 (arithmetic [Eq.cong (x => x * k1) h])
  ]

--| Chaining the cross-multiplied step relation for powers.
theorem Nat.powChain ∀ (p q r s u v w: Nat)
    (ih: p * s * r = u * v)
    (step: u * q * 2 = w * s):
    s * (p * q * (r * 2)) = s * (w * v) :=
  calc s * (p * q * (r * 2))
    _ = p * s * r * (q * 2) := (algebra: s * (p * q * (r * 2)) = p * s * r * (q * 2))
    _ = u * v * (q * 2) := Eq.cong (x => x * (q * 2)) ih
    _ = v * (u * q * 2) := (algebra: u * v * (q * 2) = v * (u * q * 2))
    _ = v * (w * s) := Eq.cong (x => v * x) step
    _ = s * (w * v) := (algebra: v * (w * s) = s * (w * v))

--| A quotient below `k`: `q * b ≤ t < b * k` gives `q < k`.
theorem Nat.quotLess ∀ (q b t k: Nat) (low: q * b ≤ t) (h: t < b * k): q < k :=
  Nat.cancelLess q k b (arithmetic [(algebra: b * k = k * b)])

--| A quotient at least `k`: `b * k ≤ t < (q + 1) * b` gives `k ≤ q`.
theorem Nat.quotAtLeast ∀ (q b t k: Nat) (high: t < Succ q * b) (h: b * k ≤ t): k ≤ q := match c: Nat.leq k q with
  | True => arithmetic
  | False => Void.impossible (arithmetic [Nat.leMulRight (Succ q) k b (arithmetic), (algebra: b * k = k * b)])

--| Cross-multiplied steps between fractions `nk / dk` at neighbouring
--| scales.
theorem Nat.halveLow ∀ (nc dc nh dh: Nat)
    (pos: 0 < dc)
    (rel: nh * dc * 2 = nc * dh)
    (h: dc * 9007199254740992 ≤ nc):
    dh * 4503599627370496 ≤ nh :=
  Nat.cancelLe
    (dh * 4503599627370496)
    nh
    (dc * 2)
    (arithmetic)
    (arithmetic [
      (algebra: dh * 4503599627370496 * (dc * 2) = dc * 9007199254740992 * dh),
      Nat.leMulRight (dc * 9007199254740992) nc dh h,
      (Eq.trans (algebra: nh * (dc * 2) = nh * dc * 2) rel: nh * (dc * 2) = nc * dh)
    ])

--| The upper half of the halving step: `nh * dc * 2 = nc * dh` and `nc < dc * 2^54` give `nh < dh * 2^53`.
theorem Nat.halveHigh ∀ (nc dc nh dh: Nat)
    (pos: 0 < dh)
    (rel: nh * dc * 2 = nc * dh)
    (h: nc < dc * 18014398509481984):
    nh < dh * 9007199254740992 :=
  Nat.cancelLess nh
    (dh * 9007199254740992)
    (dc * 2)
    (arithmetic [
      (algebra: dh * 9007199254740992 * (dc * 2) = dc * 18014398509481984 * dh),
      Nat.mulLtRight nc (dc * 18014398509481984) dh h pos,
      (Eq.trans (algebra: nh * (dc * 2) = nh * dc * 2) rel: nh * (dc * 2) = nc * dh)
    ])

--| Lowering the upper bound across equal fractions: `nb < db * 2^53` gives `na < da * 2^53`.
theorem Nat.lowerHigh ∀ (na da nb db p: Nat)
    (pp: 0 < p)
    (pos: 0 < da)
    (rel: na * db * p = nb * da)
    (h: nb < db * 9007199254740992):
    na < da * 9007199254740992 :=
  Nat.cancelLess na
    (da * 9007199254740992)
    db
    (arithmetic [
      Nat.leMulPos (na * db) p pp,
      Nat.mulLtRight nb (db * 9007199254740992) da h pos,
      (algebra: db * 9007199254740992 * da = da * 9007199254740992 * db)
    ])

--| At `c = bitLength den + 53 - bitLength n`, `n / den × 2^c` is between
--| 2^52 and 2^54.
theorem Nat.firstLow ∀ (n den u v a dd: Nat)
    (pa: 0 < a)
    (pv: 0 < v)
    (rel: u * a = dd * 9007199254740992 * v)
    (ba: a ≤ n + n)
    (bd: den < dd):
    den * v * 4503599627370496 < n * u :=
  Nat.cancelLess
    (den * v * 4503599627370496)
    (n * u)
    a
    (arithmetic [
      Nat.mulLtRight
        (den * a)
        (dd * (n + n))
        (v * 4503599627370496)
        (arithmetic [Nat.mulLtRight den dd a bd pa, Nat.mulLeLeft a (n + n) dd ba])
        (arithmetic),
      (algebra: den * v * 4503599627370496 * a = den * a * (v * 4503599627370496)),
      (algebra: dd * (n + n) * (v * 4503599627370496) = n * (dd * 9007199254740992 * v)),
      (Eq.trans (algebra: n * u * a = n * (u * a)) (Eq.cong (x => n * x) rel): n * u * a
        = n * (dd * 9007199254740992 * v))
    ])

--| The upper bound for the first scale: `n < a` and `dd ≤ 2 * den` bound `n * u`.
theorem Nat.firstHigh ∀ (n den u v a dd: Nat)
    (pa: 0 < a)
    (pv: 0 < v)
    (pdd: 0 < dd)
    (rel: u * a = dd * 9007199254740992 * v)
    (bn: n < a)
    (bD: dd ≤ den + den):
    n * u < den * v * 18014398509481984 :=
  Nat.cancelLess
    (n * u)
    (den * v * 18014398509481984)
    a
    (arithmetic [
      Nat.mulLtRight
        (n * dd)
        (a * (den + den))
        (v * 9007199254740992)
        (arithmetic [
          Nat.mulLtRight n a dd bn pdd,
          Nat.mulLeLeft dd (den + den) a bD,
          (algebra: n * dd = n * dd),
          (algebra: a * dd = n * 0 + a * dd)
        ])
        (arithmetic),
      (algebra: den * v * 18014398509481984 * a = a * (den + den) * (v * 9007199254740992)),
      (algebra: n * dd * (v * 9007199254740992) = n * (dd * 9007199254740992 * v)),
      (Eq.trans (algebra: n * u * a = n * (u * a)) (Eq.cong (x => n * x) rel): n * u * a
        = n * (dd * 9007199254740992 * v))
    ])

--| `2^E × top / bottom` at `shift + E = s` is `n / den × 2^s`.
theorem Nat.shiftCross ∀ (n den u v us vs x: Nat)
    (rel: u * vs * x = us * v):
    x * (n * u) * (den * vs) = n * us * (den * v) :=
  calc x * (n * u) * (den * vs)
    _ = n * den * (u * vs * x) := (algebra: x * (n * u) * (den * vs) = n * den * (u * vs * x))
    _ = n * den * (us * v) := Eq.cong (y => n * den * y) rel
    _ = n * us * (den * v) := (algebra: n * den * (us * v) = n * us * (den * v))

--| Reassociating `shiftCross` with the factor `x` on the right.
theorem Nat.crossTwo ∀ (n den u v us vs x: Nat)
    (rel: u * vs * x = us * v):
    n * u * (den * vs) * x = n * us * (den * v) :=
  Eq.trans (algebra: n * u * (den * vs) * x = x * (n * u) * (den * vs)) (Nat.shiftCross n den u v us vs x rel)

--| An order contradiction: `x ≤ t1`, `t2 < x` and `t1 ≤ t2` cannot all hold.
theorem Nat.orderAbsurd ∀ (x t1 t2: Nat) (a: x ≤ t1) (b: t2 < x) (le: t1 ≤ t2): Void := arithmetic

--| An order contradiction between `o`, `u` and `um`.
theorem Nat.capAbsurd ∀ (o u um: Nat) (a: 1 * o ≤ u * 1) (hu: u ≤ um) (hm: um < o): Void := arithmetic

--| Every natural is zero or positive.
theorem Nat.zeroOrPos ∀ (m: Nat): (m = 0) ∨ (0 < m) := match m with
  | Zero => Inl byComputing
  | Succ k => Inr byComputing

--| An `if` with a true condition takes its then branch.
theorem Nat.ifTrue ∀ (c: Bool) (x y: Nat) (h: c = True): (if c then x else y) = x := rewrite h

--| An `if` with a false condition takes its else branch.
theorem Nat.ifFalse ∀ (c: Bool) (x y: Nat) (h: c = False): (if c then x else y) = y := rewrite h

--| Regrouping the product of two scaled whole numbers.
theorem Nat.wholeProduct ∀ (a b p: Nat): a * p * (b * p) * 1 = a * b * p * p := algebra

--| Regrouping a four-factor product.
theorem Nat.crossWhole ∀ (k d p q: Nat): k * d * p * q * 1 = k * q * (d * p) := algebra

--| `Nat.leq 2^53 m = False` gives `m < 2^53`.
theorem Nat.ltOfLeqFalse ∀ (m: Nat) (c: Nat.leq 9218868437227405312 m = False): m < 9218868437227405312 := arithmetic

--| `a ≤ b` and `b < a` cannot both hold.
theorem Nat.leLessAbsurd ∀ (a b: Nat) (x: a ≤ b) (y: b < a): Void := arithmetic

--| Transitivity of `≤` followed by `<`.
theorem Nat.leLessTrans ∀ (a b c: Nat) (x: a ≤ b) (y: b < c): a < c := arithmetic

--| Cancelling a positive factor written on the right of the left side.
theorem Nat.cancelLessComm ∀ (a b c: Nat) (h: a * c < c * b): a < b :=
  Nat.cancelLess a b c (J (y w => a * c < y) h (Nat.mulComm c b))

--| `r` on the grid of `P`: from `r + Y × P = X × P` and `r ≤ Q × P`,
--| `r = (X - Y) × P` with `X - Y ≤ Q`.
theorem Nat.gridSplit ∀ (r p x y q: Nat)
    (pp: 0 < p)
    (e: r + y * p = x * p)
    (b: r ≤ q * p):
    (r = (x - y) * p) ∧ (x - y ≤ q) :=
  let yx: y ≤ x := Nat.cancelLe y x p pp (arithmetic)
  let split: x * p = (x - y) * p + y * p :=
    Eq.trans (Eq.cong (t => t * p) (arithmetic: x = (x - y) + y)) (algebra: ((x - y) + y) * p = (x - y) * p + y * p)
  let re: r = (x - y) * p := arithmetic
  Both re (Nat.cancelLe (x - y) q p pp (arithmetic))

--| Splitting a power of two: `2^b = 2^(b - a) * 2^a` for `a ≤ b`.
theorem Nat.powSplit ∀ (a b: Nat) (h: a ≤ b): Nat.pow 2 b = Nat.pow 2 (b - a) * Nat.pow 2 a :=
  Eq.trans (Eq.cong (Nat.pow 2) (arithmetic: b = (b - a) + a)) (Nat.powAdd 2 (b - a) a)

--| Transitivity of `<` followed by `≤`.
theorem Nat.leOfLtLe ∀ (a b c: Nat) (x: a < b) (y: b ≤ c): a ≤ c := arithmetic

--| A number below `2^53` is at most `2^53`.
theorem Nat.lessToLe ∀ (a: Nat) (h: a < 9007199254740992): a ≤ 9007199254740992 := arithmetic

--| Adding back a subtracted part when `v ≤ u`.
theorem Nat.subAddBack ∀ (u v: Nat) (c: v ≤ u): u - v + 1 * v = 1 * u := arithmetic

--| `u - v ≤ v` when `u ≤ v + v`.
theorem Nat.subLeOf ∀ (u v: Nat) (h: u ≤ v + v): u - v ≤ v := arithmetic

--| From `Nat.leq v u = False`, `u ≤ v`.
theorem Nat.leOfLeqFalse ∀ (u v: Nat) (c: Nat.leq v u = False): u ≤ v := arithmetic

--| Doubling `2^e * q` is `q * 2^(e + 1)`.
theorem Nat.doubleShape ∀ (v e q: Nat) (h: v = Nat.pow 2 e * q): v + v = q * Nat.pow 2 (Succ e) :=
  rewrite h, Nat.powSucc 2 e then algebra

--| An order contradiction in the overflow bound.
theorem Nat.overflowAbsurd ∀ (o x b: Nat) (eb: b = x * 1) (h1: 1 * o ≤ b) (h2: x < o): Void := arithmetic

--| A number at most infinity's pattern and at least it is it.
theorem Nat.atInfinity ∀ (r: Nat) (c: 9218868437227405312 ≤ r) (b: r ≤ 9218868437227405312): r = 9218868437227405312 :=
  arithmetic

--| A midpoint bound: `a ≤ h` and `a ≤ p - h` with `h < p` give `2 * a ≤ p`.
theorem Nat.halfSpacing ∀ (a h p: Nat) (x: a ≤ h) (y: a ≤ p - h) (hp: h < p): a + a ≤ p := arithmetic

--| The quotient of `t = q * p + h < p * 2^53` is at most `2^53 - 1`.
theorem Nat.quotientRoom ∀ (t p q h: Nat)
    (split: t = q * p + h)
    (top: t < p * 9007199254740992):
    q + 1 ≤ 9007199254740992 :=
  let below: q * p < p * 9007199254740992 := arithmetic
  let less: q < 9007199254740992 :=
    Nat.cancelLess q 9007199254740992 p (J (y w => q * p < y) below (Nat.mulComm p 9007199254740992))
  arithmetic

--| `2^53 = 9007199254740992`.
theorem Nat.pow53: 9007199254740992 = Nat.pow 2 53 := byComputing

--| `2^n < 2^(n + 1)`.
theorem Nat.powLtDouble ∀ (n: Nat): Nat.pow 2 n < Nat.pow 2 (Succ n) := arithmetic [Nat.powSucc 2 n, Nat.powSuccPos 1 n]

--| Multiplying a power of two by a bounded `k`.
theorem Nat.mulPowLe ∀ (k e b: Nat) (kb: k ≤ Nat.pow 2 b): k * Nat.pow 2 e ≤ Nat.pow 2 (b + e) :=
  J (y w => k * Nat.pow 2 e ≤ y) (Nat.leMulRight k (Nat.pow 2 b) (Nat.pow 2 e) kb) (Nat.powAdd 2 b e).flipped

--| Grid points of up to 53 bits at spacing `2^e` are below 2^2098 units if `53 + e ≤ 2097`.
theorem Nat.gridRoom ∀ (k e: Nat) (kb: k ≤ Nat.pow 2 53) (room: 53 + e ≤ 2097): k * Nat.pow 2 e < Nat.pow 2 2098 :=
  let kLe: k * Nat.pow 2 e ≤ Nat.pow 2 (53 + e) := Nat.mulPowLe k e 53 kb
  Nat.leLessTrans
    (k * Nat.pow 2 e)
    (Nat.pow 2 2097)
    (Nat.pow 2 2098)
    (Nat.leTrans (k * Nat.pow 2 e) (Nat.pow 2 (53 + e)) (Nat.pow 2 2097) kLe (Nat.powMono 1 (53 + e) 2097 room))
    (Nat.powLtDouble 2097)

--| The distance below: `Nat.absDiff a (a + h) = h`.
theorem Nat.absDiffBelow ∀ (t a h: Nat) (split: t = a + h): Nat.absDiff a t = h :=
  rewrite Nat.absDiffDef a t then arithmetic

--| The distance above: `Nat.absDiff (a + p) (a + h) = p - h`.
theorem Nat.absDiffAbove ∀ (t a h p: Nat) (split: t = a + h) (hp: h < p): Nat.absDiff (a + p) t = p - h :=
  rewrite Nat.absDiffDef (a + p) t then arithmetic

--| A strict inequality of powers of two reflects to the exponents.
theorem Nat.powLessReflect ∀ (a b: Nat) (h: Nat.pow 2 a < Nat.pow 2 b): a < b := match c: Nat.leq b a with
  | True => Void.impossible (arithmetic [Nat.powMono 1 b a (arithmetic)])
  | False => arithmetic

--| `d · 2^a ≤ t < d · 2^b` puts `a` below `b`.
theorem Nat.powRoom ∀ (d t a b: Nat) (low: d * Nat.pow 2 a ≤ t) (small: t < d * Nat.pow 2 b): a < b :=
  match c: Nat.leq b a with
    | True =>
      Void.impossible (arithmetic [Nat.mulLeLeft (Nat.pow 2 b) (Nat.pow 2 a) d (Nat.powMono 1 b a (arithmetic))])
    | False => arithmetic

--| `a + 52 < b` gives `53 + a ≤ b`.
theorem Nat.succLeOf ∀ (a b: Nat) (h: a + 52 < b): 53 + a ≤ b := arithmetic

--| Below 2^2097 units, every binade's grid has room for its next point.
theorem Nat.roomFromSmall ∀ (d t: Nat)
    (small: t < d * Nat.pow 2 2097) (e: Nat)
    (low: d * Nat.pow 2 (e + 52) ≤ t):
    53 + e ≤ 2097 :=
  Nat.succLeOf e 2097 (Nat.powRoom d t (e + 52) 2097 low small)

--| A positive natural is nonzero.
theorem Nat.posNonzero ∀ (n: Nat) (h: 0 < n): n ≠ 0 := arithmetic

--| The division error bound when the numerator is zero.
theorem Nat.divRelErrorZero ∀ (a den n p: Nat)
    (n0: n = 0)
    (a0: a = 0):
    Nat.absDiff (a * den) (n * p) * 9007199254740992 ≤ n * p + den * 4503599627370496 :=
  rewrite n0, a0

--| The multiplication error bound when a factor is zero.
theorem Nat.mulRelErrorZero ∀ (a n p: Nat)
    (n0: n = 0)
    (a0: a = 0):
    Nat.absDiff (a * p) n * 9007199254740992 ≤ n + p * 4503599627370496 :=
  rewrite n0, a0

--| The addition error bound when an addend is zero.
theorem Nat.addRelErrorZero ∀ (a n: Nat)
    (n0: n = 0)
    (a0: a = 0):
    Nat.absDiff (a * 1) n * 9007199254740992 ≤ n + 1 * 4503599627370496 :=
  rewrite n0, a0

--| `a * m ≤ b * m + c` when `a` and `b` are within `c / m` of each other: the
--| one-sided half of an absolute-difference bound after scaling by `m`.
theorem Nat.scaledAbsDiffLe ∀ (a b m c: Nat) (h: Nat.absDiff a b * m ≤ c): a * m ≤ b * m + c :=
  let d: Nat := Nat.absDiff a b
  let s: a * m ≤ (b + d) * m := Nat.leMulRight a (b + d) m (arithmetic)
  let e: (b + d) * m = b * m + d * m := algebra
  arithmetic

--| The error model's bound with the common unit `p` cancelled, from above:
--| `|a p − c p| k ≤ c p + p h` gives `a k ≤ c k + c + h`.
theorem Nat.relCancelUp ∀ (a c p k h: Nat)
    (pp: 0 < p)
    (err: Nat.absDiff (a * p) (c * p) * k ≤ c * p + p * h):
    a * k ≤ c * k + c + h :=
  let s: a * p * k ≤ c * p * k + (c * p + p * h) := Nat.scaledAbsDiffLe (a * p) (c * p) k (c * p + p * h) err
  let e1: a * p * k = a * k * p := algebra
  let e2: c * p * k + (c * p + p * h) = (c * k + c + h) * p := algebra
  Nat.cancelLe (a * k) (c * k + c + h) p pp (rewrite e1.flipped, e2.flipped then s)

--| The same bound from below: `c k ≤ a k + c + h`.
theorem Nat.relCancelDown ∀ (a c p k h: Nat)
    (pp: 0 < p)
    (err: Nat.absDiff (a * p) (c * p) * k ≤ c * p + p * h):
    c * k ≤ a * k + c + h :=
  let s: c * p * k ≤ a * p * k + (c * p + p * h) :=
    Nat.scaledAbsDiffLe (c * p) (a * p) k (c * p + p * h) (rewrite Nat.absDiffComm (c * p) (a * p) then err)
  let e1: c * p * k = c * k * p := algebra
  let e2: a * p * k + (c * p + p * h) = (a * k + c + h) * p := algebra
  Nat.cancelLe (c * k) (a * k + c + h) p pp (rewrite e1.flipped, e2.flipped then s)

--| The error model's two-sided bound with the common unit `p` cancelled: for
--| `aa = a p`, `cc = c p` and `hh = p h`, `|aa − cc| k ≤ cc + hh` gives both
--| `a k ≤ c k + c + h` and `c k ≤ a k + c + h`. (The equations let a caller
--| state the bound on its own terms, such as `Float.addRelError`'s.)
theorem Nat.relCancel ∀ (a c p k h aa cc hh: Nat)
    (pp: 0 < p)
    (ea: aa = a * p)
    (ec: cc = c * p)
    (eh: hh = p * h)
    (err: Nat.absDiff aa cc * k ≤ cc + hh):
    (a * k ≤ c * k + c + h) ∧ (c * k ≤ a * k + c + h) :=
  let e: Nat.absDiff (a * p) (c * p) * k ≤ c * p + p * h := rewrite ea.flipped, ec.flipped, eh.flipped then err
  Both (Nat.relCancelUp a c p k h pp e) (Nat.relCancelDown a c p k h pp e)

--| Regrouping for `relCancelScaled`: `r (v m) m = r (m m) v`.
theorem Nat.scaleLeft ∀ (r v m: Nat): r * (v * m) * m = r * (m * m) * v := algebra

--| Regrouping for `relCancelScaled`.
theorem Nat.scaleRight ∀ (wd v k m h: Nat):
    v * k * wd * m + (v * k * wd + v * m * h) = (wd * (k * m + k) + m * h) * v :=
  algebra

--| The error model's bound when both sides carry a scale `v` (and one a
--| further `m`): `|r v m − v k wd| m ≤ v k wd + v m h` gives
--| `r m m ≤ wd (k m + k) + m h`, with `v` cancelled.
theorem Nat.relCancelScaled ∀ (r wd v k m h: Nat)
    (pv: 0 < v)
    (err: Nat.absDiff (r * (v * m)) (v * k * wd) * m ≤ v * k * wd + v * m * h):
    r * (m * m) ≤ wd * (k * m + k) + m * h :=
  let a: r * (v * m) * m ≤ v * k * wd * m + (v * k * wd + v * m * h) :=
    Nat.scaledAbsDiffLe (r * (v * m)) (v * k * wd) m (v * k * wd + v * m * h) err
  let b: r * (m * m) * v ≤ (wd * (k * m + k) + m * h) * v :=
    rewrite (Nat.scaleLeft r v m).flipped, (Nat.scaleRight wd v k m h).flipped then a
  Nat.cancelLe (r * (m * m)) (wd * (k * m + k) + m * h) v pv b

--| Multiplying by a doubled factor commutes with doubling the product.
theorem Nat.doubleMul ∀ (j h: Nat): j * (h * 2) = (2 * j) * h := algebra
