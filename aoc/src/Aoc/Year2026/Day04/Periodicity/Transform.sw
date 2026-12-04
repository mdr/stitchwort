--| Convolution by number-theoretic transform: the FFT done in arithmetic
--| modulo a number chosen for the input (Pollard 1971), with Cooley and Tukey's
--| radix-2 butterflies (1965). Exact, unlike a floating-point FFT, as long as
--| every true coefficient of the result is below the modulus.
namespace Aoc.Year2026.Day04.Periodicity
import Std (Array, List, Mod, Nat, Option)

--| A modulus with a root of unity for transforms of some size.
type TransformModulus = { modulus: Nat, root: Nat }

def TransformModulus.rootMod (chosen: TransformModulus): Mod chosen.modulus := Mod.ofNat chosen.root

--| Whether transforms of `size` points, a power of two, are exact and invertible modulo
--| `chosen.modulus` for results below `bound`. `root ^ (size / 2) = -1` is all the transform
--| needs, in any modulus: the sum of `root ^ (j * k)` over `j` is then zero for every `k` that
--| isn't a multiple of `size`, which is what lets the inverse transform undo it.
def TransformModulus.suits (chosen: TransformModulus) (size bound: Nat): Bool :=
  let root := chosen.rootMod
  bound < chosen.modulus
    && (size == 1 || Mod.pow root (size / 2) == Mod.neg Mod.one)
    && (Mod.inv (Mod.ofNat size: Mod chosen.modulus)).isSome

--| The first `g ^ ((modulus - 1) / size)`, for `g` from `base` up to `modulus`, that suits.
--| For a prime modulus that is `1` more than a multiple of `size`, it is found at the first `g`
--| that isn't a square modulo it.
def rootFrom (modulus size bound base: Nat): Option TransformModulus
    decreasing modulus - base
:=
  if below: Nat.leq (base + 1) modulus = True then
    let power: Mod modulus := Mod.pow (Mod.ofNat base) ((modulus - 1) / size)
    let candidate := { modulus, root = power.value }
    if candidate.suits size bound then Some candidate
    else rootFrom modulus size bound (base + 1) [decreasing := arithmetic]
  else None

def IsPowerOfTwo (n: Nat): Prop := ∃ (k: Nat) => n = Nat.pow 2 k

theorem nextPowerOfTwoIs ∀ (n: Nat): IsPowerOfTwo (Nat.nextPowerOfTwo n) := (Nat.ceilLog2 n, byComputing)

--| A modulus for transforms of `size` points whose results are below `bound`: the first prime
--| `multiple * size + 1` above `bound` with a suitable root. One exists only when `size` is a power
--| of two: for an odd size the root would have to be -1 and of odd order. Partial until that
--| prime's existence is proved.
def findTransformModulus (size bound: Nat) (powerOfTwo: IsPowerOfTwo size): {Partial} TransformModulus :=
  searchFrom size bound powerOfTwo (bound / size + 1)

def searchFrom (size bound: Nat) (powerOfTwo: IsPowerOfTwo size) (multiple: Nat): {Partial} TransformModulus :=
  let candidate := multiple * size + 1
  match (if Nat.isPrime candidate then rootFrom candidate size bound 2 else None) with
    | Some chosen => chosen
    | None => searchFrom size bound powerOfTwo (multiple + 1)

def inverse [n: Nat] (x: Mod n): Mod n := x.inv.getOrElse Mod.zero

--| The values of the polynomial with coefficients `values` at the powers of `root`, whose order
--| must be `values.size`, a power of two.
def transform [n: Nat] (root: Mod n) (values: Array (Mod n)): Array (Mod n) :=
  let size := values.size
  let width := Nat.log2 size
  let rootPowers := (1 ..< size / 2).foldLeft (Array.fromList [Mod.one]) (powers _ =>
    powers.push (powers.getOr (powers.size - 1) Mod.one * root))
  let reordered := Array.tabulate size (index => values.getOr (Nat.reverseBits width index) Mod.zero)
  def butterflies (half: Nat) (before: Array (Mod n)): Array (Mod n) :=
    let stride := size / (2 * half)
    (0 ..< size / 2).foldLeft before (array butterfly =>
      let offset := butterfly % half
      let low := butterfly / half * 2 * half + offset
      let high := low + half
      let u := array.getOr low Mod.zero
      let v := array.getOr high Mod.zero * rootPowers.getOr (offset * stride) Mod.one
      (array.set low (u + v)).set high (u - v))
  (0 ..< width).foldLeft reordered (array level => butterflies (Nat.pow 2 level) array)

def inverseTransform [n: Nat] (root: Mod n) (values: Array (Mod n)): Array (Mod n) :=
  let scale := inverse (Mod.ofNat values.size)
  transform (inverse root) values |> .map (value => value * scale)

--| The transform of `coefficients` padded with zeros to `size`, the order of `root`.
def atRoots [n: Nat] (root: Mod n) (size: Nat) (coefficients: List (Mod n)): Array (Mod n) :=
  transform root (Array.fromList (coefficients.padRight size Mod.zero))

--| Where to read a transform to get the transform of its input reversed: at the root's inverse
--| power, `size - index`, wrapping to 0.
def mirrored (size index: Nat): Nat := (size - index) % size

--| `Σ j, xs[j] * ys[j + shift]` for each `shift` below `ys.length`: at each root, `xs` read
--| mirrored times `ys`, transformed back. The padding to at least `xs.length + ys.length - 1`
--| stops `j + shift` wrapping round, and every sum is at most `xs.sum * ys.sum`.
def correlate (xs ys: List Nat): {Partial} List Nat :=
  if xs.isEmpty || ys.isEmpty then []
  else
    let size := Nat.nextPowerOfTwo (xs.length + ys.length - 1)
    let chosen := findTransformModulus size (xs.sum * ys.sum) (nextPowerOfTwoIs (xs.length + ys.length - 1))
    let root := chosen.rootMod
    let xsAtRoots := atRoots root size (xs.map Mod.ofNat)
    let ysAtRoots := atRoots root size (ys.map Mod.ofNat)
    let products :=
      Array.tabulate size (index => xsAtRoots.getOr (mirrored size index) Mod.zero * ysAtRoots.getOr index Mod.zero)
    inverseTransform root products |> .toList |> .take ys.length |> .map .value
