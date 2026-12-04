--| Convolution by number-theoretic transform: the FFT done in arithmetic
--| modulo a number chosen for the input (Pollard 1971), with Cooley and Tukey's
--| radix-2 butterflies (1965). Exact, unlike a floating-point FFT, as long as
--| every true coefficient of the result is below the modulus.
namespace Aoc.Year2026.Day04.Periodicity
import Aoc.Year2026.Day04.Periodicity.Roots (TransformModulus, nextPowerOfTwoIs)
import Std (Array, List, Mod, Nat, Option)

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
def correlate (xs ys: List Nat): List Nat :=
  if xs.isEmpty || ys.isEmpty then []
  else
    let size := Nat.nextPowerOfTwo (xs.length + ys.length - 1)
    correlateModulo
      (findTransformModulus size (xs.sum * ys.sum) (nextPowerOfTwoIs (xs.length + ys.length - 1)))
      size
      xs
      ys

def correlateModulo (chosen: TransformModulus) (size: Nat) (xs ys: List Nat): List Nat :=
  let root := chosen.rootMod
  let xsAtRoots := atRoots root size (xs.map Mod.ofNat)
  let ysAtRoots := atRoots root size (ys.map Mod.ofNat)
  let products :=
    Array.tabulate size (index => xsAtRoots.getOr (mirrored size index) Mod.zero * ysAtRoots.getOr index Mod.zero)
  inverseTransform root products |> .toList |> .take ys.length |> .map .value
