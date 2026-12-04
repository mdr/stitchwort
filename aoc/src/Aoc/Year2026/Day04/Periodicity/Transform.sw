--| Convolution by number-theoretic transform: the FFT done in arithmetic
--| modulo a prime (Pollard 1971), with Cooley and Tukey's radix-2 butterflies
--| (1965). Exact, unlike a floating-point FFT, as long as every true
--| coefficient of the result is below `modulus`.
namespace Aoc.Year2026.Day04.Periodicity
import Std (Array, List, Mod, Nat)

def modulus: Nat := 998244353

type Residue = Mod 998244353

-- 998244353 = 119 * 2^23 + 1 and 3 generates its nonzero residues, so it has a root of unity of
-- every power-of-two order up to 2^23.
def rootOfUnity (order: Nat): Residue := Mod.pow (Mod.ofNat 3) ((modulus - 1) / order)

def inverse (x: Residue): Residue := x.inv.getOrElse Mod.zero

--| The values of the polynomial with coefficients `values` at the powers of `root`, whose order
--| must be `values.size`, a power of two.
def transform (root: Residue) (values: Array Residue): Array Residue :=
  let size := values.size
  let width := Nat.log2 size
  let rootPowers := (1 ..< size / 2).foldLeft (Array.fromList [Mod.one]) (powers _ =>
    powers.push (powers.getOr (powers.size - 1) Mod.one * root))
  let reordered := Array.tabulate size (index => values.getOr (Nat.reverseBits width index) Mod.zero)
  def butterflies (half: Nat) (before: Array Residue): Array Residue :=
    let stride := size / (2 * half)
    (0 ..< size / 2).foldLeft before (array butterfly =>
      let offset := butterfly % half
      let low := butterfly / half * 2 * half + offset
      let high := low + half
      let u := array.getOr low Mod.zero
      let v := array.getOr high Mod.zero * rootPowers.getOr (offset * stride) Mod.one
      (array.set low (u + v)).set high (u - v))
  (0 ..< width).foldLeft reordered (array level => butterflies (Nat.pow 2 level) array)

def inverseTransform (root: Residue) (values: Array Residue): Array Residue :=
  let scale := inverse (Mod.ofNat values.size)
  transform (inverse root) values |> .map (value => value * scale)

--| The transform of `coefficients` padded with zeros to `size`, a power of two.
def atRoots (size: Nat) (coefficients: List Residue): Array Residue :=
  transform (rootOfUnity size) (Array.fromList (coefficients.padRight size Mod.zero))

--| Where to read a transform to get the transform of its input reversed: at the root's inverse
--| power, `size - index`, wrapping to 0.
def mirrored (size index: Nat): Nat := (size - index) % size

--| `Σ j, xs[j] * ys[j + shift]` for each `shift` below `ys.length`: at each root, `xs` read
--| mirrored times `ys`, transformed back. The padding to at least `xs.length + ys.length - 1`
--| stops `j + shift` wrapping round.
def correlate (xs ys: List Residue): List Residue :=
  if xs.isEmpty || ys.isEmpty then []
  else
    let size := Nat.nextPowerOfTwo (xs.length + ys.length - 1)
    let xsAtRoots := atRoots size xs
    let ysAtRoots := atRoots size ys
    let products :=
      Array.tabulate size (index => xsAtRoots.getOr (mirrored size index) Mod.zero * ysAtRoots.getOr index Mod.zero)
    inverseTransform (rootOfUnity size) products |> .toList |> .take ys.length
