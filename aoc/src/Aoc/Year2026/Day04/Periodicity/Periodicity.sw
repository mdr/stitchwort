--| Day 4 again, from the literature: a barcode's fewest instructions is its smallest period as a
--| partial word, found in O(n log n) (Manea, Mercaş and Tiseanu 2014, Theorem 1). A shift is good
--| when the barcode laid over itself that far along has no clash; a length works when every
--| multiple of it is a good shift. All good shifts come from one wildcard self-match by
--| convolution (Clifford and Clifford 2007).
namespace Aoc.Year2026.Day04.Periodicity
import Aoc.Year2026.Day04 (Barcode, Color, Stripe, parseBarcodes)
import Aoc.Year2026.Day04.Periodicity.Roots (TransformModulus, nextPowerOfTwoIs)
import Std (Array, Bool, Fail, IO, List, Mod, Nat)

def main(): {IO, Fail} () :=
  let barcodes := IO.readAll() |> parseBarcodes
  IO.print "Part 1: ${solvePart1 barcodes}"
  IO.print "Part 2: ${solvePart2 barcodes}"

-- Colours must be positive: Clifford and Clifford's sum is zero only when every term is, which
-- needs every term non-negative.
def stripeCode: Stripe → Nat
  | Unreadable => 0
  | Seen Red => 1
  | Seen Orange => 2
  | Seen Yellow => 3
  | Seen Green => 4
  | Seen Blue => 5
  | Seen Violet => 6

--| For each shift `s`, `Σ j, a * b * (a - b)^2` over the overlapping codes `a` at `j` and `b` at
--| `j + s`: zero exactly when the shift is good. Each term is at most 2 * 6 * 4^2 = 192, so every
--| sum is at most `192 * length`, and the modulus is chosen above that so the sums come back
--| exactly. The sum is three correlations, `a³b - 2a²b² + ab³`, of the codes' powers with each
--| other, so three transforms serve them all: combined at the roots as in `correlate`, and
--| transformed back once.
def mismatches (codes: List Nat): List Nat :=
  if codes.isEmpty then []
  else
    let length := codes.length
    let size := Nat.nextPowerOfTwo (2 * length - 1)
    mismatchesModulo (findTransformModulus size (192 * length) (nextPowerOfTwoIs (2 * length - 1))) size codes

def mismatchesModulo (chosen: TransformModulus) (size: Nat) (codes: List Nat): List Nat :=
  let length := codes.length
  let root := chosen.rootMod
  let powerAtRoots := (exponent: Nat) => atRoots root size (codes.map (code => Mod.ofNat (Nat.pow code exponent)))
  let codes1 := powerAtRoots 1
  let codes2 := powerAtRoots 2
  let codes3 := powerAtRoots 3
  let at := (spectrum: Array (Mod chosen.modulus)) (index: Nat) => spectrum.getOr index Mod.zero
  let combined := Array.tabulate size (index =>
    let mirror := mirrored size index
    let squares := at codes2 mirror * at codes2 index
    at codes3 mirror * at codes1 index - squares - squares + at codes1 mirror * at codes3 index)
  inverseTransform root combined |> .toList |> .take length |> .map .value

def fewestInstructions (barcode: Barcode): Nat := shortestPeriod barcode.length (mismatches (barcode.map stripeCode))

--| The fewest instructions for a barcode of `length` stripes, from each shift's mismatch count.
def shortestPeriod (length: Nat) (mismatchCounts: List Nat): Nat :=
  let goodShift := mismatchCounts.map (count => count == 0) |> Array.fromList
  (1 ..= length).find (periodFits length goodShift) |> .getOrElse 0 -- only an empty barcode finds no length

--| Whether every multiple of `period` is a good shift.
def periodFits (length: Nat) (goodShift: Array Bool) (period: Nat): Bool :=
  List.stepRange period length period |> .all (shift => goodShift.getOr shift False)

def solvePart1 (barcodes: List Barcode): Nat := barcodes.sumBy fewestInstructions

def solvePart2 (barcodes: List Barcode): Nat := fewestInstructions barcodes.concat
