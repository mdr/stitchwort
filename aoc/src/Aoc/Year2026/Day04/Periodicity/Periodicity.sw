--| Day 4 again, from the literature: a barcode's fewest instructions is its smallest period as a
--| partial word, found in O(n log n) (Manea, Mercaş and Tiseanu 2014, Theorem 1). A shift is good
--| when the barcode laid over itself that far along has no clash; a length works when every
--| multiple of it is a good shift. All good shifts come from one wildcard self-match by
--| convolution (Clifford and Clifford 2007).
namespace Aoc.Year2026.Day04.Periodicity
import Aoc.Year2026.Day04 (Barcode, Color, Stripe, parseBarcodes)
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
--| `j + s`: zero exactly when the shift is good. Each term is at most 6 * 6 * 5^2 = 900, so a
--| barcode under a million stripes keeps every sum below `modulus` and a zero is a true zero.
--| The sum is three correlations, `a³b - 2a²b² + ab³`; the transform is linear, so they are
--| combined at the roots and transformed back once.
def mismatches (codes: List Nat): List Residue :=
  if codes.isEmpty then []
  else
    let length := codes.length
    let size := Nat.nextPowerOfTwo (2 * length - 1)
    let powers := (exponent: Nat) => codes.map (code => (Mod.ofNat (Nat.pow code exponent): Residue))
    let forward := (exponent: Nat) => atRoots size (powers exponent)
    let backward := (exponent: Nat) => atRoots size (powers exponent).reverse
    let codes1 := forward 1
    let codes2 := forward 2
    let codes3 := forward 3
    let reversed1 := backward 1
    let reversed2 := backward 2
    let reversed3 := backward 3
    let at := (spectrum: Array Residue) (index: Nat) => spectrum.getOr index Mod.zero
    let combined := Array.tabulate size (index =>
      let squares := at reversed2 index * at codes2 index
      at reversed3 index * at codes1 index - squares - squares + at reversed1 index * at codes3 index)
    inverseTransform (rootOfUnity size) combined |> .toList |> .drop (length - 1) |> .take length

def fewestInstructions (barcode: Barcode): Nat :=
  let length := barcode.length
  let goodShift := mismatches (barcode.map stripeCode) |> .map Mod.isZero |> Array.fromList
  let printableIn := (period: Nat) =>
    (1 ..= (length - 1) / period).all (multiple => goodShift.getOr (multiple * period) False)
  (1 ..= length).find printableIn |> .getOrElse 0 -- only an empty barcode finds no length

def solvePart1 (barcodes: List Barcode): Nat := barcodes.sumBy fewestInstructions

def solvePart2 (barcodes: List Barcode): Nat := fewestInstructions barcodes.concat
