namespace Aoc.Year2026.Day04.Periodicity.Tests
import Aoc.Year2026.Day04 (Barcode, Stripe, parseBarcodes)
import Aoc.Year2026.Day04.Periodicity (..)
import Aoc.Year2026.Day04.Tests (example, inputBarcodes)
import Std (Array, Fail, List, Mod, Nat, NonEmptyList, Text)

def slowCorrelate (xs ys: List Nat): List Nat :=
  if xs.isEmpty then []
  else (0 ..< ys.length).map (shift => (0 ..< xs.length).sumBy (j => xs.getOr j 0 * ys.getOr (j + shift) 0))

def slowTransform [n: Nat] (root: Mod n) (xs: List (Mod n)): List (Mod n) :=
  (0 ..< xs.length).map (k => xs.withIndex.map ((j, x) => x * Mod.pow root (j * k)) |> .sum)

def slowGoodShift (codes: NonEmptyList Nat) (shift: Nat): Bool := (0 ..< codes.length - shift).all (j =>
  let a := codes.getOr j 0
  let b := codes.getOr (j + shift) 0
  a == 0 || b == 0 || a == b)

--| The barcodes in `text`, which the tests write well formed.
def barcodesOf (text: Text): NonEmptyList Barcode :=
  let unreadable: Barcode := { head = Stripe.Unreadable, tail = [] }
  Fail.toResult (() => parseBarcodes text) |> .getOrElse { head = unreadable, tail = [] }

def codesOf (line: Text): NonEmptyList Nat := Barcode.join (barcodesOf line) |> .map stripeCode

def fewestBothWays (line: Text): List Nat :=
  let barcode := Barcode.join (barcodesOf line)
  [fewestInstructions barcode, Aoc.Year2026.Day04.Barcode.fewestInstructions barcode]

test "the modulus found suits, at every size" := (0 ..< 12).all (width =>
  let size := Nat.pow 2 width
  (findTransformModulus size 5000 (width, byComputing)).suits size 5000)

test "the modulus found is prime and just above the bound" :=
  let chosen := findTransformModulus (size := 8) (bound := 1000) (3, byComputing)
  Nat.isPrime chosen.modulus ∧ chosen.modulus % 8 == 1 ∧ 1000 < chosen.modulus ∧ chosen.modulus < 1100

test "transform agrees with the direct sum" :=
  let chosen := findTransformModulus (size := 8) (bound := 100) (3, byComputing)
  let xs: List (Mod chosen.modulus) := [3, 1, 4, 1, 5, 9, 2, 6].map Mod.ofNat
  (transform chosen.rootMod (Array.fromList xs)).toList == slowTransform chosen.rootMod xs

test "the inverse transform undoes the transform" :=
  let chosen := findTransformModulus (size := 8) (bound := 100) (3, byComputing)
  let xs: Array (Mod chosen.modulus) := Array.fromList ([3, 1, 4, 1, 5, 9, 2, 6].map Mod.ofNat)
  (inverseTransform chosen.rootMod (transform chosen.rootMod xs)).toList == xs.toList

test "correlate agrees with the slow way, at lengths that aren't powers of two" :=
  let xs := (0 ..< 37).map (i => i * i % 101)
  let ys := (0 ..< 23).map (i => i * 7 % 13)
  correlate xs ys == slowCorrelate xs ys ∧ correlate ys xs == slowCorrelate ys xs

test "correlate of nothing is nothing" := correlate [] [1, 2] == [] ∧ correlate [1, 2] [] == []

test "correlate lines up shifts" := correlate [1, 2] [1, 2, 3] == [5, 8, 3]

test "a mismatch is zero exactly at the good shifts" :=
  let codes := codesOf "o??v???yr?g??bvb?\n"
  mismatches codes |> .withIndex |> .all ((shift, score) => (score == 0) == slowGoodShift codes shift)

test "r?g needs all three" := fewestBothWays "r?g\n" == [3, 3]

test "the puzzle's barcodes agree with the scan" := example.lines.all (line =>
  match fewestBothWays "${line}\n" with
    | [viaPeriods, viaScan] => viaPeriods == viaScan
    | _ => False)

test "all red then green, the scan's worst case" := fewestBothWays "${Text.repeat "r" 40}g\n" == [41, 41]

test "the joined example takes 16" :=
  fewestBothWays "rro??\n?g\n?g???\n??r?????\n??g?\n??\nyy?v?o\n???v\nb?g??\n?y??v?or\n????r?o\n??\n?????\n?r??v?r\n"
    == [16, 16]

test "real input, part 1" := solvePart1 (barcodesOf inputBarcodes) == 7984

test "real input, part 2" := solvePart2 (barcodesOf inputBarcodes) == 1999
