namespace Aoc.Year2026.Day04.Periodicity.Tests
import Aoc.Year2026.Day04 (parseBarcodes)
import Aoc.Year2026.Day04.Periodicity (..)
import Aoc.Year2026.Day04.Tests (example, inputBarcodes)
import Std (Array, Fail, List, Mod, Nat, Result, Text)

def residues (xs: List Nat): List Residue := xs.map Mod.ofNat

def values (xs: List Residue): List Nat := xs.map .value

def slowConvolve (xs ys: List Nat): List Nat :=
  if xs.isEmpty || ys.isEmpty then []
  else
    (0 ..< xs.length + ys.length - 1).map (k =>
      (0 ..< xs.length).sumBy (i => if i ≤ k then xs.getOr i 0 * ys.getOr (k - i) 0 else 0))

def slowTransform (root: Residue) (xs: List Residue): List Residue :=
  (0 ..< xs.length).map (k => xs.withIndex.map ((j, x) => x * Mod.pow root (j * k)) |> .sum)

def slowGoodShift (codes: List Nat) (shift: Nat): Bool := (0 ..< codes.length - shift).all (j =>
  let a := codes.getOr j 0
  let b := codes.getOr (j + shift) 0
  a == 0 || b == 0 || a == b)

def codesOf (line: Text): Result (List Nat) Text :=
  Fail.toResult (() => parseBarcodes line |> .concat |> .map stripeCode)

def fewestBothWays (line: Text): Result (List Nat) Text := Fail.toResult (() =>
  let barcode := parseBarcodes line |> .concat
  [fewestInstructions barcode, Aoc.Year2026.Day04.Barcode.fewestInstructions barcode])

test "the root of unity has the order asked for" :=
  Mod.pow (rootOfUnity 8) 8 == Mod.one ∧ Mod.pow (rootOfUnity 8) 4 ≠ Mod.one

test "transform agrees with the direct sum" :=
  let xs := residues [3, 1, 4, 1, 5, 9, 2, 6]
  (transform (rootOfUnity 8) (Array.fromList xs)).toList == slowTransform (rootOfUnity 8) xs

test "the inverse transform undoes the transform" :=
  let xs := Array.fromList (residues [3, 1, 4, 1, 5, 9, 2, 6])
  (inverseTransform (rootOfUnity 8) (transform (rootOfUnity 8) xs)).toList == xs.toList

test "convolve multiplies polynomials" := values (convolve (residues [1, 2, 1]) (residues [3, 1])) == [3, 7, 5, 1]

test "convolve agrees with the slow way, at a length that isn't a power of two" :=
  let xs := (0 ..< 37).map (i => i * i % 101)
  let ys := (0 ..< 23).map (i => i * 7 % 13)
  values (convolve (residues xs) (residues ys)) == slowConvolve xs ys

test "convolve of nothing is nothing" := convolve [] (residues [1, 2]) == []

test "correlate lines up shifts" := values (correlate (residues [1, 2]) (residues [1, 2, 3])) == [5, 8, 3]

test "a mismatch is zero exactly at the good shifts" := match codesOf "o??v???yr?g??bvb?\n" with
  | Ok codes => mismatches codes |> .withIndex |> .all ((shift, score) => score.isZero == slowGoodShift codes shift)
  | Err _ => False

test "r?g needs all three" := fewestBothWays "r?g\n" == Ok [3, 3]

test "the puzzle's barcodes agree with the scan" := example.lines.all (line =>
  match fewestBothWays "${line}\n" with
    | Ok [viaPeriods, viaScan] => viaPeriods == viaScan
    | _ => False)

test "all red then green, the scan's worst case" := fewestBothWays "${Text.repeat "r" 40}g\n" == Ok [41, 41]

test "the joined example takes 16" :=
  fewestBothWays "rro??\n?g\n?g???\n??r?????\n??g?\n??\nyy?v?o\n???v\nb?g??\n?y??v?or\n????r?o\n??\n?????\n?r??v?r\n"
    == Ok [16, 16]

test "real input, part 1" := Fail.toResult (() => parseBarcodes inputBarcodes |> solvePart1) == Ok 7984

test "real input, part 2" := Fail.toResult (() => parseBarcodes inputBarcodes |> solvePart2) == Ok 1999
