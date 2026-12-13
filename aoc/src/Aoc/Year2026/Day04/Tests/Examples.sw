namespace Aoc.Year2026.Day04.Tests
import Aoc.Year2026.Day04 (..)
import Std (Fail, Nat, Result, Text)

def example: Text := """
  rgbrgbrgbr
  ?rv
  o??v???y
  ??bg?v??
  ??b?????
  ???
  """

def tryFewest (line: Text): Result Nat Text := Fail.toResult (() => parseBarcodes line |> .sumBy .fewestInstructions)

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => parseBarcodes input |> solvePart1)

test "rgbrgbrgbr takes 3" := tryFewest "rgbrgbrgbr" == Ok 3
test "?rv takes 2" := tryFewest "?rv" == Ok 2
test "o??v???y takes 5" := tryFewest "o??v???y" == Ok 5
test "??bg?v?? takes 4" := tryFewest "??bg?v??" == Ok 4
test "??b????? takes 1" := tryFewest "??b?????" == Ok 1
test "??? takes 1" := tryFewest "???" == Ok 1
test "rgb takes 3, with no shorter length left to try" := tryFewest "rgb" == Ok 3
test "the example takes 16 in all" := trySolve1 example == Ok 16
test "a letter that isn't a colour fails" := !(trySolve1 "rx\n").isOk
test "an empty barcode fails" := !(trySolve1 "rg\n\nb\n").isOk
test "no barcodes fails" := !(trySolve1 "").isOk

def longExample: Text := """
  rro??
  ?g
  ?g???
  ??r?????
  ??g?
  ??
  yy?v?o
  ???v
  b?g??
  ?y??v?or
  ????r?o
  ??
  ?????
  ?r??v?r
  """

def trySolve2 (input: Text): Result Nat Text := Fail.toResult (() => parseBarcodes input |> solvePart2)

test "part 2, the joined example takes 16" := trySolve2 longExample == Ok 16
