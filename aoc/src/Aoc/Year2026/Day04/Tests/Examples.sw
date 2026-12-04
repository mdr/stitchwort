namespace Aoc.Year2026.Day04.Tests
import Aoc.Year2026.Day04 (..)
import Std (Fail, Nat, Result, Text)

def example: Text := "rgbrgbrgbr\n?rv\no??v???y\n??bg?v??\n??b?????\n???\n"

def tryFewest (line: Text): Result Nat Text := Fail.toResult (() => parseBarcodes line |> .sumBy .fewestInstructions)

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => parseBarcodes input |> solvePart1)

test "rgbrgbrgbr takes 3" := tryFewest "rgbrgbrgbr" == Ok 3
test "?rv takes 2" := tryFewest "?rv" == Ok 2
test "o??v???y takes 5" := tryFewest "o??v???y" == Ok 5
test "??bg?v?? takes 4" := tryFewest "??bg?v??" == Ok 4
test "??b????? takes 1" := tryFewest "??b?????" == Ok 1
test "??? takes 1" := tryFewest "???" == Ok 1
test "the example takes 16 in all" := trySolve1 example == Ok 16
test "a letter that isn't a colour fails" := !(trySolve1 "rx\n").isOk
