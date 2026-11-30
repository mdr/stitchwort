--| The real puzzle input (inputs/2018/day03.txt), through `include`.
namespace Aoc.Year2018.Day03.Tests
import Aoc.Year2018.Day03 (..)
import Std (Fail, List, Result, Text)

def inputClaims: Result (List Claim) Text :=
  Fail.toResult (() => parseClaims (include "../../../../../inputs/2018/day03.txt"))

test "real input, every line is a claim" := inputClaims.map .length == Ok 1253

test "real input, part 1" := inputClaims.map solvePart1 == Ok 103806
test "real input, part 2" := inputClaims.map solvePart2 == Ok (Some 625)

test "real input, the other methods agree" :=
  inputClaims.map solvePart1Array == Ok 103806
    ∧ inputClaims.map solvePart1Quadtree == Ok 103806
    ∧ inputClaims.map solvePart2Array == Ok (Some 625)
    ∧ inputClaims.map solvePart2Quadtree == Ok (Some 625)
    ∧ inputClaims.map solvePart2Pairwise == Ok (Some 625)

test "real input, tiles and the sweep agree" :=
  inputClaims.map solvePart1Tiles == Ok 103806
    ∧ inputClaims.map solvePart2Tiles == Ok (Some 625)
    ∧ inputClaims.map solvePart1Sweep == Ok 103806
