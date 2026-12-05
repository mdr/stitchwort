namespace Aoc.Year2026.Day05.Tests
import Aoc.Year2026.Day05 (..)
import Std (Fail, Nat, Result, Set, Text)

def example: Text := "[9] [*9] [/2] [1->9] [oct] [bksp]\n"

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => parseButtons input |> solvePart1)

test "the example sums to 4268" := trySolve1 example == Ok 4268
def trySolve2 (input: Text): Result Nat Text := Fail.toResult (() => parseButtons input |> solvePart2)
test "the example's every reachable number sums to 35332647" := trySolve2 example == Ok 35332647
test "[*2] on 8192 finds nothing new" := findFresh [Times 2] (Set.singleton 8192) (Set.singleton 8192) |> .isEmpty
test "[*2] on 4096 finds 8192" := findFresh [Times 2] (Set.singleton 4096) (Set.singleton 4096) |> .toList == [8192]
test "[oct] twice turns 123 into 255" := Octal.press (Octal.press 123) == 255
test "[1->8] turns 101 into 808" := (Replace 1 8).press 101 == 808
test "[0->8] turns 0 into 8" := (Replace 0 8).press 0 == 8
test "[3] on 0 shows 3, then 33" := (Append 3).press ((Append 3).press 0) == 33
test "[bksp] on one digit leaves 0" := Backspace.press 2 == 0
