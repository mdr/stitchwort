--| Day 8's puzzle example, the ways a run ends, and the parser's errors.

namespace Aoc.Year2020.Day08.Tests
import Aoc.Year2020.Day08 (..)
import Std (Fail, Int, Result, Text)

def parsed (input: Text): Result Program Text := Fail.toResult (() => parseProgram input)

def part1 (input: Text): Result Int Text := Fail.toResult (() => solvePart1 (parseProgram input))

def part2 (input: Text): Result Int Text := Fail.toResult (() => solvePart2 (parseProgram input))

def example: Text := """
  nop +0
  acc +1
  jmp +4
  acc +3
  jmp -3
  acc -99
  acc +1
  jmp -4
  acc +6
  """

test "example, the instructions" :=
  (parseProgram example).instructions.take 3
    == [{ operation = Nop, argument = 0 }, { operation = Acc, argument = 1 }, { operation = Jmp, argument = 4 }]
test "example, a negative argument" :=
  ((parseProgram example).instructions.drop 5 |> .take 1 |> .map .argument) == [-99]
test "example, part 1" := solvePart1 (parseProgram example) == 5
test "example, part 2" := solvePart2 (parseProgram example) == 8

test "running off the end terminates" := (parseProgram "acc +2\nnop +0").code.run == Terminates 2
test "jumping just past the end terminates" := (parseProgram "jmp +2\nacc +5").code.run == Terminates 0
test "jumping further is outside the code" := (parseProgram "acc +1\njmp +2").code.run == JumpsAway 1
test "jumping before the start is outside the code" := (parseProgram "acc +1\njmp -2").code.run == JumpsAway 1
test "jmp +0 runs itself again" := (parseProgram "acc -3\njmp +0").code.run == Loops (-3)
test "part 1 needs a loop" := part1 "acc +1" == Err "the boot code terminates, with the accumulator at 1"
test "a repair to nop" := solvePart2 (parseProgram "acc +1\njmp +0\nacc +2") == 3
test "a repair to jmp" := solvePart2 (parseProgram "nop +2\njmp +0\nacc +4") == 4
test "no repair helps" :=
  part2 "jmp +0\njmp +0\nacc +1\njmp -1" == Err "no repair of one jmp or nop makes the boot code terminate"

test "an argument's sign is optional" := (parseProgram "acc 3").instructions == [{ operation = Acc, argument = 3 }]
test "an unknown operation" := parsed "mul +3" == Err "line 1, column 1: expected 'acc', 'jmp' or 'nop', got 'mul'"
test "a missing argument" := parsed "nop +" == Err "line 1, column 6: expected a number, got the end of the line"
