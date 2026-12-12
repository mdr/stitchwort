--| Day 15's puzzle examples and the parser.

namespace Aoc.Year2020.Day15.Tests
import Aoc.Year2020.Day15 (..)
import Std (Fail, Result, Text)

def parsed (input: Text): Result Starting Text := Fail.toResult (() => parseStarting input)

test "the example's starting numbers" := (parseStarting "0,3,6\n").numbers.toList == [0, 3, 6]

test "the example's first ten turns" :=
  let starting := parseStarting "0,3,6"
  (1 ..= 10).map starting.numberSpoken == [0, 3, 6, 0, 3, 3, 1, 0, 4, 0]

test "turn 0 says nothing" := (parseStarting "0,3,6").numberSpoken 0 == 0

test "the example, part 1" := (parseStarting "0,3,6").numberSpoken 2020 == 436
test "1,3,2, part 1" := (parseStarting "1,3,2").numberSpoken 2020 == 1
test "2,1,3, part 1" := (parseStarting "2,1,3").numberSpoken 2020 == 10
test "1,2,3, part 1" := (parseStarting "1,2,3").numberSpoken 2020 == 27
test "2,3,1, part 1" := (parseStarting "2,3,1").numberSpoken 2020 == 78
test "3,2,1, part 1" := (parseStarting "3,2,1").numberSpoken 2020 == 438
test "3,1,2, part 1" := (parseStarting "3,1,2").numberSpoken 2020 == 1836

test "no starting numbers is an error" := not (parsed "").isOk
test "a starting number is a number" := not (parsed "0,x,6").isOk
