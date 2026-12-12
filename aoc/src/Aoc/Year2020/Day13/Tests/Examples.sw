--| Day 13's puzzle examples, the parser, and the sieve's steps.

namespace Aoc.Year2020.Day13.Tests
import Aoc.Year2020.Day13 (..)
import Std (Fail, Option, Result, Text)

def parsed (input: Text): Result Notes Text := Fail.toResult (() => parseNotes input)

def example: Text := """
  939
  7,13,x,x,59,x,31,19
  """

--| The puzzle's further part 2 examples give only a schedule.
def schedule (line: Text): Text := "0\n${line}"

test "the example, part 1" := (parseNotes example).earliestBus == Some 295
test "the example, part 2" := (parseNotes example).earliestLineUp == Some 1068781
test "17,x,13,19" := (parseNotes (schedule "17,x,13,19")).earliestLineUp == Some 3417
test "67,7,59,61" := (parseNotes (schedule "67,7,59,61")).earliestLineUp == Some 754018
test "67,x,7,59,61" := (parseNotes (schedule "67,x,7,59,61")).earliestLineUp == Some 779210
test "67,7,x,59,61" := (parseNotes (schedule "67,7,x,59,61")).earliestLineUp == Some 1261476
test "1789,37,47,1889" := (parseNotes (schedule "1789,37,47,1889")).earliestLineUp == Some 1202161486

test "the example's notes" :=
  parseNotes example
    == {
      earliest = 939,
      schedule = [Listed 7, Listed 13, OutOfService, OutOfService, Listed 59, OutOfService, Listed 31, Listed 19]
    }
test "the example's buses" :=
  (parseNotes example).buses
    == [
      { id = 7, offset = 0 },
      { id = 13, offset = 1 },
      { id = 59, offset = 4 },
      { id = 31, offset = 6 },
      { id = 19, offset = 7 }
    ]

test "bus 59 leaves at 944, 5 minutes after 939" := ({ id = 59, offset = 0 }: Bus).nextDeparture 939 == 944
test "a bus leaving as you arrive needs no wait" := (parseNotes "10\n7,5").earliestBus == Some 0
test "on a tie the first listed bus wins" := (parseNotes "11\n4,6").earliestBus == Some 4

test "two buses with a common factor still line up" := (parseNotes (schedule "4,x,6")).earliestLineUp == Some 4
test "the period after them is their lcm, 12" :=
  Alignment.start.addAll [{ id = 4, offset = 0 }, { id = 6, offset = 2 }] == Some { time = 4, period = 12 }
test "stepping by the product of the IDs would skip 16 here" :=
  (parseNotes (schedule "4,x,6,x,5")).earliestLineUp == Some 16
test "buses that can never line up" := (parseNotes (schedule "4,6")).earliestLineUp == None
test "one bus lines up at once" := (parseNotes (schedule "x,x,5")).earliestLineUp == Some 3

test "a bus ID of 0 is rejected" := not (parsed "5\n0,7").isOk
test "an empty schedule is rejected" := not (parsed "5\n").isOk
test "a schedule with no bus in service" := (parseNotes "5\nx,x").earliestBus == None
