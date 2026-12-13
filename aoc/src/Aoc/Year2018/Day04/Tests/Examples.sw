--| Day 4's tests: the examples from the puzzle.

namespace Aoc.Year2018.Day04.Tests
import Aoc.Year2018.Day04 (..)
import Std (Fail, List, Result, Text)

def tryParseRecords (input: Text): Result (List Record) Text := Fail.toResult (() => parseRecords input)

--| The naps in `input`, or why it couldn't be read.
def tryNaps (input: Text): Result (List Nap) Text := Fail.toResult (() => parseRecords input |> reconstructNaps)

--| `solve`'s answer for the records in `input`, or why there is none.
def trySolve (solve: List Nap → {Fail} Nat) (input: Text): Result Nat Text :=
  Fail.toResult (() => parseRecords input |> reconstructNaps |> solve)

--| Whether the records in `input` are refused as not making sense.
def refused (input: Text): Bool := !(tryNaps input).isOk

--| The worked example, already in time order: guard #10 sleeps the most
--| (50 minutes), most often at minute 24, so the answer is 10 × 24 = 240.

def example: Text := """
  [1518-11-01 00:00] Guard #10 begins shift
  [1518-11-01 00:05] falls asleep
  [1518-11-01 00:25] wakes up
  [1518-11-01 00:30] falls asleep
  [1518-11-01 00:55] wakes up
  [1518-11-01 23:58] Guard #99 begins shift
  [1518-11-02 00:40] falls asleep
  [1518-11-02 00:50] wakes up
  [1518-11-03 00:05] Guard #10 begins shift
  [1518-11-03 00:24] falls asleep
  [1518-11-03 00:29] wakes up
  [1518-11-04 00:02] Guard #99 begins shift
  [1518-11-04 00:36] falls asleep
  [1518-11-04 00:46] wakes up
  [1518-11-05 00:03] Guard #99 begins shift
  [1518-11-05 00:45] falls asleep
  [1518-11-05 00:55] wakes up
  """

def oneOfEachEvent: Text := """
  [1518-11-01 00:00] Guard #10 begins shift
  [1518-11-01 00:05] falls asleep
  [1518-11-01 23:58] wakes up"""

test "parse, one of each event" :=
  tryParseRecords oneOfEachEvent
    == Ok [
      { time = { year = 1518, month = 11, day = 1, hour = 0, minute = Minute 0 }, event = BeginsShift (GuardId 10) },
      { time = { year = 1518, month = 11, day = 1, hour = 0, minute = Minute 5 }, event = FallsAsleep },
      { time = { year = 1518, month = 11, day = 1, hour = 23, minute = Minute 58 }, event = WakesUp }
    ]

test "parse, the example has 17 records" := tryParseRecords example |> .map .length == Ok 17

test "parse, an unknown event is refused" := !(tryParseRecords "[1518-11-01 00:05] dozes off").isOk

test "naps, the example" :=
  tryNaps example
    == Ok [
      { guard = GuardId 10, asleep = Minute 5, awake = Minute 25 },
      { guard = GuardId 10, asleep = Minute 30, awake = Minute 55 },
      { guard = GuardId 99, asleep = Minute 40, awake = Minute 50 },
      { guard = GuardId 10, asleep = Minute 24, awake = Minute 29 },
      { guard = GuardId 99, asleep = Minute 36, awake = Minute 46 },
      { guard = GuardId 99, asleep = Minute 45, awake = Minute 55 }
    ]

test "naps, the example's lines in reverse give the same naps" :=
  tryNaps (example.lines.reverse |> Text.joinWith "\n") == tryNaps example

test "naps, a guard who never sleeps has none" := tryNaps "[1518-11-01 23:58] Guard #99 begins shift" == Ok []

def asleepWhenNextShiftBegins: Text := """
  [1518-11-01 00:00] Guard #10 begins shift
  [1518-11-01 00:05] falls asleep
  [1518-11-01 23:58] Guard #99 begins shift"""

test "naps, a guard still asleep when the next shift begins is refused" := refused asleepWhenNextShiftBegins

test "naps, a guard asleep at the end is refused" :=
  refused "[1518-11-01 00:00] Guard #10 begins shift\n[1518-11-01 00:05] falls asleep"

test "naps, falling asleep before any shift is refused" := refused "[1518-11-01 00:05] falls asleep"

def sleepsOutsideMidnightHour: Text := """
  [1518-11-01 23:50] Guard #10 begins shift
  [1518-11-01 23:55] falls asleep
  [1518-11-02 00:05] wakes up"""

test "naps, sleeping outside the midnight hour is refused" := refused sleepsOutsideMidnightHour

def fallsAsleepTwice: Text := """
  [1518-11-01 00:00] Guard #10 begins shift
  [1518-11-01 00:05] falls asleep
  [1518-11-01 00:07] falls asleep"""

test "naps, falling asleep twice is refused" := refused fallsAsleepTwice

test "naps, waking while awake is refused" :=
  refused "[1518-11-01 00:00] Guard #10 begins shift\n[1518-11-01 00:05] wakes up"

def sleepsPastNextMidnight: Text := """
  [1518-11-01 00:00] Guard #10 begins shift
  [1518-11-01 00:05] falls asleep
  [1518-11-02 00:01] wakes up"""

test "naps, sleeping past the next midnight is refused" := refused sleepsPastNextMidnight

test "part 1, nobody sleeps" := Fail.toResult (() => solvePart1 []) == Err "nobody fell asleep"

test "part 1, the example" := trySolve solvePart1 example == Ok 240

def onlyEmptyNaps: Text := """
  [1518-11-01 00:00] Guard #10 begins shift
  [1518-11-01 00:05] falls asleep
  [1518-11-01 00:05] wakes up
  [1518-11-02 00:00] Guard #99 begins shift
  [1518-11-02 00:07] falls asleep
  [1518-11-02 00:07] wakes up"""

test "part 1, guards with only empty naps count as nobody sleeping" :=
  trySolve solvePart1 onlyEmptyNaps == Err "nobody fell asleep"

def twoGuardsAsleepEqually: Text := """
  [1518-11-01 00:00] Guard #10 begins shift
  [1518-11-01 00:05] falls asleep
  [1518-11-01 00:10] wakes up
  [1518-11-02 00:00] Guard #99 begins shift
  [1518-11-02 00:20] falls asleep
  [1518-11-02 00:25] wakes up"""

test "part 1, two guards asleep equally long is a tie" :=
  trySolve solvePart1 twoGuardsAsleepEqually == Err "2 guards tie for the most minutes asleep"

def twoEquallyCommonMinutes: Text := """
  [1518-11-01 00:00] Guard #10 begins shift
  [1518-11-01 00:05] falls asleep
  [1518-11-01 00:07] wakes up"""

test "part 1, a guard's two equally common minutes is a tie" :=
  trySolve solvePart1 twoEquallyCommonMinutes == Err "2 minutes tie for the most asleep"

test "part 2, nobody sleeps" := Fail.toResult (() => solvePart2 []) == Err "nobody fell asleep"

test "part 2, the example" := trySolve solvePart2 example == Ok 4455

def twoGuardsEachAsleepOnce: Text := """
  [1518-11-01 00:00] Guard #10 begins shift
  [1518-11-01 00:05] falls asleep
  [1518-11-01 00:06] wakes up
  [1518-11-02 00:00] Guard #99 begins shift
  [1518-11-02 00:20] falls asleep
  [1518-11-02 00:21] wakes up"""

test "part 2, two guards each asleep once at their own minute is a tie" :=
  trySolve solvePart2 twoGuardsEachAsleepOnce == Err "2 guard and minute pairs tie for the most asleep"
