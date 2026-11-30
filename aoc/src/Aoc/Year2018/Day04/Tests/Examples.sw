--| Day 4's tests: the examples from the puzzle.

namespace Aoc.Year2018.Day04.Tests
import Aoc.Year2018.Day04 (..)
import Std (Fail, List, Result, Text)

def tryParseRecords (input: Text): Result (List Record) Text := Fail.toResult (() => parseRecords input)

--| The naps in `input`, or why it couldn't be read.
def tryNaps (input: Text): Result (List Nap) Text := Fail.toResult (() => parseRecords input |> reconstructNaps)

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

test "parse, one of each event" :=
  tryParseRecords
      "[1518-11-01 00:00] Guard #10 begins shift\n[1518-11-01 00:05] falls asleep\n[1518-11-01 23:58] wakes up"
    == Ok [
      { time = { year = 1518, month = 11, day = 1, hour = 0, minute = 0 }, event = BeginsShift 10 },
      { time = { year = 1518, month = 11, day = 1, hour = 0, minute = 5 }, event = FallsAsleep },
      { time = { year = 1518, month = 11, day = 1, hour = 23, minute = 58 }, event = WakesUp }
    ]

test "parse, the example has 17 records" := tryParseRecords example |> .map .length == Ok 17

test "parse, an unknown event is refused" := !(tryParseRecords "[1518-11-01 00:05] dozes off").isOk

test "naps, the example" :=
  tryNaps example
    == Ok [
      { guard = 10, asleep = 5, awake = 25 },
      { guard = 10, asleep = 30, awake = 55 },
      { guard = 99, asleep = 40, awake = 50 },
      { guard = 10, asleep = 24, awake = 29 },
      { guard = 99, asleep = 36, awake = 46 },
      { guard = 99, asleep = 45, awake = 55 }
    ]

test "naps, the example's lines in reverse give the same naps" :=
  tryNaps (example.lines.reverse |> Text.joinWith "\n") == tryNaps example

test "naps, a guard who never sleeps has none" := tryNaps "[1518-11-01 23:58] Guard #99 begins shift" == Ok []

test "naps, a guard still asleep when the next shift begins is refused" :=
  tryNaps
      "[1518-11-01 00:00] Guard #10 begins shift\n[1518-11-01 00:05] falls asleep\n[1518-11-01 23:58] Guard #99 begins shift"
    == Err "guard #99 began a shift at 1518-11-01 23:58 while guard #10 was still asleep, since 1518-11-01 00:05"

test "naps, a guard asleep at the end is refused" :=
  tryNaps "[1518-11-01 00:00] Guard #10 begins shift\n[1518-11-01 00:05] falls asleep"
    == Err "guard #10 fell asleep at 1518-11-01 00:05 and never woke up"

test "naps, falling asleep before any shift is refused" :=
  tryNaps "[1518-11-01 00:05] falls asleep"
    == Err "a guard fell asleep or woke up at 1518-11-01 00:05, before any shift began"

test "naps, sleeping outside the midnight hour is refused" :=
  tryNaps "[1518-11-01 23:50] Guard #10 begins shift\n[1518-11-01 23:55] falls asleep\n[1518-11-02 00:05] wakes up"
    == Err "a guard fell asleep or woke up at 1518-11-01 23:55, outside the midnight hour"

test "naps, falling asleep twice is refused" :=
  tryNaps "[1518-11-01 00:00] Guard #10 begins shift\n[1518-11-01 00:05] falls asleep\n[1518-11-01 00:07] falls asleep"
    == Err "guard #10 fell asleep at 1518-11-01 00:07 but was already asleep, since 1518-11-01 00:05"

test "naps, waking while awake is refused" :=
  tryNaps "[1518-11-01 00:00] Guard #10 begins shift\n[1518-11-01 00:05] wakes up"
    == Err "guard #10 woke up at 1518-11-01 00:05 but wasn't asleep"

test "naps, sleeping past the next midnight is refused" :=
  tryNaps "[1518-11-01 00:00] Guard #10 begins shift\n[1518-11-01 00:05] falls asleep\n[1518-11-02 00:01] wakes up"
    == Err "guard #10 fell asleep at 1518-11-01 00:05 and woke up on another day, at 1518-11-02 00:01"

test "part 1, nobody sleeps" := solvePart1 [] == None

test "part 1, the example" := tryNaps example |> .map solvePart1 == Ok (Some 240)

test "part 2, the example" := tryNaps example |> .map solvePart2 == Ok (Some 4455)
