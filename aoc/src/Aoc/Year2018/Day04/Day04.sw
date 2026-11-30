--| Advent of Code 2018, day 4: Repose Record. Each line is a note of what a
--| guard did and when, such as `[1518-11-01 00:05] falls asleep`; the lines
--| are not in time order.
--|
--|   $ stitchwort run Aoc.Year2018.Day04.main < inputs/2018/day04.txt
--|
--| The tests are in `Aoc.Year2018.Day04.Tests` (Tests/).

namespace Aoc.Year2018.Day04
import Std (Abort, Fail, IO, List, Map, Nat, NonEmptyList, Option, Parse, Text)

def main(): {IO, Fail} () :=
  let naps := IO.readAll() |> parseRecords |> reconstructNaps
  IO.print "Part 1: ${solvePart1 naps |> .orFail "nobody fell asleep"}"
  IO.print "Part 2: ${solvePart2 naps |> .orFail "nobody fell asleep"}"

--| A guard's ID, the number after `#` in `Guard #10 begins shift`.
type GuardId = Nat

--| One line of the input: when something happened, and what.
type Record = { time: Timestamp, event: Event }

--| A moment to the minute, `1518-11-01 00:05`. The fields run from the
--| largest unit to the smallest.
type Timestamp = { year: Nat, month: Nat, day: Nat, hour: Nat, minute: Nat }

type Event =
  --| `Guard #10 begins shift`.
  | BeginsShift (guard: GuardId)
  --| `falls asleep`, said of the guard on duty.
  | FallsAsleep
  --| `wakes up`, said of the guard on duty.
  | WakesUp

--| The puzzle input: one record per line, in no particular order.
def parseRecords (input: Text): {Fail} List Record := Parse.eachLine input record

--| One record, `[1518-11-01 00:05] falls asleep`.
def record(): {Parse Char} Record := { time = (Parse.char '['; timestamp()), event = (Parse.text "] "; event()) }

--| `1518-11-01 00:05`.
def timestamp(): {Parse Char} Timestamp := {
  year = Parse.nat(),
  month = (Parse.char '-'; Parse.nat()),
  day = (Parse.char '-'; Parse.nat()),
  hour = (Parse.char ' '; Parse.nat()),
  minute = (Parse.char ':'; Parse.nat())
}

--| `Guard #10 begins shift`, `falls asleep` or `wakes up`.
def event(): {Parse Char} Event := Parse.oneOf [
  () => BeginsShift (Parse.text "Guard #"; Parse.nat()) |> Parse.before " begins shift",
  () => Parse.pick [("falls asleep", FallsAsleep), ("wakes up", WakesUp)]
]

--| `1518-11-01 00:05`, as the input writes it.
def Timestamp.text (time: Timestamp): Text :=
  let twoDigits := (number: Nat) => Text.padLeft "${number}" 2 '0'
  "${time.year}-${twoDigits time.month}-${twoDigits time.day} ${twoDigits time.hour}:${twoDigits time.minute}"

--| Whether two moments fall on the same calendar day.
def Timestamp.sameDay (time other: Timestamp): Bool :=
  time.year == other.year && time.month == other.month && time.day == other.day

--| A spell of one guard asleep at their post, in minutes of the midnight
--| hour: asleep from `asleep` up to but not including `awake`, the minute
--| they wake up counting as awake.
type Nap = { guard: GuardId, asleep: Nat, awake: Nat }

--| Where the walk through the records has got to.
type Watch =
  --| No shift has begun yet.
  | BeforeShifts
  --| `guard` is on duty and awake.
  | Awake (guard: GuardId)
  --| `guard` is on duty and fell asleep at `since`.
  | Asleep (guard: GuardId) (since: Timestamp)

--| The naps the records describe, in time order. The records may come in
--| any order. The puzzle promises that a `falls asleep` or `wakes up`
--| belongs to the guard whose shift began most recently, and that both
--| happen in the midnight hour; we also assume each nap ends before the
--| shift does. Records that break any of these fail, naming the first one.
def reconstructNaps (records: List Record): {Fail} List Nap :=
  let (final, naps) := records.sort.foldLeft (BeforeShifts, []) (((watch, naps)) record =>
    let (next, nap) := watch.after record
    (next, nap.toList ++ naps))
  match final with
    | Asleep guard since => Fail.fail "guard #${guard} fell asleep at ${since.text} and never woke up"
    | _ => naps.reverse

--| Where the watch is after `record`, the next in time order, and the nap
--| it ends, if any.
def Watch.after (watch: Watch) (record: Record): {Fail} (Watch, Option Nap) :=
  let at := record.time.text
  match (record.event, watch) with
    | (BeginsShift next, Asleep guard since) =>
      Fail.fail "guard #${next} began a shift at ${at} while guard #${guard} was still asleep, since ${since.text}"
    | (BeginsShift guard, _) => (Awake guard, None)
    | (_, BeforeShifts) => Fail.fail "a guard fell asleep or woke up at ${at}, before any shift began"
    | (_, _) if record.time.hour != 0 => Fail.fail "a guard fell asleep or woke up at ${at}, outside the midnight hour"
    | (FallsAsleep, Awake guard) => (Asleep guard record.time, None)
    | (FallsAsleep, Asleep guard since) =>
      Fail.fail "guard #${guard} fell asleep at ${at} but was already asleep, since ${since.text}"
    | (WakesUp, Awake guard) => Fail.fail "guard #${guard} woke up at ${at} but wasn't asleep"
    | (WakesUp, Asleep guard since) =>
      if !since.sameDay record.time then
        Fail.fail "guard #${guard} fell asleep at ${since.text} and woke up on another day, at ${at}"
      else (Awake guard, Some { guard, asleep = since.minute, awake = record.time.minute })

--| How many minutes the nap lasts.
def Nap.length (nap: Nap): Nat := nap.awake - nap.asleep

--| The minutes of the midnight hour the guard was asleep.
def Nap.minutes (nap: Nap): List Nat := nap.asleep ..< nap.awake

--| Strategy 1: the guard asleep for the most minutes in all, times the minute
--| they were most often asleep. `None` if nobody slept. Ties go to the
--| smallest guard ID, and to the earliest minute (`maxBy` keeps the first).
def solvePart1 (naps: List Nap): Option Nat := Abort.toOption (() =>
  let (guard, guardNaps) :=
    naps.groupBy .guard |> .toList |> .maxBy (((_, guardNaps)) => guardNaps.sumBy .length) |> .orAbort
  let minute := mostAsleepMinute guardNaps |> .orAbort
  guard * minute)

--| The minute of the midnight hour that falls within the most of these naps.
--| `None` if every nap is empty. Ties go to the earliest minute.
def mostAsleepMinute (naps: NonEmptyList Nap): Option Nat := naps.flatMap .minutes |> Map.counts |> maxKeyBy .snd

--| The key of the entry with the largest `f (key, value)`, or `None` for an
--| empty map. Ties go to the smallest key, as `List.maxBy` keeps the first.
def maxKeyBy [auto ord: Ord b] (m: Map k v [ord := o]) (f: (k, v) → b): Option k := m.toList.maxBy f |> .map .fst

--| Strategy 2: of all guards, the one most often asleep on the same minute,
--| times that minute. `None` if nobody slept.
def solvePart2 (naps: List Nap): Option Nat :=
  [for nap in naps, minute in nap.minutes => (nap.guard, minute)]
    |> Map.counts
    |> maxKeyBy .snd
    |> .map (((guard, minute)) => guard * minute)
