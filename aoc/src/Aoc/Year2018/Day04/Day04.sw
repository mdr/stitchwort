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
type GuardId = new Nat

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
  () => BeginsShift (GuardId (Parse.text "Guard #"; Parse.nat())) |> Parse.before " begins shift",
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

--| The naps the records describe, in time order. The records may come in
--| any order. The puzzle promises that a `falls asleep` or `wakes up`
--| belongs to the guard whose shift began most recently, and that both
--| happen in the midnight hour; we also assume each nap ends before the
--| shift does. Records that break any of these fail.
--|
--| It parses the sorted records, not characters: the log is any number of
--| shifts, a shift is a `BeginsShift` record and any number of naps, and a
--| nap is a `FallsAsleep` record then a `WakesUp`.
def reconstructNaps (records: List Record): {Fail} List Nap :=
  let sorted := records.sort
  match Parse.whole sorted (() => Parse.many shift) with
    | Ok shifts => shifts.flatMap (naps => naps)
    | Err failure =>
      let at := sorted.get failure.offset |> .map (record => "at ${record.time.text}") |> .getOrElse "at the end"
      let why :=
        if failure.messages.isEmpty then "expected ${Parse.joinOr failure.expected}"
        else failure.messages |> Text.joinWith "; "
      Fail.fail "the records don't make sense ${at}: ${why}"

--| One shift: who began it, and the naps they took.
def shift(): {Parse Record} List Nap :=
  let guard := Parse.one "a shift beginning" .event.shiftGuard
  Parse.many (() => nap guard)

--| One nap of `guard`'s: falling asleep, then waking up, in the same
--| midnight hour.
def nap (guard: GuardId): {Parse Record} Nap :=
  let asleep := Parse.one "a guard falling asleep" .fellAsleep
  let awake := Parse.one "a guard waking up" .wokeUp
  if asleep.hour != 0 || awake.hour != 0 then
    Parse.fail "guard #${guard} slept from ${asleep.text} to ${awake.text}, outside the midnight hour"
  else if !asleep.sameDay awake then
    Parse.fail "guard #${guard} fell asleep at ${asleep.text} and woke up on another day, at ${awake.text}"
  else { guard, asleep = asleep.minute, awake = awake.minute }

--| When the record says the guard on duty fell asleep, if it says so.
def Record.fellAsleep (record: Record): Option Timestamp := match record.event with
  | FallsAsleep => Some record.time
  | _ => None

--| When the record says the guard on duty woke up, if it says so.
def Record.wokeUp (record: Record): Option Timestamp := match record.event with
  | WakesUp => Some record.time
  | _ => None

--| The guard whose shift this event begins, if it begins one.
def Event.shiftGuard: (event: Event) → Option GuardId
  | BeginsShift guard => Some guard
  | _ => None

--| How many minutes the nap lasts.
def Nap.length (nap: Nap): Nat := nap.awake - nap.asleep

--| The minutes of the midnight hour the guard was asleep.
def Nap.minutes (nap: Nap): List Nat := nap.asleep ..< nap.awake

--| Strategy 1: the guard asleep for the most minutes in all, times the minute
--| they were most often asleep. `None` if nobody slept; fails on a tie for
--| either, since the puzzle expects one answer.
def solvePart1 (naps: List Nap): {Fail} Option Nat := Abort.toOption (() =>
  let byGuard := naps.filter (.length > 0) |> .groupBy .guard
  let guard :=
    byGuard.maxKeysBy (_ guardNaps => guardNaps.sumBy .length) |> theOne "guards tie for the most minutes asleep"
  let minute := byGuard.get guard |> .orAbort |> mostAsleepMinute
  guard.value * minute)

--| The minute of the midnight hour that falls within the most of these naps.
--| Gives up if every nap is empty; fails on a tie.
def mostAsleepMinute (naps: NonEmptyList Nap): {Abort, Fail} Nat :=
  naps.flatMap .minutes |> Map.counts |> .maxKeysBy (_ count => count) |> theOne "minutes tie for the most asleep"

--| Strategy 2: of all guards, the one most often asleep on the same minute,
--| times that minute. `None` if nobody slept; fails on a tie.
def solvePart2 (naps: List Nap): {Fail} Option Nat := Abort.toOption (() =>
  let (guard, minute) :=
    [for nap in naps, minute in nap.minutes => (nap.guard, minute)]
      |> Map.counts
      |> .maxKeysBy (_ count => count)
      |> theOne "guard and minute pairs tie for the most asleep"
  guard.value * minute)

--| The one winner. Gives up if there is none; several winners fail, saying
--| how many tied and over what.
def theOne (winners: List a) (what: Text): {Abort, Fail} a := match winners with
  | [] => Abort.abort()
  | [winner] => winner
  | tied => Fail.fail "${tied.length} ${what}"
