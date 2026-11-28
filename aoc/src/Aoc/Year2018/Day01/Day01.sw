--| Advent of Code 2018, day 1: Chronal Calibration. Starting from a
--| frequency of 0, apply each change (`+6`, `-3`) in turn; part 1 is the
--| resulting frequency. Part 2 repeats the list of changes over and over,
--| and is the first frequency reached twice.
--|
--|   $ stitchwort run Aoc.Year2018.Day01.main < inputs/2018/day01.txt
--|
--| The tests are in `Aoc.Year2018.Day01.Tests` (Tests/).

namespace Aoc.Year2018.Day01
import Std (Fail, IO, Int, List, NonEmptyList, Parse, Result, Set, Stream)

def main(): {IO, Fail} () :=
  let changes := parseChanges IO.readAll()
  IO.print "Part 1: ${solvePart1 changes}"
  IO.print "Part 2: ${solvePart2 changes |> .orFail "no frequency is reached twice"}"

--| The puzzle input: one change per line, such as `+6` or `-3`, and at
--| least one.
def parseChanges (input: Text): {Fail} NonEmptyList Int :=
  Parse.eachLine input Parse.int |> .nonEmpty |> .orFail "no changes in the input"

--| `parseChanges` as a value: `Ok changes`, or `Err` with its message.
--| Tests and proofs say "`input` parses as `changes`" with it.
def tryParseChanges (input: Text): Result (NonEmptyList Int) Text := Fail.toResult (() => parseChanges input)

def solvePart1 (changes: NonEmptyList Int): Int := changes.sum

--| The first frequency reached twice, going through the changes over and
--| over, or `None` if no frequency is ever reached twice (as for `+1`).
--| Only the first `passesToCheck` passes can hold a first repeat, so the
--| search stops after them: that many passes of changes, and the starting 0.
def solvePart2 (changes: NonEmptyList Int): Option Int :=
  let bound := (Pass.ofChanges changes).passesToCheck * changes.length + 1
  Stream.cycle changes |> .scan 0 (+) |> .findRepeat bound |> .map .value

--| One pass through the list of changes, starting from 0: the change in
--| frequency by its end, and the lowest and highest frequencies it reaches,
--| counting the starting 0.
type Pass = { net: Int, lowest: Int, highest: Int }

def Pass.ofChanges (changes: NonEmptyList Int): Pass :=
  let frequencies := changes.scanLeft 0 (+)
  { net = frequencies.last, lowest = frequencies.minimum, highest = frequencies.maximum }

--| How many passes to check for a repeat, counting the first: 1 means only
--| the first pass. Every pass after them lies wholly above the first pass's
--| range (or below it, when the pass goes down). With a net change of 0, the
--| first pass ends where it started, so it holds a repeat.
def Pass.passesToCheck (pass: Pass): Nat := match Int.compare pass.net 0 with
  | Greater | Less => ((pass.highest - pass.lowest) / pass.net.abs + 1).toNat
  | Equal => 1

--| Part 2 by the repeat lines, without going round the passes. Every pass
--| adds the same net change, so a first-pass moment's frequency comes back
--| a whole number of net changes later, one pass after another: its repeat
--| line. A frequency repeats when a line reaches a frequency of the first
--| pass, and the answer is the earliest such meeting:
--|
--| * a repeat within the first pass comes before any meeting;
--| * with no net change, the first pass ends back at 0;
--| * otherwise lines only meet within a group of frequencies ([`placeOf`]),
--|   and the line from each moment meets the nearest frequency above it in
--|   its group first (`Moment.meeting`); the earliest of those is the answer;
--| * if no group holds two moments, no frequency is ever reached twice.
--|
--| It agrees with `solvePart2`, in about `L log L` steps for `L` changes
--| whatever the net change, where `solvePart2` searches a pass for each net
--| change that fits in the first pass's range.
def solvePart2Modular (changes: NonEmptyList Int): Option Int :=
  match Stream.cycle changes |> .scan 0 (+) |> .findRepeat changes.length with
    | Some repeat => Some repeat.value
    | None =>
      if (Pass.ofChanges changes).net == 0 then Some 0 else Meeting.firsts changes |> .minBy .moment |> .map .frequency

--| The first meeting on each first-pass moment's repeat line that meets
--| one, when the passes have a net change.
def Meeting.firsts (changes: NonEmptyList Int): List Meeting :=
  let net := (Pass.ofChanges changes).net
  let moments := Moment.firstPass changes
  let places := moments.map (moment => placeOf net moment.frequency) |> Set.fromList
  moments.filterMap (start => start.meeting net changes.length places)

--| A moment of the first pass: `position` changes in (fewer than all of
--| them), at `frequency`.
type Moment = { position: Nat, frequency: Int }

--| The first pass's moments, after 0 changes up to one short of all of them.
def Moment.firstPass (changes: NonEmptyList Int): List Moment :=
  (changes.toList.scanLeft 0 (+)).toList.take changes.length
    |> .withIndex
    |> .map (((position, frequency)) => { position, frequency })

--| A frequency's place on the repeat lines, as `(group, level)`, for passes
--| whose net change is `net` (not 0). Measured the way the passes go, its
--| height is `level` steps of `|net|` and `group` more (never negative). A
--| pass lifts each moment's frequency one level and keeps it in its group, so
--| two moments' lines can only meet within a group.
def placeOf (net frequency: Int): (Int, Int) :=
  let height := if net < 0 then 0 - frequency else frequency
  (height % net.abs, height / net.abs)

--| A repeat line meeting a frequency of the first pass: at `moment` the
--| frequency is `frequency` again.
type Meeting = { moment: Nat, frequency: Int }

--| The first meeting on the repeat line from `start`, among `places`, the
--| first pass's places: the nearest place above `start`'s, if it is in the
--| same group, is reached as many passes later as it is levels higher.
def Moment.meeting (start: Moment) (net: Int) (length: Nat) (places: Set (Int, Int)): Option Meeting :=
  let (group, level) := placeOf net start.frequency
  places.above (group, level)
    |> match some
      | Some (nextGroup, nextLevel) if nextGroup == group =>
        let passes := (nextLevel - level).toNat
        { moment = passes * length + start.position, frequency = start.frequency + passes.toInt * net }
