--| Day 5's tests: the examples from the puzzle.

namespace Aoc.Year2018.Day05.Tests
import Aoc.Year2018.Day05 (..)
import Std (Fail, List, Result, Text)

--| The polymer `input` describes, fully reacted, written back as letters.
def tryReact (input: Text): Result Text Text := Fail.toResult (() =>
  parsePolymer input
    |> react
    |> .map (unit =>
      match unit.polarity with
        | Lower => unit.kind
        | Upper => unit.kind.toAsciiUpper)
    |> Text.fromList)

test "aA reacts to nothing" := tryReact "aA" == Ok ""

test "abBA: bB goes, leaving aA, which goes too" := tryReact "abBA" == Ok ""

test "abAB: no neighbours of one type, so nothing happens" := tryReact "abAB" == Ok "abAB"

test "aabAAB: aa and AA match in polarity, so nothing happens" := tryReact "aabAAB" == Ok "aabAAB"

--| The worked example: after every reaction, `dabCBAcaDA` remains, 10 units.
test "the example reacts to dabCBAcaDA" := tryReact "dabAcCaCBAcCcaDA" == Ok "dabCBAcaDA"

test "part 1, the example" := Fail.toResult (() => parsePolymer "dabAcCaCBAcCcaDA" |> solvePart1) == Ok 10

test "a polymer is letters only" := !(tryReact "ab1").isOk

--| Taking out every unit of one type, of either polarity, before reacting.
def tryWithout (kind: Char) (input: Text): Result Nat Text :=
  Fail.toResult (() => parsePolymer input |> .withoutType kind |> react |> .length)

test "without a/A, the example reacts to dbCBcD, 6 units" := tryWithout 'a' "dabAcCaCBAcCcaDA" == Ok 6
test "without b/B, the example reacts to daCAcaDA, 8 units" := tryWithout 'b' "dabAcCaCBAcCcaDA" == Ok 8
test "without c/C, the example reacts to daDA, 4 units" := tryWithout 'c' "dabAcCaCBAcCcaDA" == Ok 4
test "without d/D, the example reacts to abCBAc, 6 units" := tryWithout 'd' "dabAcCaCBAcCcaDA" == Ok 6

test "part 2, the example" := Fail.toResult (() => parsePolymer "dabAcCaCBAcCcaDA" |> solvePart2) == Ok (Some 4)

test "part 2, an empty polymer has no answer" := solvePart2 [] == None

--| Part 2 the direct way, taking each type out before any reaction: the
--| reference the solution, which reacts first, must agree with.
def shortestFilteringFirst (polymer: Polymer): Option Nat :=
  polymer.map .kind |> .unique |> .map (kind => polymer.withoutType kind |> react |> .length) |> .minimum

test "part 2, filtering first agrees on the example" :=
  Fail.toResult (() => parsePolymer "dabAcCaCBAcCcaDA" |> shortestFilteringFirst) == Ok (Some 4)

test "part 2, a polymer that reacts away entirely leaves 0" :=
  Fail.toResult (() => parsePolymer "abBA" |> solvePart2) == Ok (Some 0)
