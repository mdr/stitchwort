--| Day 7's puzzle examples, a cycle, and the parser's errors.

namespace Aoc.Year2020.Day07.Tests
import Aoc.Year2020.Day07 (..)
import Std (Fail, Nat, Result, Text)

def parsed (input: Text): Result Rules Text := Fail.toResult (() => parseRules input)

def part2 (input: Text): Result Nat Text := Fail.toResult (() => solvePart2 (parseRules input))

def example: Text := """
  light red bags contain 1 bright white bag, 2 muted yellow bags.
  dark orange bags contain 3 bright white bags, 4 muted yellow bags.
  bright white bags contain 1 shiny gold bag.
  muted yellow bags contain 2 shiny gold bags, 9 faded blue bags.
  shiny gold bags contain 1 dark olive bag, 2 vibrant plum bags.
  dark olive bags contain 3 faded blue bags, 4 dotted black bags.
  vibrant plum bags contain 5 faded blue bags, 6 dotted black bags.
  faded blue bags contain no other bags.
  dotted black bags contain no other bags.
  """

def example2: Text := """
  shiny gold bags contain 2 dark red bags.
  dark red bags contain 2 dark orange bags.
  dark orange bags contain 2 dark yellow bags.
  dark yellow bags contain 2 dark green bags.
  dark green bags contain 2 dark blue bags.
  dark blue bags contain 2 dark violet bags.
  dark violet bags contain no other bags.
  """

def lightRed: Colour := { shade = "light", hue = "red" }

test "example, the first rule" :=
  (parseRules example).all.take 1
    == [
      {
        colour = lightRed,
        contents = [
          { count = 1, colour = { shade = "bright", hue = "white" } },
          { count = 2, colour = { shade = "muted", hue = "yellow" } }
        ]
      }
    ]
test "example, an empty rule" := ((parseRules example).all.drop 8 |> .map .contents) == [[]]
test "example, the colours outside shiny gold" :=
  ((parseRules example).outside shinyGold).toList.map .name
    == ["bright white", "dark orange", "light red", "muted yellow"]
test "example, part 1" := solvePart1 (parseRules example) == 4
test "example, part 2" := solvePart2 (parseRules example) == 32
test "second example, part 1" := solvePart1 (parseRules example2) == 0
test "second example, part 2" := solvePart2 (parseRules example2) == 126

test "a bag with no rule holds nothing" := solvePart2 (parseRules "shiny gold bags contain 3 faded blue bags.") == 3

def cycleBelowShinyGold: Text := """
  shiny gold bags contain 1 dark red bag.
  dark red bags contain 2 dark blue bags.
  dark blue bags contain 1 dark red bag."""

test "a cycle below shiny gold" := part2 cycleBelowShinyGold == Err "the rules for shiny gold bags go round in a cycle"

def cycleThroughShinyGold: Text := """
  shiny gold bags contain 1 dark red bag.
  dark red bags contain 2 shiny gold bags."""

test "a cycle through shiny gold counts it for part 1" := solvePart1 (parseRules cycleThroughShinyGold) == 2

def cycleAwayFromShinyGold: Text := """
  shiny gold bags contain 2 faded blue bags.
  dark red bags contain 1 dark blue bag.
  dark blue bags contain 1 dark red bag."""

test "a cycle elsewhere is fine for part 2" := solvePart2 (parseRules cycleAwayFromShinyGold) == 2

test "one bag must be singular" :=
  parsed "light red bags contain 1 bright white bags." == Err "line 1, column 42: expected ', ' or '.', got 's.'"
test "a capital letter" :=
  parsed "Light red bags contain no other bags." == Err "line 1, column 1: expected a colour, 'a' to 'z', got 'L'"
test "a missing full stop" :=
  parsed "light red bags contain no other bags" == Err "line 1, column 37: expected '.', got the end of the line"
