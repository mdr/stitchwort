--| Day 16's puzzle examples, the parser, and the elimination on its own.

namespace Aoc.Year2020.Day16.Tests
import Aoc.Year2020.Day16 (..)
import Std (Fail, Option, Result, Text)

def parsed (input: Text): Result Notes Text := Fail.toResult (() => parseNotes input)

--| Part 1's example: three of the four nearby tickets have a value no
--| field allows (4, 55 and 12).

def example: Text := """
  class: 1-3 or 5-7
  row: 6-11 or 33-44
  seat: 13-40 or 45-50

  your ticket:
  7,1,14

  nearby tickets:
  7,3,47
  40,4,50
  55,2,20
  38,6,12
  """

--| Part 2's example, where every ticket is valid.

def example2: Text := """
  class: 0-1 or 4-19
  row: 0-5 or 8-19
  seat: 0-13 or 16-19

  your ticket:
  11,12,13

  nearby tickets:
  3,9,18
  15,1,5
  5,14,9
  """

test "the example's notes" :=
  let notes := parseNotes example
  (notes.rules.map (.field), notes.yours.values, notes.nearby.map (.values))
    == (["class", "row", "seat"], [7, 1, 14], [[7, 3, 47], [40, 4, 50], [55, 2, 20], [38, 6, 12]])

test "the example's second rule" :=
  (parseNotes example).rules.get 1
    == Some { field = "row", first = { low = 6, high = 11 }, second = { low = 33, high = 44 } }

test "the example, part 1" := (parseNotes example).errorRate == 71
test "the example, one valid ticket" := (parseNotes example).validTickets.map (.values) == [[7, 3, 47]]

test "the example 2, part 1" := (parseNotes example2).errorRate == 0
test "the example 2's order: row, class, seat" :=
  (parseNotes example2).fieldOrder.map (.map (.field)) == Some ["row", "class", "seat"]
test "the example's order: row, class, seat" :=
  (parseNotes example).fieldOrder.map (.map (.field)) == Some ["row", "class", "seat"]
test "no departure fields multiply to 1" := (parseNotes example2).departureProduct == Some 1

test "the example 2's candidates" :=
  (parseNotes example2).candidates.map (.map (.field)) == [["row"], ["class", "row"], ["class", "row", "seat"]]

test "range ends are included" := ({ low = 3, high = 5 }: Range).contains 3 && ({ low = 3, high = 5 }: Range).contains 5
test "a departure field" :=
  ({ field = "departure time", first = { low = 0, high = 1 }, second = { low = 2, high = 3 } }: Rule).isDeparture

def twoFieldsThatFitEverywhere: Text := """
  a: 0-9 or 10-19
  b: 0-9 or 10-19

  your ticket:
  1,2

  nearby tickets:
  3,4"""

test "two fields that fit everywhere don't settle" :=
  (parseNotes twoFieldsThatFitEverywhere).fieldOrder.map (.map (.field)) == None

def ticketWithTooFewValues: Text := """
  a: 0-1 or 2-3
  b: 4-5 or 6-7

  your ticket:
  1,4

  nearby tickets:
  1"""

test "a ticket with too few values doesn't settle" :=
  (parseNotes ticketWithTooFewValues).fieldOrder.map (.map (.field)) == None

def twoDepartureFields: Text := """
  departure a: 0-1 or 2-3
  b: 4-5 or 6-7
  departure c: 8-9 or 10-11

  your ticket:
  4,10,3

  nearby tickets:
  5,9,1"""

test "the departure product" := (parseNotes twoDepartureFields).departureProduct == Some 30

test "the notes need your ticket" := not (parsed "a: 0-1 or 2-3\n\nnearby tickets:\n1").isOk

def ruleWithOneRange: Text := """
  a: 0-1

  your ticket:
  1

  nearby tickets:
  1"""

test "a rule has two ranges" := not (parsed ruleWithOneRange).isOk
