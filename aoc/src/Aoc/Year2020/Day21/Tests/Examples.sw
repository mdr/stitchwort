--| Day 21's puzzle example (aoc/examples/2020/day21.txt): its foods, the
--| safe ingredients and part 1, the candidates and part 2.

namespace Aoc.Year2020.Day21.Tests
import Aoc.Year2020.Day21 (..)
import Std (Fail, List, Option, Result, Text)

def parsed (input: Text): Result FoodList Text := Fail.toResult (() => parseFoods input)

def example: Text := include "../../../../../examples/2020/day21.txt"

def names (ingredients: List Ingredient): List Text := ingredients.map .name

test "the example has four foods" :=
  (parseFoods example).foods.map (food => (food.ingredients.length, food.allergens.length))
    == [(4, 2), (4, 1), (2, 1), (3, 1)]

test "the example's allergens, alphabetically" := (parseFoods example).allergens.map .name == ["dairy", "fish", "soy"]

test "the example's safe ingredients" :=
  let list := parseFoods example
  (list.ingredients.filter list.isSafe |> names |> .sort) == ["kfcds", "nhms", "sbzzf", "trh"]

test "the example, part 1" := (parseFoods example).safeAppearances == 5

test "the example's candidates for fish" :=
  let list := parseFoods example
  (list.candidates { name = "fish" } |> names |> .sort) == ["mxmxvkd", "sqjhc"]

test "the example, part 2" := (parseFoods example).dangerousList == Some "mxmxvkd,sqjhc,fvjkl"

test "a food lists its allergens" := not (parsed "abc def\n").isOk
