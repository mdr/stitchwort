-- `Map` and `Set` keep their keys in order, so listing them is predictable.
-- They are not in the prelude: import them.
import Std (Bag, Map, Nat, Set)

-- Count words: `toBag` does it in one call, and its `toMap` is a map of the counts.
def wordCounts (words: List Text): Map Text Nat := words.toBag.toMap

test "counting" := (wordCounts ["b", "a", "b"]).toList == [("a", 1), ("b", 2)]
test "lookup" := (wordCounts ["b", "a", "b"]).get "b" == Some 2
test "a missing key" := (wordCounts ["a"]).getOr "z" 0 == 0

-- Update with `insertWith`, which says how to combine with an old value.
def tally (m: Map Text Nat) (word: Text): Map Text Nat := m.insertWith word 1 Nat.add

test "insertWith" := (["x", "x"].foldLeft Map.empty tally).get "x" == Some 2

-- A set of positions a walk visits, ordered by row, then column.
def visited: Set (Nat, Nat) := [(0, 0), (0, 1), (1, 1), (0, 1)].toSet

test "no duplicates" := visited.size == 3
test "membership" := visited.contains (1, 1) ∧ ¬visited.contains (1, 0)

-- Two maps with the same entries are equal, however they were made.
test "equal maps" := [("a", 1), ("b", 2)].toMap == [("b", 2), ("a", 1)].toMap

-- `maxBy` finds the entry whose function of key and value is largest;
-- `maxKeyBy` gives just the key. Ties go to the smallest key.
test "the most common word" := (wordCounts ["b", "a", "b"]).maxBy (word count => count) == Some ("b", 2)
test "its key" := (wordCounts ["b", "a", "b"]).maxKeyBy (word count => count) == Some "b"

-- A `Bag` counts things, and never holds a count of 0: taking the last one
-- removes it, so bags with the same counts are equal.
def votes: Bag Text := ["tea", "coffee", "tea"].toBag

test "a bag" := votes.count "tea" == 2 ∧ votes.mostCommon == Some "tea"
test "taken to nothing" := votes.take "coffee" == ["tea", "tea"].toBag
