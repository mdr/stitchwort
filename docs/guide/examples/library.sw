-- Chapter 6: a tour of the standard library.
import Std (
  Array,
  Bag,
  BiMap,
  Byte,
  Bytes,
  Each,
  Either,
  Float,
  Int,
  List,
  Map,
  NonEmptyList,
  Nat,
  Option,
  Rat,
  Result,
  Set,
  Text,
  Vec
)
import Std (Graph, InfiniteGraph, UndirectedGraph)
import Std.InfiniteGraph.Search (Found, GaveUp)
import Std.Each (each)

-- begin lists
def scores: List Nat := [7, 3, 9, 3, 5]

test "map and filter" := (scores.filter (n => n > 4)).map (n => n * 10) == [70, 90, 50]
test "folds" := scores.foldLeft 0 (sum n => sum + n) == scores.sum
test "searching" := scores.find (n => n > 7) == Some 9 ∧ scores.findIndex (n => n == 9) == Some 2
test "exactly one" := scores.filter (n => n > 8) |> .only == Some 9 ∧ scores.only == None
test "sorting and dedup" := scores.sort.dedupAdjacent == [3, 5, 7, 9]
test "slicing" := scores.take 2 == [7, 3] ∧ scores.drop 3 == [3, 5] ∧ scores.slice 1 3 == [3, 9]
test "zipping" := List.zipWith [1, 2, 3] [4, 5, 6] (a b => a * b) == [4, 10, 18]
test "ranges" := 0 ..< 4 == [0, 1, 2, 3] ∧ 2 ..= 5 == [2, 3, 4, 5]
test "with an index" := ["a", "b"].withIndex == [(0, "a"), (1, "b")]
test "every order" := [1, 2, 3].permutations.length == 6 ∧ [1, 2].permutations == [[1, 2], [2, 1]]
test "maximum of an empty list" := ([]: List Nat).maximum == None
-- end lists

-- begin ranges
def squares (n: Nat): List Nat := 0 ..< n |> .map (i => i * i)

test "up to, not including" := 0 ..< 3 == [0, 1, 2]
test "through" := 1 ..= 3 == [1, 2, 3]
test "nothing when the end is below the start" := 5 ..< 2 == []
test "mapping over a range" := squares 4 == [0, 1, 4, 9]
test "range membership" := 3 in 0 ..< 5 ∧ 5 !in 0 ..< 5
test "in a spread" := [0, ..2 ..< 5, 9] == [0, 2, 3, 4, 9]
test "each number of a range" := Each.collect (() => each (1 ..= 3) * 10) == [10, 20, 30]

theorem inRange ∀ (x n: Nat) (h: x < n): x ∈ 0 ..< n := arithmetic

theorem upTo ∀ (x n: Nat) (h: x ∈ 0 ..< n): x < n := arithmetic

theorem pastEnd ∀ (x n: Nat) (h: x ∉ 0 ..< n): n ≤ x := arithmetic
-- end ranges

-- begin stepped-ranges
test "numbers a step apart" := List.stepRange 1 10 3 == [1, 4, 7]
test "every third element from index 1" := [0, 1, 2, 3, 4, 5, 6].everyNth 3 (from := 1) == [1, 4]
test "every other letter" := "abcdefg".everyNth 2 == "aceg"

theorem steppedMembership ∀ (x: Nat) (h: x ∈ List.stepRange 1 10 3): (x - 1) % 3 = 0 :=
  (List.memStepRange x 1 10 3).forward h |>.right
-- end stepped-ranges

-- begin int-ranges
def columns (left right: Int): List Int := left ..= right

test "an Int range" := columns (-2) 1 == [-2, -1, 0, 1]
test "empty past the end" := columns 1 (-1) == []

theorem column ∀ (x left right: Int) (h: x ∈ left ..= right): left ≤ x := arithmetic

def isDigit (x: Int): Bool := x in 0 ..< 10

test "numerals take Int from x" := isDigit 7 && !isDigit (-1)

theorem digit ∀ (x: Int) (h: x ∈ 0 ..< 10): x < 10 := arithmetic
-- end int-ranges

-- begin option
def lookupAge (name: Text): Option Nat := if name == "Ada" then Some 36 else None

test "map" := (lookupAge "Ada").map (age => age + 1) == Some 37
test "getOrElse" := (lookupAge "Bob").getOrElse 0 == 0
test "flatMap" := (lookupAge "Ada").flatMap (age => if age > 18 then Some "adult" else None) == Some "adult"
test "filterMap" := ["1", "x", "3"].filterMap Text.toNat == [1, 3]
-- end option

-- begin result
def parseAge (text: Text): Result Nat Text := match text.toNat with
  | Some age => Ok age
  | None => Err "not a number: '${text}'"

test "ok" := parseAge "36" == Ok 36
test "err" := parseAge "old" == Err "not a number: 'old'"
test "map over Ok" := (parseAge "36").map (age => age * 2) == Ok 72
test "traverse stops at the first Err" := Result.traverse ["1", "x", "y"] parseAge == Err "not a number: 'x'"
-- end result

-- begin either
def wordOrNumber (word: Text): Either Nat Text := match word.toNat with
  | Some n => Left n
  | None => Right word

test "one of two kinds" := wordOrNumber "7" == Left 7 ∧ wordOrNumber "go" == Right "go"
test "partitionMap sorts both ways in one pass" :=
  ["1", "go", "20", "5"].partitionMap wordOrNumber == MkPair [1, 20, 5] ["go"]
test "a function for each side" :=
  (wordOrNumber "7").map (n => n + 1) (word => word.length) == Left 8
    ∧ (wordOrNumber "go").map (n => n + 1) (word => word.length) == Right 2
test "toResult, when one side is an error" := (wordOrNumber "go").toResult == Err "go"
-- end either

-- begin text
test "split and join" := ("a,b,c".split ',').join '-' == "a-b-c"
test "words and lines" := "two  words".words == ["two", "words"] ∧ "a\nb\n".lines == ["a", "b"]
test "numbers" := "42".toNat == Some 42 ∧ "-7".toInt == Some (-7)
test "toNat does not trim" := " 42 ".toNat == None ∧ " 42 ".trim.toNat == Some 42
test "trim and slices" := "  tea ".trim == "tea" ∧ "teapot".take 3 == "tea"
test "prefixes" := "L68".stripPrefix "L" == Some "68"
test "replace, reverse and filter" :=
  "a-b-c".replace "-" "+" == "a+b+c" ∧ "abc".reverse == "cba" ∧ "a1b2".filter .isAsciiDigit == "12"
test "length counts characters" := "héllo".length == 5
test "by position" := "teapot".get 3 == Some 'p' ∧ "teapot".slice 3 6 == "pot" ∧ "teapot".getOr 9 '.' == '.'
test "concat" := Text.concat ["tea", "", "pot"] == "teapot"
-- end text

-- begin map
def wordCounts (words: List Text): Map Text Nat :=
  words.foldLeft Map.empty (counts word => counts.insertWith word 1 (a b => a + b))

test "counts" := (wordCounts ["a", "b", "a"]).get "a" == Some 2
test "missing key" := (wordCounts ["a"]).get "z" == None
test "in key order" := (wordCounts ["b", "a", "b"]).toList == [("a", 1), ("b", 2)]
test "group by" :=
  (["tea", "milk", "pot"].groupBy (word => word.length)).get 3 |> .map (group => group.toList) == Some ["tea", "pot"]
test "from pairs" := [(2, "b"), (1, "a")].toMap == Map.fromList [(1, "a"), (2, "b")]
test "equal however built" := Map.fromList [(1, "a"), (2, "b")] == Map.fromList [(2, "b"), (1, "a")]
test "the most common word" := (wordCounts ["b", "a", "b"]).maxBy (word count => count) == Some ("b", 2)
test "and only its key" := (wordCounts ["b", "a", "b"]).maxKeyBy (word count => count) == Some "b"
test "the first of equals" := (wordCounts ["b", "a"]).maxKeyBy (word count => count) == Some "a"
-- end map

-- begin set
def seen: Set Nat := [3, 1, 3, 2].toSet
def sets: List (Set Nat) := [[1, 2].toSet, [2, 3].toSet]

test "duplicates go" := seen.size == 3 ∧ seen.toList == [1, 2, 3]
test "membership" := seen.contains 2 ∧ ¬(seen.contains 5)
test "set algebra" := Set.union seen [9].toSet == [1, 2, 3, 9].toSet
test "union a list of sets" := sets.unionAll == [1, 2, 3].toSet

def firstRepeatFrom (items: List Nat) (set: Set Nat): Option Nat := match items with
  | [] => None
  | [x, ..rest] =>
    match set.insertNew x with
      | None => Some x
      | Some bigger => firstRepeatFrom rest bigger

def firstRepeat (items: List Nat): Option Nat := firstRepeatFrom items Set.empty

test "insertNew: first repeat" := firstRepeat [3, 1, 4, 1, 5] == Some 1 ∧ firstRepeat [3, 1, 4] == None
-- end set

-- begin bag
def votes: Bag Text := ["tea", "coffee", "tea"].toBag

test "how many" := votes.count "tea" == 2 ∧ votes.count "juice" == 0
test "in all" := votes.size == 3 ∧ votes.toList == ["coffee", "tea", "tea"]
test "the most common" := votes.mostCommon == Some "tea"
test "all the most common" := ["tea", "coffee"].toBag.mostCommonAll == ["coffee", "tea"]
test "take one" := (votes.take "tea").count "tea" == 1
test "taken down to nothing" := (["tea"].toBag.take "tea") == Bag.empty
test "the same counts" := votes == ["tea", "tea", "coffee"].toBag
-- end bag

-- begin bimap
def seats: BiMap Text Nat := (BiMap.fromList [("ada", 1), ("grace", 2)]).getOrElse BiMap.empty

test "both ways" := seats.get "ada" == Some 1 ∧ seats.keyOf 2 == Some "grace"
test "turned round" := seats.inverse.get 2 == Some "grace"
test "a taken seat" := !(seats.insertNew "alan" 1).isSome
test "a free seat" := (seats.insertNew "alan" 3).map (m => m.size) == Some 3
test "a repeated seat" := !(BiMap.fromList [("ada", 1), ("grace", 1)]).isSome
test "removed" := (seats.remove "ada").get "ada" == None ∧ (seats.remove "ada").keyOf 1 == None
-- end bimap

-- begin rat
def half: Rat := Rat.fraction 1 2
def third: Rat := Rat.fraction 1 3

test "exact sums" := half + third == Rat.fraction 5 6
test "lowest terms" := Rat.fraction 2 4 == half ∧ (Rat.fraction (-4) 6).num == -2
test "shown" := "${half - Rat.one}" == "-0.5" ∧ "${third}" == "1/3" ∧ "${Rat.fraction 10 2}" == "5"
test "divided" := half.div third == Rat.fraction 3 2
test "whole numbers" := (Rat.fraction 10 2).toIntChecked == Some 5 ∧ half.toIntChecked == None
test "in order" := third < half ∧ [half, third, half].toSet.size == 2
test "whole parts" := (2.5).floor == 2 ∧ (2.5).round == 3 ∧ (-2.5).abs == 2.5 ∧ (-2.5).sign == -1
test "text" := Rat.ofText "0.75" == Some 0.75 ∧ third.toDecimalText 4 == "0.3333"
test "doubles" := Float.toRat (0.1: Float) == Some (Rat.fraction 3602879701896397 36028797018963968)
-- end rat

-- begin nonempty
def groupAnswers: NonEmptyList (Set Char) := [['a', 'b', 'c'].toSet, ['b', 'c'].toSet, ['c', 'd'].toSet]
def numbers: NonEmptyList Nat := [3, 9, 4]

def describe: NonEmptyList Nat → Text
  | [only] => "just ${only}"
  | [first, ..rest] => "${first} and ${rest.length} more"

test "no Option" := groupAnswers.intersectAll == ['c'].toSet
test "reduce and maximum" := numbers.maximum == 9 ∧ numbers.reduce Nat.add == 16
test "map keeps it non-empty" := (numbers.map (n => n * 10)).head == 30
test "no [] arm" := describe [7] == "just 7" ∧ describe numbers == "3 and 2 more"
test "from a list" := [4, 5, 6].toNonEmpty.maximum == 6 ∧ ([]: List Nat).nonEmpty == None
-- end nonempty

-- begin vec
def row: Vec Nat 3 := [4, 5, 6]

def total: Vec Nat n → Nat
  | [] => 0
  | [x, ..rest] => x + total rest

test "a Vec knows its length" := row.toList == [4, 5, 6]
test "brackets match it" := total row == 15
test "a spread anywhere appends" := ([..row, 7]: Vec Nat 4).toList == [4, 5, 6, 7]
test "head needs no Option" := row.head == 4
test "zipWith needs equal lengths" := (Vec.zipWith row row (a b => a + b)).toList == [8, 10, 12]
-- end vec

-- begin array
def tally (digits: List Nat): Array Nat :=
  digits.foldLeft (Array.replicate (count := 10) 0) (counts digit => counts.modify digit (n => n + 1))

test "an array of counts" := (tally [3, 1, 3, 3]).toList == [0, 1, 0, 3, 0, 0, 0, 0, 0, 0]
test "get gives an Option" := (tally [3]).get 3 == Some 1 ∧ (tally [3]).get 10 == None
test "getOr gives a fallback" := (tally [3]).getOr 12 0 == 0
test "set out of range changes nothing" := ([5, 6].toArray).set 2 9 == [5, 6].toArray

test "getLt needs no Option when the index is in range" := ([7, 8, 9].toArray).getLt 1 == 8
test "filter, take and append" :=
  ([1, 2, 3, 4].toArray).filter (n => n > 2) == [3, 4].toArray
    ∧ ([1, 2, 3].toArray).take 2 == [1, 2].toArray
    ∧ ([1].toArray).append [2].toArray == [1, 2].toArray
-- end array

-- begin array-copy
-- The board before a move and after it, side by side: the copy is meant.
def withMove (board: Array Nat) (i: Nat): (Array Nat, Array Nat) := (board, board.copy.set i 1)

test "a copy leaves the original as it was" := withMove [0, 0].toArray 1 == ([0, 0].toArray, [0, 1].toArray)
-- end array-copy

-- begin bytes
--| The line up to its line end, and what follows it.
def firstLine (input: Bytes): Option (Bytes, Bytes) := match input.find 0 "\r\n".utf8 with
  | Some at => Some (input.take at, input.drop (at + 2))
  | None => None

def request: Bytes := "GET /parcels HTTP/1.1\r\nHost: example.com\r\n\r\n".utf8

--| Whether the byte is part of a line end: a line feed or a carriage return.
def isLineEnd: Byte → Bool := matches | 10 | 13

test "a piece of the bytes, as text" :=
  Option.map (firstLine request) (found => found.fst.toText) == Some (Some "GET /parcels HTTP/1.1")
test "span cuts where a test stops passing" := (request.span (byte => byte.value != 32)).fst == "GET".utf8
test "text to bytes and back" := "né".utf8.toNats == [110, 195, 169] ∧ "né".utf8.toText == Some "né"
test "half a character is not text" := ("né".utf8.take 2).toText == None
test "concat joins the pieces once" :=
  Bytes.concat ["HTTP/1.1 ".utf8, "200".utf8, " OK\r\n".utf8] == "HTTP/1.1 200 OK\r\n".utf8
test "++ joins two" := "Host: ".utf8 ++ "example.com".utf8 == "Host: example.com".utf8
test "a number is a pattern for a byte" := (request.span (byte => ¬isLineEnd byte)).fst == "GET /parcels HTTP/1.1".utf8
test "a length as four bytes, and back" :=
  Bytes.bigEndian (width := 4) 258 == Bytes.fromNats [0, 0, 1, 2] ∧ (Bytes.fromNats [1, 2]).toNatBigEndian == 258
test "a number too big for its bytes is cut, or refused" :=
  (Bytes.bigEndian (width := 4) 4294967301).toNatBigEndian == 5
    ∧ Bytes.bigEndianExact (width := 4) 4294967301 == None
    ∧ Bytes.bigEndianExact (width := 4) 258 == Some (Bytes.fromNats [0, 0, 1, 2])
-- end bytes

-- begin graphs
-- Values a calculator shows after button presses, from 0: unbounded, so no vertex list.
def presses: InfiniteGraph Nat := InfiniteGraph.fromNeighbours (value => [value + 1, value * 3])

test "within two presses" := (presses.reachableWithin [0] (steps := 2)).toList == [0, 1, 2, 3]
test "fewest presses" := (presses.breadthFirstWithin [1] (steps := 2)).get 9 == Some 2

-- A* to one value, expanding at most 1,000: no heuristic, so it is Dijkstra's search.
test "fewest presses to 30" := presses.aStarTo [0] (heuristic := _ => 0) 30 (expansions := 1000) == Found 5
test "gives up when 30 is too far" := presses.aStarTo [0] (heuristic := _ => 0) 30 (expansions := 3) == GaveUp

-- Halving and counting down from 4 meets five values in all.
def halving: InfiniteGraph Nat := InfiniteGraph.fromNeighbours (n => if n == 0 then [] else [n / 2, n - 1])

test "all of them" := (halving.reachableAtMost [4] (vertices := 5)).map .toList == Some [0, 1, 2, 3, 4]
test "too many" := (halving.reachableAtMost [4] (vertices := 4)).isNone

-- A finite graph lists its vertices, so a search needs no limit.
def ring: Graph Nat := Graph.fromNeighbours (n => [(n + 1) % 5]) (0 ..< 5)

test "around the ring" := (ring.reachable [3]).toList == [0, 1, 2, 3, 4]
test "or within a limit" := (ring.toInfinite.reachableWithin [3] (steps := 1)).toList == [3, 4]

-- Roads that go both ways, 0-1-2 and 3-4: the connected components.
def roads: Graph Nat := Graph.fromNeighbours (n => [n + 1, n - 1].filter (m => m / 3 == n / 3 && m != n)) (0 ..< 5)

test "two islands" := roads.components.map .toList == [[0, 1, 2], [3, 4]]

-- The calculator on a screen showing 0 to 9: the presses that stay on it.
test "on a small screen" := ((presses.restrictTo (0 ..< 10)).reachable [0]).toList == [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
-- Links that go both ways, each listed once from either end: no symmetry to prove.
def links: UndirectedGraph Nat := UndirectedGraph.fromEdges [(1, 2), (3, 2), (4, 5)]

test "neighbours and degree" := (links.neighbours 2).toList == [1, 3] ∧ links.degree 2 == 2
test "components of links" := links.components.map .toList == [[1, 2, 3], [4, 5]]
-- end graphs
