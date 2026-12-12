-- Chapter 11: two quiet quadratic traps.

import Std (List, Text)

-- begin quadratic-length
-- slow: `done.length` walks the whole accumulator at every item
def numberSlow (items: List Nat) (done: List Text): List Text := match items with
  | [] => done.reverse
  | [item, ..rest] => numberSlow rest ["${done.length + 1}. ${item}", ..done]

-- fast: the next number is carried down, so nothing is counted again
def numberFast (items: List Nat) (next: Nat) (done: List Text): List Text := match items with
  | [] => done.reverse
  | [item, ..rest] => numberFast rest (next + 1) ["${next}. ${item}", ..done]
-- end quadratic-length

test "the slow numbering" := numberSlow [7, 8, 9] [] == ["1. 7", "2. 8", "3. 9"]
test "the fast numbering agrees" := numberFast [7, 8, 9] 1 [] == ["1. 7", "2. 8", "3. 9"]

-- begin quadratic-text
-- slow: each step copies all the text built so far
def reportSlow (items: List Nat): Text := items.foldLeft "" (text item => "${text}n=${item}\n")

-- fast: collect the lines and join them once
def reportFast (items: List Nat): Text := Text.concat (items.map (item => "n=${item}\n"))
-- end quadratic-text

test "the slow report" := reportSlow [1, 2, 3] == "n=1\nn=2\nn=3\n"
test "the fast report agrees" := reportFast [1, 2, 3] == "n=1\nn=2\nn=3\n"
