-- expect-warning: W-ARRAY-COPY
-- A list used again after a call that changes the arrays in it: each is
-- copied, and the call that shares the list is told so, not the change
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, List, Nat)

def bumpEach (arrays: List (Array Nat)): List (Array Nat) := arrays.map (array => array.set 1 9)

def bumpAll (arrays: List (Array Nat)) (index: Nat): List (Array Nat) := match arrays with
  | [] => []
  | [array, ..rest] => [array.set index 9, ..bumpAll rest index]

def eachAndBefore (arrays: List (Array Nat)): (List (Array Nat), List (Array Nat)) := (bumpEach arrays, arrays)

def allAndBefore (arrays: List (Array Nat)): (List (Array Nat), List (Array Nat)) := (bumpAll arrays 1, arrays)

-- Nothing between the change and the list: told of at the change.
def mappedAndBefore (arrays: List (Array Nat)): (List (Array Nat), List (Array Nat)) :=
  (arrays.map (array => array.set 1 9), arrays)

-- The callback itself uses the pair again: a copy whoever calls it.
def sizesTwice (rows: List (Array Nat, Nat)): Nat :=
  rows.foldLeft 0 (acc (row, tag) => acc + (row.push tag).size + row.size)
