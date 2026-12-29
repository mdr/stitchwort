-- Arrays changed inside a list that nothing uses again are changed in place,
-- by `List.map`'s callback or matched out of the list, so there is no
-- W-ARRAY-COPY. A caller that uses the list again is told of the copies
-- (`array-copy-in-list-shared.sw`).
import Std (Array, List, Nat)

def bumpEach (arrays: List (Array Nat)): List (Array Nat) := arrays.map (array => array.set 1 9)

def bumpAll (arrays: List (Array Nat)) (index: Nat): List (Array Nat) := match arrays with
  | [] => []
  | [array, ..rest] => [array.set index 9, ..bumpAll rest index]

def bump (array: Array Nat): Array Nat := array.set 1 9

def bumpNamed (arrays: List (Array Nat)): List (Array Nat) := arrays.map bump

def bumpFrom (arrays: List (Array Nat)): List (Array Nat) := match arrays with
  | [] => []
  | [array, ..rest] => [array, ..bumpAll rest 2]

-- A list's pair taken apart by the callback's pattern.
def sizes (rows: List (Array Nat, Nat)): Nat := rows.foldLeft 0 (acc (row, tag) => acc + (row.push tag).size)
