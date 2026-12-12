-- expect-warning: L-LENGTH-IN-LOOP
-- `xs.length` walks the whole list. Taken inside a recursive step on a list
-- the recursion passes on changed (or on a `foldLeft` accumulator), it makes
-- the loop quadratic. The lint `length-in-loop` (a hint) says to carry the
-- count down instead.
import Std (List, Nat, Text)

def numberSlow (items: List Nat) (done: List Text): List Text := match items with
  | [] => done.reverse
  | [item, ..rest] => numberSlow rest ["${done.length + 1}. ${item}", ..done]

@[allow "fold"]
def countUp (items seen: List Nat): List Nat := match items with
  | [] => seen
  | [item, ..rest] => countUp rest [item + List.length seen, ..seen]

def folded (items: List Nat): List Nat := items.foldLeft [] (acc item => [item + acc.length, ..acc])
