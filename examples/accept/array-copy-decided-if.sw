-- An `if` on a Prop comparison (`a.size > 1000`) is read like one on a
-- Bool: one arm runs, so the array is used once on each path and `push`
-- changes it in place, with no W-ARRAY-COPY.
import Std (Array, Nat)

def pushUnlessFull (a: Array Nat) (i: Nat): Array Nat := if a.size > 1000 then a else a.push i

def pushOrKeep (a: Array Nat) (i: Nat): Array Nat := if h: a.size > 1000 then a else a.push i
