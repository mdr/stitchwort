-- `Array.empty` has a time function, and so has what starts from it. Its
-- element type isn't in its body, which is no matter: it copies no elements.

import Std (Array, List, Nat)

def pushAll: Array Nat → List Nat → Array Nat
  | array, [] => array
  | array, [x, ..rest] => pushAll (array.push x) rest

def collected (xs: List Nat): Array Nat := pushAll Array.empty xs

theorem emptyTime: Array.empty.time [a := Nat] = 2 := byComputing

theorem pushAllTime ∀ (array: Array Nat) (xs: List Nat): pushAll.time array xs = 2 * xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [pushAllTime (array.push x) rest]

theorem collectedTime ∀ (xs: List Nat): collected.time xs = 2 * xs.length + 4 := arithmetic [pushAllTime Array.empty xs]
