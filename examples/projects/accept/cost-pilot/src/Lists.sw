namespace CostPilot.Lists

import Std (List, Nat)

--| Calls made by `List.append xs ys`: the walk down `xs`, one per element and one for `[]`.
def appendTime: (xs: List a) → (ys: List a) → Nat
  | [], _ => 1
  | [_, ..xs], ys => appendTime xs ys + 1

theorem appendTimeIs ∀ (xs ys: List a): appendTime xs ys = xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [appendTimeIs rest ys]

--| Calls made by `List.reverseOnto xs acc`.
def reverseOntoTime: (xs: List a) → (acc: List a) → Nat
  | [], _ => 1
  | [x, ..xs], acc => reverseOntoTime xs [x, ..acc] + 1

theorem reverseOntoTimeIs ∀ (xs acc: List a): reverseOntoTime xs acc = xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [reverseOntoTimeIs rest [x, ..acc]]

--| Calls made by `List.reverse xs`: linear.
def reverseTime (xs: List a): Nat := reverseOntoTime xs [] + 1

theorem reverseTimeIs ∀ (xs: List a): reverseTime xs = xs.length + 2 := arithmetic [reverseOntoTimeIs xs []]

--| Reverse by appending each head after the reversed tail.
def revNaive: List a → List a
  | [] => []
  | [x, ..xs] => List.append (revNaive xs) [x]

--| Calls made by `revNaive xs`, counting the `List.append` of each step.
def revNaiveTime: List a → Nat
  | [] => 1
  | [x, ..xs] => revNaiveTime xs + appendTime (revNaive xs) [x] + 1

theorem lengthRevNaive ∀ (xs: List a): (revNaive xs).length = xs.length := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    let ih := lengthRevNaive rest
    arithmetic [List.lengthAppend (revNaive rest) [x]]

--| Quadratic: `revNaiveTime xs` is `(n² + 3n + 2) / 2` for a list of length `n`.
theorem revNaiveTimeIs ∀ (xs: List a): 2 * revNaiveTime xs = xs.length * xs.length + 3 * xs.length + 2 := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    let ih := revNaiveTimeIs rest
    arithmetic [appendTimeIs (revNaive rest) [x], lengthRevNaive rest, Nat.mulSucc rest.length rest.length]

test "revNaiveTime on three elements" := revNaiveTime [1, 2, 3] == 10 ∧ reverseTime [1, 2, 3] == 5
