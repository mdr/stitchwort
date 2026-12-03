namespace CostPilot.Lists

import Std (List, Nat, Cost)
import Std.Cost (O)

-- The time functions here are derived (`f.time`, docs/syntax.md "Time
-- functions"): each counts the calls its function makes, and the theorems
-- give them closed forms.

--| `List.append xs ys` walks `xs`: one call per element and one for `[]`.
theorem appendTimeIs ∀ (xs ys: List a): List.append.time xs ys = xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [appendTimeIs rest ys]

theorem reverseOntoTimeIs ∀ (xs acc: List a): List.reverseOnto.time xs acc = xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [reverseOntoTimeIs rest [x, ..acc]]

--| `List.reverse` is linear: one call of its own and one `List.reverseOnto` walk.
theorem reverseTimeIs ∀ (xs: List a): List.reverse.time xs = xs.length + 2 := arithmetic [reverseOntoTimeIs xs []]

--| Reverse by appending each head after the reversed tail.
def revNaive: (xs: List a) → List a
  | [] => []
  | [x, ..xs] => List.append (revNaive xs) [x]

theorem lengthRevNaive ∀ (xs: List a): (revNaive xs).length = xs.length := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    let ih := lengthRevNaive rest
    arithmetic [List.lengthAppend (revNaive rest) [x]]

--| Quadratic: `revNaive.time xs` is `(n² + 3n + 2) / 2` for a list of length `n`, counting
--| the `List.append` of each step.
theorem revNaiveTimeIs ∀ (xs: List a): 2 * revNaive.time xs = xs.length * xs.length + 3 * xs.length + 2 := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    let ih := revNaiveTimeIs rest
    arithmetic [appendTimeIs (revNaive rest) [x], lengthRevNaive rest, Nat.mulSucc rest.length rest.length]

--| The public bounds (D3876): constants hidden, each from its exact count.
theorem revNaiveQuadratic: revNaive.time ∈ O (n * n) where n := xs.length :=
  Cost.ofLe _ _ 2 1 (xs => arithmetic [revNaiveTimeIs xs, Cost.leSquare xs.length])

theorem reverseLinear: List.reverse.time ∈ O (n) where n := xs.length :=
  Cost.ofLe _ _ 1 2 (xs => arithmetic [reverseTimeIs xs])

--| A map whose function costs at most `k` a call is linear, whatever the function.
theorem mapLinear ∀ (k: Nat): List.map.time ∈ O (n) where n := xs.length, f costs ≤ k := fTime cheap =>
  Cost.ofLe _ _ (k + 1) 1 (args =>
    let spread: (k + 1) * args.fst.length = args.fst.length * k + args.fst.length := algebra
    arithmetic [
      List.mapTimeIs args.fst args.snd fTime,
      List.sumByAtMost args.fst fTime k (x inside => cheap x),
      spread
    ])

test "revNaive.time on three elements" := revNaive.time [1, 2, 3] == 10 ∧ List.reverse.time [1, 2, 3] == 5
