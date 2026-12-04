--| The scan's time bound: O(n²) calls for a barcode of `n` stripes ([`fewestInstructionsBound`]).
--| It tries each length up to `n`, and a try costs the length (a fresh array) plus a constant per
--| stripe: each `set` is the array's last use, so it changes the array in place.

namespace Aoc.Year2026.Day04.Proofs
import Aoc.Year2026.Day04 (..)
import Std (Array, Cost, List, Nat, Option)
import Std.Cost (O)

theorem mergeTimeAtMost ∀ (first second: Requirement): Requirement.merge.time first second ≤ 5 := cases first, second

theorem mergeFromTimeAtMost ∀ (length: Nat) (instructions: Array Requirement) (index: Nat) (stripes: List Requirement):
    mergeFrom.time length instructions index stripes ≤ 20 * stripes.length + 1 :=
  match stripes with
    | [] => byComputing
    | [stripe, ..rest] =>
      let column := index % length
      let merging := mergeTimeAtMost (instructions.getOr column AnyColor) stripe
      match merged: (instructions.getOr column AnyColor).merge stripe with
        | Clash => arithmetic [merging]
        | AnyColor =>
          arithmetic [merging, mergeFromTimeAtMost length (instructions.set column AnyColor) (index + 1) rest]
        | Exactly color =>
          arithmetic [merging, mergeFromTimeAtMost length (instructions.set column (Exactly color)) (index + 1) rest]

theorem printableInTimeAtMost ∀ (requirements: List Requirement) (length: Nat):
    printableIn.time requirements length ≤ length + 20 * requirements.length + 3 :=
  let exact: printableIn.time requirements length
    = Array.replicate.time length AnyColor
      + mergeFrom.time length (Array.replicate length AnyColor) 0 requirements
      + 1 :=
    arithmetic
  arithmetic [exact, mergeFromTimeAtMost length (Array.replicate length AnyColor) 0 requirements]

--| `List.find` with a test that costs at most `k` on each element of the list: `k + 1` calls
--| per element, and one for `[]`.
theorem findTimeAtMostOn ∀ (xs: List a) (p: a → Bool) (pTime: a → Nat) (k: Nat)
    (most: ∀ (x ∈ xs) => pTime x ≤ k):
    List.find.time xs p pTime ≤ (k + 1) * xs.length + 1 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let ih := findTimeAtMostOn rest p pTime k (y member => most y (Inr member))
      let first := most x (Inl byComputing)
      let spread: (k + 1) * (rest.length + 1) = (k + 1) * rest.length + k + 1 := algebra
      match p x with
        | True => arithmetic [first, spread]
        | False => arithmetic [ih, first, spread]

theorem lengthTimeAtMost ∀ (xs: List a): List.length.time xs ≤ 2 * xs.length + 2 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [lengthTimeAtMost rest]

theorem rangeFromTimeAtMost ∀ (count start: Nat): List.rangeFrom.time count start ≤ 2 * count + 2 := match count with
  | Zero => byComputing
  | Succ rest => arithmetic [rangeFromTimeAtMost rest (Succ start)]

theorem requirementsTimeAtMost ∀ (barcode: Barcode):
    List.map.time barcode Stripe.requirement (stripe => Stripe.requirement.time stripe) ≤ 3 * barcode.length + 2 :=
  match barcode with
    | [] => byComputing
    | [stripe, ..rest] =>
      let one: Stripe.requirement.time stripe ≤ 1 := cases stripe
      arithmetic [one, requirementsTimeAtMost rest]

theorem fewestInstructionsTimeAtMost ∀ (barcode: Barcode):
    Barcode.fewestInstructions.time barcode ≤ 21 * (barcode.length * barcode.length) + 12 * barcode.length + 15 :=
  let n := barcode.length
  let requirements := barcode.map Stripe.requirement
  let sameLength: requirements.length = n := List.lengthMap barcode Stripe.requirement
  let lengths := 1 ..= n
  let tries: ∀ (length ∈ lengths) => printableIn.time requirements length ≤ 21 * n + 3 := length member =>
    let (_, below) := List.memRangeBounds length 1 (n + 1) member
    arithmetic [printableInTimeAtMost requirements length]
  let found := findTimeAtMostOn lengths (printableIn requirements) (printableIn.time requirements) (21 * n + 3) tries
  let counted: lengths.length = n := arithmetic [List.lengthRange 1 (n + 1)]
  let foundN := rewrite counted at found then found
  let spread: (21 * n + 3 + 1) * n = 21 * (n * n) + 4 * n := algebra
  let picked: Option.getOrElse.time (lengths.find (printableIn requirements)) 0 ≤ 2 :=
    match lengths.find (printableIn requirements) with
      | None => byComputing
      | Some _ => byComputing
  arithmetic [
    foundN,
    counted,
    spread,
    picked,
    requirementsTimeAtMost barcode,
    lengthTimeAtMost barcode,
    rangeFromTimeAtMost n 1
  ]

theorem selfLeSquare ∀ (n: Nat): n ≤ n * n := match n with
  | Zero => byComputing
  | Succ m => Nat.leMulPos (Succ m) (Succ m) arithmetic

theorem fewestInstructionsBound: Barcode.fewestInstructions.time ∈ O (n * n) where n := barcode.length :=
  Cost.ofLe _ _ 33 15 (barcode => arithmetic [fewestInstructionsTimeAtMost barcode, selfLeSquare barcode.length])
