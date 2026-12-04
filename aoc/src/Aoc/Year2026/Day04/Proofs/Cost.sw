--| The scan's time bounds: O(n²) calls for a barcode of `n` stripes ([`fewestInstructionsBound`]),
--| and O(n²) for each part, for `n` stripes in all ([`part1Bound`], [`part2Bound`]). A barcode
--| tries each length up to its own, and a try costs the length (a fresh array) plus a constant per
--| stripe: each `set` is the array's last use, so it changes the array in place. Each barcode also
--| costs a constant, but has a stripe to pay for it.

namespace Aoc.Year2026.Day04.Proofs
import Aoc.Year2026.Day04 (..)
import Std (Array, Cost, List, Nat, NonEmptyList, Option)
import Std.Cost (O)

theorem mergeTimeAtMost ∀ (first second: Requirement): Requirement.merge.time first second ≤ 5 := cases first, second

theorem mergeFromTimeAtMost ∀ (length: Nat) (instructions: Array Requirement) (index: Nat) (stripes: List Requirement):
    printableIn.mergeFrom.time length instructions index stripes ≤ 20 * stripes.length + 1 :=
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

theorem printableInTimeAtMost ∀ (requirements: NonEmptyList Requirement) (length: Nat):
    printableIn.time requirements length ≤ length + 20 * requirements.length + 13 :=
  let exact: printableIn.time requirements length
    = Array.replicate.time length AnyColor
      + printableIn.mergeFrom.time length (Array.replicate length AnyColor) 0 requirements.toList
      + NonEmptyList.toList.time requirements
      + 1 :=
    arithmetic
  arithmetic [
    exact,
    mergeFromTimeAtMost length (Array.replicate length AnyColor) 0 requirements.toList,
    NonEmptyList.toListTimeIs requirements,
    NonEmptyList.lengthToList requirements
  ]

theorem requirementsTimeAtMost ∀ (barcode: Barcode):
    NonEmptyList.map.time barcode Stripe.requirement (stripe => Stripe.requirement.time stripe)
      ≤ 2 * barcode.length + 3 :=
  let each := List.sumByTimesAtMost barcode.toList (stripe => Stripe.requirement.time stripe) 1 (stripe => cases stripe)
  arithmetic [
    NonEmptyList.mapTimeIs barcode Stripe.requirement (stripe => Stripe.requirement.time stripe),
    each,
    NonEmptyList.lengthToList barcode
  ]

theorem fewestInstructionsTimeAtMost ∀ (barcode: Barcode):
    Barcode.fewestInstructions.time barcode ≤ 21 * (barcode.length * barcode.length) + 30 * barcode.length + 40 :=
  let n := barcode.length
  let requirements := barcode.map Stripe.requirement
  let sameLength: requirements.length = n := NonEmptyList.lengthMap barcode Stripe.requirement
  let lengths := 1 ..< n
  let tries: ∀ (length ∈ lengths) => printableIn.time requirements length ≤ 21 * n + 13 := length member =>
    let (_, below) := List.memRangeBounds length 1 n member
    arithmetic [printableInTimeAtMost requirements length]
  let found :=
    List.findTimeAtMostOn lengths (printableIn requirements) (printableIn.time requirements) (21 * n + 13) tries
  let counted: lengths.length = n - 1 := arithmetic [List.lengthRange 1 n]
  let fewer: lengths.length ≤ n := arithmetic [counted]
  let scaled := Nat.leMulRight lengths.length n (21 * n + 14) fewer
  let turned: (21 * n + 13 + 1) * lengths.length = lengths.length * (21 * n + 14) := algebra
  let spread: n * (21 * n + 14) = 21 * (n * n) + 14 * n := algebra
  arithmetic [
    found,
    scaled,
    turned,
    spread,
    Option.getOrElseTimeIs (lengths.find (printableIn requirements)) n,
    requirementsTimeAtMost barcode,
    NonEmptyList.lengthTimeIs barcode,
    List.rangeFromTimeIs barcode.tail.length 1
  ]

theorem selfLeSquare ∀ (n: Nat): n ≤ n * n := match n with
  | Zero => byComputing
  | Succ m => Nat.leMulPos (Succ m) (Succ m) arithmetic

theorem fewestInstructionsBound: Barcode.fewestInstructions.time ∈ O (n * n) where n := barcode.length :=
  Cost.ofLe _ _ 51 40 (barcode => arithmetic [fewestInstructionsTimeAtMost barcode, selfLeSquare barcode.length])

--| The stripes in all.
def stripes (barcodes: List Barcode): Nat := barcodes.sumBy .length

--| Each barcode has a stripe, so there are no more barcodes than stripes.
theorem barcodesAtMostStripes ∀ (barcodes: List Barcode): barcodes.length ≤ stripes barcodes := match barcodes with
  | [] => byComputing
  | [barcode, ..rest] =>
    arithmetic [
      barcodesAtMostStripes rest,
      List.sumByCons rest barcode NonEmptyList.length,
      NonEmptyList.lengthPos barcode
    ]

theorem joinLength ∀ (barcodes: NonEmptyList Barcode): (Barcode.join barcodes).length = stripes barcodes.toList :=
  let first := barcodes.head
  let joined := barcodes.tail.flatMap NonEmptyList.toList
  arithmetic [
    List.lengthAppend first.tail joined,
    List.lengthFlatMap NonEmptyList.toList barcodes.tail,
    List.sumByCons barcodes.tail first NonEmptyList.length
  ]

--| A fold over barcodes whose step costs at most a barcode's bound: the squares of the barcodes'
--| lengths add up to at most the square of their total.
theorem barcodeFoldTimeAtMost ∀ (barcodes: List Barcode) (initial: Nat) (f stepTime: Nat → Barcode → Nat)
    (most: ∀ (acc: Nat) (barcode: Barcode) => stepTime acc barcode
      ≤ 21 * (barcode.length * barcode.length) + 30 * barcode.length + 42):
    List.foldLeft.time barcodes initial f stepTime
      ≤ 21 * (stripes barcodes * stripes barcodes) + 30 * stripes barcodes + 43 * barcodes.length + 1 :=
  match barcodes with
    | [] => byComputing
    | [barcode, ..rest] =>
      let ih := barcodeFoldTimeAtMost rest (f initial barcode) f stepTime most
      let n := barcode.length
      let m := stripes rest
      let joined: stripes [barcode, ..rest] = n + m := List.sumByCons rest barcode NonEmptyList.length
      let square: (n + m) * (n + m) = n * n + m * m + 2 * (n * m) := algebra
      rewrite joined then arithmetic [ih, most initial barcode, square]

theorem flatMapTimeAtMost ∀ (barcodes: List Barcode):
    List.flatMap.time barcodes NonEmptyList.toList NonEmptyList.toList.time
      ≤ stripes barcodes + 10 * barcodes.length + 1 :=
  match barcodes with
    | [] => byComputing
    | [barcode, ..rest] =>
      arithmetic [
        flatMapTimeAtMost rest,
        List.appendTimeIs barcode.toList (rest.flatMap NonEmptyList.toList),
        NonEmptyList.toListTimeIs barcode,
        NonEmptyList.lengthToList barcode,
        List.sumByCons rest barcode NonEmptyList.length
      ]

theorem joinTimeAtMost ∀ (barcodes: NonEmptyList Barcode):
    Barcode.join.time barcodes ≤ 12 * stripes barcodes.toList + 12 :=
  let first := barcodes.head
  arithmetic [
    flatMapTimeAtMost barcodes.tail,
    List.appendTimeIs first.tail (barcodes.tail.flatMap NonEmptyList.toList),
    barcodesAtMostStripes barcodes.toList,
    List.sumByCons barcodes.tail first NonEmptyList.length
  ]

theorem part1AtMost ∀ (barcodes: NonEmptyList Barcode):
    solvePart1.time barcodes
      ≤ 21 * (stripes barcodes.toList * stripes barcodes.toList) + 73 * stripes barcodes.toList + 8 :=
  let step := (acc: Nat) (barcode: Barcode) => acc + barcode.fewestInstructions
  let stepTime := (acc: Nat) (barcode: Barcode) => Barcode.fewestInstructions.time barcode + 2
  let exact: solvePart1.time barcodes = List.foldLeft.time barcodes.toList 0 step stepTime + 7 := arithmetic
  let steps := barcodeFoldTimeAtMost barcodes.toList 0 step stepTime (acc barcode =>
    arithmetic [fewestInstructionsTimeAtMost barcode])
  arithmetic [exact, steps, barcodesAtMostStripes barcodes.toList]

--| A bound over the stripes in all is one over the joined barcode's length, which is that many.
theorem squareBound ∀ (time stripes length a b: Nat)
    (most: time ≤ 21 * (stripes * stripes) + a * stripes + b)
    (same: length = stripes):
    time ≤ (21 + a) * (length * length) + b :=
  let scaled: stripes * a ≤ stripes * stripes * a := Nat.leMulRight stripes (stripes * stripes) a (selfLeSquare stripes)
  let spread: (21 + a) * (stripes * stripes) = 21 * (stripes * stripes) + stripes * stripes * a := algebra
  let turned: a * stripes = stripes * a := algebra
  rewrite same then arithmetic [most, scaled, spread, turned]

theorem part2Shape ∀ (time joinTime fewestTime length stripes: Nat)
    (exact: time = joinTime + fewestTime + 1)
    (joining: joinTime ≤ 12 * stripes + 12)
    (fewest: fewestTime ≤ 21 * (length * length) + 30 * length + 40)
    (same: length = stripes):
    time ≤ 21 * (stripes * stripes) + 42 * stripes + 53 :=
  rewrite same at fewest then arithmetic [exact, joining, fewest]

theorem part2AtMost ∀ (barcodes: NonEmptyList Barcode):
    solvePart2.time barcodes
      ≤ 21 * (stripes barcodes.toList * stripes barcodes.toList) + 42 * stripes barcodes.toList + 53 :=
  part2Shape
    (solvePart2.time barcodes)
    (Barcode.join.time barcodes)
    (Barcode.fewestInstructions.time (Barcode.join barcodes))
    (Barcode.join barcodes).length
    (stripes barcodes.toList)
    (byComputing: solvePart2.time barcodes
      = Barcode.join.time barcodes + Barcode.fewestInstructions.time (Barcode.join barcodes) + 1)
    (joinTimeAtMost barcodes)
    (fewestInstructionsTimeAtMost (Barcode.join barcodes))
    (joinLength barcodes)

theorem part1Bound: solvePart1.time ∈ O (n * n) where n := (Barcode.join barcodes).length :=
  Cost.ofLe _ _ 94 8 (barcodes => squareBound _ _ _ 73 8 (part1AtMost barcodes) (joinLength barcodes))

theorem part2Bound: solvePart2.time ∈ O (n * n) where n := (Barcode.join barcodes).length :=
  Cost.ofLe _ _ 63 53 (barcodes => squareBound _ _ _ 42 53 (part2AtMost barcodes) (joinLength barcodes))
