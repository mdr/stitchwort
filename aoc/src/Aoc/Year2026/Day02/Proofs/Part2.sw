--| Part 2 is correct: `solvePart2` walks the one rearrangement of the
--| program that the Elves' trick allows (`part2Correct`). The bag keeps
--| the instructions not yet used (`Holds`), so the rearrangement uses each
--| instruction once and always the furthest left (`rearrangedRearranged`);
--| and as every colour is a different distance from a waypoint, no other
--| order is furthest-first too (`furthestUnique`).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Aoc.Year2026.Day02.Spec (..)
import Std (Bool, DecEq, Eq, List, Map, Option)

--| Walking a colour's distance from a waypoint reaches that colour.
theorem reachesTarget ∀ (here target: Color): (waypointsAfter here).at (walkedDistance here target - 1) = target :=
  cases here, target

--| From one waypoint, different colours are different distances away: the
--| distance says which waypoint the robot reaches (`reachesTarget`).
theorem walkedDistanceInjective ∀ (here a b: Color) (same: walkedDistance here a = walkedDistance here b): a = b :=
  rewrite <- reachesTarget here a, same then reachesTarget here b

--| The bag holds the instructions in `remaining`: as many of each colour,
--| and no entry for a colour with none.
def Holds (bag: Bag) (remaining: Program): Prop :=
  (∀ (color: Color) => bag.getOr color 0 = remaining.count (== color))
    ∧ ∀ (color: Color) (count: Nat) => bag.get color = Some count → 0 < count

--| The whole program's counts hold the program.
theorem countsHolds ∀ (program: Program): Holds (Map.counts program) program :=
  (color => Map.getOrCounts color program, color count found => Map.countsPositive program color count found)

--| A colour with an entry in the bag is among the instructions left.
theorem memOfBag ∀ (bag: Bag) (remaining: Program)
    (holds: Holds bag remaining)
    (color: Color) (count: Nat)
    (found: bag.get color = Some count):
    color ∈ remaining :=
  let (counts, positive) := holds
  let same := Map.getOrSome bag color count 0 found
  List.memOfCountPositive color remaining (arithmetic [counts color, positive color count found, same])

--| A colour among the instructions left has an entry in the bag.
theorem bagOfMem ∀ (bag: Bag) (remaining: Program)
    (holds: Holds bag remaining) (color: Color)
    (member: color ∈ remaining):
    ∃ (count: Nat) => bag.get color = Some count :=
  let (counts, _) := holds
  match found: bag.get color with
    | Some count => (count, byComputing)
    | None =>
      let zero := Map.getOrNone bag color 0 found
      let some := List.countPositive remaining (== color) color member (DecEq.refl color)
      arithmetic [counts color, zero, some]

--| Taking one instruction out leaves one fewer of its colour, and as many
--| of the others.
theorem countRemoveFirst ∀ (remaining: Program) (next color: Color)
    (member: next ∈ remaining):
    remaining.count (== color) = Bool.toNat (next == color) + (remaining.removeFirst next).count (== color) :=
  rewrite List.countOccurrences remaining (== color), List.countOccurrences (remaining.removeFirst next) (== color) then
    List.occurrencesRemoveFirst remaining next member (== color)

--| Taking a colour from the bag lowers its count, and drops its entry at 1.
theorem getTake ∀ (bag: Bag) (next: Color) (held: Nat)
    (found: bag.get next = Some held):
    (bag.take next).get next = (if held > 1 then Some (held - 1) else None) :=
  rewrite Map.getAlter bag next (match some | Some count if count > 1 => count - 1), found then
    match big: held > 1 with
      | True => byComputing
      | False => byComputing

--| Taking an instruction the bag holds from it, and from the instructions
--| left, keeps them in step.
theorem takeHolds ∀ (bag: Bag) (remaining: Program)
    (holds: Holds bag remaining)
    (next: Color) (count: Nat)
    (found: bag.get next = Some count):
    Holds (bag.take next) (remaining.removeFirst next) :=
  let (counts, positive) := holds
  let member := memOfBag bag remaining holds next count found
  let had := Map.getOrSome bag next count 0 found
  let some := positive next count found
  (
    color =>
      let left := countRemoveFirst remaining next color member
      match same: next == color with
        | True =>
          let atNext: next = color := DecEq.sound same
          rewrite <- atNext then
            rewrite <- atNext at left then
              rewrite getTake bag next count found then
                match big: count > 1 with
                  | True => arithmetic [left, counts next, had]
                  | False => arithmetic [left, counts next, had, some]
        | False =>
          let other: color ≠ next := e => DecEq.soundFalse next color same e.flipped
          rewrite Map.getAlterOther bag next color other then arithmetic [left, counts color],
    color left found' =>
      match same: next == color with
        | True =>
          let atNext: next = color := DecEq.sound same
          let taken := rewrite <- atNext, getTake bag next count found at found'
          match big: count > 1 with
            | True => rewrite <- Option.someInjective taken then arithmetic
        | False =>
          let other: color ≠ next := e => DecEq.soundFalse next color same e.flipped
          positive color left (rewrite <- Map.getAlterOther bag next color other then found')
  )

--| Putting an instruction in front of two rearrangements of the same
--| instructions gives two rearrangements.
theorem permCons ∀ (x: Color) (xs ys: Program) (same: List.Perm xs ys): List.Perm [x, ..xs] [x, ..ys] := p =>
  arithmetic [same p]

--| Rearranging the bag from a waypoint uses each instruction left once, and
--| each time the one that moves the robot furthest.
theorem rearrangeFromCorrect ∀ (moves: Nat) (here: Color) (bag: Bag) (remaining: Program)
    (holds: Holds bag remaining)
    (length: remaining.length = moves):
    List.Perm (rearrangeFrom here bag moves) remaining ∧ Furthest here (rearrangeFrom here bag moves) :=
  match moves, remaining with
    | Zero, [] => (List.permRefl [], byComputing)
    | Zero, [_, .._] => arithmetic [length]
    | Succ _, [] => arithmetic [length]
    | Succ more, [first, ..others] =>
      let (firstCount, firstFound) := bagOfMem bag [first, ..others] holds first (Inl byComputing)
      match found: bag.furthestFrom here with
        | None =>
          (Map.maxKeyByNotNone bag (color _ => distanceTo here color) first firstCount firstFound found).impossible
        | Some next =>
          let (count, atNext, furthest) := Map.maxKeyBySome bag (color _ => distanceTo here color) next found
          let member := memOfBag bag remaining holds next count atNext
          let shorter: (remaining.removeFirst next).length = more :=
            arithmetic [List.lengthRemoveFirst remaining next member, length]
          let (rest, restFurthest) :=
            rearrangeFromCorrect more next
              (bag.take next)
              (remaining.removeFirst next)
              (takeHolds bag remaining holds next count atNext)
              shorter
          let farthest: ∀ (other ∈ rearrangeFrom next (bag.take next) more) => walkedDistance here other
            ≤ walkedDistance here next :=
            other later =>
              let left := List.memOfRemoveFirst remaining next other (List.memPerm _ _ rest other later)
              let (otherCount, otherFound) := bagOfMem bag remaining holds other left
              rewrite <- distanceAgrees here other, <- distanceAgrees here next then
                furthest other otherCount otherFound
          (
            List.permTrans _ _ _ (permCons next _ _ rest) (List.permRemoveFirst remaining next member),
            (farthest, restFurthest)
          )

--| Two furthest-first orders of the same instructions are the same order:
--| each first instruction goes at least as far as the other's, so they go
--| equally far, and so are the same colour (`walkedDistanceInjective`).
theorem furthestUnique ∀ (here: Color) (a b: Program)
    (same: List.Perm a b)
    (aFurthest: Furthest here a)
    (bFurthest: Furthest here b):
    a = b :=
  match a, b with
    | [], [] => byComputing
    | [], [_, .._] => arithmetic [List.permLength _ _ same]
    | [_, .._], [] => arithmetic [List.permLength _ _ same]
    | [x, ..xs], [y, ..ys] =>
      let (xFar, xsFurthest) := aFurthest
      let (yFar, ysFurthest) := bFurthest
      let xNear: walkedDistance here x ≤ walkedDistance here y := match List.memPerm _ _ same x (Inl byComputing) with
        | Inl first => rewrite first then arithmetic
        | Inr later => yFar x later
      let yNear: walkedDistance here y ≤ walkedDistance here x :=
        match List.memPerm _ _ (List.permSym _ _ same) y (Inl byComputing) with
          | Inl first => rewrite first then arithmetic
          | Inr later => xFar y later
      let heads: x = y := walkedDistanceInjective here x y (arithmetic [xNear, yNear])
      let tails: List.Perm xs ys := p => rewrite heads at same then arithmetic [same p]
      rewrite heads, furthestUnique y xs ys tails (rewrite heads at xsFurthest) ysFurthest

--| The rearranged program is one the Elves' trick allows.
theorem rearrangedRearranged ∀ (program: Program): Rearranged program program.rearranged :=
  rearrangeFromCorrect program.length Red (Map.counts program) program (countsHolds program) byComputing

--| Part 2 is correct: whichever order the Elves' trick gives, `solvePart2`
--| is the distance the robot walks following it.
theorem part2Correct ∀ (program arranged: Program)
    (rearranged: Rearranged program arranged):
    solvePart2 program = walked Red arranged :=
  let (ours, oursFurthest) := rearrangedRearranged program
  let (theirs, theirsFurthest) := rearranged
  let same :=
    furthestUnique Red program.rearranged arranged
      (List.permTrans _ _ _ ours (List.permSym _ _ theirs))
      oursFurthest
      theirsFurthest
  rewrite <- same then part1Correct program.rearranged
