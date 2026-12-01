--| `findNearestCoordinate` names a location's owner exactly when the spec's
--| `Owns` says it is one (`nearestOwns`), and a location has the same owner
--| as any place on a shortest path to every coordinate (`ownsThrough`).

namespace Aoc.Year2018.Day06.Proofs
import Aoc.Common (..)
import Aoc.Common.Proofs (CoordsBetween, distanceSymm, distanceThrough)
import Aoc.Year2018.Day06 (..)
import Aoc.Year2018.Day06.Spec (..)
import Std (Bool, DecEq, Eq, List, Nat, Void)

-- Std candidates

--| An element counted is in the list.
theorem memOfCount ∀ [auto eq: DecEq a] (xs: List a) (x: a) (counted: 0 < xs.count (== x)): x ∈ xs := match xs with
  | [y, ..rest] =>
    let split: 0 < Bool.toNat (y == x) + rest.count (== x) :=
      rewrite List.countCons rest y (== x) at counted then counted
    match same: y == x with
      | True => Inl (DecEq.sound same)
      | False => Inr (memOfCount rest x (arithmetic))

--| `minAllBy` keeps every copy of an element it keeps.
theorem minAllByCount ∀ [auto ord: Ord b] [auto eq: DecEq a] (xs: List a) (f: a → b) (x: a)
    (kept: x ∈ List.minAllBy xs f):
    (List.minAllBy xs f).count (== x) = xs.count (== x) :=
  match found: List.minBy xs f with
    | Some best =>
      let (_, keepX) := List.memFilter xs (z => List.minAllByKeep f best z) kept
      List.countFilter xs (== x) (z => List.minAllByKeep f best z) (z same => rewrite DecEq.sound same then keepX)

-- Owners

--| A named owner is the only coordinate `minAllBy` keeps.
theorem nearestToMinAll ∀ (coordinates: List Location) (coordinate location: Location)
    (found: findNearestCoordinate coordinates location = Unique coordinate):
    List.minAllBy coordinates (.distance location) = [coordinate] :=
  (List.minUniqueByAllBy coordinates (.distance location) coordinate).forward
    (match m: List.minUniqueBy coordinates (.distance location) with
      | Some only =>
        let same: only = coordinate :=
          Eq.cong
            (match
              | Unique c => c
              | Tied => only)
            found
        rewrite same)

--| If `minAllBy` keeps only one coordinate, it is the named owner.
theorem minAllToNearest ∀ (coordinates: List Location) (coordinate location: Location)
    (only: List.minAllBy coordinates (.distance location) = [coordinate]):
    findNearestCoordinate coordinates location = Unique coordinate :=
  rewrite (List.minUniqueByAllBy coordinates (.distance location) coordinate).backward only

--| An owner is one of the coordinates.
theorem ownsMem ∀ (coordinates: List Location) (coordinate location: Location)
    (owns: Owns coordinates coordinate location):
    coordinate ∈ coordinates :=
  memOfCount coordinates coordinate (arithmetic [owns.left])

--| A named owner owns the location.
--|
--| `minAllBy` gave `[coordinate]`, so it is a nearest coordinate, every copy
--| of it was kept (`minAllByCount`), and any other coordinate as near would
--| have been kept too.
theorem nearestToOwns ∀ (coordinates: List Location) (coordinate location: Location)
    (found: findNearestCoordinate coordinates location = Unique coordinate):
    Owns coordinates coordinate location :=
  let m := nearestToMinAll coordinates coordinate location found
  let kept: coordinate ∈ List.minAllBy coordinates (.distance location) := rewrite m then Inl byComputing
  let (member, least) := (List.memMinAllBy coordinates (.distance location) coordinate).forward kept
  let counted: (List.minAllBy coordinates (.distance location)).count (== coordinate)
    = coordinates.count (== coordinate) :=
    minAllByCount coordinates (.distance location) coordinate kept
  let once: [coordinate].count (== coordinate) = 1 :=
    rewrite List.countCons [] coordinate (== coordinate), DecEq.refl coordinate
  (
    rewrite m, once at counted then counted.flipped,
    other otherIn apart =>
      if nearer: coordinate.distance location < other.distance location then nearer
      else
        let alsoKept: other ∈ List.minAllBy coordinates (.distance location) :=
          (List.memMinAllBy coordinates (.distance location) other).backward (
            otherIn,
            y yIn => arithmetic [least y yIn]
          )
        let inOne: other ∈ [coordinate] := rewrite m at alsoKept then alsoKept
        match inOne with
          | Inl isIt => (apart isIt.flipped).impossible
          | Inr nowhere => nowhere.impossible
  )

--| An owner is named.
--|
--| The owner is among `minAllBy`'s, once, and anything else there would be
--| as near; so `minAllBy` gives one element, the owner.
theorem ownsToNearest ∀ (coordinates: List Location) (coordinate location: Location)
    (owns: Owns coordinates coordinate location):
    findNearestCoordinate coordinates location = Unique coordinate :=
  let (once, nearer) := owns
  let member := ownsMem coordinates coordinate location owns
  let kept: coordinate ∈ List.minAllBy coordinates (.distance location) :=
    (List.memMinAllBy coordinates (.distance location) coordinate).backward (
      member,
      y yIn => if same: y = coordinate then (rewrite same then arithmetic) else arithmetic [nearer y yIn same]
    )
  let onlyIt: ∀ (z: Location) => z ∈ List.minAllBy coordinates (.distance location) → z = coordinate := z zIn =>
    let (zMember, zLeast) := (List.memMinAllBy coordinates (.distance location) z).forward zIn
    if same: z = coordinate then same
    else (arithmetic [nearer z zMember same, zLeast coordinate member]: Void).impossible
  let counted: (List.minAllBy coordinates (.distance location)).count (== coordinate) = 1 :=
    rewrite minAllByCount coordinates (.distance location) coordinate kept then once
  let m: List.minAllBy coordinates (.distance location) = [coordinate] :=
    match all: List.minAllBy coordinates (.distance location) with
      | [only] => rewrite onlyIt only (Inl byComputing)
      | [a, b, ..rest] =>
        let aIs := onlyIt a (Inl byComputing)
        let bIs := onlyIt b (Inr (Inl byComputing))
        let two: [coordinate, coordinate, ..rest].count (== coordinate) = 2 + rest.count (== coordinate) :=
          rewrite List.countCons [coordinate, ..rest] coordinate (== coordinate),
              List.countCons rest coordinate (== coordinate),
              DecEq.refl coordinate then
            arithmetic
        let atOnce: [coordinate, coordinate, ..rest].count (== coordinate) = 1 :=
          rewrite aIs, bIs at counted then counted
        (arithmetic: Void).impossible
  minAllToNearest coordinates coordinate location m

--| `findNearestCoordinate` names an owner exactly when the spec says it owns the location.
theorem nearestOwns ∀ (coordinates: List Location) (coordinate location: Location):
    findNearestCoordinate coordinates location = Unique coordinate ↔ Owns coordinates coordinate location :=
  { forward = nearestToOwns coordinates coordinate location, backward = ownsToNearest coordinates coordinate location }

--| A location has the same owner as a place every coordinate is `extra` nearer to.
theorem ownsShift ∀ (coordinates: List Location) (coordinate far near: Location) (extra: Nat)
    (shift: ∀ (c: Location) => c ∈ coordinates → c.distance far = c.distance near + extra):
    Owns coordinates coordinate far ↔ Owns coordinates coordinate near :=
  {
    forward = owns =>
      let member := ownsMem coordinates coordinate far owns
      (
        owns.left,
        other otherIn apart => arithmetic [owns.right other otherIn apart, shift other otherIn, shift coordinate member]
      ),
    backward = owns =>
      let member := ownsMem coordinates coordinate near owns
      (
        owns.left,
        other otherIn apart => arithmetic [owns.right other otherIn apart, shift other otherIn, shift coordinate member]
      )
  }

--| Seen from a coordinate, a place on its way to `far` is that much nearer.
theorem distanceFrom ∀ (c far near: Coords f)
    (between: CoordsBetween far near c):
    c.distance far = c.distance near + near.distance far :=
  arithmetic [distanceThrough far near c between, distanceSymm c far, distanceSymm c near, distanceSymm near far]

--| A location has the same owner as a place on a shortest path from it to every coordinate.
theorem ownsThrough ∀ (coordinates: List Location) (coordinate far near: Location)
    (between: ∀ (c: Location) => c ∈ coordinates → CoordsBetween far near c):
    Owns coordinates coordinate far ↔ Owns coordinates coordinate near :=
  ownsShift coordinates coordinate far near (near.distance far) (c member => distanceFrom c far near (between c member))
