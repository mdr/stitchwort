--| Facts about the plane (Plane.sw): turning is four-periodic and undone by
--| the other turn, on headings and on coordinates, in every frame (the
--| frame's law `up * up = 1` is all they need); turning a heading turns
--| its step (`coordsTurnRightHeading`); stepping along a heading and back
--| returns (`coordsStepOpposite`); the Manhattan length is kept by a turn
--| and obeys the triangle inequality; coordinates add as numbers do; and
--| sheets, grid offsets and boxes convert without loss; and a place between
--| two others on both axes is on a shortest path between them
--| (`distanceThrough`), which clamping a place into a box gives for every
--| place in the box (`boxClampThrough`), landing on the box's edge when the
--| place was outside it (`boxClampOnEdge`).

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (And, Bool, Eq, Int, List, Nat, NonEmptyList, Option, Or, Void)

-- Iterating a step that has a period

--| Iterating a function that comes back to where it started after `period`
--| steps, a whole number of times over, comes back too.
theorem iterateCycles ∀ (f: a → a) (period: Nat)
    (cycle: ∀ (x: a) => Nat.iterate period f x = x)
    (times: Nat) (x: a):
    Nat.iterate (times * period) f x = x :=
  match times with
    | Zero => byComputing
    | Succ times =>
      rewrite Nat.iterateAdd f period (times * period) x, cycle x then iterateCycles f period cycle times x

--| So only the remainder of the count by the period counts.
theorem iterateMod ∀ (f: a → a) (period: Nat)
    [auto positive: period ≠ 0]
    (cycle: ∀ (x: a) => Nat.iterate period f x = x)
    (count: Nat) (x: a):
    Nat.iterate count f x = Nat.iterate (count % period) f x :=
  calc Nat.iterate count f x
    _ = Nat.iterate ((count / period) * period + count % period) f x := rewrite <- Nat.divModEq count period
    _ = Nat.iterate (count % period) f (Nat.iterate ((count / period) * period) f x) :=
      Nat.iterateAdd f ((count / period) * period) (count % period) x
    _ = Nat.iterate (count % period) f x := rewrite iterateCycles f period cycle (count / period) x

-- Headings

theorem headingTurnRightFour ∀ (heading: Heading): heading.turnRight.turnRight.turnRight.turnRight = heading := cases

theorem headingTurnLeftRight ∀ (heading: Heading): heading.turnRight.turnLeft = heading := cases

theorem headingTurnRightLeft ∀ (heading: Heading): heading.turnLeft.turnRight = heading := cases

theorem headingOppositeTwoTurns ∀ (heading: Heading): heading.turnRight.turnRight = heading.opposite := cases

theorem headingOppositeOpposite ∀ (heading: Heading): heading.opposite.opposite = heading := cases

--| Four quarter turns are a full turn, so a count of quarter turns only matters modulo 4.
theorem headingTurnedMod ∀ (heading: Heading) (quarters: Nat):
    heading.turned quarters = heading.turned (quarters % 4) :=
  iterateMod Heading.turnRight 4 headingTurnedFour quarters heading

theorem headingTurnedFour ∀ (heading: Heading): Nat.iterate 4 Heading.turnRight heading = heading :=
  headingTurnRightFour heading

theorem memHeadings ∀ (heading: Heading): heading ∈ headings := match heading with
  | North => Inl byComputing
  | East => Inr (Inl byComputing)
  | South => Inr (Inr (Inl byComputing))
  | West => Inr (Inr (Inr (Inl byComputing)))

theorem headingToDirectionToHeading ∀ (heading: Heading): heading.toDirection.toHeading = heading := cases

theorem directionToHeadingToDirection ∀ (direction: Direction): direction.toHeading.toDirection = direction := cases

--| Turning a heading is turning its direction on the grid, and likewise the other turns.
theorem headingToDirectionTurnRight ∀ (heading: Heading):
    heading.turnRight.toDirection = heading.toDirection.turnRight :=
  cases

theorem headingToDirectionTurnLeft ∀ (heading: Heading): heading.turnLeft.toDirection = heading.toDirection.turnLeft :=
  cases

theorem headingToDirectionOpposite ∀ (heading: Heading): heading.opposite.toDirection = heading.toDirection.opposite :=
  cases

-- Coordinates

theorem coordsExt ∀ (coords other: Coords f) (sameX: coords.x = other.x) (sameY: coords.y = other.y): coords = other :=
  match coords, other with | { x, y }, { x = otherX, y = otherY } => rewrite sameX, sameY

theorem coordsPlusComm ∀ (coords other: Coords f): coords.plus other = other.plus coords :=
  coordsExt _ _ (arithmetic) (arithmetic)

theorem coordsPlusAssoc ∀ (coords other third: Coords f):
    (coords.plus other).plus third = coords.plus (other.plus third) :=
  coordsExt _ _ (arithmetic) (arithmetic)

theorem coordsPlusZero ∀ (coords: Coords f): coords.plus Coords.zero = coords := coordsExt _ _ (arithmetic) (arithmetic)

theorem coordsZeroPlus ∀ (coords: Coords f): Coords.zero.plus coords = coords := coordsExt _ _ (arithmetic) (arithmetic)

--| From `other`, the step to `coords` arrives at `coords`.
theorem coordsPlusMinus ∀ (coords other: Coords f): other.plus (coords.minus other) = coords :=
  coordsExt _ _ (arithmetic) (arithmetic)

theorem coordsMinusPlus ∀ (coords other: Coords f): (coords.plus other).minus other = coords :=
  coordsExt _ _ (arithmetic) (arithmetic)

theorem coordsNegatePlus ∀ (coords: Coords f): coords.plus coords.negate = Coords.zero :=
  coordsExt _ _ (arithmetic) (arithmetic)

theorem coordsTimesPlus ∀ (coords other: Coords f) (factor: Int):
    (coords.plus other).times factor = (coords.times factor).plus (other.times factor) :=
  coordsExt _ _ (algebra) (algebra)

-- Turning coordinates

theorem coordsTurnRightFour ∀ [auto frame: Frame f] (coords: Coords f):
    coords.turnRight.turnRight.turnRight.turnRight = coords :=
  coordsExt coords.turnRight.turnRight.turnRight.turnRight coords
    (algebra [(frame.up * frame.up + 1) * coords.x * frame.unit])
    (algebra [(frame.up * frame.up + 1) * coords.y * frame.unit])

theorem coordsTurnLeftRight ∀ [auto frame: Frame f] (coords: Coords f): coords.turnRight.turnLeft = coords :=
  coordsExt coords.turnRight.turnLeft coords (algebra [coords.x * frame.unit]) (algebra [coords.y * frame.unit])

theorem coordsTurnRightLeft ∀ [auto frame: Frame f] (coords: Coords f): coords.turnLeft.turnRight = coords :=
  coordsExt coords.turnLeft.turnRight coords (algebra [coords.x * frame.unit]) (algebra [coords.y * frame.unit])

theorem coordsTurnedFour ∀ [auto frame: Frame f] (coords: Coords f): Nat.iterate 4 Coords.turnRight coords = coords :=
  coordsTurnRightFour coords

--| Only the remainder of the quarter turns by 4 counts.
theorem coordsTurnedMod ∀ [auto frame: Frame f] (coords: Coords f) (quarters: Nat):
    coords.turned quarters = coords.turned (quarters % 4) :=
  iterateMod Coords.turnRight 4 coordsTurnedFour quarters coords

--| Turning twice is negating.
theorem coordsTurnRightTwice ∀ [auto frame: Frame f] (coords: Coords f): coords.turnRight.turnRight = coords.negate :=
  coordsExt coords.turnRight.turnRight coords.negate (algebra [coords.x * frame.unit]) (algebra [coords.y * frame.unit])

--| The step along a turned heading is the turned step: turning a heading turns where it points.
theorem coordsTurnRightHeading ∀ [auto frame: Frame f] (heading: Heading):
    (heading.toCoords: Coords f).turnRight = heading.turnRight.toCoords :=
  match heading with
    | North => coordsExt _ _ (algebra [frame.unit]) (algebra)
    | East => coordsExt _ _ (arithmetic) (arithmetic)
    | South => coordsExt _ _ (algebra [-frame.unit]) (algebra)
    | West => coordsExt _ _ (arithmetic) (arithmetic)

theorem coordsTurnLeftHeading ∀ [auto frame: Frame f] (heading: Heading):
    (heading.toCoords: Coords f).turnLeft = heading.turnLeft.toCoords :=
  match heading with
    | North => coordsExt _ _ (algebra [frame.unit]) (algebra)
    | East => coordsExt _ _ (arithmetic) (arithmetic)
    | South => coordsExt _ _ (algebra [frame.unit]) (algebra)
    | West => coordsExt _ _ (arithmetic) (arithmetic)

theorem coordsTurnedHeading ∀ [auto frame: Frame f] (heading: Heading) (quarters: Nat):
    (heading.toCoords: Coords f).turned quarters = (heading.turned quarters).toCoords :=
  match quarters with
    | Zero => byComputing
    | Succ quarters =>
      calc (heading.toCoords: Coords f).turned (Succ quarters)
        _ = ((heading.toCoords: Coords f).turned quarters).turnRight :=
          Nat.iterateSuccLast (Coords.turnRight: Coords f → Coords f) quarters heading.toCoords
        _ = (heading.turned quarters).toCoords.turnRight := rewrite coordsTurnedHeading heading quarters
        _ = (heading.turned quarters).turnRight.toCoords := coordsTurnRightHeading (heading.turned quarters)
        _ = (heading.turned (Succ quarters)).toCoords := rewrite Nat.iterateSuccLast Heading.turnRight quarters heading

-- Steps

--| The step the opposite way is the opposite step.
theorem headingOppositeCoords ∀ [auto frame: Frame f] (heading: Heading):
    (heading.opposite.toCoords: Coords f) = heading.toCoords.negate :=
  match heading with | North | East | South | West => coordsExt _ _ (arithmetic) (arithmetic)

--| A step along a heading then a step along the opposite one returns.
theorem coordsStepOpposite ∀ [auto frame: Frame f] (coords: Coords f) (heading: Heading):
    (coords.step heading).step heading.opposite = coords :=
  coordsExt _ _
    (match heading with
      | North | East | South => arithmetic
      | West => arithmetic)
    (match heading with
      | North | East | South => arithmetic
      | West => arithmetic)

theorem coordsMovedZero ∀ [auto frame: Frame f] (coords: Coords f) (heading: Heading):
    coords.moved heading 0 = coords :=
  coordsExt _ _ (arithmetic) (arithmetic)

--| Moving `distance + 1` is moving `distance` and then one more step.
theorem coordsMovedSucc ∀ [auto frame: Frame f] (coords: Coords f) (heading: Heading) (distance: Nat):
    coords.moved heading (distance + 1) = (coords.moved heading distance).step heading :=
  coordsExt _ _ (algebra) (algebra)

-- Distances

theorem manhattanZero: (Coords.zero: Coords f).manhattan = 0 := byComputing

--| Only the origin has length 0.
theorem manhattanZeroOnly ∀ (coords: Coords f) (zero: coords.manhattan = 0): coords = Coords.zero :=
  coordsExt _ _ (Int.natAbsZero coords.x (arithmetic)) (Int.natAbsZero coords.y (arithmetic))

theorem manhattanNegate ∀ (coords: Coords f): coords.negate.manhattan = coords.manhattan :=
  rewrite Int.natAbsNegate coords.x, Int.natAbsNegate coords.y

theorem manhattanTimes ∀ (coords: Coords f) (factor: Int):
    (coords.times factor).manhattan = coords.manhattan * factor.natAbs :=
  rewrite Int.natAbsMul coords.x factor, Int.natAbsMul coords.y factor then algebra

--| A frame's `up` is 1 or -1, so it keeps lengths.
theorem upAbs [auto frame: Frame f]: frame.up.natAbs = 1 := Int.natAbsOfMulSelfOne frame.up frame.unit

--| A quarter turn keeps the length, in every frame.
theorem manhattanTurnRight ∀ [auto frame: Frame f] (coords: Coords f): coords.turnRight.manhattan = coords.manhattan :=
  rewrite Int.natAbsNegate (frame.up * coords.x),
      Int.natAbsMul frame.up coords.y,
      Int.natAbsMul frame.up coords.x,
      upAbs [frame := frame] then
    arithmetic

theorem manhattanTriangle ∀ (coords other: Coords f):
    (coords.plus other).manhattan ≤ coords.manhattan + other.manhattan :=
  arithmetic [Int.natAbsAdd coords.x other.x, Int.natAbsAdd coords.y other.y]

theorem distanceSelf ∀ (coords: Coords f): coords.distance coords = 0 :=
  let sameX: coords.x - coords.x = 0 := arithmetic
  let sameY: coords.y - coords.y = 0 := arithmetic
  rewrite sameX, sameY

theorem distanceSymm ∀ (coords other: Coords f): coords.distance other = other.distance coords :=
  rewrite Int.natAbsSubComm coords.x other.x, Int.natAbsSubComm coords.y other.y

theorem distanceTriangle ∀ (coords other third: Coords f):
    coords.distance third ≤ coords.distance other + other.distance third :=
  let xs: (Coords.minus coords third).x.natAbs
    ≤ (Coords.minus coords other).x.natAbs + (Coords.minus other third).x.natAbs :=
    Int.natAbsTriangle coords.x other.x third.x
  let ys: (Coords.minus coords third).y.natAbs
    ≤ (Coords.minus coords other).y.natAbs + (Coords.minus other third).y.natAbs :=
    Int.natAbsTriangle coords.y other.y third.y
  arithmetic

--| Only a place itself is at distance 0 from it.
theorem distanceZeroOnly ∀ (coords other: Coords f) (zero: coords.distance other = 0): coords = other :=
  coordsExt _ _
    (arithmetic [Int.natAbsZero (coords.x - other.x) (arithmetic)])
    (arithmetic [Int.natAbsZero (coords.y - other.y) (arithmetic)])

-- CoordsBetween the worlds

theorem pointToCoordsToPoint ∀ (point: Point): point.toCoords.toPoint = Some point := match point with
  | { x, y } => byComputing

--| Coordinates that convert to a point are that point's.
theorem toPointSome ∀ (coords: Coords YDown) (point: Point)
    (converts: coords.toPoint = Some point):
    point.toCoords = coords :=
  match xAt: coords.x.toNatChecked with
    | Some x =>
      match yAt: coords.y.toNatChecked with
        | Some y =>
          rewrite <- Option.someInjective converts then
            coordsExt _ _
              (Eq.flipped (Int.toNatCheckedSome coords.x x xAt))
              (Eq.flipped (Int.toNatCheckedSome coords.y y yAt))

--| Negative coordinates are not a point.
theorem toPointNone ∀ (coords: Coords YDown) (negative: coords.x < 0 ∨ coords.y < 0): coords.toPoint = None := cases

theorem offsetToCoordsToOffset ∀ (offset: Offset): offset.toCoords.toOffset = offset := match offset with
  | { rows, columns } => byComputing

theorem coordsToOffsetToCoords ∀ (coords: Coords YDown): coords.toOffset.toCoords = coords := match coords with
  | { x, y } => byComputing

--| A point converted to coordinates and read as a grid offset is its position's offset from the corner.
theorem pointToCoordsOffset ∀ (point: Point):
    point.toCoords.toOffset = (point.toPosition.minus { row = 0, column = 0 }) :=
  byComputing

--| With `y` down, a heading's step is its grid direction's step.
theorem headingCoordsDown ∀ (heading: Heading):
    (heading.toCoords: Coords YDown) = heading.toDirection.offset.toCoords :=
  cases

--| Turning on the page is the same turn on the grid: `YDown` coordinates turned right are the grid offset turned right.
theorem coordsTurnRightDown ∀ (heading: Heading):
    (heading.toCoords: Coords YDown).turnRight = heading.turnRight.toDirection.offset.toCoords :=
  rewrite coordsTurnRightHeading [f := YDown] heading then headingCoordsDown heading.turnRight

-- Boxes

--| `contains` as the inequalities it checks.
theorem boxContains ∀ (box: Box f) (coords: Coords f):
    box.contains coords = True
      ↔ box.low.x ≤ coords.x ∧ coords.x ≤ box.high.x ∧ box.low.y ≤ coords.y ∧ coords.y ≤ box.high.y :=
  { forward = holds => arithmetic, backward = holds => arithmetic }

--| A box contains its corners when it isn't empty.
theorem boxContainsLow ∀ (box: Box f)
    (nonempty: box.low.x ≤ box.high.x ∧ box.low.y ≤ box.high.y):
    box.contains box.low = True :=
  arithmetic

theorem boxContainsHigh ∀ (box: Box f)
    (nonempty: box.low.x ≤ box.high.x ∧ box.low.y ≤ box.high.y):
    box.contains box.high = True :=
  arithmetic

--| With `y` up the top is the largest `y`...
theorem boxTopYUp ∀ (box: Box YUp): box.top = box.high.y := byComputing

theorem boxBottomYUp ∀ (box: Box YUp): box.bottom = box.low.y := byComputing

--| ...and with `y` down the smallest.
theorem boxTopYDown ∀ (box: Box YDown): box.top = box.low.y := byComputing

theorem boxBottomYDown ∀ (box: Box YDown): box.bottom = box.high.y := byComputing

-- Sizes

theorem sizeContains ∀ (size: Size) (position: Position):
    size.contains position = True ↔ position.row < size.height ∧ position.column < size.width :=
  { forward = holds => arithmetic, backward = holds => arithmetic }

-- Box locations

--| `locations` as the nested ranges it is written as.
theorem boxLocationsFlat ∀ (box: Box f):
    box.locations
      = (box.low.y ..= box.high.y).flatMap (y => (box.low.x ..= box.high.x).map (x => ({ x, y }: Coords f))) :=
  byComputing

--| The places listed are exactly the box's.
theorem boxMemLocations ∀ (box: Box f) (coords: Coords f): coords ∈ box.locations ↔ box.contains coords = True :=
  rewrite boxLocationsFlat box then
    {
      forward = mem =>
        let (y, x, yMem, xMem, same) :=
          (List.memFlatMapMap
                (box.low.y ..= box.high.y)
                (y => box.low.x ..= box.high.x)
                (y x => ({ x, y }: Coords f))
                coords).forward mem
        rewrite same then arithmetic,
      backward = holds =>
        match coords with
          | { x, y } =>
            (List.memFlatMapMap
              (box.low.y ..= box.high.y)
              (y => box.low.x ..= box.high.x)
              (y x => ({ x, y }: Coords f))
              { x, y }).backward
              (y, x, arithmetic, arithmetic, byComputing)
    }

--| No place is listed twice: the rows are distinct, since each place's `y`
--| says its row, and within a row the `x` says the place.
theorem boxLocationsDistinct ∀ (box: Box f): box.locations.Distinct :=
  rewrite boxLocationsFlat box then
    List.distinctFlatMap _
      (.y) _
      (intDistinctRange _ _)
      (y mem => List.distinctMap _ (intDistinctRange _ _) _ (a b same => Eq.cong (.x) same))
      (y mem place placeMem =>
        let (x, xMem, placed) := List.memMapElim _ place _ placeMem
        rewrite <- placed)

--| There are as many places as the height times the width.
theorem boxLengthLocations ∀ (box: Box f):
    box.locations.length = (box.high.y - box.low.y + 1).toNat * (box.high.x - box.low.x + 1).toNat :=
  rewrite boxLocationsFlat box then
    let rows :=
      List.lengthFlatMapConst
        (box.low.y ..= box.high.y)
        (y => (box.low.x ..= box.high.x).map (x => ({ x, y }: Coords f)))
        (box.high.x - box.low.x + 1).toNat
        (y mem =>
          let same: box.high.x + 1 - box.low.x = box.high.x - box.low.x + 1 := arithmetic
          rewrite List.lengthMap _ _, Int.lengthRange box.low.x (box.high.x + 1), same)
    let same: box.high.y + 1 - box.low.y = box.high.y - box.low.y + 1 := arithmetic
    rewrite rows, Int.lengthRange box.low.y (box.high.y + 1), same

-- Box edges and bounds

--| `onEdge` as what it checks: in the box, and on a side.
theorem boxOnEdge ∀ (box: Box f) (coords: Coords f):
    box.onEdge coords = True
      ↔ box.contains coords = True
        ∧ (coords.x = box.low.x ∨ coords.x = box.high.x ∨ coords.y = box.low.y ∨ coords.y = box.high.y) :=
  { forward = holds => arithmetic, backward = holds => arithmetic }

--| The places listed as the box's edge are those on a side.
theorem boxMemEdge ∀ (box: Box f) (coords: Coords f): coords ∈ box.edge ↔ box.onEdge coords = True := {
  forward = mem => (List.memFilter box.locations box.onEdge mem).right,
  backward = holds =>
    List.memFilterIntro box.locations box.onEdge
      ((boxMemLocations box coords).backward ((boxOnEdge box coords).forward holds).left)
      holds
}

--| The box around some points is the one from their least and greatest `x` and `y`.
theorem boxAroundEq ∀ (points: NonEmptyList (Coords f)):
    Box.around points
      = {
        low = { x = points.minimumOf .x, y = points.minimumOf .y },
        high = { x = points.maximumOf .x, y = points.maximumOf .y }
      } :=
  rewrite NonEmptyList.minMaxOfFst points (.x),
      NonEmptyList.minMaxOfSnd points (.x),
      NonEmptyList.minMaxOfFst points (.y),
      NonEmptyList.minMaxOfSnd points (.y)

--| The low corner of the box around some points, field by field.
theorem boxAroundLow ∀ (points: NonEmptyList (Coords f)):
    (Box.around points).low.x = points.minimumOf .x ∧ (Box.around points).low.y = points.minimumOf .y :=
  rewrite boxAroundEq points then (byComputing, byComputing)

--| The high corner of the box around some points, field by field.
theorem boxAroundHigh ∀ (points: NonEmptyList (Coords f)):
    (Box.around points).high.x = points.maximumOf .x ∧ (Box.around points).high.y = points.maximumOf .y :=
  rewrite boxAroundEq points then (byComputing, byComputing)

--| The box around some points holds each of them.
theorem boxAroundContains ∀ (points: NonEmptyList (Coords f)) (p: Coords f):
    p ∈ points.toList → (Box.around points).contains p = True :=
  mem =>
    let lowX := NonEmptyList.minimumLe (points.map (.x)) p.x (NonEmptyList.mapMem points (.x) p mem)
    let lowY := NonEmptyList.minimumLe (points.map (.y)) p.y (NonEmptyList.mapMem points (.y) p mem)
    let highX := NonEmptyList.maximumLe (points.map (.x)) p.x (NonEmptyList.mapMem points (.x) p mem)
    let highY := NonEmptyList.maximumLe (points.map (.y)) p.y (NonEmptyList.mapMem points (.y) p mem)
    let (lowXIs, lowYIs) := boxAroundLow points
    let (highXIs, highYIs) := boxAroundHigh points
    arithmetic

--| A point of the list has the least `x` (and likewise for each of the four extremes).
theorem pointsExtreme ∀ (points: NonEmptyList (Coords f)) (key: Coords f → Int) (value: Int)
    (mem: NonEmptyList.Mem value (points.map key)):
    ∃ (p: Coords f) => p ∈ points.toList ∧ key p = value :=
  let (p, pMem, same) := List.memMapElim key value points.toList mem
  (p, pMem, same)

--| Minimality: a box that holds every point holds the corners of the box around them, so the box around
--| them is inside any other that holds them.
theorem boxAroundMinimal ∀ (points: NonEmptyList (Coords f)) (box: Box f)
    (all: ∀ (p: Coords f) => p ∈ points.toList → box.contains p = True):
    box.contains (Box.around points).low = True ∧ box.contains (Box.around points).high = True :=
  let (a, aMem, aSame) := pointsExtreme points (.x) _ (NonEmptyList.minimumMem (points.map (.x)))
  let (b, bMem, bSame) := pointsExtreme points (.y) _ (NonEmptyList.minimumMem (points.map (.y)))
  let (c, cMem, cSame) := pointsExtreme points (.x) _ (NonEmptyList.maximumMem (points.map (.x)))
  let (d, dMem, dSame) := pointsExtreme points (.y) _ (NonEmptyList.maximumMem (points.map (.y)))
  let inA := all a aMem
  let inB := all b bMem
  let inC := all c cMem
  let inD := all d dMem
  let ordered := boxAroundContains points
  let (lowXIs, lowYIs) := boxAroundLow points
  let (highXIs, highYIs) := boxAroundHigh points
  (arithmetic, arithmetic)

-- Std candidates

--| A run of integers has no repeats.
theorem intDistinctRangeFrom ∀ (c: Nat) (s: Int): List.Distinct (Int.rangeFrom c s) := match c with
  | Zero => Trivial
  | Succ c => Both (m => Void.impossible (arithmetic [Int.memRangeFrom s c (s + 1) m])) (intDistinctRangeFrom c (s + 1))

--| A range of integers has no repeats.
theorem intDistinctRange ∀ (a b: Int): List.Distinct (Int.range a b) := intDistinctRangeFrom (b - a).toNat a

-- Distance along a line, and clamping into a box

--| The Manhattan distance, spelled out.
theorem distanceAbs ∀ (p q: Coords f): p.distance q = (p.x - q.x).natAbs + (p.y - q.y).natAbs := byComputing

--| `q` lies between `p` and `c`, on a line.
def IntBetween (p q c: Int): Prop := (p ≤ q ∧ q ≤ c) ∨ (c ≤ q ∧ q ≤ p)

--| On a line, going by way of a point between costs nothing extra.
theorem intThrough ∀ (p q c: Int) (between: IntBetween p q c): (p - c).natAbs = (p - q).natAbs + (q - c).natAbs :=
  match between with
    | Inl (lower, upper) => arithmetic
    | Inr (lower, upper) => arithmetic

--| `q` lies between `p` and `c` on both axes: on a shortest path from `p` to `c`.
def CoordsBetween (p q c: Coords f): Prop := IntBetween p.x q.x c.x ∧ IntBetween p.y q.y c.y

--| By way of a place between costs nothing extra.
theorem distanceThrough ∀ (p q c: Coords f)
    (between: CoordsBetween p q c):
    p.distance c = p.distance q + q.distance c :=
  let alongX := intThrough p.x q.x c.x between.left
  let alongY := intThrough p.y q.y c.y between.right
  rewrite distanceAbs p c, distanceAbs p q, distanceAbs q c then arithmetic

--| A clamped value lies between the value and anything in the range.
theorem clampIntBetween ∀ (v low high c: Int)
    (above: low ≤ c)
    (below: c ≤ high):
    IntBetween v (clampInt v low high) c :=
  match l: v < low with
    | True => Inl (arithmetic, arithmetic)
    | False =>
      match h: high < v with
        | True => Inr (arithmetic, arithmetic)
        | False =>
          match o: v <= c with
            | True => Inl (arithmetic, arithmetic)
            | False => Inr (arithmetic, arithmetic)

--| The clamped place lies between the place and every place in the box.
theorem boxClampThrough ∀ (box: Box f) (coords c: Coords f) (inside: box.contains c):
    CoordsBetween coords (box.clamp coords) c :=
  let (lowX, highX, lowY, highY) := (boxContains box c).forward inside
  (
    clampIntBetween coords.x box.low.x box.high.x c.x lowX highX,
    clampIntBetween coords.y box.low.y box.high.y c.y lowY highY
  )

--| A clamped value is in the range, when the range isn't empty.
theorem clampIntIn ∀ (v low high: Int) (nonempty: low ≤ high): low ≤ clampInt v low high ∧ clampInt v low high ≤ high :=
  match l: v < low with
    | True => (arithmetic, arithmetic)
    | False =>
      match h: high < v with
        | True => (arithmetic, arithmetic)
        | False => (arithmetic, arithmetic)

--| The clamped place is in the box, when the box isn't empty.
theorem boxClampContains ∀ (box: Box f) (coords: Coords f)
    (nonempty: box.low.x ≤ box.high.x ∧ box.low.y ≤ box.high.y):
    box.contains (box.clamp coords) :=
  let (lowX, highX) := clampIntIn coords.x box.low.x box.high.x nonempty.left
  let (lowY, highY) := clampIntIn coords.y box.low.y box.high.y nonempty.right
  (boxContains box (box.clamp coords)).backward (lowX, highX, lowY, highY)

--| Clamping a value outside the range lands on an end of it, at least a step away.
theorem clampIntOut ∀ (v low high: Int)
    (nonempty: low ≤ high)
    (outside: (low <= v && v <= high) = False):
    (clampInt v low high = low ∨ clampInt v low high = high) ∧ 1 ≤ (v - clampInt v low high).natAbs :=
  match l: v < low with
    | True => (Inl byComputing, arithmetic)
    | False =>
      match h: high < v with
        | True => (Inr byComputing, arithmetic)
        | False => (arithmetic: Void).impossible

--| Clamping a place outside a non-empty box lands on the box's edge, at
--| least a step away: the place is outside the range on one axis, where
--| clamping lands on an end (`clampIntOut`).
theorem boxClampOnEdge ∀ (box: Box f) (coords: Coords f)
    (nonempty: box.low.x ≤ box.high.x ∧ box.low.y ≤ box.high.y)
    (outside: box.contains coords = False):
    box.onEdge (box.clamp coords) ∧ 1 ≤ coords.distance (box.clamp coords) :=
  let inBox := boxClampContains box coords nonempty
  let apart := distanceAbs coords (box.clamp coords)
  match xIn: (box.low.x <= coords.x && coords.x <= box.high.x) with
    | False =>
      let (atEnd, step) := clampIntOut coords.x box.low.x box.high.x nonempty.left xIn
      match atEnd with
        | Inl atLow => ((boxOnEdge box _).backward (inBox, Inl atLow), arithmetic)
        | Inr atHigh => ((boxOnEdge box _).backward (inBox, Inr (Inl atHigh)), arithmetic)
    | True =>
      match yIn: (box.low.y <= coords.y && coords.y <= box.high.y) with
        | False =>
          let (atEnd, step) := clampIntOut coords.y box.low.y box.high.y nonempty.right yIn
          match atEnd with
            | Inl atLow => ((boxOnEdge box _).backward (inBox, Inr (Inr (Inl atLow))), arithmetic)
            | Inr atHigh => ((boxOnEdge box _).backward (inBox, Inr (Inr (Inr atHigh))), arithmetic)

--| A step along the `x` axis is as long as its size.
theorem distanceShiftX ∀ (p: Coords f) (k: Int): p.distance { x = p.x + k, y = p.y } = k.natAbs :=
  rewrite distanceAbs p _ then arithmetic

--| A step along the `y` axis is as long as its size.
theorem distanceShiftY ∀ (p: Coords f) (k: Int): p.distance { x = p.x, y = p.y + k } = k.natAbs :=
  rewrite distanceAbs p _ then arithmetic

--| A value lies between itself and anything.
theorem intBetweenSame ∀ (v c: Int): IntBetween v v c :=
  if below: v ≤ c then Inl (arithmetic, below) else Inr (arithmetic, arithmetic)

--| From a place on a box's edge, there are places straight out from the box
--| as far away as you like, with the edge place between them and every place
--| in the box: step out across whichever side the place is on.
theorem boxOutward ∀ (box: Box f) (edge: Coords f) (onEdge: box.onEdge edge) (steps: Nat):
    ∃ (far: Coords f) => (∀ (c: Coords f) => box.contains c → CoordsBetween far edge c) ∧ edge.distance far = steps :=
  let (_, side) := (boxOnEdge box edge).forward onEdge
  match side with
    | Inl atLow => (
      { x = edge.x + (0 - steps.toInt), y = edge.y },
      c inside =>
        let (lowX, highX, lowY, highY) := (boxContains box c).forward inside
        (Inl (arithmetic, arithmetic), intBetweenSame edge.y c.y),
      rewrite distanceShiftX edge (0 - steps.toInt), Int.natAbsNegate steps.toInt, Int.natAbsToInt steps
    )
    | Inr (Inl atHigh) => (
      { x = edge.x + steps.toInt, y = edge.y },
      c inside =>
        let (lowX, highX, lowY, highY) := (boxContains box c).forward inside
        (Inr (arithmetic, arithmetic), intBetweenSame edge.y c.y),
      rewrite distanceShiftX edge steps.toInt, Int.natAbsToInt steps
    )
    | Inr (Inr (Inl atLow)) => (
      { x = edge.x, y = edge.y + (0 - steps.toInt) },
      c inside =>
        let (lowX, highX, lowY, highY) := (boxContains box c).forward inside
        (intBetweenSame edge.x c.x, Inl (arithmetic, arithmetic)),
      rewrite distanceShiftY edge (0 - steps.toInt), Int.natAbsNegate steps.toInt, Int.natAbsToInt steps
    )
    | Inr (Inr (Inr atHigh)) => (
      { x = edge.x, y = edge.y + steps.toInt },
      c inside =>
        let (lowX, highX, lowY, highY) := (boxContains box c).forward inside
        (intBetweenSame edge.x c.x, Inr (arithmetic, arithmetic)),
      rewrite distanceShiftY edge steps.toInt, Int.natAbsToInt steps
    )
