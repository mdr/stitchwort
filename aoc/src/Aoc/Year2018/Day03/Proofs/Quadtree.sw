--| The quadtree version is correct: part 1 counts the square inches within
--| two or more claims (`part1QuadtreeCorrect`), and part 2 finds an intact
--| claim exactly when there is one (`part2QuadtreeSound`,
--| `part2QuadtreeComplete`).

namespace Aoc.Year2018.Day03.Proofs
import Aoc.Common (Point)
import Aoc.Year2018.Day03 (..)
import Aoc.Year2018.Day03.Spec (..)
import Std (Bool, Eq, List, Nat, Option)

--| The square inches of the square of side `2 ^ level` at `origin`, listed
--| quarter by quarter as the quadtree splits it.
def quadPoints (level: Nat) (origin: Point): List Point := match level with
  | Zero => [origin]
  | Succ below =>
    let half := Nat.pow 2 below
    quadPoints below origin
      ++ (quadPoints below { x = origin.x + half, y = origin.y }
        ++ (quadPoints below { x = origin.x, y = origin.y + half }
          ++ quadPoints below { x = origin.x + half, y = origin.y + half }))

theorem powTwoSucc ∀ (below: Nat): Nat.pow 2 (Succ below) = Nat.pow 2 below * 2 := byComputing

--| Every square inch `quadPoints` lists is in the square.
theorem quadPointsInside ∀ (level: Nat) (origin point: Point)
    (member: point ∈ quadPoints level origin):
    (square level origin).contains point :=
  match level with
    | Zero =>
      match member with
        | Inl same => rewrite <- same then (arithmetic, arithmetic, arithmetic, arithmetic)
        | Inr nothing => nothing.impossible
    | Succ below =>
      let half := Nat.pow 2 below
      let twice := powTwoSucc below
      match List.memAppend point _ _ member with
        | Inl inTopLeft =>
          let (left, (right, (top, bottom))) := quadPointsInside below origin point inTopLeft
          (arithmetic, arithmetic, arithmetic, arithmetic)
        | Inr rest =>
          match List.memAppend point _ _ rest with
            | Inl inTopRight =>
              let (left, (right, (top, bottom))) :=
                quadPointsInside below { x = origin.x + half, y = origin.y } point inTopRight
              (arithmetic, arithmetic, arithmetic, arithmetic)
            | Inr lower =>
              match List.memAppend point _ _ lower with
                | Inl inBottomLeft =>
                  let (left, (right, (top, bottom))) :=
                    quadPointsInside below { x = origin.x, y = origin.y + half } point inBottomLeft
                  (arithmetic, arithmetic, arithmetic, arithmetic)
                | Inr inBottomRight =>
                  let (left, (right, (top, bottom))) :=
                    quadPointsInside below { x = origin.x + half, y = origin.y + half } point inBottomRight
                  (arithmetic, arithmetic, arithmetic, arithmetic)

--| `quadPoints` lists every square inch of the square.
theorem quadPointsCover ∀ (level: Nat) (origin point: Point) (inside: (square level origin).contains point):
    point ∈ quadPoints level origin :=
  let (left, (right, (top, bottom))) := inside
  match level with
    | Zero =>
      match point, origin with
        | { x, y }, { x = ox, y = oy } => Inl (rewrite (arithmetic: ox = x), (arithmetic: oy = y))
    | Succ below =>
      let half := Nat.pow 2 below
      let twice := powTwoSucc below
      let topRight: Point := { x = origin.x + half, y = origin.y }
      let bottomLeft: Point := { x = origin.x, y = origin.y + half }
      let bottomRight: Point := { x = origin.x + half, y = origin.y + half }
      match across: point.x < origin.x + half, down: point.y < origin.y + half with
        | True, True =>
          List.memAppendLeft point _ _
            (quadPointsCover below origin point ((arithmetic, arithmetic, arithmetic, arithmetic)))
        | False, True =>
          List.memAppendRight point _ _
            (List.memAppendLeft point _ _
              (quadPointsCover below topRight point ((arithmetic, arithmetic, arithmetic, arithmetic))))
        | True, False =>
          List.memAppendRight point _ _
            (List.memAppendRight point _ _
              (List.memAppendLeft point _ _
                (quadPointsCover below bottomLeft point ((arithmetic, arithmetic, arithmetic, arithmetic)))))
        | False, False =>
          List.memAppendRight point _ _
            (List.memAppendRight point _ _
              (List.memAppendRight point _ _
                (quadPointsCover below bottomRight point ((arithmetic, arithmetic, arithmetic, arithmetic)))))

--| `quadPoints` lists no square inch twice: the quarters don't overlap.
theorem quadPointsDistinct ∀ (level: Nat) (origin: Point): List.Distinct (quadPoints level origin) := match level with
  | Zero => Both (member => member) Trivial
  | Succ below =>
    let half := Nat.pow 2 below
    let topRight: Point := { x = origin.x + half, y = origin.y }
    let bottomLeft: Point := { x = origin.x, y = origin.y + half }
    let bottomRight: Point := { x = origin.x + half, y = origin.y + half }
    let lower := List.append (quadPoints below bottomLeft) (quadPoints below bottomRight)
    let others := List.append (quadPoints below topRight) lower
    let lowerApart: List.Disjoint (quadPoints below bottomLeft) (quadPoints below bottomRight) :=
      List.allOfMem _ _ (point inLeft inRight =>
        let (_, (leftEnd, _)) := quadPointsInside below bottomLeft point inLeft
        let (rightStart, _) := quadPointsInside below bottomRight point inRight
        arithmetic)
    let topRightApart: List.Disjoint (quadPoints below topRight) lower := List.allOfMem _ _ (point inTopRight inLower =>
      let (_, (_, (_, topEnd))) := quadPointsInside below topRight point inTopRight
      match List.memAppend point _ _ inLower with
        | Inl inBottomLeft =>
          let (_, (_, (lowerStart, _))) := quadPointsInside below bottomLeft point inBottomLeft
          arithmetic
        | Inr inBottomRight =>
          let (_, (_, (lowerStart, _))) := quadPointsInside below bottomRight point inBottomRight
          arithmetic)
    let topLeftApart: List.Disjoint (quadPoints below origin) others := List.allOfMem _ _ (point inTopLeft inOthers =>
      let (_, (leftEnd, (_, topEnd))) := quadPointsInside below origin point inTopLeft
      match List.memAppend point _ _ inOthers with
        | Inl inTopRight =>
          let (rightStart, _) := quadPointsInside below topRight point inTopRight
          arithmetic
        | Inr inLower =>
          match List.memAppend point _ _ inLower with
            | Inl inBottomLeft =>
              let (_, (_, (lowerStart, _))) := quadPointsInside below bottomLeft point inBottomLeft
              arithmetic
            | Inr inBottomRight =>
              let (_, (_, (lowerStart, _))) := quadPointsInside below bottomRight point inBottomRight
              arithmetic)
    List.distinctAppend _ _
      (quadPointsDistinct below origin)
      (List.distinctAppend _ _
        (quadPointsDistinct below topRight)
        (List.distinctAppend _ _
          (quadPointsDistinct below bottomLeft)
          (quadPointsDistinct below bottomRight)
          lowerApart)
        topRightApart)
      topLeftApart

--| One of four things, by which quarter of the square of side `2 * half` at
--| `origin` holds `point`.
def pick (half: Nat) (origin point: Point) (topLeft topRight bottomLeft bottomRight: a): a :=
  if point.y < origin.y + half then if point.x < origin.x + half then topLeft else topRight
  else if point.x < origin.x + half then bottomLeft
  else bottomRight

--| The corner of the quarter holding `point`.
def quarterCorner (half: Nat) (origin point: Point): Point :=
  pick half origin point origin { x = origin.x + half, y = origin.y } { x = origin.x, y = origin.y + half } {
    x = origin.x + half,
    y = origin.y + half
  }

--| How many claims a quadtree region of side `2 ^ level` at `origin` says
--| cover `point`, a square inch in it: the extras on the way down to the
--| `Uniform` region holding it, plus that region's count.
def Quad.countAt (quad: Quad) (level: Nat) (origin point: Point): Nat := match quad, level with
  | Uniform count, _ => count
  | Split extra topLeft topRight bottomLeft bottomRight, Succ below =>
    let half := Nat.pow 2 below
    extra
      + (pick half origin point topLeft topRight bottomLeft bottomRight).countAt below
        (quarterCorner half origin point)
        point
  | Split extra _ _ _ _, Zero => extra

theorem pickBoth ∀ (half: Nat) (origin point: Point) (g: a → b → c) (a1 a2 a3 a4: a) (b1 b2 b3 b4: b):
    pick half origin point (g a1 b1) (g a2 b2) (g a3 b3) (g a4 b4)
      = g (pick half origin point a1 a2 a3 a4) (pick half origin point b1 b2 b3 b4) :=
  match point.y < origin.y + half, point.x < origin.x + half with
    | True, True => byComputing
    | True, False => byComputing
    | False, True => byComputing
    | False, False => byComputing

--| A square inch of a square is in the square of the quarter holding it.
theorem quarterInside ∀ (below: Nat) (origin point: Point) (inside: (square (Succ below) origin).contains point):
    (square below (quarterCorner (Nat.pow 2 below) origin point)).contains point :=
  let (left, (right, (top, bottom))) := inside
  let twice := powTwoSucc below
  match down: point.y < origin.y + Nat.pow 2 below, across: point.x < origin.x + Nat.pow 2 below with
    | True, True => (arithmetic, arithmetic, arithmetic, arithmetic)
    | True, False => (arithmetic, arithmetic, arithmetic, arithmetic)
    | False, True => (arithmetic, arithmetic, arithmetic, arithmetic)
    | False, False => (arithmetic, arithmetic, arithmetic, arithmetic)

theorem uniformCount ∀ (count level: Nat) (origin point: Point): (Uniform count).countAt level origin point = count :=
  match level with
    | Zero => byComputing
    | Succ below => byComputing

theorem addMissed ∀ (quad: Quad) (level: Nat) (origin: Point) (rect: Rect)
    (missed: rect.overlaps (square level origin) = False):
    quad.add level origin rect = quad :=
  match level with
    | Zero => rewrite missed
    | Succ below => rewrite missed

theorem addCovered ∀ (quad: Quad) (level: Nat) (origin point: Point) (rect: Rect)
    (hit: rect.overlaps (square level origin) = True)
    (whole: rect.covers (square level origin) = True):
    (quad.add level origin rect).countAt level origin point = quad.countAt level origin point + 1 :=
  match quad, level with
    | Uniform count, Zero => rewrite hit, whole
    | Uniform count, Succ below => rewrite hit, whole
    | Split extra topLeft topRight bottomLeft bottomRight, Zero => rewrite hit, whole
    | Split extra topLeft topRight bottomLeft bottomRight, Succ below => rewrite hit, whole then arithmetic

theorem pickSame ∀ (half: Nat) (origin point: Point) (x: a): pick half origin point x x x x = x :=
  match point.y < origin.y + half, point.x < origin.x + half with
    | True, True => byComputing
    | True, False => byComputing
    | False, True => byComputing
    | False, False => byComputing

--| Adding a claim to a region adds 1 to the square inches of the region
--| the claim contains, and nothing to the rest.
--|
--| Proof idea: follow `Quad.add`'s cases. A claim that misses the region
--| contains none of its inches (`overlapsShares`); one that covers it
--| contains all of them; at level 0 the region is one inch, so overlapping
--| means covering; otherwise the inch's quarter gets the claim, by
--| induction, and `pickBoth` brings the quarters' `add` out of `pick`.
theorem addCount ∀ (quad: Quad) (level: Nat) (origin point: Point)
    (rect: Rect) (inside: (square level origin).contains point):
    (quad.add level origin rect).countAt level origin point
      = quad.countAt level origin point + Bool.toNat (rect.contains point) :=
  match hit: rect.overlaps (square level origin) with
    | False =>
      let outside: rect.contains point = False := match inRect: rect.contains point with
        | False => byComputing
        | True =>
          let shares := (overlapsShares rect (square level origin)).backward (point, inRect, inside)
          (Bool.falseNotTrue (rewrite hit at shares then shares)).impossible
      rewrite addMissed quad level origin rect hit, outside then arithmetic
    | True =>
      match whole: rect.covers (square level origin) with
        | True =>
          let (left, (right, (top, bottom))) := inside
          let (coversLeft, (coversRight, (coversTop, coversBottom))) := whole
          let inRect: rect.contains point = True := (arithmetic, arithmetic, arithmetic, arithmetic)
          rewrite addCovered quad level origin point rect hit whole, inRect then arithmetic
        | False =>
          match level with
            | Zero =>
              let (across, down) := hit
              let covers: rect.covers (square Zero origin) = True := (arithmetic, arithmetic, arithmetic, arithmetic)
              (Bool.falseNotTrue (rewrite whole at covers then covers)).impossible
            | Succ below =>
              let half := Nat.pow 2 below
              let corner := quarterCorner half origin point
              let within := quarterInside below origin point inside
              let grow: Quad → Point → Quad := quarter at => quarter.add below at rect
              match quad with
                | Uniform count =>
                  let deeper := addCount (Uniform 0) below corner point rect within
                  rewrite hit,
                      whole,
                      pickBoth half origin point grow
                        (Uniform 0)
                        (Uniform 0)
                        (Uniform 0)
                        (Uniform 0)
                        origin
                        { x = origin.x + half, y = origin.y }
                        { x = origin.x, y = origin.y + half }
                        { x = origin.x + half, y = origin.y + half },
                      pickSame half origin point (Uniform 0),
                      deeper
                | Split extra topLeft topRight bottomLeft bottomRight =>
                  let deeper :=
                    addCount
                      (pick half origin point topLeft topRight bottomLeft bottomRight)
                      below
                      corner
                      point
                      rect
                      within
                  rewrite hit,
                      whole,
                      pickBoth half origin point grow topLeft topRight bottomLeft bottomRight origin
                        { x = origin.x + half, y = origin.y }
                        { x = origin.x, y = origin.y + half }
                        { x = origin.x + half, y = origin.y + half },
                      deeper then
                    arithmetic

theorem splitCountTopLeft ∀ (extra: Nat) (topLeft topRight bottomLeft bottomRight: Quad) (below: Nat)
    (origin point: Point) (inQuarter: (square below origin).contains point):
    (Split extra topLeft topRight bottomLeft bottomRight).countAt (Succ below) origin point
      = extra + topLeft.countAt below origin point :=
  let (left, (right, (top, bottom))) := inQuarter
  match down: point.y < origin.y + Nat.pow 2 below, across: point.x < origin.x + Nat.pow 2 below with
    | True, True => byComputing

theorem splitCountTopRight ∀ (extra: Nat) (topLeft topRight bottomLeft bottomRight: Quad) (below: Nat)
    (origin point: Point) (inQuarter: (square below { x = origin.x + Nat.pow 2 below, y = origin.y }).contains point):
    (Split extra topLeft topRight bottomLeft bottomRight).countAt (Succ below) origin point
      = extra + topRight.countAt below { x = origin.x + Nat.pow 2 below, y = origin.y } point :=
  let (left, (right, (top, bottom))) := inQuarter
  match down: point.y < origin.y + Nat.pow 2 below, across: point.x < origin.x + Nat.pow 2 below with
    | True, False => byComputing
    | True, True => (arithmetic: Void).impossible

theorem splitCountBottomLeft ∀ (extra: Nat) (topLeft topRight bottomLeft bottomRight: Quad) (below: Nat)
    (origin point: Point) (inQuarter: (square below { x = origin.x, y = origin.y + Nat.pow 2 below }).contains point):
    (Split extra topLeft topRight bottomLeft bottomRight).countAt (Succ below) origin point
      = extra + bottomLeft.countAt below { x = origin.x, y = origin.y + Nat.pow 2 below } point :=
  let (left, (right, (top, bottom))) := inQuarter
  match down: point.y < origin.y + Nat.pow 2 below, across: point.x < origin.x + Nat.pow 2 below with
    | False, True => byComputing
    | True, _ => (arithmetic: Void).impossible

theorem splitCountBottomRight ∀ (extra: Nat) (topLeft topRight bottomLeft bottomRight: Quad) (below: Nat)
    (origin point: Point)
    (inQuarter: (square below { x = origin.x + Nat.pow 2 below, y = origin.y + Nat.pow 2 below }).contains point):
    (Split extra topLeft topRight bottomLeft bottomRight).countAt (Succ below) origin point
      = extra + bottomRight.countAt below { x = origin.x + Nat.pow 2 below, y = origin.y + Nat.pow 2 below } point :=
  let (left, (right, (top, bottom))) := inQuarter
  match down: point.y < origin.y + Nat.pow 2 below, across: point.x < origin.x + Nat.pow 2 below with
    | False, False => byComputing
    | False, True => (arithmetic: Void).impossible
    | True, _ => (arithmetic: Void).impossible

--| Whether a region of side `2 ^ level` is split only where it has
--| quarters: never at level 0, a single square inch.
def Quad.fits (quad: Quad) (level: Nat): Bool := match quad, level with
  | Uniform _, _ => True
  | Split _ topLeft topRight bottomLeft bottomRight, Succ below =>
    topLeft.fits below && topRight.fits below && bottomLeft.fits below && bottomRight.fits below
  | Split _ _ _ _ _, Zero => False

--| At level 0 the square is one square inch, so a claim that overlaps it
--| covers it.
theorem zeroCovers ∀ (origin: Point) (rect: Rect)
    (hit: rect.overlaps (square Zero origin) = True):
    rect.covers (square Zero origin) = True :=
  let (across, down) := hit
  (arithmetic, arithmetic, arithmetic, arithmetic)

theorem addFits ∀ (quad: Quad) (level: Nat) (origin: Point) (rect: Rect)
    (fits: quad.fits level = True):
    (quad.add level origin rect).fits level = True :=
  match hit: rect.overlaps (square level origin) with
    | False => rewrite addMissed quad level origin rect hit then fits
    | True =>
      match whole: rect.covers (square level origin) with
        | True =>
          match quad, level with
            | Uniform count, Zero => rewrite hit, whole
            | Uniform count, Succ below => rewrite hit, whole
            | Split extra topLeft topRight bottomLeft bottomRight, Succ below => rewrite hit, whole then fits
        | False =>
          match level with
            | Zero =>
              let covers := zeroCovers origin rect hit
              (Bool.falseNotTrue (rewrite whole at covers then covers)).impossible
            | Succ below =>
              let half := Nat.pow 2 below
              let topRight: Point := { x = origin.x + half, y = origin.y }
              let bottomLeft: Point := { x = origin.x, y = origin.y + half }
              let bottomRight: Point := { x = origin.x + half, y = origin.y + half }
              match quad with
                | Uniform count =>
                  rewrite hit, whole then
                    Both
                      (addFits (Uniform 0) below origin rect byComputing)
                      (Both
                        (addFits (Uniform 0) below topRight rect byComputing)
                        (Both
                          (addFits (Uniform 0) below bottomLeft rect byComputing)
                          (addFits (Uniform 0) below bottomRight rect byComputing)))
                | Split extra a b c d =>
                  let (fitsA, (fitsB, (fitsC, fitsD))) := fits
                  rewrite hit, whole then
                    Both
                      (addFits a below origin rect fitsA)
                      (Both
                        (addFits b below topRight rect fitsB)
                        (Both (addFits c below bottomLeft rect fitsC) (addFits d below bottomRight rect fitsD)))

--| Adding claims one by one to a region adds, at each square inch, how
--| many of them contain it.
theorem addAllCount ∀ (claims: List Claim) (start: Quad) (level: Nat)
    (origin point: Point) (inside: (square level origin).contains point):
    (claims.foldLeft start (quad claim => quad.add level origin claim.rect)).countAt level origin point
      = start.countAt level origin point + coveredBy claims point :=
  match claims with
    | [] => byComputing
    | [claim, ..rest] =>
      let later := addAllCount rest (start.add level origin claim.rect) level origin point inside
      rewrite later,
          addCount start level origin point claim.rect inside,
          List.countCons rest claim (.rect.contains point) then
        arithmetic

theorem addAllFits ∀ (claims: List Claim) (start: Quad) (level: Nat) (origin: Point)
    (fits: start.fits level = True):
    (claims.foldLeft start (quad claim => quad.add level origin claim.rect)).fits level = True :=
  match claims with
    | [] => fits
    | [claim, ..rest] =>
      addAllFits rest (start.add level origin claim.rect) level origin (addFits start level origin claim.rect fits)

--| The quadtree's square reaches past every claim.
theorem treeReaches ∀ (claims: List Claim) (claim: Claim)
    (member: claim ∈ claims):
    claim.rect.right ≤ Nat.pow 2 (Quadtree.of claims).level
      ∧ claim.rect.bottom ≤ Nat.pow 2 (Quadtree.of claims).level :=
  let reach: Claim → Nat := each => Nat.max each.rect.right each.rect.bottom
  let extent := (claims.map reach).foldLeft 0 Nat.max
  let atMost := List.leFoldMax (claims.map reach) (reach claim) 0 (List.memMap claims claim member reach)
  let reaches := Nat.lePowCeilLog2 extent
  (arithmetic, arithmetic)

theorem quadPointsLength ∀ (level: Nat) (origin: Point): (quadPoints level origin).length = Nat.pow 4 level :=
  match level with
    | Zero => byComputing
    | Succ below =>
      let half := Nat.pow 2 below
      let topRight: Point := { x = origin.x + half, y = origin.y }
      let bottomLeft: Point := { x = origin.x, y = origin.y + half }
      let bottomRight: Point := { x = origin.x + half, y = origin.y + half }
      let four: Nat.pow 4 (Succ below) = Nat.pow 4 below * 4 := byComputing
      rewrite List.lengthAppend (quadPoints below origin) _,
          List.lengthAppend (quadPoints below topRight) _,
          List.lengthAppend (quadPoints below bottomLeft) (quadPoints below bottomRight),
          quadPointsLength below origin,
          quadPointsLength below topRight,
          quadPointsLength below bottomLeft,
          quadPointsLength below bottomRight then
        arithmetic [four]

--| A square inch of a square is in one of its quarters.
theorem whichQuarter ∀ (below: Nat) (origin point: Point) (inside: (square (Succ below) origin).contains point):
    (square below origin).contains point
      ∨ (square below { x = origin.x + Nat.pow 2 below, y = origin.y }).contains point
      ∨ (square below { x = origin.x, y = origin.y + Nat.pow 2 below }).contains point
      ∨ (square below { x = origin.x + Nat.pow 2 below, y = origin.y + Nat.pow 2 below }).contains point :=
  let (left, (right, (top, bottom))) := inside
  let twice := powTwoSucc below
  match down: point.y < origin.y + Nat.pow 2 below, across: point.x < origin.x + Nat.pow 2 below with
    | True, True => Inl ((arithmetic [across], arithmetic [across], arithmetic [down], arithmetic [down]))
    | True, False => Inr (Inl ((arithmetic [across], arithmetic [across], arithmetic [down], arithmetic [down])))
    | False, True => Inr (Inr (Inl ((arithmetic [across], arithmetic [across], arithmetic [down], arithmetic [down]))))
    | False, False => Inr (Inr (Inr ((arithmetic [across], arithmetic [across], arithmetic [down], arithmetic [down]))))

--| A quarter's square inches are the square's.
theorem quarterWithin ∀ (below: Nat) (origin corner point: Point)
    (fromLeft: origin.x ≤ corner.x)
    (toRight: corner.x + Nat.pow 2 below ≤ origin.x + Nat.pow 2 (Succ below))
    (fromTop: origin.y ≤ corner.y)
    (toBottom: corner.y + Nat.pow 2 below ≤ origin.y + Nat.pow 2 (Succ below))
    (inQuarter: (square below corner).contains point):
    (square (Succ below) origin).contains point :=
  let (left, (right, (top, bottom))) := inQuarter
  (arithmetic, arithmetic, arithmetic, arithmetic)

--| `countAtLeast` counts the square inches of the region whose count, with
--| `above` added, is at least `atLeast`.
--|
--| Proof idea: a `Uniform` region's inches all have the same count, and
--| there are `4 ^ level` of them; a `Split` region's count is its
--| quarters' counts, by induction, since `quadPoints` lists the quarters'
--| inches one quarter after another and each inch's count in the region is
--| the extra plus its count in its quarter.
theorem countAtLeastCount ∀ (quad: Quad) (level above atLeast: Nat) (origin: Point)
    (fits: quad.fits level = True):
    quad.countAtLeast level above atLeast
      = (quadPoints level origin).count (point => above + quad.countAt level origin point ≥ atLeast) :=
  match quad, level with
    | Uniform count, level =>
      let constant :=
        List.countCongMem
          (quadPoints level origin)
          (point => above + (Uniform count).countAt level origin point ≥ atLeast)
          (_ => above + count ≥ atLeast)
          (point _ => rewrite uniformCount count level origin point)
      rewrite constant then
        match enough: above + count ≥ atLeast with
          | True => rewrite List.countAll (quadPoints level origin), quadPointsLength level origin
          | False => rewrite List.countFalse (quadPoints level origin)
    | Split extra topLeft topRight bottomLeft bottomRight, Succ below =>
      let (fitsA, (fitsB, (fitsC, fitsD))) := fits
      let half := Nat.pow 2 below
      let topRightCorner: Point := { x = origin.x + half, y = origin.y }
      let bottomLeftCorner: Point := { x = origin.x, y = origin.y + half }
      let bottomRightCorner: Point := { x = origin.x + half, y = origin.y + half }
      let split := Split extra topLeft topRight bottomLeft bottomRight
      let enough: Point → Bool := point => above + split.countAt (Succ below) origin point ≥ atLeast
      let pieceA: (quadPoints below origin).count enough = topLeft.countAtLeast below (above + extra) atLeast :=
        rewrite countAtLeastCount topLeft below (above + extra) atLeast origin fitsA then
          List.countCongMem _ _ _ (point member =>
            rewrite splitCountTopLeft extra topLeft topRight bottomLeft bottomRight below origin point
                  (quadPointsInside below origin point member),
                Nat.addAssoc above extra (topLeft.countAt below origin point))
      let pieceB: (quadPoints below topRightCorner).count enough
        = topRight.countAtLeast below (above + extra) atLeast :=
        rewrite countAtLeastCount topRight below (above + extra) atLeast topRightCorner fitsB then
          List.countCongMem _ _ _ (point member =>
            rewrite splitCountTopRight extra topLeft topRight bottomLeft bottomRight below origin point
                  (quadPointsInside below topRightCorner point member),
                Nat.addAssoc above extra (topRight.countAt below topRightCorner point))
      let pieceC: (quadPoints below bottomLeftCorner).count enough
        = bottomLeft.countAtLeast below (above + extra) atLeast :=
        rewrite countAtLeastCount bottomLeft below (above + extra) atLeast bottomLeftCorner fitsC then
          List.countCongMem _ _ _ (point member =>
            rewrite splitCountBottomLeft extra topLeft topRight bottomLeft bottomRight below origin point
                  (quadPointsInside below bottomLeftCorner point member),
                Nat.addAssoc above extra (bottomLeft.countAt below bottomLeftCorner point))
      let pieceD: (quadPoints below bottomRightCorner).count enough
        = bottomRight.countAtLeast below (above + extra) atLeast :=
        rewrite countAtLeastCount bottomRight below (above + extra) atLeast bottomRightCorner fitsD then
          List.countCongMem _ _ _ (point member =>
            rewrite splitCountBottomRight extra topLeft topRight bottomLeft bottomRight below origin point
                  (quadPointsInside below bottomRightCorner point member),
                Nat.addAssoc above extra (bottomRight.countAt below bottomRightCorner point))
      rewrite List.countAppend (quadPoints below origin) _ enough,
          List.countAppend (quadPoints below topRightCorner) _ enough,
          List.countAppend (quadPoints below bottomLeftCorner) (quadPoints below bottomRightCorner) enough,
          pieceA,
          pieceB,
          pieceC,
          pieceD then
        arithmetic

--| `mostWithin` is at least the count, with `above` added, of any square
--| inch of the rectangle in the region.
theorem mostAbove ∀ (quad: Quad) (level: Nat) (origin: Point) (rect: Rect) (above: Nat)
    (point: Point) (inside: (square level origin).contains point)
    (inRect: rect.contains point = True):
    above + quad.countAt level origin point ≤ quad.mostWithin level origin rect above :=
  let hit: rect.overlaps (square level origin) = True :=
    (overlapsShares rect (square level origin)).backward (point, inRect, inside)
  match quad, level with
    | Uniform count, level => rewrite hit, uniformCount count level origin point then arithmetic
    | Split extra topLeft topRight bottomLeft bottomRight, Zero => rewrite hit then arithmetic
    | Split extra topLeft topRight bottomLeft bottomRight, Succ below =>
      let half := Nat.pow 2 below
      let topRightCorner: Point := { x = origin.x + half, y = origin.y }
      let bottomLeftCorner: Point := { x = origin.x, y = origin.y + half }
      let bottomRightCorner: Point := { x = origin.x + half, y = origin.y + half }
      let most := (Split extra topLeft topRight bottomLeft bottomRight).mostWithin (Succ below) origin rect above
      let deeperA := topLeft.mostWithin below origin rect (above + extra)
      let deeperB := topRight.mostWithin below topRightCorner rect (above + extra)
      let deeperC := bottomLeft.mostWithin below bottomLeftCorner rect (above + extra)
      let deeperD := bottomRight.mostWithin below bottomRightCorner rect (above + extra)
      let opened: most = Nat.max (Nat.max deeperA deeperB) (Nat.max deeperC deeperD) := rewrite hit
      match whichQuarter below origin point inside with
        | Inl inQuarter =>
          let deeper := mostAbove topLeft below origin rect (above + extra) point inQuarter inRect
          rewrite splitCountTopLeft extra topLeft topRight bottomLeft bottomRight below origin point inQuarter,
              opened then
            arithmetic
        | Inr (Inl inQuarter) =>
          let deeper := mostAbove topRight below topRightCorner rect (above + extra) point inQuarter inRect
          rewrite splitCountTopRight extra topLeft topRight bottomLeft bottomRight below origin point inQuarter,
              opened then
            arithmetic
        | Inr (Inr (Inl inQuarter)) =>
          let deeper := mostAbove bottomLeft below bottomLeftCorner rect (above + extra) point inQuarter inRect
          rewrite splitCountBottomLeft extra topLeft topRight bottomLeft bottomRight below origin point inQuarter,
              opened then
            arithmetic
        | Inr (Inr (Inr inQuarter)) =>
          let deeper := mostAbove bottomRight below bottomRightCorner rect (above + extra) point inQuarter inRect
          rewrite splitCountBottomRight extra topLeft topRight bottomLeft bottomRight below origin point inQuarter,
              opened then
            arithmetic

--| `mostWithin` is at most any bound on the counts, with `above` added, of
--| the rectangle's square inches in the region.
--|
--| Proof idea: a rectangle that misses the region gives 0; otherwise it
--| shares an inch with it (`overlapsShares`), whose count is a `Uniform`
--| region's or a single inch's answer, and a `Split` region's answer is
--| the largest of its quarters', each bounded by induction.
theorem mostBelow ∀ (quad: Quad) (level: Nat) (origin: Point) (rect: Rect) (above bound: Nat)
    (bounded: ∀ (point: Point) => (square level origin).contains point
      → rect.contains point = True
      → above + quad.countAt level origin point ≤ bound):
    quad.mostWithin level origin rect above ≤ bound :=
  match hit: rect.overlaps (square level origin) with
    | False =>
      match quad, level with
        | Uniform count, level => rewrite hit then arithmetic
        | Split extra topLeft topRight bottomLeft bottomRight, Zero => rewrite hit then arithmetic
        | Split extra topLeft topRight bottomLeft bottomRight, Succ below => rewrite hit then arithmetic
    | True =>
      let (shared, sharedInRect, sharedInside) := (overlapsShares rect (square level origin)).forward hit
      let here := bounded shared sharedInside sharedInRect
      match quad, level with
        | Uniform count, level =>
          let counted := uniformCount count level origin shared
          rewrite hit then arithmetic [here, counted]
        | Split extra topLeft topRight bottomLeft bottomRight, Zero => rewrite hit then arithmetic [here]
        | Split extra topLeft topRight bottomLeft bottomRight, Succ below =>
          let half := Nat.pow 2 below
          let twice := powTwoSucc below
          let topRightCorner: Point := { x = origin.x + half, y = origin.y }
          let bottomLeftCorner: Point := { x = origin.x, y = origin.y + half }
          let bottomRightCorner: Point := { x = origin.x + half, y = origin.y + half }
          let deeperA := mostBelow topLeft below origin rect (above + extra) bound (point inQuarter inRect =>
            let counted := splitCountTopLeft extra topLeft topRight bottomLeft bottomRight below origin point inQuarter
            let whole :=
              bounded point
                (quarterWithin below origin origin point (arithmetic) (arithmetic) (arithmetic) (arithmetic) inQuarter)
                inRect
            arithmetic [counted, whole])
          let deeperB := mostBelow topRight below topRightCorner rect (above + extra) bound (point inQuarter inRect =>
            let counted := splitCountTopRight extra topLeft topRight bottomLeft bottomRight below origin point inQuarter
            let whole :=
              bounded point
                (quarterWithin below origin topRightCorner point
                  (arithmetic)
                  (arithmetic)
                  (arithmetic)
                  (arithmetic)
                  inQuarter)
                inRect
            arithmetic [counted, whole])
          let deeperC :=
            mostBelow bottomLeft below bottomLeftCorner rect (above + extra) bound (point inQuarter inRect =>
              let counted :=
                splitCountBottomLeft extra topLeft topRight bottomLeft bottomRight below origin point inQuarter
              let whole :=
                bounded point
                  (quarterWithin below origin bottomLeftCorner point
                    (arithmetic)
                    (arithmetic)
                    (arithmetic)
                    (arithmetic)
                    inQuarter)
                  inRect
              arithmetic [counted, whole])
          let deeperD :=
            mostBelow bottomRight below bottomRightCorner rect (above + extra) bound (point inQuarter inRect =>
              let counted :=
                splitCountBottomRight extra topLeft topRight bottomLeft bottomRight below origin point inQuarter
              let whole :=
                bounded point
                  (quarterWithin below origin bottomRightCorner point
                    (arithmetic)
                    (arithmetic)
                    (arithmetic)
                    (arithmetic)
                    inQuarter)
                  inRect
              arithmetic [counted, whole])
          rewrite hit then arithmetic

--| The quadtree's count at a square inch of its square is how many claims
--| cover it.
theorem rootCount ∀ (claims: List Claim)
    (point: Point) (inside: (square (Quadtree.of claims).level Quadtree.origin).contains point):
    (Quadtree.of claims).root.countAt (Quadtree.of claims).level Quadtree.origin point = coveredBy claims point :=
  let level := (Quadtree.of claims).level
  rewrite addAllCount claims (Uniform 0) level Quadtree.origin point inside,
      uniformCount 0 level Quadtree.origin point then
    arithmetic

theorem rootFits ∀ (claims: List Claim): (Quadtree.of claims).root.fits (Quadtree.of claims).level = True :=
  addAllFits claims (Uniform 0) (Quadtree.of claims).level Quadtree.origin byComputing

--| Every square inch of a claim is in the quadtree's square.
theorem claimInside ∀ (claims: List Claim) (claim: Claim)
    (member: claim ∈ claims) (point: Point)
    (inClaim: claim.rect.contains point = True):
    (square (Quadtree.of claims).level Quadtree.origin).contains point :=
  let (wide, tall) := treeReaches claims claim member
  let (left, (right, (top, bottom))) := inClaim
  (arithmetic, arithmetic, arithmetic, arithmetic)

--| Part 1 is correct for the quadtree: it counts the square inches within
--| two or more claims, listed as the quadtree's square lists them.
theorem part1QuadtreeCorrect ∀ (claims: List Claim):
    ∃ (inches: List Point) => Overlapping claims inches ∧ solvePart1Quadtree claims = inches.length :=
  let tree := Quadtree.of claims
  let all := quadPoints tree.level Quadtree.origin
  let twice: Point → Bool := point => coveredBy claims point ≥ 2
  let inches := all.filter twice
  let members: ∀ (point: Point) => point ∈ inches ↔ coveredBy claims point ≥ 2 := point =>
    {
      forward = member =>
        let (_, passes) := List.memFilter all twice member
        passes,
      backward = many =>
        let inside: (square tree.level Quadtree.origin).contains point :=
          match within: (square tree.level Quadtree.origin).contains point with
            | True => byComputing
            | False =>
              let nobody: coveredBy claims point = 0 := List.countNone claims (.rect.contains point) (claim member =>
                match inClaim: claim.rect.contains point with
                  | False => byComputing
                  | True =>
                    let reached := claimInside claims claim member point inClaim
                    (Bool.falseNotTrue (rewrite within at reached then reached)).impossible)
              (arithmetic [many, nobody]: Void).impossible
        List.memFilterIntro all twice (quadPointsCover tree.level Quadtree.origin point inside) many
    }
  (
    inches,
    (List.distinctFilter all twice (quadPointsDistinct tree.level Quadtree.origin), members),
    calc solvePart1Quadtree claims
      _ = all.count (point => 0 + tree.root.countAt tree.level Quadtree.origin point ≥ 2) :=
        countAtLeastCount tree.root tree.level 0 2 Quadtree.origin (rootFits claims)
      _ = all.count twice := List.countCongMem all _ _ (point member =>
        rewrite rootCount claims point (quadPointsInside tree.level Quadtree.origin point member))
      _ = inches.length := (List.lengthFilter all twice).flipped
  )

--| Part 2 is sound for the quadtree: the claim found has no square inch
--| counted more than once (`mostAbove`), so no claim at another place
--| contains any of them (`List.countTwoPlaces` would count it twice).
theorem part2QuadtreeSound ∀ (claims: List Claim) (id: Nat)
    (found: solvePart2Quadtree claims = Some id):
    ∃ (place: Nat) (claim: Claim) => Intact claims place claim ∧ claim.id = id :=
  let tree := Quadtree.of claims
  let alone: Claim → Bool := claim => tree.root.mostWithin tree.level Quadtree.origin claim.rect 0 ≤ 1
  match c: claims.find alone with
    | Some claim =>
      let (passes, member) := List.findSome claims alone claim c
      let (place, atPlace) := List.getOfMem claims claim member
      let apart: Intact claims place claim := (
        atPlace,
        other otherClaim point different atOther inClaim inOther =>
          let inside := claimInside claims claim member point inClaim
          let most := mostAbove tree.root tree.level Quadtree.origin claim.rect 0 point inside inClaim
          let counted := rootCount claims point inside
          let twice: 2 ≤ coveredBy claims point :=
            List.countTwoPlaces claims
              (.rect.contains point)
              place
              other
              claim
              otherClaim
              (same => different same.flipped)
              atPlace
              atOther
              inClaim
              inOther
          (arithmetic [passes, most, counted, twice]: Void)
      )
      (place, claim, apart, Option.someInjective found)

--| Part 2 is complete for the quadtree: an intact claim's square inches
--| are each covered once, by it alone (`List.otherPlace`), so `mostWithin`
--| gives at most 1 for it (`mostBelow`), and `find` would have found it.
theorem part2QuadtreeComplete ∀ (claims: List Claim)
    (none: solvePart2Quadtree claims = None)
    (place: Nat) (claim: Claim):
    ¬Intact claims place claim :=
  (atPlace, apart) =>
    let tree := Quadtree.of claims
    let alone: Claim → Bool := candidate => tree.root.mostWithin tree.level Quadtree.origin candidate.rect 0 ≤ 1
    let member := List.memOfGet claims place claim atPlace
    let atMostOnce: tree.root.mostWithin tree.level Quadtree.origin claim.rect 0 ≤ 1 :=
      mostBelow tree.root tree.level Quadtree.origin claim.rect 0 1 (point inside inClaim =>
        let notTwice: ¬(2 ≤ coveredBy claims point) := twice =>
          let (other, otherClaim, different, atOther, inOther) :=
            List.otherPlace claims (.rect.contains point) place claim atPlace inClaim twice
          apart other otherClaim point different atOther inClaim inOther
        rewrite rootCount claims point inside then arithmetic)
    match c: claims.find alone with | None => List.findNoneNotMem claims alone claim atMostOnce member c
