--| The array version is correct: `solvePart1Array` counts the square inches
--| within two or more claims (`part1ArrayCorrect`), and `solvePart2Array`
--| finds an intact claim exactly when there is one (`part2ArraySound`,
--| `part2ArrayComplete`).

namespace Aoc.Year2018.Day03.Proofs
import Aoc.Common (Point)
import Aoc.Year2018.Day03 (..)
import Aoc.Year2018.Day03.Spec (..)
import Std (Array, Bool, DecEq, Eq, List, Nat, Option)

--| Where the fabric keeps the count for `point`: row by row, `width` to a row.
def cell (width: Nat) (point: Point): Nat := point.y * width + point.x

--| One step of `Fabric.of`'s fold: one more claim covers `point`.
def bump (width: Nat) (counts: Array Nat) (point: Point): Array Nat :=
  counts.modify (point.y * width + point.x) (count => count + 1)

--| Adding 1 at `j` adds 1 to the count at `i` when they're the same place.
theorem getOrBump ∀ (counts: Array Nat) (j i: Nat)
    (inside: i < counts.size):
    (counts.modify j (count => count + 1)).getOr i 0 = counts.getOr i 0 + Bool.toNat (j == i) :=
  match found: counts.get j with
    | Some x =>
      match same: j == i with
        | True =>
          let e: j = i := arithmetic [same]
          let before: counts.getOr j 0 = x := List.getOrOfGet counts.toList j 0 x found
          rewrite <- e, Array.getOrSet counts j (x + 1) 0 (arithmetic [inside, e]), before then arithmetic
        | False => rewrite Array.getOrSetOther counts j (x + 1) i 0 (e => arithmetic [same, e]) then arithmetic
    | None =>
      match same: j == i with
        | False => arithmetic
        | True =>
          let e: j = i := arithmetic [same]
          let there := Array.getLtGet counts i inside
          rewrite e, there at found then (Option.someNotNone _ found).impossible

theorem sizeBumps ∀ (width: Nat) (points: List Point) (counts: Array Nat):
    (points.foldLeft counts (bump width)).size = counts.size :=
  match points with
    | [] => byComputing
    | [point, ..rest] =>
      rewrite sizeBumps width rest (bump width counts point) then
        Array.sizeModify counts (cell width point) (count => count + 1)

--| After the fold, each place holds its starting count plus the number of
--| points whose place it is.
theorem getOrBumps ∀ (width: Nat) (points: List Point) (counts: Array Nat) (i: Nat)
    (inside: i < counts.size):
    (points.foldLeft counts (bump width)).getOr i 0
      = counts.getOr i 0 + points.count (point => cell width point == i) :=
  match points with
    | [] => arithmetic
    | [point, ..rest] =>
      let stillInside: i < (bump width counts point).size :=
        rewrite Array.sizeModify counts (cell width point) (count => count + 1) then inside
      rewrite getOrBumps width rest (bump width counts point) i stillInside,
          getOrBump counts (cell width point) i inside,
          List.countCons rest point (inch => cell width inch == i) then
        arithmetic

--| An inch within `width` columns and `height` rows has its place in the
--| fabric's array.
theorem cellInside ∀ (width height: Nat) (point: Point)
    (across: point.x < width)
    (down: point.y < height):
    point.y * width + point.x < width * height :=
  let k := height - Succ point.y
  let tall: height = Succ point.y + k := arithmetic [down]
  let expand: width * (Succ point.y + k) = point.y * width + width + k * width := algebra
  rewrite tall then arithmetic [expand, across]

--| Inches within `width` columns have different places in the array.
theorem cellInjective ∀ (width: Nat) (p q: Point)
    (pAcross: p.x < width)
    (qAcross: q.x < width)
    (same: p.y * width + p.x = q.y * width + q.x):
    p = q :=
  let rows: p.y = q.y := calc p.y
    _ = (p.y * width + p.x) / width := (Nat.mulAddDivSmall p.y width p.x pAcross).flipped
    _ = (q.y * width + q.x) / width := Eq.cong (n => n / width) same
    _ = q.y := Nat.mulAddDivSmall q.y width q.x qAcross
  let columns: p.x = q.x := rewrite rows at same then arithmetic [same]
  match p, q with | { x = px, y = py }, { x = qx, y = qy } => rewrite rows, columns

def fabricWidth (claims: List Claim): Nat := claims.map .rect.right |> .foldLeft 0 Nat.max

def fabricHeight (claims: List Claim): Nat := claims.map .rect.bottom |> .foldLeft 0 Nat.max

--| A claim covers an inch that at least one claim covers.
theorem coveredSomewhere ∀ (claims: List Claim) (point: Point)
    (some: 0 < coveredBy claims point):
    ∃ (claim: Claim) => claim ∈ claims ∧ claim.rect.contains point :=
  match f: claims.find (.rect.contains point) with
    | Some claim =>
      let (passes, member) := List.findSome claims (.rect.contains point) claim f
      (claim, member, passes)
    | None =>
      let none := List.countNone claims (.rect.contains point) (claim member =>
        match e: claim.rect.contains point with
          | False => byComputing
          | True => (List.findNoneNotMem claims (.rect.contains point) claim e member f).impossible)
      (arithmetic [some, none]: Void).impossible

--| Every inch some claim covers is within the fabric.
theorem coveredInside ∀ (claims: List Claim) (point: Point)
    (some: 0 < coveredBy claims point):
    point.x < fabricWidth claims ∧ point.y < fabricHeight claims :=
  let (claim, member, inClaim) := coveredSomewhere claims point some
  let (_, (right, (_, bottom))) := inClaim
  let wide := List.leFoldMax (claims.map .rect.right) claim.rect.right 0 (List.memMap claims claim member .rect.right)
  let tall :=
    List.leFoldMax (claims.map .rect.bottom) claim.rect.bottom 0 (List.memMap claims claim member .rect.bottom)
  (arithmetic [right, wide], arithmetic [bottom, tall])

--| Within the fabric, the array holds how many claims cover each inch.
--|
--| The fold adds 1 at each listed inch's place; inches of claims are all
--| within the fabric, where different inches have different places
--| (`cellInjective`), so the count at `point`'s place is how often `point`
--| is listed, which is the number of claims containing it.
theorem fabricAt ∀ (claims: List Claim) (point: Point)
    (across: point.x < fabricWidth claims)
    (down: point.y < fabricHeight claims):
    (Fabric.of claims).at point = coveredBy claims point :=
  let width := fabricWidth claims
  let height := fabricHeight claims
  let points := claims.flatMap .rect.points
  let blank: Array Nat := Array.replicate (width * height) 0
  let place := point.y * width + point.x
  let inside: place < blank.size :=
    rewrite Array.sizeReplicate (width * height) 0 then cellInside width height point across down
  let sameCell: ∀ (other: Point) (member: other ∈ points) => (cell width other == place) = (other == point) :=
    other member =>
      let (claim, inClaims, inPoints) := (List.memFlatMap .rect.points other claims).forward member
      let inClaim := (memPoints claim.rect other).forward inPoints
      let (otherAcross, _) :=
        coveredInside claims other (List.countPositive claims (.rect.contains other) claim inClaims inClaim)
      Bool.eqOf _ _
        (same => rewrite cellInjective width other point otherAcross across (DecEq.sound same) then DecEq.refl point)
        (same => rewrite DecEq.sound same then DecEq.refl place)
  calc (Fabric.of claims).at point
    _ = (points.foldLeft blank (bump width)).getOr place 0 := byComputing
    _ = blank.getOr place 0 + points.count (other => cell width other == place) :=
      getOrBumps width points blank place inside
    _ = points.count (== point) :=
      rewrite Array.getOrReplicate (width * height) 0 place, List.countCongMem points _ _ sameCell then arithmetic
    _ = claims.sumBy (.rect.points.count (== point)) := List.countFlatMap .rect.points (== point) claims
    _ = claims.sumBy (claim => Bool.toNat (claim.rect.contains point)) :=
      List.sumByCong claims _ _ (claim => countInPoints claim.rect point)
    _ = coveredBy claims point := (List.countSumBy claims (.rect.contains point)).flipped

--| Part 2 is sound, as for the map version (`part2Sound`): the claim found
--| has a count of 1 at every inch it contains, and the array's count is the
--| number of claims covering the inch (`fabricAt`).
theorem part2ArraySound ∀ (claims: List Claim) (id: Nat)
    (found: solvePart2Array claims = Some id):
    ∃ (place: Nat) (claim: Claim) => Intact claims place claim ∧ claim.id = id :=
  let fabric := Fabric.of claims
  let intact: Claim → Bool := .rect.points.all (point => fabric.at point == 1)
  match c: claims.find intact with
    | Some claim =>
      let (passes, member) := List.findSome claims intact claim c
      let (place, atPlace) := List.getOfMem claims claim member
      let apart: Intact claims place claim := (
        atPlace,
        other otherClaim point different atOther inClaim inOther =>
          let once :=
            (List.allReads claim.rect.points (inch => fabric.at inch == 1)).forward passes point
              ((memPoints claim.rect point).backward inClaim)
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
          let (across, down) := coveredInside claims point (arithmetic [twice])
          rewrite fabricAt claims point across down at once then (arithmetic: Void)
      )
      (place, claim, apart, Option.someInjective found)

--| Part 2 is complete, as for the map version (`part2Complete`): an intact
--| claim has a count of 1 at every inch it contains, so `find` would have
--| found it.
theorem part2ArrayComplete ∀ (claims: List Claim)
    (none: solvePart2Array claims = None)
    (place: Nat) (claim: Claim):
    ¬Intact claims place claim :=
  (atPlace, apart) =>
    let fabric := Fabric.of claims
    let intact: Claim → Bool := .rect.points.all (point => fabric.at point == 1)
    let member := List.memOfGet claims place claim atPlace
    let passes: intact claim :=
      (List.allReads claim.rect.points (point => fabric.at point == 1)).backward (point inPoints =>
        let inClaim := (memPoints claim.rect point).forward inPoints
        let once: 0 < coveredBy claims point := List.countPositive claims (.rect.contains point) claim member inClaim
        let notTwice: ¬(2 ≤ coveredBy claims point) := twice =>
          let (other, otherClaim, different, atOther, inOther) :=
            List.otherPlace claims (.rect.contains point) place claim atPlace inClaim twice
          apart other otherClaim point different atOther inClaim inOther
        let (across, down) := coveredInside claims point once
        rewrite fabricAt claims point across down then arithmetic)
    match c: claims.find intact with | None => List.findNoneNotMem claims intact claim passes member c

--| The inch whose count the array keeps at index `i`.
def inchAt (width i: Nat): Point := { x = i % width, y = i / width }

theorem mulSplit ∀ (q h k w: Nat) (e: q = h + k): q * w = h * w + k * w := rewrite e then algebra

--| An index within an array of `width * height` places is an inch within
--| `width` columns and `height` rows.
theorem inchAtInside ∀ (width height i: Nat) (below: i < width * height): i / width < height ∧ i % width < width :=
  match width with
    | Succ more =>
      let columns := Nat.modLess i (Succ more) (arithmetic)
      let split := Nat.divModEq i (Succ more)
      let rows: i / Succ more < height := match c: i / Succ more < height with
        | True => arithmetic [c]
        | False =>
          let k := i / Succ more - height
          let e: i / Succ more = height + k := arithmetic [c]
          let expand: i / Succ more * Succ more = height * Succ more + k * Succ more :=
            mulSplit (i / Succ more) height k (Succ more) e
          let turned: Succ more * height = height * Succ more := Nat.mulComm (Succ more) height
          (arithmetic [split, expand, turned, below]: Void).impossible
      (rows, columns)

--| Part 1 is correct: the array's cells with a count above 1 are, index by
--| index, the inches within the fabric covered by two or more claims, and no
--| inch outside the fabric is covered at all.
--|
--| Index `i` of the `width * height` cells holds the count of the inch
--| `inchAt width i` (`fabricAt`), so counting the cells above 1 counts those
--| inches. Listed as `inches`, they are distinct since `inchAt` is
--| injective (`i` is `i / width * width + i % width`), and every inch covered
--| twice is among them: it lies in a claim, so within the fabric, so it is
--| `inchAt` of its own place (`cellInside`).
theorem part1ArrayCorrect ∀ (claims: List Claim):
    ∃ (inches: List Point) => Overlapping claims inches ∧ solvePart1Array claims = inches.length :=
  let width := fabricWidth claims
  let height := fabricHeight claims
  let cells := width * height
  let counts := (Fabric.of claims).counts
  let twice: Point → Bool := point => coveredBy claims point > 1
  let big: Nat → Bool := covering => covering > 1
  let inches := ((0 ..< cells).map (inchAt width)).filter twice
  let size: counts.toList.length = cells := calc counts.toList.length
    _ = (Array.replicate cells 0).size := sizeBumps width (claims.flatMap .rect.points) (Array.replicate cells 0)
    _ = cells := Array.sizeReplicate cells 0
  let atIndex: ∀ (i: Nat) => 0 ≤ i
    → i < cells
    → Bool.toNat (big (counts.toList.getOr i 0)) = Bool.toNat (twice (inchAt width i)) :=
    i _ below =>
      let (rows, columns) := inchAtInside width height i below
      let same: counts.toList.getOr i 0 = coveredBy claims (inchAt width i) := calc counts.toList.getOr i 0
        _ = counts.getOr (i / width * width + i % width) 0 := Eq.cong (j => counts.getOr j 0) (Nat.divModEq i width)
        _ = (Fabric.of claims).at (inchAt width i) := byComputing
        _ = coveredBy claims (inchAt width i) := fabricAt claims (inchAt width i) columns rows
      rewrite same
  let distinctInches: List.Distinct inches :=
    List.distinctFilter
      ((0 ..< cells).map (inchAt width))
      twice
      (List.distinctMap (0 ..< cells) (List.distinctRange 0 cells) (inchAt width) (a b same =>
        let rows: a / width = b / width := Eq.cong Point.y same
        let columns: a % width = b % width := Eq.cong Point.x same
        calc a
          _ = a / width * width + a % width := Nat.divModEq a width
          _ = b / width * width + b % width :=
            Eq.trans
              (Eq.cong (row => row * width + a % width) rows)
              (Eq.cong (column => b / width * width + column) columns)
          _ = b := (Nat.divModEq b width).flipped))
  let members: ∀ (point: Point) => point ∈ inches ↔ coveredBy claims point ≥ 2 := point =>
    {
      forward = member =>
        let (_, passes) := List.memFilter ((0 ..< cells).map (inchAt width)) twice member
        arithmetic [passes],
      backward = many =>
        let (across, down) := coveredInside claims point (arithmetic [many])
        let place := point.y * width + point.x
        let inside := cellInside width height point across down
        let found: inchAt width place = point :=
          let columns: place % width = point.x := Nat.modUnique place width point.y point.x across byComputing
          let rows: place / width = point.y := Nat.mulAddDivSmall point.y width point.x across
          match point with | { x, y } => rewrite columns, rows
        let listed: point ∈ (0 ..< cells).map (inchAt width) :=
          rewrite <- found then
            List.memMap (0 ..< cells) place (List.memRangeOf place 0 cells (arithmetic [inside])) (inchAt width)
        List.memFilterIntro ((0 ..< cells).map (inchAt width)) twice listed (arithmetic [many])
    }
  (
    inches,
    (distinctInches, members),
    calc solvePart1Array claims
      _ = counts.toList.count big := byComputing
      _ = counts.toList.sumBy (covering => Bool.toNat (big covering)) := List.countSumBy counts.toList big
      _ = (0 ..< counts.toList.length).sumBy (i => Bool.toNat (big (counts.toList.getOr i 0))) :=
        List.sumByGetOr counts.toList 0 (covering => Bool.toNat (big covering))
      _ = (0 ..< cells).sumBy (i => Bool.toNat (big (counts.toList.getOr i 0))) := rewrite size
      _ = (0 ..< cells).sumBy (i => Bool.toNat (twice (inchAt width i))) := List.sumByCongRange _ _ 0 cells atIndex
      _ = (0 ..< cells).count (i => twice (inchAt width i)) :=
        (List.countSumBy (0 ..< cells) (i => twice (inchAt width i))).flipped
      _ = ((0 ..< cells).map (inchAt width)).count twice := (List.countMap (0 ..< cells) twice (inchAt width)).flipped
      _ = inches.length := (List.lengthFilter ((0 ..< cells).map (inchAt width)) twice).flipped
  )
