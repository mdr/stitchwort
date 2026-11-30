--| The sweep line is correct for part 1: `solvePart1Sweep` counts the square
--| inches within two or more claims (`part1SweepCorrect`).

namespace Aoc.Year2018.Day03.Proofs
import Aoc.Common (Point)
import Aoc.Year2018.Day03 (..)
import Aoc.Year2018.Day03.Spec (..)
import Std (Bool, Eq, List, Nat, Ord, Ordering, Pair)

--| The order `List.sort` puts events in: by place, then starts (`0`) first.
def EventLe (e f: (Nat, Nat)): Bool := Ordering.isLessEq (Ord.compare e f)

--| Whether `event` is a start (`0`) at a place up to `y`.
def isStartBy (y: Nat) (event: (Nat, Nat)): Bool := event.snd == 0 && event.fst ≤ y

--| Whether `event` is an end (anything but `0`) at a place up to `y`.
def isEndBy (y: Nat) (event: (Nat, Nat)): Bool := !(event.snd == 0) && event.fst ≤ y

def startsBy (events: List (Nat, Nat)) (y: Nat): Nat := events.count (isStartBy y)

def endsBy (events: List (Nat, Nat)) (y: Nat): Nat := events.count (isEndBy y)

--| Whether two or more rectangles cover row `y`, for `cover` giving how
--| many do.
def isDoubled (cover: Nat → Nat) (y: Nat): Bool := cover y ≥ 2

theorem byNone ∀ (events: List (Nat, Nat)) (y: Nat)
    (later: ∀ (event: (Nat, Nat)) => event ∈ events → y < event.fst):
    startsBy events y = 0 ∧ endsBy events y = 0 :=
  (
    List.countNone events _ (event member => Bool.andFalseRight _ _ (arithmetic [later event member])),
    List.countNone events _ (event member => Bool.andFalseRight _ _ (arithmetic [later event member]))
  )

theorem startsByCons ∀ (rest: List (Nat, Nat)) (place tag y: Nat):
    startsBy [(place, tag), ..rest] y = Bool.toNat (tag == 0 && place ≤ y) + startsBy rest y :=
  List.countCons rest (place, tag) _

theorem endsByCons ∀ (rest: List (Nat, Nat)) (place tag y: Nat):
    endsBy [(place, tag), ..rest] y = Bool.toNat (!(tag == 0) && place ≤ y) + endsBy rest y :=
  List.countCons rest (place, tag) _

--| The sweep down sorted events, from a state whose `depth` is how many
--| rectangles cover each row from `at` on (`cover`, less the ends to come
--| up to that row, plus the starts), ends past every event having added
--| the rows from `at` that two or more cover. By induction on the events:
--| before the next event's place no event has happened, so every row there
--| has the same cover, `depth`; and an end sorts after every start at its
--| place, so `depth` is at least 1 when an end takes it down.
theorem sweepFold ∀ (cover: Nat → Nat) (events: List (Nat, Nat)) (sweep: Sweep)
    (sorted: List.Sorted EventLe events)
    (after: ∀ (event: (Nat, Nat)) => event ∈ events → sweep.at ≤ event.fst)
    (holds: ∀ (y: Nat) => sweep.at ≤ y → cover y + endsBy events y = sweep.depth + startsBy events y):
    sweep.at ≤ (events.foldLeft sweep Sweep.step).at
      ∧ (∀ (event: (Nat, Nat)) => event ∈ events → event.fst ≤ (events.foldLeft sweep Sweep.step).at)
      ∧ (events.foldLeft sweep Sweep.step).doubled
        = sweep.doubled + (sweep.at ..< (events.foldLeft sweep Sweep.step).at).count (isDoubled cover) :=
  match events with
    | [] => (
      Nat.leRefl sweep.at,
      (event member => member.impossible),
      arithmetic [List.countLeLength (sweep.at ..< sweep.at) (isDoubled cover), List.lengthRange sweep.at sweep.at]
    )
    | [(place, tag), ..rest] =>
      let (_, sortedRest) := sorted
      let next := Sweep.step sweep (place, tag)
      let reached: sweep.at ≤ place := after (place, tag) (Inl byComputing)
      let laterThanHead: ∀ (other: (Nat, Nat)) => other ∈ rest → place ≤ other.fst := other member =>
        let le := List.sortedHeadLe EventLe (x y z => Ord.isLessEqTrans x y z) (place, tag) other rest sorted member
        match other, le with
          | (q, u), le => Pair.isLessEqFst place q tag u le
      let holdsNext: ∀ (y: Nat) => next.at ≤ y → cover y + endsBy rest y = next.depth + startsBy rest y := y atLeast =>
        let placed: place ≤ y := atLeast
        let whole := holds y (arithmetic [reached, placed])
        let unfolded := rewrite endsByCons rest place tag y, startsByCons rest place tag y, placed at whole then whole
        match tag with
          | Zero => arithmetic [unfolded]
          | Succ k =>
            let atPlace := holds place reached
            let here :=
              rewrite endsByCons rest place (Succ k) place,
                  startsByCons rest place (Succ k) place,
                  Nat.leRefl place at atPlace then
                atPlace
            let noStartsHere: startsBy rest place = 0 := List.countNone rest _ (other member =>
              match other with
                | (q, u) =>
                  match u with
                    | Zero =>
                      let le :=
                        List.sortedHeadLe EventLe
                          (a b c => Ord.isLessEqTrans a b c)
                          (place, Succ k)
                          (q, 0)
                          rest
                          sorted
                          member
                      Bool.andFalseRight _ _ (arithmetic [Pair.isLessEqLessFst place q (Succ k) 0 le (arithmetic)])
                    | Succ _ => byComputing)
            arithmetic [unfolded, here, noStartsHere]
      let flat: ∀ (y: Nat) => sweep.at ≤ y → y < place → cover y = sweep.depth := y from below =>
        let (noStarts, noEnds) := byNone [(place, tag), ..rest] y (other member =>
          match member with
            | Inl same => rewrite <- same then below
            | Inr inRest => arithmetic [laterThanHead other inRest])
        arithmetic [holds y from, noStarts, noEnds]
      let doubledAt: (sweep.at ..< place).count (isDoubled cover) = (sweep.at ..< place).count (_ => sweep.depth ≥ 2) :=
        List.countCongMem (sweep.at ..< place) _ _ (y member =>
          let (from, below) := List.memRangeBounds y sweep.at place member
          rewrite flat y from below)
      let gained: next.doubled = sweep.doubled + (sweep.at ..< place).count (isDoubled cover) :=
        match d: sweep.depth ≥ 2 with
          | True => rewrite doubledAt, List.countAll (sweep.at ..< place), List.lengthRange sweep.at place
          | False => rewrite doubledAt, List.countFalse (sweep.at ..< place)
      let (atFinal, allFinal, doubledFinal) := sweepFold cover rest next sortedRest laterThanHead holdsNext
      (
        arithmetic [atFinal],
        (other member =>
          match member with
            | Inl same => rewrite <- same then atFinal
            | Inr inRest => allFinal other inRest),
        let final := rest.foldLeft next Sweep.step
        let ending: place ≤ final.at := atFinal
        calc final.doubled
          _ = next.doubled + (place ..< final.at).count (isDoubled cover) := doubledFinal
          _ = sweep.doubled
              + ((sweep.at ..< place).count (isDoubled cover) + (place ..< final.at).count (isDoubled cover)) :=
            rewrite gained then arithmetic
          _ = sweep.doubled + (sweep.at ..< final.at).count (isDoubled cover) :=
            rewrite <- List.countAppend (sweep.at ..< place) (place ..< final.at) (isDoubled cover),
                List.rangeAppend sweep.at place final.at reached ending
      )

--| How many of the rectangles cover row `y`.
def rowCover (rects: List Rect) (y: Nat): Nat := rects.count (rect => rect.corner.y ≤ y && y < rect.bottom)

--| The events `doubledLength` sweeps over, before sorting.
def events (rects: List Rect): List (Nat, Nat) := rects.flatMap (rect => [(rect.corner.y, 0), (rect.bottom, 1)])

--| A rectangle covers row `y` exactly when it has started by `y` and not
--| yet ended.
theorem rectEvents ∀ (rect: Rect) (y: Nat):
    Bool.toNat (rect.corner.y ≤ y && y < rect.bottom) + endsBy [(rect.corner.y, 0), (rect.bottom, 1)] y
      = startsBy [(rect.corner.y, 0), (rect.bottom, 1)] y :=
  match top: rect.corner.y ≤ y, below: y < rect.corner.y + rect.size.height, past: rect.corner.y + rect.size.height
    ≤ y with
    | True, True, False => byComputing
    | True, False, True => byComputing
    | False, True, False => byComputing
    | _, _, _ => arithmetic

--| Before the sweep starts, the invariant holds: every row is covered by
--| the rectangles started by it less those ended by it.
theorem eventsBalance ∀ (rects: List Rect) (y: Nat):
    rowCover rects y + endsBy (events rects) y = startsBy (events rects) y :=
  let present: Rect → Bool := rect => rect.corner.y ≤ y && y < rect.bottom
  let span: Rect → List (Nat, Nat) := rect => [(rect.corner.y, 0), (rect.bottom, 1)]
  calc rowCover rects y + endsBy (events rects) y
    _ = rects.sumBy (rect => Bool.toNat (present rect)) + rects.sumBy (rect => endsBy (span rect) y) :=
      rewrite List.countSumBy rects present, List.countFlatMap span (isEndBy y) rects
    _ = rects.sumBy (rect => Bool.toNat (present rect) + endsBy (span rect) y) := (List.sumByAdd rects _ _).flipped
    _ = rects.sumBy (rect => startsBy (span rect) y) := List.sumByCong rects _ _ (rect => rectEvents rect y)
    _ = startsBy (events rects) y := (List.countFlatMap span (isStartBy y) rects).flipped

--| `doubledLength` counts the rows two or more of the rectangles cover, for
--| any height reaching past every rectangle's bottom: `sweepFold` from the
--| start, where each rectangle's start and end balance its cover
--| (`eventsBalance`), and no row past the last event is covered.
theorem doubledLengthCounts ∀ (rects: List Rect) (height: Nat)
    (within: ∀ (rect: Rect) => rect ∈ rects → rect.bottom ≤ height):
    doubledLength rects = (0 ..< height).count (isDoubled (rowCover rects)) :=
  let sorted := (events rects).sort
  let start: Sweep := { at = 0, depth = 0, doubled = 0 }
  let cover := rowCover rects
  let holdsStart: ∀ (y: Nat) => start.at ≤ y → cover y + endsBy sorted y = start.depth + startsBy sorted y := y _ =>
    rewrite List.countPerm sorted (events rects) (List.sortPerm (events rects)) (isEndBy y),
        List.countPerm sorted (events rects) (List.sortPerm (events rects)) (isStartBy y) then
      arithmetic [eventsBalance rects y]
  let (_, allFinal, doubledFinal) :=
    sweepFold cover sorted start (List.sortSorted (events rects)) (event _ => arithmetic) holdsStart
  let final := sorted.foldLeft start Sweep.step
  let noneBelow: ∀ (y: Nat) => (∀ (rect: Rect) => rect ∈ rects → rect.bottom ≤ y) → isDoubled cover y = False :=
    y beyond =>
      let empty: cover y = 0 :=
        List.countNone rects _ (rect member => Bool.andFalseRight _ _ (arithmetic [beyond rect member]))
      rewrite empty
  let ended: ∀ (rect: Rect) => rect ∈ rects → rect.bottom ≤ final.at := rect member =>
    let listed: (rect.bottom, 1) ∈ events rects :=
      List.memFlatMapIntro
        (each => [(each.corner.y, 0), (each.bottom, 1)])
        rect
        (rect.bottom, 1)
        rects
        member
        (Inr (Inl byComputing))
    allFinal
      (rect.bottom, 1)
      (List.memPerm (events rects) sorted (List.permSym sorted (events rects) (List.sortPerm (events rects))) _ listed)
  calc doubledLength rects
    _ = 0 + (0 ..< final.at).count (isDoubled cover) := doubledFinal
    _ = (0 ..< final.at + height).count (isDoubled cover) :=
      rewrite List.countRangePast
            (isDoubled cover)
            0
            final.at
            (final.at + height)
            (arithmetic)
            (arithmetic)
            (y from _ => noneBelow y (rect member => arithmetic [ended rect member, from])) then
        arithmetic
    _ = (0 ..< height).count (isDoubled cover) :=
      List.countRangePast (isDoubled cover) 0 height (final.at + height) (arithmetic) (arithmetic) (y from _ =>
        noneBelow y (rect member => arithmetic [within rect member, from]))

--| Whether the claim covers column `x`.
def Claim.spans (claim: Claim) (x: Nat): Bool := claim.rect.corner.x ≤ x && x < claim.rect.right

--| The rectangles of the claims that cover column `x`.
def columnRects (claims: List Claim) (x: Nat): List Rect := (claims.filter (.spans x)).map .rect

--| How many claims cover the square inch at `x`, `y`.
def coveredAt (claims: List Claim) (x y: Nat): Nat := coveredBy claims { x, y }

theorem containsSplit ∀ (claim: Claim) (x y: Nat):
    claim.rect.contains { x, y } = (claim.spans x && (claim.rect.corner.y ≤ y && y < claim.rect.bottom)) :=
  match claim.rect.corner.x ≤ x, x < claim.rect.right with
    | True, True => byComputing
    | True, False => byComputing
    | False, _ => byComputing

--| Down column `x`, the claims covering an inch are those over the column
--| whose rectangles cover its row.
theorem columnCover ∀ (claims: List Claim) (x y: Nat): coveredAt claims x y = rowCover (columnRects claims x) y :=
  calc coveredAt claims x y
    _ = claims.count (claim => claim.spans x && (claim.rect.corner.y ≤ y && y < claim.rect.bottom)) :=
      List.countCongMem claims _ _ (claim _ => containsSplit claim x y)
    _ = (claims.filter (.spans x)).count (claim => claim.rect.corner.y ≤ y && y < claim.rect.bottom) :=
      (List.countFilterAnd claims _ _).flipped
    _ = rowCover (columnRects claims x) y := (List.countMap (claims.filter (.spans x)) _ .rect).flipped

theorem columnCount ∀ (claims: List Claim) (height: Nat)
    (tall: ∀ (claim: Claim) => claim ∈ claims → claim.rect.bottom ≤ height) (x: Nat):
    (0 ..< height).count (isDoubled (coveredAt claims x)) = doubledLength (columnRects claims x) :=
  let within: ∀ (rect: Rect) => rect ∈ columnRects claims x → rect.bottom ≤ height := rect member =>
    let (claim, inFilter, made) := List.memMapElim .rect rect (claims.filter (.spans x)) member
    let (inClaims, _) := List.memFilter claims (.spans x) inFilter
    rewrite <- made then tall claim inClaims
  rewrite doubledLengthCounts (columnRects claims x) height within then
    List.countCongMem (0 ..< height) _ _ (y _ => rewrite columnCover claims x y)

--| Between two edges with no edge strictly inside, every column has the
--| same claims over it, so the strip's count adds up its columns'.
theorem stripColumns ∀ (claims: List Claim) (height: Nat)
    (tall: ∀ (claim: Claim) => claim ∈ claims → claim.rect.bottom ≤ height) (edges: List Nat)
    (hasEdges: ∀ (claim: Claim) => claim ∈ claims → claim.rect.corner.x ∈ edges ∧ claim.rect.right ∈ edges)
    (left right: Nat)
    (gap: ∀ (edge: Nat) => edge ∈ edges → edge ≤ left ∨ right ≤ edge):
    strip claims (left, right) = (left ..< right).sumBy (x => (0 ..< height).count (isDoubled (coveredAt claims x))) :=
  let present: Claim → Bool := claim => claim.rect.corner.x ≤ left && right ≤ claim.rect.right
  let same: ∀ (x: Nat) => left ≤ x → x < right → columnRects claims x = (claims.filter present).map .rect :=
    x from below =>
      Eq.cong
        (.map .rect)
        (List.filterCongMem claims _ _ (claim member =>
          let (leftEdge, rightEdge) := hasEdges claim member
          Bool.eqOf
            (claim.spans x)
            (present claim)
            (spanning =>
              let (start, end) := (Bool.andReads (claim.rect.corner.x ≤ x) (x < claim.rect.right)).forward spanning
              let before: claim.rect.corner.x ≤ left := match gap _ leftEdge with
                | Inl le => le
                | Inr ge => (arithmetic [start, below, ge]: Void).impossible
              let beyond: right ≤ claim.rect.right := match gap _ rightEdge with
                | Inl le => (arithmetic [end, from, le]: Void).impossible
                | Inr ge => ge
              (Bool.andReads (claim.rect.corner.x ≤ left) (right ≤ claim.rect.right)).backward (before, beyond))
            (inStrip =>
              let (before, beyond) :=
                (Bool.andReads (claim.rect.corner.x ≤ left) (right ≤ claim.rect.right)).forward inStrip
              (Bool.andReads (claim.rect.corner.x ≤ x) (x < claim.rect.right)).backward (
                (arithmetic [before, from]),
                (arithmetic [beyond, below])
              ))))
  calc strip claims (left, right)
    _ = (right - left) * doubledLength ((claims.filter present).map .rect) := byComputing
    _ = (left ..< right).sumBy (_ => doubledLength ((claims.filter present).map .rect)) :=
      rewrite List.sumByConstant (left ..< right) (doubledLength ((claims.filter present).map .rect)),
          List.lengthRange left right
    _ = (left ..< right).sumBy (x => (0 ..< height).count (isDoubled (coveredAt claims x))) :=
      List.sumByCongMem (left ..< right) _ _ (x member =>
        let (from, below) := List.memRangeBounds x left right member
        rewrite columnCount claims height tall x, same x from below)

--| A list with a first element has a last one.
theorem lastSome ∀ (first: a) (rest: List a): ∃ (last: a) => List.last [first, ..rest] = Some last := match rest with
  | [] => (first, byComputing)
  | [next, ..more] => lastSome next more

--| The sweep adds up every column's count of doubled inches, for any width
--| and height reaching past every claim. The strips between neighbouring
--| edges cover the columns from the first edge to the last
--| (`List.sumByAdjacentRanges`, `stripColumns`), and no claim covers a column outside
--| them.
theorem sweepColumns ∀ (claims: List Claim) (width height: Nat)
    (wide: ∀ (claim: Claim) => claim ∈ claims → claim.rect.right ≤ width)
    (tall: ∀ (claim: Claim) => claim ∈ claims → claim.rect.bottom ≤ height):
    solvePart1Sweep claims = (0 ..< width).sumBy (x => (0 ..< height).count (isDoubled (coveredAt claims x))) :=
  let column: Nat → Nat := x => (0 ..< height).count (isDoubled (coveredAt claims x))
  let ends: Claim → List Nat := claim => [claim.rect.corner.x, claim.rect.right]
  let raw := claims.flatMap ends
  let edges := raw.sort.dedupAdjacent
  let inEdges: ∀ (edge: Nat) => edge ∈ raw → edge ∈ edges := edge member =>
    List.memDedupAdjacentIntro edge raw.sort
      (List.memPerm raw raw.sort (List.permSym raw.sort raw (List.sortPerm raw)) edge member)
  let hasEdges: ∀ (claim: Claim) => claim ∈ claims → claim.rect.corner.x ∈ edges ∧ claim.rect.right ∈ edges :=
    claim member =>
      (
        inEdges _ (List.memFlatMapIntro ends claim _ claims member (Inl byComputing)),
        inEdges _ (List.memFlatMapIntro ends claim _ claims member (Inr (Inl byComputing)))
      )
  let sortedEdges: List.Sorted Nat.leq edges := List.sortedDedupAdjacent Nat.leq raw.sort (List.sortSortedNat raw)
  let empty: ∀ (x: Nat) => (∀ (claim: Claim) => claim ∈ claims → claim.spans x = False) → column x = 0 := x none =>
    List.countNone (0 ..< height) _ (y _ =>
      let nobody: coveredAt claims x y = 0 :=
        List.countNone claims _ (claim member => rewrite containsSplit claim x y, none claim member)
      rewrite nobody)
  let total: solvePart1Sweep claims = (List.zip edges (edges.drop 1)).sumBy (strip claims) := byComputing
  rewrite total then
    match listed: edges with
      | [] =>
        (List.sumByZeroIntro (0 ..< width) column (x _ =>
          empty x (claim member =>
            let (nowhere, _) := hasEdges claim member
            nowhere.impossible))).flipped
      | [first, ..rest] =>
        let (last, lastIs) := lastSome first rest
        let leRefl: ∀ (x: Nat) => Nat.leq x x = True := x => arithmetic
        let leTrans: ∀ (x y z: Nat) => Nat.leq x y = True → Nat.leq y z = True → Nat.leq x z = True := x y z h1 h2 =>
          arithmetic [h1, h2]
        let adjacent :=
          List.sumByAdjacentRanges
            [first, ..rest]
            column
            (strip claims)
            (left right gap => stripColumns claims height tall [first, ..rest] hasEdges left right gap)
            first
            last
            rest
            sortedEdges
            (edge member =>
              match member with
                | Inl same => Inl (rewrite <- same then Nat.leRefl first)
                | Inr inRest => Inr inRest)
            lastIs
        let starts: ∀ (claim: Claim) => claim ∈ claims → first ≤ claim.rect.corner.x := claim member =>
          let (leftEdge, _) := hasEdges claim member
          arithmetic [List.sortedFirstLe Nat.leq leRefl leTrans first _ rest sortedEdges leftEdge]
        let finishes: ∀ (claim: Claim) => claim ∈ claims → claim.rect.right ≤ last := claim member =>
          let (_, rightEdge) := hasEdges claim member
          arithmetic [List.sortedLeLast Nat.leq leRefl leTrans first _ last rest sortedEdges rightEdge lastIs]
        let reaches: first ≤ last :=
          arithmetic [
            List.sortedLeLast Nat.leq leRefl leTrans first first last rest sortedEdges (Inl byComputing) lastIs
          ]
        calc (List.zip [first, ..rest] rest).sumBy (strip claims)
          _ = (first ..< last).sumBy column := adjacent
          _ = (0 ..< last).sumBy column :=
            (List.sumByRangeBefore column 0 first last (arithmetic) reaches (x _ below =>
              empty x (claim member =>
                Bool.andFalseLeft
                  (claim.rect.corner.x ≤ x)
                  (x < claim.rect.right)
                  (arithmetic [starts claim member, below])))).flipped
          _ = (0 ..< last + width).sumBy column :=
            (List.sumByRangePast column 0 last (last + width) (arithmetic) (arithmetic) (x from _ =>
              empty x (claim member =>
                Bool.andFalseRight
                  (claim.rect.corner.x ≤ x)
                  (x < claim.rect.right)
                  (arithmetic [finishes claim member, from])))).flipped
          _ = (0 ..< width).sumBy column :=
            List.sumByRangePast column 0 width (last + width) (arithmetic) (arithmetic) (x from _ =>
              empty x (claim member =>
                Bool.andFalseRight
                  (claim.rect.corner.x ≤ x)
                  (x < claim.rect.right)
                  (arithmetic [wide claim member, from])))

--| The square inches in the fabric's first `width` columns and `height` rows.
def grid (width height: Nat): List Point := [for x in 0 ..< width, y in 0 ..< height => ({ x, y }: Point)]

--| The sweep counts the inches within two or more claims: those listed in
--| the grid reaching past every claim, which `sweepColumns` adds up column
--| by column.
theorem part1SweepCorrect ∀ (claims: List Claim):
    ∃ (inches: List Point) => Overlapping claims inches ∧ solvePart1Sweep claims = inches.length :=
  let width := claims.sumBy .rect.right
  let height := claims.sumBy .rect.bottom
  let wide: ∀ (claim: Claim) => claim ∈ claims → claim.rect.right ≤ width := claim member =>
    List.memLeSumBy .rect.right claims claim member
  let tall: ∀ (claim: Claim) => claim ∈ claims → claim.rect.bottom ≤ height := claim member =>
    List.memLeSumBy .rect.bottom claims claim member
  let twice: Point → Bool := point => coveredBy claims point ≥ 2
  let column: Nat → List Point := x => (0 ..< height).map (y => ({ x, y }: Point))
  let inches := (grid width height).filter twice
  let distinctGrid: List.Distinct (grid width height) :=
    List.distinctFlatMap column .x
      (0 ..< width)
      (List.distinctRange 0 width)
      (x _ =>
        List.distinctMap (0 ..< height) (List.distinctRange 0 height) (y => ({ x, y }: Point)) (a b same =>
          arithmetic [Eq.cong Point.y same]))
      (x _ point inColumn =>
        let (y, _, made) := List.memMapElim (y => ({ x, y }: Point)) point (0 ..< height) inColumn
        rewrite <- made)
  let members: ∀ (point: Point) => point ∈ inches ↔ coveredBy claims point ≥ 2 := point =>
    {
      forward = member =>
        let (_, passes) := List.memFilter (grid width height) twice member
        passes,
      backward = many =>
        match point with
          | { x, y } =>
            let across: x < width := match fits: x < width with
              | True => arithmetic [fits]
              | False =>
                let nobody: coveredBy claims { x, y } = 0 := List.countNone claims _ (claim member =>
                  rewrite containsSplit claim x y,
                      Bool.andFalseRight
                        (claim.rect.corner.x ≤ x)
                        (x < claim.rect.right)
                        (arithmetic [wide claim member, fits]))
                (arithmetic [many, nobody]: Void).impossible
            let down: y < height := match fits: y < height with
              | True => arithmetic [fits]
              | False =>
                let nobody: coveredBy claims { x, y } = 0 := List.countNone claims _ (claim member =>
                  rewrite containsSplit claim x y,
                      Bool.andFalseRight
                        (claim.spans x)
                        (claim.rect.corner.y ≤ y && y < claim.rect.bottom)
                        (Bool.andFalseRight
                          (claim.rect.corner.y ≤ y)
                          (y < claim.rect.bottom)
                          (arithmetic [tall claim member, fits])))
                (arithmetic [many, nobody]: Void).impossible
            let inGrid: ({ x, y }: Point) ∈ grid width height :=
              List.memFlatMapIntro column x
                { x, y }
                (0 ..< width)
                (List.memRangeOf x 0 width (arithmetic [across]))
                (List.memMap (0 ..< height) y (List.memRangeOf y 0 height (arithmetic [down])) (row =>
                  ({ x, y = row }: Point)))
            List.memFilterIntro (grid width height) twice inGrid many
    }
  (
    inches,
    (List.distinctFilter (grid width height) twice distinctGrid, members),
    calc solvePart1Sweep claims
      _ = (0 ..< width).sumBy (x => (0 ..< height).count (isDoubled (coveredAt claims x))) :=
        sweepColumns claims width height wide tall
      _ = (0 ..< width).sumBy (x => (column x).count twice) :=
        List.sumByCong (0 ..< width) _ _ (x => (List.countMap (0 ..< height) twice (y => ({ x, y }: Point))).flipped)
      _ = (grid width height).count twice := (List.countFlatMap column twice (0 ..< width)).flipped
      _ = inches.length := (List.lengthFilter (grid width height) twice).flipped
  )
