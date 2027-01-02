--| Part 1: the code gives the middle light of every arrangement of the wiring as a square with a middle.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Position, cellAt, cells)
import Std (BiMap, Bool, DecEq, Eq, Exists, Fail, Fin, List, Nat, Option, Result, Set, Vec, Void)

--| An arrangement places every light once, so there are as many as positions in the square.
theorem vertexCount ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId)
    (arranges: Arranges wiring side light):
    wiring.vertices.size = side * side :=
  let (injective, placed, _) := arranges
  let pairs := cells (arrangedRows light side)
  let same := (vertex: LightId) =>
    calc (vertex ∈ wiring.vertices.toList)
      _ ↔ (vertex ∈ wiring.vertices) := Set.memToList wiring.vertices vertex
      _ ↔ (∃ (position: Position) => InSquare side position ∧ light position = vertex) := placed vertex
      _ ↔ (vertex ∈ pairs.map Pair.snd) := {
        forward = found =>
          Exists.elim found (position both =>
            List.memMapIntro pairs
              (position, vertex)
              ((memArrangedCells light side position vertex).backward both)
              Pair.snd),
        backward = listed =>
          Exists.elim (List.memMapElim Pair.snd vertex pairs listed) (pair both =>
            match pair with
              | (position, found) =>
                let (inside, at) := (memArrangedCells light side position found).forward both.left
                Witness position (Both inside (rewrite at then both.right)))
      }
  calc wiring.vertices.size
    _ = wiring.vertices.toList.length := Set.sizeToList wiring.vertices
    _ = (pairs.map Pair.snd).length :=
      List.lengthEqOfDistinctSameMembers _ _
        (Set.toListDistinct wiring.vertices)
        (arrangedValuesDistinct light side injective)
        same
    _ = side * side := rewrite List.lengthMap then lengthArrangedCells light side

theorem getSquareOk ∀ (wiring: Wiring) (side: Nat)
    (count: wiring.vertices.size = side * side)
    (odd: side % 2 = 1)
    (wide: 3 ≤ side):
    ∃ (square: Square) => Fail.toResult (() => wiring.getSquare) = Ok square ∧ square.side = side :=
  let rooted: wiring.vertices.size.sqrt = side := rewrite count then Nat.sqrtMul side
  match isOdd: wiring.vertices.size.sqrt % 2 == 1 with
    | True =>
      match one: wiring.vertices.size.sqrt == 1 with
        | True =>
          let isOne: wiring.vertices.size.sqrt = 1 := one.read
          Void.impossible ((arithmetic: side ≠ 1) (rewrite rooted at isOne then isOne))
        | False => rewrite rooted, count, DecEq.neSelf (side * side) then Witness _ (Both byComputing byComputing)
    | False => Void.impossible (DecEq.soundFalse _ _ (rewrite rooted at isOdd then isOdd) odd)

--| The light a grid of the arrangement's rows has at a row and column.
theorem gridGet ∀ (light: Position → LightId) (side: Nat)
    (grid: SquareGrid side)
    (row column: Fin side)
    (rows: grid.rows = arrangedRows light side):
    grid.lightAt row column = light { row = row.toNat, column = column.toNat } :=
  let lights := grid.get row
  let lightsList: lights.toList = rowOf light side row.toNat := calc lights.toList
    _ = (List.getOr grid.toList row.toNat lights).toList := rewrite Vec.getToList grid row lights
    _ = List.getOr grid.rows row.toNat lights.toList := (List.getOrMap grid.toList row.toNat lights Vec.toList).flipped
    _ = rowOf light side row.toNat :=
      rewrite rows,
          List.getOrMapRange (rowOf light side) lights.toList side 0 row.toNat (Fin.toNatLt row),
          Nat.addZero row.toNat
  calc grid.lightAt row column
    _ = List.getOr lights.toList column.toNat (light { row = row.toNat, column = column.toNat }) :=
      (Vec.getToList lights column _).flipped
    _ = light { row = row.toNat, column = column.toNat } :=
      rewrite lightsList,
          List.getOrMapRange
            (other => light { row = row.toNat, column = other }) _
            side
            0
            column.toNat
            (Fin.toNatLt column),
          Nat.addZero column.toNat

theorem middleToNat ∀ (square: Square): square.middle.toNat = square.side / 2 :=
  Fin.toNatOfNatLt square.side (square.side / 2) _

--| `solvePart1` from the wiring on.
def solveWiring (wiring: Wiring): {Fail} LightId :=
  let square := wiring.getSquare
  let grid := layOut wiring square.side
  grid.toLayout.checkFits wiring square.side
  grid.lightAt square.middle square.middle

theorem solvePart1Wiring ∀ (manual: Manual):
    Fail.toResult (() => solvePart1 manual) = Fail.toResult (() => solveWiring manual.toWiring) :=
  byComputing

--| Once `getSquare` has given the square, the code gives the middle light of any arrangement of its size.
theorem solveWithSquare ∀ (wiring: Wiring) (square: Square) (light: Position → LightId)
    (arranges: Arranges wiring square.side light)
    (wide: 3 ≤ square.side)
    (squareOk: Fail.toResult (() => wiring.getSquare) = Ok square):
    Fail.toResult (() => solveWiring wiring) = Ok (light (middle square.side)) :=
  let side := square.side
  Exists.elim (cornerFound wiring side light arranges wide) (corner foundBoth =>
    let (found, isVertex, neighbours) := foundBoth
    Exists.elim neighbours (other listed =>
      Exists.elim (orientCorner wiring side light corner other arranges wide isVertex listed) (symmetry oriented =>
        let (atTopLeft, atBelow) := oriented
        let turned := (position: Position) => light (symmetry.apply side position)
        let turnedArranges := arrangesApply wiring side light symmetry arranges
        Exists.elim
          (layOutForced wiring side turned corner turnedArranges wide found atTopLeft atBelow)
          (grid laidOut =>
            let (gridOk, gridRows) := laidOut
            Exists.elim (placeForced wiring side turned grid turnedArranges gridRows) (layout placedBoth =>
              let (placeOk, placedAt, size) := placedBoth
              let fits := fitsForced wiring side turned layout turnedArranges placedAt size
              let middleIndex := square.middle
              let atMiddle := calc grid.lightAt middleIndex middleIndex
                _ = turned { row = middleIndex.toNat, column = middleIndex.toNat } :=
                  gridGet turned side grid middleIndex middleIndex gridRows
                _ = light (symmetry.apply side (middle side)) := rewrite middleToNat square
                _ = light (middle side) := rewrite applyMiddle symmetry side square.odd
              rewrite Fail.toResultThen (() => wiring.getSquare) (made =>
                    let laid := layOut wiring made.side
                    laid.toLayout.checkFits wiring made.side
                    laid.lightAt made.middle made.middle),
                  squareOk,
                  Fail.toResultThen (() => layOut wiring side) (grid =>
                    grid.toLayout.checkFits wiring side
                    grid.lightAt middleIndex middleIndex),
                  gridOk,
                  Fail.toResultThen (() => grid.toLayout.checkFits wiring side) (_ =>
                    grid.lightAt middleIndex middleIndex),
                  Fail.toResultThen (() => grid.toLayout) (.checkFits wiring side),
                  placeOk,
                  fits,
                  atMiddle)))))

--| A layout read as a function: positions outside it get a light that doesn't matter.
def lightOf (layout: Layout) (position: Position): LightId := (layout.get position).getOrElse (LightId 0)

theorem lightOfAt ∀ (layout: Layout) (position: Position) (found: LightId)
    (at: layout.get position = Some found):
    lightOf layout position = found :=
  rewrite at

--| A layout fitting the wiring arranges it.
theorem fitsArranges ∀ (wiring: Wiring) (side: Nat) (layout: Layout)
    (fits: Fits wiring side layout):
    Arranges wiring side (lightOf layout) :=
  let (filled, placed, wired) := fits
  let lightAt := (position: Position) (inside: InSquare side position) =>
    Exists.elim
      [goal := layout.get position = Some (lightOf layout position)]
      ((filled position).backward inside)
      (found isAt => rewrite lightOfAt layout position found isAt then isAt)
  (
    position other inside otherInside same =>
      BiMap.getInjective layout position other
        (lightOf layout position)
        (lightAt position inside)
        (rewrite same then lightAt other otherInside),
    vertex =>
      {
        forward = isVertex =>
          Exists.elim ((placed vertex).backward isVertex) (position keyed =>
            let at := (BiMap.getKeyOf layout position vertex).backward keyed
            Witness position
              (Both ((filled position).forward (Witness vertex at)) (lightOfAt layout position vertex at))),
        backward = found =>
          Exists.elim found (position both =>
            let (inside, same) := both
            (placed vertex).forward
              (Witness position
                ((BiMap.getKeyOf layout position vertex).forward (rewrite <- same then lightAt position inside))))
      },
    position other inside otherInside =>
      wired position other
        (lightOf layout position)
        (lightOf layout other)
        (lightAt position inside)
        (lightAt other otherInside)
  )

--| Soundness: an answer from the code is the middle light of a layout of the wiring as a square with
--| a middle.
theorem part1Sound ∀ (manual: Manual) (light: LightId)
    (solved: Fail.toResult (() => solvePart1 manual) = Ok light):
    ∃ (side: Nat) (layout: Layout) => IsOddGrid manual.toWiring side layout ∧ layout.get (middle side) = Some light :=
  let wiring := manual.toWiring
  Fail.thenEqOk
    [t := () => wiring.getSquare]
    [k := square =>
      let grid := layOut wiring square.side
      grid.toLayout.checkFits wiring square.side
      grid.lightAt square.middle square.middle]
    (rewrite <- solvePart1Wiring manual then solved)
    (square squareOk afterSquare =>
      let side := square.side
      let middleIndex := square.middle
      Fail.thenEqOk
        [t := () => layOut wiring side]
        [k := grid =>
          grid.toLayout.checkFits wiring side
          grid.lightAt middleIndex middleIndex]
        afterSquare
        (grid gridOk afterGrid =>
          Fail.thenEqOk
            [t := () => grid.toLayout.checkFits wiring side]
            [k := _ => grid.lightAt middleIndex middleIndex]
            afterGrid
            (_ checked answered =>
              Fail.thenEqOk [t := () => grid.toLayout] [k := .checkFits wiring side] checked (layout placeOk fitsOk =>
                match passes: layout.fitsWiring wiring side with
                  | True =>
                    let (count, wide) := getSquareSound wiring square squareOk
                    let built := toLayoutSound grid layout placeOk
                    let fits := checkSound wiring side grid layout wide count built passes
                    let answer: grid.lightAt middleIndex middleIndex = light := Result.okInjective answered
                    let cellAtMiddle := calc cellAt grid.rows (middle side)
                      _ = cellAt grid.rows { row = middleIndex.toNat, column = middleIndex.toNat } :=
                        rewrite middleToNat square
                      _ = Some (grid.lightAt middleIndex middleIndex) := cellAtGrid grid middleIndex middleIndex
                      _ = Some light := rewrite answer
                    Witness side
                      (Witness layout
                        (Both
                          (Both fits square.odd)
                          ((layoutAt grid layout (middle side) light built).backward cellAtMiddle)))))))

--| Correctness: given a layout of the wiring as a square with a middle, the code gives its middle light.
theorem part1Correct ∀ (manual: Manual) (side: Nat) (layout: Layout) (found: LightId)
    (fits: Fits manual.toWiring side layout)
    (odd: side % 2 = 1)
    (wide: 3 ≤ side)
    (atMiddle: layout.get (middle side) = Some found):
    Fail.toResult (() => solvePart1 manual) = Ok found :=
  let wiring := manual.toWiring
  let arranges := fitsArranges wiring side layout fits
  Exists.elim (getSquareOk wiring side (vertexCount wiring side (lightOf layout) arranges) odd wide) (square both =>
    let (squareOk, sideEq) := both
    let solved :=
      solveWithSquare wiring square (lightOf layout) (rewrite sideEq then arranges) (rewrite sideEq then wide) squareOk
    rewrite solvePart1Wiring manual, solved, sideEq, lightOfAt layout (middle side) found atMiddle)

--| Completeness: if the wiring lays out as a square with a middle, the code gives an answer.
theorem part1Complete ∀ (manual: Manual) (side: Nat) (layout: Layout)
    (fits: Fits manual.toWiring side layout)
    (odd: side % 2 = 1)
    (wide: 3 ≤ side):
    ∃ (found: LightId) => Fail.toResult (() => solvePart1 manual) = Ok found :=
  let (filled, _, _) := fits
  Exists.elim ((filled (middle side)).backward (Both arithmetic arithmetic)) (found atMiddle =>
    Witness found (part1Correct manual side layout found fits odd wide atMiddle))

theorem oneLong ∀ (xs: List a) (x y: a) (single: xs.length = 1) (xIn: x ∈ xs) (yIn: y ∈ xs): x = y :=
  match xs, xIn, yIn with | [z], Inl xSame, Inl ySame => rewrite <- xSame then ySame

--| A square layout has a light at its middle.
theorem middleFilled ∀ (wiring: Wiring) (side: Nat) (layout: Layout)
    (grid: IsOddGrid wiring side layout):
    ∃ (found: LightId) => layout.get (middle side) = Some found :=
  let ((filled, _, _), odd) := grid
  (filled (middle side)).backward (Both (arithmetic [Nat.divModEq side 2]) (arithmetic [Nat.divModEq side 2]))

--| Uniqueness: every layout of the wiring as a square with a middle has the same side and the same
--| middle light.
theorem part1Unique ∀ (manual: Manual) (side otherSide: Nat) (layout otherLayout: Layout)
    (grid: IsOddGrid manual.toWiring side layout)
    (otherGrid: IsOddGrid manual.toWiring otherSide otherLayout):
    side = otherSide ∧ layout.get (middle side) = otherLayout.get (middle otherSide) :=
  let wiring := manual.toWiring
  let (fits, odd) := grid
  let (otherFits, otherOdd) := otherGrid
  let count := vertexCount wiring side (lightOf layout) (fitsArranges wiring side layout fits)
  let otherCount :=
    vertexCount wiring otherSide (lightOf otherLayout) (fitsArranges wiring otherSide otherLayout otherFits)
  let sameSide := calc side
    _ = (side * side).sqrt := (Nat.sqrtMul side).flipped
    _ = (otherSide * otherSide).sqrt := rewrite <- count, otherCount
    _ = otherSide := Nat.sqrtMul otherSide
  Exists.elim (middleFilled wiring side layout grid) (found atMiddle =>
    Exists.elim (middleFilled wiring otherSide otherLayout otherGrid) (otherFound otherAtMiddle =>
      let otherAtSame: otherLayout.get (middle side) = Some otherFound := rewrite sameSide then otherAtMiddle
      let sameLight: found = otherFound :=
        if wide: 3 ≤ side then
          Result.okInjective
            (Eq.trans
              (part1Correct manual side layout found fits odd wide atMiddle).flipped
              (part1Correct manual side otherLayout otherFound (rewrite sameSide then otherFits) odd wide otherAtSame))
        else
          let (_, placed, _) := fits
          let one: side = 1 := arithmetic [Nat.divModEq side 2]
          let single: wiring.vertices.size = 1 := rewrite one at count then count
          let (_, otherPlaced, _) := otherFits
          let isVertex :=
            (placed found).forward
              (Witness (middle side) ((BiMap.getKeyOf layout (middle side) found).forward atMiddle))
          let otherIsVertex :=
            (otherPlaced otherFound).forward
              (Witness
                (middle otherSide)
                ((BiMap.getKeyOf otherLayout (middle otherSide) otherFound).forward otherAtMiddle))
          oneLong wiring.vertices.toList found otherFound
            (arithmetic [Set.sizeToList wiring.vertices])
            ((Set.memToList wiring.vertices found).backward isVertex)
            ((Set.memToList wiring.vertices otherFound).backward otherIsVertex)
      Both sameSide (rewrite atMiddle, otherAtMiddle, sameLight)))
