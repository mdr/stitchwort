--| Part 1: the code gives the middle light of every arrangement of the wiring as a square with a middle.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Position, cellAt, cells)
import Std (BiMap, Eq, Exists, Fail, Fin, Iff, List, Nat, Option, Result, Set, Vec)

--| An arrangement places every light once, so there are as many as positions in the square.
theorem vertexCount ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId)
    (arranges: Arranges wiring side light):
    wiring.vertices.size = side * side :=
  let (injective, placed, _) := arranges
  let pairs := cells (arrangedRows light side)
  let same := (vertex: LightId) =>
    Iff.trans
      (Set.memToList wiring.vertices vertex)
      (Iff.trans (placed vertex) {
        forward = found =>
          Exists.elim found (position both =>
            List.memMap pairs
              (position, vertex)
              ((memArrangedCells light side position vertex).backward both)
              Pair.snd),
        backward = listed =>
          Exists.elim (List.memMapElim Pair.snd vertex pairs listed) (pair both =>
            match pair with
              | (position, found) =>
                let (inside, at) := (memArrangedCells light side position found).forward both.left
                Witness position (Both inside (rewrite at then both.right)))
      })
  calc wiring.vertices.size
    _ = wiring.vertices.toList.length := Set.sizeToList wiring.vertices
    _ = (pairs.map Pair.snd).length :=
      sameMembersLength _ _ (Set.toListDistinct wiring.vertices) (arrangedValuesDistinct light side injective) same
    _ = side * side := rewrite List.lengthMap then lengthArrangedCells light side

theorem gridReachOk ∀ (wiring: Wiring) (side: Nat)
    (count: wiring.vertices.size = side * side)
    (odd: side % 2 = 1)
    (wide: 3 ≤ side):
    Fail.toResult (() => gridReach wiring) = Ok (side / 2) :=
  rewrite count, Nat.sqrtMul side then cases then arithmetic [Nat.divModEq side 2]

--| The light a grid of the arrangement's rows has at a row and column.
theorem gridGet ∀ (light: Position → LightId) (side: Nat)
    (grid: Grid side)
    (row column: Fin side)
    (rows: grid.toList.map Vec.toList = arrangedRows light side):
    (grid.get row).get column = light { row = row.toNat, column = column.toNat } :=
  let lights := grid.get row
  let lightsList: lights.toList = rowOf light side row.toNat := calc lights.toList
    _ = (List.getOr grid.toList row.toNat lights).toList := rewrite Vec.getToList grid row lights
    _ = List.getOr (grid.toList.map Vec.toList) row.toNat lights.toList :=
      (List.getOrMap grid.toList row.toNat lights Vec.toList).flipped
    _ = rowOf light side row.toNat :=
      rewrite rows,
          List.getOrMapRange (rowOf light side) lights.toList side 0 row.toNat (Fin.toNatLt row),
          Nat.addZero row.toNat
  calc (grid.get row).get column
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

theorem middleOfToNat ∀ (reach: Nat): (middleOf reach).toNat = reach := Fin.toNatOfNatLt (sideFor reach) reach _

theorem sideForOdd ∀ (reach: Nat): sideFor reach % 2 = 1 :=
  arithmetic [Nat.divModEq (sideFor reach) 2, Nat.modLess (sideFor reach) 2 arithmetic]

--| `solvePart1` from the wiring on.
def solveWiring (wiring: Wiring): {Fail} LightId :=
  let reach := gridReach wiring
  let grid := layOut wiring (sideFor reach)
  (placeLights grid).checkFits wiring (sideFor reach)
  let middle := middleOf reach
  (grid.get middle).get middle

theorem solvePart1Wiring ∀ (manual: Manual):
    Fail.toResult (() => solvePart1 manual) = Fail.toResult (() => solveWiring manual.toWiring) :=
  byComputing

--| Once `gridReach` has given `reach`, the code gives the middle light of any arrangement of that size.
theorem solveWithReach ∀ (wiring: Wiring) (reach: Nat) (light: Position → LightId)
    (arranges: Arranges wiring (sideFor reach) light)
    (wide: 3 ≤ sideFor reach)
    (reachOk: Fail.toResult (() => gridReach wiring) = Ok reach):
    Fail.toResult (() => solveWiring wiring) = Ok (light (middle (sideFor reach))) :=
  let side := sideFor reach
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
              let middleIndex := middleOf reach
              let atMiddle := calc (grid.get middleIndex).get middleIndex
                _ = turned { row = middleIndex.toNat, column = middleIndex.toNat } :=
                  gridGet turned side grid middleIndex middleIndex gridRows
                _ = light (symmetry.apply side (middle side)) :=
                  rewrite middleOfToNat reach, (arithmetic: side / 2 = reach)
                _ = light (middle side) := rewrite applyMiddle symmetry side (sideForOdd reach)
              rewrite Fail.toResultThen (() => gridReach wiring) (reach =>
                    let laid := layOut wiring (sideFor reach)
                    (placeLights laid).checkFits wiring (sideFor reach)
                    let middle := middleOf reach
                    (laid.get middle).get middle),
                  reachOk,
                  Fail.toResultThen (() => layOut wiring side) (grid =>
                    (placeLights grid).checkFits wiring side
                    let middle := middleOf reach
                    (grid.get middle).get middle),
                  gridOk,
                  Fail.toResultThen (() => (placeLights grid).checkFits wiring side) (_ =>
                    (grid.get middleIndex).get middleIndex),
                  Fail.toResultThen (() => placeLights grid) (.checkFits wiring side),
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
    [t := () => gridReach wiring]
    [k := reach =>
      let grid := layOut wiring (sideFor reach)
      (placeLights grid).checkFits wiring (sideFor reach)
      let middle := middleOf reach
      (grid.get middle).get middle]
    (rewrite <- solvePart1Wiring manual then solved)
    (reach reachOk afterReach =>
      let side := sideFor reach
      let middleIndex := middleOf reach
      Fail.thenEqOk
        [t := () => layOut wiring side]
        [k := grid =>
          (placeLights grid).checkFits wiring side
          (grid.get middleIndex).get middleIndex]
        afterReach
        (grid gridOk afterGrid =>
          Fail.thenEqOk
            [t := () => (placeLights grid).checkFits wiring side]
            [k := _ => (grid.get middleIndex).get middleIndex]
            afterGrid
            (_ checked answered =>
              Fail.thenEqOk
                [t := () => placeLights grid]
                [k := .checkFits wiring side]
                checked
                (layout placeOk fitsOk =>
                  match passes: layout.fitsWiring wiring side with
                    | True =>
                      let (count, wide) := gridReachSound wiring reach reachOk
                      let built := placeLightsSound grid layout placeOk
                      let fits := checkSound wiring side grid layout wide count built passes
                      let answer: (grid.get middleIndex).get middleIndex = light := Result.okInjective answered
                      let half: side / 2 = reach := arithmetic
                      let cellAtMiddle := calc cellAt (gridRows grid) (middle side)
                        _ = cellAt (gridRows grid) { row = middleIndex.toNat, column = middleIndex.toNat } :=
                          rewrite middleOfToNat reach, half
                        _ = Some ((grid.get middleIndex).get middleIndex) := cellAtGrid grid middleIndex middleIndex
                        _ = Some light := rewrite answer
                      Witness side
                        (Witness layout
                          (Both
                            (Both fits (sideForOdd reach))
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
  let sideEq: sideFor (side / 2) = side := arithmetic [Nat.divModEq side 2]
  let reachOk := gridReachOk wiring side (vertexCount wiring side (lightOf layout) arranges) odd wide
  let solved :=
    solveWithReach wiring (side / 2) (lightOf layout) (rewrite sideEq then arranges) (rewrite sideEq then wide) reachOk
  rewrite solvePart1Wiring manual, solved, sideEq, lightOfAt layout (middle side) found atMiddle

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
            (arithmetic [Set.sizeToList wiring.vertices, single])
            ((Set.memToList wiring.vertices found).backward isVertex)
            ((Set.memToList wiring.vertices otherFound).backward otherIsVertex)
      Both sameSide (rewrite atMiddle, otherAtMiddle, sameLight)))
