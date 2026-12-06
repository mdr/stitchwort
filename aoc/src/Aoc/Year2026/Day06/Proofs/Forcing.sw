--| The layout the code makes is forced: whichever corner it finds, and whichever of its neighbours it
--| puts below it, some symmetry of the arrangement puts them there, and from then on every light is
--| the turned arrangement's.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Position)
import Aoc.Common.Proofs (positionExt)
import Std (Exists, Fail, List, Nat, Option, Set, Vec)

theorem findMapFound ∀ (xs: List a) (f: a → Option b) (y: b)
    (found: xs.findMap f = Some y):
    ∃ (x ∈ xs) => f x = Some y :=
  match e: xs.filterMap f with
    | [] => cases then (rewrite List.findMapIsHeadFilterMap xs f, e at found then cases)
    | [z, ..zs] =>
      let same: z = y := Option.someInjective (rewrite List.findMapIsHeadFilterMap xs f, e at found then found)
      (List.memFilterMap f y xs).forward (rewrite e, <- same then Inl byComputing)

theorem findMapSucceeds ∀ (xs: List a) (f: a → Option b) (x: a) (y: b)
    (member: x ∈ xs)
    (gives: f x = Some y):
    ∃ (z: b) => xs.findMap f = Some z :=
  let found := (List.memFilterMap f y xs).backward (Witness x (Both member gives))
  match e: xs.filterMap f with | [z, ..zs] => Witness z (rewrite List.findMapIsHeadFilterMap xs f, e)

--| What the corner search tries on each light.
def cornerAt (wiring: Wiring) (light: LightId): Option Corner :=
  (wiring.neighbours light).toList |> match some | [below, _] => { light, below }

theorem cornerAtSome ∀ (wiring: Wiring) (light: LightId) (corner: Corner)
    (found: cornerAt wiring light = Some corner):
    corner.light = light ∧ (∃ (other: LightId) => (wiring.neighbours light).toList = [corner.below, other]) :=
  match e: (wiring.neighbours light).toList with
    | [below, other] =>
      let same: { light, below } = corner := Option.someInjective found
      rewrite <- same then Both byComputing (Witness other byComputing)

--| In a square of side at least 3, a light has exactly two neighbours only at a corner.
theorem cornerPosition ∀ (side: Nat) (position: Position)
    (inside: InSquare side position)
    (wide: 3 ≤ side)
    (two: (gridNeighbours side position).length = 2):
    (position.row = 0 ∨ position.row + 1 = side) ∧ (position.column = 0 ∨ position.column + 1 = side) :=
  let (rowIn, columnIn) := inside
  let counted := rewrite gridNeighboursLength side position inside at two then two
  Both
    (if top: position.row = 0 then Inl top else Inr (cases then arithmetic))
    (if left: position.column = 0 then Inl left else Inr (cases then arithmetic))

theorem cornerFound ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId)
    (arranges: Arranges wiring side light)
    (wide: 3 ≤ side):
    ∃ (corner: Corner) => Fail.toResult (() => wiring.getArbitraryCorner) = Ok corner
      ∧ corner.light ∈ wiring.vertices
      ∧ (∃ (other: LightId) => (wiring.neighbours corner.light).toList = [corner.below, other]) :=
  let (_, placed, _) := arranges
  let topLeft: Position := { row = 0, column = 0 }
  let topLeftInside: InSquare side topLeft := Both arithmetic arithmetic
  let degree := calc (wiring.neighbours (light topLeft)).toList.length
    _ = wiring.degree (light topLeft) := (Set.sizeToList (wiring.neighbours (light topLeft))).flipped
    _ = (gridNeighbours side topLeft).length := degreeAt wiring side light topLeft arranges topLeftInside
    _ = 2 := rewrite gridNeighboursLength side topLeft topLeftInside then cases then arithmetic
  let isVertex := (placed (light topLeft)).backward (Witness topLeft (Both topLeftInside byComputing))
  let gives: ∃ (corner: Corner) => cornerAt wiring (light topLeft) = Some corner :=
    match e: (wiring.neighbours (light topLeft)).toList with
      | [below, _] => Witness { light = light topLeft, below } byComputing
  Exists.elim gives (corner atCorner =>
    Exists.elim
      (findMapSucceeds wiring.vertices.toList
        (cornerAt wiring)
        (light topLeft)
        corner
        ((Set.memToList wiring.vertices (light topLeft)).backward isVertex)
        atCorner)
      (found isFound =>
        Exists.elim (findMapFound wiring.vertices.toList (cornerAt wiring) found isFound) (cornerLight both =>
          let (member, atLight) := both
          let (sameLight, neighbours) := cornerAtSome wiring cornerLight found atLight
          Witness found
            (Both
              (rewrite Fail.toResultNeed "no light has exactly two neighbours, so none is a corner"
                    (wiring.vertices.toList.findMap (cornerAt wiring)),
                  isFound)
              (Both
                (rewrite sameLight then (Set.memToList wiring.vertices cornerLight).forward member)
                (rewrite sameLight then neighbours))))))

--| Some symmetry puts a corner the search found at the top left, and the neighbour it chose below it.
theorem orientCorner ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (corner: Corner) (other: LightId)
    (arranges: Arranges wiring side light)
    (wide: 3 ≤ side)
    (isVertex: corner.light ∈ wiring.vertices)
    (neighbours: (wiring.neighbours corner.light).toList = [corner.below, other]):
    ∃ (symmetry: Symmetry) => light (symmetry.apply side { row = 0, column = 0 }) = corner.light
      ∧ light (symmetry.apply side { row = 1, column = 0 }) = corner.below :=
  let (_, placed, _) := arranges
  Exists.elim ((placed corner.light).forward isVertex) (position found =>
    let (inside, atCorner) := found
    let (rowIn, columnIn) := inside
    let two := calc (gridNeighbours side position).length
      _ = wiring.degree (light position) := (degreeAt wiring side light position arranges inside).flipped
      _ = (wiring.neighbours (light position)).toList.length := Set.sizeToList (wiring.neighbours (light position))
      _ = 2 := rewrite atCorner, neighbours
    let (rowEnd, columnEnd) := cornerPosition side position inside wide two
    let nearBelow :=
      (Set.memToList (wiring.neighbours corner.light) corner.below).forward (rewrite neighbours then Inl byComputing)
    Exists.elim
      ((memNeighboursAt wiring side light position corner.below arranges inside).forward
        (rewrite atCorner then nearBelow))
      (next both =>
        let (member, atBelow) := both
        let (adjacent, nextInside) := (memGridNeighbours side position next).forward member
        let apart := (adjacentSteps position next).forward adjacent
        let (nextRowIn, nextColumnIn) := nextInside
        let symmetry: Symmetry := {
          transposed = next.column != position.column,
          rowsReversed = position.row != 0,
          columnsReversed = position.column != 0
        }
        let atTopLeft: symmetry.apply side { row = 0, column = 0 } = position :=
          positionExt _ _ (cases then arithmetic) (cases then arithmetic)
        let atNext: symmetry.apply side { row = 1, column = 0 } = next :=
          positionExt _ _ (cases then arithmetic) (cases then arithmetic)
        Witness symmetry (Both (rewrite atTopLeft, atCorner) (rewrite atNext, atBelow))))

theorem placedTopRow ∀ (light: Position → LightId) (side: Nat) (lights: List LightId)
    (listed: lights = rowOf light side 0):
    PlacedDownTo light side 0 lights.toSet :=
  other =>
    {
      forward = member =>
        Exists.elim
          (List.memMapElim
            (column => light { row = 0, column })
            other
            (List.rangeFrom side 0)
            (rewrite <- listed then (Set.containsFromListIff lights other).forward member))
          (column found =>
            let (columnIn, at) := found
            Witness { row = 0, column }
              (Both arithmetic (Both (arithmetic [List.memRangeFrom column side 0 columnIn]) at))),
      backward = found =>
        Exists.elim found (position both =>
          let (above, columnIn, at) := both
          (Set.containsFromListIff lights other).backward
            (rewrite listed,
                <- at,
                positionExt position { row = 0, column = position.column } arithmetic byComputing then
              List.memMap
                (List.rangeFrom side 0)
                position.column
                (List.memRangeFromIntro position.column side 0 arithmetic columnIn)
                (column => light { row = 0, column })))
    }

--| With the corner the search finds at the top left and the light it chose below it, the code lays
--| out exactly the arrangement's rows.
theorem layOutForced ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (corner: Corner)
    (arranges: Arranges wiring side light)
    (wide: 3 ≤ side)
    (found: Fail.toResult (() => wiring.getArbitraryCorner) = Ok corner)
    (atCorner: light { row = 0, column = 0 } = corner.light)
    (atBelow: light { row = 1, column = 0 } = corner.below):
    ∃ (grid: Grid side) => Fail.toResult (() => layOut wiring side) = Ok grid
      ∧ grid.toList.map Vec.toList = (List.rangeFrom side 0).map (rowOf light side) :=
  match side with
    | Succ last => Exists.elim (walkAlongTop wiring (Succ last) light last 0 arranges wide arithmetic) (lights walked =>
      let (walkOk, walkList) := walked
      let top: Row (Succ last) := VCons (light { row = 0, column = 0 }) lights
      let topList: top.toList = rowOf light (Succ last) 0 := rewrite walkList
      Exists.elim
        (rowsBelowFrom wiring
          (Succ last)
          light
          last
          0
          top
          top.toList.toSet
          arranges
          arithmetic
          topList
          (placedTopRow light (Succ last) top.toList topList))
        (rows below =>
          let (rowsOk, rowsList) := below
          Witness
            (VCons top rows)
            (Both
              (rewrite Fail.toResultThen (() => wiring.getArbitraryCorner) (corner =>
                    let made: Row (Succ last) := VCons corner.light (walkOn wiring corner.below corner.light last)
                    VCons made (rowsBelow wiring made made.toList.toSet last)),
                  found,
                  <- atCorner,
                  <- atBelow,
                  Fail.toResultThen
                    (() =>
                      (VCons
                        (light { row = 0, column = 0 })
                        (walkOn wiring (light { row = 1, column = 0 }) (light { row = 0, column = 0 }) last): Row
                        (Succ last)))
                    (top => VCons top (rowsBelow wiring top top.toList.toSet last)),
                  Fail.toResultThen
                    (() => walkOn wiring (light { row = 1, column = 0 }) (light { row = 0, column = 0 }) last)
                    (lights => (VCons (light { row = 0, column = 0 }) lights: Row (Succ last))),
                  walkOk,
                  Fail.toResultThen (() => rowsBelow wiring top top.toList.toSet last) (rows => VCons top rows),
                  rowsOk)
              (rewrite topList, rowsList))))
