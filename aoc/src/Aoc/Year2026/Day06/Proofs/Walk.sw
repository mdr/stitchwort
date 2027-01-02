--| The walk along the top: from the corner at the top left, with the light below it behind, the
--| border goes on in exactly one way at each step, so the walk gives the top row.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Position)
import Aoc.Common.Proofs (positionExt)
import Std (DecEq, Eq, Exists, Fail, List, Nat, Set, Vec, Void)

--| Where the walk along the top came from on reaching `column`: below the corner at the start.
def behindOnTop: (column: Nat) → Position
  | Zero => { row = 1, column = 0 }
  | Succ previous => { row = 0, column = previous }

theorem topInSquare ∀ (side column: Nat) (along: column < side): InSquare side { row = 0, column } :=
  Both arithmetic along

--| The light at a position inside the square is on the border exactly when it has fewer than four
--| neighbours.
theorem borderDegree ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (position: Position)
    (arranges: Arranges wiring side light)
    (inside: InSquare side position):
    (wiring.degree (light position) < interiorDegree)
      ↔ (position.row = 0 ∨ position.column = 0 ∨ position.row + 1 = side ∨ position.column + 1 = side) :=
  let (rowIn, columnIn) := inside
  rewrite degreeAt wiring side light position arranges inside, gridNeighboursLength side position inside then
    { forward = fewer => cases then arithmetic, backward = onBorder => cases then arithmetic }

theorem nextAlongTop ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (column: Nat)
    (arranges: Arranges wiring side light)
    (wide: 3 ≤ side)
    (along: Succ column < side):
    (wiring.borderNeighbours (light { row = 0, column })).filter (!= light (behindOnTop column))
      = [light { row = 0, column = Succ column }] :=
  let (injective, _, _) := arranges
  let here: Position := { row = 0, column }
  let next: Position := { row = 0, column = Succ column }
  let hereInside := topInSquare side column arithmetic
  let nextInside := topInSquare side (Succ column) along
  let behindInside: InSquare side (behindOnTop column) := match column with
    | Zero => Both arithmetic arithmetic
    | Succ previous => Both arithmetic arithmetic
  let candidates := (wiring.neighbours (light here)).toList.filter (other => wiring.degree other < interiorDegree)
  let distinct :=
    List.distinctFilter candidates
      (!= light (behindOnTop column))
      (List.distinctFilter
        (wiring.neighbours (light here)).toList
        (other => wiring.degree other < interiorDegree)
        (Set.toListDistinct (wiring.neighbours (light here))))
  let nearNext :=
    (memNeighboursAt wiring side light here (light next) arranges hereInside).backward
      (Witness next
        (Both
          ((memGridNeighbours side here next).backward (Both (Inl (Both byComputing (Inl byComputing))) nextInside))
          byComputing))
  let nextOnBorder := (borderDegree wiring side light next arranges nextInside).backward (Inl byComputing)
  let nextNotBehind := (same: light next = light (behindOnTop column)) =>
    let equal := injective next (behindOnTop column) nextInside behindInside same
    match column with | Succ previous => arithmetic [Eq.cong Position.column equal]
  List.eqSingletonOfAll _
    (light next)
    distinct
    (List.memFilterIntro candidates
      (!= light (behindOnTop column))
      (List.memFilterIntro
        (wiring.neighbours (light here)).toList
        (other => wiring.degree other < interiorDegree)
        ((Set.memToList (wiring.neighbours (light here)) (light next)).backward nearNext)
        nextOnBorder)
      nextNotBehind)
    (other member =>
      let (inCandidates, notBehind) := List.memFilterElim candidates (!= light (behindOnTop column)) member
      let (near, fewer) :=
        List.memFilterElim
          (wiring.neighbours (light here)).toList
          (other => wiring.degree other < interiorDegree)
          inCandidates
      Exists.elim
        ((memNeighboursAt wiring side light here other arranges hereInside).forward
          ((Set.memToList (wiring.neighbours (light here)) other).forward near))
        (position found =>
          let (neighbour, at) := found
          let (adjacent, inside) := (memGridNeighbours side here position).forward neighbour
          let apart := (adjacentSteps here position).forward adjacent
          let (rowIn, columnIn) := inside
          if rowZero: position.row = 0 then
            if onward: position.column = Succ column then rewrite <- at, positionExt position next rowZero onward
            else
              match column with
                | Zero => Void.impossible (arithmetic)
                | Succ previous =>
                  let behind := positionExt position (behindOnTop (Succ previous)) rowZero arithmetic
                  Void.impossible
                    (DecEq.soundFalse other (light (behindOnTop column)) notBehind.read (rewrite <- at, behind))
          else
            match column with
              | Zero =>
                let behind := positionExt position (behindOnTop Zero) arithmetic arithmetic
                Void.impossible
                  (DecEq.soundFalse other (light (behindOnTop column)) notBehind.read (rewrite <- at, behind))
              | Succ previous =>
                let onBorder :=
                  (borderDegree wiring side light position arranges inside).forward (rewrite at then fewer.read)
                Void.impossible (cases then arithmetic)))

theorem walkAlongTop ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (steps column: Nat)
    (arranges: Arranges wiring side light)
    (wide: 3 ≤ side)
    (ends: column + steps + 1 = side):
    ∃ (lights: Vec LightId steps) => Fail.toResult (() =>
      Wiring.discoverTopRow.followBorder wiring (light (behindOnTop column)) (light { row = 0, column }) steps)
      = Ok lights
      ∧ lights.toList = (List.rangeFrom steps (Succ column)).map (other => light { row = 0, column = other }) :=
  match steps with
    | Zero => Witness [] (Both byComputing byComputing)
    | Succ fewer =>
      let step := nextAlongTop wiring side light column arranges wide arithmetic
      Exists.elim (walkAlongTop wiring side light fewer (Succ column) arranges wide arithmetic) (rest both =>
        let (restOk, restList) := both
        Witness
          [light { row = 0, column = Succ column }, ..rest]
          (Both
            (rewrite step,
                Fail.toResultThen
                  (() =>
                    Wiring.discoverTopRow.followBorder wiring
                      (light { row = 0, column })
                      (light { row = 0, column = Succ column })
                      fewer)
                  (lights => VCons (light { row = 0, column = Succ column }) lights),
                restOk)
            (rewrite restList)))
