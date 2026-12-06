--| A layout seen as a function from positions to lights, and what it says about each light's wires:
--| its neighbours are the lights next to it, so its degree is how many positions are next to it.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Position)
import Std (Exists, Iff, List, Nat, Set, UndirectedGraph)

--| `light` lays the wiring out on the square of this side: a different light at each position in it,
--| exactly the wiring's lights placed, and two wired together exactly when their positions are adjacent.
def Arranges (wiring: Wiring) (side: Nat) (light: Position → LightId): Prop :=
  (∀ (position other: Position) => InSquare side position
    → InSquare side other
    → light position = light other
    → position = other)
    ∧ (∀ (vertex: LightId) => vertex ∈ wiring.vertices
      ↔ (∃ (position: Position) => InSquare side position ∧ light position = vertex))
    ∧ (∀ (position other: Position) => InSquare side position
      → InSquare side other
      → (wiring.Adjacent (light position) (light other) ↔ Adjacent position other))

--| Turning or flipping an arrangement leaves one.
theorem arrangesApply ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (symmetry: Symmetry)
    (arranges: Arranges wiring side light):
    Arranges wiring side (position => light (symmetry.apply side position)) :=
  let (injective, placed, wired) := arranges
  (
    position other inside otherInside same =>
      applyInjective symmetry side position other inside otherInside
        (injective _ _
          (applyInSquare symmetry side position inside)
          (applyInSquare symmetry side other otherInside)
          same),
    vertex =>
      {
        forward = isVertex =>
          Exists.elim ((placed vertex).forward isVertex) (position found =>
            let (inside, at) := found
            Witness
              (symmetry.undo side position)
              (Both
                (undoInSquare symmetry side position inside)
                (rewrite applyUndo symmetry side position inside then at))),
        backward = found =>
          Exists.elim found (position both =>
            let (inside, at) := both
            (placed vertex).backward
              (Witness (symmetry.apply side position) (Both (applyInSquare symmetry side position inside) at)))
      },
    position other inside otherInside =>
      Iff.trans
        (wired _ _ (applyInSquare symmetry side position inside) (applyInSquare symmetry side other otherInside))
        (adjacentApply symmetry side position other inside otherInside)
  )

--| A light's neighbour is a light of the wiring.
theorem neighbourIsVertex ∀ (wiring: Wiring) (vertex other: LightId)
    (near: other ∈ wiring.neighbours vertex):
    other ∈ wiring.vertices :=
  (UndirectedGraph.mem wiring other).backward
    (UndirectedGraph.memOfNeighbour wiring other vertex (UndirectedGraph.adjacentSymmetric wiring vertex other near))

--| The neighbours of the light at a position are the lights at the positions next to it.
theorem memNeighboursAt ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (position: Position) (other: LightId)
    (arranges: Arranges wiring side light)
    (inside: InSquare side position):
    other ∈ wiring.neighbours (light position)
      ↔ (∃ (next: Position) => next ∈ gridNeighbours side position ∧ light next = other) :=
  let (injective, placed, wired) := arranges
  {
    forward = near =>
      Exists.elim ((placed other).forward (neighbourIsVertex wiring (light position) other near)) (next found =>
        let (nextInside, at) := found
        let adjacent := (wired position next inside nextInside).forward (rewrite at then near)
        Witness next (Both ((memGridNeighbours side position next).backward (Both adjacent nextInside)) at)),
    backward = found =>
      Exists.elim found (next both =>
        let (member, at) := both
        let (adjacent, nextInside) := (memGridNeighbours side position next).forward member
        rewrite <- at then (wired position next inside nextInside).backward adjacent)
  }

--| Lists with no repeats and the same members are as long as each other.
theorem sameMembersLength ∀ [auto eq: DecEq a] (xs ys: List a)
    (distinct: List.Distinct xs)
    (otherDistinct: List.Distinct ys)
    (same: ∀ (x: a) => x ∈ xs ↔ x ∈ ys):
    xs.length = ys.length :=
  arithmetic [
    List.distinctLength xs ys distinct (x member => (same x).forward member),
    List.distinctLength ys xs otherDistinct (x member => (same x).backward member)
  ]

--| A light has as many neighbours as its position has positions next to it in the square.
theorem degreeAt ∀ (wiring: Wiring) (side: Nat) (light: Position → LightId) (position: Position)
    (arranges: Arranges wiring side light)
    (inside: InSquare side position):
    wiring.degree (light position) = (gridNeighbours side position).length :=
  let (injective, _, _) := arranges
  let nextInside := (next: Position) (member: next ∈ gridNeighbours side position) =>
    ((memGridNeighbours side position next).forward member).right
  let lights := (gridNeighbours side position).map light
  let lightsDistinct :=
    List.distinctMapOn light
      (gridNeighbours side position)
      (gridNeighboursDistinct side position)
      (next other member otherMember same =>
        injective next other (nextInside next member) (nextInside other otherMember) same)
  let same := (other: LightId) =>
    Iff.trans
      (Set.memToList (wiring.neighbours (light position)) other)
      (Iff.trans (memNeighboursAt wiring side light position other arranges inside) {
        forward = found =>
          Exists.elim [goal := other ∈ (gridNeighbours side position).map light] found (next both =>
            rewrite <- both.right then List.memMap (gridNeighbours side position) next both.left light),
        backward = member => List.memMapElim light other (gridNeighbours side position) member
      })
  calc wiring.degree (light position)
    _ = (wiring.neighbours (light position)).toList.length := Set.sizeToList (wiring.neighbours (light position))
    _ = lights.length :=
      sameMembersLength _ lights (Set.toListDistinct (wiring.neighbours (light position))) lightsDistinct same
    _ = (gridNeighbours side position).length := List.lengthMap (gridNeighbours side position) light
