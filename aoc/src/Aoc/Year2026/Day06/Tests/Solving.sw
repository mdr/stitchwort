--| Prototype: part 1's layout from the constraint solver in `Aoc.Common`, checked against `layOut`'s.

namespace Aoc.Year2026.Day06.Tests
import Aoc.Year2026.Day06 (..)
import Aoc.Common (Completeness, Constraint, Position, ConstraintProblem, Propagator, Uniqueness, Values)
import Std (Fail, IO, Map, Nat, Result, Set, Text)

--| Lights go where their wire count fits: a corner has two, a border position three, the inside
--| four. Wired lights are next to each other, no two share a position, and the corner and the
--| light below it are fixed, as `layOut` places them.
@[allow "to-set-to-list"] -- deduplicates the pairs and fixes their order
def Wiring.layoutProblem (wiring: Wiring) (side: Nat): {Fail} ConstraintProblem LightId Position :=
  let corner := wiring.getArbitraryCorner
  let positions := [for row in 0 ..< side, column in 0 ..< side => { row, column }]
  def borders (position: Position): Nat :=
    [position.row, position.column].count (index => index == 0 || index + 1 == side)
  let byWires :=
    [ for wires in 0 ..< interiorDegree + 1 =>
      positions.filter (position => borders position + wires == interiorDegree) |> .toSet ]
  let values := (light: LightId) => Among ((byWires.get (wiring.degree light)).getOrElse Set.empty)
  let lights := wiring.vertices.toList
  let neighboursOf := (position: Position) => (gridNeighbours side position).toSet
  let wires :=
    [ for light in lights,
          other in (wiring.neighbours light).toList,
          if light.value < other.value =>
      Constraint.link light other (one nearby => nearby ∈ neighboursOf one) [Propagator.byNeighbours neighboursOf] ]
  -- Two lights wired to the same light are the ones that could take each other's place.
  let rivals :=
    lights.flatMap (light => (wiring.neighbours light).toList.pairs)
      |> .toSet
      |> .toList
      |> .map (match | (first, second) => Constraint.different first second)
  {
    variables = lights.toSet,
    values,
    constraints = [
      Constraint.is corner.light { row = 0, column = 0 },
      Constraint.is corner.below { row = 1, column = 0 },
      ..wires,
      ..rivals,
      (Constraint.allDifferent lights).checkOnly
    ]
  }

def solvedLayout (wiring: Wiring) (side: Nat): {Fail} Map LightId Position :=
  match (wiring.layoutProblem side).only with
    | Complete (OneSolution layout) => layout
    | Complete (SeveralSolutions _ _) => Fail.fail "the wires fit more than one layout"
    | Complete NoSolution => Fail.fail "the wires fit no layout"
    | Unbounded _ _ => Fail.fail "some lights have no positions to try"

def agreesWithLayOut (input: Text): Result Bool Text := Fail.toResult (() =>
  let wiring := (parseManual input).toWiring
  let side := wiring.getSquare.side
  let layout := (layOut wiring side).toLayout
  let solved := solvedLayout wiring side
  solved.size == layout.size && layout.toList.all ((position, light) => solved.get light == Some position))

test "the solver lays out the example as layOut does" := agreesWithLayOut example == Ok True

def solvingMain(): {IO, Fail} () :=
  IO.print "solver agrees on the real input: ${agreesWithLayOut inputManual == Ok True}"

def layOutMain(): {IO, Fail} () :=
  let wiring := (parseManual inputManual).toWiring
  let side := wiring.getSquare.side
  IO.print "layOut placed ${(layOut wiring side).toLayout.size} lights"

def solverMain(): {IO, Fail} () :=
  let wiring := (parseManual inputManual).toWiring
  IO.print "the solver placed ${(solvedLayout wiring wiring.getSquare.side).size} lights"
