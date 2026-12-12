namespace Aoc.Common.Tests
import Aoc.Common (Completeness, Constraint, Inference, Linear, LinearEquation, ConstraintProblem, Values)
import Std (List, Map, Nat, Rat)

--| `Σ coefficient · variable = constant`, from whole numbers.
def equation (terms: List (Nat, Rat)) (constant: Rat): LinearEquation Nat Rat Rat :=
  LinearEquation.fromTerms terms constant

--| x + y = 4 and x - y = 2: neither alone fixes either variable.
def crossing: List (LinearEquation Nat Rat Rat) := [equation [(0, 1), (1, 1)] 4, equation [(0, 1), (1, -1)] 2]

test "elimination solves equations together" := Linear.solve crossing == Some [(0, 3), (1, 1)].toMap
test "elimination fixes nothing that's free" := Linear.solve [equation [(0, 1), (1, 1)] 4] == Some Map.empty
test "contradicting equations have no solution" :=
  Linear.solve [equation [(0, 1), (1, 1)] 4, equation [(0, 2), (1, 2)] 9] == None
test "a repeated equation changes nothing" :=
  Linear.solve [..crossing, equation [(0, 2), (1, 2)] 8] == Some [(0, 3), (1, 1)].toMap
test "a variable's terms are added up" := (equation [(0, 1), (0, -1), (1, 2)] 6).terms == [(1, 2)].toMap
test "values can be fractions" := Linear.solve [equation [(0, 2)] 1] == Some [(0, 1 / 2)].toMap

def linearProblem (constraints: List (Constraint Nat Rat)): ConstraintProblem Nat Rat :=
  { variables = [0, 1].toSet, values = _ => Unrestricted, constraints }

test "one equation at a time settles nothing here" :=
  linearProblem (crossing.map Constraint.linear) |> .deduce == Deduced Map.empty
test "the system settles both" :=
  linearProblem [Constraint.linearSystem crossing] |> .deduce == Deduced [(0, 3), (1, 1)].toMap
test "a contradiction is a conflict" :=
  linearProblem [Constraint.linearSystem [equation [(0, 1)] 1, equation [(0, 1)] 2]] |> .deduce == Conflict 0 0
test "the system's solution holds" :=
  (linearProblem [Constraint.linearSystem crossing]).solutions == Complete [[(0, 3), (1, 1)].toMap]
