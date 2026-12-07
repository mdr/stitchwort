namespace Aoc.Common.Tests
import Aoc.Common (Completeness, Constraint, Inference, Linear, LinearEquation, Problem, Values)
import Std (Int, List, Map, Nat, Rat)

def rat (n: Int): Rat := Rat.ofInt n

--| `Σ coefficient · variable = constant`, from whole numbers.
def equation (terms: List (Nat, Int)) (constant: Int): LinearEquation Nat Rat :=
  LinearEquation.fromTerms (terms.map ((variable, coefficient) => (variable, rat coefficient))) (rat constant)

--| x + y = 4 and x - y = 2: neither alone fixes either variable.
def crossing: List (LinearEquation Nat Rat) := [equation [(0, 1), (1, 1)] 4, equation [(0, 1), (1, -1)] 2]

test "elimination solves equations together" := Linear.solve crossing == Some [(0, rat 3), (1, rat 1)].toMap
test "elimination fixes nothing that's free" := Linear.solve [equation [(0, 1), (1, 1)] 4] == Some Map.empty
test "contradicting equations have no solution" :=
  Linear.solve [equation [(0, 1), (1, 1)] 4, equation [(0, 2), (1, 2)] 9] == None
test "a repeated equation changes nothing" :=
  Linear.solve [..crossing, equation [(0, 2), (1, 2)] 8] == Some [(0, rat 3), (1, rat 1)].toMap
test "a variable's terms are added up" := (equation [(0, 1), (0, -1), (1, 2)] 6).terms == [(1, rat 2)].toMap
test "values can be fractions" := Linear.solve [equation [(0, 2)] 1] == Some [(0, Rat.fraction (n := 1) (d := 2))].toMap

def linearProblem (constraints: List (Constraint Nat Rat)): Problem Nat Rat :=
  { variables = [0, 1], values = _ => Unrestricted, constraints }

test "one equation at a time settles nothing here" :=
  linearProblem (crossing.map Constraint.linear) |> .deduce |> matches | Deduced known => known.isEmpty
test "the system settles both" :=
  linearProblem [Constraint.linearSystem crossing]
    |> .deduce
    |> matches | Deduced known => known == [(0, rat 3), (1, rat 1)].toMap
test "a contradiction is a conflict" :=
  linearProblem [Constraint.linearSystem [equation [(0, 1)] 1, equation [(0, 1)] 2]]
    |> .deduce
    |> matches | Conflict _ 0
test "the system's solution holds" :=
  (linearProblem [Constraint.linearSystem crossing]).solutions == Complete [[(0, rat 3), (1, rat 1)].toMap]
