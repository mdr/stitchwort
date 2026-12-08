--| Linear equations with coefficients in a field `k` and values in a vector space `d` over it,
--| solved together by Gauss-Jordan elimination. Pure: the constraint solver uses it
--| (`Constraint.linearSystem`), but it knows nothing of the solver. Proofs in
--| `Aoc.Common.Proofs` (Proofs/Linear.sw); design in docs/reviews/constraint-solver-review.md,
--| "Design: solving equations together".

namespace Aoc.Common
import Std (Field, List, Map, Option, VectorSpace)

--| `Σ coefficient · variable = constant`. A variable with coefficient zero takes no part.
type LinearEquation (v k d: Type) [auto ordV: Ord v] = {
  terms: Map v k,
  constant: d
}

--| The terms given, with a variable's coefficients added up when it appears more than once.
def LinearEquation.fromTerms [auto ordV: Ord v] [auto field: Field k] (terms: List (v, k)) (constant: d):
    LinearEquation v k d :=
  { terms = Map.fromListWith terms Add.add |> .filter (_ coefficient => coefficient != Add.zero), constant }

--| Each term's coefficient times its value, added up, if every variable has a value.
def LinearEquation.sum [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k]
    (equation: LinearEquation v k d) (values: Map v d):
    Option d :=
  equation.terms.foldLeft (Some Add.zero) (acc variable coefficient =>
    acc.flatMap (total => (values.get variable).map (value => total + space.scale coefficient value)))

def LinearEquation.holds [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equation: LinearEquation v k d) (assignment: Map v d):
    Bool :=
  equation.sum assignment == Some equation.constant

--| The equation with the `known` values put in, so only the other variables are left.
def LinearEquation.given [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k]
    (equation: LinearEquation v k d) (known: Map v d):
    LinearEquation v k d :=
  equation.terms.foldLeft
    ({ terms = Map.empty, constant = equation.constant }: LinearEquation v k d)
    (acc variable coefficient =>
      match known.get variable with
        | Some value => { acc | constant = acc.constant - space.scale coefficient value }
        | None => { acc | terms = acc.terms.insert variable coefficient })

--| Both sides times `factor`.
def LinearEquation.scale [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k]
    (equation: LinearEquation v k d) (factor: k):
    LinearEquation v k d :=
  { terms = equation.terms.map (coefficient => factor * coefficient), constant = space.scale factor equation.constant }

--| `equation` less `factor` times `other`: whatever satisfies both satisfies it.
def LinearEquation.minus [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k]
    (equation: LinearEquation v k d) (factor: k) (other: LinearEquation v k d):
    LinearEquation v k d :=
  {
    terms = other.terms.foldLeft equation.terms (acc variable coefficient =>
      acc.insert variable ((acc.get variable).getOrElse Add.zero - factor * coefficient))
      |> .filter (_ coefficient => coefficient != Add.zero),
    constant = equation.constant - space.scale factor other.constant
  }

--| The variable an equation is solved for, and its coefficient, which can be divided by.
type Linear.Pivot (v k: Type) [auto field: Field k] = {
  variable: v,
  coefficient: k,
  nonzero: coefficient ≠ Add.zero
}

def Linear.pivotOf [auto field: Field k] (terms: List (v, k)): Option (Linear.Pivot v k) := match terms with
  | [] => None
  | [(variable, coefficient), ..rest] =>
    if nonzero: coefficient ≠ Add.zero then Some { variable, coefficient, nonzero } else Linear.pivotOf rest

--| Adds `pending` to `solved` one equation at a time. Each solved row is keyed by its pivot, has
--| coefficient one there, and mentions no other row's pivot. `None` when an equation reduces to
--| `0 = c` with `c` not zero.
def Linear.reduce [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (solved: Map v (LinearEquation v k d)) (pending: List (LinearEquation v k d)):
    Option (Map v (LinearEquation v k d)) :=
  match pending with
    | [] => Some solved
    | [equation, ..rest] =>
      -- A solved row brings in only variables that are no row's pivot, so one pass clears them all.
      let reduced := equation.terms.foldLeft equation (acc variable _ =>
        match solved.get variable with
          | Some row => acc.minus ((acc.terms.get variable).getOrElse Add.zero) row
          | None => acc)
      match Linear.pivotOf reduced.terms.toList with
        | None => if reduced.constant == Add.zero then Linear.reduce solved rest else None
        | Some pivot =>
          let row := reduced.scale (Field.inv pivot.coefficient)
          let cleared := solved.map (other =>
            match other.terms.get pivot.variable with
              | Some coefficient => other.minus coefficient row
              | None => other)
          Linear.reduce (cleared.insert pivot.variable row) rest

--| Gauss-Jordan elimination: rows that the equations imply, each solved for its own variable in
--| terms of the variables no row is solved for. The equations with fewest terms go first, to keep
--| the rows sparse. `None` when the equations contradict each other.
def Linear.eliminate [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)):
    Option (List (LinearEquation v k d)) :=
  (Linear.reduce Map.empty (equations.sortOn (.terms.size))).map (.values)

--| The variables the equations fix, with their values; `None` when they contradict each other.
def Linear.solve [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)):
    Option (Map v d) :=
  (Linear.eliminate equations).map (rows =>
    rows.filterMap (row =>
      match row.terms.toList with
        | [(variable, coefficient)] => if coefficient == Mul.one then Some (variable, row.constant) else None
        | _ => None)
      |> .toMap)
