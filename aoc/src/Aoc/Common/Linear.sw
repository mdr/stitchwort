--| Linear equations over rationals, solved together by Gauss-Jordan elimination. Pure: the
--| constraint solver uses it (`Constraint.linearSystem`), but it knows nothing of the solver.
--| A prototype, not yet proved (docs/reviews/constraint-solver-review.md, "Design: solving
--| equations together").

namespace Aoc.Common
import Std (CommutativeRing, List, Map, Option, Rat)

--| Values linear equations can be over: they add, subtract and scale by rationals, as points in
--| the plane do: `+`, `-` and prefix `-` through the parent `Neg` (and its parents `Sub` and
--| `Add`, which bring the abelian group laws), and the four laws of scaling by a rational.
interface VectorSpace (d: Type) = {
  neg: Neg d,
  scale: Rat → d → d,
  scaleOne: ∀ (x: d) => scale 1 x = x,
  scaleMul: ∀ (p q: Rat) (x: d) => scale (p * q) x = scale p (scale q x),
  scaleAdd: ∀ (p: Rat) (x y: d) => scale p (Add.add x y) = Add.add (scale p x) (scale p y),
  addScale: ∀ (p q: Rat) (x: d) => scale (p + q) x = Add.add (scale p x) (scale q x)
}

instance VectorSpace.instRat: VectorSpace Rat := {
  neg = Rat.instNeg,
  scale = Rat.mul,
  scaleOne = Rat.oneMul,
  scaleMul = p q x => Rat.mulAssoc p q x,
  scaleAdd = Rat.mulAdd,
  addScale = p q x => CommutativeRing.addMul p q x
}

--| `Σ coefficient · variable = constant`. A variable with coefficient zero takes no part.
type LinearEquation (v d: Type) [auto ordV: Ord v] = {
  terms: Map v Rat,
  constant: d
}

--| The terms given, with a variable's coefficients added up when it appears more than once.
def LinearEquation.fromTerms [auto ordV: Ord v] (terms: List (v, Rat)) (constant: d): LinearEquation v d :=
  { terms = Map.fromListWith terms Rat.add |> .filter (_ coefficient => coefficient != 0), constant }

--| Each term's coefficient times its value, added up, if every variable has a value.
def LinearEquation.sum [auto ordV: Ord v] [auto space: VectorSpace d] (equation: LinearEquation v d) (values: Map v d):
    Option d :=
  equation.terms.foldLeft (Some Add.zero) (acc variable coefficient =>
    acc.flatMap (total => (values.get variable).map (value => total + space.scale coefficient value)))

def LinearEquation.holds [auto ordV: Ord v] [auto ordD: Ord d] [auto space: VectorSpace d]
    (equation: LinearEquation v d) (assignment: Map v d):
    Bool :=
  equation.sum assignment == Some equation.constant

--| The equation with the `known` values put in, so only the other variables are left.
def LinearEquation.given [auto ordV: Ord v] [auto space: VectorSpace d] (equation: LinearEquation v d) (known: Map v d):
    LinearEquation v d :=
  equation.terms.foldLeft
    ({ terms = Map.empty, constant = equation.constant }: LinearEquation v d)
    (acc variable coefficient =>
      match known.get variable with
        | Some value => { acc | constant = acc.constant - space.scale coefficient value }
        | None => { acc | terms = acc.terms.insert variable coefficient })

--| Both sides times `factor`.
def LinearEquation.scale [auto ordV: Ord v] [auto space: VectorSpace d] (equation: LinearEquation v d) (factor: Rat):
    LinearEquation v d :=
  { terms = equation.terms.map (coefficient => factor * coefficient), constant = space.scale factor equation.constant }

--| `equation` less `factor` times `other`: whatever satisfies both satisfies it.
def LinearEquation.minus [auto ordV: Ord v] [auto space: VectorSpace d] (equation: LinearEquation v d)
    (factor: Rat) (other: LinearEquation v d):
    LinearEquation v d :=
  {
    terms = other.terms.foldLeft equation.terms (acc variable coefficient =>
      acc.insert variable ((acc.get variable).getOrElse 0 - factor * coefficient))
      |> .filter (_ coefficient => coefficient != 0),
    constant = equation.constant - space.scale factor other.constant
  }

--| The variable an equation is solved for, and its coefficient, which can be divided by.
type Linear.Pivot (v: Type) = {
  variable: v,
  coefficient: Rat,
  nonzero: coefficient ≠ Rat.zero
}

def Linear.pivotOf (terms: List (v, Rat)): Option (Linear.Pivot v) := match terms with
  | [] => None
  | [(variable, coefficient), ..rest] =>
    if nonzero: coefficient ≠ Rat.zero then Some { variable, coefficient, nonzero } else Linear.pivotOf rest

--| Adds `pending` to `solved` one equation at a time. Each solved row is keyed by its pivot, has
--| coefficient one there, and mentions no other row's pivot. `None` when an equation reduces to
--| `0 = c` with `c` not zero.
def Linear.reduce [auto ordV: Ord v] [auto ordD: Ord d] [auto space: VectorSpace d]
    (solved: Map v (LinearEquation v d)) (pending: List (LinearEquation v d)):
    Option (Map v (LinearEquation v d)) :=
  match pending with
    | [] => Some solved
    | [equation, ..rest] =>
      -- A solved row brings in only variables that are no row's pivot, so one pass clears them all.
      let reduced := equation.terms.foldLeft equation (acc variable _ =>
        match solved.get variable with
          | Some row => acc.minus ((acc.terms.get variable).getOrElse 0) row
          | None => acc)
      match Linear.pivotOf reduced.terms.toList with
        | None => if reduced.constant == Add.zero then Linear.reduce solved rest else None
        | Some pivot =>
          let row := reduced.scale pivot.coefficient.inv
          let cleared := solved.map (other =>
            match other.terms.get pivot.variable with
              | Some coefficient => other.minus coefficient row
              | None => other)
          Linear.reduce (cleared.insert pivot.variable row) rest

--| Gauss-Jordan elimination: rows that the equations imply, each solved for its own variable in
--| terms of the variables no row is solved for. The equations with fewest terms go first, to keep
--| the rows sparse. `None` when the equations contradict each other.
def Linear.eliminate [auto ordV: Ord v] [auto ordD: Ord d]
    [auto space: VectorSpace d] (equations: List (LinearEquation v d)):
    Option (List (LinearEquation v d)) :=
  (Linear.reduce Map.empty (equations.sortOn (.terms.size))).map (.values)

--| The variables the equations fix, with their values; `None` when they contradict each other.
def Linear.solve [auto ordV: Ord v] [auto ordD: Ord d]
    [auto space: VectorSpace d] (equations: List (LinearEquation v d)):
    Option (Map v d) :=
  (Linear.eliminate equations).map (rows =>
    rows.filterMap (row =>
      match row.terms.toList with
        | [(variable, coefficient)] => if coefficient == 1 then Some (variable, row.constant) else None
        | _ => None)
      |> .toMap)
