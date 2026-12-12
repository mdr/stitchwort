--| The constraint solver (docs/proposals/array-solver.md, D4051): give each variable one of its
--| values so that every constraint holds. A constraint is a value the solver runs, not a case it
--| knows about: it names the variables it mentions and says when a complete assignment satisfies
--| it, and its propagators say which candidates to prune on the way. Problems are written in their
--| own terms: variables are positions or names, and solutions are maps. Inside, the solver numbers
--| the variables once, through a `Graph.Index` (the problem's own, such as `grid.index`, or one it
--| builds), and keeps every variable's candidates in an array cell. Search changes that one store
--| in place and undoes its changes from a trail when it backtracks; `searchCopy` is the same search
--| carrying on from a saved store instead, the reference the proofs (`Aoc.Common.Proofs`) are
--| stated for.

namespace Aoc.Common
import Std (Array, DecEq, Eq, Field, Graph, List, Map, Nat, Option, Result, Set, VectorSpace, Void)

--| A complete assignment: a value for every variable.
type Assignment (v d: Type) [auto ordV: Ord v] = Map v d

--| The values a variable may take: some, or any value of its type.
type Values (d: Type) [auto ordD: Ord d] =
  | Among (candidates: Set d)
  | Unrestricted

--| Candidates to rule out: those in `values`, those not in `values`, or those `keep` rejects.
--| `Keep` costs the size of `values`, `KeepWhere` the variable's candidate count. A variable with
--| no finite candidates yet is narrowed only by `Keep`: the others are told what to remove, and
--| leaving a value in is always sound.
type Pruning (v d: Type) [auto ordD: Ord d] =
  | Remove (variable: v) (values: Set d)
  | Keep (variable: v) (values: Set d)
  | KeepWhere (variable: v) (keep: d → Bool)

--| Which changes to a propagator's variables are worth running it again for: one becoming
--| settled, or any narrowing.
type Wake = | WhenSettled | WhenNarrowed

--| One way to solve an equation: `target`'s value from the values of `sources`, in order; `None`
--| when no value fits.
type Deduction (v d: Type) = {
  target: v,
  sources: List v,
  value: List d → Option d
}

--| What propagation alone settles: every settled variable's value, or a variable left no value,
--| with the constraint that emptied it, by its place in the problem.
type Inference (v d: Type) [auto ordV: Ord v] =
  | Deduced (known: Assignment v d)
  | Conflict (variable: v) (constraint: Nat)

--| How search ended: `Complete` when it stopped, with its result, `Unbounded` when it reached
--| variables it had no finite candidates to try, with the solutions it found elsewhere. Under a
--| limit, `Complete` can mean the limit was reached: it is every solution only if fewer than the
--| limit were found.
type Completeness (v d r: Type) [auto ordV: Ord v] =
  | Complete (result: r)
  | Unbounded (variables: Set v) (found: List (Assignment v d))

def Completeness.map [auto ordV: Ord v] (completeness: Completeness v d r) (f: r → s): Completeness v d s :=
  match completeness with
    | Complete result => Complete (f result)
    | Unbounded variables found => Unbounded variables found

--| The solutions search found, whether or not it finished.
def Completeness.found [auto ordV: Ord v] (completeness: Completeness v d (List (Assignment v d))):
    List (Assignment v d) :=
  match completeness with
    | Complete found => found
    | Unbounded _ found => found

--| Whether a problem has no solution, exactly one, or more: then the first two found.
type Uniqueness (a: Type) =
  | NoSolution
  | OneSolution (solution: a)
  | SeveralSolutions (first: a) (second: a)

--| A numbered variable's cell: `Open` while it has no finite candidates, else `Within` them.
--| `Absent` is a number that isn't a variable's, such as an obstructed tile under `grid.index`.
type Cell (d: Type) [auto ordD: Ord d] =
  | Absent
  | Open
  | Within (candidates: Set d)

--| Every variable's candidates, by its number under `index`. Propagators read it through
--| `candidates`, `count`, `value` and `allows`, and change it only through prunings, so
--| candidates only ever shrink. `unbounded` counts the `Open` cells and `size` the candidates
--| of the others: together they measure how much is left to decide. `trail` holds each
--| overwritten cell, newest first, with its number, and `logged` is its length, so that
--| `undoTo` can put a marked store back.
type Store (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  index: Graph.Index v,
  cells: Array (Cell d),
  unbounded: Nat,
  size: Nat,
  trail: List (Nat, Cell d),
  logged: Nat
}

--| What a pruning did to the store: nothing, narrowed a variable, or would have left it no
--| candidate (and so wrote nothing).
type Narrowing = | Unchanged | Narrowed | Emptied

--| How a propagator reads what changed: not at all, or told the variables in its constraint's
--| scope that changed since it last ran (all of them on its first run). The agenda keeps what
--| changed only for `OfChanged` propagators.
type Narrow (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] =
  | Whole (narrow: Store v d → List (Pruning v d))
  | OfChanged (narrow: Store v d → Set v → List (Pruning v d))

--| One way to enforce a constraint early. Its prunings must keep every assignment within the
--| store that satisfies the constraint's `holds` within the store after them, whatever it is told
--| changed; it may prune only variables in the scope. What changed, `wake` and the order
--| propagators run in decide only how much is pruned.
type Propagator (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  wake: Wake,
  narrow: Narrow v d
}

--| What must hold, and the propagators that enforce it before every variable is settled. `holds`
--| should read only the variables in `scope`, and alone decides what a solution is; with no
--| propagators, the constraint is only checked once every variable is settled.
type Constraint (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  scope: List v,
  holds: Assignment v d → Bool,
  propagators: List (Propagator v d)
}

--| A constraint naming a variable outside `variables` should never hold, so such a problem has
--| no solutions. `index` numbers the variables for the store: a grid day passes `grid.index`, so
--| a number is arithmetic. If it leaves a variable without a number, the solver numbers them
--| itself instead, so the index never changes what the problem means.
type ConstraintProblem (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  variables: List v,
  values: v → Values d,
  constraints: List (Constraint v d),
  index: Graph.Index v := Graph.Index.none
}

--| Which variable search branches on: the unsettled one with the fewest candidates, or the first
--| of `variables` still unsettled, with more than one candidate, then the fewest for the rest.
--| Search branches only on unsettled variables, so any order finds the same solutions.
type Branching (v: Type) = | FewestCandidates | InOrder (variables: List v)

--| Runs a propagator, telling it what changed if it reads that.
def Propagator.run [auto ordV: Ord v] [auto ordD: Ord d] (propagator: Propagator v d)
    (store: Store v d) (changed: Set v):
    List (Pruning v d) :=
  match propagator.narrow with
    | Whole narrow => narrow store
    | OfChanged narrow => narrow store changed

-- Numbering

--| `variable`'s number in `numbers`, if `names` has it back at that number.
def numberIn [auto ordV: Ord v] (names: Array v) (numbers: Map v Nat) (variable: v): Option Nat :=
  (numbers.get variable).flatMap (number =>
    (names.get number).flatMap (name => if name == variable then Some number else None))

--| A number `numberIn` gives decodes to the variable: `indexOf`'s `roundTrip`.
theorem numberInRoundTrip ∀ [auto ordV: Ord v] (names: Array v) (numbers: Map v Nat) (variable: v) (number: Nat)
    (numbered: numberIn names numbers variable = Some number):
    names.get number = Some variable :=
  match got: numbers.get variable with
    | Some first =>
      match at: names.get first with
        | Some name =>
          match same: name == variable with
            | True =>
              let one: first = number := Option.someInjective numbered
              rewrite <- one, at, DecEq.sound same

--| A number `numberIn` gives is below the array's size: `indexOf`'s `below`.
theorem numberInBelow ∀ [auto ordV: Ord v] (names: Array v) (numbers: Map v Nat) (variable: v) (number: Nat)
    (numbered: numberIn names numbers variable = Some number):
    number < names.size :=
  if lt: number < names.size then lt
  else
    let past := Array.getPast names number (Nat.leOfNotLt number names.size lt)
    Void.impossible
      (Option.noneNotSome variable (Eq.trans past.flipped (numberInRoundTrip names numbers variable number numbered)))

--| Numbers `variables` from 0 in their order, each once.
def indexOf [auto ordV: Ord v] (variables: List v): Graph.Index v :=
  let distinct := variables.unique
  let names := distinct.toArray
  let numbers := distinct.withIndex.map ((number, variable) => (variable, number)) |> .toMap
  {
    size = names.size,
    number = numberIn names numbers,
    decode = names.get,
    below = variable number numbered => numberInBelow names numbers variable number numbered,
    roundTrip = variable number numbered => numberInRoundTrip names numbers variable number numbered
  }

--| The problem's index if it numbers every variable, else one numbering them in order.
def ConstraintProblem.numbering [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d): Graph.Index v :=
  if problem.variables.all (variable => (problem.index.number variable).isSome) then problem.index
  else indexOf problem.variables

-- Reading the store

def Store.cell [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Cell d :=
  match store.index.number variable with
    | Some number => store.cells.getOr number Absent
    | None => Absent

--| Whether `variable` is one of the store's: it has a cell that isn't `Absent`.
def Store.has [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Bool :=
  match store.cell variable with
    | Absent => False
    | _ => True

--| `variable` is one of the store's: a cell other than `Absent` (P6 of
--| docs/reviews/SW-6614-array-solver-statements.md).
def Store.Has [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Prop := store.has variable = True

--| `None` while the variable has no finite candidates, or isn't one of the store's.
def Store.candidates [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Option (Set d) :=
  match store.cell variable with
    | Within candidates => Some candidates
    | _ => None

--| `None` while the variable has no finite candidates, or isn't one of the store's.
def Store.count [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Option Nat :=
  match store.cell variable with
    | Within candidates => Some candidates.size
    | _ => None

--| The variable's value, once it has a single candidate.
def Store.value [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Option d :=
  match store.cell variable with
    | Within candidates => if candidates.size == 1 then candidates.min else None
    | _ => None

--| Whether the variable may still take `value`: what "an assignment within the store" means.
def Store.allows [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v) (value: d): Bool :=
  match store.cell variable with
    | Within candidates => value ∈ candidates
    | Open => True
    | Absent => False

-- The store's invariant, which the proofs (`Aoc.Common.Proofs`) show every store the
-- solver makes keeps.

def Cell.unboundedOf [auto ordD: Ord d] (cell: Cell d): Nat := match cell with
  | Open => 1
  | _ => 0

def Cell.sizeOf [auto ordD: Ord d] (cell: Cell d): Nat := match cell with
  | Within candidates => candidates.size
  | _ => 0

--| `unbounded` counts the `Open` cells, and `size` the candidates of the `Within` ones.
def Store.Counted [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d): Prop :=
  store.unbounded = store.cells.toList.sumBy Cell.unboundedOf ∧ store.size = store.cells.toList.sumBy Cell.sizeOf

--| A cell for every number of the index, a cell other than `Absent` only at a number some
--| variable has, and the counters right. In a problem's store, the variables with a cell other
--| than `Absent` are exactly the problem's (`Aoc.Common.Proofs.ConstraintProblem.storeHas`).
type Store.WellFormed (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d): Prop = {
  sized: store.cells.size = store.index.size,
  numbered: ∀ (number: Nat) (cell: Cell d) => store.cells.get number = Some cell
    → cell ≠ Absent
    → ∃ (x: v) => store.index.number x = Some number,
  counted: store.Counted
}

--| The variables propagation settled, with their values.
def Store.settled [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variables: List v): Assignment v d :=
  variables.filterMap (variable => (store.value variable).map (value => (variable, value))) |> .toMap

-- Changing the store

--| The candidates a cell keeps under a pruning, a subset of its own, or `None` when the pruning
--| leaves it as it is: on an `Absent` cell, and on an `Open` one unless it is `Keep`, since
--| leaving a value in is always sound.
def Pruning.keeps [auto ordV: Ord v] [auto ordD: Ord d] (pruning: Pruning v d) (cell: Cell d): Option (Set d) :=
  match pruning, cell with
    | _, Absent => None
    | Keep _ values, Within candidates => Some (values.filter (∈ candidates))
    | Keep _ values, Open => Some values
    | KeepWhere _ keep, Within candidates => Some (candidates.filter keep)
    | Remove _ values, Within candidates =>
      if values.any (∈ candidates) then Some (candidates.difference values) else None
    | _, Open => None

--| The store after one pruning, and what it did. A pruning that would leave its variable no
--| candidate writes nothing, nor does one that keeps every candidate, or names a variable that
--| isn't the store's. A write logs the cell it overwrites on the trail.
-- The cells are read and written under one match on the store: an array read from a store the
-- caller still holds would be shared at the write, and copied.
def Store.step [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pruning: Pruning v d):
    (Store v d, Narrowing) :=
  match store.index.number pruning.variable with
    | None => (store, Unchanged)
    | Some number =>
      match store with
        | { index, cells, unbounded, size, trail, logged } =>
          let old := cells.getOr number Absent
          let same: Store v d := { index, cells, unbounded, size, trail, logged }
          match pruning.keeps old with
            | None => (same, Unchanged)
            | Some kept =>
              if kept.isEmpty then (same, Emptied)
              else
                match old with
                  | Within before =>
                    if kept.size == before.size then (same, Unchanged)
                    else
                      (
                        {
                          index,
                          cells = cells.set number (Within kept),
                          unbounded,
                          size = size - (before.size - kept.size),
                          trail = [(number, old), ..trail],
                          logged = logged + 1
                        },
                        Narrowed
                      )
                  | Open => (
                    {
                      index,
                      cells = cells.set number (Within kept),
                      unbounded = unbounded - 1,
                      size = size + kept.size,
                      trail = [(number, old), ..trail],
                      logged = logged + 1
                    },
                    Narrowed
                  )
                  | Absent => (same, Unchanged)

--| `None` when the pruning leaves the variable no candidate.
def Store.apply [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pruning: Pruning v d): Option (Store v d) :=
  match store.step pruning with
    | (_, Emptied) => None
    | (next, _) => Some next

--| The store after the prunings, and the variables they narrowed, newest first; or, from the
--| first pruning that would leave its variable no candidate, the store as it was then and that
--| variable. Search undoes the writes from the trail either way.
def Store.applyAllKeeping [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v := []):
    (Store v d, Result (List v) v) :=
  match prunings with
    | [] => (store, Ok narrowed)
    | [pruning, ..rest] =>
      match store.step pruning with
        | (next, Emptied) => (next, Err pruning.variable)
        | (next, Narrowed) => next.applyAllKeeping rest (narrowed := [pruning.variable, ..narrowed])
        | (next, Unchanged) => next.applyAllKeeping rest (narrowed := narrowed)

--| The store after every pruning, with the variables they narrowed, or the variable one left no
--| candidate.
def Store.applyAll [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (prunings: List (Pruning v d)):
    Result (Store v d, List v) v :=
  match store.applyAllKeeping prunings with
    | (next, Ok narrowed) => Ok (next, narrowed)
    | (_, Err variable) => Err variable

--| A point to undo to: how long the trail was, and the counters then.
type Store.Mark = { logged: Nat, unbounded: Nat, size: Nat }

def Store.mark [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d): Store.Mark :=
  { logged = store.logged, unbounded = store.unbounded, size = store.size }

--| `cells` with the newest `count` entries of `trail` written back, and the rest of the trail.
def Store.unwind [auto ordD: Ord d] (cells: Array (Cell d)) (trail: List (Nat, Cell d)) (count: Nat):
    (Array (Cell d), List (Nat, Cell d)) :=
  match count, trail with
    | Succ more, [(number, old), ..rest] => Store.unwind (cells.set number old) rest more
    | _, _ => (cells, trail)

--| The store as it was at `mark`, which an earlier `store.mark` gave.
def Store.undoTo [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (mark: Store.Mark): Store v d :=
  match store with
    | { index, cells, unbounded = _, size = _, trail, logged } =>
      match Store.unwind cells trail (logged - mark.logged) with
        | (restored, left) =>
          { index, cells = restored, unbounded = mark.unbounded, size = mark.size, trail = left, logged = mark.logged }

--| The cell a variable starts with: its declared values, which may be none.
def Values.cell [auto ordD: Ord d] (values: Values d): Cell d := match values with
  | Among candidates => Within candidates
  | Unrestricted => Open

--| `cells` with `variable`'s cell holding its declared values, if `index` numbers it.
def ConstraintProblem.placeCell [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (index: Graph.Index v) (cells: Array (Cell d)) (variable: v):
    Array (Cell d) :=
  match index.number variable with
    | Some number => cells.set number (problem.values variable).cell
    | None => cells

--| `counts` (the `Open` cells, and the candidates of the others) with `cell` counted.
@[noReceiver]
def Cell.tally [auto ordD: Ord d] (counts: (Nat, Nat)) (cell: Cell d): (Nat, Nat) := match cell with
  | Open => (counts.fst + 1, counts.snd)
  | Within candidates => (counts.fst, counts.snd + candidates.size)
  | Absent => counts

def ConstraintProblem.store [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d): Store v d :=
  let index := problem.numbering
  let cells := problem.variables.foldLeft (Array.replicate index.size Absent) (problem.placeCell index)
  let (unbounded, size) := cells.foldLeft (0, 0) Cell.tally
  { index, cells, unbounded, size, trail = [], logged = 0 }

-- Constraints

--| `first` and `second` take values with `related (first's) (second's)`, enforced by the
--| propagators `enforcedBy` makes from them: `forward`, `full` or `byNeighbours`.
def Constraint.link [auto ordV: Ord v] [auto ordD: Ord d] (first second: v)
    (related: d → d → Bool) (enforcedBy: List (v → v → (d → d → Bool) → Propagator v d)):
    Constraint v d :=
  {
    scope = [first, second],
    holds = assignment =>
      match assignment.get first, assignment.get second with
        | Some one, Some other => related one other
        | _, _ => False,
    propagators = enforcedBy.map (make => make first second related)
  }

--| Forward checking: once one is settled, the other keeps only the values related to it.
def Propagator.forward [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool):
    Propagator v d :=
  {
    wake = WhenSettled,
    narrow = Whole (store =>
      let forward := (store.value first).map (one => KeepWhere second (related one))
      let backward := (store.value second).map (other => KeepWhere first (one => related one other))
      [..forward.toList, ..backward.toList])
  }

--| Arc consistency: each keeps only the values related to one of the other's candidates, settled
--| or not. It prunes more than `forward`, at a cost of the product of the two counts.
def Propagator.full [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool): Propagator v d := {
  wake = WhenNarrowed,
  narrow = Whole (store =>
    match store.candidates first, store.candidates second with
      | Some firsts, Some seconds => [
        KeepWhere second (other => firsts.any (one => related one other)),
        KeepWhere first (one => seconds.any (other => related one other))
      ]
      | _, _ => [])
}

--| As `forward`, for a relation that holds only between neighbours: a settled value's neighbours
--| are looked up, not found by scanning the other's candidates. Sound when `related one other`
--| implies that each is among the other's neighbours.
def Propagator.byNeighbours [auto ordV: Ord v] [auto ordD: Ord d] (neighboursOf: d → Set d)
    (first second: v) (related: d → d → Bool):
    Propagator v d :=
  {
    wake = WhenSettled,
    narrow = Whole (store =>
      let forward := (store.value first).map (one => Keep second ((neighboursOf one).filter (related one)))
      let backward :=
        (store.value second).map (other => Keep first ((neighboursOf other).filter (one => related one other)))
      [..forward.toList, ..backward.toList])
  }

--| No two of `variables` take the same value. The weak form: a value newly settled is ruled out
--| for the others, and two settled to one value fail.
def Constraint.allDifferent [auto ordV: Ord v] [auto ordD: Ord d] (variables: List v): Constraint v d := {
  scope = variables,
  holds = assignment =>
    let given := variables.filterMap assignment.get
    given.length == variables.length && given.toSet.size == given.length,
  propagators = [
    {
      wake = WhenSettled,
      narrow = OfChanged (store changed =>
        let newly :=
          variables.filter (variable => variable ∈ changed)
            |> .filterMap (variable => (store.value variable).map (value => (variable, value)))
            |> .toMap
        let taken := newly.values.toBag
        let ruledOut := taken.toSet
        if ruledOut.isEmpty then []
        else
          variables.map (variable =>
            match newly.get variable with
              | Some value => Remove variable (if taken.count value > 1 then ruledOut else ruledOut.remove value)
              | None => Remove variable ruledOut))
    }
  ]
}

--| `first` and `second` take different values: once one is settled, the other loses its value.
def Constraint.different [auto ordV: Ord v] [auto ordD: Ord d] (first second: v): Constraint v d :=
  let removeSettled: Propagator v d := {
    wake = WhenSettled,
    narrow = Whole (store =>
      let forward := (store.value first).map (one => Remove second (Set.singleton one))
      let backward := (store.value second).map (other => Remove first (Set.singleton other))
      [..forward.toList, ..backward.toList])
  }
  { Constraint.link first second (one other => one != other) [] | propagators = [removeSettled] }

--| The same meaning, with no propagators: it is only checked once every variable is settled. For
--| a constraint whose pruning others already do more cheaply, such as an `allDifferent` stated as
--| pairwise `different`s where they matter.
def Constraint.checkOnly [auto ordV: Ord v] [auto ordD: Ord d] (constraint: Constraint v d): Constraint v d :=
  { constraint | propagators = [] }

--| `variable` takes `value`.
def Constraint.is [auto ordV: Ord v] [auto ordD: Ord d] (variable: v) (value: d): Constraint v d := {
  scope = [variable],
  holds = (.get variable == Some value),
  propagators = [{ wake = WhenSettled, narrow = Whole (_ => [Keep variable (Set.singleton value)]) }]
}

--| Every deduction agrees: its target takes the value it gives from its sources. An equation
--| solved for each of its variables has a deduction for each. Once a deduction's sources are
--| settled, its target keeps only the value deduced, or nothing if there is none.
def Constraint.equation [auto ordV: Ord v] [auto ordD: Ord d] (deductions: List (Deduction v d)): Constraint v d :=
  def agrees (assignment: Assignment v d) (deduction: Deduction v d): Bool :=
    let known := deduction.sources.filterMap assignment.get
    match assignment.get deduction.target with
      | Some target => known.length == deduction.sources.length && deduction.value known == Some target
      | None => False
  {
    scope = deductions.flatMap (deduction => [deduction.target, ..deduction.sources]) |> .unique,
    holds = deductions.all ∘ agrees,
    propagators = [
      {
        wake = WhenSettled,
        narrow = Whole (store =>
          deductions.filterMap (deduction =>
            let known := deduction.sources.filterMap store.value
            if known.length == deduction.sources.length then
              Some (Keep deduction.target (deduction.value known).toList.toSet)
            else None))
      }
    ]
  }

--| Every equation holds. Its propagator puts in the settled values and solves the equations
--| together, so it settles what no single equation does; if they contradict each other, it leaves
--| a variable no value.
def Constraint.linearSystem [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)):
    Constraint v d :=
  let scope := equations.flatMap (.terms.keys) |> .unique
  {
    scope,
    holds = assignment => equations.all (.holds assignment),
    propagators = [
      {
        wake = WhenSettled,
        narrow = Whole (store =>
          let known := store.settled scope
          match Linear.solve (equations.map (.given known)) with
            | Some values => values.toList.map ((variable, value) => Keep variable (Set.singleton value))
            | None => scope.take 1 |> .map (variable => Keep variable Set.empty))
      }
    ]
  }

--| The equation holds: once all its variables but one are settled, that one is too.
def Constraint.linear [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equation: LinearEquation v k d):
    Constraint v d :=
  Constraint.linearSystem [equation]

-- Propagation

--| A propagator, with the constraint it enforces by its place in the problem, and that
--| constraint's scope.
type Propagation.Entry (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  constraint: Nat,
  scope: List v,
  propagator: Propagator v d
}

--| A propagator watching a variable, by its key; `told` when it reads what changed.
type Propagation.Watcher = { key: Nat, wake: Wake, told: Bool }

--| The problem's propagators numbered in the order they run, by their constraint's scope's
--| length, then their place among all the problem's propagators, so narrow constraints run
--| first and a wide one sees the changes of many at once; and which watch each variable, by its
--| number.
type Propagation.Network (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  propagators: Array (Propagation.Entry v d),
  watchers: Array (List Propagation.Watcher)
}

--| The propagators still to run, with the variables in the scope of each `OfChanged` one that
--| changed since it last ran.
type Propagation.Agenda (v: Type) [auto ordV: Ord v] = {
  queue: Set Nat,
  changed: Map Nat (Set v)
}

def Propagation.Agenda.empty [auto ordV: Ord v]: Propagation.Agenda v := { queue = Set.empty, changed = Map.empty }

def Propagator.tellsChanged [auto ordV: Ord v] [auto ordD: Ord d] (propagator: Propagator v d): Bool :=
  propagator.narrow |> matches | OfChanged _

def ConstraintProblem.network [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (index: Graph.Index v):
    Propagation.Network v d :=
  let entries :=
    [ for (place, constraint) in problem.constraints.withIndex,
          propagator in constraint.propagators =>
      ({ constraint = place, scope = constraint.scope, propagator }: Propagation.Entry v d) ]
      |> .withIndex
      |> .sortOn ((place, entry) => (entry.scope.length, place))
      |> .map Pair.snd
  {
    propagators = entries.toArray,
    watchers = entries.withIndex.foldLeft (Array.replicate index.size []) (acc (key, entry) =>
      let watcher: Propagation.Watcher := { key, wake = entry.propagator.wake, told = entry.propagator.tellsChanged }
      entry.scope.foldLeft acc (watched variable =>
        match index.number variable with
          | Some number => watched.modify number (old => [watcher, ..old])
          | None => watched))
  }

--| `agenda` with `watcher`'s propagator queued, told `variable` changed if it reads that.
def Propagation.Agenda.add [auto ordV: Ord v] (agenda: Propagation.Agenda v)
    (watcher: Propagation.Watcher) (variable: v):
    Propagation.Agenda v :=
  match agenda with
    | { queue, changed } => {
      queue = queue.insert watcher.key,
      changed = if watcher.told then changed.insertWith watcher.key (Set.singleton variable) Set.union else changed
    }

--| Every propagator whose constraint names a variable, told that all of them changed.
def Propagation.Network.everything [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d):
    Propagation.Agenda v :=
  network.propagators.toList.withIndex.foldLeft Propagation.Agenda.empty (agenda (key, entry) =>
    if entry.scope.isEmpty then agenda
    else
      {
        queue = agenda.queue.insert key,
        changed = if entry.propagator.tellsChanged then agenda.changed.insert key entry.scope.toSet else agenda.changed
      })

--| `agenda` with the propagators `variable`'s change in `store` wakes.
def Propagation.Network.wake [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d) (store: Store v d)
    (agenda: Propagation.Agenda v) (variable: v):
    Propagation.Agenda v :=
  match store.index.number variable with
    | None => agenda
    | Some number =>
      let settled := match store.cells.getOr number Absent with
        | Within candidates => candidates.size == 1
        | _ => False
      network.watchers.getOr number []
        |> .foldLeft agenda (acc watcher =>
          match watcher.wake with
            | WhenNarrowed => acc.add watcher variable
            | WhenSettled => if settled then acc.add watcher variable else acc)

--| Runs the propagators on the agenda, narrowest first, each told what changed, until none is
--| left. On a failure it gives the variable one left no candidate, with that propagator's
--| constraint, and the store as it was then, for search to undo. `before` is `store.mark`, and
--| comes back as the result's mark; it is passed, not read from the store, because a read the
--| runtime makes after the store has moved on would keep the old array alive and make every
--| write copy it.
def Propagation.Network.propagateKeeping [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d)
    (agenda: Propagation.Agenda v) (store: Store v d) (before: Store.Mark):
    (Store v d, Store.Mark, Option (v, Nat))
    decreasing (before.unbounded, before.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None => (store, before, None)
    | Some (key, queue) =>
      let rest: Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match network.propagators.get key with
        | None => network.propagateKeeping rest store before
        | Some entry =>
          let told := agenda.changed.getOr key Set.empty
          match store.applyAllKeeping (entry.propagator.run store told) with
            | (next, Err variable) => (next, before, Some (variable, entry.constraint))
            | (next, Ok narrowed) =>
              let woken := narrowed.foldLeft rest (network.wake next)
              -- A write lowers `unbounded` or `size`, so equal counters mean nothing changed;
              -- larger ones can't happen. The mark passed on is always `next`'s, so that search
              -- undoes to the store propagation gave it even if the counters were wrong.
              if next.unbounded < before.unbounded then network.propagateKeeping woken next next.mark
              else if next.unbounded = before.unbounded then
                if next.size < before.size then network.propagateKeeping woken next next.mark
                else if next.size = before.size then network.propagateKeeping rest next next.mark
                else (next, next.mark, None)
              else (next, next.mark, None)

--| The store once propagation is done, or the variable a propagator left no candidate, with
--| that propagator's constraint.
def Propagation.Network.propagate [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d)
    (agenda: Propagation.Agenda v) (store: Store v d):
    Result (Store v d) (v, Nat) :=
  match network.propagateKeeping agenda store store.mark with
    | (next, _, None) => Ok next
    | (_, _, Some failure) => Err failure

--| Propagates without searching. It finds what solving one variable at a time finds, not what
--| only equations solved together give.
def ConstraintProblem.deduce [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d): Inference v d :=
  let store := problem.store
  let network := problem.network store.index
  match network.propagate network.everything store with
    | Ok propagated => Deduced (propagated.settled problem.variables)
    | Err (variable, constraint) => Conflict variable constraint

-- Search

--| The assignment of every variable's value, if all are settled and every constraint holds.
def ConstraintProblem.leaf [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (store: Store v d):
    List (Assignment v d) :=
  let assignment := store.settled problem.variables
  if problem.variables.all (variable => (store.value variable).isSome)
    && problem.constraints.all (.holds assignment) then
    [assignment]
  else []

--| The first of `order` that is pending with more than one candidate, and what is left of
--| `order` to read from below it: the variables after it, and the pending ones before it with no
--| finite candidates yet, which may get some. Those settled or not pending stay so below.
def Store.firstInOrder [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (pending: Set v) (order waiting: List v):
    Option (v, List v) :=
  match order with
    | [] => None
    | [variable, ..rest] =>
      if variable ∉ pending then store.firstInOrder pending rest waiting
      else
        match store.count variable with
          | Some count =>
            if count > 1 then Some (variable, waiting.reverse ++ rest) else store.firstInOrder pending rest waiting
          | None => store.firstInOrder pending rest [variable, ..waiting]

--| The pending variable to branch on, if any has more than one candidate, with its candidates
--| and the order to carry on with below it. The fewest-candidates pick breaks ties by the
--| variables' order.
def Store.pick [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pending: Set v) (order: Branching v):
    Option (v, Branching v, Set d) :=
  def choices (variable: v): Nat := (store.count variable).getOrElse 0
  def fewest (rest: Branching v): Option (v, Branching v) :=
    pending.toList.filter (variable => choices variable > 1) |> .minBy choices |> .map (chosen => (chosen, rest))
  let picked := match order with
    | FewestCandidates => fewest FewestCandidates
    | InOrder variables =>
      match store.firstInOrder pending variables [] with
        | Some (chosen, later) => Some (chosen, InOrder later)
        | None => fewest (InOrder [])
  picked.map ((chosen, later) => (chosen, later, (store.candidates chosen).getOrElse Set.empty))

--| At a node where nothing is left to branch on: the solution there, if every variable is
--| settled, or the pending variables with no finite candidates.
def ConstraintProblem.atLeaf [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (store: Store v d) (pending: Set v):
    (List (Assignment v d), Set v) :=
  let unbounded := pending.filter (variable => store.count variable == None)
  if unbounded.isEmpty then (problem.leaf store, Set.empty) else ([], unbounded)

--| Solutions within `store`, at most `limit` of them if one is given, with the variables left
--| without finite candidates where search had nothing to try, and the store as it was given
--| (`start` is its mark). `pending` holds the variables not yet branched on; branching on one,
--| then on each of its candidates in turn, settles it for good. Each branch is undone from the
--| trail before the next.
def ConstraintProblem.searchTrail [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Propagation.Network v d) (limit: Option Nat) (order: Branching v) (pending: Set v)
    (agenda: Propagation.Agenda v) (store: Store v d) (start: Store.Mark):
    (Store v d, List (Assignment v d), Set v)
    decreasing pending.size
:=
  if limit == Some 0 then (store, [], Set.empty)
  else
    match network.propagateKeeping agenda store start with
      | (failed, _, Some _) => (failed.undoTo start, [], Set.empty)
      | (narrowed, branch, None) =>
        match narrowed.pick pending order with
          | None =>
            match problem.atLeaf narrowed pending with
              | (found, unbounded) => (narrowed.undoTo start, found, unbounded)
          | Some (chosen, later, candidates) =>
            -- A `match`, not a dependent `if`, whose arms would be closures holding `narrowed`; and
            -- the candidates come from `pick`, since reading `narrowed` here would hold it too.
            match present: chosen ∈ pending with
              | True =>
                let (after, found, unbounded) := candidates.toList.foldLeft (narrowed, [], Set.empty) (searched value =>
                  match searched with
                    | (current, found, unbounded) =>
                      match current.step (Keep chosen (Set.singleton value)) with
                        | (child, Emptied) => (child, found, unbounded)
                        | (child, _) =>
                          match problem.searchTrail network
                            (limit.map (enough => enough - found.length))
                            later
                            (pending.remove chosen)
                            (network.wake child Propagation.Agenda.empty chosen)
                            child
                            child.mark
                            [decreasing := Set.removeSmaller pending chosen present] with
                            | (back, more, alsoUnbounded) =>
                              (back.undoTo branch, found ++ more, unbounded ∪ alsoUnbounded))
                (after.undoTo start, found, unbounded)
              | False => (narrowed.undoTo start, [], Set.empty)

--| The reference search the proofs are stated for: `searchTrail`'s result, carrying on from the
--| saved store after each branch instead of undoing. It isn't run.
def ConstraintProblem.searchCopy [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Propagation.Network v d) (limit: Option Nat) (order: Branching v) (pending: Set v)
    (agenda: Propagation.Agenda v) (store: Store v d):
    (List (Assignment v d), Set v)
    decreasing pending.size
:=
  if limit == Some 0 then ([], Set.empty)
  else
    match network.propagate agenda store with
      | Err _ => ([], Set.empty)
      | Ok narrowed =>
        match narrowed.pick pending order with
          | None => problem.atLeaf narrowed pending
          | Some (chosen, later, candidates) =>
            if present: chosen ∈ pending then
              candidates.toList
                |> .foldLeft ([], Set.empty) ((found, unbounded) value =>
                  match narrowed.apply (Keep chosen (Set.singleton value)) with
                    | None => (found, unbounded)
                    | Some child =>
                      let (more, alsoUnbounded) :=
                        problem.searchCopy network
                          (limit.map (enough => enough - found.length))
                          later
                          (pending.remove chosen)
                          (network.wake child Propagation.Agenda.empty chosen)
                          child
                          [decreasing := Set.removeSmaller pending chosen present]
                      (found ++ more, unbounded ∪ alsoUnbounded))
            else ([], Set.empty)

def ConstraintProblem.searchFrom [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (limit: Option Nat) (branchOn: Branching v := FewestCandidates):
    Completeness v d (List (Assignment v d)) :=
  let store := problem.store
  let network := problem.network store.index
  match problem.searchTrail network limit branchOn problem.variables.toSet network.everything store store.mark with
    | (_, found, unbounded) => if unbounded.isEmpty then Complete found else Unbounded unbounded found

--| `searchFrom` by the reference search.
def ConstraintProblem.searchFromCopy [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (limit: Option Nat) (branchOn: Branching v := FewestCandidates):
    Completeness v d (List (Assignment v d)) :=
  let store := problem.store
  let network := problem.network store.index
  match problem.searchCopy network limit branchOn problem.variables.toSet network.everything store with
    | (found, unbounded) => if unbounded.isEmpty then Complete found else Unbounded unbounded found

--| Up to `limit` solutions, in the order search finds them.
def ConstraintProblem.solutionsUpTo [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (limit: Nat) (branchOn: Branching v := FewestCandidates):
    Completeness v d (List (Assignment v d)) :=
  problem.searchFrom (Some limit) (branchOn := branchOn)

def ConstraintProblem.solutions [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (branchOn: Branching v := FewestCandidates):
    Completeness v d (List (Assignment v d)) :=
  problem.searchFrom None (branchOn := branchOn)

--| Search stops at a second solution. Two found are several, whether or not search finished.
def ConstraintProblem.only [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (branchOn: Branching v := FewestCandidates):
    Completeness v d (Uniqueness (Assignment v d)) :=
  def uniqueness (found: List (Assignment v d)): Uniqueness (Assignment v d) := match found with
    | [solution] => OneSolution solution
    | [first, second, .._] => SeveralSolutions first second
    | [] => NoSolution
  match problem.solutionsUpTo 2 (branchOn := branchOn) with
    | Complete found => Complete (uniqueness found)
    | Unbounded _ [first, second, .._] => Complete (SeveralSolutions first second)
    | Unbounded variables found => Unbounded variables found
