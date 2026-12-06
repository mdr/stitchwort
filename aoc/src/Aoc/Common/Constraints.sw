--| A small constraint solver: give each variable one of its values so that every constraint holds.
--| A constraint is a value the solver runs, not a case it knows about: it names the variables it
--| mentions, says when a complete assignment satisfies it, and says which candidates to prune.
--| New kinds of constraint are new values; the solver doesn't change. The solver prunes until
--| nothing changes, then tries each candidate of the least settled variable. A prototype, not yet
--| proved (docs/reviews/constraint-solver-review.md).

namespace Aoc.Common
import Std (Bag, List, Map, Nat, Option, Set)

--| A complete assignment: a value for every variable.
type Assignment (v d: Type) [auto ordV: Ord v] = Map v d

--| What one variable may still take, once something has pruned it. `Excluding` keeps a variable
--| with many values cheap while only a few are ruled out: day 6's lights could each be at any of
--| 1,681 positions.
type Domain (d: Type) [auto ordD: Ord d] =
  | Within (candidates: Set d)
  | Excluding (removed: Set d)

--| Candidates to rule out: those listed, or those `keep` rejects.
type Pruning (v d: Type) [auto ordD: Ord d] =
  | Remove (variable: v) (values: Set d)
  | KeepOnly (variable: v) (keep: d → Bool)

--| Every variable's candidates. Constraints read it through `candidates`, `count` and `value`,
--| and change it only through prunings, so candidates only ever shrink. `size` counts the
--| candidates of all the variables, and so measures how much is left to decide.
type Store (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  values: v → Set d,
  variables: Set v,
  domains: Map v (Domain d),
  size: Nat
}

--| `holds` reads only the variables in `scope`. `narrow` must keep every assignment within the
--| store that satisfies `holds` within the store after its prunings (to be proved per
--| constructor); it may prune only variables in `scope`.
type Constraint (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  scope: List v,
  holds: Assignment v d → Bool,
  narrow: Store v d → List (Pruning v d)
}

--| A constraint naming a variable outside `variables` never holds, so such a problem has no
--| solutions.
type Problem (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  variables: List v,
  values: v → Set d,
  constraints: List (Constraint v d)
}

def Store.candidates [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Set d :=
  match store.domains.get variable with
    | Some (Within candidates) => candidates
    | Some (Excluding removed) => (store.values variable).difference removed
    | None => store.values variable

def Store.count [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Nat :=
  match store.domains.get variable with
    | Some (Within candidates) => candidates.size
    | Some (Excluding removed) => (store.values variable).size - removed.size
    | None => (store.values variable).size

--| The variable's value, once it has a single candidate.
def Store.value [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Option d :=
  if store.count variable == 1 then (store.candidates variable).min else None

--| `None` when the pruning leaves the variable no candidate.
def Store.apply [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pruning: Pruning v d): Option (Store v d) :=
  def narrowTo (variable: v) (kept: Set d): Option (Store v d) :=
    let before := store.count variable
    if kept.isEmpty then None
    else if kept.size == before then Some store
    else
      Some { store | domains = store.domains.insert variable (Within kept), size = store.size - (before - kept.size) }
  match pruning with
    | KeepOnly variable keep =>
      if variable ∈ store.variables then narrowTo variable ((store.candidates variable).filter keep) else Some store
    | Remove variable values =>
      if variable ∉ store.variables then Some store
      else
        match store.domains.get variable with
          | Some (Within candidates) => narrowTo variable (candidates.difference values)
          | excluded =>
            let all := store.values variable
            let removed := match excluded with
              | Some (Excluding removed) => removed
              | _ => Set.empty
            let newly := values.filter (value => value ∈ all && value ∉ removed)
            if newly.isEmpty then Some store
            else if removed.size + newly.size == all.size then None
            else
              Some { store |
                domains = store.domains.insert variable (Excluding (removed.union newly)),
                size = store.size - newly.size
              }

def Problem.store [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): Store v d :=
  let variables := problem.variables.toSet
  {
    values = problem.values,
    variables,
    domains = Map.empty,
    size = variables.toList.foldLeft 0 (total variable => total + (problem.values variable).size)
  }

--| `first` and `second` take values with `related (first's) (second's)`. Forward checking: once one
--| is settled, the other keeps only the values related to it. `linkFully` prunes more.
def Constraint.link [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool): Constraint v d := {
  scope = [first, second],
  holds = assignment =>
    match assignment.get first, assignment.get second with
      | Some one, Some other => related one other
      | _, _ => False,
  narrow = store =>
    let forward := (store.value first).map (one => KeepOnly second (related one))
    let backward := (store.value second).map (other => KeepOnly first (one => related one other))
    [..forward.toList, ..backward.toList]
}

--| As `link`, with arc consistency: each keeps only the values related to one of the other's
--| candidates, settled or not. It prunes more, at a cost of the product of the two counts.
def Constraint.linkFully [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool):
    Constraint v d :=
  { Constraint.link first second related |
    narrow = store =>
      let firsts := store.candidates first
      let seconds := store.candidates second
      [
        KeepOnly second (other => firsts.any (one => related one other)),
        KeepOnly first (one => seconds.any (other => related one other))
      ]
  }

--| No two of `variables` take the same value. The weak form: a settled value is ruled out for the
--| others, and two settled to one value fail.
def Constraint.allDifferent [auto ordV: Ord v] [auto ordD: Ord d] (variables: List v): Constraint v d := {
  scope = variables,
  holds = assignment =>
    let given := variables.filterMap assignment.get
    given.length == variables.length && given.toSet.size == given.length,
  narrow = store =>
    let settled := variables.filterMap (variable => (store.value variable).map (value => (variable, value)))
    let taken := settled.map .snd |> .toBag
    let ruledOut := taken.toSet
    if ruledOut.isEmpty then []
    else
      variables.filterMap (variable =>
        match store.value variable with
          | Some value => if taken.count value > 1 then Some (Remove variable (Set.singleton value)) else None
          | None => Some (Remove variable ruledOut))
}

--| `variable` takes `value`.
def Constraint.is [auto ordV: Ord v] [auto ordD: Ord d] (variable: v) (value: d): Constraint v d := {
  scope = [variable],
  holds = assignment => assignment.get variable == Some value,
  narrow = _ => [KeepOnly variable (candidate => candidate == value)]
}

--| Every constraint prunes in turn, pass after pass, until a pass prunes nothing; `None` when one
--| leaves a variable no candidate.
def Problem.propagate [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (store: Store v d):
    Option (Store v d)
    decreasing store.size
:=
  let pass := problem.constraints.foldLeft (Some store) (acc constraint =>
    acc.flatMap (current =>
      (constraint.narrow current).foldLeft (Some current) (narrowed pruning => narrowed.flatMap (.apply pruning))))
  match pass with
    | None => None
    | Some next => if next.size < store.size then problem.propagate next else Some next

theorem removeSmaller ∀ [auto ord: Ord k] (set: Set k) (key: k)
    (present: key ∈ set):
    Set.size (set.remove key) < Set.size set :=
  let fewer := Set.sizeRemovePresent set key present
  let some := Set.sizePositive set key present
  arithmetic

--| The assignment of every variable's value, if all are settled and every constraint holds.
def Problem.leaf [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (store: Store v d):
    List (Assignment v d) :=
  let values := problem.variables.filterMap (variable => (store.value variable).map (value => (variable, value)))
  let assignment := values.toMap
  if values.length == problem.variables.length
    && problem.constraints.all (constraint => constraint.holds assignment) then
    [assignment]
  else []

--| Solutions within `store`, at most `limit` of them if one is given. `pending` holds the variables
--| not yet branched on; branching on the unsettled one with the fewest candidates, then on each of
--| them in turn, settles it for good.
def Problem.search [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (limit: Option Nat)
    (pending: Set v) (store: Store v d):
    List (Assignment v d)
    decreasing pending.size
:=
  if limit == Some 0 then []
  else
    match problem.propagate store with
      | None => []
      | Some narrowed =>
        match picked: pending.toList.filter (variable => narrowed.count variable > 1) |> .minBy narrowed.count with
          | None => problem.leaf narrowed
          | Some chosen =>
            let filtered := (List.minBySome _ narrowed.count chosen picked).left
            let present := (Set.memToList pending chosen).forward (List.memFilter pending.toList _ filtered).left
            (narrowed.candidates chosen).toList.foldLeft [] (found value =>
              match narrowed.apply (KeepOnly chosen (candidate => candidate == value)) with
                | None => found
                | Some child =>
                  found
                    ++ problem.search
                      (limit.map (enough => enough - found.length))
                      (pending.remove chosen)
                      child
                      [decreasing := removeSmaller pending chosen present])

--| Up to `limit` solutions, in the order search finds them.
def Problem.solutionsUpTo [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (limit: Nat):
    List (Assignment v d) :=
  problem.search (Some limit) problem.variables.toSet problem.store

def Problem.solutions [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): List (Assignment v d) :=
  problem.search None problem.variables.toSet problem.store

--| The solution, if there is exactly one; search stops at a second.
def Problem.only [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): Option (Assignment v d) :=
  (problem.solutionsUpTo 2).only
