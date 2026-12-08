--| A small constraint solver: give each variable one of its values so that every constraint holds.
--| A constraint is a value the solver runs, not a case it knows about: it names the variables it
--| mentions and says when a complete assignment satisfies it, and its propagators say which
--| candidates to prune on the way. New kinds of constraint, and new ways to enforce one, are new
--| values; the solver doesn't change. The solver prunes until nothing changes, then tries each
--| candidate of the least settled variable. After a change, only the propagators watching the
--| changed variables run again. A variable may have no finite set of values, as a coordinate
--| doesn't: it waits for a propagator to say what it could be. A prototype, not yet proved
--| (docs/reviews/constraint-solver-review.md).

namespace Aoc.Common
import Std (Field, List, Map, Nat, Option, Result, Set, VectorSpace)

--| A complete assignment: a value for every variable.
type Assignment (v d: Type) [auto ordV: Ord v] = Map v d

--| The values a variable may take: some, or any value of its type.
type Values (d: Type) [auto ordD: Ord d] =
  | Among (candidates: Set d)
  | Unrestricted

--| What one variable may still take, once something has pruned it, read against its declared
--| values. `Excluding` keeps a variable with many values cheap while only a few are ruled out:
--| day 6's lights could each be at any of 1,681 positions.
type Domain (d: Type) [auto ordD: Ord d] =
  | Within (candidates: Set d)
  | Excluding (removed: Set d)

--| Candidates to rule out: those in `values`, those not in `values`, or those `keep` rejects.
--| `Keep` costs the size of `values`, `KeepWhere` the variable's candidate count. A variable with
--| no finite candidates yet is narrowed only by `Keep`: the others are told what to remove, and
--| leaving a value in is always sound.
type Pruning (v d: Type) [auto ordD: Ord d] =
  | Remove (variable: v) (values: Set d)
  | Keep (variable: v) (values: Set d)
  | KeepWhere (variable: v) (keep: d → Bool)

--| Every variable's candidates. Propagators read it through `candidates`, `count`, `value` and
--| `allows`, and change it only through prunings, so candidates only ever shrink. `unbounded`
--| counts the variables with no finite candidates, and `size` the candidates of the others:
--| together they measure how much is left to decide.
type Store (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  values: v → Values d,
  variables: Set v,
  domains: Map v (Domain d),
  unbounded: Nat,
  size: Nat
}

--| The store's domains are consistent with the declared values: the invariant prunings keep
--| (`Aoc.Common.Proofs.applyWellFormed`), on which `count` and `value` rely.
type Store.WellFormed (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d): Prop = {
  withinDeclared: ∀ (x: v) (cs all: Set d) => store.domains.get x = Some (Within cs)
    → store.values x = Among all
    → cs ⊆ all,
  excludingDeclared: ∀ (x: v) (removed: Set d) => store.domains.get x = Some (Excluding removed)
    → ∃ (all: Set d) => store.values x = Among all ∧ removed ⊆ all,
  onlyVariables: ∀ (x: v) => x ∉ store.variables → store.domains.get x = None
}

--| Which changes to a propagator's variables are worth running it again for: one becoming
--| settled, or any narrowing.
type Wake = | WhenSettled | WhenNarrowed

--| One way to enforce a constraint early. `narrow` is given the variables in its constraint's
--| scope that changed since it last ran (all of them on its first run), and must keep every
--| assignment within the store that satisfies the constraint's `holds` within the store after its
--| prunings, whatever it is told changed (to be proved per propagator); it may prune only
--| variables in the scope. What changed, `wake` and the order propagators run in decide only how
--| much is pruned.
type Propagator (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  wake: Wake,
  narrow: Store v d → Set v → List (Pruning v d)
}

--| What must hold, and the propagators that enforce it before every variable is settled. `holds`
--| should read only the variables in `scope` (an obligation on each constructor), and alone decides
--| what a solution is; with no propagators,
--| the constraint is only checked once every variable is settled.
type Constraint (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  scope: List v,
  holds: Assignment v d → Bool,
  propagators: List (Propagator v d)
}

--| A constraint naming a variable outside `variables` should never hold (an obligation on each
--| constraint's constructor, not enforced by the type), so such a problem has no solutions.
type Problem (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  variables: List v,
  values: v → Values d,
  constraints: List (Constraint v d)
}

--| `None` while the variable has no finite candidates.
def Store.candidates [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Option (Set d) :=
  match store.domains.get variable, store.values variable with
    | Some (Within candidates), _ => Some candidates
    | Some (Excluding removed), Among all => Some (all.difference removed)
    | None, Among all => Some all
    | _, Unrestricted => None

--| `None` while the variable has no finite candidates.
def Store.count [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Option Nat :=
  match store.domains.get variable, store.values variable with
    | Some (Within candidates), _ => Some candidates.size
    | Some (Excluding removed), Among all => Some (all.size - removed.size)
    | None, Among all => Some all.size
    | _, Unrestricted => None

--| The variable's value, once it has a single candidate.
def Store.value [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Option d :=
  if store.count variable == Some 1 then (store.candidates variable).flatMap (.min) else None

--| Whether the variable may still take `value`: what "an assignment within the store" means.
def Store.allows [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v) (value: d): Bool :=
  match store.domains.get variable, store.values variable with
    | Some (Within candidates), _ => value ∈ candidates
    | Some (Excluding removed), Among all => value ∈ all && value ∉ removed
    | Some (Excluding removed), Unrestricted => value ∉ removed
    | None, Among all => value ∈ all
    | None, Unrestricted => True

--| `None` when the pruning leaves the variable no candidate.
def Store.apply [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pruning: Pruning v d): Option (Store v d) :=
  def narrowTo (variable: v) (kept: Set d): Option (Store v d) :=
    if kept.isEmpty then None
    else
      let domains := store.domains.insert variable (Within kept)
      match store.count variable with
        | Some before =>
          if kept.size == before then Some store else Some { store | domains, size = store.size - (before - kept.size) }
        | None => Some { store | domains, unbounded = store.unbounded - 1, size = store.size + kept.size }
  match pruning with
    | Keep variable values =>
      if variable ∈ store.variables then narrowTo variable (values.filter (store.allows variable)) else Some store
    | KeepWhere variable keep =>
      match store.candidates variable with
        | Some candidates =>
          if variable ∈ store.variables then narrowTo variable (candidates.filter keep) else Some store
        | None => Some store
    | Remove variable values =>
      if variable ∉ store.variables || !values.any (store.allows variable) then Some store
      else
        match store.domains.get variable, store.values variable with
          | Some (Within candidates), _ => narrowTo variable (candidates.difference values)
          | excluded, Among all =>
            let removed := match excluded with
              | Some (Excluding removed) => removed
              | _ => Set.empty
            let newly := values.filter (value => value ∈ all && value ∉ removed)
            if newly.isEmpty then Some store
            else if removed.size + newly.size == all.size then None
            else
              -- Once most values are ruled out, the few left are cheaper to keep than the many gone.
              let gone := removed.union newly
              let domain := if gone.size * 2 >= all.size then Within (all.difference gone) else Excluding gone
              Some { store | domains = store.domains.insert variable domain, size = store.size - newly.size }
          | _, Unrestricted => Some store

--| The store after every pruning, with the variables they narrowed, or the variable one left no
--| candidate.
def Store.applyAll [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (prunings: List (Pruning v d)):
    Result (Store v d, List v) v :=
  prunings.foldLeft (Ok (store, [])) (acc pruning =>
    acc.flatMap ((current, narrowed) =>
      match current.apply pruning with
        | None => Err pruning.variable
        | Some next =>
          let changed := next.unbounded < current.unbounded || next.size < current.size
          Ok (next, if changed then [pruning.variable, ..narrowed] else narrowed)))

def Problem.store [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): Store v d :=
  let variables := problem.variables.toSet
  let declared := variables.toList.map problem.values
  {
    values = problem.values,
    variables,
    domains = Map.empty,
    unbounded = declared.count (matches | Unrestricted),
    size = declared.foldLeft 0 (total values =>
      match values with
        | Among candidates => total + candidates.size
        | Unrestricted => total)
  }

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
    narrow = store _ =>
      let forward := (store.value first).map (one => KeepWhere second (related one))
      let backward := (store.value second).map (other => KeepWhere first (one => related one other))
      [..forward.toList, ..backward.toList]
  }

--| Arc consistency: each keeps only the values related to one of the other's candidates, settled
--| or not. It prunes more than `forward`, at a cost of the product of the two counts.
def Propagator.full [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool): Propagator v d := {
  wake = WhenNarrowed,
  narrow = store _ =>
    match store.candidates first, store.candidates second with
      | Some firsts, Some seconds => [
        KeepWhere second (other => firsts.any (one => related one other)),
        KeepWhere first (one => seconds.any (other => related one other))
      ]
      | _, _ => []
}

--| As `forward`, for a relation that holds only between neighbours: a settled value's neighbours
--| are looked up, not found by scanning the other's candidates. Sound when `related one other`
--| implies that each is among the other's neighbours.
def Propagator.byNeighbours [auto ordV: Ord v] [auto ordD: Ord d] (neighboursOf: d → Set d)
    (first second: v) (related: d → d → Bool):
    Propagator v d :=
  {
    wake = WhenSettled,
    narrow = store _ =>
      let forward := (store.value first).map (one => Keep second ((neighboursOf one).filter (related one)))
      let backward :=
        (store.value second).map (other => Keep first ((neighboursOf other).filter (one => related one other)))
      [..forward.toList, ..backward.toList]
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
      narrow = store changed =>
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
              | None => Remove variable ruledOut)
    }
  ]
}

--| `first` and `second` take different values: once one is settled, the other loses its value.
def Constraint.different [auto ordV: Ord v] [auto ordD: Ord d] (first second: v): Constraint v d :=
  let removeSettled: Propagator v d := {
    wake = WhenSettled,
    narrow = store _ =>
      let forward := (store.value first).map (one => Remove second (Set.singleton one))
      let backward := (store.value second).map (other => Remove first (Set.singleton other))
      [..forward.toList, ..backward.toList]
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
  propagators = [{ wake = WhenSettled, narrow = _ _ => [Keep variable (Set.singleton value)] }]
}

--| One way to solve an equation: `target`'s value from the values of `sources`, in order; `None`
--| when no value fits.
type Deduction (v d: Type) = {
  target: v,
  sources: List v,
  value: List d → Option d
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
    scope = deductions.flatMap (deduction => [deduction.target, ..deduction.sources]) |> .toSet |> .toList,
    holds = deductions.all ∘ agrees,
    propagators = [
      {
        wake = WhenSettled,
        narrow = store _ =>
          deductions.filterMap (deduction =>
            let known := deduction.sources.filterMap store.value
            if known.length == deduction.sources.length then
              Some (Keep deduction.target (deduction.value known).toList.toSet)
            else None)
      }
    ]
  }

--| Every equation holds. Its propagator puts in the settled values and solves the equations
--| together, so it settles what no single equation does; if they contradict each other, it leaves
--| a variable no value.
def Constraint.linearSystem [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)):
    Constraint v d :=
  let scope := equations.flatMap (.terms.keys) |> .toSet |> .toList
  {
    scope,
    holds = assignment => equations.all (.holds assignment),
    propagators = [
      {
        wake = WhenSettled,
        narrow = store _ =>
          let known := store.settled scope
          match Linear.solve (equations.map (.given known)) with
            | Some values => values.toList.map ((variable, value) => Keep variable (Set.singleton value))
            | None => scope.take 1 |> .map (variable => Keep variable Set.empty)
      }
    ]
  }

--| The equation holds: once all its variables but one are settled, that one is too.
def Constraint.linear [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equation: LinearEquation v k d):
    Constraint v d :=
  Constraint.linearSystem [equation]

--| A propagator's place in the queue: its constraint's scope's length, then its place among all
--| the problem's propagators, so narrow constraints run first and a wide one sees the changes of
--| many at once.
type Propagation.Key = (Nat, Nat)

type Propagation.Watcher = { key: Propagation.Key, wake: Wake }

--| A propagator, with the constraint it enforces by its place in the problem.
type Propagation.Entry (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  constraint: Nat,
  propagator: Propagator v d
}

--| The problem's propagators by key, and which watch each variable.
type Propagation.Network (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  propagators: Map Propagation.Key (Propagation.Entry v d),
  watchers: Map v (List Propagation.Watcher)
}

--| The propagators still to run, with the variables in each one's scope that changed since it
--| last ran.
type Propagation.Agenda (v: Type) [auto ordV: Ord v] = {
  queue: Set Propagation.Key,
  changed: Map Propagation.Key (Set v)
}

def Problem.network [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): Propagation.Network v d :=
  let keyed :=
    [ for (place, constraint) in problem.constraints.withIndex,
          propagator in constraint.propagators =>
      (place, constraint.scope, propagator) ]
      |> .withIndex
      |> .map ((index, (place, scope, propagator)) =>
        ((scope.length, index), scope, ({ constraint = place, propagator }: Propagation.Entry v d)))
  {
    propagators = keyed.map ((key, _, entry) => (key, entry)) |> .toMap,
    watchers = keyed.foldLeft Map.empty (acc (key, scope, entry) =>
      scope.foldLeft acc (watched variable =>
        watched.insertWith variable [{ key, wake = entry.propagator.wake }] (new old => new ++ old)))
  }

def Propagation.Agenda.add [auto ordV: Ord v] (agenda: Propagation.Agenda v) (key: Propagation.Key) (variables: Set v):
    Propagation.Agenda v :=
  { queue = agenda.queue.insert key, changed = agenda.changed.insertWith key variables Set.union }

--| Every propagator, told that all its variables changed.
def Propagation.Network.everything [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d):
    Propagation.Agenda v :=
  network.watchers.foldLeft { queue = Set.empty, changed = Map.empty } (agenda variable watchers =>
    watchers.foldLeft agenda (acc watcher => acc.add watcher.key (Set.singleton variable)))

--| `agenda` with the propagators `variable`'s change in `store` wakes.
def Propagation.Network.wake [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d) (store: Store v d)
    (agenda: Propagation.Agenda v) (variable: v):
    Propagation.Agenda v :=
  let settled := store.count variable == Some 1
  (network.watchers.get variable).getOrElse []
    |> .foldLeft agenda (acc watcher =>
      match watcher.wake with
        | WhenNarrowed => acc.add watcher.key (Set.singleton variable)
        | WhenSettled => if settled then acc.add watcher.key (Set.singleton variable) else acc)

--| Runs the propagators on the agenda, narrowest first, each told what changed, until none is
--| left; or the variable one left no candidate, and that propagator's constraint.
def Propagation.Network.propagate [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d)
    (agenda: Propagation.Agenda v) (store: Store v d):
    Result (Store v d) (v, Nat)
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None => Ok store
    | Some (key, queue) =>
      let rest: Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match network.propagators.get key with
        | None => network.propagate rest store [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
        | Some entry =>
          let changed := (agenda.changed.get key).getOrElse Set.empty
          match store.applyAll (entry.propagator.narrow store changed) with
            | Err variable => Err (variable, entry.constraint)
            | Ok (next, narrowed) =>
              let woken := narrowed.foldLeft rest (network.wake next)
              if fewer: next.unbounded < store.unbounded then network.propagate woken next
              else if same: next.unbounded = store.unbounded then
                if smaller: next.size < store.size then network.propagate woken next
                else network.propagate rest store [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
              else network.propagate rest store [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]

--| The variables propagation settled, with their values.
def Store.settled [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variables: List v): Assignment v d :=
  variables.filterMap (variable => (store.value variable).map (value => (variable, value))) |> .toMap

--| What propagation alone settles: every settled variable's value, or a variable left no value,
--| with the constraint that emptied it, by its place in the problem.
type Inference (v d: Type) [auto ordV: Ord v] =
  | Deduced (known: Assignment v d)
  | Conflict (variable: v) (constraint: Nat)

--| Propagates without searching. It finds what solving one variable at a time finds, not what
--| only equations solved together give.
def Problem.deduce [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): Inference v d :=
  let network := problem.network
  match network.propagate network.everything problem.store with
    | Ok store => Deduced (store.settled problem.variables)
    | Err (variable, constraint) => Conflict variable constraint

--| The assignment of every variable's value, if all are settled and every constraint holds.
def Problem.leaf [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (store: Store v d):
    List (Assignment v d) :=
  let assignment := store.settled problem.variables
  if problem.variables.all (variable => (store.value variable).isSome)
    && problem.constraints.all (.holds assignment) then
    [assignment]
  else []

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

--| Solutions within `store`, at most `limit` of them if one is given, with the variables left
--| without finite candidates where search had nothing to try. `pending` holds the variables not
--| yet branched on; branching on the unsettled one with the fewest candidates, then on each of
--| them in turn, settles it for good.
def Problem.search [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (network: Propagation.Network v d)
    (limit: Option Nat) (pending: Set v) (agenda: Propagation.Agenda v) (store: Store v d):
    (List (Assignment v d), Set v)
    decreasing pending.size
:=
  if limit == Some 0 then ([], Set.empty)
  else
    match network.propagate agenda store with
      | Err _ => ([], Set.empty)
      | Ok narrowed =>
        def choices (variable: v): Nat := (narrowed.count variable).getOrElse 0
        match picked: pending.toList.filter (variable => choices variable > 1) |> .minBy choices with
          | None =>
            let unbounded := pending.filter (variable => narrowed.count variable == None)
            if unbounded.isEmpty then (problem.leaf narrowed, Set.empty) else ([], unbounded)
          | Some chosen =>
            let filtered := (List.minBySome _ choices chosen picked).left
            let present := (Set.memToList pending chosen).forward (List.memFilter pending.toList _ filtered).left
            (narrowed.candidates chosen).getOrElse Set.empty
              |> .toList
              |> .foldLeft ([], Set.empty) ((found, unbounded) value =>
                match narrowed.apply (Keep chosen (Set.singleton value)) with
                  | None => (found, unbounded)
                  | Some child =>
                    let (more, alsoUnbounded) :=
                      problem.search network
                        (limit.map (enough => enough - found.length))
                        (pending.remove chosen)
                        (network.wake child { queue = Set.empty, changed = Map.empty } chosen)
                        child
                        [decreasing := Set.removeSmaller pending chosen present]
                    (found ++ more, unbounded ∪ alsoUnbounded))

def Problem.searchFrom [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (limit: Option Nat):
    Completeness v d (List (Assignment v d)) :=
  let network := problem.network
  match problem.search network limit problem.variables.toSet network.everything problem.store with
    | (found, unbounded) => if unbounded.isEmpty then Complete found else Unbounded unbounded found

--| Up to `limit` solutions, in the order search finds them.
def Problem.solutionsUpTo [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (limit: Nat):
    Completeness v d (List (Assignment v d)) :=
  problem.searchFrom (Some limit)

def Problem.solutions [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d):
    Completeness v d (List (Assignment v d)) :=
  problem.searchFrom None

--| Whether a problem has no solution, exactly one, or more: then the first two found.
type Uniqueness (a: Type) =
  | NoSolution
  | OneSolution (solution: a)
  | SeveralSolutions (first: a) (second: a)

--| Search stops at a second solution. Two found are several, whether or not search finished.
def Problem.only [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d):
    Completeness v d (Uniqueness (Assignment v d)) :=
  def uniqueness (found: List (Assignment v d)): Uniqueness (Assignment v d) := match found with
    | [solution] => OneSolution solution
    | [first, second, .._] => SeveralSolutions first second
    | [] => NoSolution
  match problem.solutionsUpTo 2 with
    | Complete found => Complete (uniqueness found)
    | Unbounded _ [first, second, .._] => Complete (SeveralSolutions first second)
    | Unbounded variables found => Unbounded variables found
