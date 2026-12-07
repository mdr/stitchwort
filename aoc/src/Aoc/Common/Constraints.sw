--| A small constraint solver: give each variable one of its values so that every constraint holds.
--| A constraint is a value the solver runs, not a case it knows about: it names the variables it
--| mentions, says when a complete assignment satisfies it, and says which candidates to prune.
--| New kinds of constraint are new values; the solver doesn't change. The solver prunes until
--| nothing changes, then tries each candidate of the least settled variable. After a change, only the
--| constraints watching the changed variables run again. A prototype, not yet
--| proved (docs/reviews/constraint-solver-review.md).

namespace Aoc.Common
import Std (List, Map, Nat, Option, Set)

--| A complete assignment: a value for every variable.
type Assignment (v d: Type) [auto ordV: Ord v] = Map v d

--| What one variable may still take, once something has pruned it. `Excluding` keeps a variable
--| with many values cheap while only a few are ruled out: day 6's lights could each be at any of
--| 1,681 positions.
type Domain (d: Type) [auto ordD: Ord d] =
  | Within (candidates: Set d)
  | Excluding (removed: Set d)

--| Candidates to rule out: those in `values`, those not in `values`, or those `keep` rejects.
--| `Keep` costs the size of `values`, `KeepWhere` the variable's candidate count.
type Pruning (v d: Type) [auto ordD: Ord d] =
  | Remove (variable: v) (values: Set d)
  | Keep (variable: v) (values: Set d)
  | KeepWhere (variable: v) (keep: d → Bool)

--| Every variable's candidates. Constraints read it through `candidates`, `count` and `value`,
--| and change it only through prunings, so candidates only ever shrink. `size` counts the
--| candidates of all the variables, and so measures how much is left to decide.
type Store (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  values: v → Set d,
  variables: Set v,
  domains: Map v (Domain d),
  size: Nat
}

--| Which changes to a constraint's variables are worth running it again for: one becoming
--| settled, or any narrowing.
type Wake = | WhenSettled | WhenNarrowed

--| `holds` reads only the variables in `scope`. `narrow` is given the variables in its scope that
--| changed since it last ran (all of them on its first run), and must keep every assignment
--| within the store that satisfies `holds` within the store after its prunings, whatever it is
--| told changed (to be proved per constructor); it may prune only variables in `scope`. What
--| changed, `wake` and the order constraints run in decide only how much is pruned.
type Constraint (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  scope: List v,
  wake: Wake,
  holds: Assignment v d → Bool,
  narrow: Store v d → Set v → List (Pruning v d)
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
  def admits (variable: v) (value: d): Bool := match store.domains.get variable with
    | Some (Within candidates) => value ∈ candidates
    | Some (Excluding removed) => value ∈ store.values variable && value ∉ removed
    | None => value ∈ store.values variable
  match pruning with
    | Keep variable values =>
      if variable ∈ store.variables then narrowTo variable (values.filter (admits variable)) else Some store
    | KeepWhere variable keep =>
      if variable ∈ store.variables then narrowTo variable ((store.candidates variable).filter keep) else Some store
    | Remove variable values =>
      if variable ∉ store.variables || !values.any (admits variable) then Some store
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
              -- Once most values are ruled out, the few left are cheaper to keep than the many gone.
              let gone := removed.union newly
              let domain := if gone.size * 2 >= all.size then Within (all.difference gone) else Excluding gone
              Some { store | domains = store.domains.insert variable domain, size = store.size - newly.size }

--| The store after every pruning, with the variables they narrowed.
def Store.applyAll [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (prunings: List (Pruning v d)):
    Option (Store v d, List v) :=
  prunings.foldLeft (Some (store, [])) (acc pruning =>
    acc.flatMap (state =>
      (state.fst.apply pruning).map (next =>
        (next, if next.size < state.fst.size then [pruning.variable, ..state.snd] else state.snd))))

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
  wake = WhenSettled,
  holds = assignment =>
    match assignment.get first, assignment.get second with
      | Some one, Some other => related one other
      | _, _ => False,
  narrow = store _ =>
    let forward := (store.value first).map (one => KeepWhere second (related one))
    let backward := (store.value second).map (other => KeepWhere first (one => related one other))
    [..forward.toList, ..backward.toList]
}

--| `first` and `second` are each among the other's neighbours. As `link` with that relation,
--| but a settled value's neighbours are looked up, not found by scanning the other's candidates.
def Constraint.neighbours [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (neighboursOf: d → Set d):
    Constraint v d :=
  def near (one other: d): Bool := other ∈ neighboursOf one && one ∈ neighboursOf other
  def from (one: d): Set d := (neighboursOf one).filter (near one)
  { Constraint.link first second near |
    narrow = store _ =>
      let forward := (store.value first).map (one => Keep second (from one))
      let backward := (store.value second).map (other => Keep first (from other))
      [..forward.toList, ..backward.toList]
  }

--| As `link`, with arc consistency: each keeps only the values related to one of the other's
--| candidates, settled or not. It prunes more, at a cost of the product of the two counts.
def Constraint.linkFully [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool):
    Constraint v d :=
  { Constraint.link first second related |
    wake = WhenNarrowed,
    narrow = store _ =>
      let firsts := store.candidates first
      let seconds := store.candidates second
      [
        KeepWhere second (other => firsts.any (one => related one other)),
        KeepWhere first (one => seconds.any (other => related one other))
      ]
  }

--| No two of `variables` take the same value. The weak form: a value newly settled is ruled out
--| for the others, and two settled to one value fail.
def Constraint.allDifferent [auto ordV: Ord v] [auto ordD: Ord d] (variables: List v): Constraint v d := {
  scope = variables,
  wake = WhenSettled,
  holds = assignment =>
    let given := variables.filterMap assignment.get
    given.length == variables.length && given.toSet.size == given.length,
  narrow = store changed =>
    let newly :=
      changed.toList.filterMap (variable => (store.value variable).map (value => (variable, value))) |> .toMap
    let taken := newly.values.toBag
    let ruledOut := taken.toSet
    if ruledOut.isEmpty then []
    else
      variables.map (variable =>
        match newly.get variable with
          | Some value => Remove variable (if taken.count value > 1 then ruledOut else ruledOut.remove value)
          | None => Remove variable ruledOut)
}

--| `first` and `second` take different values: once one is settled, the other loses its value.
def Constraint.different [auto ordV: Ord v] [auto ordD: Ord d] (first second: v): Constraint v d := { Constraint.link
    first second
    (one other => one != other) |
  narrow = store _ =>
    let forward := (store.value first).map (one => Remove second (Set.singleton one))
    let backward := (store.value second).map (other => Remove first (Set.singleton other))
    [..forward.toList, ..backward.toList]
}

--| The same meaning, checked only at the end: it prunes nothing. For a constraint whose pruning
--| others already do more cheaply, such as an `allDifferent` stated as pairwise `different`s
--| where they matter.
def Constraint.checkOnly [auto ordV: Ord v] [auto ordD: Ord d] (constraint: Constraint v d): Constraint v d :=
  { constraint | narrow = _ _ => [] }

--| `variable` takes `value`.
def Constraint.is [auto ordV: Ord v] [auto ordD: Ord d] (variable: v) (value: d): Constraint v d := {
  scope = [variable],
  wake = WhenSettled,
  holds = (.get variable == Some value),
  narrow = _ _ => [Keep variable (Set.singleton value)]
}

--| A constraint's place in the queue: its scope's length, then its place in the problem, so
--| narrow constraints run first and a wide one sees the changes of many at once.
type Propagation.Key = (Nat, Nat)

type Propagation.Watcher = { key: Propagation.Key, wake: Wake }

--| The problem's constraints by key, and which watch each variable.
type Propagation.Network (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] = {
  constraints: Map Propagation.Key (Constraint v d),
  watchers: Map v (List Propagation.Watcher)
}

--| The constraints still to run, with the variables in each one's scope that changed since it
--| last ran.
type Propagation.Agenda (v: Type) [auto ordV: Ord v] = {
  queue: Set Propagation.Key,
  changed: Map Propagation.Key (Set v)
}

def Problem.network [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): Propagation.Network v d :=
  let keyed := problem.constraints.withIndex.map (entry => ((entry.snd.scope.length, entry.fst), entry.snd))
  {
    constraints = keyed.toMap,
    watchers = keyed.foldLeft Map.empty (acc entry =>
      entry.snd.scope.foldLeft acc (watched variable =>
        watched.insertWith variable [{ key = entry.fst, wake = entry.snd.wake }] (new old => new ++ old)))
  }

def Propagation.Agenda.add [auto ordV: Ord v] (agenda: Propagation.Agenda v) (key: Propagation.Key) (variables: Set v):
    Propagation.Agenda v :=
  { queue = agenda.queue.insert key, changed = agenda.changed.insertWith key variables Set.union }

--| Every constraint, told that all its variables changed.
def Propagation.Network.everything [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d):
    Propagation.Agenda v :=
  network.constraints.foldLeft { queue = Set.empty, changed = Map.empty } (agenda key constraint =>
    agenda.add key constraint.scope.toSet)

--| `agenda` with the constraints `variable`'s change in `store` wakes.
def Propagation.Network.wake [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d) (store: Store v d)
    (agenda: Propagation.Agenda v) (variable: v):
    Propagation.Agenda v :=
  let settled := store.count variable == 1
  (network.watchers.get variable).getOrElse []
    |> .foldLeft agenda (acc watcher =>
      match watcher.wake with
        | WhenNarrowed => acc.add watcher.key (Set.singleton variable)
        | WhenSettled => if settled then acc.add watcher.key (Set.singleton variable) else acc)

--| Runs the constraints on the agenda, narrowest first, each told what changed, until none is
--| left; `None` when one leaves a variable no candidate.
def Propagation.Network.propagate [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d)
    (agenda: Propagation.Agenda v) (store: Store v d):
    Option (Store v d)
    decreasing (store.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None => Some store
    | Some (key, queue) =>
      let rest: Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match network.constraints.get key with
        | None => network.propagate rest store [decreasing := Nat.LexLess.Second byComputing shorter]
        | Some constraint =>
          let changed := (agenda.changed.get key).getOrElse Set.empty
          match store.applyAll (constraint.narrow store changed) with
            | None => None
            | Some (next, narrowed) =>
              if next.size < store.size then network.propagate (narrowed.foldLeft rest (network.wake next)) next
              else network.propagate rest store [decreasing := Nat.LexLess.Second byComputing shorter]

--| The assignment of every variable's value, if all are settled and every constraint holds.
def Problem.leaf [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (store: Store v d):
    List (Assignment v d) :=
  let values := problem.variables.filterMap (variable => (store.value variable).map (value => (variable, value)))
  let assignment := values.toMap
  if values.length == problem.variables.length && problem.constraints.all (.holds assignment) then [assignment] else []

--| Solutions within `store`, at most `limit` of them if one is given. `pending` holds the variables
--| not yet branched on; branching on the unsettled one with the fewest candidates, then on each of
--| them in turn, settles it for good.
def Problem.search [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (network: Propagation.Network v d)
    (limit: Option Nat) (pending: Set v) (agenda: Propagation.Agenda v) (store: Store v d):
    List (Assignment v d)
    decreasing pending.size
:=
  if limit == Some 0 then []
  else
    match network.propagate agenda store with
      | None => []
      | Some narrowed =>
        match picked: pending.toList.filter (variable => narrowed.count variable > 1) |> .minBy narrowed.count with
          | None => problem.leaf narrowed
          | Some chosen =>
            let filtered := (List.minBySome _ narrowed.count chosen picked).left
            let present := (Set.memToList pending chosen).forward (List.memFilter pending.toList _ filtered).left
            (narrowed.candidates chosen).toList.foldLeft [] (found value =>
              match narrowed.apply (Keep chosen (Set.singleton value)) with
                | None => found
                | Some child =>
                  found
                    ++ problem.search network
                      (limit.map (enough => enough - found.length))
                      (pending.remove chosen)
                      (network.wake child { queue = Set.empty, changed = Map.empty } chosen)
                      child
                      [decreasing := Set.removeSmaller pending chosen present])

--| Up to `limit` solutions, in the order search finds them.
def Problem.solutionsUpTo [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (limit: Nat):
    List (Assignment v d) :=
  let network := problem.network
  problem.search network (Some limit) problem.variables.toSet network.everything problem.store

def Problem.solutions [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): List (Assignment v d) :=
  let network := problem.network
  problem.search network None problem.variables.toSet network.everything problem.store

--| Whether a problem has no solution, exactly one, or more: then the first two found.
type Uniqueness (a: Type) =
  | NoSolution
  | OneSolution (solution: a)
  | SeveralSolutions (first: a) (second: a)

--| Search stops at a second solution.
def Problem.only [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): Uniqueness (Assignment v d) :=
  match problem.solutionsUpTo 2 with
    | [solution] => OneSolution solution
    | [first, second, .._] => SeveralSolutions first second
    | [] => NoSolution
