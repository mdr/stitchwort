--| Prototype (SW-6601): the constraint solver's propagation with variables numbered 0 to n - 1,
--| the store, watchers, propagators and agenda in arrays, and each variable's declared values
--| read once into the store. Only what `deduce` needs; not proved.

namespace Aoc.Scratch.SolverArr2
import Std (Array, List, Map, Nat, Option, Result, Set)
import Aoc.Common (Pruning, Values, Wake)

type Store (d: Type) [auto ordD: Ord d] = {
  domains: Array (Option (Set d)),
  unbounded: Nat,
  size: Nat
}

def Store.candidates [auto ordD: Ord d] (store: Store d) (variable: Nat): Option (Set d) :=
  match store.domains.get variable with
    | Some domain => domain
    | None => None

def Store.value [auto ordD: Ord d] (store: Store d) (variable: Nat): Option d := match store.candidates variable with
  | Some candidates => if candidates.size == 1 then candidates.min else None
  | None => None

--| The store with `variable` narrowed to `kept`, and whether that changed it; `None` if `kept`
--| is empty.
def Store.narrowTo [auto ordD: Ord d] (store: Store d) (variable: Nat) (kept: Set d): Option (Store d, Bool) :=
  if kept.isEmpty then None
  else
    let before := store.candidates variable
    match store with
      | { domains, unbounded, size } =>
        match before with
          | Some old =>
            if kept.size == old.size then Some ({ domains, unbounded, size }, False)
            else
              Some (
                { domains = domains.set variable (Some kept), unbounded, size = size - (old.size - kept.size) },
                True
              )
          | None => Some (
            { domains = domains.set variable (Some kept), unbounded = unbounded - 1, size = size + kept.size },
            True
          )

def Store.apply [auto ordD: Ord d] (store: Store d) (pruning: Pruning Nat d): Option (Store d, Bool) :=
  match pruning with
    | Keep variable values =>
      match store.candidates variable with
        | Some candidates => store.narrowTo variable (values.filter (value => value ∈ candidates))
        | None => store.narrowTo variable values
    | KeepWhere variable keep =>
      match store.candidates variable with
        | Some candidates => store.narrowTo variable (candidates.filter keep)
        | None => Some (store, False)
    | Remove variable values =>
      match store.candidates variable with
        | Some candidates => store.narrowTo variable (candidates.difference values)
        | None => Some (store, False)

def Store.applyAll [auto ordD: Ord d] (store: Store d) (prunings: List (Pruning Nat d)) (narrowed: List Nat):
    Result (Store d, List Nat) Nat :=
  match prunings with
    | [] => Ok (store, narrowed)
    | [pruning, ..rest] =>
      match store.apply pruning with
        | None => Err pruning.variable
        | Some (next, changed) => next.applyAll rest (if changed then [pruning.variable, ..narrowed] else narrowed)

type Propagator (d: Type) [auto ordD: Ord d] = {
  wake: Wake,
  narrow: Store d → Set Nat → List (Pruning Nat d)
}

type Constraint (d: Type) [auto ordD: Ord d] = {
  scope: List Nat,
  propagators: List (Propagator d),
  holds: Store d → Bool
}

--| Variables are 0 to `count - 1`.
type Problem (d: Type) [auto ordD: Ord d] = {
  count: Nat,
  values: Nat → Values d,
  constraints: List (Constraint d)
}

def Constraint.link [auto ordD: Ord d] (first second: Nat)
    (related: d → d → Bool) (enforcedBy: List (Nat → Nat → (d → d → Bool) → Propagator d)):
    Constraint d :=
  {
    scope = [first, second],
    propagators = enforcedBy.map (make => make first second related),
    holds = store =>
      match store.value first, store.value second with
        | Some one, Some other => related one other
        | _, _ => False
  }

def Propagator.full [auto ordD: Ord d] (first second: Nat) (related: d → d → Bool): Propagator d := {
  wake = WhenNarrowed,
  narrow = store _ =>
    match store.candidates first, store.candidates second with
      | Some firsts, Some seconds => [
        KeepWhere second (other => firsts.any (one => related one other)),
        KeepWhere first (one => seconds.any (other => related one other))
      ]
      | _, _ => []
}

def Problem.store [auto ordD: Ord d] (problem: Problem d): Store d :=
  let domains := Array.tabulate problem.count (variable =>
    match problem.values variable with
      | Among candidates => Some candidates
      | Unrestricted => None)
  {
    domains,
    unbounded = domains.toList.count (matches | None),
    size = domains.toList.foldLeft 0 (total domain =>
      match domain with
        | Some candidates => total + candidates.size
        | None => total)
  }

type Entry (d: Type) [auto ordD: Ord d] = {
  constraint: Nat,
  propagator: Propagator d
}

type Watcher = { key: Nat, wake: Wake }

--| Propagators numbered in the order they run: by scope length, then place in the problem.
type Network (d: Type) [auto ordD: Ord d] = {
  propagators: Array (Entry d),
  watchers: Array (List Watcher)
}

type Agenda = { queue: Set Nat, changed: Map Nat (Set Nat) }

def Problem.network [auto ordD: Ord d] (problem: Problem d): Network d :=
  let keyed :=
    [ for (place, constraint) in problem.constraints.withIndex,
          propagator in constraint.propagators =>
      (place, constraint.scope, propagator) ]
      |> .withIndex
      |> .sortOn ((index, (_, scope, _)) => (scope.length, index))
      |> .withIndex
      |> .map ((key, (_, (place, scope, propagator))) => (key, scope, ({ constraint = place, propagator }: Entry d)))
  {
    propagators = keyed.map ((_, _, entry) => entry) |> .toArray,
    watchers = keyed.foldLeft (Array.replicate problem.count []) (acc (key, scope, entry) =>
      scope.foldLeft acc (watched variable =>
        watched.modify variable (old => [{ key, wake = entry.propagator.wake }, ..old])))
  }

def Agenda.add (agenda: Agenda) (key variable: Nat): Agenda := match agenda with
  | { queue, changed } =>
    { queue = queue.insert key, changed = changed.insertWith key (Set.singleton variable) Set.union }

def Network.everything [auto ordD: Ord d] (network: Network d): Agenda :=
  network.watchers.toList.withIndex.foldLeft { queue = Set.empty, changed = Map.empty } (agenda (variable, watchers) =>
    watchers.foldLeft agenda (acc watcher => acc.add watcher.key variable))

def Network.wake [auto ordD: Ord d] (network: Network d) (store: Store d) (agenda: Agenda) (variable: Nat): Agenda :=
  let settled := (store.candidates variable).map (.size) == Some 1
  network.watchers.getOr variable []
    |> .foldLeft agenda (acc watcher =>
      match watcher.wake with
        | WhenNarrowed =>
          match acc with
            | { queue, changed } => { queue = queue.insert watcher.key, changed }
        | WhenSettled => if settled then acc.add watcher.key variable else acc)

def Network.propagate [auto ordD: Ord d] (network: Network d) (agenda: Agenda) (store: Store d) (fuel: Nat):
    Result (Store d) (Nat, Nat) :=
  match agenda with | { queue, changed } => network.propagateParts queue changed store fuel

def Network.propagateParts [auto ordD: Ord d] (network: Network d) (queue: Set Nat) (changed: Map Nat (Set Nat))
    (store: Store d) (fuel: Nat):
    Result (Store d) (Nat, Nat) :=
  match fuel with
    | Zero => Ok store
    | Succ more =>
      match queue.popMin with
        | None => Ok store
        | Some (key, queue) =>
          let told := changed.getOr key Set.empty
          let cleared := changed.remove key
          match network.propagators.get key with
            | None => network.propagateParts queue cleared store more
            | Some entry =>
              match store.applyAll (entry.propagator.narrow store told) [] with
                | Err variable => Err (variable, entry.constraint)
                | Ok (next, narrowed) =>
                  match narrowed.foldLeft { queue, changed = cleared } (network.wake next) with
                    | { queue, changed } => network.propagateParts queue changed next more

--| Every settled variable's value, or the variable left no value with its constraint.
def Problem.deduce [auto ordD: Ord d] (problem: Problem d): Result (Map Nat d) (Nat, Nat) :=
  let network := problem.network
  match network.propagate network.everything problem.store 1000000000 with
    | Ok store =>
      Ok
        (store.domains.toList.withIndex.filterMap ((variable, domain) =>
          match domain with
            | Some candidates => if candidates.size == 1 then candidates.min.map (value => (variable, value)) else None
            | None => None)
          |> .toMap)
    | Err failure => Err failure

--| A copy whose domains array is its own, for a search branch that changes it while the
--| parent's store is still needed.
def Store.copyStore [auto ordD: Ord d] (store: Store d): Store d := match store with
  | { domains, unbounded, size } => { domains = domains.copy, unbounded, size }
