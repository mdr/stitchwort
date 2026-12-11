--| Prototype (SW-6601): as `Aoc.Scratch.SolverArr`, with each variable's candidates a bit mask
--| over its declared values (a list read once), instead of a `Set`. A variable without a finite
--| set of values is never narrowed here. Only what `deduce` needs; not proved.

namespace Aoc.Scratch.SolverBits
import Std (Array, List, Map, Nat, Option, Result, Set)
import Aoc.Common (Pruning, Values, Wake)

type Store (d: Type) [auto ordD: Ord d] = {
  declared: Array (List d),
  masks: Array (Option Nat),
  unbounded: Nat,
  size: Nat
}

def maskKeep (values: List d) (mask: Nat) (keep: d → Bool): Nat := match values with
  | [] => 0
  | [value, ..rest] =>
    let here := if mask % 2 == 1 && keep value then 1 else 0
    here + 2 * maskKeep rest (mask / 2) keep

def maskList (values: List d) (mask: Nat): List d := match values with
  | [] => []
  | [value, ..rest] => if mask % 2 == 1 then [value, ..maskList rest (mask / 2)] else maskList rest (mask / 2)

def maskCount (values: List d) (mask: Nat): Nat := match values with
  | [] => 0
  | [_, ..rest] => mask % 2 + maskCount rest (mask / 2)

def Store.candidates [auto ordD: Ord d] (store: Store d) (variable: Nat): Option (List d) :=
  match store.masks.get variable, store.declared.get variable with
    | Some (Some mask), Some values => Some (maskList values mask)
    | _, _ => None

def Store.value [auto ordD: Ord d] (store: Store d) (variable: Nat): Option d := match store.candidates variable with
  | Some [value] => Some value
  | _ => None

--| The store with `variable` narrowed by `keep`, and whether that changed it; `None` if nothing
--| is left.
def Store.narrowBy [auto ordD: Ord d] (store: Store d) (variable: Nat) (keep: d → Bool): Option (Store d, Bool) :=
  match store.masks.get variable, store.declared.get variable with
    | Some (Some mask), Some values =>
      let kept := maskKeep values mask keep
      if kept == 0 then None
      else if kept == mask then Some (store, False)
      else
        match store with
          | { declared, masks, unbounded, size } => Some (
            {
              declared,
              masks = masks.set variable (Some kept),
              unbounded,
              size = size - (maskCount values mask - maskCount values kept)
            },
            True
          )
    | _, _ => Some (store, False)

def Store.apply [auto ordD: Ord d] (store: Store d) (pruning: Pruning Nat d): Option (Store d, Bool) :=
  match pruning with
    | Keep variable values => store.narrowBy variable (value => value ∈ values)
    | KeepWhere variable keep => store.narrowBy variable keep
    | Remove variable values => store.narrowBy variable (value => value ∉ values)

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
  propagators: List (Propagator d)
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
  { scope = [first, second], propagators = enforcedBy.map (make => make first second related) }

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
  let declared := Array.tabulate problem.count (variable =>
    match problem.values variable with
      | Among candidates => candidates.toList
      | Unrestricted => [])
  let masks := Array.tabulate problem.count (variable =>
    match problem.values variable with
      | Among candidates => Some (Nat.pow 2 candidates.size - 1)
      | Unrestricted => None)
  {
    declared,
    masks,
    unbounded = masks.toList.count (matches | None),
    size = declared.toList.foldLeft 0 (total values => total + values.length)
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
  let settled := (store.value variable).isSome
  network.watchers.getOr variable []
    |> .foldLeft agenda (acc watcher =>
      match watcher.wake with
        | WhenNarrowed => acc.add watcher.key variable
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
        ((0 ..< problem.count).filterMap (variable => (store.value variable).map (value => (variable, value)))
          |> .toMap)
    | Err failure => Err failure
