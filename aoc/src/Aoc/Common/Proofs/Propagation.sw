--| Facts about the solver's propagation and `deduce` (`Aoc.Common`, `Solver.sw`): every
--| propagator the network runs is one of the problem's, every one of a constraint with a variable
--| starts on the agenda, propagation keeps every solution and so never fails while one is within
--| the store, what `deduce` settles every solution has, and a conflict means there is no solution.
--| Stage S4 of docs/proposals/array-solver.md, with the statements pinned by
--| docs/reviews/SW-6614-array-solver-statements.md (P2, P6).

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bool, DecEq, Eq, Iff, List, Map, Nat, Numbering, Option, Result, Set, Void)

-- The network's entries

--| The propagators `ConstraintProblem.network` numbers, in the problem's order, before sorting.
def ConstraintProblem.entries [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    List (Aoc.Common.Propagation.Entry v d) :=
  [ for (place, constraint) in problem.constraints.withIndex,
        propagator in constraint.propagators =>
    ({ constraint = place, scope = constraint.scope, propagator }: Aoc.Common.Propagation.Entry v d) ]

--| The entries sorted into run order, each with its place in `entries`.
def ConstraintProblem.sortedEntries [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    List (Nat, Aoc.Common.Propagation.Entry v d) :=
  problem.entries.withIndex |> .sortOn ((place, entry) => (entry.scope.length, place))

def ConstraintProblem.runOrder [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    List (Aoc.Common.Propagation.Entry v d) :=
  problem.sortedEntries.map Pair.snd

theorem ConstraintProblem.networkPropagators ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (numbering: Numbering v):
    (problem.network numbering).propagators = problem.runOrder.toArray :=
  byComputing

--| Sorting keeps each entry beside its place in `entries`.
theorem ConstraintProblem.sortedAt ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (pair: (Nat, Aoc.Common.Propagation.Entry v d))
    (member: pair ∈ problem.sortedEntries):
    problem.entries.get pair.fst = Some pair.snd :=
  let at := (pair: (Nat, Aoc.Common.Propagation.Entry v d)) => problem.entries.get pair.fst = Some pair.snd
  let indexed: List.All at problem.entries.withIndex := List.allOfMem at problem.entries.withIndex (item inside =>
    match item with | (place, entry) => (List.memWithIndex problem.entries place entry).forward inside)
  let sorted: List.All at problem.sortedEntries := List.allSortWith _ at problem.entries.withIndex indexed
  List.allMem at pair problem.sortedEntries sorted member

--| An entry in the network belongs to one of the problem's constraints, and has its scope.
theorem ConstraintProblem.networkEntry ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (numbering: Numbering v) (key: Nat) (entry: Aoc.Common.Propagation.Entry v d)
    (found: (problem.network numbering).propagators.get key = Some entry):
    ∃ ((c: Constraint v d) ∈ problem.constraints) => entry.propagator ∈ c.propagators ∧ entry.scope = c.scope :=
  let got: problem.runOrder.get key = Some entry := rewrite problem.networkPropagators numbering at found then found
  let inRun: entry ∈ problem.sortedEntries.map Pair.snd := List.memOfGet problem.runOrder key entry got
  let (pair, inSorted, isEntry) := List.memMapElim Pair.snd entry problem.sortedEntries inRun
  let at: problem.entries.get pair.fst = Some entry := rewrite <- isEntry then problem.sortedAt pair inSorted
  let inEntries := List.memOfGet problem.entries pair.fst entry at
  let ((place, constraint), inConstraints, inMap) := List.memFlatMap.forward inEntries
  let (propagator, inPropagators, made) := List.memMapElim _ entry constraint.propagators inMap
  let isPropagator: entry.propagator = propagator := (Eq.cong (.propagator) made).flipped
  let isScope: entry.scope = constraint.scope := (Eq.cong (.scope) made).flipped
  let member := List.memOfGet _ place _ ((List.memWithIndex _ place constraint).forward inConstraints)
  (constraint, member, rewrite isPropagator then inPropagators, isScope)

--| `everything` queues every entry whose scope isn't empty (P6).
theorem Network.everythingQueues ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (key: Nat) (entry: Aoc.Common.Propagation.Entry v d)
    (found: network.propagators.get key = Some entry)
    (nonEmpty: entry.scope.isEmpty = False):
    key ∈ network.everything.queue :=
  let member: (key, entry) ∈ network.propagators.toList.withIndex :=
    (List.memWithIndex network.propagators.toList key entry).backward found
  List.foldLeftHits
    [q := (agenda: Aoc.Common.Propagation.Agenda v) => key ∈ agenda.queue] _
    network.propagators.toList.withIndex
    Aoc.Common.Propagation.Agenda.empty
    (key, entry)
    member
    (acc item before =>
      match item with
        | (other, otherEntry) =>
          match e: otherEntry.scope.isEmpty with
            | True => before
            | False => Set.containsInsertMono acc.queue other key before)
    (acc => rewrite nonEmpty then Set.containsInsert acc.queue key)

--| Every propagator of a constraint with a variable has an entry in the network, with the
--| constraint's scope, and starts on the agenda propagation starts from. Its entry is in `entries`, so some entry of the sorted list
--| has its place (sorting is a permutation, `List.anyPerm`), and that entry is it
--| (`ConstraintProblem.sortedAt`); `everything` queues it (`Network.everythingQueues`).
theorem ConstraintProblem.propagatorQueued ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (numbering: Numbering v) (c: Constraint v d)
    (inConstraints: c ∈ problem.constraints) (p: Propagator v d)
    (inPropagators: p ∈ c.propagators) (x: v)
    (inScope: x ∈ c.scope):
    ∃ (key: Nat) (entry: Aoc.Common.Propagation.Entry v d) => (problem.network numbering).propagators.get key
      = Some entry
      ∧ entry.propagator = p
      ∧ key ∈ (problem.network numbering).everything.queue
      ∧ entry.scope = c.scope :=
  let (place, got) := List.getOfMem problem.constraints c inConstraints
  let made: Aoc.Common.Propagation.Entry v d := { constraint = place, scope = c.scope, propagator = p }
  let inEntries: made ∈ problem.entries :=
    List.memFlatMapIntro _
      (place, c)
      made
      problem.constraints.withIndex
      ((List.memWithIndex problem.constraints place c).backward got)
      (List.memMapIntro c.propagators p inPropagators (propagator =>
        ({ constraint = place, scope = c.scope, propagator }: Aoc.Common.Propagation.Entry v d)))
  let (i, at) := List.getOfMem problem.entries made inEntries
  let atPlace := (pair: (Nat, Aoc.Common.Propagation.Entry v d)) => pair.fst == i
  let anyIndexed: problem.entries.withIndex.any atPlace = True :=
    List.anyOfMem _ atPlace (i, made) (DecEq.refl i) ((List.memWithIndex problem.entries i made).backward at)
  let anySorted: problem.sortedEntries.any atPlace = True :=
    Eq.trans
      (List.anyPerm problem.sortedEntries problem.entries.withIndex
        (List.sortOnPerm problem.entries.withIndex ((place, entry) => (entry.scope.length, place)))
        atPlace)
      anyIndexed
  let (pair, inSorted, isPlace) := List.anyMember _ problem.sortedEntries ((List.anyIff _ _).forward anySorted)
  let samePlace: pair.fst = i := DecEq.sound isPlace
  let sameEntry: pair.snd = made :=
    Option.someInjective
      (calc Some pair.snd
        _ = problem.entries.get pair.fst := (problem.sortedAt pair inSorted).flipped
        _ = problem.entries.get i := rewrite samePlace
        _ = Some made := at)
  let inRun: made ∈ problem.runOrder :=
    rewrite <- sameEntry then List.memMapIntro problem.sortedEntries pair inSorted Pair.snd
  let (key, gotKey) := List.getOfMem problem.runOrder made inRun
  let found: (problem.network numbering).propagators.get key = Some made :=
    rewrite problem.networkPropagators numbering then gotKey
  (
    key,
    made,
    found,
    byComputing,
    Network.everythingQueues (problem.network numbering) key made found (List.notEmptyOfMem c.scope x inScope),
    byComputing
  )

--| Every propagator the network runs keeps `a` within the store.
def Network.Keeps [auto ordV: Ord v] [auto ordD: Ord d]
    (network: Aoc.Common.Propagation.Network v d) (a: Assignment v d):
    Prop :=
  ∀ (key: Nat) (entry: Aoc.Common.Propagation.Entry v d) (store: Store v d) (changed: Set v) => network.propagators.get
      key
    = Some entry
    → Store.WellFormed v d store
    → store.Admits a
    → ∃ (next: Store v d) (narrowed: List v) => store.applyAll (entry.propagator.run store changed)
      = Ok (next, narrowed)
      ∧ next.Admits a

--| A store that admits a solution has exactly the problem's variables: both say which variables
--| the solution gives a value.
theorem ConstraintProblem.admitsVariables ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (store: Store v d) (a: Assignment v d) (solution: problem.Solution a) (within: store.Admits a) (x: v):
    store.Has x ↔ x ∈ problem.variables :=
  let (given, missing, _) := solution
  let (has, hasNot) := within
  {
    forward = held =>
      match inVariables: problem.variables.contains x with
        | True => inVariables
        | False =>
          let (value, got, _) := has x held
          Void.impossible (Option.noneNotSome value (Eq.trans (missing x Bool.falseNotTrue).flipped got)),
    backward = member =>
      match held: store.has x with
        | True => held
        | False =>
          let (value, got, _) := given x member
          Void.impossible (Option.noneNotSome value (Eq.trans (hasNot x Bool.falseNotTrue).flipped got))
  }

--| Lawful propagators keep a solution, so the problem's network keeps it, whatever the numbering.
theorem ConstraintProblem.networkKeeps ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (numbering: Numbering v) (a: Assignment v d) (lawful: problem.Lawful) (solution: problem.Solution a):
    Network.Keeps (problem.network numbering) a :=
  key entry store changed found wf within =>
    let (c, inConstraints, inPropagators, _) := problem.networkEntry numbering key entry found
    let holds := ((problem.solutionStoreIff a).forward solution).right c inConstraints
    lawful c entry.propagator inConstraints inPropagators store changed a wf
      (problem.admitsVariables store a solution within)
      within
      holds

-- Propagation's run, through `propagateKeeping`

theorem Network.propagateOk ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store next: Store v d) (mark: Store.Mark)
    (ran: network.propagateKeeping agenda store store.mark = (next, mark, None)):
    network.propagate agenda store = Ok next :=
  rewrite ran

theorem Network.propagateErr ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store next: Store v d) (mark: Store.Mark) (failure: (v, Nat))
    (ran: network.propagateKeeping agenda store store.mark = (next, mark, Some failure)):
    network.propagate agenda store = Err failure :=
  rewrite ran

theorem Network.propagateSame ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda later: Aoc.Common.Propagation.Agenda v) (store next: Store v d)
    (same: network.propagateKeeping agenda store store.mark = network.propagateKeeping later next next.mark):
    network.propagate agenda store = network.propagate later next :=
  rewrite same

--| A propagator whose prunings narrow nothing hands on to the rest of the agenda and the same
--| store.
theorem Network.propagateKeepingRestart ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (network: Aoc.Common.Propagation.Network v d) (agenda: Aoc.Common.Propagation.Agenda v) (store next: Store v d)
    (key: Nat) (queue: Set Nat) (entry: Aoc.Common.Propagation.Entry v d) (narrowed: List v)
    (wf: Store.WellFormed v d store)
    (popped: agenda.queue.popMin = Some (key, queue))
    (found: network.propagators.get key = Some entry)
    (applied: store.applyAllKeeping (entry.propagator.run store (agenda.changed.getOr key Set.empty))
      = (next, Ok narrowed))
    (same: next = store)
    (none: narrowed = []):
    network.propagateKeeping agenda store store.mark
      = network.propagateKeeping { queue, changed = agenda.changed.remove key } store store.mark :=
  let step := Network.propagateKeepingStep network agenda store next key queue entry narrowed wf popped found applied
  rewrite step, same, none

--| Propagation that keeps `a` at every step keeps it to the end, and never fails; it keeps the
--| store well formed and its variables, and the mark it returns is the final store's. By
--| induction along `propagateKeeping` (the same measure): each step is a propagator that keeps
--| `a`, so its prunings succeed (`Network.propagateKeepingStep`), and either narrow nothing, when
--| the rest of the agenda runs on the same store, or make the store `Smaller`.
theorem Network.propagateFrom ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (network: Aoc.Common.Propagation.Network v d) (a: Assignment v d)
    (keeps: Network.Keeps network a)
    (agenda: Aoc.Common.Propagation.Agenda v) (store: Store v d)
    (wf: Store.WellFormed v d store) (within: store.Admits a):
    ∃ (next: Store v d) => network.propagateKeeping agenda store store.mark = (next, next.mark, None)
      ∧ next.Admits a
      ∧ Store.WellFormed v d next
      ∧ ∀ (x: v) => next.Has x ↔ store.Has x
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None => (
      store,
      Aoc.Common.Propagation.Network.propagateKeeping.eq.none network agenda store store.mark popped,
      within,
      wf,
      x => Iff.refl (store.Has x)
    )
    | Some (key, queue) =>
      let rest: Aoc.Common.Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match found: network.propagators.get key with
        | None =>
          let (final, ran, admits, wfFinal, has) := Network.propagateFrom network a keeps rest store wf within
          let skip :=
            Aoc.Common.Propagation.Network.propagateKeeping.eq.alt2.none network agenda store store.mark key queue
                popped found
          (final, Eq.trans skip ran, admits, wfFinal, has)
        | Some entry =>
          let told := agenda.changed.getOr key Set.empty
          let (next, narrowed, ok, admitsNext) := keeps key entry store told found wf within
          let applied := Store.applyAllKeepingOk store next _ narrowed ok
          let wfNext := Store.applyAllWellFormed store next _ narrowed wf ok
          let ((order, _)) := Store.applyAllCounted store next _ narrowed wf ok
          match order with
            | Inl (same, none) =>
              let (final, ran, admits, wfFinal, has) := Network.propagateFrom network a keeps rest store wf within
              let restart :=
                Network.propagateKeepingRestart network agenda store next key queue entry narrowed wf popped found
                    applied same none
              (final, Eq.trans restart ran, admits, wfFinal, has)
            | Inr (Inl fewer) =>
              let woken := narrowed.foldLeft rest (network.wake next)
              let (final, ran, admits, wfFinal, has) :=
                Network.propagateFrom network a keeps woken next wfNext admitsNext
              let step :=
                Network.propagateKeepingStep network agenda store next key queue entry narrowed wf popped found applied
              (
                final,
                Eq.trans step ran,
                admits,
                wfFinal,
                x => Iff.trans (has x) (Store.applyAllHas store next _ narrowed x ok)
              )
            | Inr (Inr (equal, smaller)) =>
              let woken := narrowed.foldLeft rest (network.wake next)
              let (final, ran, admits, wfFinal, has) :=
                Network.propagateFrom network a keeps woken next wfNext admitsNext
              let step :=
                Network.propagateKeepingStep network agenda store next key queue entry narrowed wf popped found applied
              (
                final,
                Eq.trans step ran,
                admits,
                wfFinal,
                x => Iff.trans (has x) (Store.applyAllHas store next _ narrowed x ok)
              )

--| Propagation keeps every solution, and so never fails while one is within the store. The
--| propagators are lawful and the solution satisfies every constraint, so
--| `ConstraintProblem.networkKeeps` says each step keeps it; `Network.propagateFrom` carries that
--| along the run.
theorem Propagation.Network.propagateKeeps ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (numbering: Numbering v) (agenda: Aoc.Common.Propagation.Agenda v) (store: Store v d)
    (a: Assignment v d) (lawful: problem.Lawful)
    (wf: Store.WellFormed v d store)
    (solution: problem.Solution a) (within: store.Admits a):
    ∃ (next: Store v d) => (problem.network numbering).propagate agenda store = Ok next
      ∧ next.Admits a
      ∧ Store.WellFormed v d next :=
  let (next, ran, admits, wfNext, _) :=
    Network.propagateFrom
      (problem.network numbering)
      a
      (problem.networkKeeps numbering a lawful solution)
      agenda
      store
      wf
      within
  (next, Network.propagateOk (problem.network numbering) agenda store next next.mark ran, admits, wfNext)

--| What a propagation that ends well (`network.propagate agenda store = Ok final`) does to the store:
--| * `keepsSettled`: no settled variable is unsettled.
--| * `wellFormed`: the final store is well formed.
--| * `sameVariables`: the final store has the same variables.
--| * `keeping`: `propagateKeeping` gives the final store with its own mark.
type PropagationTrace (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store final: Store v d): Prop = {
  keepsSettled: store.KeepsSettled final,
  wellFormed: Store.WellFormed v d final,
  sameVariables: ∀ (x: v) => final.Has x ↔ store.Has x,
  keeping: network.propagateKeeping agenda store store.mark = (final, final.mark, None)
}

--| A propagation that ends well keeps settled variables settled, the store well formed and its
--| variables, and returns the final store's mark. By induction along `propagateKeeping`, as
--| `Network.propagateFrom`; a propagator whose prunings fail would make propagation fail.
theorem Network.propagateTrace ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store final: Store v d)
    (ran: network.propagate agenda store = Ok final)
    (wf: Store.WellFormed v d store):
    PropagationTrace v d network agenda store final
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None =>
      let stopped := Aoc.Common.Propagation.Network.propagateKeeping.eq.none network agenda store store.mark popped
      let same: store = final :=
        Result.okInjective (Eq.trans (Network.propagateOk network agenda store store store.mark stopped).flipped ran)
      rewrite <- same then
        {
          keepsSettled = (x settled => settled),
          wellFormed = wf,
          sameVariables = (x => Iff.refl (store.Has x)),
          keeping = stopped
        }
    | Some (key, queue) =>
      let rest: Aoc.Common.Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match found: network.propagators.get key with
        | None =>
          let skip :=
            Aoc.Common.Propagation.Network.propagateKeeping.eq.alt2.none network agenda store store.mark key queue
                popped found
          let { keepsSettled, wellFormed, sameVariables, keeping } :=
            Network.propagateTrace network rest store final
              (Eq.trans (Network.propagateSame network agenda rest store store skip).flipped ran)
              wf
          { keepsSettled, wellFormed, sameVariables, keeping = Eq.trans skip keeping }
        | Some entry =>
          match applied: store.applyAllKeeping (entry.propagator.run store (agenda.changed.getOr key Set.empty)) with
            | (next, Err variable) =>
              let failed :=
                Aoc.Common.Propagation.Network.propagateKeeping.eq.alt2.some.alt1 network agenda store store.mark key
                    queue popped entry found next variable applied
              Void.impossible
                (Result.errNotOk
                  (Eq.trans (Network.propagateErr network agenda store next store.mark _ failed).flipped ran))
            | (next, Ok narrowed) =>
              let ok: store.applyAll (entry.propagator.run store (agenda.changed.getOr key Set.empty))
                = Ok (next, narrowed) :=
                rewrite applied
              let wfNext := Store.applyAllWellFormed store next _ narrowed wf ok
              let (order, keepsNext) := Store.applyAllCounted store next _ narrowed wf ok
              match order with
                | Inl (same, none) =>
                  let restart :=
                    Network.propagateKeepingRestart network agenda store next key queue entry narrowed wf popped found
                        applied same none
                  let { keepsSettled, wellFormed, sameVariables, keeping } :=
                    Network.propagateTrace network rest store final
                      (Eq.trans (Network.propagateSame network agenda rest store store restart).flipped ran)
                      wf
                  { keepsSettled, wellFormed, sameVariables, keeping = Eq.trans restart keeping }
                | Inr (Inl fewer) =>
                  let woken := narrowed.foldLeft rest (network.wake next)
                  let step :=
                    Network.propagateKeepingStep network agenda store next key queue entry narrowed wf popped found
                        applied
                  let { keepsSettled, wellFormed, sameVariables, keeping } :=
                    Network.propagateTrace network woken next final
                      (Eq.trans (Network.propagateSame network agenda woken store next step).flipped ran)
                      wfNext
                  {
                    keepsSettled = (x settled => keepsSettled x (keepsNext x settled)),
                    wellFormed,
                    sameVariables = (x => Iff.trans (sameVariables x) (Store.applyAllHas store next _ narrowed x ok)),
                    keeping = Eq.trans step keeping
                  }
                | Inr (Inr (equal, smaller)) =>
                  let woken := narrowed.foldLeft rest (network.wake next)
                  let step :=
                    Network.propagateKeepingStep network agenda store next key queue entry narrowed wf popped found
                        applied
                  let { keepsSettled, wellFormed, sameVariables, keeping } :=
                    Network.propagateTrace network woken next final
                      (Eq.trans (Network.propagateSame network agenda woken store next step).flipped ran)
                      wfNext
                  {
                    keepsSettled = (x settled => keepsSettled x (keepsNext x settled)),
                    wellFormed,
                    sameVariables = (x => Iff.trans (sameVariables x) (Store.applyAllHas store next _ narrowed x ok)),
                    keeping = Eq.trans step keeping
                  }

--| Propagation never unsettles a variable, and keeps the store well formed.
theorem Network.propagateSettled ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store final: Store v d)
    (ran: network.propagate agenda store = Ok final)
    (wf: Store.WellFormed v d store):
    store.KeepsSettled final ∧ Store.WellFormed v d final :=
  let { keepsSettled, wellFormed, .. } := Network.propagateTrace network agenda store final ran wf
  (keepsSettled, wellFormed)

--| When propagation ends well, `propagateKeeping` gives the final store with that store's own
--| mark (S1's "marks are passed, not read"), so search undoes to it.
theorem Network.propagateKeepingDone ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (network: Aoc.Common.Propagation.Network v d) (agenda: Aoc.Common.Propagation.Agenda v) (store final: Store v d)
    (wf: Store.WellFormed v d store)
    (ran: network.propagate agenda store = Ok final):
    network.propagateKeeping agenda store store.mark = (final, final.mark, None) :=
  let { keeping, .. } := Network.propagateTrace network agenda store final ran wf
  keeping

-- A queued propagator runs

theorem Agenda.addKeepsQueued ∀ [auto ordV: Ord v] (agenda: Aoc.Common.Propagation.Agenda v)
    (watcher: Aoc.Common.Propagation.Watcher) (variable: v) (key: Nat)
    (queued: key ∈ agenda.queue):
    key ∈ (agenda.add watcher variable).queue :=
  match agenda with | { queue, changed } => Set.containsInsertMono queue watcher.key key queued

theorem Agenda.addIfKeepsQueued ∀ [auto ordV: Ord v] (agenda: Aoc.Common.Propagation.Agenda v)
    (watcher: Aoc.Common.Propagation.Watcher) (variable: v) (key: Nat) (settled: Bool)
    (queued: key ∈ agenda.queue):
    key ∈ (if settled then agenda.add watcher variable else agenda).queue :=
  match settled with
    | True => Agenda.addKeepsQueued agenda watcher variable key queued
    | False => queued

theorem Network.wakeKeepsQueued ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (store: Store v d) (key: Nat) (agenda: Aoc.Common.Propagation.Agenda v) (variable: v)
    (queued: key ∈ agenda.queue):
    key ∈ (network.wake store agenda variable).queue :=
  match n: store.numbering.number variable with
    | None => queued
    | Some number =>
      List.foldLeftKeeps
        [q := (acc: Aoc.Common.Propagation.Agenda v) => key ∈ acc.queue] _
        (network.watchers.getOr number [])
        agenda
        (acc watcher member =>
          match watcher.wake with
            | WhenNarrowed => Agenda.addKeepsQueued acc watcher variable key member
            | WhenSettled => Agenda.addIfKeepsQueued acc watcher variable key _ member)
        queued

theorem Network.wokenKeepsQueued ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (store: Store v d) (key: Nat) (narrowed: List v) (agenda: Aoc.Common.Propagation.Agenda v)
    (queued: key ∈ agenda.queue):
    key ∈ (narrowed.foldLeft agenda (network.wake store)).queue :=
  List.foldLeftKeeps
    [q := (acc: Aoc.Common.Propagation.Agenda v) => key ∈ acc.queue] _
    narrowed
    agenda
    (acc variable member => Network.wakeKeepsQueued network store key acc variable member)
    queued

theorem popMinKeepsExample: 2 ∈ (Set.fromList [1, 2]).remove 1 :=
  Set.memPopMinRestIntro (Set.fromList [1, 2]) ((Set.fromList [1, 2]).remove 1) 1 2 byComputing byComputing (same =>
    cases)

--| A propagator queued when propagation starts runs, and succeeds, before propagation ends well:
--| on a well-formed store with the starting store's variables, and the store its prunings leave
--| keeps what it settled to the end. By induction along `propagateKeeping`: until the key is
--| popped it stays queued (popping another, and waking, keep it), and when it is popped its
--| prunings succeed, or propagation would fail; `Network.propagateTrace` carries what they settle
--| to the end.
theorem Network.propagateRan ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store final: Store v d)
    (ran: network.propagate agenda store = Ok final)
    (key: Nat) (entry: Aoc.Common.Propagation.Entry v d)
    (found: network.propagators.get key = Some entry)
    (queued: key ∈ agenda.queue)
    (wf: Store.WellFormed v d store):
    ∃ (s: Store v d) (changed: Set v) (next: Store v d) (narrowed: List v) => s.applyAll
      (entry.propagator.run s changed)
      = Ok (next, narrowed)
      ∧ (∀ (x: v) => s.Has x ↔ store.Has x)
      ∧ Store.WellFormed v d s
      ∧ s.Counted
      ∧ next.KeepsSettled final
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None =>
      let (_, least) := Set.minOfContains agenda.queue key queued
      Void.impossible (Option.noneNotSome _ (Eq.trans (Set.popMinNone agenda.queue popped).flipped least))
    | Some (first, queue) =>
      let rest: Aoc.Common.Propagation.Agenda v := { queue, changed = agenda.changed.remove first }
      let shorter := Set.sizePopMin agenda.queue first queue popped
      let stays: key ≠ first → key ∈ rest.queue := Set.memPopMinRestIntro agenda.queue queue first key popped queued
      match isEntry: network.propagators.get first with
        | None =>
          let other: key ≠ first := same => Option.someNotNone _ (Eq.trans found.flipped (rewrite same then isEntry))
          let skip :=
            Aoc.Common.Propagation.Network.propagateKeeping.eq.alt2.none network agenda store store.mark first queue
                popped isEntry
          Network.propagateRan network rest store final
            (Eq.trans (Network.propagateSame network agenda rest store store skip).flipped ran)
            key
            entry
            found
            (stays other)
            wf
        | Some firstEntry =>
          let told := agenda.changed.getOr first Set.empty
          match applied: store.applyAllKeeping (firstEntry.propagator.run store told) with
            | (next, Err variable) =>
              let failed :=
                Aoc.Common.Propagation.Network.propagateKeeping.eq.alt2.some.alt1 network agenda store store.mark first
                    queue popped firstEntry isEntry next variable applied
              Void.impossible
                (Result.errNotOk
                  (Eq.trans (Network.propagateErr network agenda store next store.mark _ failed).flipped ran))
            | (next, Ok narrowed) =>
              let ok: store.applyAll (firstEntry.propagator.run store told) = Ok (next, narrowed) := rewrite applied
              let wfNext := Store.applyAllWellFormed store next _ narrowed wf ok
              let woken := narrowed.foldLeft rest (network.wake next)
              let step :=
                Network.propagateKeepingStep network agenda store next first queue firstEntry narrowed wf popped isEntry
                    applied
              let ranNext: network.propagate woken next = Ok final :=
                Eq.trans (Network.propagateSame network agenda woken store next step).flipped ran
              if same: key = first then
                let sameEntry: firstEntry = entry :=
                  Option.someInjective (Eq.trans isEntry.flipped (rewrite <- same then found))
                let (keepsFinal, _) := Network.propagateSettled network woken next final ranNext wfNext
                (
                  store,
                  told,
                  next,
                  narrowed,
                  rewrite <- sameEntry then ok,
                  x => Iff.refl (store.Has x),
                  wf,
                  wf.counted,
                  keepsFinal
                )
              else
                let onward: (∃ (s: Store v d) (changed: Set v) (after: Store v d) (more: List v) => s.applyAll
                  (entry.propagator.run s changed)
                  = Ok (after, more)
                  ∧ (∀ (x: v) => s.Has x ↔ next.Has x)
                  ∧ Store.WellFormed v d s
                  ∧ s.Counted
                  ∧ after.KeepsSettled final)
                  → ∃ (s: Store v d) (changed: Set v) (after: Store v d) (more: List v) => s.applyAll
                    (entry.propagator.run s changed)
                    = Ok (after, more)
                    ∧ (∀ (x: v) => s.Has x ↔ store.Has x)
                    ∧ Store.WellFormed v d s
                    ∧ s.Counted
                    ∧ after.KeepsSettled final :=
                  later =>
                    let (s, changed, after, more, okLater, has, wfS, countedS, keeps) := later
                    (
                      s,
                      changed,
                      after,
                      more,
                      okLater,
                      x => Iff.trans (has x) (Store.applyAllHas store next _ narrowed x ok),
                      wfS,
                      countedS,
                      keeps
                    )
                let wokenQueued: key ∈ woken.queue :=
                  Network.wokenKeepsQueued network next key narrowed rest (stays same)
                let (order, _) := Store.applyAllCounted store next _ narrowed wf ok
                match order with
                  | Inl (sameStore, none) =>
                    let restart :=
                      Network.propagateKeepingRestart network agenda store next first queue firstEntry narrowed wf
                          popped isEntry applied sameStore none
                    Network.propagateRan network rest store final
                      (Eq.trans (Network.propagateSame network agenda rest store store restart).flipped ran)
                      key
                      entry
                      found
                      (stays same)
                      wf
                  | Inr (Inl fewer) =>
                    onward (Network.propagateRan network woken next final ranNext key entry found wokenQueued wfNext)
                  | Inr (Inr (equal, smaller)) =>
                    onward (Network.propagateRan network woken next final ranNext key entry found wokenQueued wfNext)

-- deduce

theorem deducedInjective ∀ [auto ordV: Ord v] [a b: Assignment v d] (same: Deduced a = Deduced b): a = b := cases

theorem deducedNotConflict ∀ [auto ordV: Ord v] [known: Assignment v d] [x: v] [place: Nat]
    (same: Deduced known = Conflict x place):
    Void :=
  cases

--| Propagating from the problem's start keeps a solution, so `deduce` reaches a store admitting it,
--| over the problem's variables.
theorem ConstraintProblem.deduceRuns ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (a: Assignment v d) (lawful: problem.Lawful) (solution: problem.Solution a):
    ∃ (next: Store v d) => problem.deduce = Deduced (next.settled problem.variables.toList)
      ∧ next.Admits a
      ∧ Store.WellFormed v d next
      ∧ ∀ (x: v) => next.Has x ↔ x ∈ problem.variables :=
  let store := problem.store
  let network := problem.network store.numbering
  let (next, ranKeeping, admits, wfNext, has) :=
    Network.propagateFrom network a
      (problem.networkKeeps store.numbering a lawful solution)
      network.everything
      store
      (ConstraintProblem.storeWellFormed problem)
      (problem.solutionAdmits a solution)
  let ran: network.propagate network.everything store = Ok next :=
    Network.propagateOk network network.everything store next next.mark ranKeeping
  let deduced: problem.deduce = Deduced (next.settled problem.variables.toList) := rewrite ran
  (next, deduced, admits, wfNext, x => Iff.trans (has x) (problem.storeHas x))

--| What `settled` reads off a store: a variable of the list, with its value.
theorem settledGet ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variables: List v) (x: v) (value: d)
    (found: (store.settled variables).get x = Some value):
    x ∈ variables ∧ store.value x = Some value :=
  let listed := Map.lookupLastMem x _ value (Eq.trans (Map.getFromList x _).flipped found)
  let (variable, inVariables, reads) := (List.memFilterMap _ (x, value) variables).forward listed
  match c: store.value variable with
    | Some settledValue =>
      let pair: (variable, settledValue) = (x, value) := Option.someInjective reads
      (
        rewrite <- Eq.cong Pair.fst pair then inVariables,
        rewrite <- Eq.cong Pair.fst pair, <- Eq.cong Pair.snd pair then c
      )

--| What `deduce` settles, every solution has. The solution stays within the store propagation
--| ends in (`ConstraintProblem.deduceRuns`), so a variable settled there has its value (`Store.valueAdmits`).
theorem ConstraintProblem.deduceForced ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (known a: Assignment v d) (x: v) (value: d) (lawful: problem.Lawful)
    (deduced: problem.deduce = Deduced known) (solution: problem.Solution a)
    (settled: known.get x = Some value):
    a.get x = Some value :=
  let (next, ran, admits, _, _) := ConstraintProblem.deduceRuns problem a lawful solution
  let same: next.settled problem.variables.toList = known := deducedInjective (Eq.trans ran.flipped deduced)
  let (_, reads) := settledGet next problem.variables.toList x value (rewrite same then settled)
  Store.valueAdmits next a x value admits reads

--| A conflict means no solution: propagation can't fail while one exists.
theorem ConstraintProblem.deduceConflict ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (x: v)
    (place: Nat) (a: Assignment v d) (lawful: problem.Lawful)
    (conflict: problem.deduce = Conflict x place):
    ¬problem.Solution a :=
  solution =>
    let (next, ran, _) := ConstraintProblem.deduceRuns problem a lawful solution
    deducedNotConflict (Eq.trans ran.flipped conflict)

--| `deduce` answers only after every propagator of a constraint with a variable has run, and
--| succeeded, on a store over the problem's variables.
theorem ConstraintProblem.deduceRan ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (known: Assignment v d)
    (deduced: problem.deduce = Deduced known) (c: Constraint v d)
    (inConstraints: c ∈ problem.constraints) (p: Propagator v d)
    (inPropagators: p ∈ c.propagators) (x: v)
    (inScope: x ∈ c.scope):
    ∃ (s: Store v d) (changed: Set v) (next: Store v d) (narrowed: List v) (final: Store v d) => s.applyAll
      (p.run s changed)
      = Ok (next, narrowed)
      ∧ (∀ (y: v) => s.Has y ↔ problem.store.Has y)
      ∧ Store.WellFormed v d s
      ∧ s.Counted
      ∧ next.KeepsSettled final
      ∧ Store.WellFormed v d final
      ∧ final.settled problem.variables.toList = known :=
  let network := problem.network problem.store.numbering
  let (key, entry, found, isP, queued, _) :=
    ConstraintProblem.propagatorQueued problem problem.store.numbering c inConstraints p inPropagators x inScope
  let run := network.propagate network.everything problem.store
  match r: run with
    | Ok final =>
      let same: final.settled problem.variables.toList = known := deducedInjective deduced
      let (_, wfFinal) :=
        Network.propagateSettled network network.everything problem.store final r
          (ConstraintProblem.storeWellFormed problem)
      let (s, changed, next, narrowed, ok, has, wfS, countedS, keeps) :=
        Network.propagateRan network network.everything problem.store final r key entry found queued
          (ConstraintProblem.storeWellFormed problem)
      (s, changed, next, narrowed, final, rewrite <- isP then ok, has, wfS, countedS, keeps, wfFinal, same)

theorem ConstraintProblem.deducedVariables ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (known: Assignment v d)
    (deduced: problem.deduce = Deduced known)
    (x: v) (value: d)
    (got: known.get x = Some value):
    x ∈ problem.variables :=
  let network := problem.network problem.store.numbering
  let run := network.propagate network.everything problem.store
  match r: run with
    | Ok final =>
      let same: final.settled problem.variables.toList = known := deducedInjective deduced
      (settledGet final problem.variables.toList x value (rewrite same then got)).left
