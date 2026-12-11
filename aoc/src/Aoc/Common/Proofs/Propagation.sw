--| Facts about propagation and `deduce` (`Aoc.Common.Constraints`): propagation keeps every solution
--| and so never fails while one is within the store, what `deduce` settles every solution has, and
--| a conflict means there is no solution. Statements from docs/reviews/constraint-solver-proofs.md,
--| section 1; they build on `Aoc.Common.Proofs.Store.applyAllAdmits` and `Store.valueAdmits`.

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bool, Eq, List, Map, Nat, Option, Ord, Result, Set, Void)

--| The propagator law, as the `Propagator` doc words it: whatever it is told changed, its
--| prunings keep every assignment within the store that satisfies `holds`.
def Propagator.Lawful [auto ordV: Ord v] [auto ordD: Ord d] (p: Propagator v d) (holds: Assignment v d → Bool): Prop :=
  ∀ (store: Store v d) (changed: Set v) (a: Assignment v d) => Store.WellFormed v d store
    → store.Admits a
    → holds a
    → ∃ (next: Store v d) (narrowed: List v) => store.applyAll (p.narrow store changed) = Ok (next, narrowed)
      ∧ next.Admits a

--| A solution: exactly the variables, each at a declared value, every constraint holding.
def ConstraintProblem.Solution [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (a: Assignment v d):
    Prop :=
  problem.store.Admits a ∧ ∀ (c: Constraint v d) => c ∈ problem.constraints → c.holds a

--| Every propagator of every constraint is lawful for its constraint's `holds`.
def ConstraintProblem.Lawful [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d): Prop :=
  ∀ (c: Constraint v d) (p: Propagator v d) => c ∈ problem.constraints → p ∈ c.propagators → p.Lawful c.holds

--| A pruning leaves the store's variables as they were. By cases on the pruning, as in
--| `Store.applyWellFormed`: `narrowTo` and `removeNewly` change only the domain (`narrowToShape`,
--| `removeNewlyShape`).
theorem Store.applyVariables ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (applied: store.apply p = Some next):
    next.variables = store.variables :=
  match p with
    | Keep variable values =>
      match m: variable ∈ store.variables with
        | True =>
          match narrowToShape store next variable (values.filter (store.allows variable)) applied with
            | Inl same => rewrite same
            | Inr (_, variables, _) => variables
        | False => rewrite <- Option.someInjective applied
    | KeepWhere variable keep =>
      match found: store.candidates variable with
        | Some candidates =>
          match m: variable ∈ store.variables with
            | True =>
              match narrowToShape store next variable (candidates.filter keep) applied with
                | Inl same => rewrite same
                | Inr (_, variables, _) => variables
            | False => rewrite <- Option.someInjective applied
        | None => rewrite <- Option.someInjective applied
    | Remove variable values =>
      match m: variable ∈ store.variables with
        | False => rewrite <- Option.someInjective applied
        | True =>
          match some: values.any (store.allows variable) with
            | False => rewrite <- Option.someInjective applied
            | True =>
              match dx: store.domains.get variable, vx: store.values variable with
                | Some (Within candidates), _ =>
                  match narrowToShape store next variable (candidates.difference values) applied with
                    | Inl same => rewrite same
                    | Inr (_, variables, _) => variables
                | Some (Excluding removed), Among all =>
                  removeAmongVariables store next variable values removed all applied
                | None, Among all => removeAmongVariables store next variable values Set.empty all applied
                | _, Unrestricted => rewrite <- Option.someInjective applied

theorem removeAmongVariables ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (variable: v) (values removed all: Set d)
    (removing: removeAmong store variable values removed all = Some next):
    next.variables = store.variables :=
  match removeNewlyShape store next variable
    (values.filter (value => value ∈ all && value ∉ removed))
    removed
    all
    removing with
    | Inl same => rewrite same
    | Inr (_, _, variables, _) => variables

--| One step of `applyAll`'s fold.
def applyStep [auto ordV: Ord v] [auto ordD: Ord d] (acc: Result (Store v d, List v) v) (pruning: Pruning v d):
    Result (Store v d, List v) v :=
  acc.flatMap ((current, narrowed) =>
    match current.apply pruning with
      | None => Err pruning.variable
      | Some next =>
        let changed := next.unbounded < current.unbounded || next.size < current.size
        Ok (next, if changed then [pruning.variable, ..narrowed] else narrowed))

--| A failed fold stays failed.
theorem applyStepErr ∀ [auto ordV: Ord v] [auto ordD: Ord d] (prunings: List (Pruning v d)) (e: v):
    prunings.foldLeft (Err e: Result (Store v d, List v) v) applyStep = Err e :=
  match prunings with
    | [] => byComputing
    | [p, ..rest] => applyStepErr rest e

--| The fold keeps a store well formed and its variables, from any store. By induction on the
--| prunings: a failed step makes the whole fold fail (`applyStepErr`), so each step succeeded.
theorem applyAllFromShape ∀ [auto ordV: Ord v] [auto ordD: Ord d] (prunings: List (Pruning v d))
    (current next: Store v d) (narrowed after: List v)
    (wf: Store.WellFormed v d current)
    (done: prunings.foldLeft (Ok (current, narrowed)) applyStep = Ok (next, after)):
    Store.WellFormed v d next ∧ next.variables = current.variables :=
  match prunings with
    | [] =>
      let same: current = next := Eq.cong Pair.fst (Result.okInjective done)
      rewrite <- same then (wf, byComputing)
    | [p, ..rest] =>
      match applied: current.apply p with
        | None => Void.impossible (Result.errNotOk (Eq.trans (applyStepErr rest p.variable).flipped done))
        | Some stepped =>
          let (wfStepped, variablesStepped) :=
            applyAllFromShape rest stepped next _ after (Store.applyWellFormed current stepped p wf applied) done
          (wfStepped, Eq.trans variablesStepped (Store.applyVariables current stepped p applied))

theorem applyAllShape ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v)
    (wf: Store.WellFormed v d store)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    Store.WellFormed v d next ∧ next.variables = store.variables :=
  applyAllFromShape prunings store next [] narrowed wf applied

--| Every propagator, with its constraint's place and scope, as `ConstraintProblem.network` lists them.
def ConstraintProblem.parts [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    List (Nat, List v, Propagator v d) :=
  [ for (place, constraint) in problem.constraints.withIndex,
        propagator in constraint.propagators =>
    (place, constraint.scope, propagator) ]

--| A propagator the network runs belongs to one of the problem's constraints. The network's map is
--| `fromList` of its entries, so a found entry is in the list (`Map.lookupLastMem`); peeling the `map`s
--| and the `withIndex` the list is built with leaves a pair of the comprehension over the
--| constraints and their propagators.
theorem ConstraintProblem.networkEntry ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (key: Aoc.Common.Propagation.Key) (entry: Aoc.Common.Propagation.Entry v d)
    (found: problem.network.propagators.get key = Some entry):
    ∃ (c: Constraint v d) => c ∈ problem.constraints ∧ entry.propagator ∈ c.propagators :=
  let mem := Map.lookupLastMem key _ entry (Eq.trans (Map.getFromList key _).flipped found)
  let (x, inKeyed, same) := List.memMapElim _ (key, entry) _ mem
  let (y, inParts, sameY) := List.memMapElim _ x _ inKeyed
  let (index, (place, scope, propagator)) := y
  let inParts := List.memOfGet _ index _ ((List.memWithIndex _ index (place, scope, propagator)).forward inParts)
  let ((count, constraint), inConstraints, inMap) := ((List.memFlatMap _ (place, scope, propagator) _).forward inParts)
  let (found2, inProps, sameParts) := List.memMapElim _ (place, scope, propagator) _ inMap
  let sameProp: found2 = propagator := Eq.cong (z => z.snd.snd) sameParts
  let sameEntry: ({ constraint = place, propagator }: Aoc.Common.Propagation.Entry v d) = entry :=
    Eq.trans (Eq.cong (z => z.snd.snd) sameY) (Eq.cong Pair.snd same)
  let isPropagator: propagator = entry.propagator := Eq.cong Aoc.Common.Propagation.Entry.propagator sameEntry
  let member := List.memOfGet _ count _ ((List.memWithIndex _ count constraint).forward inConstraints)
  (constraint, member, rewrite <- isPropagator, <- sameProp then inProps)

--| Every propagator the network runs keeps `a` within the store.
def Network.Keeps [auto ordV: Ord v] [auto ordD: Ord d]
    (network: Aoc.Common.Propagation.Network v d) (a: Assignment v d):
    Prop :=
  ∀ (key: Aoc.Common.Propagation.Key) (entry: Aoc.Common.Propagation.Entry v d) (store: Store v d) (changed: Set
      v) => network.propagators.get key = Some entry
    → Store.WellFormed v d store
    → store.Admits a
    → ∃ (next: Store v d) (narrowed: List v) => store.applyAll (entry.propagator.narrow store changed)
      = Ok (next, narrowed)
      ∧ next.Admits a

--| Lawful propagators keep a solution, so the problem's network keeps it.
theorem ConstraintProblem.networkKeeps ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (a: Assignment v d) (lawful: problem.Lawful) (solution: problem.Solution a):
    Network.Keeps problem.network a :=
  key entry store changed found wf within =>
    let (c, inConstraints, inPropagators) := ConstraintProblem.networkEntry problem key entry found
    lawful c entry.propagator inConstraints inPropagators store changed a wf within (solution.right c inConstraints)

--| A propagator that keeps `a` leaves a well-formed store with the same variables admitting it.
theorem stepKeeps ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (network: Aoc.Common.Propagation.Network v d) (a: Assignment v d)
    (keeps: Network.Keeps network a)
    (key: Aoc.Common.Propagation.Key) (entry: Aoc.Common.Propagation.Entry v d) (store next: Store v d)
    (changed: Set v) (narrowed: List v)
    (found: network.propagators.get key = Some entry)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (applied: store.applyAll (entry.propagator.narrow store changed) = Ok (next, narrowed)):
    Store.WellFormed v d next ∧ next.Admits a ∧ next.variables = store.variables :=
  let (kept, keptNarrowed, ok, admits) := keeps key entry store changed found wf within
  let same: kept = next := Eq.cong Pair.fst (Result.okInjective (Eq.trans ok.flipped applied))
  let (wfNext, variables) := applyAllShape store next _ narrowed wf applied
  (wfNext, rewrite <- same then admits, variables)

--| Propagation that keeps `a` at every step keeps it to the end, and never fails. By induction
--| along `propagate` (the same measure): each step is a lawful propagator's, so it succeeds and
--| keeps `a`. Written as a recursion because `match induct` on `propagate` is refused with
--| E-INSTANCE-UNKNOWN-TYPE.
theorem Network.propagateFrom ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (network: Aoc.Common.Propagation.Network v d) (a: Assignment v d)
    (keeps: Network.Keeps network a)
    (agenda: Aoc.Common.Propagation.Agenda v) (store: Store v d)
    (wf: Store.WellFormed v d store) (within: store.Admits a):
    ∃ (next: Store v d) => network.propagate agenda store = Ok next
      ∧ next.Admits a
      ∧ Store.WellFormed v d next
      ∧ next.variables = store.variables
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None =>
      rewrite Aoc.Common.Propagation.Network.propagate.eq.none network agenda store popped then
        (store, byComputing, within, wf, byComputing)
    | Some (key, queue) =>
      let rest: Aoc.Common.Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match isEntry: network.propagators.get key with
        | None =>
          let (final, ran, admits, wfFinal, variables) := Network.propagateFrom network a keeps rest store wf within
          (
            final,
            rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.none network agenda store key queue popped
                    isEntry then
              ran,
            admits,
            wfFinal,
            variables
          )
        | Some entry =>
          match applied: store.applyAll
            (entry.propagator.narrow store ((agenda.changed.get key).getOrElse Set.empty)) with
            | Err variable =>
              let (kept, keptNarrowed, ok, _) :=
                keeps key entry store ((agenda.changed.get key).getOrElse Set.empty) isEntry wf within
              Void.impossible (Result.errNotOk (Eq.trans applied.flipped ok))
            | Ok (next, narrowed) =>
              let (wfNext, admitsNext, variablesNext) :=
                stepKeeps network a keeps key entry store next _ narrowed isEntry wf within applied
              let woken := narrowed.foldLeft rest (network.wake next)
              if fewer: next.unbounded < store.unbounded then
                let (final, ran, admits, wfFinal, variables) :=
                  Network.propagateFrom network a keeps woken next wfNext admitsNext
                (
                  final,
                  rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifTrue network agenda store key
                          queue popped entry isEntry next narrowed applied fewer then
                    ran,
                  admits,
                  wfFinal,
                  Eq.trans variables variablesNext
                )
              else if same: next.unbounded = store.unbounded then
                if smaller: next.size < store.size then
                  let (final, ran, admits, wfFinal, variables) :=
                    Network.propagateFrom network a keeps woken next wfNext admitsNext
                  (
                    final,
                    rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifTrue network
                            agenda store key queue popped entry isEntry next narrowed applied fewer same smaller then
                      ran,
                    admits,
                    wfFinal,
                    Eq.trans variables variablesNext
                  )
                else
                  let (final, ran, admits, wfFinal, variables) :=
                    Network.propagateFrom network a keeps rest store wf within
                  (
                    final,
                    rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifFalse network
                            agenda store key queue popped entry isEntry next narrowed applied fewer same smaller then
                      ran,
                    admits,
                    wfFinal,
                    variables
                  )
              else
                let (final, ran, admits, wfFinal, variables) :=
                  Network.propagateFrom network a keeps rest store wf within
                (
                  final,
                  rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifFalse network agenda
                          store key queue popped entry isEntry next narrowed applied fewer same then
                    ran,
                  admits,
                  wfFinal,
                  variables
                )

--| Propagation keeps every solution, and so never fails while one is within the store. The
--| propagators are lawful and the solution satisfies every constraint, so `ConstraintProblem.networkKeeps`
--| says each step keeps it; `Network.propagateFrom` carries that along the run.
theorem Propagation.Network.propagateKeeps ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store: Store v d) (a: Assignment v d) (lawful: problem.Lawful)
    (wf: Store.WellFormed v d store)
    (solution: problem.Solution a) (within: store.Admits a):
    ∃ (next: Store v d) => problem.network.propagate agenda store = Ok next
      ∧ next.Admits a
      ∧ Store.WellFormed v d next :=
  let (next, ran, admits, wfNext, _) :=
    Network.propagateFrom problem.network a
      (ConstraintProblem.networkKeeps problem a lawful solution)
      agenda
      store
      wf
      within
  (next, ran, admits, wfNext)

theorem deducedInjective ∀ [auto ordV: Ord v] [a b: Assignment v d] (same: Deduced a = Deduced b): a = b := cases

theorem deducedNotConflict ∀ [auto ordV: Ord v] [known: Assignment v d] [x: v] [place: Nat]
    (same: Deduced known = Conflict x place):
    Void :=
  cases

--| The problem's starting store is well formed: no domain has been narrowed yet.
theorem ConstraintProblem.storeWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    Store.WellFormed v d problem.store :=
  {
    withinDeclared = (x cs all got _ => Void.impossible (Option.noneNotSome _ (Eq.trans (Map.getEmpty x).flipped got))),
    excludingDeclared = (x removed got =>
      Void.impossible (Option.noneNotSome _ (Eq.trans (Map.getEmpty x).flipped got))),
    onlyVariables = (x _ => Map.getEmpty x)
  }

--| Propagating from the problem's start keeps a solution, so `deduce` reaches a store admitting it,
--| over the problem's variables.
theorem ConstraintProblem.deduceRuns ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (a: Assignment v d) (lawful: problem.Lawful) (solution: problem.Solution a):
    ∃ (next: Store v d) => problem.deduce = Deduced (next.settled problem.variables)
      ∧ next.Admits a
      ∧ Store.WellFormed v d next
      ∧ next.variables = problem.variables.toSet :=
  let (next, ran, admits, wfNext, variables) :=
    Network.propagateFrom problem.network a
      (ConstraintProblem.networkKeeps problem a lawful solution)
      problem.network.everything
      problem.store
      (ConstraintProblem.storeWellFormed problem)
      solution.left
  let deduced: problem.deduce = Deduced (next.settled problem.variables) := rewrite ran
  (next, deduced, admits, wfNext, variables)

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
  let (next, ran, admits, wfNext, variables) := ConstraintProblem.deduceRuns problem a lawful solution
  let same: next.settled problem.variables = known := deducedInjective (Eq.trans ran.flipped deduced)
  let (inVariables, reads) := settledGet next problem.variables x value (rewrite same then settled)
  let declared: x ∈ next.variables :=
    rewrite variables then (Set.containsFromListIff problem.variables x).backward inVariables
  Store.valueAdmits next a x value wfNext admits declared reads

--| A conflict means no solution: propagation can't fail while one exists.
theorem ConstraintProblem.deduceConflict ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (x: v)
    (place: Nat) (a: Assignment v d) (lawful: problem.Lawful)
    (conflict: problem.deduce = Conflict x place):
    ¬problem.Solution a :=
  solution =>
    let (next, ran, _) := ConstraintProblem.deduceRuns problem a lawful solution
    deducedNotConflict (Eq.trans ran.flipped conflict)

theorem foldKeepsQueued ∀ [auto ordV: Ord v]
    (key: Aoc.Common.Propagation.Key) (step: Aoc.Common.Propagation.Agenda v → a → Aoc.Common.Propagation.Agenda v)
    (keeps: ∀ (acc: Aoc.Common.Propagation.Agenda v) (x: a) => key ∈ acc.queue → key ∈ (step acc x).queue)
    (xs: List a) (acc: Aoc.Common.Propagation.Agenda v)
    (queued: key ∈ acc.queue):
    key ∈ (xs.foldLeft acc step).queue :=
  match xs with
    | [] => queued
    | [x, ..rest] => foldKeepsQueued key step keeps rest (step acc x) (keeps acc x queued)

theorem wakeKeepsQueued ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (store: Store v d) (key: Aoc.Common.Propagation.Key) (agenda: Aoc.Common.Propagation.Agenda v) (variable: v)
    (queued: key ∈ agenda.queue):
    key ∈ (network.wake store agenda variable).queue :=
  foldKeepsQueued key _
    (acc watcher member =>
      match watcher.wake with
        | WhenNarrowed => Set.containsInsertMono acc.queue watcher.key key member
        | WhenSettled =>
          match store.count variable == Some 1 with
            | True => Set.containsInsertMono acc.queue watcher.key key member
            | False => member) _
    agenda
    queued

theorem popMinKeeps ∀ [auto ord: Ord k] (s rest: Set k) (least key: k)
    (popped: s.popMin = Some (least, rest))
    (member: key ∈ s)
    (other: key ≠ least):
    key ∈ rest :=
  let (_, same) := Set.popMinSome s least rest popped
  rewrite same, Set.containsRemoveOther s least key other then member

--| A propagator queued when propagation starts runs, and succeeds, before propagation ends well.
theorem Network.propagateRan ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store final: Store v d)
    (ran: network.propagate agenda store = Ok final)
    (key: Aoc.Common.Propagation.Key) (entry: Aoc.Common.Propagation.Entry v d)
    (found: network.propagators.get key = Some entry)
    (queued: key ∈ agenda.queue)
    (wf: Store.WellFormed v d store) (counted: store.Counted):
    ∃ (s: Store v d) (changed: Set v) (next: Store v d) (narrowed: List v) => s.applyAll
      (entry.propagator.narrow s changed)
      = Ok (next, narrowed)
      ∧ s.variables = store.variables
      ∧ Store.WellFormed v d s
      ∧ s.Counted
      ∧ next.KeepsSettled final
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  let pop := agenda.queue.popMin
  match popped: pop with
    | None =>
      let (_, least) := Set.minOfContains agenda.queue key queued
      Void.impossible (Option.noneNotSome _ (Eq.trans (Set.popMinNone agenda.queue popped).flipped least))
    | Some (first, queue) =>
      let rest: Aoc.Common.Propagation.Agenda v := { queue, changed = agenda.changed.remove first }
      let shorter := Set.sizePopMin agenda.queue first queue popped
      let stays: key ≠ first → key ∈ rest.queue := popMinKeeps agenda.queue queue first key popped queued
      let lookup := network.propagators.get first
      match isEntry: lookup with
        | None =>
          let other: key ≠ first := same => Option.someNotNone _ (Eq.trans found.flipped (rewrite same then isEntry))
          Network.propagateRan network rest store final
            (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.none network agenda store first queue popped
                    isEntry then
              ran)
            key
            entry
            found
            (stays other)
            wf
            counted
        | Some firstEntry =>
          let step :=
            store.applyAll (firstEntry.propagator.narrow store ((agenda.changed.get first).getOrElse Set.empty))
          match applied: step with
            | Err variable =>
              Void.impossible
                (Result.errNotOk
                  (Eq.trans
                    (Aoc.Common.Propagation.Network.propagate.eq.alt2.some.err network agenda store first queue popped
                        firstEntry isEntry variable applied).flipped
                    ran))
            | Ok (next, narrowed) =>
              if same: key = first then
                let sameEntry: firstEntry = entry :=
                  Option.someInjective (Eq.trans isEntry.flipped (rewrite <- same then found))
                let (countedNext, order, _) := Store.applyAllCounted store next _ narrowed wf counted applied
                let (wfNext, _) := applyAllShape store next _ narrowed wf applied
                let woken := narrowed.foldLeft rest (network.wake next)
                let keepsFinal: next.KeepsSettled final :=
                  if fewer: next.unbounded < store.unbounded then
                    (Network.propagateSettled network woken next final
                      (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifTrue network agenda store
                              first queue popped firstEntry isEntry next narrowed applied fewer then
                        ran)
                      wfNext
                      countedNext).left
                  else if equal: next.unbounded = store.unbounded then
                    if smaller: next.size < store.size then
                      (Network.propagateSettled network woken next final
                        (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifTrue
                                network agenda store first queue popped firstEntry isEntry next narrowed applied fewer
                                equal smaller then
                          ran)
                        wfNext
                        countedNext).left
                    else
                      let unchanged: next = store := match order with
                        | Inl kept => kept
                        | Inr (Inl less) => Void.impossible (fewer less)
                        | Inr (Inr (Both _ less)) => Void.impossible (smaller less)
                      rewrite unchanged then
                        (Network.propagateSettled network rest store final
                          (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifFalse
                                  network agenda store first queue popped firstEntry isEntry next narrowed applied fewer
                                  equal smaller then
                            ran)
                          wf
                          counted).left
                  else
                    let unchanged: next = store := match order with
                      | Inl kept => kept
                      | Inr (Inl less) => Void.impossible (fewer less)
                      | Inr (Inr (Both same _)) => Void.impossible (equal same)
                    rewrite unchanged then
                      (Network.propagateSettled network rest store final
                        (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifFalse network
                                agenda store first queue popped firstEntry isEntry next narrowed applied fewer
                                equal then
                          ran)
                        wf
                        counted).left
                (
                  store,
                  (agenda.changed.get first).getOrElse Set.empty,
                  next,
                  narrowed,
                  rewrite <- sameEntry then applied,
                  byComputing,
                  wf,
                  counted,
                  keepsFinal
                )
              else
                let woken := narrowed.foldLeft rest (network.wake next)
                let (wfNext, variablesNext) := applyAllShape store next _ narrowed wf applied
                let (countedNext, _, _) := Store.applyAllCounted store next _ narrowed wf counted applied
                let onward: (∃ (s: Store v d) (changed: Set v) (after: Store v d) (more: List v) => s.applyAll
                  (entry.propagator.narrow s changed)
                  = Ok (after, more)
                  ∧ s.variables = next.variables
                  ∧ Store.WellFormed v d s
                  ∧ s.Counted
                  ∧ after.KeepsSettled final)
                  → ∃ (s: Store v d) (changed: Set v) (after: Store v d) (more: List v) => s.applyAll
                    (entry.propagator.narrow s changed)
                    = Ok (after, more)
                    ∧ s.variables = store.variables
                    ∧ Store.WellFormed v d s
                    ∧ s.Counted
                    ∧ after.KeepsSettled final :=
                  later =>
                    let (s, changed, after, more, ok, variables, wfS, countedS, keeps) := later
                    (s, changed, after, more, ok, Eq.trans variables variablesNext, wfS, countedS, keeps)
                let wokenQueued: key ∈ woken.queue :=
                  foldKeepsQueued key
                    (network.wake next)
                    (acc x member => wakeKeepsQueued network next key acc x member)
                    narrowed
                    rest
                    (stays same)
                if fewer: next.unbounded < store.unbounded then
                  onward
                    (Network.propagateRan network woken next final
                      (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifTrue network agenda store
                              first queue popped firstEntry isEntry next narrowed applied fewer then
                        ran)
                      key
                      entry
                      found
                      wokenQueued
                      wfNext
                      countedNext)
                else if equal: next.unbounded = store.unbounded then
                  if smaller: next.size < store.size then
                    onward
                      (Network.propagateRan network woken next final
                        (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifTrue
                                network agenda store first queue popped firstEntry isEntry next narrowed applied fewer
                                equal smaller then
                          ran)
                        key
                        entry
                        found
                        wokenQueued
                        wfNext
                        countedNext)
                  else
                    Network.propagateRan network rest store final
                      (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifFalse
                              network agenda store first queue popped firstEntry isEntry next narrowed applied fewer
                              equal smaller then
                        ran)
                      key
                      entry
                      found
                      (stays same)
                      wf
                      counted
                else
                  Network.propagateRan network rest store final
                    (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifFalse network
                            agenda store first queue popped firstEntry isEntry next narrowed applied fewer equal then
                      ran)
                    key
                    entry
                    found
                    (stays same)
                    wf
                    counted

--| The network's entries, keyed, as `ConstraintProblem.network` builds them.
def ConstraintProblem.keyed [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    List (Aoc.Common.Propagation.Key, List v, Aoc.Common.Propagation.Entry v d) :=
  problem.parts.withIndex
    |> .map ((index, (place, scope, propagator)) =>
      ((scope.length, index), scope, ({ constraint = place, propagator }: Aoc.Common.Propagation.Entry v d)))

theorem ConstraintProblem.partsMem ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (c: Constraint v d)
    (inConstraints: c ∈ problem.constraints) (p: Propagator v d)
    (inPropagators: p ∈ c.propagators):
    ∃ (place: Nat) => (place, c.scope, p) ∈ problem.parts :=
  let (i, got) := List.getOfMem problem.constraints c inConstraints
  (
    i,
    List.memFlatMapIntro _
      (i, c)
      (i, c.scope, p)
      problem.constraints.withIndex
      ((List.memWithIndex problem.constraints i c).backward got)
      (List.memMap c.propagators p inPropagators (propagator => (i, c.scope, propagator)))
  )

theorem ConstraintProblem.keyedEntry ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (key: Aoc.Common.Propagation.Key) (scope: List v) (entry: Aoc.Common.Propagation.Entry v d)
    (member: (key, scope, entry) ∈ problem.keyed):
    ∃ (found: Aoc.Common.Propagation.Entry v d) => problem.network.propagators.get key = Some found
      ∧ found.propagator = entry.propagator :=
  let project := (item: (Aoc.Common.Propagation.Key, List v, Aoc.Common.Propagation.Entry v d)) =>
    (item.fst, item.snd.snd)
  let projected: (key, entry) ∈ problem.keyed.map project :=
    List.memMap problem.keyed (key, scope, entry) member project
  let (found, look) := Map.lookupLastSome key (problem.keyed.map project) entry projected
  let got: problem.network.propagators.get key = Some found := Eq.trans (Map.getFromList key _) look
  let mem := Map.lookupLastMem key _ found look
  let ((k1, s1, e1), inKeyed, sameY) := List.memMapElim project (key, found) problem.keyed mem
  let ((i1, (pl1, sc1, pr1)), inIndexed1, same1) := List.memMapElim _ (k1, s1, e1) problem.parts.withIndex inKeyed
  let ((i0, (pl0, sc0, pr0)), inIndexed0, same0) := List.memMapElim _ (key, scope, entry) problem.parts.withIndex member
  let index: i1 = i0 := calc i1
    _ = k1.snd := Eq.cong (.fst.snd) same1
    _ = key.snd := Eq.cong (.fst.snd) sameY
    _ = i0 := (Eq.cong (.fst.snd) same0).flipped
  let get1 := (List.memWithIndex problem.parts i1 (pl1, sc1, pr1)).forward inIndexed1
  let get0 := (List.memWithIndex problem.parts i0 (pl0, sc0, pr0)).forward inIndexed0
  let samePart: (pl1, sc1, pr1) = (pl0, sc0, pr0) :=
    Option.someInjective (Eq.trans get1.flipped (rewrite index then get0))
  let sameProp: found.propagator = entry.propagator := calc found.propagator
    _ = e1.propagator := (Eq.cong (.snd.propagator) sameY).flipped
    _ = pr1 := (Eq.cong (.snd.snd.propagator) same1).flipped
    _ = pr0 := Eq.cong (.snd.snd) samePart
    _ = entry.propagator := Eq.cong (.snd.snd.propagator) same0
  (found, got, sameProp)

def Watches [auto ordV: Ord v] (m: Map v (List Aoc.Common.Propagation.Watcher))
    (x: v) (key: Aoc.Common.Propagation.Key):
    Prop :=
  ∃ (ws: List Aoc.Common.Propagation.Watcher) (w: Aoc.Common.Propagation.Watcher) => m.get x = Some ws
    ∧ w ∈ ws
    ∧ w.key = key

theorem watchesInsert ∀ [auto ordV: Ord v] (m: Map v (List Aoc.Common.Propagation.Watcher)) (x: v)
    (key: Aoc.Common.Propagation.Key) (y: v) (added: Aoc.Common.Propagation.Watcher)
    (before: Watches m x key):
    Watches (m.insertWith y [added] (new old => new ++ old)) x key :=
  let (ws, w, got, inWs, isKey) := before
  let (grown, Both gotGrown kept) := Map.getInsertWithAppendKeeps m y added x ws got
  (grown, w, gotGrown, kept w inWs, isKey)

theorem watchesInsertHit ∀ [auto ordV: Ord v] (m: Map v (List Aoc.Common.Propagation.Watcher))
    (y: v) (added: Aoc.Common.Propagation.Watcher):
    Watches (m.insertWith y [added] (new old => new ++ old)) y added.key :=
  let (ws, Both got member) := Map.getInsertWithAppendHit m y added
  (ws, added, got, member, byComputing)

theorem ConstraintProblem.watchersHave ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (key: Aoc.Common.Propagation.Key) (scope: List v) (entry: Aoc.Common.Propagation.Entry v d)
    (member: (key, scope, entry) ∈ problem.keyed) (x: v)
    (inScope: x ∈ scope):
    Watches problem.network.watchers x key :=
  List.foldLeftHits
    [q := m => Watches m x key] _
    problem.keyed
    Map.empty
    (key, scope, entry)
    member
    (acc item before =>
      match item with
        | (k', sc', e') =>
          List.foldLeftKeeps [q := m => Watches m x key] _ sc' acc (m y b => watchesInsert m x key y _ b) before)
    (acc =>
      List.foldLeftHits [q := m => Watches m x key] _ scope acc x inScope (m y b => watchesInsert m x key y _ b) (m =>
        watchesInsertHit m x _))

theorem Network.everythingHas ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (x: v) (key: Aoc.Common.Propagation.Key)
    (watches: Watches network.watchers x key):
    key ∈ network.everything.queue :=
  let (ws, w, got, inWs, isKey) := watches
  rewrite Map.foldLeftToList _ _ network.watchers then
    Map.Spec.foldLeftHits
      [q := (agenda: Aoc.Common.Propagation.Agenda v) => key ∈ agenda.queue] _
      network.watchers.toList _
      x
      ws
      ((Map.memToList network.watchers x ws).backward got)
      (acc variable watchers before =>
        foldKeepsQueued key
          (acc' watcher => acc'.add watcher.key (Set.singleton variable))
          (acc' watcher member => Set.containsInsertMono acc'.queue watcher.key key member)
          watchers
          acc
          before)
      (acc =>
        List.foldLeftHits
          [q := (agenda: Aoc.Common.Propagation.Agenda v) => key ∈ agenda.queue] _
          ws
          acc
          w
          inWs
          (acc' watcher member => Set.containsInsertMono acc'.queue watcher.key key member)
          (acc' => rewrite <- isKey then Set.containsInsert w.key acc'.queue))

--| A propagator of a constraint with a variable is on the agenda propagation starts from.
theorem ConstraintProblem.propagatorQueued ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (c: Constraint v d)
    (inConstraints: c ∈ problem.constraints) (p: Propagator v d)
    (inPropagators: p ∈ c.propagators) (x: v)
    (inScope: x ∈ c.scope):
    ∃ (key: Aoc.Common.Propagation.Key) (entry: Aoc.Common.Propagation.Entry v d) => problem.network.propagators.get key
      = Some entry
      ∧ entry.propagator = p
      ∧ key ∈ problem.network.everything.queue :=
  let (place, inParts) := ConstraintProblem.partsMem problem c inConstraints p inPropagators
  let (index, got) := List.getOfMem problem.parts _ inParts
  let inKeyed: (
    (c.scope.length, index),
    c.scope,
    ({ constraint = place, propagator = p }: Aoc.Common.Propagation.Entry v d)
  ) ∈ problem.keyed :=
    List.memMap problem.parts.withIndex
      (index, (place, c.scope, p))
      ((List.memWithIndex problem.parts index (place, c.scope, p)).backward got)
      ((index, (place, scope, propagator)) =>
        ((scope.length, index), scope, ({ constraint = place, propagator }: Aoc.Common.Propagation.Entry v d)))
  let (found, isFound, sameProp) := ConstraintProblem.keyedEntry problem _ c.scope _ inKeyed
  (
    (c.scope.length, index),
    found,
    isFound,
    sameProp,
    Network.everythingHas problem.network x _ (ConstraintProblem.watchersHave problem _ c.scope _ inKeyed x inScope)
  )

--| `deduce` answers only after every propagator of a constraint with a variable has run, and
--| succeeded, on a store over the problem's variables.
theorem ConstraintProblem.deduceRan ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (known: Assignment v d)
    (deduced: problem.deduce = Deduced known) (c: Constraint v d)
    (inConstraints: c ∈ problem.constraints) (p: Propagator v d)
    (inPropagators: p ∈ c.propagators) (x: v)
    (inScope: x ∈ c.scope):
    ∃ (s: Store v d) (changed: Set v) (next: Store v d) (narrowed: List v) (final: Store v d) => s.applyAll
      (p.narrow s changed)
      = Ok (next, narrowed)
      ∧ s.variables = problem.store.variables
      ∧ Store.WellFormed v d s
      ∧ s.Counted
      ∧ next.KeepsSettled final
      ∧ Store.WellFormed v d final
      ∧ final.settled problem.variables = known :=
  let (key, entry, found, isP, queued) :=
    ConstraintProblem.propagatorQueued problem c inConstraints p inPropagators x inScope
  let run := problem.network.propagate problem.network.everything problem.store
  match r: run with
    | Ok final =>
      let same: final.settled problem.variables = known := deducedInjective deduced
      let (_, wfFinal) :=
        Network.propagateSettled problem.network problem.network.everything problem.store final r
          (ConstraintProblem.storeWellFormed problem)
          (ConstraintProblem.storeCounted problem)
      let (s, changed, next, narrowed, ok, variables, wfS, countedS, keeps) :=
        Network.propagateRan problem.network problem.network.everything problem.store final r key entry found queued
          (ConstraintProblem.storeWellFormed problem)
          (ConstraintProblem.storeCounted problem)
      (s, changed, next, narrowed, final, rewrite <- isP then ok, variables, wfS, countedS, keeps, wfFinal, same)

theorem ConstraintProblem.deducedVariables ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (known: Assignment v d)
    (deduced: problem.deduce = Deduced known)
    (x: v) (value: d)
    (got: known.get x = Some value):
    x ∈ problem.variables :=
  let run := problem.network.propagate problem.network.everything problem.store
  match r: run with
    | Ok final =>
      let same: final.settled problem.variables = known := deducedInjective deduced
      (settledGet final problem.variables x value (rewrite same then got)).left
