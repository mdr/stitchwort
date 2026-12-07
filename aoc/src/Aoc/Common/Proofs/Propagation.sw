--| Facts about propagation and `deduce` (`Aoc.Common.Constraints`): propagation keeps every solution
--| and so never fails while one is within the store, what `deduce` settles every solution has, and
--| a conflict means there is no solution. Statements from docs/reviews/constraint-solver-proofs.md,
--| section 1; they build on `Aoc.Common.Proofs.Store.applyAllAdmits` and `Store.valueAdmits`.

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bool, Eq, List, Map, Nat, Option, Result, Set, Void)

--| The propagator law, as the `Propagator` doc words it: whatever it is told changed, its
--| prunings keep every assignment within the store that satisfies `holds`.
def Propagator.Lawful [auto ordV: Ord v] [auto ordD: Ord d] (p: Propagator v d) (holds: Assignment v d → Bool): Prop :=
  ∀ (store: Store v d) (changed: Set v) (a: Assignment v d) => Store.WellFormed v d store
    → store.Admits a
    → holds a
    → ∃ (next: Store v d) (narrowed: List v) => store.applyAll (p.narrow store changed) = Ok (next, narrowed)
      ∧ next.Admits a

--| A solution: exactly the variables, each at a declared value, every constraint holding.
def Problem.Solution [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (a: Assignment v d): Prop :=
  problem.store.Admits a ∧ ∀ (c: Constraint v d) => c ∈ problem.constraints → c.holds a

--| Every propagator of every constraint is lawful for its constraint's `holds`.
def Problem.Lawful [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): Prop :=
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

--| The value `lookupLast` finds is in the list, under the key looked up.
theorem lookupLastMem ∀ [auto ord: Ord k] (key: k) (xs: List (k, v)) (value: v)
    (found: Map.lookupLast key xs = Some value):
    (key, value) ∈ xs :=
  match xs with
    | [(kk, vv), ..rest] =>
      match r: Map.lookupLast key rest with
        | Some x =>
          let same: x = value := Option.someInjective found
          Inr (lookupLastMem key rest value (rewrite <- same then r))
        | None =>
          match c: Ord.compare key kk with
            | Equal =>
              let sameKey: key = kk := ord.equal key kk c
              let sameValue: vv = value := Option.someInjective found
              Inl (rewrite <- sameKey, <- sameValue)

--| Every propagator, with its constraint's place and scope, as `Problem.network` lists them.
def Problem.parts [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): List (Nat, List v, Propagator v d) :=
  [ for (place, constraint) in problem.constraints.withIndex,
        propagator in constraint.propagators =>
    (place, constraint.scope, propagator) ]

--| A propagator the network runs belongs to one of the problem's constraints. The network's map is
--| `fromList` of its entries, so a found entry is in the list (`lookupLastMem`); peeling the `map`s
--| and the `withIndex` the list is built with leaves a pair of the comprehension over the
--| constraints and their propagators.
theorem Problem.networkEntry ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (key: Aoc.Common.Propagation.Key) (entry: Aoc.Common.Propagation.Entry v d)
    (found: problem.network.propagators.get key = Some entry):
    ∃ (c: Constraint v d) => c ∈ problem.constraints ∧ entry.propagator ∈ c.propagators :=
  let mem := lookupLastMem key _ entry (Eq.trans (Map.getFromList key _).flipped found)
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
theorem Problem.networkKeeps ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (a: Assignment v d)
    (lawful: problem.Lawful) (solution: problem.Solution a):
    Network.Keeps problem.network a :=
  key entry store changed found wf within =>
    let (c, inConstraints, inPropagators) := Problem.networkEntry problem key entry found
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
          let (final, ran, admits, wfFinal, variables) :=
            Network.propagateFrom network a keeps rest store wf within
              [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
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
                      [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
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
                    [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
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
--| propagators are lawful and the solution satisfies every constraint, so `Problem.networkKeeps`
--| says each step keeps it; `Network.propagateFrom` carries that along the run.
theorem Propagation.Network.propagateKeeps ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store: Store v d) (a: Assignment v d) (lawful: problem.Lawful)
    (wf: Store.WellFormed v d store)
    (solution: problem.Solution a) (within: store.Admits a):
    ∃ (next: Store v d) => problem.network.propagate agenda store = Ok next
      ∧ next.Admits a
      ∧ Store.WellFormed v d next :=
  let (next, ran, admits, wfNext, _) :=
    Network.propagateFrom problem.network a (Problem.networkKeeps problem a lawful solution) agenda store wf within
  (next, ran, admits, wfNext)

theorem deducedInjective ∀ [auto ordV: Ord v] [a b: Assignment v d] (same: Deduced a = Deduced b): a = b := cases

theorem deducedNotConflict ∀ [auto ordV: Ord v] [known: Assignment v d] [x: v] [place: Nat]
    (same: Deduced known = Conflict x place):
    Void :=
  cases

--| The problem's starting store is well formed: no domain has been narrowed yet.
theorem Problem.storeWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d):
    Store.WellFormed v d problem.store :=
  {
    withinDeclared = (x cs all got _ => Void.impossible (Option.noneNotSome _ (Eq.trans (Map.getEmpty x).flipped got))),
    excludingDeclared = (x removed got =>
      Void.impossible (Option.noneNotSome _ (Eq.trans (Map.getEmpty x).flipped got))),
    onlyVariables = (x _ => Map.getEmpty x)
  }

--| Propagating from the problem's start keeps a solution, so `deduce` reaches a store admitting it,
--| over the problem's variables.
theorem Problem.deduceRuns ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (a: Assignment v d)
    (lawful: problem.Lawful) (solution: problem.Solution a):
    ∃ (next: Store v d) => problem.deduce = Deduced (next.settled problem.variables)
      ∧ next.Admits a
      ∧ Store.WellFormed v d next
      ∧ next.variables = problem.variables.toSet :=
  let (next, ran, admits, wfNext, variables) :=
    Network.propagateFrom problem.network a
      (Problem.networkKeeps problem a lawful solution)
      problem.network.everything
      problem.store
      (Problem.storeWellFormed problem)
      solution.left
  let deduced: problem.deduce = Deduced (next.settled problem.variables) := rewrite ran
  (next, deduced, admits, wfNext, variables)

--| What `settled` reads off a store: a variable of the list, with its value.
theorem settledGet ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variables: List v) (x: v) (value: d)
    (found: (store.settled variables).get x = Some value):
    x ∈ variables ∧ store.value x = Some value :=
  let listed := lookupLastMem x _ value (Eq.trans (Map.getFromList x _).flipped found)
  let (variable, inVariables, reads) := (List.memFilterMap _ (x, value) variables).forward listed
  match c: store.value variable with
    | Some settledValue =>
      let pair: (variable, settledValue) = (x, value) := Option.someInjective reads
      (
        rewrite <- Eq.cong Pair.fst pair then inVariables,
        rewrite <- Eq.cong Pair.fst pair, <- Eq.cong Pair.snd pair then c
      )

--| What `deduce` settles, every solution has. The solution stays within the store propagation
--| ends in (`Problem.deduceRuns`), so a variable settled there has its value (`Store.valueAdmits`).
theorem Problem.deduceForced ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (known a: Assignment v d)
    (x: v) (value: d) (lawful: problem.Lawful)
    (deduced: problem.deduce = Deduced known) (solution: problem.Solution a)
    (settled: known.get x = Some value):
    a.get x = Some value :=
  let (next, ran, admits, wfNext, variables) := Problem.deduceRuns problem a lawful solution
  let same: next.settled problem.variables = known := deducedInjective (Eq.trans ran.flipped deduced)
  let (inVariables, reads) := settledGet next problem.variables x value (rewrite same then settled)
  let declared: x ∈ next.variables :=
    rewrite variables then (Set.containsFromListIff problem.variables x).backward inVariables
  Store.valueAdmits next a x value wfNext admits declared reads

--| A conflict means no solution: propagation can't fail while one exists.
theorem Problem.deduceConflict ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (x: v) (place: Nat)
    (a: Assignment v d) (lawful: problem.Lawful)
    (conflict: problem.deduce = Conflict x place):
    ¬problem.Solution a :=
  solution =>
    let (next, ran, _) := Problem.deduceRuns problem a lawful solution
    deducedNotConflict (Eq.trans ran.flipped conflict)
