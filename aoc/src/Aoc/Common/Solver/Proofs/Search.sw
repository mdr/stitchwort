--| Facts about the array solver's search (`Aoc.Common.Solver`), for every branching order:
--| everything it returns is a solution, it returns each at most once, a limit only truncates, a
--| finished search found every solution, and what `only` concludes. Stage S5 of
--| docs/proposals/array-solver.md, with the statements pinned by
--| docs/reviews/SW-6614-array-solver-statements.md (P3): each theorem is proved of the reference
--| search `searchCopy` for any order, carried to the functions that run by
--| `ConstraintProblem.searchFromIsCopy`, and stated once with the order quantified (the `…By`
--| theorems); the theorems without `By` are their instances at the default order, in the words of
--| `Aoc.Common`'s solver.

namespace Aoc.Common.Solver.Proofs
import Aoc.Common (Assignment, Completeness, Pruning, Uniqueness)
import Aoc.Common.Solver (..)
import Std (Bool, Eq, Graph, List, Map, Nat, Option, Result, Set, Void)

-- Narrowing

--| `next` allows no value `store` doesn't.
def Store.NarrowedTo [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d): Prop :=
  ∀ (x: v) (value: d) => next.allows x value → store.allows x value

theorem narrowedRefl ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d): store.NarrowedTo store :=
  x value allowed => allowed

theorem narrowedTrans ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second third: Store v d)
    (one: first.NarrowedTo second) (two: second.NarrowedTo third):
    first.NarrowedTo third :=
  x value allowed => one x value (two x value allowed)

--| A step only narrows: what it writes is among what the cell allowed (`Pruning.keepsIff`).
theorem Store.stepNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d):
    store.NarrowedTo (store.step p).fst :=
  match Store.stepShape store p with
    | Inl (_, same, _) => rewrite same then narrowedRefl store
    | Inr (Inl (_, same, _)) => rewrite same then narrowedRefl store
    | Inr (Inr (_, number, kept, n, k, e, wrote)) =>
      let next := (store.step p).fst
      let old := store.cells.getOr number Absent
      let present := Pruning.keepsPresent p old kept k
      let inside := getOrInside store.cells number present
      x value allowed =>
        match numberCases store.index x number with
          | Inl atNumber =>
            let inKept: value ∈ kept :=
              rewrite Store.allowsCell next x value,
                  wroteCellAt store next number kept x wrote inside atNumber at allowed then
                allowed
            let allowsOld := ((Pruning.keepsIff p old kept value k).forward inKept).left
            rewrite Store.allowsCell store x value, Store.cellOf store x number atNumber then allowsOld
          | Inr other =>
            rewrite Store.allowsCell store x value,
                <- wroteCellOther store next number kept x wrote other,
                <- Store.allowsCell next x value then
              allowed

theorem Store.applyNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (applied: store.apply p = Some next):
    store.NarrowedTo next :=
  rewrite <- Store.applyStep store next p applied then Store.stepNarrows store p

theorem Store.applyAllKeepingNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v):
    store.NarrowedTo (store.applyAllKeeping prunings (narrowed := narrowed)).fst :=
  match prunings with
    | [] => narrowedRefl store
    | [p, ..rest] =>
      let first := Store.stepNarrows store p
      match s: store.step p with
        | (next, Emptied) => first
        | (next, Narrowed) =>
          narrowedTrans store next _ first (Store.applyAllKeepingNarrows next rest [p.variable, ..narrowed])
        | (next, Unchanged) => narrowedTrans store next _ first (Store.applyAllKeepingNarrows next rest narrowed)

theorem Store.applyAllNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    store.NarrowedTo next :=
  let kept := Store.applyAllKeepingNarrows store prunings []
  rewrite Store.applyAllKeepingOk store next prunings narrowed applied at kept then kept

--| Propagation only narrows the store, lawful propagators or not. By induction along
--| `propagateKeeping`, as `Network.propagateTrace`: each step is an `applyAll`.
theorem Network.propagateNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (network: Aoc.Common.Solver.Propagation.Network v d)
    (agenda: Aoc.Common.Solver.Propagation.Agenda v) (store final: Store v d)
    (ran: network.propagate agenda store = Ok final)
    (wf: Store.WellFormed v d store):
    store.NarrowedTo final
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None =>
      let stopped :=
        Aoc.Common.Solver.Propagation.Network.propagateKeeping.eq.none network agenda store store.mark popped
      let same: store = final :=
        Result.okInjective (Eq.trans (Network.propagateOk network agenda store store store.mark stopped).flipped ran)
      rewrite <- same then narrowedRefl store
    | Some (key, queue) =>
      let rest: Aoc.Common.Solver.Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match found: network.propagators.get key with
        | None =>
          let skip :=
            Aoc.Common.Solver.Propagation.Network.propagateKeeping.eq.alt2.none network agenda store store.mark key
                queue popped found
          Network.propagateNarrows network rest store final
            (Eq.trans (Network.propagateSame network agenda rest store store skip).flipped ran)
            wf
        | Some entry =>
          match applied: store.applyAllKeeping (entry.propagator.run store (agenda.changed.getOr key Set.empty)) with
            | (next, Err variable) =>
              let failed :=
                Aoc.Common.Solver.Propagation.Network.propagateKeeping.eq.alt2.some.alt1 network agenda store store.mark
                    key queue popped entry found next variable applied
              Void.impossible
                (Result.errNotOk
                  (Eq.trans (Network.propagateErr network agenda store next store.mark _ failed).flipped ran))
            | (next, Ok narrowed) =>
              let ok: store.applyAll (entry.propagator.run store (agenda.changed.getOr key Set.empty))
                = Ok (next, narrowed) :=
                rewrite applied
              let wfNext := Store.applyAllWellFormed store next _ narrowed wf ok
              let first := Store.applyAllNarrows store next _ narrowed ok
              let (order, _) := Store.applyAllCounted store next _ narrowed wf ok
              match order with
                | Inl (same, none) =>
                  let restart :=
                    Network.propagateKeepingRestart network agenda store next key queue entry narrowed wf popped found
                        applied same none
                  Network.propagateNarrows network rest store final
                    (Eq.trans (Network.propagateSame network agenda rest store store restart).flipped ran)
                    wf
                | Inr (Inl fewer) =>
                  let woken := narrowed.foldLeft rest (network.wake next)
                  let step :=
                    Network.propagateKeepingStep network agenda store next key queue entry narrowed wf popped found
                        applied
                  narrowedTrans store next final first
                    (Network.propagateNarrows network woken next final
                      (Eq.trans (Network.propagateSame network agenda woken store next step).flipped ran)
                      wfNext)
                | Inr (Inr (equal, smaller)) =>
                  let woken := narrowed.foldLeft rest (network.wake next)
                  let step :=
                    Network.propagateKeepingStep network agenda store next key queue entry narrowed wf popped found
                        applied
                  narrowedTrans store next final first
                    (Network.propagateNarrows network woken next final
                      (Eq.trans (Network.propagateSame network agenda woken store next step).flipped ran)
                      wfNext)

-- Reading the store

--| How many candidates search sees a variable have, as `Store.pick` counts them.
def searchChoices [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v): Nat :=
  (store.count variable).getOrElse 0

theorem choicesOf ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (count: Nat)
    (counted: store.count x = Some count):
    searchChoices store x = count :=
  rewrite counted

--| A variable search sees more than one candidate for is one of the store's.
theorem hasOfSeveral ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v)
    (several: (searchChoices store x > 1) = True):
    store.Has x :=
  match c: store.cell x with | Within cs => Store.hasOfCell store x (Within cs) c withinNotAbsent

--| A variable search sees more than one candidate for has finite candidates.
theorem candidatesOfSeveral ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v)
    (several: (searchChoices store x > 1) = True):
    ∃ (cs: Set d) => store.candidates x = Some cs :=
  match c: store.cell x with | Within cs => (cs, byComputing)

--| A settled variable's value is allowed.
theorem Store.valueAllows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (value: d)
    (settled: store.value x = Some value):
    store.allows x value :=
  match c: store.cell x with
    | Within cs =>
      match s: cs.size == 1 with
        | True => Set.containsMin cs value settled

--| `settled` gives a settled variable of the list its value.
theorem settledGetOf ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variables: List v) (x: v) (value: d)
    (member: x ∈ variables)
    (settled: store.value x = Some value):
    (store.settled variables).get x = Some value :=
  let pairs := variables.filterMap (variable => (store.value variable).map (value => (variable, value)))
  let listed: (x, value) ∈ pairs := (List.memFilterMap _ (x, value) variables).backward (x, member, rewrite settled)
  rewrite Map.getFromList x pairs then
    Map.lookupLastAll x pairs value listed (other held =>
      let (variable, _, reads) := (List.memFilterMap _ (x, other) variables).forward held
      match c: store.value variable with
        | Some got =>
          let pair: (variable, got) = (x, other) := Option.someInjective reads
          let sameVariable: variable = x := Eq.cong Pair.fst pair
          let sameValue: got = other := Eq.cong Pair.snd pair
          Option.someInjective
            (calc Some other
              _ = Some got := rewrite sameValue
              _ = store.value variable := c.flipped
              _ = store.value x := rewrite sameVariable
              _ = Some value := settled))

--| A variable with at most one candidate, in a store admitting an assignment, is settled: the
--| assignment's value is a candidate, so there is exactly one.
theorem settledOfFew ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d) (x: v) (count: Nat)
    (within: store.Admits a) (has: store.Has x)
    (counted: store.count x = Some count)
    (few: count ≤ 1):
    ∃ (value: d) => store.value x = Some value :=
  let (given, got, allowed) := within.left x has
  match c: store.cell x with
    | Within cs =>
      let size: cs.size = count := Option.someInjective counted
      let held: given ∈ cs := allowed
      let some := Set.sizePositive cs given held
      let one: cs.size = 1 := arithmetic
      Store.settledValue store x (rewrite c then Eq.cong Some one)

-- Picking a variable

--| What the fewest-candidates pick reads, through `pick`'s own `choices` (`searchChoices`).
def fewestOf [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pending: Set v): Option v :=
  pending.toList.filter (variable => Store.pick.choices store variable > 1) |> .minBy (Store.pick.choices store)

theorem fewestSome ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pending: Set v) (chosen: v)
    (found: fewestOf store pending = Some chosen):
    chosen ∈ pending ∧ (searchChoices store chosen > 1) = True :=
  let (filtered, _) := List.minBySome _ (Store.pick.choices store) chosen found
  let (inList, several) := List.memFilter pending.toList _ filtered
  ((Set.memToList pending chosen).forward inList, several)

theorem fewestNone ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pending: Set v)
    (found: fewestOf store pending = None) (x: v)
    (inPending: x ∈ pending):
    (searchChoices store x > 1) = False :=
  let empty := List.minByNone _ (Store.pick.choices store) found
  let listed := (Set.memToList pending x).backward inPending
  Bool.falseOfNotTrue _ (several =>
    let filtered :=
      List.memFilterIntro pending.toList (variable => Store.pick.choices store variable > 1) listed several
    rewrite empty at filtered then filtered)

theorem firstInOrderSome ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pending: Set v)
    (order waiting: List v) (chosen: v) (later: List v)
    (found: store.firstInOrder pending order waiting = Some (chosen, later)):
    chosen ∈ pending ∧ (searchChoices store chosen > 1) = True :=
  match order with
    | [variable, ..rest] =>
      match inPending: variable ∈ pending with
        | False => firstInOrderSome store pending rest waiting chosen later found
        | True =>
          match c: store.count variable with
            | Some count =>
              match g: count > 1 with
                | True =>
                  let same: variable = chosen := Eq.cong Pair.fst (Option.someInjective found)
                  rewrite <- same then (inPending, rewrite choicesOf store variable count c then g)
                | False => firstInOrderSome store pending rest waiting chosen later found
            | None => firstInOrderSome store pending rest [variable, ..waiting] chosen later found

theorem pickFromFewest ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pending: Set v) (chosen: v)
    (candidates: Set d) (first: v)
    (found: fewestOf store pending = Some first)
    (same: (first, (store.candidates first).getOrElse Set.empty) = (chosen, candidates)):
    chosen ∈ pending
      ∧ (searchChoices store chosen > 1) = True
      ∧ candidates = (store.candidates chosen).getOrElse Set.empty :=
  let sameChosen: first = chosen := Eq.cong Pair.fst same
  let sameCandidates: (store.candidates first).getOrElse Set.empty = candidates := Eq.cong Pair.snd same
  let (inPending, several) := fewestSome store pending first found
  rewrite <- sameChosen then (inPending, several, sameCandidates.flipped)

--| The variable search branches on is pending, has more than one candidate, and search tries its
--| candidates.
theorem pickSome ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pending: Set v) (order: Branching v)
    (chosen: v) (later: Branching v) (candidates: Set d)
    (picked: store.pick pending order = Some (chosen, later, candidates)):
    chosen ∈ pending
      ∧ (searchChoices store chosen > 1) = True
      ∧ candidates = (store.candidates chosen).getOrElse Set.empty :=
  match order with
    | FewestCandidates =>
      match m: fewestOf store pending with
        | Some first =>
          let same := Option.someInjective picked
          pickFromFewest store pending chosen candidates first m (Eq.cong (t => (t.fst, t.snd.snd)) same)
    | InOrder variables =>
      match f: store.firstInOrder pending variables [] with
        | Some (first, rest) =>
          let same := Option.someInjective picked
          let sameChosen: first = chosen := Eq.cong Pair.fst same
          let sameCandidates: (store.candidates first).getOrElse Set.empty = candidates := Eq.cong (t => t.snd.snd) same
          let (inPending, several) := firstInOrderSome store pending variables [] first rest f
          rewrite <- sameChosen then (inPending, several, sameCandidates.flipped)
        | None =>
          match m: fewestOf store pending with
            | Some first =>
              let same := Option.someInjective picked
              pickFromFewest store pending chosen candidates first m (Eq.cong (t => (t.fst, t.snd.snd)) same)

--| When search finds nothing to branch on, no pending variable has more than one candidate.
theorem pickNone ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pending: Set v) (order: Branching v)
    (picked: store.pick pending order = None) (x: v)
    (inPending: x ∈ pending):
    (searchChoices store x > 1) = False :=
  match order with
    | FewestCandidates =>
      match m: fewestOf store pending with
        | None => fewestNone store pending m x inPending
    | InOrder variables =>
      match f: store.firstInOrder pending variables [] with
        | None =>
          match m: fewestOf store pending with
            | None => fewestNone store pending m x inPending

-- Leaves

--| A leaf of a store narrowed from the problem's is a solution: every variable is settled, so the
--| assignment gives each its value, which the problem's store allows, and every constraint was
--| checked.
theorem leafSound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (store: Store v d)
    (a: Assignment v d) (narrower: problem.store.NarrowedTo store)
    (found: a ∈ problem.leaf store):
    problem.Solution a :=
  let assignment := store.settled problem.variables
  match allSettled: problem.variables.all (variable => (store.value variable).isSome) with
    | True =>
      match allHold: problem.constraints.all (.holds assignment) with
        | True =>
          let same: a = assignment := match found with
            | Inl got => got.flipped
            | Inr none => Void.impossible none
          rewrite same then
            (
              x listed =>
                let isSome := List.allMember _ problem.variables allSettled x listed
                (match settled: store.value x with
                  | Some value => (
                    value,
                    settledGetOf store problem.variables x value listed settled,
                    (problem.storeAllows x value listed).forward
                      (narrower x value (Store.valueAllows store x value settled))
                  )),
              x out =>
                match got: assignment.get x with
                  | None => byComputing
                  | Some value =>
                    let (listed, _) := settledGet store problem.variables x value got
                    Void.impossible (out listed),
              c member => List.allMember _ problem.constraints allHold c member
            )

--| A leaf gives every variable of the problem the value its store settled.
theorem leafGet ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (store: Store v d)
    (b: Assignment v d) (x: v)
    (found: b ∈ problem.leaf store)
    (listed: x ∈ problem.variables):
    ∃ (value: d) => b.get x = Some value ∧ store.allows x value :=
  let assignment := store.settled problem.variables
  match allSettled: problem.variables.all (variable => (store.value variable).isSome) with
    | True =>
      match allHold: problem.constraints.all (.holds assignment) with
        | True =>
          let same: b = assignment := match found with
            | Inl got => got.flipped
            | Inr none => Void.impossible none
          let isSome := List.allMember _ problem.variables allSettled x listed
          match settled: store.value x with
            | Some value => (
              value,
              rewrite same then settledGetOf store problem.variables x value listed settled,
              Store.valueAllows store x value settled
            )

--| A leaf has at most one assignment.
theorem leafDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (store: Store v d):
    (problem.leaf store).Distinct :=
  let assignment := store.settled problem.variables
  match allSettled: problem.variables.all (variable => (store.value variable).isSome) with
    | True =>
      match allHold: problem.constraints.all (.holds assignment) with
        | True => List.distinctCons assignment [] (none => none) (List.distinctNil [a := Assignment v d])
        | False => List.distinctNil [a := Assignment v d]
    | False => List.distinctNil [a := Assignment v d]

theorem leafShort ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (store: Store v d):
    (problem.leaf store).length ≤ 1 :=
  let assignment := store.settled problem.variables
  match allSettled: problem.variables.all (variable => (store.value variable).isSome) with
    | True =>
      match allHold: problem.constraints.all (.holds assignment) with
        | True => byComputing
        | False => byComputing
    | False => byComputing

--| A store that admits a solution, has exactly the problem's variables and has every one settled,
--| has it as its leaf.
theorem leafComplete ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (store: Store v d)
    (a: Assignment v d) (within: store.Admits a) (solution: problem.Solution a)
    (allSettled: ∀ (x: v) => x ∈ problem.variables → ∃ (value: d) => store.value x = Some value):
    a ∈ problem.leaf store :=
  let assignment := store.settled problem.variables
  let same: assignment = a := Map.ext assignment a (x =>
    match got: assignment.get x with
      | Some value =>
        let (_, settled) := settledGet store problem.variables x value got
        (Store.valueAdmits store a x value within settled).flipped
      | None =>
        if listed: x ∈ problem.variables then
          let (value, settled) := allSettled x listed
          Void.impossible
            (Option.noneNotSome value
              (Eq.trans got.flipped (settledGetOf store problem.variables x value listed settled)))
        else (solution.right.left x listed).flipped)
  let settledAll: problem.variables.all (variable => (store.value variable).isSome) = True :=
    (List.allReads problem.variables _).backward (x listed =>
      let (value, settled) := allSettled x listed
      rewrite settled)
  let holdAll: problem.constraints.all (.holds assignment) = True :=
    (List.allReads problem.constraints _).backward (c member => rewrite same then solution.right.right c member)
  rewrite settledAll, holdAll then Inl same

--| What `atLeaf` finds is a leaf.
theorem atLeafFound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (store: Store v d)
    (pending: Set v) (a: Assignment v d)
    (found: a ∈ (problem.atLeaf store pending).fst):
    a ∈ problem.leaf store :=
  match e: (pending.filter (variable => store.count variable == None)).isEmpty with | True => found

theorem atLeafDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (store: Store v d) (pending: Set v):
    (problem.atLeaf store pending).fst.Distinct :=
  match e: (pending.filter (variable => store.count variable == None)).isEmpty with
    | True => leafDistinct problem store
    | False => List.distinctNil [a := Assignment v d]

theorem atLeafShort ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (store: Store v d) (pending: Set v):
    (problem.atLeaf store pending).fst.length ≤ 1 :=
  match e: (pending.filter (variable => store.count variable == None)).isEmpty with
    | True => leafShort problem store
    | False => byComputing

-- One branch

--| One branch of search: `chosen` at `value`, its solutions added to those found so far. It
--| computes to the same term as the step of `ConstraintProblem.searchCopy`'s fold.
def searchStep [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Aoc.Common.Solver.Propagation.Network v d) (limit: Option Nat) (later: Branching v) (pending: Set v)
    (narrowed: Store v d) (chosen: v) (acc: (List (Assignment v d), Set v)) (value: d):
    (List (Assignment v d), Set v) :=
  match acc with
    | (found, unbounded) =>
      match narrowed.apply (Keep chosen (Set.singleton value)) with
        | None => (found, unbounded)
        | Some child =>
          let (more, alsoUnbounded) :=
            problem.searchCopy network
              (limit.map (enough => enough - found.length))
              later
              (pending.remove chosen)
              (network.wake child Aoc.Common.Solver.Propagation.Agenda.empty chosen)
              child
          (found ++ more, unbounded ∪ alsoUnbounded)

--| The search of one branch, as `searchCopy`'s fold runs it.
def searchChild [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Aoc.Common.Solver.Propagation.Network v d) (limit: Option Nat) (later: Branching v) (pending: Set v)
    (chosen: v) (child: Store v d):
    (List (Assignment v d), Set v) :=
  problem.searchCopy network limit later
    (pending.remove chosen)
    (network.wake child Aoc.Common.Solver.Propagation.Agenda.empty chosen)
    child

theorem searchBranches ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Aoc.Common.Solver.Propagation.Network v d) (limit: Option Nat) (order: Branching v) (pending: Set v)
    (agenda: Aoc.Common.Solver.Propagation.Agenda v) (store narrowed: Store v d) (chosen: v)
    (later: Branching v) (candidates: Set d)
    (notZero: (limit == Some 0) = False)
    (ran: network.propagate agenda store = Ok narrowed)
    (picked: narrowed.pick pending order = Some (chosen, later, candidates))
    (present: chosen ∈ pending):
    problem.searchCopy network limit order pending agenda store
      = candidates.toList.foldLeft ([], Set.empty) (searchStep problem network limit later pending narrowed chosen) :=
  Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifFalse.ok.alt2.ifTrue problem network limit order pending agenda
      store notZero narrowed ran chosen later candidates picked present

--| A pruning that succeeds didn't empty its variable.
theorem Store.applyNotEmptied ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (applied: store.apply p = Some next):
    (store.step p).snd ≠ Emptied :=
  match s: store.step p with
    | (stepped, Narrowed) => narrowedNotEmptied
    | (stepped, Unchanged) => unchangedNotEmptied

--| Branching on a variable with more than one candidate leaves it only the value branched on: a
--| step that wrote nothing would have left it as many candidates, but keeping one value settles it
--| (`Store.stepKeepSettles`).
theorem keepOnly ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store child: Store v d) (chosen: v) (value: d)
    (applied: store.apply (Keep chosen (Set.singleton value)) = Some child)
    (several: (searchChoices store chosen > 1) = True)
    (other: d) (allowed: child.allows chosen other):
    other = value :=
  let notEmptied := Store.applyNotEmptied store child (Keep chosen (Set.singleton value)) applied
  let settles := Store.stepKeepSettles store chosen value (hasOfSeveral store chosen several) notEmptied
  match Store.stepShape store (Keep chosen (Set.singleton value)) with
    | Inl (_, same, _) =>
      let one: store.count chosen = Some 1 := rewrite same at settles then settles
      Void.impossible (Bool.falseNotTrue (rewrite choicesOf store chosen 1 one at several then several))
    | Inr (Inl (emptied, _)) => Void.impossible (notEmptied emptied)
    | Inr (Inr (_, number, kept, n, k, e, wrote)) =>
      let present := Pruning.keepsPresent (Keep chosen (Set.singleton value)) _ kept k
      let inside := getOrInside store.cells number present
      let stepped := Store.applyStep store child (Keep chosen (Set.singleton value)) applied
      let cellIs :=
        wroteCellAt store (store.step (Keep chosen (Set.singleton value))).fst number kept chosen wrote inside n
      let inKept: other ∈ kept :=
        rewrite Store.allowsCell child chosen other, <- stepped, cellIs at allowed then allowed
      let (_, keeps) := (Pruning.keepsIff (Keep chosen (Set.singleton value)) _ kept other k).forward inKept
      match (Set.containsInsertIff Set.empty value other).forward keeps with
        | Inl same => same
        | Inr none => Void.impossible (Bool.falseNotTrue none)

-- Soundness

--| A fold keeps what each step keeps.
theorem foldKeeps ∀ (holds: b → Prop) (step: b → a → b) (xs: List a) (start: b)
    (initially: holds start) (each: ∀ (acc: b) (x: a) => x ∈ xs → holds acc → holds (step acc x)):
    holds (xs.foldLeft start step) :=
  match xs with
    | [] => initially
    | [x, ..rest] => foldKeeps holds step rest (step start x) (each start x (Inl byComputing) initially) (acc y later =>
      each acc y (Inr later))

--| Search returns only leaves of stores narrowed from the one it starts from, so whatever holds of
--| every such leaf holds of everything it returns, whatever the order. By induction on the pending
--| variables, as `searchCopy` recurs: propagation and each branch's pruning only narrow the store
--| (`Network.propagateNarrows`, `Store.applyNarrows`), and each branch's solutions are its search's.
theorem searchAll ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Aoc.Common.Solver.Propagation.Network v d) (limit: Option Nat) (order: Branching v) (pending: Set v)
    (agenda: Aoc.Common.Solver.Propagation.Agenda v) (store: Store v d) (holds: Assignment v d → Prop)
    (wf: Store.WellFormed v d store)
    (leaves: ∀ (later: Store v d) (b: Assignment v d) => store.NarrowedTo later → b ∈ problem.leaf later → holds b)
    (a: Assignment v d)
    (found: a ∈ (problem.searchCopy network limit order pending agenda store).fst):
    holds a
    decreasing pending.size
:=
  match zero: limit == Some 0 with
    | True =>
      Void.impossible
        (rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifTrue problem network limit order pending agenda
                store zero at found then
          found)
    | False =>
      match ran: network.propagate agenda store with
        | Err error =>
          Void.impossible
            (rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifFalse.err problem network limit order pending
                    agenda store zero error ran at found then
              found)
        | Ok narrowed =>
          let propagated := Network.propagateNarrows network agenda store narrowed ran wf
          let wfNarrowed := (Network.propagateSettled network agenda store narrowed ran wf).right
          match picked: narrowed.pick pending order with
            | None =>
              leaves narrowed a propagated
                (atLeafFound problem narrowed pending a
                  (rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifFalse.ok.none problem network limit order
                          pending agenda store zero narrowed ran picked at found then
                    found))
            | Some (chosen, later, candidates) =>
              let (present, _, _) := pickSome narrowed pending order chosen later candidates picked
              let allHold := (acc: (List (Assignment v d), Set v)) => ∀ (b: Assignment v d) => b ∈ acc.fst → holds b
              foldKeeps allHold
                (searchStep problem network limit later pending narrowed chosen)
                candidates.toList
                ([], Set.empty)
                (b inNil => Void.impossible inNil)
                ((sofar, unbounded) value _ before =>
                  match applied: narrowed.apply (Keep chosen (Set.singleton value)) with
                    | None => before
                    | Some child =>
                      let wfChild := Store.applyWellFormed narrowed child _ wfNarrowed applied
                      (b inBoth =>
                        match List.memAppend b sofar _ inBoth with
                          | Inl earlier => before b earlier
                          | Inr deeper =>
                            searchAll problem network _ later
                              (pending.remove chosen) _
                              child
                              holds
                              wfChild
                              (below b narrower =>
                                leaves below b
                                  (narrowedTrans store narrowed below propagated
                                    (narrowedTrans narrowed child below
                                      (Store.applyNarrows narrowed child _ applied)
                                      narrower)))
                              b
                              deeper
                              [decreasing := Set.removeSmaller pending chosen present]))
                a
                (rewrite searchBranches problem network limit order pending agenda store narrowed chosen later
                        candidates zero ran picked present at found then
                  found)

--| The reference search from the problem's start, as `searchFromCopy` runs it.
def ConstraintProblem.searchStart [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (limit: Option Nat) (order: Branching v):
    (List (Assignment v d), Set v) :=
  problem.searchCopy
    (problem.network problem.store.index)
    limit
    order
    problem.variables.toSet
    (problem.network problem.store.index).everything
    problem.store

theorem searchFromCopyFound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (limit: Option Nat) (order: Branching v):
    (problem.searchFromCopy limit (branchOn := order) |> Completeness.found) = (problem.searchStart limit order).fst :=
  match r: problem.searchCopy
    (problem.network problem.store.index)
    limit
    order
    problem.variables.toSet
    (problem.network problem.store.index).everything
    problem.store with
    | (found, unbounded) =>
      match e: unbounded.isEmpty with
        | True => byComputing
        | False => byComputing

--| What `searchFrom` returns is what the reference search from the problem's store finds.
theorem searchFromFound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (limit: Option Nat) (order: Branching v):
    (problem.searchFrom limit (branchOn := order) |> Completeness.found) = (problem.searchStart limit order).fst :=
  rewrite Aoc.Common.Solver.Trail.ConstraintProblem.searchFromIsCopy problem limit order then
    searchFromCopyFound problem limit order

--| Everything search returns is a solution, whatever the branching order, with or without a
--| limit, finished or not; no lawfulness needed.
theorem ConstraintProblem.searchFromSoundBy ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (order: Branching v) (limit: Option Nat) (a: Assignment v d)
    (found: a ∈ problem.searchFrom limit (branchOn := order) |> Completeness.found):
    problem.Solution a :=
  searchAll problem
    (problem.network problem.store.index)
    limit
    order
    problem.variables.toSet
    (problem.network problem.store.index).everything
    problem.store
    problem.Solution
    (ConstraintProblem.storeWellFormed problem)
    (later b narrower leaf => leafSound problem later b narrower leaf)
    a
    (rewrite searchFromFound problem limit order at found then found)

-- Distinctness

--| The fold of `searchCopy` over distinct values, whose branches each return distinct assignments
--| with their value, returns distinct assignments. By induction on the values: a branch's
--| assignments give `chosen` its value, which no earlier branch's and no later value is.
theorem foldDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Aoc.Common.Solver.Propagation.Network v d) (limit: Option Nat) (later: Branching v) (pending: Set v)
    (narrowed: Store v d) (chosen: v) (values: List d) (sofar: List (Assignment v d)) (unbounded: Set v)
    (distinctValues: values.Distinct) (distinctSofar: sofar.Distinct)
    (apart: ∀ (b: Assignment v d) (w: d) => b ∈ sofar → w ∈ values → b.get chosen ≠ Some w)
    (children: ∀ (value: d) (child: Store v d) (inner: Option Nat) => narrowed.apply (Keep chosen (Set.singleton value))
      = Some child
      → (searchChild problem network inner later pending chosen child).fst.Distinct
        ∧ ∀ (b: Assignment v d) => b ∈ (searchChild problem network inner later pending chosen child).fst
          → b.get chosen = Some value):
    (values.foldLeft
      (sofar, unbounded)
      (searchStep problem network limit later pending narrowed chosen)).fst.Distinct :=
  match values with
    | [] => distinctSofar
    | [value, ..rest] =>
      let (notLater, distinctRest) := distinctValues
      match applied: narrowed.apply (Keep chosen (Set.singleton value)) with
        | None =>
          foldDistinct problem network limit later pending narrowed chosen rest sofar unbounded distinctRest
              distinctSofar
              (b w inSofar inRest => apart b w inSofar (Inr inRest))
              children
        | Some child =>
          let inner := limit.map (enough => enough - sofar.length)
          let more := (searchChild problem network inner later pending chosen child).fst
          let (distinctMore, atValue) := children value child inner applied
          let disjoint: List.Disjoint sofar more :=
            List.allOfMem _ sofar (b inSofar inMore => apart b value inSofar (Inl byComputing) (atValue b inMore))
          foldDistinct problem network limit later pending narrowed chosen rest
            (sofar ++ more)
            (unbounded ∪ (searchChild problem network inner later pending chosen child).snd)
            distinctRest
            (List.distinctAppend sofar more distinctSofar distinctMore disjoint)
            (b w inBoth inRest got =>
              match List.memAppend b sofar more inBoth with
                | Inl inSofar => apart b w inSofar (Inr inRest) got
                | Inr inMore =>
                  let same: value = w := Option.someInjective (Eq.trans (atValue b inMore).flipped got)
                  notLater (rewrite same then inRest))
            children

--| Search returns no assignment twice, whatever the order: two from one branch differ by
--| induction, and two from different branches give the variable branched on different values
--| (`keepOnly`, with `searchAll` carrying the branch's value down to its leaves). The variables still
--| to branch on are the problem's, so a leaf gives each a value.
theorem searchDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Aoc.Common.Solver.Propagation.Network v d) (limit: Option Nat) (order: Branching v) (pending: Set v)
    (agenda: Aoc.Common.Solver.Propagation.Agenda v) (store: Store v d)
    (wf: Store.WellFormed v d store)
    (declared: ∀ (x: v) => x ∈ pending → x ∈ problem.variables):
    (problem.searchCopy network limit order pending agenda store).fst.Distinct
    decreasing pending.size
:=
  match zero: limit == Some 0 with
    | True =>
      rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifTrue problem network limit order pending agenda store
              zero then
        List.distinctNil [a := Assignment v d]
    | False =>
      match ran: network.propagate agenda store with
        | Err error =>
          rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifFalse.err problem network limit order pending
                  agenda store zero error ran then
            List.distinctNil [a := Assignment v d]
        | Ok narrowed =>
          let wfNarrowed := (Network.propagateSettled network agenda store narrowed ran wf).right
          match picked: narrowed.pick pending order with
            | None =>
              rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifFalse.ok.none problem network limit order
                      pending agenda store zero narrowed ran picked then
                atLeafDistinct problem narrowed pending
            | Some (chosen, later, candidates) =>
              let (present, several, _) := pickSome narrowed pending order chosen later candidates picked
              let listed := declared chosen present
              rewrite searchBranches problem network limit order pending agenda store narrowed chosen later candidates
                      zero ran picked present then
                foldDistinct problem network limit later pending narrowed chosen candidates.toList [] Set.empty
                  (Set.toListDistinct _)
                  (List.distinctNil [a := Assignment v d])
                  (b w inNil => Void.impossible inNil)
                  (value child inner applied =>
                    let wfChild := Store.applyWellFormed narrowed child _ wfNarrowed applied
                    (
                      searchDistinct problem network inner later
                        (pending.remove chosen) _
                        child
                        wfChild
                        (x inRest =>
                          if same: x = chosen then
                            Void.impossible
                              (Bool.falseNotTrue
                                (Eq.trans
                                  (Set.containsRemove pending chosen).flipped
                                  (rewrite same at inRest then inRest)))
                          else declared x (rewrite Set.containsRemoveOther pending chosen x same at inRest then inRest))
                        [decreasing := Set.removeSmaller pending chosen present],
                      b found =>
                        searchAll problem network inner later
                          (pending.remove chosen) _
                          child
                          (b => b.get chosen = Some value)
                          wfChild
                          (deeper b narrower leaf =>
                            let (w, got, allowed) := leafGet problem deeper b chosen leaf listed
                            rewrite keepOnly narrowed child chosen value applied several w
                                  (narrower chosen w allowed) at got then
                              got)
                          b
                          found
                    ))

-- A limit

--| The fold of a search under a limit keeps the first `limit` of the unlimited fold's, when each
--| branch does. By induction on the values, with `List.takeAppendRest` for each branch.
theorem foldTake ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Aoc.Common.Solver.Propagation.Network v d) (limit: Nat) (later: Branching v) (pending: Set v)
    (narrowed: Store v d) (chosen: v) (values: List d)
    (limitedSofar sofar: List (Assignment v d)) (limitedUnbounded unbounded: Set v)
    (sameSofar: limitedSofar = sofar.take limit)
    (children: ∀ (value: d) (child: Store v d) (count: Nat) => narrowed.apply (Keep chosen (Set.singleton value))
      = Some child
      → (searchChild problem network (Some count) later pending chosen child).fst
        = (searchChild problem network None later pending chosen child).fst.take count):
    (values.foldLeft
      (limitedSofar, limitedUnbounded)
      (searchStep problem network (Some limit) later pending narrowed chosen)).fst
      = (values.foldLeft (sofar, unbounded) (searchStep problem network None later pending narrowed chosen)).fst.take
          limit :=
  match values with
    | [] => sameSofar
    | [value, ..rest] =>
      match applied: narrowed.apply (Keep chosen (Set.singleton value)) with
        | None =>
          foldTake problem network limit later pending narrowed chosen rest limitedSofar sofar limitedUnbounded
              unbounded sameSofar children
        | Some child =>
          let limitedMore :=
            (searchChild problem network (Some (limit - limitedSofar.length)) later pending chosen child).fst
          let more := (searchChild problem network None later pending chosen child).fst
          let joined: limitedSofar ++ limitedMore = (sofar ++ more).take limit :=
            rewrite children value child (limit - limitedSofar.length) applied, sameSofar then
              List.takeAppendRest sofar more limit
          foldTake problem network limit later pending narrowed chosen rest
            (limitedSofar ++ limitedMore)
            (sofar ++ more)
            (limitedUnbounded
              ∪ (searchChild problem network (Some (limit - limitedSofar.length)) later pending chosen child).snd)
            (unbounded ∪ (searchChild problem network None later pending chosen child).snd)
            joined
            children

--| Search under a limit finds the first `limit` of what it finds without one, whatever the order.
--| By induction on the pending variables: both searches take the same branches, in the same order
--| (`foldTake`).
theorem searchTake ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Aoc.Common.Solver.Propagation.Network v d) (limit: Nat) (order: Branching v) (pending: Set v)
    (agenda: Aoc.Common.Solver.Propagation.Agenda v) (store: Store v d):
    (problem.searchCopy network (Some limit) order pending agenda store).fst
      = (problem.searchCopy network None order pending agenda store).fst.take limit
    decreasing pending.size
:=
  match limit with
    | Zero =>
      rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifTrue problem network
        (Some 0)
        order
        pending
        agenda
        store
        byComputing
    | Succ fewer =>
      let limited: (Some (Succ fewer) == Some 0) = False := byComputing
      let unlimited: ((None: Option Nat) == Some 0) = False := byComputing
      match ran: network.propagate agenda store with
        | Err error =>
          rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifFalse.err problem network
                (Some (Succ fewer))
                order
                pending
                agenda
                store
                limited
                error
                ran,
              Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifFalse.err problem network None order pending agenda
                  store unlimited error ran
        | Ok narrowed =>
          match picked: narrowed.pick pending order with
            | None =>
              rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifFalse.ok.none problem network
                    (Some (Succ fewer))
                    order
                    pending
                    agenda
                    store
                    limited
                    narrowed
                    ran
                    picked,
                  Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifFalse.ok.none problem network None order pending
                      agenda store unlimited narrowed ran picked then
                (List.takeAll
                  (problem.atLeaf narrowed pending).fst
                  (Succ fewer)
                  (arithmetic [atLeafShort problem narrowed pending])).flipped
            | Some (chosen, later, candidates) =>
              let (present, _, _) := pickSome narrowed pending order chosen later candidates picked
              rewrite searchBranches problem network
                    (Some (Succ fewer))
                    order
                    pending
                    agenda
                    store
                    narrowed
                    chosen
                    later
                    candidates
                    limited
                    ran
                    picked
                    present,
                  searchBranches problem network None order pending agenda store narrowed chosen later candidates
                      unlimited ran picked present then
                foldTake problem network
                  (Succ fewer)
                  later
                  pending
                  narrowed
                  chosen
                  candidates.toList
                  []
                  []
                  Set.empty
                  Set.empty
                  byComputing
                  (value child count _ =>
                    searchTake problem network count later
                      (pending.remove chosen) _
                      child
                      [decreasing := Set.removeSmaller pending chosen present])

-- Completeness

--| What search, run to its end, shows about `a`: it found it, or it reached variables it had no
--| finite candidates to try, or it reached its limit.
def Reaches [auto ordV: Ord v] (a: Assignment v d) (limit: Option Nat) (result: (List (Assignment v d), Set v)): Prop :=
  a ∈ result.fst ∨ (∃ (x: v) => x ∈ result.snd) ∨ ∃ (count: Nat) => limit = Some count ∧ count ≤ result.fst.length

--| Every variable of the problem not pending is settled: search settles each variable it branches
--| on, and propagation and pruning keep it so.
def SettledOff [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (pending: Set v) (store: Store v d):
    Prop :=
  ∀ (x: v) => x ∈ problem.variables → x ∉ pending → store.Settled x

theorem limitZero ∀ (limit: Option Nat) (zero: (limit == Some 0) = True): limit = Some 0 := match limit with
  | Some count =>
    match count with
      | Zero => byComputing

--| A pending variable search found no branch for, nor left without finite candidates, is settled.
theorem pendingSettled ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pending: Set v) (order: Branching v)
    (a: Assignment v d) (x: v) (within: store.Admits a) (has: store.Has x)
    (inPending: x ∈ pending)
    (picked: store.pick pending order = None)
    (none: (pending.filter (variable => store.count variable == None)).isEmpty = True):
    ∃ (value: d) => store.value x = Some value :=
  let notSeveral := pickNone store pending order picked x inPending
  match counted: store.count x with
    | Some count => settledOfFew store a x count within has counted (arithmetic [choicesOf store x count counted])
    | None =>
      let unbounded: x ∈ pending.filter (variable => store.count variable == None) :=
        (Set.containsFilterIff pending x (variable => store.count variable == None)).backward
          (Both inPending (rewrite counted))
      Void.impossible
        (Bool.falseNotTrue
          (Eq.trans
            (Set.notEmptyOfMem (pending.filter (variable => store.count variable == None)) x unbounded).flipped
            none))

--| A fold that reaches a property at one element, and keeps it at every step, ends with it.
theorem foldReaches ∀ (holds: b → Prop) (step: b → a → b) (xs: List a) (start: b) (x: a)
    (member: x ∈ xs)
    (reach: ∀ (acc: b) => holds (step acc x)) (keep: ∀ (acc: b) (y: a) => holds acc → holds (step acc y)):
    holds (xs.foldLeft start step) :=
  match xs with
    | [y, ..rest] =>
      match member with
        | Inl same =>
          rewrite same then foldKeeps holds step rest (step start x) (reach start) (acc z _ h => keep acc z h)
        | Inr later => foldReaches holds step rest (step start y) x later reach keep

--| Each branch keeps what search has shown so far.
theorem reachesStep ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Aoc.Common.Solver.Propagation.Network v d) (limit: Option Nat) (later: Branching v) (pending: Set v)
    (narrowed: Store v d) (chosen: v) (a: Assignment v d) (acc: (List (Assignment v d), Set v)) (value: d)
    (reached: Reaches a limit acc):
    Reaches a limit (searchStep problem network limit later pending narrowed chosen acc value) :=
  match acc with
    | (sofar, unbounded) =>
      match applied: narrowed.apply (Keep chosen (Set.singleton value)) with
        | None => reached
        | Some child =>
          let more :=
            searchChild problem network (limit.map (enough => enough - sofar.length)) later pending chosen child
          match reached with
            | Inl inSofar => Inl (List.memAppendLeft a sofar more.fst inSofar)
            | Inr (Inl (x, inUnbounded)) => Inr (Inl (x, Set.containsUnionLeft unbounded more.snd x inUnbounded))
            | Inr (Inr (count, isLimit, enough)) =>
              Inr (Inr (count, isLimit, arithmetic [List.lengthAppend sofar more.fst]))

--| The branch whose search reaches `a` shows it, whatever was found before it.
theorem reachesBranch ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Aoc.Common.Solver.Propagation.Network v d) (limit: Option Nat) (later: Branching v) (pending: Set v)
    (narrowed child: Store v d) (chosen: v) (a: Assignment v d) (acc: (List (Assignment v d), Set v)) (value: d)
    (applied: narrowed.apply (Keep chosen (Set.singleton value)) = Some child)
    (below: ∀ (inner: Option Nat) => Reaches a inner (searchChild problem network inner later pending chosen child)):
    Reaches a limit (searchStep problem network limit later pending narrowed chosen acc value) :=
  match acc with
    | (sofar, unbounded) =>
      match again: narrowed.apply (Keep chosen (Set.singleton value)) with
        | Some branch =>
          rewrite Option.someInjective applied then
            let inner := limit.map (enough => enough - sofar.length)
            let more := searchChild problem network inner later pending chosen child
            match below inner with
              | Inl inMore => Inl (List.memAppendRight a sofar more.fst inMore)
              | Inr (Inl (x, inAlso)) => Inr (Inl (x, Set.containsUnionRight unbounded more.snd x inAlso))
              | Inr (Inr (count, isLimit, enough)) =>
                match limit with
                  | Some total =>
                    let same: total - sofar.length = count := Option.someInjective isLimit
                    Inr (Inr (total, byComputing, arithmetic [List.lengthAppend sofar more.fst]))

--| Search from a store admitting a solution, of a lawful problem, finds it unless it stops at
--| variables without finite candidates or at its limit, whatever the order. By induction on the
--| pending variables, as `searchCopy` recurs, with the invariant "non-pending variables stay
--| settled" (`SettledOff`): propagation keeps the solution (`Network.propagateFrom`) and settled
--| variables; at a leaf every variable is settled, pending ones because search found nothing to
--| branch on (`pickNone`), the others by the invariant, so the leaf is the solution
--| (`leafComplete`); else the pick is pending with candidates (`pickSome`), the branch at the
--| solution's value keeps it and settles the variable branched on, and its search reaches it
--| (`reachesBranch`).
theorem searchComplete ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (index: Graph.Index v)
    (a: Assignment v d) (lawful: problem.Lawful) (solution: problem.Solution a) (limit: Option Nat) (order: Branching v)
    (pending: Set v) (agenda: Aoc.Common.Solver.Propagation.Agenda v) (store: Store v d)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (has: ∀ (x: v) => store.Has x ↔ x ∈ problem.variables)
    (declared: ∀ (x: v) => x ∈ pending → x ∈ problem.variables)
    (off: SettledOff problem pending store):
    Reaches a limit (problem.searchCopy (problem.network index) limit order pending agenda store)
    decreasing pending.size
:=
  let network := problem.network index
  match zero: limit == Some 0 with
    | True =>
      rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifTrue problem network limit order pending agenda store
              zero then
        Inr (Inr (0, limitZero limit zero, arithmetic))
    | False =>
      let (next, ranKeeping, admits, wfNext, hasNext) :=
        Network.propagateFrom network a (problem.networkKeeps index a lawful solution) agenda store wf within
      let ran := Network.propagateOk network agenda store next next.mark ranKeeping
      let keeps := (Network.propagateSettled network agenda store next ran wf).left
      let offNext: SettledOff problem pending next := x listed out => keeps x (off x listed out)
      let hasNow := (x: v) => iffTrans (hasNext x) (has x)
      match picked: next.pick pending order with
        | None =>
          rewrite Aoc.Common.Solver.ConstraintProblem.searchCopy.eq.ifFalse.ok.none problem network limit order pending
                  agenda store zero next ran picked then
            match none: (pending.filter (variable => next.count variable == None)).isEmpty with
              | True =>
                Inl
                  (leafComplete problem next a admits solution (x listed =>
                    let hasX := (hasNow x).backward listed
                    match inPending: x ∈ pending with
                      | True => pendingSettled next pending order a x admits hasX inPending picked none
                      | False =>
                        Store.settledValue next x
                          (offNext x listed (held => Bool.falseNotTrue (Eq.trans inPending.flipped held)))))
              | False =>
                let (x, member) := Set.memOfNotEmpty (pending.filter (variable => next.count variable == None)) none
                Inr (Inl (x, member))
        | Some (chosen, later, candidates) =>
          let (present, several, isCandidates) := pickSome next pending order chosen later candidates picked
          let member := hasOfSeveral next chosen several
          let (value, got, allowed) := admits.left chosen member
          let (cs, found) := candidatesOfSeveral next chosen several
          let inValues: value ∈ candidates.toList :=
            rewrite isCandidates, found then
              (Set.memToList cs value).backward (candidatesOfAllows next chosen cs value found allowed)
          let permits: (Keep chosen (Set.singleton value): Pruning v d).Permits next a := _ other gotOther =>
            (Set.containsInsertIff Set.empty value other).backward
              (Inl (Option.someInjective (Eq.trans gotOther.flipped got)))
          let (child, applied, childAdmits) :=
            Store.applyAdmits next (Keep chosen (Set.singleton value)) a admits permits
          let childWf := Store.applyWellFormed next child (Keep chosen (Set.singleton value)) wfNext applied
          let stepped := Store.applyStep next child (Keep chosen (Set.singleton value)) applied
          let childHas: ∀ (x: v) => child.Has x ↔ x ∈ problem.variables := x =>
            let one := Store.stepHas next (Keep chosen (Set.singleton value)) x
            let oneChild: child.Has x ↔ next.Has x := rewrite stepped at one then one
            iffTrans oneChild (hasNow x)
          let notEmptied := Store.applyNotEmptied next child (Keep chosen (Set.singleton value)) applied
          let settledChosen: child.Settled chosen :=
            let now := Store.stepKeepSettles next chosen value member notEmptied
            rewrite stepped at now then now
          let keepsChild: next.KeepsSettled child :=
            let now := Store.stepKeepsSettled next (Keep chosen (Set.singleton value))
            rewrite stepped at now then now
          let childOff: SettledOff problem (pending.remove chosen) child := x listedX out =>
            if same: x = chosen then rewrite same then settledChosen
            else
              let wasOut: x ∉ pending := held => out (rewrite Set.containsRemoveOther pending chosen x same then held)
              keepsChild x (offNext x listedX wasOut)
          rewrite searchBranches problem network limit order pending agenda store next chosen later candidates zero ran
                  picked present then
            foldReaches
              (Reaches a limit)
              (searchStep problem network limit later pending next chosen)
              candidates.toList
              ([], Set.empty)
              value
              inValues
              (acc =>
                reachesBranch problem network limit later pending next child chosen a acc value applied (inner =>
                  searchComplete problem index a lawful solution inner later
                    (pending.remove chosen)
                    (network.wake child Aoc.Common.Solver.Propagation.Agenda.empty chosen)
                    child
                    childWf
                    childAdmits
                    childHas
                    (x inRest =>
                      if same: x = chosen then
                        Void.impossible
                          (Bool.falseNotTrue
                            (Eq.trans (Set.containsRemove pending chosen).flipped (rewrite same at inRest then inRest)))
                      else declared x (rewrite Set.containsRemoveOther pending chosen x same at inRest then inRest))
                    childOff
                    [decreasing := Set.removeSmaller pending chosen present]))
              (acc other reached => reachesStep problem network limit later pending next chosen a acc other reached)

--| Search from the problem's start reaches every solution of a lawful problem, whatever the order.
theorem searchStartReaches ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (a: Assignment v d)
    (lawful: problem.Lawful) (solution: problem.Solution a) (limit: Option Nat) (order: Branching v):
    Reaches a limit (problem.searchStart limit order) :=
  searchComplete problem problem.store.index a lawful solution limit order problem.variables.toSet
    (problem.network problem.store.index).everything
    problem.store
    (ConstraintProblem.storeWellFormed problem)
    (problem.solutionAdmits a solution)
    (x => problem.storeHas x)
    (x member => (Set.containsFromListIff problem.variables x).forward member)
    (x listed out => Void.impossible (out ((Set.containsFromListIff problem.variables x).backward listed)))

theorem completeInjective ∀ [auto ordV: Ord v] [x y: r] (same: (Complete x: Completeness v d r) = Complete y): x = y :=
  cases

theorem unboundedNotComplete ∀ [auto ordV: Ord v] [variables: Set v] [found: List (Assignment v d)] [result: r]
    (same: (Unbounded variables found: Completeness v d r) = Complete result):
    Void :=
  cases

--| `searchFrom` finishing means search left no variable without finite candidates.
theorem searchFromComplete ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (limit: Option Nat)
    (order: Branching v) (found: List (Assignment v d))
    (finished: problem.searchFrom limit (branchOn := order) = Complete found):
    found = (problem.searchStart limit order).fst ∧ (problem.searchStart limit order).snd.isEmpty :=
  let copied: problem.searchFromCopy limit (branchOn := order) = Complete found :=
    Eq.trans (Aoc.Common.Solver.Trail.ConstraintProblem.searchFromIsCopy problem limit order).flipped finished
  match r: problem.searchCopy
    (problem.network problem.store.index)
    limit
    order
    problem.variables.toSet
    (problem.network problem.store.index).everything
    problem.store with
    | (result, unbounded) =>
      match e: unbounded.isEmpty with
        | True => ((completeInjective copied).flipped, byComputing)

--| A finished unlimited search found every solution, whatever the order.
theorem ConstraintProblem.solutionsCompleteBy ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (order: Branching v) (all: List (Assignment v d)) (a: Assignment v d) (lawful: problem.Lawful)
    (finished: problem.solutions (branchOn := order) = Complete all) (solution: problem.Solution a):
    a ∈ all :=
  let (same, empty) := searchFromComplete problem None order all finished
  match searchStartReaches problem a lawful solution None order with
    | Inl inFound => rewrite same then inFound
    | Inr (Inl (x, inUnbounded)) =>
      Void.impossible (Bool.falseNotTrue (Eq.trans (Set.notEmptyOfMem _ x inUnbounded).flipped empty))
    | Inr (Inr (count, isLimit, _)) => Void.impossible (Option.noneNotSome count isLimit)

--| Under a limit, `Complete` means "all" only if the limit wasn't reached, whatever the order.
theorem ConstraintProblem.solutionsUpToCompleteBy ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (order: Branching v) (n: Nat) (found: List (Assignment v d))
    (a: Assignment v d) (lawful: problem.Lawful)
    (finished: problem.solutionsUpTo n (branchOn := order) = Complete found)
    (room: found.length < n) (solution: problem.Solution a):
    a ∈ found :=
  let (same, empty) := searchFromComplete problem (Some n) order found finished
  match searchStartReaches problem a lawful solution (Some n) order with
    | Inl inFound => rewrite same then inFound
    | Inr (Inl (x, inUnbounded)) =>
      Void.impossible (Bool.falseNotTrue (Eq.trans (Set.notEmptyOfMem _ x inUnbounded).flipped empty))
    | Inr (Inr (count, isLimit, enough)) =>
      let roomThere := rewrite same at room then room
      Void.impossible (arithmetic [Option.someInjective isLimit])

--| Search returns no solution twice, whatever the order.
theorem ConstraintProblem.solutionsDistinctBy ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (order: Branching v):
    (problem.solutions (branchOn := order) |> Completeness.found).Distinct :=
  let same: (problem.solutions (branchOn := order) |> Completeness.found) = (problem.searchStart None order).fst :=
    searchFromFound problem None order
  rewrite same then
    searchDistinct problem
      (problem.network problem.store.index)
      None
      order
      problem.variables.toSet
      (problem.network problem.store.index).everything
      problem.store
      (ConstraintProblem.storeWellFormed problem)
      (x member => (Set.containsFromListIff problem.variables x).forward member)

--| A limit only truncates, whatever the order.
theorem ConstraintProblem.solutionsUpToTakeBy ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (order: Branching v) (n: Nat):
    (problem.solutionsUpTo n (branchOn := order) |> Completeness.found)
      = (problem.solutions (branchOn := order) |> Completeness.found).take n :=
  let limited: (problem.solutionsUpTo n (branchOn := order) |> Completeness.found)
    = (problem.searchStart (Some n) order).fst :=
    searchFromFound problem (Some n) order
  let unlimited: (problem.solutions (branchOn := order) |> Completeness.found) = (problem.searchStart None order).fst :=
    searchFromFound problem None order
  rewrite limited, unlimited then
    searchTake problem
      (problem.network problem.store.index)
      n
      order
      problem.variables.toSet
      (problem.network problem.store.index).everything
      problem.store

-- `only`

theorem oneInjective ∀ [x y: a] (same: (OneSolution x: Uniqueness a) = OneSolution y): x = y := cases

theorem severalFirst ∀ [x y z w: a] (same: (SeveralSolutions x y: Uniqueness a) = SeveralSolutions z w): x = z := cases

theorem severalSecond ∀ [x y z w: a] (same: (SeveralSolutions x y: Uniqueness a) = SeveralSolutions z w): y = w := cases

theorem noneNotOne ∀ [x: a] (same: (NoSolution: Uniqueness a) = OneSolution x): Void := cases

theorem unboundedFound ∀ [auto ordV: Ord v] [variables others: Set v] [found more: List (Assignment v d)]
    (same: (Unbounded variables found: Completeness v d r) = Unbounded others more):
    found = more :=
  cases

--| Everything found under a limit is a solution.
theorem upToSound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (order: Branching v)
    (n: Nat) (s: Assignment v d)
    (found: s ∈ problem.solutionsUpTo n (branchOn := order) |> Completeness.found):
    problem.Solution s :=
  ConstraintProblem.searchFromSoundBy problem order (Some n) s found

--| Nothing is found twice under a limit.
theorem upToDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (order: Branching v) (n: Nat):
    (problem.solutionsUpTo n (branchOn := order) |> Completeness.found).Distinct :=
  let same: (problem.solutionsUpTo n (branchOn := order) |> Completeness.found)
    = (problem.searchStart (Some n) order).fst :=
    searchFromFound problem (Some n) order
  rewrite same then
    searchDistinct problem
      (problem.network problem.store.index)
      (Some n)
      order
      problem.variables.toSet
      (problem.network problem.store.index).everything
      problem.store
      (ConstraintProblem.storeWellFormed problem)
      (x member => (Set.containsFromListIff problem.variables x).forward member)

--| The first two found under a limit of two are solutions, and differ.
theorem firstTwo ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (order: Branching v)
    (s t: Assignment v d) (rest: List (Assignment v d))
    (listed: (problem.solutionsUpTo 2 (branchOn := order) |> Completeness.found) = [s, t, ..rest]):
    problem.Solution s ∧ problem.Solution t ∧ s ≠ t :=
  let distinct := upToDistinct problem order 2
  let (notLater, _) := rewrite listed at distinct then distinct
  (
    upToSound problem order 2 s (rewrite listed then Inl byComputing),
    upToSound problem order 2 t (rewrite listed then Inr (Inl byComputing)),
    same => notLater (Inl same.flipped)
  )

--| `only` finding one solution means it is the only one, whatever the order.
theorem ConstraintProblem.onlyOneBy ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (order: Branching v) (s: Assignment v d) (lawful: problem.Lawful)
    (one: problem.only (branchOn := order) = Complete (OneSolution s)):
    problem.Solution s ∧ ∀ (t: Assignment v d) => problem.Solution t → t = s :=
  match r: problem.solutionsUpTo 2 (branchOn := order) with
    | Complete found =>
      match found with
        | [x] =>
          let same: x = s := oneInjective (completeInjective one)
          (
            upToSound problem order 2 s (rewrite r then Inl same),
            t solution =>
              match ConstraintProblem.solutionsUpToCompleteBy problem order 2 [x] t lawful r byComputing solution with
                | Inl isT => Eq.trans isT.flipped same
                | Inr none => Void.impossible none
          )
    | Unbounded variables found =>
      match found with
        | [x] => Void.impossible (unboundedNotComplete one)

--| `only` finding two means two different solutions, whatever the order; no lawfulness needed.
theorem ConstraintProblem.onlySeveralBy ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (order: Branching v) (s t: Assignment v d)
    (two: problem.only (branchOn := order) = Complete (SeveralSolutions s t)):
    problem.Solution s ∧ problem.Solution t ∧ s ≠ t :=
  match r: problem.solutionsUpTo 2 (branchOn := order) with
    | Complete found =>
      match found with
        | [x, y, ..rest] =>
          let picked := completeInjective two
          rewrite <- severalFirst picked, <- severalSecond picked then firstTwo problem order x y rest (rewrite r)
    | Unbounded variables found =>
      match found with
        | [x, y, ..rest] =>
          let picked := completeInjective two
          rewrite <- severalFirst picked, <- severalSecond picked then firstTwo problem order x y rest (rewrite r)

--| `only` finding none means there is none, whatever the order.
theorem ConstraintProblem.onlyNoneBy ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (order: Branching v) (a: Assignment v d) (lawful: problem.Lawful)
    (none: problem.only (branchOn := order) = Complete NoSolution):
    ¬problem.Solution a :=
  solution =>
    match r: problem.solutionsUpTo 2 (branchOn := order) with
      | Complete found =>
        match found with
          | [] => ConstraintProblem.solutionsUpToCompleteBy problem order 2 [] a lawful r byComputing solution
          | [x] => noneNotOne (completeInjective none).flipped
      | Unbounded variables found =>
        match found with
          | [x] => unboundedNotComplete none

--| `Unbounded` from `only` promises only soundness and at most one solution found, whatever the
--| order.
theorem ConstraintProblem.onlyUnboundedBy ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (order: Branching v) (variables: Set v) (found: List (Assignment v d))
    (unbounded: problem.only (branchOn := order) = Unbounded variables found):
    found.length ≤ 1 ∧ ∀ (s: Assignment v d) => s ∈ found → problem.Solution s :=
  match r: problem.solutionsUpTo 2 (branchOn := order) with
    | Unbounded others result =>
      match result with
        | [] =>
          let same := unboundedFound unbounded
          rewrite <- same then (byComputing, s inNil => Void.impossible inNil)
        | [x] =>
          let same := unboundedFound unbounded
          rewrite <- same then (byComputing, s member => upToSound problem order 2 s (rewrite r then member))

-- The top theorems, at the default order, in the words of `Aoc.Common`'s solver

--| Everything search returns is a solution, with or without a limit, finished or not; no
--| lawfulness needed.
theorem ConstraintProblem.searchFromSound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (limit: Option Nat) (a: Assignment v d)
    (found: a ∈ problem.searchFrom limit |> Completeness.found):
    problem.Solution a :=
  ConstraintProblem.searchFromSoundBy problem FewestCandidates limit a found

theorem ConstraintProblem.solutionsDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d):
    (problem.solutions |> Completeness.found).Distinct :=
  ConstraintProblem.solutionsDistinctBy problem FewestCandidates

--| A limit only truncates.
theorem ConstraintProblem.solutionsUpToTake ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (n: Nat):
    (problem.solutionsUpTo n |> Completeness.found) = (problem.solutions |> Completeness.found).take n :=
  ConstraintProblem.solutionsUpToTakeBy problem FewestCandidates n

--| A finished unlimited search found every solution.
theorem ConstraintProblem.solutionsComplete ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (all: List (Assignment v d)) (a: Assignment v d) (lawful: problem.Lawful)
    (finished: problem.solutions = Complete all) (solution: problem.Solution a):
    a ∈ all :=
  ConstraintProblem.solutionsCompleteBy problem FewestCandidates all a lawful finished solution

--| Under a limit, `Complete` means "all" only if the limit wasn't reached.
theorem ConstraintProblem.solutionsUpToComplete ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (n: Nat) (found: List (Assignment v d)) (a: Assignment v d) (lawful: problem.Lawful)
    (finished: problem.solutionsUpTo n = Complete found)
    (room: found.length < n) (solution: problem.Solution a):
    a ∈ found :=
  ConstraintProblem.solutionsUpToCompleteBy problem FewestCandidates n found a lawful finished room solution

--| `only` finding one solution means it is the only one.
theorem ConstraintProblem.onlyOne ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (s: Assignment v d) (lawful: problem.Lawful)
    (one: problem.only = Complete (OneSolution s)):
    problem.Solution s ∧ ∀ (t: Assignment v d) => problem.Solution t → t = s :=
  ConstraintProblem.onlyOneBy problem FewestCandidates s lawful one

--| `only` finding two means two different solutions; no lawfulness needed.
theorem ConstraintProblem.onlySeveral ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (s t: Assignment v d)
    (two: problem.only = Complete (SeveralSolutions s t)):
    problem.Solution s ∧ problem.Solution t ∧ s ≠ t :=
  ConstraintProblem.onlySeveralBy problem FewestCandidates s t two

--| `only` finding none means there is none.
theorem ConstraintProblem.onlyNone ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (a: Assignment v d) (lawful: problem.Lawful)
    (none: problem.only = Complete NoSolution):
    ¬problem.Solution a :=
  ConstraintProblem.onlyNoneBy problem FewestCandidates a lawful none

--| `Unbounded` from `only` promises only soundness and at most one solution found.
theorem ConstraintProblem.onlyUnbounded ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (variables: Set v) (found: List (Assignment v d))
    (unbounded: problem.only = Unbounded variables found):
    found.length ≤ 1 ∧ ∀ (s: Assignment v d) => s ∈ found → problem.Solution s :=
  ConstraintProblem.onlyUnboundedBy problem FewestCandidates variables found unbounded
