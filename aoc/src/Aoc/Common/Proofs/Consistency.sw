--| Propagation's local reasoning (`Aoc.Common`, `Solver.sw`), for days whose answer is what
--| propagation alone settles, not what every solution has: a family of candidates that every
--| propagator spares stays within the store, and where `deduce` answers, every `full` link is arc
--| consistent. Together they make the store `deduce` ends in the largest family of candidates
--| supported across every `full` link.

namespace Aoc.Common.Proofs.Consistency
import Aoc.Common (..)
import Aoc.Common (Propagation)
import Aoc.Common.Proofs (..)
import Std (Array, Bool, DecEq, Eq, List, Map, Nat, Numbering, Option, Pair, Result, Set, Void)

-- Sets

--| A filter that keeps as many keys as the set has keeps every key.
theorem filterSizeKeeps ∀ [auto ord: Ord k] (s: Set k) (p: k → Bool) (x: k)
    (same: (s.filter p).size = s.size)
    (held: x ∈ s):
    p x = True :=
  match passes: p x with
    | True => byComputing
    | False =>
      let subset: s.filter p ⊆ s := y inFilter => ((Set.containsFilterIff s y p).forward inFilter).left
      let dropped: x ∉ s.filter p := inFilter =>
        Bool.falseNotTrue (Eq.trans passes.flipped ((Set.containsFilterIff s x p).forward inFilter).right)
      let out: x ∈ Set.difference s (s.filter p) :=
        (Set.containsDifferenceIff s x (s.filter p)).backward (held, Bool.falseOfNotTrue _ dropped)
      Void.impossible
        (arithmetic [
          Set.sizeDifferenceSubset s (s.filter p) subset,
          Set.sizePositive (Set.difference s (s.filter p)) x out
        ])

--| A set holding `x` and nothing else has one key.
theorem sizeOneOf ∀ [auto ord: Ord k] (s: Set k) (x: k) (held: x ∈ s) (only: ∀ (y ∈ s) => y = x): s.size = 1 :=
  let within: s ⊆ Set.singleton x := y inSet => rewrite only y inSet then Set.containsInsert x Set.empty
  arithmetic [
    Set.sizeSubset (Set.singleton x) s within,
    Set.sizePositive s x held,
    Set.sizeInsertNew Set.empty x byComputing,
    Set.sizeEmpty [ord := ord]
  ]

--| A `Set.any` that holds has a member that passes.
theorem anyHeld ∀ [auto ord: Ord k] (s: Set k) (p: k → Bool) (held: s.any p = True): ∃ (x ∈ s) => p x = True :=
  let listed: (Map.toList s.items).any (e => p e.fst) = True :=
    rewrite Map.anyToList s.items (key unit => p key) at held then held
  let ((x, unit), inEntries, passes) := (List.anyReads (Map.toList s.items) (e => p e.fst)).forward listed
  (x, (Set.containsToList s x).backward (match unit with | () => inEntries), passes)

-- One step

--| A step that narrows nothing leaves the store as it was.
theorem Store.stepSame ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d)
    (quiet: (store.step p).snd ≠ Narrowed):
    (store.step p).fst = store :=
  match Store.stepShape store p with
    | Inl (_, same, _) => same
    | Inr (Inl (_, same, _)) => same
    | Inr (Inr (narrowed, _)) => Void.impossible (quiet narrowed)

--| A step changes only the cell of its pruning's variable.
theorem Store.stepCellOther ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d) (x: v)
    (apart: x ≠ p.variable):
    (store.step p).fst.cell x = store.cell x :=
  match Store.stepShape store p with
    | Inl (_, same, _) => rewrite same
    | Inr (Inl (_, same, _)) => rewrite same
    | Inr (Inr (_, number, kept, n, _, _, wrote)) =>
      let other: store.numbering.number x ≠ Some number := atNumber =>
        apart (Numbering.distinct store.numbering atNumber n)
      wroteCellOther store (store.step p).fst number kept x wrote other

--| A `KeepWhere` that leaves its variable's candidates as they were keeps every one of them.
theorem Store.stepKeepWhereUnchanged ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (keep: d → Bool)
    (before: Set d) (value: d)
    (found: store.candidates x = Some before)
    (unchanged: (store.step (KeepWhere x keep)).snd = Unchanged)
    (held: value ∈ before):
    keep value = True :=
  let within: store.cell x = Within before := match c: store.cell x with
    | Within cs => rewrite Option.someInjective found
  match Store.stepShape store (KeepWhere x keep) with
    | Inl (_, _, Inl unnumbered) =>
      Void.impossible (withinNotAbsent (Eq.trans within.flipped (Store.cellUnnumbered store x unnumbered)))
    | Inl (_, _, Inr (number, n, shape)) =>
      let old: store.cells.getOr number Absent = Within before :=
        Eq.trans (Store.cellOf store x number n).flipped within
      match shape with
        | Inl none => Void.impossible (Option.someNotNone _ (rewrite old at none then none))
        | Inr (kept, before2, k, _, old2, sizes) =>
          let sameBefore: before2 = before := match Eq.trans old2.flipped old with
            | e => cases
          let filtered: before.filter keep = kept := Option.someInjective (rewrite old at k then k)
          filterSizeKeeps before keep value (rewrite filtered, <- sameBefore then sizes) held
    | Inr (Inl (emptied, _)) => Void.impossible (unchangedNotEmptied (Eq.trans unchanged.flipped emptied))
    | Inr (Inr (narrowed, _)) => Void.impossible (unchangedNotNarrowed (Eq.trans unchanged.flipped narrowed))

-- The prunings of one run

--| What the variables a run narrowed were before it: none it didn't narrow changed, and the ones
--| it had narrowed before are still listed.
theorem Store.applyAllKeepingCellOther ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed after: List v) (x: v)
    (applied: store.applyAllKeeping prunings (narrowed := narrowed) = (next, Ok after))
    (out: x ∉ after):
    x ∉ narrowed ∧ next.cell x = store.cell x :=
  match prunings with
    | [] =>
      let sameStore: store = next := Eq.cong Pair.fst applied
      let sameList: narrowed = after := Result.okInjective (Eq.cong Pair.snd applied)
      (rewrite sameList then out, rewrite sameStore)
    | [p, ..rest] =>
      let unchanged := Store.stepSame store p
      match s: store.step p with
        | (stepped, Narrowed) =>
          let (outLater, cellLater) :=
            Store.applyAllKeepingCellOther stepped next rest [p.variable, ..narrowed] after x applied out
          let apart: x ≠ p.variable := same => outLater (Inl same.flipped)
          let stepCell := Store.stepCellOther store p x apart
          (member => outLater (Inr member), Eq.trans cellLater (rewrite s at stepCell then stepCell))
        | (stepped, Unchanged) =>
          let same: stepped = store := unchanged (e => unchangedNotNarrowed e)
          let (outLater, cellLater) := Store.applyAllKeepingCellOther stepped next rest narrowed after x applied out
          (outLater, rewrite <- same then cellLater)

--| A run that narrows a variable lists it.
theorem Store.applyAllKeepingListed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed after: List v) (x: v)
    (applied: store.applyAllKeeping prunings (narrowed := narrowed) = (next, Ok after))
    (listed: x ∈ narrowed):
    x ∈ after :=
  match prunings with
    | [] => rewrite <- Result.okInjective (Eq.cong Pair.snd applied) then listed
    | [p, ..rest] =>
      match s: store.step p with
        | (stepped, Narrowed) =>
          Store.applyAllKeepingListed stepped next rest [p.variable, ..narrowed] after x applied (Inr listed)
        | (stepped, Unchanged) => Store.applyAllKeepingListed stepped next rest narrowed after x applied listed

-- Families of candidates

--| Every value `family` gives a variable is one the store allows it.
def Store.Contains [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (family: v → Set d): Prop :=
  ∀ (x: v) (value ∈ family x) => store.allows x value

--| A pruning that keeps every value `family` gives its variable keeps the family within the store.
theorem Store.stepContains ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d)
    (family: v → Set d) (within: store.Contains family) (spares: ∀ (value ∈ family p.variable) => p.keepsValue value):
    (store.step p).fst.Contains family :=
  match Store.stepShape store p with
    | Inl (_, same, _) => rewrite same then within
    | Inr (Inl (_, same, _)) => rewrite same then within
    | Inr (Inr (_, number, kept, n, k, _, wrote)) =>
      let next := (store.step p).fst
      let old := store.cells.getOr number Absent
      let inside := Array.ltSizeOfGetOr store.cells number Absent (Pruning.keepsPresent p old kept k)
      x value member =>
        let allowed := within x value member
        match numberCases store.numbering x number with
          | Inl atNumber =>
            let same: x = p.variable := Numbering.distinct store.numbering atNumber n
            let allowsOld: old.allows value :=
              rewrite Store.allowsCell store x value, Store.cellOf store x number atNumber at allowed then allowed
            let inKept :=
              (Pruning.keepsIff p old kept value k).backward (allowsOld, spares value (rewrite <- same then member))
            rewrite Store.allowsCell next x value, wroteCellAt store next number kept x wrote inside atNumber then
              inKept
          | Inr other =>
            rewrite Store.allowsCell next x value,
                wroteCellOther store next number kept x wrote other,
                <- Store.allowsCell store x value then
              allowed

--| Prunings that each keep every value `family` gives their variable keep the family within the
--| store, whether or not one of them fails.
theorem Store.applyAllKeepingContains ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v) (family: v → Set d) (within: store.Contains family)
    (spares: ∀ ((p: Pruning v d) ∈ prunings) => ∀ (value ∈ family p.variable) => p.keepsValue value):
    (store.applyAllKeeping prunings (narrowed := narrowed)).fst.Contains family :=
  match prunings with
    | [] => within
    | [p, ..rest] =>
      let stepped := Store.stepContains store p family within (spares p (Inl byComputing))
      let later := (q: Pruning v d) (member: q ∈ rest) => spares q (Inr member)
      match s: store.step p with
        | (next, Emptied) => stepped
        | (next, Narrowed) => Store.applyAllKeepingContains next rest [p.variable, ..narrowed] family stepped later
        | (next, Unchanged) => Store.applyAllKeepingContains next rest narrowed family stepped later

--| `next` shrinks `store`: a variable with candidates still has candidates, some of the ones it
--| had, and one that isn't the store's stays so.
def Store.Shrinks [auto ordV: Ord v] [auto ordD: Ord d] (next store: Store v d): Prop :=
  (∀ (x: v) (before: Set d) => store.cell x = Within before
    → ∃ (after: Set d) => next.cell x = Within after ∧ after ⊆ before)
    ∧ ∀ (x: v) => store.cell x = Absent → next.cell x = Absent

theorem Store.shrinksRefl ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d): store.Shrinks store :=
  (x before found => (before, found, value held => held), x absent => absent)

theorem Store.shrinksTrans ∀ [auto ordV: Ord v] [auto ordD: Ord d] (a b c: Store v d)
    (ab: a.Shrinks b) (bc: b.Shrinks c):
    a.Shrinks c :=
  (
    x before found =>
      let (middle, atB, smaller) := bc.left x before found
      let (after, atA, smallest) := ab.left x middle atB
      (after, atA, value held => smaller value (smallest value held)),
    x absent => ab.right x (bc.right x absent)
  )

theorem Store.stepShrinks ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d):
    (store.step p).fst.Shrinks store :=
  match Store.stepShape store p with
    | Inl (_, same, _) => rewrite same then Store.shrinksRefl store
    | Inr (Inl (_, same, _)) => rewrite same then Store.shrinksRefl store
    | Inr (Inr (_, number, kept, n, k, _, wrote)) =>
      let next := (store.step p).fst
      let old := store.cells.getOr number Absent
      let present := Pruning.keepsPresent p old kept k
      let inside := Array.ltSizeOfGetOr store.cells number Absent present
      (
        x before found =>
          match numberCases store.numbering x number with
            | Inl atNumber =>
              let isOld: old = Within before := Eq.trans (Store.cellOf store x number atNumber).flipped found
              (
                kept,
                wroteCellAt store next number kept x wrote inside atNumber,
                Pruning.keptWithin p before kept (rewrite isOld at k then k)
              )
            | Inr other =>
              (before, rewrite wroteCellOther store next number kept x wrote other then found, value held => held),
        x absent =>
          match numberCases store.numbering x number with
            | Inl atNumber => Void.impossible (present (Eq.trans (Store.cellOf store x number atNumber).flipped absent))
            | Inr other => rewrite wroteCellOther store next number kept x wrote other then absent
      )

theorem Store.applyAllKeepingShrinks ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v):
    (store.applyAllKeeping prunings (narrowed := narrowed)).fst.Shrinks store :=
  match prunings with
    | [] => Store.shrinksRefl store
    | [p, ..rest] =>
      let stepped := Store.stepShrinks store p
      match s: store.step p with
        | (next, Emptied) => stepped
        | (next, Narrowed) =>
          Store.shrinksTrans _ next store (Store.applyAllKeepingShrinks next rest [p.variable, ..narrowed]) stepped
        | (next, Unchanged) => Store.shrinksTrans _ next store (Store.applyAllKeepingShrinks next rest narrowed) stepped

-- Links

--| Across a link, each value `family` gives either variable is related to one it gives the other.
def SupportedAcross [auto ordV: Ord v] [auto ordD: Ord d] (family: v → Set d) (first second: v) (related: d → d → Bool):
    Prop :=
  (∀ (one ∈ family first) => ∃ (other ∈ family second) => related one other)
    ∧ ∀ (other ∈ family second) => ∃ (one ∈ family first) => related one other

--| The store's candidates are supported across the link, where both variables have candidates:
--| what `Propagator.full` leaves when it narrows nothing.
def Store.ArcConsistent [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (first second: v) (related: d → d → Bool):
    Prop :=
  ∀ (firsts seconds: Set d) => store.candidates first = Some firsts
    → store.candidates second = Some seconds
    → (∀ (one ∈ firsts) => ∃ (other ∈ seconds) => related one other)
      ∧ ∀ (other ∈ seconds) => ∃ (one ∈ firsts) => related one other

--| The propagator's prunings, run on any store `family` is within, keep every value the family
--| gives their variables.
def Propagator.Spares [auto ordV: Ord v] [auto ordD: Ord d] (p: Propagator v d) (family: v → Set d): Prop :=
  ∀ (store: Store v d) (changed: Set v) (pruning: Pruning v d) => store.Contains family
    → pruning ∈ p.run store changed
    → ∀ (value ∈ family pruning.variable) => pruning.keepsValue value

--| Every propagator of the problem spares `family`.
def ConstraintProblem.Spares [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (family: v → Set d):
    Prop :=
  ∀ (c: Constraint v d) (p: Propagator v d) => c ∈ problem.constraints → p ∈ c.propagators → p.Spares family

--| `full` spares a family supported across its link: a value the family gives one variable has a
--| related value the family gives the other, which the store allows, so is among its candidates.
theorem Propagator.fullSpares ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v)
    (related: d → d → Bool) (family: v → Set d)
    (supported: SupportedAcross family first second related):
    (Propagator.full first second related).Spares family :=
  store changed pruning within member value inFamily =>
    match cf: store.candidates first, cs: store.candidates second with
      | Some firsts, Some seconds =>
        match member with
          | Inl same =>
            let (one, oneIn, r) := supported.right value (rewrite <- same at inFamily then inFamily)
            let oneHeld := candidatesOfAllows store first firsts one cf (within first one oneIn)
            rewrite <- same then Set.anyOfMem firsts (one => related one value) one oneHeld r
          | Inr (Inl same) =>
            let (other, otherIn, r) := supported.left value (rewrite <- same at inFamily then inFamily)
            let otherHeld := candidatesOfAllows store second seconds other cs (within second other otherIn)
            rewrite <- same then Set.anyOfMem seconds (other => related value other) other otherHeld r
          | Inr (Inr none) => Void.impossible none

--| A `full` run that narrows neither variable found them arc consistent: each `KeepWhere` kept
--| every candidate, so each has a related candidate of the other.
theorem Propagator.fullQuiet ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool)
    (store next: Store v d) (changed: Set v) (narrowed: List v)
    (applied: store.applyAllKeeping ((Propagator.full first second related).run store changed) = (next, Ok narrowed))
    (firstOut: first ∉ narrowed)
    (secondOut: second ∉ narrowed):
    store.ArcConsistent first second related :=
  firsts seconds cf cs =>
    let keepSecond: Pruning v d := KeepWhere second (other => firsts.any (one => related one other))
    let keepFirst: Pruning v d := KeepWhere first (one => seconds.any (other => related one other))
    let ran: store.applyAllKeeping [keepSecond, keepFirst] = (next, Ok narrowed) :=
      rewrite cf, cs at applied then applied
    let secondSame := Store.stepSame store keepSecond
    match s1: store.step keepSecond with
      | (afterSecond, Narrowed) =>
        Void.impossible
          (secondOut
            (Store.applyAllKeepingListed afterSecond next [keepFirst] [second] narrowed second ran (Inl byComputing)))
      | (afterSecond, Unchanged) =>
        let sameSecond: afterSecond = store := secondSame (e => unchangedNotNarrowed e)
        let ranFirst: store.applyAllKeeping [keepFirst] = (next, Ok narrowed) := rewrite sameSecond at ran then ran
        let firstSame := Store.stepSame store keepFirst
        match s2: store.step keepFirst with
          | (afterFirst, Narrowed) =>
            Void.impossible
              (firstOut
                (Store.applyAllKeepingListed afterFirst next [] [first] narrowed first ranFirst (Inl byComputing)))
          | (afterFirst, Unchanged) => (
            one oneIn =>
              anyHeld seconds
                (other => related one other)
                (Store.stepKeepWhereUnchanged store first _ firsts one cf (Eq.cong Pair.snd s2) oneIn),
            other otherIn =>
              anyHeld firsts
                (one => related one other)
                (Store.stepKeepWhereUnchanged store second _ seconds other cs (Eq.cong Pair.snd s1) otherIn)
          )

-- Invariants of propagation

--| Propagation that ends well keeps any invariant of the agenda and the store that each step
--| keeps, a step being a propagator popped from the agenda that runs and succeeds, or a popped key
--| with no propagator; and it ends with nothing on the agenda. By induction along
--| `propagateKeeping`, as `Network.propagateTrace`.
theorem Network.propagateHolds ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d)
    (inv: Propagation.Agenda v → Store v d → Prop)
    (skips: ∀ (agenda: Propagation.Agenda v) (store: Store v d) (key: Nat) (queue: Set Nat) => agenda.queue.popMin
      = Some (key, queue)
      → network.propagators.get key = None
      → inv agenda store
      → inv { queue, changed = agenda.changed.remove key } store)
    (steps: ∀ (agenda: Propagation.Agenda v) (store next: Store v d) (key: Nat) (queue: Set
        Nat) (entry: Propagation.Entry v d) (narrowed: List v) => Store.WellFormed v d store
      → agenda.queue.popMin = Some (key, queue)
      → network.propagators.get key = Some entry
      → store.applyAllKeeping (entry.propagator.run store (agenda.changed.getOr key Set.empty)) = (next, Ok narrowed)
      → inv agenda store
      → inv (narrowed.foldLeft { queue, changed = agenda.changed.remove key } (network.wake next)) next)
    (agenda: Propagation.Agenda v) (store final: Store v d)
    (wf: Store.WellFormed v d store) (holds: inv agenda store)
    (ran: network.propagate agenda store = Ok final):
    ∃ (left: Propagation.Agenda v) => left.queue.popMin = None ∧ inv left final
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None =>
      let stopped := Propagation.Network.propagateKeeping.eq.none network agenda store store.mark popped
      let same: store = final :=
        Result.okInjective
          (Eq.trans (Aoc.Common.Proofs.Network.propagateOk network agenda store store store.mark stopped).flipped ran)
      (agenda, popped, rewrite <- same then holds)
    | Some (key, queue) =>
      let rest: Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match found: network.propagators.get key with
        | None =>
          let skip :=
            Propagation.Network.propagateKeeping.eq.alt2.none network agenda store store.mark key queue popped found
          Network.propagateHolds network inv skips steps rest store final wf
            (skips agenda store key queue popped found holds)
            (Eq.trans (Aoc.Common.Proofs.Network.propagateSame network agenda rest store store skip).flipped ran)
        | Some entry =>
          match applied: store.applyAllKeeping (entry.propagator.run store (agenda.changed.getOr key Set.empty)) with
            | (next, Err variable) =>
              let failed :=
                Propagation.Network.propagateKeeping.eq.alt2.some.alt1 network agenda store store.mark key queue popped
                    entry found next variable applied
              Void.impossible
                (Result.errNotOk
                  (Eq.trans
                    (Aoc.Common.Proofs.Network.propagateErr network agenda store next store.mark _ failed).flipped
                    ran))
            | (next, Ok narrowed) =>
              let ok: store.applyAll (entry.propagator.run store (agenda.changed.getOr key Set.empty))
                = Ok (next, narrowed) :=
                rewrite applied
              let wfNext := Store.applyAllWellFormed store next _ narrowed wf ok
              let holdsNext := steps agenda store next key queue entry narrowed wf popped found applied holds
              let woken := narrowed.foldLeft rest (network.wake next)
              let step :=
                Aoc.Common.Proofs.Network.propagateKeepingStep network agenda store next key queue entry narrowed wf
                    popped found applied
              let ranNext: network.propagate woken next = Ok final :=
                Eq.trans (Aoc.Common.Proofs.Network.propagateSame network agenda woken store next step).flipped ran
              let (order, _) := Store.applyAllCounted store next _ narrowed wf ok
              match order with
                | Inl (same, none) =>
                  let holdsRest: inv rest store := rewrite same, none at holdsNext then holdsNext
                  let ranRest: network.propagate rest store = Ok final := rewrite same, none at ranNext then ranNext
                  Network.propagateHolds network inv skips steps rest store final wf holdsRest ranRest
                | Inr (Inl fewer) =>
                  Network.propagateHolds network inv skips steps woken next final wfNext holdsNext ranNext
                | Inr (Inr (equal, smaller)) =>
                  Network.propagateHolds network inv skips steps woken next final wfNext holdsNext ranNext

-- Who watches a variable

--| The watcher `ConstraintProblem.network` gives the propagator numbered `key`.
def watcherOf [auto ordV: Ord v] [auto ordD: Ord d] (key: Nat) (entry: Propagation.Entry v d): Propagation.Watcher :=
  { key, wake = entry.propagator.wake, told = entry.propagator.tellsChanged }

--| `watched` with `watcher` added to `variable`'s list, if `numbering` numbers it.
def addWatcher [auto ordV: Ord v] (numbering: Numbering v) (watcher: Propagation.Watcher)
    (watched: Array (List Propagation.Watcher)) (variable: v):
    Array (List Propagation.Watcher) :=
  match numbering.number variable with
    | Some number => watched.modify number (old => [watcher, ..old])
    | None => watched

theorem ConstraintProblem.networkWatchers ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (numbering: Numbering v):
    (problem.network numbering).watchers
      = problem.runOrder.withIndex.foldLeft (Array.replicate numbering.size []) (acc (key, entry) =>
        entry.scope.foldLeft acc (addWatcher numbering (watcherOf key entry))) :=
  byComputing

--| Adding a watcher keeps every watcher already listed, and the array's size.
theorem addWatcherKeeps ∀ [auto ordV: Ord v] (numbering: Numbering v) (watcher other: Propagation.Watcher)
    (watched: Array (List Propagation.Watcher)) (variable: v) (number: Nat)
    (inRange: number < numbering.size)
    (listed: watched.size = numbering.size → other ∈ watched.getOr number []):
    (addWatcher numbering watcher watched variable).size = numbering.size
      → other ∈ (addWatcher numbering watcher watched variable).getOr number [] :=
  match n: numbering.number variable with
    | None => listed
    | Some slot => sized =>
      let sameSize: watched.size = numbering.size := Eq.trans (Array.sizeModify watched slot _).flipped sized
      let inside: number < watched.size := rewrite sameSize then inRange
      rewrite Array.getOrModify watched slot (old => [watcher, ..old]) number [] inside then
        match e: slot == number with
          | True => Inr (listed sameSize)
          | False => listed sameSize

--| Adding a watcher for a variable lists it under the variable's number.
theorem addWatcherHits ∀ [auto ordV: Ord v] (numbering: Numbering v) (watcher: Propagation.Watcher)
    (watched: Array (List Propagation.Watcher)) (variable: v) (number: Nat)
    (numbered: numbering.number variable = Some number):
    (addWatcher numbering watcher watched variable).size = numbering.size
      → watcher ∈ (addWatcher numbering watcher watched variable).getOr number [] :=
  rewrite numbered then
    sized =>
      let inside: number < watched.size :=
        rewrite <- Array.sizeModify watched number (old => [watcher, ..old]), sized then
          numbering.below variable number numbered
      rewrite Array.getOrModify watched number (old => [watcher, ..old]) number [] inside, DecEq.refl number then
        Inl byComputing

--| The network lists every propagator among the watchers of each numbered variable in its scope.
theorem ConstraintProblem.networkWatches ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (numbering: Numbering v) (key: Nat) (entry: Propagation.Entry v d) (x: v) (number: Nat)
    (found: (problem.network numbering).propagators.get key = Some entry)
    (inScope: x ∈ entry.scope)
    (numbered: numbering.number x = Some number):
    watcherOf key entry ∈ (problem.network numbering).watchers.getOr number [] :=
  let inRange := numbering.below x number numbered
  let got: problem.runOrder.get key = Some entry := rewrite problem.networkPropagators numbering at found then found
  let member: (key, entry) ∈ problem.runOrder.withIndex := (List.memWithIndex problem.runOrder key entry).backward got
  let step := (acc: Array (List Propagation.Watcher)) ((k, e): (Nat, Propagation.Entry v d)) =>
    e.scope.foldLeft acc (addWatcher numbering (watcherOf k e))
  let start: Array (List Propagation.Watcher) := Array.replicate numbering.size []
  let q := (acc: Array (List Propagation.Watcher)) =>
    acc.size = numbering.size → watcherOf key entry ∈ acc.getOr number []
  let sizes: (problem.runOrder.withIndex.foldLeft start step).size = numbering.size :=
    List.foldLeftKeeps
      [q := (acc: Array (List Propagation.Watcher)) => acc.size = numbering.size]
      step
      problem.runOrder.withIndex
      start
      (acc item sized =>
        match item with
          | (k, e) =>
            List.foldLeftKeeps
              [q := (acc: Array (List Propagation.Watcher)) => acc.size = numbering.size]
              (addWatcher numbering (watcherOf k e))
              e.scope
              acc
              (inner y innerSized =>
                match ny: numbering.number y with
                  | Some slot => rewrite Array.sizeModify inner slot (old => [watcherOf k e, ..old]) then innerSized
                  | None => innerSized)
              sized)
      (Array.sizeReplicate numbering.size [])
  let listed: q (problem.runOrder.withIndex.foldLeft start step) :=
    List.foldLeftHits
      [q := q]
      step
      problem.runOrder.withIndex
      start
      (key, entry)
      member
      (acc item before =>
        match item with
          | (k, e) =>
            List.foldLeftKeeps
              [q := q]
              (addWatcher numbering (watcherOf k e))
              e.scope
              acc
              (inner y innerListed =>
                addWatcherKeeps numbering (watcherOf k e) (watcherOf key entry) inner y number inRange innerListed)
              before)
      (acc =>
        List.foldLeftHits
          [q := q]
          (addWatcher numbering (watcherOf key entry))
          entry.scope
          acc
          x
          inScope
          (inner y innerListed =>
            addWatcherKeeps numbering (watcherOf key entry) (watcherOf key entry) inner y number inRange innerListed)
          (inner => addWatcherHits numbering (watcherOf key entry) inner x number numbered))
  rewrite problem.networkWatchers numbering then listed sizes

--| A change to a variable queues every watcher of it that wakes on any narrowing.
theorem Network.wakeQueues ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d) (store: Store v d)
    (agenda: Propagation.Agenda v) (variable: v) (number: Nat) (watcher: Propagation.Watcher)
    (numbered: store.numbering.number variable = Some number)
    (watching: watcher ∈ network.watchers.getOr number [])
    (narrowing: watcher.wake = WhenNarrowed):
    watcher.key ∈ (network.wake store agenda variable).queue :=
  rewrite numbered then
    List.foldLeftHits
      [q := (acc: Propagation.Agenda v) => watcher.key ∈ acc.queue] _
      (network.watchers.getOr number [])
      agenda
      watcher
      watching
      (acc other member =>
        match other.wake with
          | WhenNarrowed => Aoc.Common.Proofs.Agenda.addKeepsQueued acc other variable watcher.key member
          | WhenSettled => Aoc.Common.Proofs.Agenda.addIfKeepsQueued acc other variable watcher.key _ member)
      (acc => rewrite narrowing then match acc with | { queue, changed } => Set.containsInsert watcher.key queue)

--| Waking for the variables a run narrowed queues every watcher of one of them that wakes on any
--| narrowing.
theorem Network.wokenQueues ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d)
    (store: Store v d) (narrowed: List v) (agenda: Propagation.Agenda v) (variable: v)
    (number: Nat) (watcher: Propagation.Watcher)
    (listed: variable ∈ narrowed)
    (numbered: store.numbering.number variable = Some number)
    (watching: watcher ∈ network.watchers.getOr number [])
    (narrowing: watcher.wake = WhenNarrowed):
    watcher.key ∈ (narrowed.foldLeft agenda (network.wake store)).queue :=
  List.foldLeftHits
    [q := (acc: Propagation.Agenda v) => watcher.key ∈ acc.queue] _
    narrowed
    agenda
    variable
    listed
    (acc other member => Aoc.Common.Proofs.Network.wakeKeepsQueued network store watcher.key acc other member)
    (acc => Network.wakeQueues network store acc variable number watcher numbered watching narrowing)

-- Arc consistency where propagation ends

--| Every `full` link of the network whose propagator isn't queued is arc consistent in the store.
def Network.Quiet [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d)
    (agenda: Propagation.Agenda v) (store: Store v d):
    Prop :=
  ∀ (key: Nat) (entry: Propagation.Entry v d) (first second: v) (related: d → d → Bool) => network.propagators.get key
    = Some entry
    → entry.propagator = Propagator.full first second related
    → first ∈ entry.scope
    → second ∈ entry.scope
    → key ∉ agenda.queue
    → store.ArcConsistent first second related

theorem Store.candidatesSame ∀ [auto ordV: Ord v] [auto ordD: Ord d] (a b: Store v d) (x: v)
    (same: a.cell x = b.cell x):
    a.candidates x = b.candidates x :=
  rewrite same

--| A variable with candidates after a run, in the scope of a propagator that wakes on any narrowing
--| and wasn't queued by the run's changes, wasn't narrowed by it: else waking would have queued
--| that propagator.
theorem ConstraintProblem.quietOut ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (numbering: Numbering v) (rest: Propagation.Agenda v) (next: Store v d) (narrowed: List v) (key: Nat)
    (entry: Propagation.Entry v d) (x: v) (candidates: Set d)
    (index: next.numbering = numbering)
    (found: (problem.network numbering).propagators.get key = Some entry)
    (wakes: entry.propagator.wake = WhenNarrowed)
    (inScope: x ∈ entry.scope)
    (notQueued: key ∉ (narrowed.foldLeft rest ((problem.network numbering).wake next)).queue)
    (present: next.candidates x = Some candidates):
    x ∉ narrowed :=
  match numbered: numbering.number x with
    | None =>
      let absent := Store.cellUnnumbered next x (rewrite index then numbered)
      Void.impossible (Option.noneNotSome candidates (rewrite absent at present then present))
    | Some number => listed =>
      notQueued
        (Network.wokenQueues
          (problem.network numbering)
          next
          narrowed
          rest
          x
          number
          (watcherOf key entry)
          listed
          (rewrite index then numbered)
          (problem.networkWatches numbering key entry x number found inScope numbered)
          wakes)

--| A step of propagation keeps every `full` link not queued arc consistent: one whose variables the
--| run didn't narrow keeps its candidates, and was consistent before, or is the one that ran and
--| narrowed nothing of its own (`Propagator.fullQuiet`); one whose variables it narrowed is queued.
theorem ConstraintProblem.quietStep ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (numbering: Numbering v) (agenda: Propagation.Agenda v) (store next: Store v d) (key: Nat) (queue: Set Nat)
    (entry: Propagation.Entry v d) (narrowed: List v)
    (index: store.numbering = numbering)
    (popped: agenda.queue.popMin = Some (key, queue))
    (found: (problem.network numbering).propagators.get key = Some entry)
    (applied: store.applyAllKeeping (entry.propagator.run store (agenda.changed.getOr key Set.empty))
      = (next, Ok narrowed))
    (quiet: Network.Quiet (problem.network numbering) agenda store):
    Network.Quiet
      (problem.network numbering)
      (narrowed.foldLeft { queue, changed = agenda.changed.remove key } ((problem.network numbering).wake next))
      next :=
  let network := problem.network numbering
  let rest: Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
  let told := agenda.changed.getOr key Set.empty
  let indexed := Store.applyAllKeepingIndex store (entry.propagator.run store told) []
  let nextIndex: next.numbering = numbering := rewrite applied, index at indexed then indexed
  other otherEntry first second related otherFound isFull firstIn secondIn notQueued firsts seconds cf cs =>
    let wakes: otherEntry.propagator.wake = WhenNarrowed := rewrite isFull
    let firstOut :=
      problem.quietOut numbering rest next narrowed other otherEntry first firsts nextIndex otherFound wakes firstIn
          notQueued cf
    let secondOut :=
      problem.quietOut numbering rest next narrowed other otherEntry second seconds nextIndex otherFound wakes secondIn
          notQueued cs
    let (_, firstCell) :=
      Store.applyAllKeepingCellOther store next (entry.propagator.run store told) [] narrowed first applied firstOut
    let (_, secondCell) :=
      Store.applyAllKeepingCellOther store next (entry.propagator.run store told) [] narrowed second applied secondOut
    let firstBefore: store.candidates first = Some firsts :=
      Eq.trans (Store.candidatesSame next store first firstCell).flipped cf
    let secondBefore: store.candidates second = Some seconds :=
      Eq.trans (Store.candidatesSame next store second secondCell).flipped cs
    let before: store.ArcConsistent first second related :=
      if same: other = key then
        let sameEntry: otherEntry = entry :=
          Option.someInjective (Eq.trans otherFound.flipped (rewrite same then found))
        let ran: store.applyAllKeeping ((Propagator.full first second related).run store told) = (next, Ok narrowed) :=
          rewrite <- isFull, sameEntry then applied
        Propagator.fullQuiet first second related store next told narrowed ran firstOut secondOut
      else
        let notRest: other ∉ rest.queue := queued =>
          notQueued (Aoc.Common.Proofs.Network.wokenKeepsQueued network next other narrowed rest queued)
        let notBefore: other ∉ agenda.queue := queued =>
          notRest (Set.memPopMinRest agenda.queue queue key other popped queued same)
        quiet other otherEntry first second related otherFound isFull firstIn secondIn notBefore
    before firsts seconds firstBefore secondBefore

-- What `deduce` ends in

--| What the store `deduce` ends in says about the problem: propagation's local reasoning, as
--| opposed to what every solution has (`ConstraintProblem.deduceForced`).
type Propagated (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (known: Assignment v
    d) (final: Store v d): Prop = {
  --| What `deduce` answers is what this store settles.
  settles: final.settled problem.variables.toList = known,
  --| Each variable's candidates are some of those it started with.
  shrinks: final.Shrinks problem.store,
  --| A family of candidates every propagator spares stays within the store.
  keepsSpared: ∀ (family: v → Set d) => problem.Spares family → problem.store.Contains family → final.Contains family,
  --| Every `full` link between variables of its constraint is arc consistent.
  linksConsistent: ∀ (c: Constraint v d) (first second: v) (related: d → d → Bool) => c ∈ problem.constraints
    → Propagator.full first second related ∈ c.propagators
    → first ∈ c.scope
    → second ∈ c.scope
    → final.ArcConsistent first second related
}

--| Where `deduce` answers, it read the answer off a store that shrinks the starting one, keeps every
--| family of candidates the propagators spare, and leaves every `full` link arc consistent. Each by
--| `Network.propagateHolds`; for the links, the invariant is `Network.Quiet` (every `full` link not
--| queued is consistent), which `everything` starts with vacuously and `ConstraintProblem.quietStep`
--| keeps, and an empty agenda queues nothing.
theorem ConstraintProblem.deducePropagated ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (known: Assignment v d)
    (deduced: problem.deduce = Deduced known):
    ∃ (final: Store v d) => Propagated v d problem known final :=
  let store := problem.store
  let numbering := store.numbering
  let network := problem.network numbering
  let wf := ConstraintProblem.storeWellFormed problem
  match r: network.propagate network.everything store with
    | Ok final =>
      let settles: final.settled problem.variables.toList = known := deducedInjective deduced
      let (_, _, shrinks) :=
        Network.propagateHolds network
          (_ s => s.Shrinks store)
          (agenda s key queue popped found holds => holds)
          (agenda s next key queue entry narrowed wfS popped found applied holds =>
            let ran := Store.applyAllKeepingShrinks s (entry.propagator.run s (agenda.changed.getOr key Set.empty)) []
            Store.shrinksTrans next s store (rewrite applied at ran then ran) holds)
          network.everything
          store
          final
          wf
          (Store.shrinksRefl store)
          r
      let keepsSpared := (family: v → Set d) (spares: problem.Spares family) (within: store.Contains family) =>
        let (_, _, contains) :=
          Network.propagateHolds network
            (_ s => s.Contains family)
            (agenda s key queue popped found holds => holds)
            (agenda s next key queue entry narrowed wfS popped found applied holds =>
              let (c, inConstraints, inPropagators, _) := problem.networkEntry numbering key entry found
              let told := agenda.changed.getOr key Set.empty
              let kept :=
                Store.applyAllKeepingContains s (entry.propagator.run s told) [] family holds (pruning member =>
                  spares c entry.propagator inConstraints inPropagators s told pruning holds member)
              rewrite applied at kept then kept)
            network.everything
            store
            final
            wf
            within
            r
        contains
      let quietStart: Network.Quiet network network.everything store :=
        key entry first second related found isFull firstIn secondIn notQueued =>
          Void.impossible
            (notQueued
              (Aoc.Common.Proofs.Network.everythingQueues network key entry found
                (List.notEmptyOfMem entry.scope first firstIn)))
      let (left, emptied, quietEnd) :=
        Network.propagateHolds network
          (agenda s => s.numbering = numbering ∧ Network.Quiet network agenda s)
          (agenda s key queue popped found (index, quiet) =>
            (
              index,
              other otherEntry first second related otherFound isFull firstIn secondIn notQueued =>
                let apart: other ≠ key := same =>
                  Option.someNotNone _ (Eq.trans otherFound.flipped (rewrite same then found))
                quiet other otherEntry first second related otherFound isFull firstIn secondIn (queued =>
                  notQueued (Set.memPopMinRest agenda.queue queue key other popped queued apart))
            ))
          (agenda s next key queue entry narrowed wfS popped found applied (index, quiet) =>
            let indexed := Store.applyAllKeepingIndex s (entry.propagator.run s (agenda.changed.getOr key Set.empty)) []
            (
              Eq.trans (rewrite applied at indexed then indexed) index,
              problem.quietStep numbering agenda s next key queue entry narrowed index popped found applied quiet
            ))
          network.everything
          store
          final
          wf
          (byComputing, quietStart)
          r
      let linksConsistent :=
        (c: Constraint v d) (first second: v) (related: d → d → Bool) (inConstraints: c ∈ problem.constraints)
            (isFull: Propagator.full first second related ∈ c.propagators) (firstIn: first ∈ c.scope)
            (secondIn: second ∈ c.scope) =>
          let (key, entry, found, isP, _, scoped) :=
            problem.propagatorQueued numbering c inConstraints _ isFull first firstIn
          let notLeft: key ∉ left.queue := queued =>
            let (_, least) := Set.minOfContains left.queue key queued
            Option.noneNotSome _ (Eq.trans (Set.popMinNone left.queue emptied).flipped least)
          quietEnd.right key entry first second related found isP
            (rewrite scoped then firstIn)
            (rewrite scoped then secondIn)
            notLeft
      (final, { settles, shrinks, keepsSpared, linksConsistent })
