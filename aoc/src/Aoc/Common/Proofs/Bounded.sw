--| Search over a problem whose every variable has finite candidates finishes: it never answers
--| `Unbounded`, so whatever `solutions` or `solutionsUpTo` find is `Complete`, and the solver's
--| completeness theorems apply.

namespace Aoc.Common.Proofs.Bounded
import Aoc.Common (..)
import Aoc.Common (Propagation)
import Aoc.Common.Proofs (..)
import Aoc.Common.Proofs.Consistency (..)
import Std (Bool, Eq, Iff, List, Nat, Option, Result, Set, Void)

--| Every variable of the store has finite candidates.
def Store.Bounded [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d): Prop :=
  ∀ (x: v) => store.Has x → ∃ (candidates: Set d) => store.cell x = Within candidates

theorem openNotWithin ∀ [auto ordD: Ord d] [candidates: Set d] (same: (Open: Cell d) = Within candidates): Void := cases

--| A store that shrinks a bounded one is bounded: a cell with candidates keeps some, and one that
--| isn't the store's stays so.
theorem Store.boundedShrinks ∀ [auto ordV: Ord v] [auto ordD: Ord d] (next store: Store v d)
    (shrinks: next.Shrinks store) (bounded: store.Bounded):
    next.Bounded :=
  x has =>
    match c: store.cell x with
      | Within before =>
        let (after, cellAfter, _) := shrinks.left x before c
        (after, cellAfter)
      | Absent =>
        let absent := shrinks.right x c
        Void.impossible (Bool.falseNotTrue (rewrite absent at has then has))
      | Open =>
        let (candidates, within) := bounded x (rewrite c)
        Void.impossible (openNotWithin (Eq.trans c.flipped within))

--| Propagation keeps a store bounded: it only shrinks it.
theorem Network.propagateBounded ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d)
    (agenda: Propagation.Agenda v) (store final: Store v d)
    (ran: network.propagate agenda store = Ok final)
    (wf: Store.WellFormed v d store) (bounded: store.Bounded):
    final.Bounded :=
  let (_, _, shrinks) :=
    Aoc.Common.Proofs.Consistency.Network.propagateHolds network
      (_ s => s.Shrinks store)
      (agenda s key queue popped found holds => holds)
      (agenda s next key queue entry narrowed wfS popped found applied holds =>
        let ran := Store.applyAllKeepingShrinks s (entry.propagator.run s (agenda.changed.getOr key Set.empty)) []
        Store.shrinksTrans next s store (rewrite applied at ran then ran) holds)
      agenda
      store
      final
      wf
      (Store.shrinksRefl store)
      ran
  Store.boundedShrinks final store shrinks bounded

--| A pruning keeps a store bounded.
theorem Store.applyBounded ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (applied: store.apply p = Some next) (bounded: store.Bounded):
    next.Bounded :=
  Store.boundedShrinks next store
    (rewrite <- Store.applyStep store next p applied then Store.stepShrinks store p)
    bounded

--| At a leaf of a bounded store, no pending variable of the store is left without finite candidates.
theorem atLeafBounded ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d) (store: Store v d)
    (pending: Set v) (bounded: store.Bounded) (has: ∀ (x: v) => x ∈ pending → store.Has x) (x: v)
    (found: x ∈ (problem.atLeaf store pending).snd):
    Void :=
  match e: (pending.filter (variable => store.count variable == None)).isEmpty with
    | False =>
      let (inPending, none) :=
        (Set.containsFilterIff pending x (variable => store.count variable == None)).forward found
      let (candidates, within) := bounded x (has x inPending)
      Bool.falseNotTrue (rewrite within at none then none)

--| Search from a bounded store, branching only on variables of the store, leaves no variable
--| without finite candidates. By induction on the pending variables, as `searchCopy` recurs:
--| propagation and each branch's pruning only shrink the store (`Network.propagateBounded`,
--| `Store.applyBounded`), and at a leaf every pending variable has candidates (`atLeafBounded`).
theorem searchBounded ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Propagation.Network v d) (limit: Option Nat) (order: Branching v) (pending: Set v)
    (agenda: Propagation.Agenda v) (store: Store v d)
    (wf: Store.WellFormed v d store)
    (bounded: store.Bounded) (has: ∀ (x: v) => x ∈ pending → store.Has x) (x: v)
    (found: x ∈ (problem.searchCopy network limit order pending agenda store).snd):
    Void
    decreasing pending.size
:=
  match zero: limit == Some 0 with
    | True =>
      Bool.falseNotTrue
        (rewrite Aoc.Common.ConstraintProblem.searchCopy.eq.ifTrue problem network limit order pending agenda store
                zero at found then
          found)
    | False =>
      match ran: network.propagate agenda store with
        | Err error =>
          Bool.falseNotTrue
            (rewrite Aoc.Common.ConstraintProblem.searchCopy.eq.ifFalse.err problem network limit order pending agenda
                    store zero error ran at found then
              found)
        | Ok narrowed =>
          let (_, wfNarrowed, hasNarrowed, _) :=
            Aoc.Common.Proofs.Network.propagateTrace network agenda store narrowed ran wf
          let boundedNarrowed := Network.propagateBounded network agenda store narrowed ran wf bounded
          let pendingNarrowed := (y: v) (inPending: y ∈ pending) => (hasNarrowed y).backward (has y inPending)
          match picked: narrowed.pick pending order with
            | None =>
              atLeafBounded problem narrowed pending boundedNarrowed pendingNarrowed x
                (rewrite Aoc.Common.ConstraintProblem.searchCopy.eq.ifFalse.ok.none problem network limit order pending
                        agenda store zero narrowed ran picked at found then
                  found)
            | Some (chosen, later, candidates) =>
              let (present, _, _) := pickSome narrowed pending order chosen later candidates picked
              let noneLeft := (acc: (List (Assignment v d), Set v)) => ∀ (y: v) => y ∈ acc.snd → Void
              List.foldLeftKeepsMem
                [q := noneLeft]
                (searchStep problem network limit later pending narrowed chosen)
                candidates.toList
                ([], Set.empty)
                ((sofar, unbounded) value _ before =>
                  match applied: narrowed.apply (Keep chosen (Set.singleton value)) with
                    | None => before
                    | Some child =>
                      let wfChild := Store.applyWellFormed narrowed child _ wfNarrowed applied
                      let boundedChild := Store.applyBounded narrowed child _ applied boundedNarrowed
                      let stepped := Store.applyStep narrowed child (Keep chosen (Set.singleton value)) applied
                      let hasChild := (y: v) (inRest: y ∈ pending.remove chosen) =>
                        let one := Store.stepHas narrowed (Keep chosen (Set.singleton value)) y
                        let oneChild: child.Has y ↔ narrowed.Has y := rewrite stepped at one then one
                        oneChild.backward (pendingNarrowed y (Set.containsOfRemove pending chosen y inRest))
                      (y inBoth =>
                        match (Set.memUnion unbounded _ y).forward inBoth with
                          | Inl earlier => before y earlier
                          | Inr deeper =>
                            searchBounded problem network _ later
                              (pending.remove chosen) _
                              child
                              wfChild
                              boundedChild
                              hasChild
                              y
                              deeper
                              [decreasing := Set.removeSmaller pending chosen present]))
                (y inEmpty => Bool.falseNotTrue inEmpty)
                x
                (rewrite searchBranches problem network limit order pending agenda store narrowed chosen later
                        candidates zero ran picked present at found then
                  found)

--| A problem that gives every variable finite candidates is bounded from the start.
theorem ConstraintProblem.storeBounded ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (finite: ∀ (x: v) => x ∈ problem.variables → ∃ (candidates: Set d) => problem.values x = Among candidates):
    problem.store.Bounded :=
  x has =>
    let member := (problem.storeHas x).forward has
    let (candidates, among) := finite x member
    (candidates, rewrite problem.storeCellMember x member, among)

--| Search over a problem that gives every variable finite candidates never answers `Unbounded`,
--| whatever the limit and the branching order.
theorem ConstraintProblem.searchFromBounded ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (limit: Option Nat) (order: Branching v) (variables: Set v) (found: List (Assignment v d))
    (finite: ∀ (x: v) => x ∈ problem.variables → ∃ (candidates: Set d) => problem.values x = Among candidates):
    problem.searchFrom limit (branchOn := order) ≠ Unbounded variables found :=
  rewrite Aoc.Common.Proofs.Trail.ConstraintProblem.searchFromIsCopy problem limit order then
    match r: problem.searchCopy
      (problem.network problem.store.numbering)
      limit
      order
      problem.variables
      (problem.network problem.store.numbering).everything
      problem.store with
      | (result, unbounded) =>
        match e: unbounded.isEmpty with
          | True => same => unboundedNotComplete same.flipped
          | False =>
            let (x, member) := Set.memOfNotEmpty unbounded e
            unbounded =>
              searchBounded problem
                (problem.network problem.store.numbering)
                limit
                order
                problem.variables
                (problem.network problem.store.numbering).everything
                problem.store
                (ConstraintProblem.storeWellFormed problem)
                (problem.storeBounded finite)
                (y member => (problem.storeHas y).backward member)
                x
                (rewrite r then member)
