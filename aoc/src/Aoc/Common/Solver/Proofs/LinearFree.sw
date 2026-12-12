--| `Constraint.linearSystem`'s propagator leaves a variable it didn't settle free in the equations:
--| the completeness half of 2026 day 7, ported to the array store (pin P9 of
--| docs/reviews/SW-6614-array-solver-statements.md; the old solver's is
--| `Aoc.Common.Proofs.LinearFree`).

namespace Aoc.Common.Solver.Proofs
import Aoc.Common (Linear, LinearEquation, Pruning)
import Aoc.Common.Proofs (Balanced, NonzeroTerms, valueOr)
import Aoc.Common.Proofs.Linear (givenSolveFree)
import Aoc.Common.Solver (..)
import Std (Bool, DecEq, Eq, Field, List, Map, Option, Result, Set, VectorSpace, Void)

--| Keeping no candidate of a cell leaves it none.
theorem keepNoneEmpty ∀ [auto ordV: Ord v] [auto ordD: Ord d] (y: v) (cell: Cell d) (kept: Set d)
    (keeping: (Keep y Set.empty: Pruning v d).keeps cell = Some kept):
    kept.isEmpty = True :=
  match e: kept.isEmpty with
    | True => e
    | False =>
      let (w, held) := Set.memOfNotEmpty kept e
      let (_, keepsW) := (Pruning.keepsIff (Keep y Set.empty) cell kept w keeping).forward held
      let absent: (Set.empty: Set d).contains w = False := byComputing
      Void.impossible (Bool.falseNotTrue (Eq.trans absent.flipped keepsW))

--| Keeping no candidate of a variable of the store empties it, and writes nothing.
theorem Store.stepKeepNone ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (y: v) (has: store.Has y):
    (store.step (Keep y Set.empty)).snd = Emptied :=
  let p: Pruning v d := Keep y Set.empty
  match Store.stepShape store p with
    | Inl (_, _, why) =>
      match why with
        | Inl unnumbered => Void.impossible (Store.cellOfHas store y has (Store.cellUnnumbered store y unnumbered))
        | Inr (number, n, Inl none) =>
          let cellIs := Store.cellOf store y number n
          match c: store.cells.getOr number Absent with
            | Absent => Void.impossible (Store.cellOfHas store y has (Eq.trans cellIs c))
        | Inr (number, n, Inr (kept, before, k, e, old, sameSize)) =>
          Void.impossible (Bool.falseNotTrue (Eq.trans e.flipped (keepNoneEmpty y _ kept k)))
    | Inr (Inl (emptied, _)) => emptied
    | Inr (Inr (_, number, kept, _, k, e, _)) =>
      Void.impossible (Bool.falseNotTrue (Eq.trans e.flipped (keepNoneEmpty y _ kept k)))

--| The prunings `[Keep y ∅]` fail, naming `y`, when `y` is one of the store's.
theorem Store.applyAllKeepNone ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (y: v) (has: store.Has y):
    store.applyAll [Keep y Set.empty] = Err y :=
  let emptied := Store.stepKeepNone store y has
  match s: store.step (Keep y Set.empty) with | (next, Emptied) => byComputing

--| When the system's propagator ran and its result left a variable of its scope unsettled, the
--| equations leave that variable free. It wasn't settled before the run, since runs keep settled
--| variables settled, so it wasn't put in; and elimination didn't solve it, or the run would have
--| settled it. And the run didn't fail, so elimination found a solution.
theorem Constraint.linearSystemFree ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d))
    (nonzero: ∀ (e ∈ equations) => NonzeroTerms e) (p: Propagator v d)
    (inPropagators: p ∈ (Constraint.linearSystem equations).propagators)
    (s: Store v d) (changed: Set v) (next: Store v d) (narrowed: List v)
    (applied: s.applyAll (p.run s changed) = Ok (next, narrowed))
    (wf: Store.WellFormed v d s)
    (declared: ∀ (y ∈ (Constraint.linearSystem equations).scope) => s.Has y) (x: v)
    (inScope: x ∈ (Constraint.linearSystem equations).scope)
    (unsettled: ¬next.Settled x) (wanted: d):
    ∃ (a: Map v d) => (∀ (e ∈ equations) => Balanced a e) ∧ valueOr a x = wanted :=
  let (_, keeps) := Store.applyAllCounted s next _ narrowed wf applied
  match inPropagators with
    | Inl same =>
      rewrite <- same at applied then
        let known := s.settled (Constraint.linearSystem equations).scope
        match sv: Aoc.Common.Linear.solve (equations.map (.given known)) with
          | Some values =>
            let unknown: known.get x = None := match g: known.get x with
              | None => byComputing
              | Some w =>
                let (_, reads) := settledGet s (Constraint.linearSystem equations).scope x w g
                Void.impossible (unsettled (keeps x (Store.valueSettled s x w reads)))
            let missing: values.get x = None := match h: values.get x with
              | None => byComputing
              | Some w =>
                let listed: Keep x (Set.singleton w) ∈ values.toList.map ((variable, value) =>
                  Keep variable (Set.singleton value)) :=
                  List.memMap values.toList (x, w) ((Map.memToList values x w).backward h) ((variable, value) =>
                    Keep variable (Set.singleton value))
                Void.impossible
                  (unsettled (Store.applyAllKeep s next _ narrowed x w (declared x inScope) listed applied))
            givenSolveFree equations nonzero known values sv x unknown missing wanted
          | None =>
            match sc: (Constraint.linearSystem equations).scope with
              | [y, ..rest] =>
                let yIn: s.Has y := declared y (Inl byComputing)
                let failed: s.applyAll [Keep y Set.empty] = Err y := Store.applyAllKeepNone s y yIn
                Void.impossible (Result.errNotOk (Eq.trans failed.flipped applied))
    | Inr nothing => Void.impossible nothing
