--| Settled variables, those with one candidate left: what `value` and `settled` read, how keeping one
--| value settles a variable, and that propagation never unsettles one.

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bool, DecEq, Eq, List, Nat, Option, Result, Set, Void)

theorem Store.settledValue ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v)
    (wf: Store.WellFormed v d store) (settled: store.Settled x):
    ∃ (value: d) => store.value x = Some value :=
  let counted: store.count x = Some 1 := settled
  let (cs, found, one) := candidatesOfCount store x 1 wf counted
  match c: cs.toList with
    | [least, ..rest] =>
      let minIs: cs.min = Some least := rewrite Set.minToList cs, c
      (least, rewrite counted, found, minIs)
    | [] =>
      let empty: cs.size = 0 := rewrite Set.sizeToList cs, c
      Void.impossible (arithmetic [empty, one])

theorem Store.valueSettled ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (value: d)
    (found: store.value x = Some value):
    store.Settled x :=
  let decided := store.count x == Some 1
  match e: decided with | True => DecEq.sound e

--| `narrowTo` keeping at most one value, and so exactly one, settles the variable.
theorem narrowSettles ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v) (kept: Set d)
    (atMost: kept.size ≤ 1)
    (narrowed: Store.apply.narrowTo store variable kept = Some next):
    next.Settled variable :=
  match e: kept.isEmpty with
    | False =>
      let (held, inKept) := Set.memOfNotEmpty kept e
      let one: kept.size = 1 := arithmetic [atMost, Set.sizePositive kept held inKept]
      match c: store.count variable with
        | Some before =>
          match s: Nat.equal kept.size before with
            | True =>
              let same: next = store := (Option.someInjective narrowed).flipped
              rewrite same, c then Eq.cong Some (Eq.trans (Nat.equalSound _ _ s).flipped one)
            | False =>
              rewrite <- Option.someInjective narrowed then
                Eq.trans (countWithin store _ variable kept byComputing) (Eq.cong Some one)
        | None =>
          rewrite <- Option.someInjective narrowed then
            Eq.trans (countWithin store _ variable kept byComputing) (Eq.cong Some one)

--| Keeping a single value of one of the store's variables settles it.
theorem keepSettles ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (x: v) (value: d)
    (member: x ∈ store.variables)
    (applied: store.apply (Keep x (Set.singleton value)) = Some next):
    next.Settled x :=
  let kept := (Set.singleton value).filter (store.allows x)
  let single: (Set.singleton value).size = 1 := byComputing
  let atMost := Set.sizeSubset (Set.singleton value) kept (key held =>
    ((Set.containsFilterIff (Set.singleton value) key (store.allows x)).forward held).left)
  match m: x ∈ store.variables with | True => narrowSettles store next x kept (arithmetic [atMost, single]) applied

--| After a run of prunings that keeps one value of a variable, the variable is settled: the
--| pruning settles it, and the rest keep it so.
theorem applyAllFromKeep ∀ [auto ordV: Ord v] [auto ordD: Ord d] (prunings: List (Pruning v d))
    (current next: Store v d) (narrowed after: List v) (x: v) (value: d)
    (wf: Store.WellFormed v d current) (counted: current.Counted)
    (member: x ∈ current.variables)
    (listed: Keep x (Set.singleton value) ∈ prunings)
    (done: prunings.foldLeft (Ok (current, narrowed)) applyStep = Ok (next, after)):
    next.Settled x :=
  match prunings with
    | [p, ..rest] =>
      match applied: current.apply p with
        | None => Void.impossible (Result.errNotOk (Eq.trans (applyStepErr rest p.variable).flipped done))
        | Some stepped =>
          let wfStepped := Store.applyWellFormed current stepped p wf applied
          let (countedStepped, _, _) := Store.applyCounted current stepped p wf counted applied
          let (_, _, restKeeps) := applyAllFromCounted rest stepped next _ after wfStepped countedStepped done
          match listed with
            | Inl isKeep => restKeeps x (keepSettles current stepped x value member (rewrite <- isKeep then applied))
            | Inr later =>
              applyAllFromKeep rest stepped next _ after x value wfStepped countedStepped
                (rewrite Store.applyVariables current stepped p applied then member)
                later
                done

theorem Store.applyAllKeep ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v) (x: v) (value: d)
    (wf: Store.WellFormed v d store) (counted: store.Counted)
    (member: x ∈ store.variables)
    (listed: Keep x (Set.singleton value) ∈ prunings)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    next.Settled x :=
  applyAllFromKeep prunings store next [] narrowed x value wf counted member listed applied

theorem countMapSumBy ∀ (xs: List a) (f: a → b) (p: b → Bool):
    (xs.map f).count p = xs.sumBy (x => Bool.toNat (p (f x))) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Eq.trans
        (List.countCons (rest.map f) (f x) p)
        (rewrite countMapSumBy rest f p, List.sumByCons rest x (Bool.toNat ∘ p ∘ f))

theorem foldStepSumBy ∀ (xs: List a) (f: a → b) (step: Nat → b → Nat) (g: a → Nat)
    (adds: ∀ (x ∈ xs) => ∀ (acc: Nat) => step acc (f x) = acc + g x) (acc: Nat):
    (xs.map f).foldLeft acc step = acc + xs.sumBy g :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      rewrite adds x (Inl byComputing) acc,
          foldStepSumBy rest f step g (y member => adds y (Inr member)) (acc + g x),
          List.sumByCons rest x g then
        arithmetic

--| The problem's starting store counts right: nothing is narrowed yet.
theorem Problem.storeCounted ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d): problem.store.Counted :=
  let store := problem.store
  Both
    (Eq.trans
      (countMapSumBy store.variables.toList problem.values _)
      (sumByAgree store.variables.toList _ (unboundedOf store) (x _ =>
        match vx: problem.values x with
          | Among all => byComputing
          | Unrestricted => byComputing)))
    (foldStepSumBy store.variables.toList problem.values _
      (sizeOf store)
      (x _ acc =>
        match vx: problem.values x with
          | Among all => byComputing
          | Unrestricted => byComputing)
      0)

--| Propagation never unsettles a variable: every step it keeps narrows, and keeps settled
--| variables settled (`Store.applyAllCounted`). By induction along `propagate`, as
--| `Network.propagateFrom`.
theorem Network.propagateSettled ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store final: Store v d)
    (ran: network.propagate agenda store = Ok final)
    (wf: Store.WellFormed v d store) (counted: store.Counted):
    store.KeepsSettled final ∧ Store.WellFormed v d final
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None =>
      let same: store = final :=
        Result.okInjective
          (Eq.trans (Aoc.Common.Propagation.Network.propagate.eq.none network agenda store popped).flipped ran)
      rewrite <- same then Both (x settled => settled) wf
    | Some (key, queue) =>
      let rest: Aoc.Common.Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match isEntry: network.propagators.get key with
        | None =>
          Network.propagateSettled network rest store final
            (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.none network agenda store key queue popped
                    isEntry then
              ran)
            wf
            counted
            [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
        | Some entry =>
          match applied: store.applyAll
            (entry.propagator.narrow store ((agenda.changed.get key).getOrElse Set.empty)) with
            | Err variable =>
              Void.impossible
                (Result.errNotOk
                  (Eq.trans
                    (Aoc.Common.Propagation.Network.propagate.eq.alt2.some.err network agenda store key queue popped
                        entry isEntry variable applied).flipped
                    ran))
            | Ok (next, narrowed) =>
              let (wfNext, _) := applyAllShape store next _ narrowed wf applied
              let (countedNext, _, keepsNext) := Store.applyAllCounted store next _ narrowed wf counted applied
              let woken := narrowed.foldLeft rest (network.wake next)
              if fewer: next.unbounded < store.unbounded then
                let (onward, wfFinal) :=
                  Network.propagateSettled network woken next final
                    (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifTrue network agenda store
                            key queue popped entry isEntry next narrowed applied fewer then
                      ran)
                    wfNext
                    countedNext
                Both (x settled => onward x (keepsNext x settled)) wfFinal
              else if equal: next.unbounded = store.unbounded then
                if smaller: next.size < store.size then
                  let (onward, wfFinal) :=
                    Network.propagateSettled network woken next final
                      (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifTrue
                              network agenda store key queue popped entry isEntry next narrowed applied fewer equal
                              smaller then
                        ran)
                      wfNext
                      countedNext
                  Both (x settled => onward x (keepsNext x settled)) wfFinal
                else
                  Network.propagateSettled network rest store final
                    (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifFalse
                            network agenda store key queue popped entry isEntry next narrowed applied fewer equal
                            smaller then
                      ran)
                    wf
                    counted
                    [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
              else
                Network.propagateSettled network rest store final
                  (rewrite <- Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifFalse network agenda
                          store key queue popped entry isEntry next narrowed applied fewer equal then
                    ran)
                  wf
                  counted
                  [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
