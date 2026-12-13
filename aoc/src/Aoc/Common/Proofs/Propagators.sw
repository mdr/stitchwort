--| Every propagator the solver builds is lawful (`Propagator.Lawful`, pin P2 of
--| docs/reviews/SW-6614-array-solver-statements.md) for its constraint's `holds`: whatever store
--| and assignment it is run on, its prunings all succeed and keep the assignment within the
--| store. And every constructor's `holds` needs its scope (`Constraint.NeedsScope`).

namespace Aoc.Common.Proofs
import Aoc.Common.Proofs.Linear (solveForced, solveNone)
import Aoc.Common (..)
import Std (Bag, Bool, DecEq, Eq, Field, List, Map, Option, Set, VectorSpace, Void)

--| A propagator whose every pruning permits `a`, whenever `a` is within the store and satisfies
--| `holds`, is lawful.
theorem lawfulOfPermits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (p: Propagator v d) (holds: Assignment v d → Bool)
    (permits: ∀ (store: Store v d) (changed: Set v) (a: Assignment v d) => Store.WellFormed v d store
      → store.Admits a
      → holds a
      → ∀ ((q: Pruning v d) ∈ p.run store changed) => q.Permits store a):
    p.Lawful holds :=
  store changed a wf within held =>
    Store.applyAllAdmits store (p.run store changed) a within (permits store changed a wf within held)

--| `lawfulOfPermits` on the stores over `variables`.
theorem lawfulOverOfPermits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (p: Propagator v d) (variables: Set v)
    (holds: Assignment v d → Bool)
    (permits: ∀ (store: Store v d) (changed: Set v) (a: Assignment v d) => Store.WellFormed v d store
      → (∀ (x: v) => store.Has x ↔ x ∈ variables)
      → store.Admits a
      → holds a
      → ∀ ((q: Pruning v d) ∈ p.run store changed) => q.Permits store a):
    p.LawfulOver variables holds :=
  store changed a wf over within held =>
    Store.applyAllAdmits store (p.run store changed) a within (permits store changed a wf over within held)

theorem lawfulOfSame ∀ [auto ordV: Ord v] [auto ordD: Ord d] (p q: Propagator v d) (holds: Assignment v d → Bool)
    (same: q = p) (lawful: q.Lawful holds):
    p.Lawful holds :=
  rewrite <- same then lawful

-- Reading an admitted assignment

--| An assignment within the store has a value only for the store's variables.
theorem Store.hasOfGet ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d) (x: v)
    (value: d) (within: store.Admits a)
    (got: a.get x = Some value):
    store.Has x :=
  match m: store.has x with
    | True => m
    | False =>
      Void.impossible
        (Option.someNotNone value
          (Eq.trans got.flipped (within.right x (held => Bool.falseNotTrue (Eq.trans m.flipped held)))))

--| A settled variable's value is the value of every admitted assignment that gives it one.
theorem Store.valueGet ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d) (x: v)
    (given value: d) (within: store.Admits a)
    (got: a.get x = Some given)
    (settled: store.value x = Some value):
    given = value :=
  Option.someInjective (Eq.trans got.flipped (Store.valueAdmits store a x value within settled))

--| A value an admitted assignment gives a variable with finite candidates is among them.
theorem candidatesOfAllows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v)
    (candidates: Set d) (value: d)
    (found: store.candidates x = Some candidates) (allowed: store.allows x value):
    value ∈ candidates :=
  match c: store.cell x with
    | Within cs =>
      let same: cs = candidates := Option.someInjective found
      rewrite <- same then allowed

-- Links

--| What a `link` holding says of an assignment.
theorem linkHolds ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool)
    (enforcedBy: List (v → v → (d → d → Bool) → Propagator v d))
    (a: Assignment v d) (held: (Constraint.link first second related enforcedBy).holds a):
    ∃ (one other: d) => a.get first = Some one ∧ a.get second = Some other ∧ related one other :=
  match g1: a.get first, g2: a.get second with | Some x, Some y => (x, y, g1, g2, held)

--| A pruning list made of two optional prunings permits `a` if each pruning does.
theorem permitsOfOptions ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d)
    (forward backward: Option (Pruning v d))
    (permitsForward: ∀ (q: Pruning v d) => forward = Some q → q.Permits store a)
    (permitsBackward: ∀ (q: Pruning v d) => backward = Some q → q.Permits store a) (q: Pruning v d)
    (member: q ∈ [..forward.toList, ..backward.toList]):
    q.Permits store a :=
  match List.memAppend q forward.toList backward.toList member with
    | Inl inForward => permitsForward q ((Option.memToList forward q).forward inForward)
    | Inr inBackward => permitsBackward q ((Option.memToList backward q).forward inBackward)

--| `forward` is lawful for a `link`'s `holds`, whatever propagators the link names. Each pruning
--| keeps the value `holds` gives the other variable: a settled variable's value is the
--| assignment's (`Store.valueGet`), and `related` holds of the assignment's two values.
theorem Propagator.forwardLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v)
    (related: d → d → Bool) (enforcedBy: List (v → v → (d → d → Bool) → Propagator v d)):
    (Propagator.forward first second related).Lawful (Constraint.link first second related enforcedBy).holds :=
  lawfulOfPermits _ _ (store changed a wf within held =>
    let (x, y, gx, gy, r) := linkHolds first second related enforcedBy a held
    permitsOfOptions store a _ _
      (q found =>
        match fv: store.value first with
          | Some one =>
            let same: KeepWhere second (related one) = q := Option.someInjective found
            rewrite <- same then
              (m value got =>
                let sameValue: y = value := Option.someInjective (Eq.trans gy.flipped got)
                let sameOne: x = one := Store.valueGet store a first x one within gx fv
                rewrite <- sameValue, <- sameOne then r))
      (q found =>
        match sv: store.value second with
          | Some other =>
            let same: KeepWhere first (one => related one other) = q := Option.someInjective found
            rewrite <- same then
              (m value got =>
                let sameValue: x = value := Option.someInjective (Eq.trans gx.flipped got)
                let sameOther: y = other := Store.valueGet store a second y other within gy sv
                rewrite <- sameValue, <- sameOther then r)))

--| `full` is lawful for a `link`'s `holds`: the assignment's value for each variable is among its
--| candidates (it is allowed, `candidatesOfAllows`), and is related to the other's value, so the
--| other's candidates have one related to it (`Set.anyOfMem`).
theorem Propagator.fullLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v)
    (related: d → d → Bool) (enforcedBy: List (v → v → (d → d → Bool) → Propagator v d)):
    (Propagator.full first second related).Lawful (Constraint.link first second related enforcedBy).holds :=
  lawfulOfPermits _ _ (store changed a wf within held q member =>
    let (x, y, gx, gy, r) := linkHolds first second related enforcedBy a held
    match cf: store.candidates first, cs: store.candidates second with
      | Some firsts, Some seconds =>
        let (valueX, gotX, allowedX) := within.left first (Store.hasOfGet store a first x within gx)
        let (valueY, gotY, allowedY) := within.left second (Store.hasOfGet store a second y within gy)
        let sameX: valueX = x := Option.someInjective (Eq.trans gotX.flipped gx)
        let sameY: valueY = y := Option.someInjective (Eq.trans gotY.flipped gy)
        let xIn: x ∈ firsts := candidatesOfAllows store first firsts x cf (rewrite <- sameX then allowedX)
        let yIn: y ∈ seconds := candidatesOfAllows store second seconds y cs (rewrite <- sameY then allowedY)
        match member with
          | Inl same =>
            rewrite <- same then
              (m value got =>
                let sameValue: y = value := Option.someInjective (Eq.trans gy.flipped got)
                Set.anyOfMem firsts (one => related one value) x xIn (rewrite <- sameValue then r))
          | Inr (Inl same) =>
            rewrite <- same then
              (m value got =>
                let sameValue: x = value := Option.someInjective (Eq.trans gx.flipped got)
                Set.anyOfMem seconds (other => related value other) y yIn (rewrite <- sameValue then r))
          | Inr (Inr none) => Void.impossible none)

--| `byNeighbours` is lawful for a `link`'s `holds` when related values are each other's neighbours
--| (`near`). As for `forward`, with the neighbour set filtered by `related` keeping the
--| assignment's value, since that is a neighbour and related.
theorem Propagator.byNeighboursLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (neighboursOf: d → Set d)
    (first second: v) (related: d → d → Bool) (enforcedBy: List (v → v → (d → d → Bool) → Propagator v d))
    (near: ∀ (one other: d) => related one other → other ∈ neighboursOf one ∧ one ∈ neighboursOf other):
    (Propagator.byNeighbours neighboursOf first second related).Lawful
      (Constraint.link first second related enforcedBy).holds :=
  lawfulOfPermits _ _ (store changed a wf within held =>
    let (x, y, gx, gy, r) := linkHolds first second related enforcedBy a held
    permitsOfOptions store a _ _
      (q found =>
        match fv: store.value first with
          | Some one =>
            let same: Keep second ((neighboursOf one).filter (related one)) = q := Option.someInjective found
            rewrite <- same then
              (m value got =>
                let sameValue: y = value := Option.someInjective (Eq.trans gy.flipped got)
                let sameOne: x = one := Store.valueGet store a first x one within gx fv
                rewrite <- sameValue, <- sameOne then
                  (Set.containsFilterIff (neighboursOf x) y (related x)).backward (Both (near x y r).left r)))
      (q found =>
        match sv: store.value second with
          | Some other =>
            let same: Keep first ((neighboursOf other).filter (one => related one other)) = q :=
              Option.someInjective found
            rewrite <- same then
              (m value got =>
                let sameValue: x = value := Option.someInjective (Eq.trans gx.flipped got)
                let sameOther: y = other := Store.valueGet store a second y other within gy sv
                rewrite <- sameValue, <- sameOther then
                  (Set.containsFilterIff (neighboursOf y) x (one => related one y)).backward
                    (Both (near x y r).right r))))

-- `is`, `different`, `checkOnly`

theorem Constraint.isLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (variable: v) (value: d) (p: Propagator v d)
    (member: p ∈ (Constraint.is variable value).propagators):
    p.Lawful (Constraint.is variable value).holds :=
  match member with
    | Inl same =>
      lawfulOfSame _ _ _ same
        (lawfulOfPermits _ _ (store changed a wf within held q inPrunings =>
          let gotValue: a.get variable = Some value := DecEq.sound held
          match inPrunings with
            | Inl sameQ =>
              rewrite <- sameQ then
                (m given got =>
                  let sameGiven: value = given := Option.someInjective (Eq.trans gotValue.flipped got)
                  rewrite <- sameGiven then Set.containsInsert value Set.empty)
            | Inr none => Void.impossible none))
    | Inr none => Void.impossible none

--| The propagator of `different` is lawful. Each pruning removes the settled one's value from the
--| other; the assignment's value there is related (different) to the settled one's, which is the
--| assignment's own, so it isn't the value removed.
theorem Constraint.differentLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (p: Propagator v d)
    (member: p ∈ (Constraint.different first second).propagators):
    p.Lawful (Constraint.different first second).holds :=
  match member with
    | Inl singletons =>
      lawfulOfSame _ _ _ singletons
        (lawfulOfPermits _ _ (store changed a wf within held =>
          let (x, y, gx, gy, r) := linkHolds first second (one other => one != other) [] a held
          permitsOfOptions store a _ _
            (q found =>
              match fv: store.value first with
                | Some one =>
                  let same: Remove second (Set.singleton one) = q := Option.someInjective found
                  rewrite <- same then
                    (m value got =>
                      let sameValue: y = value := Option.someInjective (Eq.trans gy.flipped got)
                      let sameOne: x = one := Store.valueGet store a first x one within gx fv
                      Bool.notOfFalse _
                        (Bool.falseOfNotTrue _ (inSingleton =>
                          match (Set.containsInsertIff Set.empty one value).forward inSingleton with
                            | Inl equal =>
                              let clash: x = y := calc x
                                _ = one := sameOne
                                _ = value := equal.flipped
                                _ = y := sameValue.flipped
                              rewrite <- clash at r then
                                Void.impossible (Bool.falseNotTrue (Eq.trans (DecEq.neSelf x).flipped r))
                            | Inr absent => Void.impossible (Bool.falseNotTrue absent)))))
            (q found =>
              match sv: store.value second with
                | Some other =>
                  let same: Remove first (Set.singleton other) = q := Option.someInjective found
                  rewrite <- same then
                    (m value got =>
                      let sameValue: x = value := Option.someInjective (Eq.trans gx.flipped got)
                      let sameOther: y = other := Store.valueGet store a second y other within gy sv
                      Bool.notOfFalse _
                        (Bool.falseOfNotTrue _ (inSingleton =>
                          match (Set.containsInsertIff Set.empty other value).forward inSingleton with
                            | Inl equal =>
                              let clash: x = y := calc x
                                _ = value := sameValue
                                _ = other := equal
                                _ = y := sameOther.flipped
                              rewrite <- clash at r then
                                Void.impossible (Bool.falseNotTrue (Eq.trans (DecEq.neSelf x).flipped r))
                            | Inr absent => Void.impossible (Bool.falseNotTrue absent)))))))
    | Inr none => Void.impossible none

--| `checkOnly` has no propagators to be lawful.
theorem Constraint.checkOnlyLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (c: Constraint v d) (p: Propagator v d)
    (member: p ∈ c.checkOnly.propagators):
    p.Lawful c.checkOnly.holds :=
  Void.impossible member

-- `equation`

--| What `Constraint.equation`'s propagator does for one deduction, as its `narrow` writes it.
def equationPrune [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (deduction: Deduction v d):
    Option (Pruning v d) :=
  let known := deduction.sources.filterMap store.value
  if known.length == deduction.sources.length then Some (Keep deduction.target (deduction.value known).toList.toSet)
  else None

--| The propagator of `equation` is lawful. A deduction whose sources are all settled keeps only
--| the value it gives; the assignment's sources are the settled ones' values (`List.filterMapAgree`
--| with `Store.valueGet`), so the deduction gives the assignment's target there.
theorem Constraint.equationLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (deductions: List (Deduction v d)) (p: Propagator v d)
    (member: p ∈ (Constraint.equation deductions).propagators):
    p.Lawful (Constraint.equation deductions).holds :=
  match member with
    | Inl same =>
      lawfulOfSame _ _ _ same
        (lawfulOfPermits _ _ (store changed a wf within held q inPrunings =>
          let (d, inDeductions, produced) := (List.memFilterMap (equationPrune store) q deductions).forward inPrunings
          let agreed: Constraint.equation.agrees a d = True :=
            (List.allReads deductions (Constraint.equation.agrees a)).forward held d inDeductions
          match ga: a.get d.target with
            | Some t =>
              let lengthA: (d.sources.filterMap a.get).length = d.sources.length := DecEq.sound (Bool.andLeft agreed)
              let valueA: d.value (d.sources.filterMap a.get) = Some t := DecEq.sound (Bool.andRight agreed)
              match lenS: (d.sources.filterMap store.value).length == d.sources.length with
                | True =>
                  let lengthS: (d.sources.filterMap store.value).length = d.sources.length := DecEq.sound lenS
                  let sameKnown: d.sources.filterMap store.value = d.sources.filterMap a.get :=
                    List.filterMapAgree store.value a.get d.sources lengthS lengthA (x u w inSources fu gw =>
                      (Store.valueGet store a x w u within gw fu).flipped)
                  let sameQ: Keep d.target (d.value (d.sources.filterMap store.value)).toList.toSet = q :=
                    Option.someInjective produced
                  rewrite <- sameQ then
                    (m value got =>
                      let sameValue: t = value := Option.someInjective (Eq.trans ga.flipped got)
                      rewrite sameKnown, valueA, sameValue then
                        (Set.containsFromListIff [value] value).backward (Inl byComputing))))
    | Inr none => Void.impossible none

-- `allDifferent`

--| What `allDifferent` holding says: every variable has a value, and no two have the same.
theorem allDifferentHolds ∀ [auto ordV: Ord v] [auto ordD: Ord d] (variables: List v)
    (a: Assignment v d) (held: (Constraint.allDifferent variables).holds a):
    (variables.filterMap a.get).length = variables.length ∧ List.Distinct (variables.filterMap a.get) :=
  (
    DecEq.sound (Bool.andLeft held),
    Set.distinctOfSizeFromList (variables.filterMap a.get) (DecEq.sound (Bool.andRight held))
  )

--| The variables `allDifferent`'s propagator was told changed that are settled, with their values.
def newlySettled [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variables: List v) (changed: Set v):
    Map v d :=
  variables.filter (variable => variable ∈ changed)
    |> .filterMap (variable => (store.value variable).map (value => (variable, value)))
    |> .toMap

--| What `newlySettled` has for a variable is the value the assignment gives it.
theorem newlySettledGet ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d)
    (variables: List v) (changed: Set v) (u: v) (w: d) (within: store.Admits a)
    (has: ∀ (x ∈ variables) => ∃ (given: d) => a.get x = Some given)
    (found: (newlySettled store variables changed).get u = Some w):
    u ∈ variables ∧ a.get u = Some w :=
  let (x, inFiltered, produced) :=
    (List.memFilterMap
      (variable => (store.value variable).map (value => (variable, value)))
      (u, w)
      (variables.filter (variable => variable ∈ changed))).forward
      (Map.getFromListMem _ u w found)
  let inVariables: x ∈ variables := (List.memFilter variables (variable => variable ∈ changed) inFiltered).left
  match sv: store.value x with
    | Some settled =>
      let pair: (x, settled) = (u, w) := Option.someInjective produced
      let sameKey: x = u := Eq.cong Pair.fst pair
      let sameValue: settled = w := Eq.cong Pair.snd pair
      let (given, got) := has x inVariables
      let sameGiven: given = settled := Store.valueGet store a x given settled within got sv
      (rewrite <- sameKey then inVariables, rewrite <- sameKey, <- sameValue, <- sameGiven then got)

--| The settled values of the changed variables have no repeats, since the assignment gives
--| different variables different values.
theorem newlySettledDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d)
    (variables: List v) (changed: Set v) (within: store.Admits a)
    (has: ∀ (x ∈ variables) => ∃ (given: d) => a.get x = Some given)
    (apart: ∀ (u w: v) (y: d) => u ∈ variables → w ∈ variables → a.get u = Some y → a.get w = Some y → u = w):
    List.Distinct (newlySettled store variables changed).values :=
  List.distinctMapOn Pair.snd
    (newlySettled store variables changed).toList
    (List.distinctOfMap Pair.fst _ (Map.keysDistinct (newlySettled store variables changed)))
    ((k1, v1) (k2, v2) in1 in2 same =>
      let (inV1, got1) :=
        newlySettledGet store a variables changed k1 v1 within has
          ((Map.memToList (newlySettled store variables changed) k1 v1).forward in1)
      let (inV2, got2) :=
        newlySettledGet store a variables changed k2 v2 within has
          ((Map.memToList (newlySettled store variables changed) k2 v2).forward in2)
      let sameKey: k1 = k2 := apart k1 k2 v1 inV1 inV2 got1 (rewrite same then got2)
      rewrite sameKey, same)

theorem boolToNatLeOne ∀ (b: Bool): Bool.toNat b ≤ 1 := match b with | True | False => arithmetic

--| How often a value is in a list with no repeats.
theorem countOfDistinct ∀ [auto ord: Ord d] (xs: List d)
    (distinct: List.Distinct xs) (y: d):
    xs.toBag.count y = Bool.toNat (xs.contains y) :=
  Eq.trans (Bag.countFromList xs y) (List.countEqDistinct y xs distinct)

--| `allDifferent`'s propagator is lawful. A variable it prunes is told to lose every value the
--| changed settled variables hold (the others', or, at a changed one, its own only if two share
--| it). An admitted solution gives each variable a value, all different, and a settled variable's
--| value is the solution's (`Store.valueGet`): so a solution's value at a pruned variable is
--| never among those removed. `newlySettledDistinct` makes the settled values a list with no
--| repeats, so a value held twice is impossible and a value held once belongs to one variable.
theorem Constraint.allDifferentLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (variables: List v) (p: Propagator v d)
    (member: p ∈ (Constraint.allDifferent variables).propagators):
    p.Lawful (Constraint.allDifferent variables).holds :=
  match member with
    | Inl same =>
      lawfulOfSame _ _ _ same
        (lawfulOfPermits _ _ (store changed a wf within held q inPrunings =>
          let (full, distinct) := allDifferentHolds variables a held
          let has := (x inVariables => List.filterMapSomeOfFull a.get variables x inVariables full)
          let apart := (u w y inU inW gu gw => List.filterMapInjective a.get variables distinct u w y inU inW gu gw)
          let settledDistinct := newlySettledDistinct store a variables changed within has apart
          match empty: (newlySettled store variables changed).values.toBag.toSet.isEmpty with
            | False =>
              let (variable, inVariables, built) := List.memMapElim _ q variables inPrunings
              match gv: (newlySettled store variables changed).get variable with
                | Some value =>
                  let (inV, gotA) := newlySettledGet store a variables changed variable value within has gv
                  rewrite <- built then
                    (m given got =>
                      let sameGiven: given = value := Option.someInjective (Eq.trans got.flipped gotA)
                      match big: (newlySettled store variables changed).values.toBag.count value > 1 with
                        | True =>
                          Void.impossible
                            (arithmetic [
                              countOfDistinct (newlySettled store variables changed).values settledDistinct value,
                              boolToNatLeOne ((newlySettled store variables changed).values.contains value)
                            ])
                        | False => rewrite sameGiven then Bool.notOfFalse _ (Set.containsRemove _ value))
                | None =>
                  rewrite <- built then
                    (m given got =>
                      Bool.notOfFalse _
                        (Bool.falseOfNotTrue _ (ruledOut =>
                          let positive :=
                            Bag.toSetPositive (newlySettled store variables changed).values.toBag given ruledOut
                          let counted :=
                            countOfDistinct (newlySettled store variables changed).values settledDistinct given
                          match c: (newlySettled store variables changed).values.contains given with
                            | True =>
                              let inValues :=
                                (List.memContains (newlySettled store variables changed).values given).forward c
                              let (u, gotU) :=
                                (Map.memValues (newlySettled store variables changed) given).forward inValues
                              let (inU, aU) := newlySettledGet store a variables changed u given within has gotU
                              let sameKey: u = variable := apart u variable given inU inVariables aU got
                              Void.impossible
                                (Option.someNotNone given (Eq.trans gotU.flipped (rewrite sameKey then gv)))
                            | False => Void.impossible (arithmetic))))))
    | Inr none => Void.impossible none

-- `linearSystem` and `linear`

--| The values the propagator puts in are the assignment's, when every equation holds. A settled
--| variable of the scope is in some equation, so the assignment gives it a value
--| (`holdsMissing`); it is then a store variable, where its value is the settled one
--| (`Store.valueAdmits`).
theorem linearSystemAgrees ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equations: List (LinearEquation v k d)) (store: Store v d) (a: Assignment v d) (x: v) (value: d)
    (within: store.Admits a) (holds: ∀ ((e: LinearEquation v k d) ∈ equations) => e.holds a)
    (got: (store.settled (equations.flatMap (.terms.keys) |> .unique)).get x = Some value):
    a.get x = Some value :=
  let (inScope, settled) := settledGet store (equations.flatMap (.terms.keys) |> .unique) x value got
  let (equation, inEquations, named) :=
    (List.memFlatMap (.terms.keys) x equations).forward ((List.memUnique x _).forward inScope)
  match g: a.get x with
    | Some given => Store.valueAdmits store a x value within settled
    | None =>
      Void.impossible
        (Bool.falseNotTrue
          (Eq.trans
            (Aoc.Common.Proofs.LinearEquation.holdsMissing equation a x named g).flipped
            (holds equation inEquations)))

--| Every pruning of the propagator permits an assignment within the store under which every
--| equation holds. The values put in are the assignment's (`linearSystemAgrees`), so the equations
--| with them put in still hold (`givenHolds`): what `solve` fixes is the assignment's
--| (`solveForced`), and `solve` doesn't fail (`solveNone`).
theorem linearSystemPermits ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k] [auto space: VectorSpace d k]
    (equations: List (LinearEquation v k d)) (p: Propagator v d)
    (member: p ∈ (Constraint.linearSystem equations: Constraint v d).propagators)
    (store: Store v d) (changed: Set v) (a: Assignment v d) (within: store.Admits a)
    (held: (Constraint.linearSystem equations: Constraint v d).holds a) (q: Pruning v d)
    (inPrunings: q ∈ p.run store changed):
    q.Permits store a :=
  match member with
    | Inl same =>
      let known := store.settled (equations.flatMap (.terms.keys) |> .unique)
      let allHold: ∀ ((e: LinearEquation v k d) ∈ equations) => e.holds a :=
        (List.allReads equations (.holds a)).forward held
      let givenAll: ∀ ((e: LinearEquation v k d) ∈ equations.map (.given known)) => e.holds a := e inGiven =>
        let (equation, inEquations, made) := List.memMapElim (.given known) e equations inGiven
        rewrite <- made then
          Aoc.Common.Proofs.LinearEquation.givenHolds equation known a
            (x value got => linearSystemAgrees equations store a x value within allHold got)
            (allHold equation inEquations)
      rewrite <- same at inPrunings then
        match s: Aoc.Common.Linear.solve (equations.map (.given known)) with
          | Some values =>
            let listed: q ∈ values.toList.map (pair => Keep pair.fst (Set.singleton pair.snd)) := inPrunings
            let ((y, w), inValues, made) :=
              List.memMapElim (pair => Keep pair.fst (Set.singleton pair.snd)) q values.toList listed
            let fixed: values.get y = Some w := (Map.memToList values y w).forward inValues
            let forced: a.get y = Some w := solveForced (equations.map (.given known)) values a y w givenAll s fixed
            rewrite <- made then
              (declared given got =>
                let sameGiven: w = given := Option.someInjective (Eq.trans forced.flipped got)
                rewrite <- sameGiven then Set.containsInsert w Set.empty)
          | None => Void.impossible (solveNone (equations.map (.given known)) a s givenAll)
    | Inr none => Void.impossible none

--| `linearSystem`'s propagator is lawful for its `holds`.
theorem Constraint.linearSystemLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)) (p: Propagator v d)
    (member: p ∈ (Constraint.linearSystem equations: Constraint v d).propagators):
    p.Lawful (Constraint.linearSystem equations: Constraint v d).holds :=
  lawfulOfPermits p (Constraint.linearSystem equations).holds (store changed a wf within held q inPrunings =>
    linearSystemPermits equations p member store changed a within held q inPrunings)

--| `linear` is `linearSystem` of one equation.
theorem Constraint.linearLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equation: LinearEquation v k d) (p: Propagator v d)
    (member: p ∈ (Constraint.linear equation: Constraint v d).propagators):
    p.Lawful (Constraint.linear equation: Constraint v d).holds :=
  Constraint.linearSystemLawful [equation] p member

-- Whole constraints

--| A constraint holds of no assignment that leaves a variable of its scope without a value
--| (`holds` reads only the scope; the obligation the `Constraint` doc states).
def Constraint.NeedsScope [auto ordV: Ord v] [auto ordD: Ord d] (c: Constraint v d): Prop :=
  ∀ (a: Assignment v d) (x ∈ c.scope) => a.get x = None → c.holds a = False

theorem Constraint.linkNeedsScope ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v)
    (related: d → d → Bool) (enforcedBy: List (v → v → (d → d → Bool) → Propagator v d)):
    (Constraint.link first second related enforcedBy).NeedsScope :=
  a x member none =>
    match member with
      | Inl same =>
        let atFirst: a.get first = None := rewrite same then none
        match gf: a.get first, gs: a.get second with
          | None, _ => byComputing
      | Inr (Inl same) =>
        let atSecond: a.get second = None := rewrite same then none
        match gf: a.get first, gs: a.get second with
          | None, _ => byComputing
          | Some _, None => byComputing
      | Inr (Inr no) => Void.impossible no

theorem Constraint.differentNeedsScope ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v):
    (Constraint.different first second: Constraint v d).NeedsScope :=
  a x member none => Constraint.linkNeedsScope first second (one other => one != other) [] a x member none

theorem Constraint.checkOnlyNeedsScope ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (c: Constraint v d) (needs: c.NeedsScope):
    c.checkOnly.NeedsScope :=
  a x member none => needs a x member none

theorem Constraint.isNeedsScope ∀ [auto ordV: Ord v] [auto ordD: Ord d] (variable: v) (value: d):
    (Constraint.is variable value).NeedsScope :=
  a x member none =>
    match member with
      | Inl same =>
        let atVariable: a.get variable = None := rewrite same then none
        rewrite atVariable
      | Inr no => Void.impossible no

theorem Constraint.allDifferentNeedsScope ∀ [auto ordV: Ord v] [auto ordD: Ord d] (variables: List v):
    (Constraint.allDifferent variables: Constraint v d).NeedsScope :=
  a x member none =>
    let shorter := List.lengthFilterMapLt a.get variables x member none
    match e: (variables.filterMap a.get).length == variables.length with
      | True => Void.impossible (arithmetic [DecEq.sound e])
      | False => byComputing

--| `LinearEquation.sum`'s step: add one term's contribution, if there is one and so far every
--| variable had a value.
def sumStep [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (values: Map v d) (acc: Option d)
    (variable: v) (coefficient: k):
    Option d :=
  acc.flatMap (total => (values.get variable).map (value => total + space.scale coefficient value))

theorem sumStepMissing ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (values: Map v d)
    (acc: Option d) (variable: v) (coefficient: k)
    (missing: values.get variable = None):
    sumStep values acc variable coefficient = None :=
  match acc with
    | None => byComputing
    | Some total => rewrite missing

theorem sumFoldNone ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k]
    (values: Map v d) (entries: List (v, k)):
    Map.Spec.foldLeft (sumStep values) None entries = None :=
  match entries with
    | [] => byComputing
    | [(variable, coefficient), ..rest] => sumFoldNone values rest

--| The sum is missing once a term's variable has no value. By induction on the entries: the step
--| at that variable is missing (`sumStepMissing`), and a missing sum stays so (`sumFoldNone`).
theorem sumFoldMissing ∀ [auto ordV: Ord v] [auto field: Field k] [auto space: VectorSpace d k] (values: Map v d)
    (entries: List (v, k)) (acc: Option d) (x: v) (coefficient: k)
    (member: (x, coefficient) ∈ entries)
    (missing: values.get x = None):
    Map.Spec.foldLeft (sumStep values) acc entries = None :=
  match entries with
    | [(variable, other), ..rest] =>
      match member with
        | Inl same =>
          let sameKey: variable = x := Eq.cong Pair.fst same
          let atVariable: values.get variable = None := rewrite sameKey then missing
          rewrite sumStepMissing values acc variable other atVariable then sumFoldNone values rest
        | Inr inRest => sumFoldMissing values rest (sumStep values acc variable other) x coefficient inRest missing

--| An equation holds of no assignment that gives one of its variables no value.
theorem LinearEquation.holdsMissing ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equation: LinearEquation v k d) (a: Map v d) (x: v)
    (named: x ∈ equation.terms.keys)
    (missing: a.get x = None):
    equation.holds a = False :=
  let ((key, coefficient), listed, sameKey) := List.memMapElim Pair.fst x equation.terms.toList named
  let same: key = x := sameKey
  let atKey: (key, coefficient) ∈ Map.toList equation.terms := listed
  let none: equation.sum a = None :=
    rewrite Map.foldLeftToList (sumStep a) (Some Add.zero) equation.terms then
      sumFoldMissing a equation.terms.toList (Some Add.zero) key coefficient listed (rewrite same then missing)
  rewrite none

theorem Constraint.linearSystemNeedsScope ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)):
    (Constraint.linearSystem equations: Constraint v d).NeedsScope :=
  a x member none =>
    let (equation, inEquations, named) :=
      (List.memFlatMap (.terms.keys) x equations).forward ((List.memUnique x _).forward member)
    Bool.falseOfNotTrue _ (allTrue =>
      Bool.falseNotTrue
        (Eq.trans
          (LinearEquation.holdsMissing equation a x named none).flipped
          ((List.allReads equations (.holds a)).forward allTrue equation inEquations)))

theorem Constraint.equationNeedsScope ∀ [auto ordV: Ord v] [auto ordD: Ord d] (deductions: List (Deduction v d)):
    (Constraint.equation deductions).NeedsScope :=
  a x member none =>
    let (d, inDeductions, inDeduction) :=
      (List.memFlatMap (deduction => [deduction.target, ..deduction.sources]) x deductions).forward
        ((List.memUnique x _).forward member)
    let notAgreed: Constraint.equation.agrees a d = False := match inDeduction with
      | Inl same =>
        let atTarget: a.get d.target = None := rewrite same then none
        match ga: a.get d.target with
          | None => byComputing
      | Inr inSources =>
        match ga: a.get d.target with
          | None => byComputing
          | Some t =>
            match e: (d.sources.filterMap a.get).length == d.sources.length with
              | True =>
                Void.impossible (arithmetic [DecEq.sound e, List.lengthFilterMapLt a.get d.sources x inSources none])
              | False => byComputing
    Bool.falseOfNotTrue _ (allTrue =>
      Bool.falseNotTrue
        (Eq.trans notAgreed.flipped
          ((List.allReads deductions (Constraint.equation.agrees a)).forward allTrue d inDeductions)))

theorem Constraint.linearNeedsScope ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equation: LinearEquation v k d):
    (Constraint.linear equation: Constraint v d).NeedsScope :=
  Constraint.linearSystemNeedsScope [equation]

--| Every propagator of the constraint is lawful for its `holds`.
def Constraint.Lawful [auto ordV: Ord v] [auto ordD: Ord d] (c: Constraint v d): Prop :=
  ∀ ((p: Propagator v d) ∈ c.propagators) => p.Lawful c.holds

theorem Constraint.lawfulOfProblem ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: ConstraintProblem v d) (lawful: ∀ ((c: Constraint v d) ∈ problem.constraints) => c.Lawful):
    problem.Lawful :=
  c p inConstraints inPropagators =>
    Propagator.lawfulOver p problem.variables c.holds (lawful c inConstraints p inPropagators)

--| A `link` is lawful when each propagator `enforcedBy` makes is.
theorem Constraint.linkLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool)
    (enforcedBy: List (v → v → (d → d → Bool) → Propagator v d))
    (lawful: ∀ ((make: v → v → (d → d → Bool) → Propagator v d) ∈ enforcedBy) => (make first second related).Lawful
      (Constraint.link first second related enforcedBy).holds):
    (Constraint.link first second related enforcedBy).Lawful :=
  p member =>
    let (make, inEnforced, made) := List.memMapElim (make => make first second related) p enforcedBy member
    rewrite <- made then lawful make inEnforced

theorem Constraint.isIsLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (variable: v) (value: d):
    (Constraint.is variable value).Lawful :=
  p member => Constraint.isLawful variable value p member

theorem Constraint.differentIsLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v):
    (Constraint.different first second: Constraint v d).Lawful :=
  p member => Constraint.differentLawful first second p member

theorem Constraint.allDifferentIsLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (variables: List v):
    (Constraint.allDifferent variables: Constraint v d).Lawful :=
  p member => Constraint.allDifferentLawful variables p member

theorem Constraint.equationIsLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (deductions: List (Deduction v d)):
    (Constraint.equation deductions).Lawful :=
  p member => Constraint.equationLawful deductions p member

theorem Constraint.checkOnlyIsLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (c: Constraint v d): c.checkOnly.Lawful :=
  p member => Constraint.checkOnlyLawful c p member

theorem Constraint.linearSystemIsLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equations: List (LinearEquation v k d)):
    (Constraint.linearSystem equations: Constraint v d).Lawful :=
  p member => Constraint.linearSystemLawful equations p member

theorem Constraint.linearIsLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] [auto field: Field k]
    [auto space: VectorSpace d k] (equation: LinearEquation v k d):
    (Constraint.linear equation: Constraint v d).Lawful :=
  p member => Constraint.linearLawful equation p member
