--| The per-propagator laws of the constraint solver (`Aoc.Common.Constraints`): each built-in
--| constraint's propagators are lawful for its `holds`, and each constructor needs its scope.
--| Statements from docs/reviews/constraint-solver-proofs.md, section 2.

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bag, Bool, DecEq, Eq, Field, List, Map, Nat, Option, Result, Set, VectorSpace, Void)

--| A propagator whose every pruning permits `a`, whenever `a` is within the store and satisfies
--| `holds`, is lawful.
theorem lawfulOfPermits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (p: Propagator v d) (holds: Assignment v d → Bool)
    (permits: ∀ (store: Store v d) (changed: Set v) (a: Assignment v d) => Store.WellFormed v d store
      → store.Admits a
      → holds a
      → ∀ (q: Pruning v d) => q ∈ p.narrow store changed → q.Permits store a):
    p.Lawful holds :=
  store changed a wf within held =>
    Store.applyAllAdmits store (p.narrow store changed) a wf within (permits store changed a wf within held)

theorem lawfulOfSame ∀ [auto ordV: Ord v] [auto ordD: Ord d] (p q: Propagator v d) (holds: Assignment v d → Bool)
    (same: q = p) (lawful: q.Lawful holds):
    p.Lawful holds :=
  rewrite <- same then lawful

--| An assignment within the store has a value only for the store's variables.
theorem Store.memOfGet ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d) (x: v)
    (value: d) (within: store.Admits a)
    (got: a.get x = Some value):
    x ∈ store.variables :=
  match m: x ∈ store.variables with
    | True => m
    | False =>
      Void.impossible
        (Option.someNotNone value
          (Eq.trans got.flipped (within.right x (held => Bool.falseNotTrue (Eq.trans m.flipped held)))))

--| A settled variable's value is the value of every admitted assignment that gives it one.
theorem Store.valueGet ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d)
    (x: v) (given value: d)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (got: a.get x = Some given)
    (settled: store.value x = Some value):
    given = value :=
  Option.someInjective
    (Eq.trans got.flipped
      (Store.valueAdmits store a x value wf within (Store.memOfGet store a x given within got) settled))

--| What a `link` holding says of an assignment.
theorem linkHolds ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool)
    (enforcedBy: List (v → v → (d → d → Bool) → Propagator v d))
    (a: Assignment v d) (held: (Constraint.link first second related enforcedBy).holds a):
    ∃ (one other: d) => a.get first = Some one ∧ a.get second = Some other ∧ related one other :=
  match g1: a.get first, g2: a.get second with | Some x, Some y => (x, y, g1, g2, held)

--| A `Set.any` is true when a member passes.
theorem setAnyOfMem ∀ [auto ord: Ord k] (s: Set k) (p: k → Bool) (x: k)
    (held: x ∈ s)
    (passes: p x = True):
    s.any p = True :=
  rewrite Map.anyToList s.items (key unit => p key) then
    (List.anyReads (Map.toList s.items) (e => p e.fst)).backward
      (((x, ()), (Set.containsToList s x).forward held, passes))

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
                let sameOne: x = one := Store.valueGet store a first x one wf within gx fv
                rewrite <- sameValue, <- sameOne then r))
      (q found =>
        match sv: store.value second with
          | Some other =>
            let same: KeepWhere first (one => related one other) = q := Option.someInjective found
            rewrite <- same then
              (m value got =>
                let sameValue: x = value := Option.someInjective (Eq.trans gx.flipped got)
                let sameOther: y = other := Store.valueGet store a second y other wf within gy sv
                rewrite <- sameValue, <- sameOther then r)))

--| `full` is lawful for a `link`'s `holds`: the assignment's value for each variable is among its
--| candidates (it is allowed, `candidatesOfAllows`), and is related to the other's value, so the
--| other's candidates have one related to it (`setAnyOfMem`).
theorem Propagator.fullLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v)
    (related: d → d → Bool) (enforcedBy: List (v → v → (d → d → Bool) → Propagator v d)):
    (Propagator.full first second related).Lawful (Constraint.link first second related enforcedBy).holds :=
  lawfulOfPermits _ _ (store changed a wf within held q member =>
    let (x, y, gx, gy, r) := linkHolds first second related enforcedBy a held
    match cf: store.candidates first, cs: store.candidates second with
      | Some firsts, Some seconds =>
        let (valueX, gotX, allowedX) := within.left first (Store.memOfGet store a first x within gx)
        let (valueY, gotY, allowedY) := within.left second (Store.memOfGet store a second y within gy)
        let sameX: valueX = x := Option.someInjective (Eq.trans gotX.flipped gx)
        let sameY: valueY = y := Option.someInjective (Eq.trans gotY.flipped gy)
        let xIn: x ∈ firsts := candidatesOfAllows store first firsts x cf (rewrite <- sameX then allowedX)
        let yIn: y ∈ seconds := candidatesOfAllows store second seconds y cs (rewrite <- sameY then allowedY)
        match member with
          | Inl same =>
            rewrite <- same then
              (m value got =>
                let sameValue: y = value := Option.someInjective (Eq.trans gy.flipped got)
                setAnyOfMem firsts (one => related one value) x xIn (rewrite <- sameValue then r))
          | Inr (Inl same) =>
            rewrite <- same then
              (m value got =>
                let sameValue: x = value := Option.someInjective (Eq.trans gx.flipped got)
                setAnyOfMem seconds (other => related value other) y yIn (rewrite <- sameValue then r))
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
                let sameOne: x = one := Store.valueGet store a first x one wf within gx fv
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
                let sameOther: y = other := Store.valueGet store a second y other wf within gy sv
                rewrite <- sameValue, <- sameOther then
                  (Set.containsFilterIff (neighboursOf y) x (one => related one y)).backward
                    (Both (near x y r).right r))))

theorem notEqualSelf ∀ [auto ord: Ord d] (x: d): ((x != x): Bool) = False := match DecEq.decide x x with
  | { holds = True, sound = _, complete = _ } => byComputing
  | { holds = False, sound = _, complete = missed } => Void.impossible (Bool.falseNotTrue (missed byComputing))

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
    | Inl same =>
      lawfulOfSame _ _ _ same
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
                      let sameOne: x = one := Store.valueGet store a first x one wf within gx fv
                      Bool.notOfFalse _
                        (Bool.falseOfNotTrue _ (inSingleton =>
                          match (Set.containsInsertIff Set.empty one value).forward inSingleton with
                            | Inl equal =>
                              let same: x = y := Eq.trans sameOne (Eq.trans equal.flipped sameValue.flipped)
                              rewrite <- same at r then
                                Void.impossible (Bool.falseNotTrue (Eq.trans (notEqualSelf x).flipped r))
                            | Inr absent => Void.impossible (Bool.falseNotTrue absent)))))
            (q found =>
              match sv: store.value second with
                | Some other =>
                  let same: Remove first (Set.singleton other) = q := Option.someInjective found
                  rewrite <- same then
                    (m value got =>
                      let sameValue: x = value := Option.someInjective (Eq.trans gx.flipped got)
                      let sameOther: y = other := Store.valueGet store a second y other wf within gy sv
                      Bool.notOfFalse _
                        (Bool.falseOfNotTrue _ (inSingleton =>
                          match (Set.containsInsertIff Set.empty other value).forward inSingleton with
                            | Inl equal =>
                              let same: x = y := Eq.trans sameValue (Eq.trans equal sameOther.flipped)
                              rewrite <- same at r then
                                Void.impossible (Bool.falseNotTrue (Eq.trans (notEqualSelf x).flipped r))
                            | Inr absent => Void.impossible (Bool.falseNotTrue absent)))))))
    | Inr none => Void.impossible none

--| `checkOnly` has no propagators to be lawful.
theorem Constraint.checkOnlyLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (c: Constraint v d) (p: Propagator v d)
    (member: p ∈ c.checkOnly.propagators):
    p.Lawful c.checkOnly.holds :=
  Void.impossible member

--| Two `filterMap`s that keep every element, and agree wherever both give a value, are equal. By
--| induction on the list: a `None` would make its result shorter than the list.
theorem filterMapAgree ∀ (f g: a → Option b) (xs: List a)
    (lengthF: (xs.filterMap f).length = xs.length)
    (lengthG: (xs.filterMap g).length = xs.length)
    (same: ∀ (x: a) (u w: b) => x ∈ xs → f x = Some u → g x = Some w → u = w):
    xs.filterMap f = xs.filterMap g :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      match cf: f x, cg: g x with
        | Some u, Some w =>
          let sameHead: u = w := same x u w (Inl byComputing) cf cg
          rewrite sameHead then
            Eq.cong
              (List.Cons w)
              (filterMapAgree f g rest arithmetic arithmetic (y u2 w2 inRest => same y u2 w2 (Inr inRest)))
        | Some _, None => Void.impossible (arithmetic [List.lengthFilterMapLe g rest])
        | None, _ => Void.impossible (arithmetic [List.lengthFilterMapLe f rest])

--| What `Constraint.equation`'s propagator does for one deduction, as its `narrow` writes it.
def equationPrune [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (deduction: Deduction v d):
    Option (Pruning v d) :=
  let known := deduction.sources.filterMap store.value
  if known.length == deduction.sources.length then Some (Keep deduction.target (deduction.value known).toList.toSet)
  else None

--| The propagator of `equation` is lawful. A deduction whose sources are all settled keeps only
--| the value it gives; the assignment's sources are the settled ones' values (`filterMapAgree`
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
                    filterMapAgree store.value a.get d.sources lengthS lengthA (x u w inSources fu gw =>
                      (Store.valueGet store a x w u wf within gw fu).flipped)
                  let sameQ: Keep d.target (d.value (d.sources.filterMap store.value)).toList.toSet = q :=
                    Option.someInjective produced
                  rewrite <- sameQ then
                    (m value got =>
                      let sameValue: t = value := Option.someInjective (Eq.trans ga.flipped got)
                      rewrite sameKnown, valueA, sameValue then
                        (Set.containsFromListIff [value] value).backward (Inl byComputing))))
    | Inr none => Void.impossible none

--| A key the map built from pairs has is among the pairs.
theorem toMapMem ∀ [auto ord: Ord k] (pairs: List (k, v)) (key: k) (value: v)
    (found: pairs.toMap.get key = Some value):
    (key, value) ∈ pairs :=
  lookupLastMem key pairs value (Eq.trans (Map.getFromList key pairs).flipped found)

--| A `filterMap` drops an element the function gives `None` for. By induction on the list.
theorem lengthFilterMapLt ∀ (f: a → Option b) (xs: List a) (x: a)
    (member: x ∈ xs)
    (none: f x = None):
    (xs.filterMap f).length < xs.length :=
  match xs with
    | [y, ..rest] =>
      match member with
        | Inl same =>
          let noneHead: f y = None := rewrite same then none
          match cf: f y with
            | None => arithmetic [List.lengthFilterMapLe f rest]
        | Inr inRest =>
          match cf: f y with
            | None => arithmetic [List.lengthFilterMapLe f rest]
            | Some _ => arithmetic [lengthFilterMapLt f rest x inRest none]

--| A `filterMap` that drops nothing gives a value for every element.
theorem filterMapSome ∀ (f: a → Option b) (xs: List a) (x: a)
    (member: x ∈ xs)
    (full: (xs.filterMap f).length = xs.length):
    ∃ (y: b) => f x = Some y :=
  match cf: f x with
    | Some y => (y, cf)
    | None => Void.impossible (arithmetic [lengthFilterMapLt f xs x member cf])

--| Elements `filterMap` keeps as one value are the same element, when the kept values have no
--| repeats. By induction on the list: a repeat of the head's value would be in the rest's.
theorem filterMapInjective ∀ (f: a → Option b) (xs: List a)
    (distinct: List.Distinct (xs.filterMap f))
    (u w: a) (y: b)
    (inU: u ∈ xs)
    (inW: w ∈ xs)
    (fu: f u = Some y)
    (fw: f w = Some y):
    u = w :=
  match xs with
    | [x, ..rest] =>
      match cf: f x with
        | None =>
          match inU, inW with
            | Inl sameU, _ =>
              let atHead: f x = Some y := rewrite sameU then fu
              Void.impossible (Option.noneNotSome y (Eq.trans cf.flipped atHead))
            | Inr _, Inl sameW =>
              let atHead: f x = Some y := rewrite sameW then fw
              Void.impossible (Option.noneNotSome y (Eq.trans cf.flipped atHead))
            | Inr restU, Inr restW => filterMapInjective f rest distinct u w y restU restW fu fw
        | Some z =>
          let (fresh, restDistinct) := distinct
          match inU, inW with
            | Inl sameU, Inl sameW => Eq.trans sameU.flipped sameW
            | Inl sameU, Inr restW =>
              let sameY: z = y := Option.someInjective (Eq.trans cf.flipped (rewrite sameU then fu))
              Void.impossible (fresh (rewrite sameY then List.memFilterMapIntro f w y rest restW fw))
            | Inr restU, Inl sameW =>
              let sameY: z = y := Option.someInjective (Eq.trans cf.flipped (rewrite sameW then fw))
              Void.impossible (fresh (rewrite sameY then List.memFilterMapIntro f u y rest restU fu))
            | Inr restU, Inr restW => filterMapInjective f rest restDistinct u w y restU restW fu fw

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
    (variables: List v) (changed: Set v) (u: v) (w: d)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (has: ∀ (x: v) => x ∈ variables → ∃ (given: d) => a.get x = Some given)
    (found: (newlySettled store variables changed).get u = Some w):
    u ∈ variables ∧ a.get u = Some w :=
  let (x, inFiltered, produced) :=
    (List.memFilterMap
      (variable => (store.value variable).map (value => (variable, value)))
      (u, w)
      (variables.filter (variable => variable ∈ changed))).forward
      (toMapMem _ u w found)
  let inVariables: x ∈ variables := (List.memFilter variables (variable => variable ∈ changed) inFiltered).left
  match sv: store.value x with
    | Some settled =>
      let pair: (x, settled) = (u, w) := Option.someInjective produced
      let sameKey: x = u := Eq.cong Pair.fst pair
      let sameValue: settled = w := Eq.cong Pair.snd pair
      let (given, got) := has x inVariables
      let sameGiven: given = settled := Store.valueGet store a x given settled wf within got sv
      (rewrite <- sameKey then inVariables, rewrite <- sameKey, <- sameValue, <- sameGiven then got)

--| The settled values of the changed variables have no repeats, since the assignment gives
--| different variables different values.
theorem newlySettledDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d)
    (variables: List v) (changed: Set v)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (has: ∀ (x: v) => x ∈ variables → ∃ (given: d) => a.get x = Some given)
    (apart: ∀ (u w: v) (y: d) => u ∈ variables → w ∈ variables → a.get u = Some y → a.get w = Some y → u = w):
    List.Distinct (newlySettled store variables changed).values :=
  List.distinctMapOn Pair.snd
    (newlySettled store variables changed).toList
    (List.distinctOfMap Pair.fst _ (Map.keysDistinct (newlySettled store variables changed)))
    ((k1, v1) (k2, v2) in1 in2 same =>
      let (inV1, got1) :=
        newlySettledGet store a variables changed k1 v1 wf within has
          ((Map.memToList (newlySettled store variables changed) k1 v1).forward in1)
      let (inV2, got2) :=
        newlySettledGet store a variables changed k2 v2 wf within has
          ((Map.memToList (newlySettled store variables changed) k2 v2).forward in2)
      let sameKey: k1 = k2 := apart k1 k2 v1 inV1 inV2 got1 (rewrite same then got2)
      rewrite sameKey, same)

theorem boolToNatLeOne ∀ (b: Bool): Bool.toNat b ≤ 1 := match b with | True | False => arithmetic

--| How often a value is in a list with no repeats.
theorem countOfDistinct ∀ [auto ord: Ord d] (xs: List d)
    (distinct: List.Distinct xs) (y: d):
    xs.toBag.count y = Bool.toNat (xs.contains y) :=
  Eq.trans (Bag.countFromList xs y) (List.countEqDistinct y xs distinct)

--| An item in a bag's `toSet` is held at least once.
theorem bagToSetPositive ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (member: x ∈ bag.toSet): 0 < bag.count x :=
  let ((key, n), listed, sameKey) :=
    List.memMapElim Pair.fst x bag.entries ((Bag.memEntriesItems bag x).backward member)
  let (positive, counted) := (Bag.memEntries bag key n).forward listed
  let same: key = x := sameKey
  rewrite <- same then arithmetic [positive, counted]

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
          let has := (x inVariables => filterMapSome a.get variables x inVariables full)
          let apart := (u w y inU inW gu gw => filterMapInjective a.get variables distinct u w y inU inW gu gw)
          let settledDistinct := newlySettledDistinct store a variables changed wf within has apart
          match empty: (newlySettled store variables changed).values.toBag.toSet.isEmpty with
            | False =>
              let (variable, inVariables, built) := List.memMapElim _ q variables inPrunings
              match gv: (newlySettled store variables changed).get variable with
                | Some value =>
                  let (inV, gotA) := newlySettledGet store a variables changed variable value wf within has gv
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
                            bagToSetPositive (newlySettled store variables changed).values.toBag given ruledOut
                          let counted :=
                            countOfDistinct (newlySettled store variables changed).values settledDistinct given
                          match c: (newlySettled store variables changed).values.contains given with
                            | True =>
                              let inValues :=
                                (List.memContains (newlySettled store variables changed).values given).forward c
                              let (u, gotU) :=
                                (Map.memValues (newlySettled store variables changed) given).forward inValues
                              let (inU, aU) := newlySettledGet store a variables changed u given wf within has gotU
                              let sameKey: u = variable := apart u variable given inU inVariables aU got
                              Void.impossible
                                (Option.someNotNone given (Eq.trans gotU.flipped (rewrite sameKey then gv)))
                            | False => Void.impossible (arithmetic [counted, positive]))))))
    | Inr none => Void.impossible none

--| A constraint holds of no assignment that leaves a variable of its scope without a value
--| (`holds` reads only the scope; the obligation the `Constraint` doc states).
def Constraint.NeedsScope [auto ordV: Ord v] [auto ordD: Ord d] (c: Constraint v d): Prop :=
  ∀ (a: Assignment v d) (x: v) => x ∈ c.scope → a.get x = None → c.holds a = False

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
    let shorter := lengthFilterMapLt a.get variables x member none
    match e: (variables.filterMap a.get).length == variables.length with
      | True => Void.impossible (arithmetic [DecEq.sound e, shorter])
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
      (List.memFlatMap (.terms.keys) x equations).forward ((Set.memToListFromList _ x).forward member)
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
        ((Set.memToListFromList _ x).forward member)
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
              | True => Void.impossible (arithmetic [DecEq.sound e, lengthFilterMapLt a.get d.sources x inSources none])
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
  ∀ (p: Propagator v d) => p ∈ c.propagators → p.Lawful c.holds

theorem Constraint.lawfulOfProblem ∀ [auto ordV: Ord v] [auto ordD: Ord d]
    (problem: Problem v d) (lawful: ∀ (c: Constraint v d) => c ∈ problem.constraints → c.Lawful):
    problem.Lawful :=
  c p inConstraints inPropagators => lawful c inConstraints p inPropagators

--| A `link` is lawful when each propagator `enforcedBy` makes is.
theorem Constraint.linkLawful ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second: v) (related: d → d → Bool)
    (enforcedBy: List (v → v → (d → d → Bool) → Propagator v d))
    (lawful: ∀ (make: v → v → (d → d → Bool) → Propagator v d) => make ∈ enforcedBy
      → (make first second related).Lawful (Constraint.link first second related enforcedBy).holds):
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
