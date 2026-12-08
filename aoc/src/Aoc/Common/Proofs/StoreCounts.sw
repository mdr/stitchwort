--| The store's counters, `unbounded` and `size`, are what propagation's progress check reads: a
--| step that lowers neither is dropped. Here: they stay right, and with them every pruning either
--| leaves the store as it was or lowers them, so a dropped step changed nothing.

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bool, Eq, List, Map, Nat, Option, Result, Set, Void)

theorem sumByAgree ∀ (xs: List a) (f g: a → Nat) (agree: ∀ (x ∈ xs) => f x = g x): xs.sumBy f = xs.sumBy g :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.sumByCons rest x f,
          List.sumByCons rest x g,
          agree x (Inl byComputing),
          sumByAgree rest f g (y member => agree y (Inr member))

--| Over a list without repeats, changing one element's term changes the sum by the difference.
theorem sumByUpdate ∀ (xs: List a) (f g: a → Nat) (y: a)
    (distinct: List.Distinct xs)
    (member: y ∈ xs)
    (agree: ∀ (x ∈ xs) => x ≠ y → f x = g x):
    xs.sumBy g + f y = xs.sumBy f + g y :=
  match xs with
    | [x, ..rest] =>
      let (fresh, restDistinct) := distinct
      rewrite List.sumByCons rest x f, List.sumByCons rest x g then
        match member with
          | Inl same =>
            let restSame :=
              sumByAgree rest f g (z inRest => agree z (Inr inRest) (zy => fresh (rewrite same, <- zy then inRest)))
            rewrite restSame, same then arithmetic
          | Inr later =>
            let apart: x ≠ y := xy => fresh (rewrite xy then later)
            rewrite agree x (Inl byComputing) apart then
              arithmetic [sumByUpdate rest f g y restDistinct later (z inRest => agree z (Inr inRest))]

def unboundedOf [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v): Nat := match store.count x with
  | None => 1
  | Some _ => 0

def sizeOf [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v): Nat := (store.count x).getOrElse 0

--| `unbounded` counts the variables with no finite candidates, and `size` the candidates of the
--| rest.
def Store.Counted [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d): Prop :=
  store.unbounded = store.variables.toList.sumBy (unboundedOf store)
    ∧ store.size = store.variables.toList.sumBy (sizeOf store)

--| One candidate left.
def Store.Settled [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v): Prop := store.count x = Some 1

def Store.KeepsSettled [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d): Prop :=
  ∀ (x: v) => store.Settled x → next.Settled x

--| Propagation's test for progress.
def Store.Smaller [auto ordV: Ord v] [auto ordD: Ord d] (next store: Store v d): Prop :=
  next.unbounded < store.unbounded ∨ (next.unbounded = store.unbounded ∧ next.size < store.size)

theorem smallerTrans ∀ [auto ordV: Ord v] [auto ordD: Ord d] (a b c: Store v d)
    (ab: a = b ∨ Store.Smaller a b)
    (bc: b = c ∨ Store.Smaller b c):
    a = c ∨ Store.Smaller a c :=
  match ab, bc with
    | Inl same, _ => rewrite same then bc
    | Inr smaller, Inl same => Inr (rewrite <- same then smaller)
    | Inr (Inl fewer), Inr (Inl fewer2) => Inr (Inl (arithmetic [fewer, fewer2]))
    | Inr (Inl fewer), Inr (Inr (Both equal _)) => Inr (Inl (arithmetic [fewer, equal]))
    | Inr (Inr (Both equal _)), Inr (Inl fewer) => Inr (Inl (arithmetic [fewer, equal]))
    | Inr (Inr (Both equal smaller)), Inr (Inr (Both equal2 smaller2)) =>
      Inr (Inr (Both (arithmetic [equal, equal2]) (arithmetic [smaller, smaller2])))

--| `count` reads only the variable's domain and declared values.
theorem countSame ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (x: v)
    (domain: next.domains.get x = store.domains.get x)
    (values: next.values = store.values):
    next.count x = store.count x :=
  rewrite domain, values

--| A count is the number of candidates, which a well-formed store has.
theorem candidatesOfCount ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (n: Nat)
    (wf: Store.WellFormed v d store)
    (counted: store.count x = Some n):
    ∃ (cs: Set d) => store.candidates x = Some cs ∧ cs.size = n :=
  match dx: store.domains.get x, vx: store.values x with
    | Some (Within cs), _ => (cs, byComputing, Option.someInjective counted)
    | Some (Excluding removed), Among all =>
      let (declaredAll, isDeclared, subset) := wf.excludingDeclared x removed dx
      let same: declaredAll = all := amongInjective (Eq.trans isDeclared.flipped vx)
      let sizes := Set.sizeDifferenceSubset all removed (rewrite <- same then subset)
      (all.difference removed, byComputing, arithmetic [sizes, Option.someInjective counted])
    | None, Among all => (all, byComputing, Option.someInjective counted)

--| Sums over the store's variables when only `variable`'s count changed.
theorem countedUpdate ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v)
    (member: variable ∈ store.variables)
    (variables: next.variables = store.variables)
    (others: ∀ (x: v) => x ≠ variable → next.count x = store.count x):
    next.variables.toList.sumBy (unboundedOf next) + unboundedOf store variable
      = store.variables.toList.sumBy (unboundedOf store) + unboundedOf next variable
      ∧ next.variables.toList.sumBy (sizeOf next) + sizeOf store variable
        = store.variables.toList.sumBy (sizeOf store) + sizeOf next variable :=
  let listed: variable ∈ store.variables.toList := (Set.memToList store.variables variable).backward member
  let distinct := Set.toListDistinct store.variables
  rewrite variables then
    Both
      (sumByUpdate store.variables.toList (unboundedOf store) (unboundedOf next) variable distinct listed (x _ apart =>
        rewrite others x apart))
      (sumByUpdate store.variables.toList (sizeOf store) (sizeOf next) variable distinct listed (x _ apart =>
        rewrite others x apart))

theorem countWithin ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v) (kept: Set d)
    (domains: next.domains = store.domains.insert variable (Within kept)):
    next.count variable = Some kept.size :=
  rewrite domains, Map.getInsert variable (Within kept) store.domains

theorem countOthers ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v) (domain: Domain d)
    (values: next.values = store.values)
    (domains: next.domains = store.domains.insert variable domain) (x: v)
    (apart: x ≠ variable):
    next.count x = store.count x :=
  countSame store next x (rewrite domains, Map.getInsertOther variable domain x apart store.domains) values

--| `narrowTo` keeping allowed values keeps the counters right, and changes the store only by
--| lowering them: an unbounded variable becomes bounded, or a bounded one loses candidates.
theorem narrowCounted ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v) (kept: Set d)
    (wf: Store.WellFormed v d store) (counted: store.Counted)
    (member: variable ∈ store.variables) (within: ∀ (value ∈ kept) => store.allows variable value)
    (narrowed: Store.apply.narrowTo store variable kept = Some next):
    next.Counted ∧ (next = store ∨ Store.Smaller next store) ∧ store.KeepsSettled next :=
  let (unboundedRight, sizeRight) := counted
  match e: kept.isEmpty with
    | False =>
      let (held, inKept) := Set.memOfNotEmpty kept e
      let atLeast := Set.sizePositive kept held inKept
      let unboundedAt :=
        List.memLeSumBy
          (unboundedOf store)
          store.variables.toList
          variable
          ((Set.memToList store.variables variable).backward member)
      let sizeAt :=
        List.memLeSumBy
          (sizeOf store)
          store.variables.toList
          variable
          ((Set.memToList store.variables variable).backward member)
      match c: store.count variable with
        | Some before =>
          match s: Nat.equal kept.size before with
            | True =>
              let same: next = store := (Option.someInjective narrowed).flipped
              rewrite same then Both counted (Both (Inl byComputing) (x settled => settled))
            | False =>
              let made := Option.someInjective narrowed
              let (cs, found, sized) := candidatesOfCount store variable before wf c
              let atMost := Set.sizeSubset cs kept (value inK =>
                candidatesOfAllows store variable cs value found (within value inK))
              let apart := Nat.equalFalse kept.size before s
              let shrunk: Store v d := { store |
                domains = store.domains.insert variable (Within kept),
                size = store.size - (before - kept.size)
              }
              let (unboundedSums, sizeSums) :=
                countedUpdate store shrunk variable member byComputing
                  (countOthers store shrunk variable (Within kept) byComputing byComputing)
              let nowWithin: shrunk.count variable = Some kept.size :=
                countWithin store shrunk variable kept byComputing
              let beforeSize: sizeOf store variable = before := rewrite c
              let beforeUnbounded: unboundedOf store variable = 0 := rewrite c
              let afterSize: sizeOf shrunk variable = kept.size := rewrite nowWithin
              let afterUnbounded: unboundedOf shrunk variable = 0 := rewrite nowWithin
              rewrite <- made then
                Both
                  (Both
                    (arithmetic [unboundedSums, beforeUnbounded, afterUnbounded, unboundedRight])
                    (arithmetic [sizeSums, beforeSize, afterSize, sizeRight, sizeAt, atMost, sized]))
                  (Both
                    (Inr
                      (Inr
                        (Both byComputing (arithmetic [sizeRight, sizeAt, beforeSize, atMost, sized, apart, atLeast]))))
                    (x settled =>
                      if here: x = variable then
                        let one: before = 1 := Option.someInjective (Eq.trans c.flipped (rewrite <- here then settled))
                        Void.impossible (apart (arithmetic [atMost, sized, atLeast, one]))
                      else
                        Eq.trans
                          (countOthers store shrunk variable (Within kept) byComputing byComputing x here)
                          settled))
        | None =>
          let made := Option.someInjective narrowed
          let bounded: Store v d := { store |
            domains = store.domains.insert variable (Within kept),
            unbounded = store.unbounded - 1,
            size = store.size + kept.size
          }
          let (unboundedSums, sizeSums) :=
            countedUpdate store bounded variable member byComputing
              (countOthers store bounded variable (Within kept) byComputing byComputing)
          let nowWithin: bounded.count variable = Some kept.size := countWithin store bounded variable kept byComputing
          let beforeSize: sizeOf store variable = 0 := rewrite c
          let beforeUnbounded: unboundedOf store variable = 1 := rewrite c
          let afterSize: sizeOf bounded variable = kept.size := rewrite nowWithin
          let afterUnbounded: unboundedOf bounded variable = 0 := rewrite nowWithin
          rewrite <- made then
            Both
              (Both
                (arithmetic [unboundedSums, beforeUnbounded, afterUnbounded, unboundedRight, unboundedAt])
                (arithmetic [sizeSums, beforeSize, afterSize, sizeRight]))
              (Both (Inr (Inl (arithmetic [unboundedRight, unboundedAt, beforeUnbounded]))) (x settled =>
                if here: x = variable then
                  Void.impossible (Option.noneNotSome _ (Eq.trans c.flipped (rewrite <- here then settled)))
                else
                  Eq.trans (countOthers store bounded variable (Within kept) byComputing byComputing x here) settled))

--| The count `removeNewly`'s new domain gives: what is left of the declared values.
theorem countGone ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v)
    (most: Bool) (all gone: Set d)
    (subset: gone ⊆ all)
    (vx: store.values variable = Among all)
    (values: next.values = store.values)
    (domains: next.domains = store.domains.insert variable (goneDomain most all gone)):
    next.count variable = Some (all.size - gone.size) :=
  let sizes := Set.sizeDifferenceSubset all gone subset
  match most with
    | True =>
      rewrite domains, Map.getInsert variable (Within (all.difference gone)) store.domains then
        Eq.cong Some (arithmetic [sizes])
    | False => rewrite domains, Map.getInsert variable (Excluding gone) store.domains, values, vx

--| Removing values from a variable declared `Among all`: as `narrowCounted`, with the removed
--| values new ones, disjoint from those removed before.
--| Sums for `removeNewlyCounted`, over plain numbers so `arithmetic` never reads the store.
theorem countKept ∀ (total sumBefore sumAfter atBefore atAfter: Nat)
    (right: total = sumBefore)
    (sums: sumAfter + atBefore = sumBefore + atAfter)
    (b: atBefore = 0)
    (a: atAfter = 0):
    total = sumAfter :=
  arithmetic [right, sums, b, a]

theorem countShrunk ∀ (size sumBefore sumAfter atBefore atAfter allN removedN newlyN goneN leftN: Nat)
    (right: size = sumBefore)
    (sums: sumAfter + atBefore = sumBefore + atAfter)
    (b: atBefore = allN - removedN)
    (a: atAfter = allN - goneN)
    (at: atBefore ≤ sumBefore)
    (gone: goneN = removedN + newlyN)
    (left: leftN + removedN = allN)
    (most: newlyN ≤ leftN):
    size - newlyN = sumAfter :=
  arithmetic [right, sums, b, a, at, gone, left, most]

theorem countShrinks ∀ (size sumBefore atBefore allN removedN newlyN leftN: Nat)
    (right: size = sumBefore)
    (at: atBefore ≤ sumBefore)
    (b: atBefore = allN - removedN)
    (positive: 1 ≤ newlyN)
    (left: leftN + removedN = allN)
    (most: newlyN ≤ leftN):
    size - newlyN < size :=
  arithmetic [right, at, b, positive, left, most]

theorem lastValueLeft ∀ (allN removedN newlyN leftN: Nat)
    (one: allN - removedN = 1)
    (left: leftN + removedN = allN)
    (most: newlyN ≤ leftN)
    (positive: 1 ≤ newlyN):
    removedN + newlyN = allN :=
  arithmetic [one, left, most, positive]

theorem sizeOfSome ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (n: Nat)
    (counted: store.count x = Some n):
    sizeOf store x = n :=
  rewrite counted

theorem unboundedOfSome ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (n: Nat)
    (counted: store.count x = Some n):
    unboundedOf store x = 0 :=
  rewrite counted

--| The counters after `removeNewly` takes some values away and some are left.
theorem removeNewlyShrunkCounted ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v)
    (newly removed all: Set d) (counted: store.Counted)
    (member: variable ∈ store.variables)
    (vx: store.values variable = Among all)
    (subset: removed ⊆ all)
    (newlyIn: ∀ (value ∈ newly) => value ∈ all ∧ Set.contains removed value = False)
    (before: store.count variable = Some (all.size - removed.size))
    (e: newly.isEmpty = False)
    (s: (removed.size + newly.size == all.size) = False)
    (madeNext: next
      = { store |
        domains = store.domains.insert variable
          (goneDomain ((removed ∪ newly).size * 2 >= all.size) all (removed ∪ newly)),
        size = store.size - newly.size
      }):
    next.Counted ∧ (next = store ∨ Store.Smaller next store) ∧ store.KeepsSettled next :=
  let (unboundedRight, sizeRight) := counted
  let (held, inNewly) := Set.memOfNotEmpty newly e
  let atLeast := Set.sizePositive newly held inNewly
  let gone := removed ∪ newly
  let goneSize: gone.size = removed.size + newly.size := Set.sizeUnionDisjoint removed newly (key inRemoved =>
    match c: newly.contains key with
      | False => byComputing
      | True => Void.impossible (Bool.falseNotTrue (Eq.trans (newlyIn key c).right.flipped inRemoved)))
  let goneIn: gone ⊆ all := key inGone =>
    match (Set.containsUnionIff removed key newly).forward inGone with
      | Inl old => subset key old
      | Inr new => (newlyIn key new).left
  let left := Set.sizeDifferenceSubset all removed subset
  let newlyLeft: newly ⊆ all.difference removed := key inN =>
    (Set.containsDifferenceIff all key removed).backward (Both (newlyIn key inN).left (newlyIn key inN).right)
  let atMost := Set.sizeSubset (all.difference removed) newly newlyLeft
  let most := gone.size * 2 >= all.size
  let shrunk: Store v d :=
    { store | domains = store.domains.insert variable (goneDomain most all gone), size = store.size - newly.size }
  let made: shrunk = next := madeNext.flipped
  let (unboundedSums, sizeSums) :=
    countedUpdate store shrunk variable member byComputing
      (countOthers store shrunk variable (goneDomain most all gone) byComputing byComputing)
  let nowLeft: shrunk.count variable = Some (all.size - gone.size) :=
    countGone store shrunk variable most all gone goneIn vx byComputing byComputing
  let sizeAt :=
    List.memLeSumBy
      (sizeOf store)
      store.variables.toList
      variable
      ((Set.memToList store.variables variable).backward member)
  let beforeSize: sizeOf store variable = all.size - removed.size := sizeOfSome store variable _ before
  let beforeUnbounded: unboundedOf store variable = 0 := unboundedOfSome store variable _ before
  let afterSize: sizeOf shrunk variable = all.size - gone.size := sizeOfSome shrunk variable _ nowLeft
  let afterUnbounded: unboundedOf shrunk variable = 0 := unboundedOfSome shrunk variable _ nowLeft
  rewrite <- made then
    Both
      (Both
        (countKept _ _ _ _ _ unboundedRight unboundedSums beforeUnbounded afterUnbounded)
        (countShrunk _ _ _ _ _ _ _ _ _ _ sizeRight sizeSums beforeSize afterSize sizeAt goneSize left atMost))
      (Both
        (Inr (Inr (Both byComputing (countShrinks _ _ _ _ _ _ _ sizeRight sizeAt beforeSize atLeast left atMost))))
        (x settled =>
          if here: x = variable then
            let one: all.size - removed.size = 1 :=
              Option.someInjective (Eq.trans before.flipped (rewrite <- here then settled))
            Void.impossible (Nat.equalFalse _ _ s (lastValueLeft _ _ _ _ one left atMost atLeast))
          else
            Eq.trans
              (countOthers store shrunk variable (goneDomain most all gone) byComputing byComputing x here)
              settled))

theorem removeNewlyCounted ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v)
    (newly removed all: Set d) (counted: store.Counted)
    (member: variable ∈ store.variables)
    (vx: store.values variable = Among all)
    (subset: removed ⊆ all)
    (newlyIn: ∀ (value ∈ newly) => value ∈ all ∧ Set.contains removed value = False)
    (before: store.count variable = Some (all.size - removed.size))
    (removing: removeNewly store variable newly removed all = Some next):
    next.Counted ∧ (next = store ∨ Store.Smaller next store) ∧ store.KeepsSettled next :=
  let picked := Eq.trans (removeNewlyPicks store variable newly removed all).flipped removing
  match removeNewlyCases _ _ store next variable newly removed all picked with
    | Inl (_, same) => rewrite same then Both counted (Both (Inl byComputing) (x settled => settled))
    | Inr (e, s, madeNext) =>
      removeNewlyShrunkCounted store next variable newly removed all counted member vx subset newlyIn before e s
          madeNext
--| Every pruning keeps the counters right, and leaves the store as it was or lowers them.
theorem Store.applyCounted ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (wf: Store.WellFormed v d store) (counted: store.Counted)
    (applied: store.apply p = Some next):
    next.Counted ∧ (next = store ∨ Store.Smaller next store) ∧ store.KeepsSettled next :=
  let unchanged: (store = next) → next.Counted ∧ (next = store ∨ Store.Smaller next store) ∧ store.KeepsSettled next :=
    same => rewrite <- same then Both counted (Both (Inl byComputing) (x settled => settled))
  match p with
    | Keep variable values =>
      match m: variable ∈ store.variables with
        | True =>
          narrowCounted store next variable
            (values.filter (store.allows variable))
            wf
            counted
            m
            (key held => ((Set.containsFilterIff values key (store.allows variable)).forward held).right)
            applied
        | False => unchanged (Option.someInjective applied)
    | KeepWhere variable keep =>
      match found: store.candidates variable with
        | Some candidates =>
          match m: variable ∈ store.variables with
            | True =>
              narrowCounted store next variable
                (candidates.filter keep)
                wf
                counted
                m
                (key held =>
                  allowsOfCandidates store variable candidates key found
                    ((Set.containsFilterIff candidates key keep).forward held).left)
                applied
            | False => unchanged (Option.someInjective applied)
        | None => unchanged (Option.someInjective applied)
    | Remove variable values =>
      match m: variable ∈ store.variables with
        | False => unchanged (Option.someInjective applied)
        | True =>
          match some: values.any (store.allows variable) with
            | False => unchanged (Option.someInjective applied)
            | True =>
              match dx: store.domains.get variable, vx: store.values variable with
                | Some (Within candidates), _ =>
                  narrowCounted store next variable
                    (candidates.difference values)
                    wf
                    counted
                    m
                    (key held =>
                      allowsWithin store variable candidates key dx
                        ((Set.containsDifferenceIff candidates key values).forward held).left)
                    applied
                | Some (Excluding removed), Among all =>
                  let (declaredAll, isDeclared, subset) := wf.excludingDeclared variable removed dx
                  let same: declaredAll = all := amongInjective (Eq.trans isDeclared.flipped vx)
                  let newly := values.filter (value => value ∈ all && value ∉ removed)
                  removeNewlyCounted store next variable newly removed all counted m vx
                    (rewrite <- same then subset)
                    (key held =>
                      let condition :=
                        ((Set.containsFilterIff values key (value => value ∈ all && value ∉ removed)).forward
                            held).right
                      Both (Bool.andLeft condition) (Bool.notTrue _ (Bool.andRight condition)))
                    (rewrite dx, vx)
                    applied
                | None, Among all =>
                  let newly := values.filter (value => value ∈ all && value ∉ Set.empty)
                  removeNewlyCounted store next variable newly Set.empty all counted m vx
                    (key held => Void.impossible (Bool.falseNotTrue held))
                    (key held =>
                      let condition :=
                        ((Set.containsFilterIff values key (value => value ∈ all && value ∉ Set.empty)).forward
                            held).right
                      Both (Bool.andLeft condition) byComputing)
                    (rewrite dx, vx)
                    applied
                | _, Unrestricted => unchanged (Option.someInjective applied)

--| A run of prunings keeps the counters right, and leaves the store as it was or lowers them.
theorem applyAllFromCounted ∀ [auto ordV: Ord v] [auto ordD: Ord d] (prunings: List (Pruning v d))
    (current next: Store v d) (narrowed after: List v)
    (wf: Store.WellFormed v d current) (counted: current.Counted)
    (done: prunings.foldLeft (Ok (current, narrowed)) applyStep = Ok (next, after)):
    next.Counted ∧ (next = current ∨ Store.Smaller next current) ∧ current.KeepsSettled next :=
  match prunings with
    | [] =>
      let same: current = next := Eq.cong Pair.fst (Result.okInjective done)
      rewrite <- same then Both counted (Both (Inl byComputing) (x settled => settled))
    | [p, ..rest] =>
      match applied: current.apply p with
        | None => Void.impossible (Result.errNotOk (Eq.trans (applyStepErr rest p.variable).flipped done))
        | Some stepped =>
          let (countedStepped, stepOrder, stepKeeps) := Store.applyCounted current stepped p wf counted applied
          let (countedNext, restOrder, restKeeps) :=
            applyAllFromCounted rest stepped next _ after
              (Store.applyWellFormed current stepped p wf applied)
              countedStepped
              done
          Both countedNext
            (Both (smallerTrans next stepped current restOrder stepOrder) (x settled =>
              restKeeps x (stepKeeps x settled)))

theorem Store.applyAllCounted ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v)
    (wf: Store.WellFormed v d store) (counted: store.Counted)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    next.Counted ∧ (next = store ∨ Store.Smaller next store) ∧ store.KeepsSettled next :=
  applyAllFromCounted prunings store next [] narrowed wf counted applied
