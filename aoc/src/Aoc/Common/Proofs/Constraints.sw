--| Facts about the constraint solver's store (`Aoc.Common.Constraints`): what an assignment within
--| the store is, that prunings keep the store well formed, that a pruning permitting an assignment
--| keeps it within the store, and that a settled variable's value is every admitted assignment's.
--| Statements from docs/reviews/constraint-solver-proofs.md, section 1.

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bool, Eq, List, Map, Nat, Option, Result, Set, Void)

--| "Within the store": exactly the store's variables, each at an allowed value.
def Store.Admits [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d): Prop :=
  (∀ (x: v) => x ∈ store.variables → ∃ (value: d) => a.get x = Some value ∧ store.allows x value)
    ∧ (∀ (x: v) => x ∉ store.variables → a.get x = None)

--| Whether the pruning leaves `value` among its variable's candidates.
def Pruning.keeps [auto ordD: Ord d] (pruning: Pruning v d) (value: d): Bool := match pruning with
  | Remove _ values => value ∉ values
  | Keep _ values => value ∈ values
  | KeepWhere _ keep => keep value

--| The pruning keeps the value `a` gives its variable, when that is one of the store's variables.
def Pruning.Permits [auto ordV: Ord v] [auto ordD: Ord d] (pruning: Pruning v d) (store: Store v d) (a: Assignment v d):
    Prop :=
  pruning.variable ∈ store.variables → ∀ (value: d) => a.get pruning.variable = Some value → pruning.keeps value

--| `allows` reads only the variable's domain and declared values.
theorem allowsSame ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (x: v) (value: d)
    (domain: next.domains.get x = store.domains.get x)
    (values: next.values = store.values):
    next.allows x value = store.allows x value :=
  rewrite domain, values

--| A value a well-formed store allows is among the declared ones.
theorem allowsDeclared ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (value: d) (all: Set d)
    (wf: Store.WellFormed v d store)
    (declared: store.values x = Among all) (allowed: store.allows x value):
    value ∈ all :=
  match dx: store.domains.get x with
    | Some (Within cs) => wf.withinDeclared x cs all dx declared value allowed
    | Some (Excluding removed) => Bool.andLeft (rewrite declared at allowed then allowed)
    | None => rewrite declared at allowed then allowed

theorem amongInjective ∀ [auto ordD: Ord d] [a b: Set d] (same: Among a = Among b): a = b := cases

--| What `Store.value` gives for a variable with candidates `s`, `n` of them.
theorem settledOne ∀ [auto ord: Ord k] (s: Set k) (n: Nat) (value: k)
    (settled: (if Some n == Some 1 then s.min else None) = Some value):
    n = 1 ∧ s.min = Some value :=
  match one: Nat.equal n 1 with | True => (Nat.equalSound n 1 one, settled)

--| A settled variable's value is every admitted assignment's value. By cases on the domain: the
--| candidates are a set of one (for `Excluding`, because well-formedness makes `removed` a subset
--| of the declared values), and the assignment's value is allowed, so among them.
theorem Store.valueAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d)
    (x: v) (value: d)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (declared: x ∈ store.variables)
    (settled: store.value x = Some value):
    a.get x = Some value :=
  let (given, got, allowed) := within.left x declared
  match dx: store.domains.get x, vx: store.values x with
    | Some (Within cs), _ =>
      let (one, least) := settledOne cs cs.size value settled
      rewrite got, Set.sizeOneOnlyMin cs value given one least allowed
    | Some (Excluding removed), Among all =>
      let (one, least) := settledOne (all.difference removed) (all.size - removed.size) value settled
      let (declaredAll, isDeclared, subset) := wf.excludingDeclared x removed dx
      let same: declaredAll = all := amongInjective (Eq.trans isDeclared.flipped vx)
      let sizes := Set.sizeDifferenceSubset all removed (rewrite <- same then subset)
      let left: given ∈ all.difference removed :=
        (Set.containsDifferenceIff all given removed).backward
          (Both (Bool.andLeft allowed) (Bool.notTrue _ (Bool.andRight allowed)))
      rewrite got, Set.sizeOneOnlyMin (all.difference removed) value given arithmetic least left
    | None, Among all =>
      let (one, least) := settledOne all all.size value settled
      rewrite got, Set.sizeOneOnlyMin all value given one least allowed

--| A store that differs from a well-formed one only in a variable's domain, which fits the
--| variable's declared values, is well formed: at the variable by the fits, elsewhere as before.
theorem wellFormedUpdate ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (variable: v) (domain: Domain d)
    (wf: Store.WellFormed v d store)
    (member: variable ∈ store.variables)
    (values: next.values = store.values)
    (variables: next.variables = store.variables)
    (domains: next.domains = store.domains.insert variable domain)
    (withinFits: ∀ (cs all: Set d) => domain = Within cs → store.values variable = Among all → cs ⊆ all)
    (excludingFits: ∀ (removed: Set d) => domain = Excluding removed
      → ∃ (all: Set d) => store.values variable = Among all ∧ removed ⊆ all):
    Store.WellFormed v d next :=
  {
    withinDeclared = (x cs all got declared =>
      let declaredBefore: store.values x = Among all := rewrite values at declared then declared
      if same: x = variable then
        let there: Some domain = Some (Within cs) := rewrite domains, same, Map.getInsert at got then got
        withinFits cs all (Option.someInjective there) (rewrite <- same then declaredBefore)
      else
        wf.withinDeclared x cs all
          (rewrite domains, Map.getInsertOther variable domain x same at got then got)
          declaredBefore),
    excludingDeclared = (x removed got =>
      if same: x = variable then
        let there: Some domain = Some (Excluding removed) := rewrite domains, same, Map.getInsert at got then got
        rewrite values, same then excludingFits removed (Option.someInjective there)
      else
        rewrite values then
          wf.excludingDeclared x removed (rewrite domains, Map.getInsertOther variable domain x same at got then got)),
    onlyVariables = (x out =>
      let outBefore: x ∉ store.variables := rewrite variables at out then out
      if same: x = variable then Void.impossible (outBefore (rewrite same then member))
      else rewrite domains, Map.getInsertOther variable domain x same then wf.onlyVariables x outBefore)
  }

--| A store that differs only in a variable's domain, which allows that variable's value in `a`,
--| still admits `a`.
theorem admitsUpdate ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v) (domain: Domain d)
    (a: Assignment v d) (within: store.Admits a)
    (values: next.values = store.values)
    (variables: next.variables = store.variables)
    (domains: next.domains = store.domains.insert variable domain)
    (allowedThere: ∀ (value: d) => a.get variable = Some value → next.allows variable value):
    next.Admits a :=
  (
    x member =>
      let (value, got, allowed) := within.left x (rewrite variables at member then member)
      if same: x = variable then (value, got, rewrite same then allowedThere value (rewrite same at got then got))
      else
        let unchanged: next.domains.get x = store.domains.get x :=
          rewrite domains, Map.getInsertOther variable domain x same
        (value, got, rewrite allowsSame store next x value unchanged values then allowed),
    x out => within.right x (rewrite variables at out then out)
  )

--| What `narrowTo` makes: the store as it was, or with the variable's domain the kept values.
theorem narrowToShape ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v) (kept: Set d)
    (narrowed: Store.apply.narrowTo store variable kept = Some next):
    next = store
      ∨ next.values = store.values
        ∧ next.variables = store.variables
        ∧ next.domains = store.domains.insert variable (Within kept) :=
  match e: kept.isEmpty with
    | False =>
      match c: store.count variable with
        | Some before =>
          match s: Nat.equal kept.size before with
            | True => Inl (Option.someInjective narrowed).flipped
            | False =>
              let same := Option.someInjective narrowed
              Inr (rewrite <- same then (byComputing, byComputing, byComputing))
        | None =>
          let same := Option.someInjective narrowed
          Inr (rewrite <- same then (byComputing, byComputing, byComputing))

--| `narrowTo` keeping a value succeeds.
theorem narrowToSome ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v) (kept: Set d) (value: d)
    (held: value ∈ kept):
    ∃ (next: Store v d) => Store.apply.narrowTo store variable kept = Some next :=
  let notEmpty := Set.notEmptyOfMem kept value held
  match c: store.count variable with
    | Some before =>
      match s: Nat.equal kept.size before with
        | True => (store, rewrite notEmpty)
        | False => (
          { store | domains = store.domains.insert variable (Within kept), size = store.size - (before - kept.size) },
          rewrite notEmpty
        )
    | None => (
      { store |
        domains = store.domains.insert variable (Within kept),
        unbounded = store.unbounded - 1,
        size = store.size + kept.size
      },
      rewrite notEmpty
    )

theorem withinInjective ∀ [auto ordD: Ord d] [a b: Set d] (same: Within a = Within b): a = b := cases

theorem excludingInjective ∀ [auto ordD: Ord d] [a b: Set d] (same: Excluding a = Excluding b): a = b := cases

theorem withinNotExcluding ∀ [auto ordD: Ord d] [a b: Set d] (same: Within a = Excluding b): Void := cases

--| What `Store.apply` does to rule out `newly` for a variable declared `Among all`, `removed`
--| already ruled out.
def removeNewly [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v) (newly removed all: Set d):
    Option (Store v d) :=
  if newly.isEmpty then Some store
  else if removed.size + newly.size == all.size then None
  else
    let gone := removed ∪ newly
    let domain := if gone.size * 2 >= all.size then Within (all.difference gone) else Excluding gone
    Some { store | domains = store.domains.insert variable domain, size = store.size - newly.size }

--| What `Store.apply` does to remove `values` from a variable declared `Among all`. It computes to
--| the same term as `apply`'s arm, so a fact about that arm is one about this, and an edit to the
--| arm stops the proofs below checking.
def removeAmong [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v) (values removed all: Set d):
    Option (Store v d) :=
  removeNewly store variable (values.filter (value => value ∈ all && value ∉ removed)) removed all

--| The domain `removeNewly` chooses, by whether most values are gone.
def goneDomain [auto ordD: Ord d] (most: Bool) (all gone: Set d): Domain d :=
  if most then Within (all.difference gone) else Excluding gone

--| `removeNewly` with its two tests, whether anything is new and whether nothing would be left, as
--| arguments: a proof can split on them without computing the set operations they read.
def removeNewlyPick [auto ordV: Ord v] [auto ordD: Ord d] (empty full: Bool) (store: Store v d)
    (variable: v) (newly removed all: Set d):
    Option (Store v d) :=
  if empty then Some store
  else if full then None
  else
    let gone := removed ∪ newly
    let domain := if gone.size * 2 >= all.size then Within (all.difference gone) else Excluding gone
    Some { store | domains = store.domains.insert variable domain, size = store.size - newly.size }

theorem removeNewlyPicks ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (variable: v) (newly removed all: Set d):
    removeNewly store variable newly removed all
      = removeNewlyPick newly.isEmpty (removed.size + newly.size == all.size) store variable newly removed all :=
  byComputing

--| What `removeNewly` gives, by its two tests.
theorem removeNewlyCases ∀ [auto ordV: Ord v] [auto ordD: Ord d] (empty full: Bool) (store next: Store v d)
    (variable: v) (newly removed all: Set d)
    (removing: removeNewlyPick empty full store variable newly removed all = Some next):
    (empty = True ∧ next = store)
      ∨ (empty = False
        ∧ full = False
        ∧ next
          = { store |
            domains = store.domains.insert variable
              (goneDomain ((removed ∪ newly).size * 2 >= all.size) all (removed ∪ newly)),
            size = store.size - newly.size
          }) :=
  match empty, full with
    | True, _ => Inl (byComputing, (Option.someInjective removing).flipped)
    | False, False => Inr (byComputing, byComputing, (Option.someInjective removing).flipped)

theorem removeNewlyShape ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (variable: v) (newly removed all: Set d)
    (removing: removeNewly store variable newly removed all = Some next):
    next = store
      ∨ ∃ (most: Bool) => next.values = store.values
        ∧ next.variables = store.variables
        ∧ next.domains = store.domains.insert variable (goneDomain most all (removed ∪ newly)) :=
  let picked := Eq.trans (removeNewlyPicks store variable newly removed all).flipped removing
  match removeNewlyCases _ _ store next variable newly removed all picked with
    | Inl (_, same) => Inl same
    | Inr (_, _, made) =>
      Inr ((removed ∪ newly).size * 2 >= all.size, rewrite made then (byComputing, byComputing, byComputing))

--| The domain `removeNewly` chooses fits the declared values.
theorem goneFits ∀ [auto ordD: Ord d] (most: Bool) (all gone: Set d) (values: Values d)
    (declared: values = Among all)
    (goneDeclared: gone ⊆ all):
    (∀ (cs all2: Set d) => goneDomain most all gone = Within cs → values = Among all2 → cs ⊆ all2)
      ∧ (∀ (removed: Set d) => goneDomain most all gone = Excluding removed
        → ∃ (all2: Set d) => values = Among all2 ∧ removed ⊆ all2) :=
  match most with
    | True => (
      cs all2 isWithin declared2 =>
        let kept: all.difference gone = cs := withinInjective isWithin
        let sameAll: all = all2 := amongInjective (Eq.trans declared.flipped declared2)
        rewrite <- kept, <- sameAll then (key held => ((Set.containsDifferenceIff all key gone).forward held).left),
      removed isExcluding => Void.impossible (withinNotExcluding isExcluding)
    )
    | False => (
      cs all2 isWithin _ => Void.impossible (withinNotExcluding isWithin.flipped),
      removed isExcluding => (all, declared, rewrite <- excludingInjective isExcluding then goneDeclared)
    )

theorem removeNewlyWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (variable: v) (newly removed all: Set d)
    (wf: Store.WellFormed v d store)
    (member: variable ∈ store.variables)
    (declared: store.values variable = Among all)
    (removedDeclared: removed ⊆ all)
    (newlyDeclared: newly ⊆ all)
    (removing: removeNewly store variable newly removed all = Some next):
    Store.WellFormed v d next :=
  match removeNewlyShape store next variable newly removed all removing with
    | Inl same => rewrite same then wf
    | Inr (most, values, variables, domains) =>
      let goneDeclared := Set.unionSubset removed newly all removedDeclared newlyDeclared
      let (withinFits, excludingFits) :=
        goneFits most all (removed ∪ newly) (store.values variable) declared goneDeclared
      wellFormedUpdate store next variable
        (goneDomain most all (removed ∪ newly))
        wf
        member
        values
        variables
        domains
        withinFits
        excludingFits

theorem removeAmongWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (variable: v) (values removed all: Set d)
    (wf: Store.WellFormed v d store)
    (member: variable ∈ store.variables)
    (declared: store.values variable = Among all)
    (removedDeclared: removed ⊆ all)
    (removing: removeAmong store variable values removed all = Some next):
    Store.WellFormed v d next :=
  removeNewlyWellFormed store next variable
    (values.filter (value => value ∈ all && value ∉ removed))
    removed
    all
    wf
    member
    declared
    removedDeclared
    (key held =>
      Bool.andLeft ((Set.containsFilterIff values key (value => value ∈ all && value ∉ removed)).forward held).right)
    removing

--| A value among a variable's candidates is allowed.
theorem allowsOfCandidates ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v)
    (candidates: Set d) (value: d)
    (found: store.candidates x = Some candidates)
    (held: value ∈ candidates):
    store.allows x value :=
  match dx: store.domains.get x, vx: store.values x with
    | Some (Within cs), _ => rewrite Option.someInjective found then held
    | Some (Excluding removed), Among all =>
      let (inAll, outRemoved) :=
        (Set.containsDifferenceIff all value removed).forward (rewrite Option.someInjective found then held)
      Bool.andIntro inAll (Bool.notOfFalse _ outRemoved)
    | None, Among all => rewrite Option.someInjective found then held

--| `narrowTo` keeps a store well formed when what it keeps is among the declared values.
theorem narrowWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v) (kept: Set d)
    (wf: Store.WellFormed v d store)
    (member: variable ∈ store.variables)
    (fits: ∀ (all: Set d) => store.values variable = Among all → kept ⊆ all)
    (narrowed: Store.apply.narrowTo store variable kept = Some next):
    Store.WellFormed v d next :=
  match narrowToShape store next variable kept narrowed with
    | Inl same => rewrite same then wf
    | Inr (values, variables, domains) =>
      wellFormedUpdate store next variable
        (Within kept)
        wf
        member
        values
        variables
        domains
        (cs all isWithin declared => rewrite <- withinInjective isWithin then fits all declared)
        (removed isExcluding => Void.impossible (withinNotExcluding isExcluding))

--| Prunings keep a store well formed. By cases on the pruning and on what `apply` does with it:
--| it returns the store, or changes one variable's domain to values that are allowed (so declared,
--| by `allowsDeclared`), or to `removeAmong`'s choice, which stays within the declared values.
theorem Store.applyWellFormed ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (wf: Store.WellFormed v d store)
    (applied: store.apply p = Some next):
    Store.WellFormed v d next :=
  match p with
    | Keep variable values =>
      match m: variable ∈ store.variables with
        | True =>
          narrowWellFormed store next variable
            (values.filter (store.allows variable))
            wf
            m
            (all declared key held =>
              allowsDeclared store variable key all wf declared
                ((Set.containsFilterIff values key (store.allows variable)).forward held).right)
            applied
        | False => rewrite <- Option.someInjective applied then wf
    | KeepWhere variable keep =>
      match found: store.candidates variable with
        | Some candidates =>
          match m: variable ∈ store.variables with
            | True =>
              narrowWellFormed store next variable
                (candidates.filter keep)
                wf
                m
                (all declared key held =>
                  let inCandidates := ((Set.containsFilterIff candidates key keep).forward held).left
                  allowsDeclared store variable key all wf declared
                    (allowsOfCandidates store variable candidates key found inCandidates))
                applied
            | False => rewrite <- Option.someInjective applied then wf
        | None => rewrite <- Option.someInjective applied then wf
    | Remove variable values =>
      match m: variable ∈ store.variables with
        | False => rewrite <- Option.someInjective applied then wf
        | True =>
          match some: values.any (store.allows variable) with
            | False => rewrite <- Option.someInjective applied then wf
            | True =>
              match dx: store.domains.get variable, vx: store.values variable with
                | Some (Within candidates), _ =>
                  narrowWellFormed store next variable
                    (candidates.difference values)
                    wf
                    m
                    (all declared key held =>
                      wf.withinDeclared variable candidates all dx declared key
                        ((Set.containsDifferenceIff candidates key values).forward held).left)
                    applied
                | Some (Excluding removed), Among all =>
                  let (declaredAll, isDeclared, subset) := wf.excludingDeclared variable removed dx
                  let same: declaredAll = all := amongInjective (Eq.trans isDeclared.flipped vx)
                  removeAmongWellFormed store next variable values removed all wf m vx
                    (rewrite <- same then subset)
                    applied
                | None, Among all =>
                  removeAmongWellFormed store next variable values Set.empty all wf m vx
                    (key held => Void.impossible (Bool.falseNotTrue held))
                    applied
                | _, Unrestricted => rewrite <- Option.someInjective applied then wf

--| An allowed value is among the variable's candidates.
theorem candidatesOfAllows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v)
    (candidates: Set d) (value: d)
    (found: store.candidates x = Some candidates) (allowed: store.allows x value):
    value ∈ candidates :=
  match dx: store.domains.get x, vx: store.values x with
    | Some (Within cs), _ => rewrite <- Option.someInjective found then allowed
    | Some (Excluding removed), Among all =>
      rewrite <- Option.someInjective found then
        (Set.containsDifferenceIff all value removed).backward
          (Both (Bool.andLeft allowed) (Bool.notTrue _ (Bool.andRight allowed)))
    | None, Among all => rewrite <- Option.someInjective found then allowed

theorem allowsWithin ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (kept: Set d) (value: d)
    (there: store.domains.get x = Some (Within kept))
    (held: value ∈ kept):
    store.allows x value :=
  rewrite there then held

--| `narrowTo` keeping the value `a` gives the variable keeps `a` within the store.
theorem narrowAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v) (kept: Set d)
    (a: Assignment v d) (value: d) (within: store.Admits a)
    (got: a.get variable = Some value)
    (held: value ∈ kept):
    ∃ (next: Store v d) => Store.apply.narrowTo store variable kept = Some next ∧ next.Admits a :=
  let (next, narrowed) := narrowToSome store variable kept value held
  match narrowToShape store next variable kept narrowed with
    | Inl same => (next, narrowed, rewrite same then within)
    | Inr (values, variables, domains) =>
      let there: next.domains.get variable = Some (Within kept) := rewrite domains, Map.getInsert
      (
        next,
        narrowed,
        admitsUpdate store next variable (Within kept) a within values variables domains (other gotOther =>
          let same: value = other := Option.someInjective (Eq.trans got.flipped gotOther)
          allowsWithin next variable kept other there (rewrite <- same then held))
      )

--| The domain `removeNewly` chooses allows a value declared and not gone.
theorem goneAllows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (most: Bool)
    (all gone: Set d) (value: d)
    (there: store.domains.get x = Some (goneDomain most all gone))
    (declared: store.values x = Among all)
    (inAll: value ∈ all)
    (notGone: gone.contains value = False):
    store.allows x value :=
  match most with
    | True => rewrite there then (Set.containsDifferenceIff all value gone).backward (Both inAll notGone)
    | False => rewrite there, declared then Bool.andIntro inAll (Bool.notOfFalse _ notGone)

--| Ruling out values the assignment doesn't take keeps it within the store: some value is left, so
--| the store doesn't fail. By counting: `removed` and `newly` are apart, within `all`, and miss
--| the assignment's value.
theorem removeNewlyPickAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (empty full: Bool) (store: Store v d)
    (variable: v) (newly removed all: Set d) (a: Assignment v d) (value: d) (within: store.Admits a)
    (declared: store.values variable = Among all)
    (removedDeclared: removed ⊆ all)
    (newlyDeclared: newly ⊆ all)
    (newlyFresh: ∀ (key ∈ newly) => removed.contains key = False)
    (got: a.get variable = Some value)
    (inAll: value ∈ all)
    (notRemoved: removed.contains value = False)
    (notNewly: newly.contains value = False)
    (emptyIs: newly.isEmpty = empty)
    (fullIs: (removed.size + newly.size == all.size) = full):
    ∃ (next: Store v d) => removeNewlyPick empty full store variable newly removed all = Some next ∧ next.Admits a :=
  match empty with
    | True => (store, byComputing, within)
    | False =>
      let disjoint := (key: d) (inRemoved: key ∈ removed) =>
        Bool.falseOfNotTrue _ (inNewly => Bool.falseNotTrue (Eq.trans (newlyFresh key inNewly).flipped inRemoved))
      let gone := removed ∪ newly
      let notGone: gone.contains value = False := rewrite Set.containsUnion removed value newly, notRemoved, notNewly
      let goneBelow: gone ⊆ all.remove value := key held =>
        if same: key = value then
          Void.impossible (Bool.falseNotTrue (Eq.trans notGone.flipped (rewrite <- same then held)))
        else
          rewrite Set.containsRemoveOther all value key same then
            match (Set.containsUnionIff removed key newly).forward held with
              | Inl inRemoved => removedDeclared key inRemoved
              | Inr inNewly => newlyDeclared key inNewly
      let sizes: removed.size + newly.size < all.size :=
        arithmetic [
          Set.sizeUnionDisjoint removed newly disjoint,
          Set.sizeSubset (all.remove value) gone goneBelow,
          Set.sizeRemovePresent all value inAll,
          Set.sizePositive all value inAll
        ]
      match full with
        | True => Void.impossible (arithmetic [Nat.equalSound _ _ fullIs])
        | False =>
          let most := gone.size * 2 >= all.size
          let next: Store v d := { store |
            domains = store.domains.insert variable (goneDomain most all gone),
            size = store.size - newly.size
          }
          let there: next.domains.get variable = Some (goneDomain most all gone) :=
            Map.getInsert variable _ store.domains
          (
            next,
            byComputing,
            admitsUpdate store next variable
              (goneDomain most all gone)
              a
              within
              byComputing
              byComputing
              byComputing
              (other gotOther =>
                let same: value = other := Option.someInjective (Eq.trans got.flipped gotOther)
                rewrite <- same then goneAllows next variable most all gone value there declared inAll notGone)
          )

theorem removeNewlyAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v)
    (newly removed all: Set d) (a: Assignment v d) (value: d) (within: store.Admits a)
    (declared: store.values variable = Among all)
    (removedDeclared: removed ⊆ all)
    (newlyDeclared: newly ⊆ all)
    (newlyFresh: ∀ (key ∈ newly) => removed.contains key = False)
    (got: a.get variable = Some value)
    (inAll: value ∈ all)
    (notRemoved: removed.contains value = False)
    (notNewly: newly.contains value = False):
    ∃ (next: Store v d) => removeNewly store variable newly removed all = Some next ∧ next.Admits a :=
  let (next, picked, admits) :=
    removeNewlyPickAdmits _ _ store variable newly removed all a value within declared removedDeclared newlyDeclared
        newlyFresh got inAll notRemoved notNewly byComputing byComputing
  (next, Eq.trans (removeNewlyPicks store variable newly removed all) picked, admits)

theorem removeAmongAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variable: v)
    (values removed all: Set d) (a: Assignment v d) (value: d) (within: store.Admits a)
    (declared: store.values variable = Among all)
    (removedDeclared: removed ⊆ all)
    (got: a.get variable = Some value)
    (inAll: value ∈ all)
    (notRemoved: removed.contains value = False)
    (kept: values.contains value = False):
    ∃ (next: Store v d) => removeAmong store variable values removed all = Some next ∧ next.Admits a :=
  let isNew := (key: d) => key ∈ all && key ∉ removed
  let newly := values.filter isNew
  let reads := (key: d) (held: key ∈ newly) => (Set.containsFilterIff values key isNew).forward held
  removeNewlyAdmits store variable newly removed all a value within declared removedDeclared
    (key held => Bool.andLeft (reads key held).right)
    (key held => Bool.notTrue _ (Bool.andRight (reads key held).right))
    got
    inAll
    notRemoved
    (Bool.falseOfNotTrue _ (held => Bool.falseNotTrue (Eq.trans kept.flipped (reads value held).left)))

--| A pruning that permits `a` keeps it, and succeeds. By cases on the pruning, as in
--| `Store.applyWellFormed`: the value `a` gives the variable is allowed and permitted, so it is in
--| what `narrowTo` keeps (which is then not empty), or it is left by `removeNewlyAdmits`.
theorem applyAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (p: Pruning v d) (a: Assignment v d)
    (wf: Store.WellFormed v d store)
    (within: store.Admits a) (permits: p.Permits store a):
    ∃ (next: Store v d) => store.apply p = Some next ∧ next.Admits a :=
  match p with
    | Keep variable values =>
      match m: variable ∈ store.variables with
        | True =>
          let (value, got, allowed) := within.left variable m
          narrowAdmits store variable
            (values.filter (store.allows variable))
            a
            value
            within
            got
            ((Set.containsFilterIff values value (store.allows variable)).backward (Both (permits m value got) allowed))
        | False => (store, byComputing, within)
    | KeepWhere variable keep =>
      match found: store.candidates variable with
        | Some candidates =>
          match m: variable ∈ store.variables with
            | True =>
              let (value, got, allowed) := within.left variable m
              let held := candidatesOfAllows store variable candidates value found allowed
              narrowAdmits store variable
                (candidates.filter keep)
                a
                value
                within
                got
                ((Set.containsFilterIff candidates value keep).backward (Both held (permits m value got)))
            | False => (store, byComputing, within)
        | None => (store, byComputing, within)
    | Remove variable values =>
      match m: variable ∈ store.variables with
        | False => (store, byComputing, within)
        | True =>
          let (value, got, allowed) := within.left variable m
          let kept: values.contains value = False := Bool.notTrue _ (permits m value got)
          match some: values.any (store.allows variable) with
            | False => (store, byComputing, within)
            | True =>
              match dx: store.domains.get variable, vx: store.values variable with
                | Some (Within candidates), _ =>
                  narrowAdmits store variable
                    (candidates.difference values)
                    a
                    value
                    within
                    got
                    ((Set.containsDifferenceIff candidates value values).backward (Both allowed kept))
                | Some (Excluding removed), Among all =>
                  let (declaredAll, isDeclared, subset) := wf.excludingDeclared variable removed dx
                  let same: declaredAll = all := amongInjective (Eq.trans isDeclared.flipped vx)
                  removeAmongAdmits store variable values removed all a value within vx
                    (rewrite <- same then subset)
                    got
                    (Bool.andLeft allowed)
                    (Bool.notTrue _ (Bool.andRight allowed))
                    kept
                | None, Among all =>
                  removeAmongAdmits store variable values Set.empty all a value within vx
                    (key held => Void.impossible (Bool.falseNotTrue held))
                    got
                    allowed
                    byComputing
                    kept
                | _, Unrestricted => (store, byComputing, within)

--| A pruning permitted against a store admitting `a` is permitted against any store.
theorem permitsAny ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store current: Store v d) (p: Pruning v d)
    (a: Assignment v d) (within: store.Admits a) (permits: p.Permits store a):
    p.Permits current a :=
  member value got =>
    match m: p.variable ∈ store.variables with
      | True => permits m value got
      | False =>
        let absent := within.right p.variable (held => Bool.falseNotTrue (Eq.trans m.flipped held))
        Void.impossible (Option.someNotNone value (Eq.trans got.flipped absent))

--| `applyAll`'s fold, from any store admitting `a`: by induction on the prunings, each step by
--| `applyAdmits`, with `applyWellFormed` keeping the store well formed for the next.
theorem applyAllFrom ∀ [auto ordV: Ord v] [auto ordD: Ord d] (prunings: List (Pruning v d)) (store current: Store v d)
    (narrowed: List v) (a: Assignment v d)
    (wf: Store.WellFormed v d current)
    (within: current.Admits a)
    (original: store.Admits a) (permits: ∀ (p: Pruning v d) => p ∈ prunings → p.Permits store a):
    ∃ (next: Store v d) (after: List v) => prunings.foldLeft (Ok (current, narrowed)) (acc pruning =>
      acc.flatMap ((current, narrowed) =>
        match current.apply pruning with
          | None => Err pruning.variable
          | Some next =>
            let changed := next.unbounded < current.unbounded || next.size < current.size
            Ok (next, if changed then [pruning.variable, ..narrowed] else narrowed)))
      = Ok (next, after)
      ∧ next.Admits a :=
  match prunings with
    | [] => (current, narrowed, byComputing, within)
    | [p, ..rest] =>
      let (next, applied, nextWithin) :=
        applyAdmits current p a wf within (permitsAny store current p a original (permits p (Inl byComputing)))
      rewrite applied then
        applyAllFrom rest store next _ a
          (Store.applyWellFormed current next p wf applied)
          nextWithin
          original
          (q later => permits q (Inr later))

--| A pruning that permits `a` keeps it. `Pruning.Permits` is trivially true off store.variables.
theorem Store.applyAllAdmits ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (a: Assignment v d)
    (wf: Store.WellFormed v d store)
    (within: store.Admits a) (permits: ∀ (p: Pruning v d) => p ∈ prunings → p.Permits store a):
    ∃ (next: Store v d) (narrowed: List v) => store.applyAll prunings = Ok (next, narrowed) ∧ next.Admits a :=
  applyAllFrom prunings store store [] a wf within within permits
