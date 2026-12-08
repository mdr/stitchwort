--| Facts about search (`Aoc.Common.Constraints`): everything it returns is a solution, it returns
--| each at most once, a limit only truncates, a finished search found every solution, and what
--| `only` concludes. Statements from docs/reviews/constraint-solver-proofs.md, section 1; they build
--| on `Store.applyAllAdmits`, `Store.valueAdmits` and `Propagation.Network.propagateKeeps`.

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bool, Eq, List, Map, Nat, Option, Result, Set, Void)

--| `next` is `store` narrowed: the same variables and declared values, allowing no value `store`
--| doesn't.
def Store.NarrowedTo [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d): Prop :=
  next.values = store.values
    ∧ next.variables = store.variables
    ∧ ∀ (x: v) (value: d) => next.allows x value → store.allows x value

theorem narrowedRefl ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d): store.NarrowedTo store :=
  (byComputing, byComputing, x value allowed => allowed)

theorem narrowedTrans ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second third: Store v d)
    (one: first.NarrowedTo second) (two: second.NarrowedTo third):
    first.NarrowedTo third :=
  let (values1, variables1, allows1) := one
  let (values2, variables2, allows2) := two
  (
    Eq.trans values2 values1,
    Eq.trans variables2 variables1,
    x value allowed => allows1 x value (allows2 x value allowed)
  )

--| A store that differs only in one variable's domain, allowing it no new value, is narrowed.
theorem updateNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v) (domain: Domain d)
    (values: next.values = store.values)
    (variables: next.variables = store.variables)
    (domains: next.domains = store.domains.insert variable domain)
    (fewer: ∀ (value: d) => next.allows variable value → store.allows variable value):
    store.NarrowedTo next :=
  (
    values,
    variables,
    x value allowed =>
      if same: x = variable then rewrite same then fewer value (rewrite same at allowed then allowed)
      else
        let unchanged: next.domains.get x = store.domains.get x :=
          rewrite domains, Map.getInsertOther variable domain x same
        Eq.trans (allowsSame store next x value unchanged values).flipped allowed
  )

--| `narrowTo` keeping only allowed values narrows the store.
theorem narrowNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v)
    (kept: Set d) (fits: ∀ (value: d) => value ∈ kept → store.allows variable value)
    (narrowed: Store.apply.narrowTo store variable kept = Some next):
    store.NarrowedTo next :=
  match narrowToShape store next variable kept narrowed with
    | Inl same => rewrite same then narrowedRefl store
    | Inr (values, variables, domains) =>
      updateNarrows store next variable (Within kept) values variables domains (value allowed =>
        let there: next.domains.get variable = Some (Within kept) := rewrite domains, Map.getInsert
        fits value (rewrite there at allowed then allowed))

--| What the domain `removeNewly` chooses allows: a declared value not gone.
theorem goneReads ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (most: Bool)
    (all gone: Set d) (value: d)
    (there: store.domains.get x = Some (goneDomain most all gone))
    (declared: store.values x = Among all) (allowed: store.allows x value):
    value ∈ all ∧ gone.contains value = False :=
  match most with
    | True => (Set.containsDifferenceIff all value gone).forward (rewrite there at allowed then allowed)
    | False =>
      let both: (value ∈ all && value ∉ gone) = True := rewrite there, declared at allowed then allowed
      (Bool.andLeft both, Bool.notTrue _ (Bool.andRight both))

theorem removeAmongNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (variable: v) (values removed all: Set d)
    (declared: store.values variable = Among all)
    (before: ∀ (value: d) => value ∈ all → removed.contains value = False → store.allows variable value)
    (removing: removeAmong store variable values removed all = Some next):
    store.NarrowedTo next :=
  let newly := values.filter (value => value ∈ all && value ∉ removed)
  let shape := removeNewlyShape store next variable newly removed all removing
  match shape with
    | Inl same => rewrite same then narrowedRefl store
    | Inr (most, valuesSame, variables, domains) =>
      updateNarrows store next variable
        (goneDomain most all (removed.union newly))
        valuesSame
        variables
        domains
        (value allowed =>
          let there: next.domains.get variable = Some (goneDomain most all (removed.union newly)) :=
            Eq.trans (Eq.cong (m => Map.get m variable) domains) (Map.getInsert variable _ store.domains)
          let declaredNext: next.values variable = Among all := rewrite valuesSame then declared
          let (inAll, notGone) :=
            goneReads next variable most all (removed.union newly) value there declaredNext allowed
          before value inAll
            (Bool.falseOfNotTrue _ (inRemoved =>
              Bool.falseNotTrue (Eq.trans notGone.flipped (Set.containsUnionLeft removed newly value inRemoved)))))

--| A pruning narrows the store. By cases on the pruning, as in `Store.applyWellFormed`: whatever
--| `narrowTo` keeps was allowed, and `removeNewly` only rules values out.
theorem Store.applyNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (applied: store.apply p = Some next):
    store.NarrowedTo next :=
  match p with
    | Keep variable values =>
      match m: variable ∈ store.variables with
        | True =>
          narrowNarrows store next variable
            (values.filter (store.allows variable))
            (value held => ((Set.containsFilterIff values value (store.allows variable)).forward held).right)
            applied
        | False => rewrite <- Option.someInjective applied then narrowedRefl store
    | KeepWhere variable keep =>
      match found: store.candidates variable with
        | Some candidates =>
          match m: variable ∈ store.variables with
            | True =>
              narrowNarrows store next variable
                (candidates.filter keep)
                (value held =>
                  allowsOfCandidates store variable candidates value found
                    ((Set.containsFilterIff candidates value keep).forward held).left)
                applied
            | False => rewrite <- Option.someInjective applied then narrowedRefl store
        | None => rewrite <- Option.someInjective applied then narrowedRefl store
    | Remove variable values =>
      match m: variable ∈ store.variables with
        | False => rewrite <- Option.someInjective applied then narrowedRefl store
        | True =>
          match some: values.any (store.allows variable) with
            | False => rewrite <- Option.someInjective applied then narrowedRefl store
            | True =>
              match dx: store.domains.get variable, vx: store.values variable with
                | Some (Within candidates), _ =>
                  narrowNarrows store next variable
                    (candidates.difference values)
                    (value held =>
                      allowsWithin store variable candidates value dx
                        ((Set.containsDifferenceIff candidates value values).forward held).left)
                    applied
                | Some (Excluding removed), Among all =>
                  removeAmongNarrows store next variable values removed all vx
                    (value inAll notRemoved => rewrite dx, vx then Bool.andIntro inAll (Bool.notOfFalse _ notRemoved))
                    applied
                | None, Among all =>
                  removeAmongNarrows store next variable values Set.empty all vx
                    (value inAll _ => rewrite dx, vx then inAll)
                    applied
                | _, Unrestricted => rewrite <- Option.someInjective applied then narrowedRefl store

--| A relation between stores that every pruning makes, and that is reflexive and transitive,
--| relates a store to what it becomes by any run of prunings.
def Store.Stepwise (v d: Type) [auto ordV: Ord v] [auto ordD: Ord d] (relates: Store v d → Store v d → Prop): Prop :=
  (∀ (store: Store v d) => relates store store)
    ∧ (∀ (first second third: Store v d) => relates first second → relates second third → relates first third)
    ∧ ∀ (store next: Store v d) (p: Pruning v d) => store.apply p = Some next → relates store next

theorem applyAllRelatesFrom ∀ [auto ordV: Ord v] [auto ordD: Ord d] (relates: Store v d → Store v d → Prop)
    (stepwise: Store.Stepwise v d relates)
    (prunings: List (Pruning v d)) (current next: Store v d) (narrowed after: List v)
    (done: prunings.foldLeft (Ok (current, narrowed)) applyStep = Ok (next, after)):
    relates current next :=
  let (refl, trans, step) := stepwise
  match prunings with
    | [] =>
      let same: current = next := Eq.cong Pair.fst (Result.okInjective done)
      rewrite <- same then refl current
    | [p, ..rest] =>
      match applied: current.apply p with
        | None => Void.impossible (Result.errNotOk (Eq.trans (applyStepErr rest p.variable).flipped done))
        | Some stepped =>
          trans current stepped next
            (step current stepped p applied)
            (applyAllRelatesFrom relates stepwise rest stepped next _ after done)

theorem Store.applyAllRelates ∀ [auto ordV: Ord v] [auto ordD: Ord d] (relates: Store v d → Store v d → Prop)
    (stepwise: Store.Stepwise v d relates)
    (store next: Store v d) (prunings: List (Pruning v d)) (narrowed: List v)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    relates store next :=
  applyAllRelatesFrom relates stepwise prunings store next [] narrowed applied

--| Propagation relates the store to the one it ends in, by any relation every pruning makes. By
--| induction along `propagate` (the same measure), as `Network.propagateFrom`: each step is an
--| `applyAll`.
theorem Network.propagateRelates ∀ [auto ordV: Ord v] [auto ordD: Ord d] (relates: Store v d → Store v d → Prop)
    (stepwise: Store.Stepwise v d relates)
    (network: Aoc.Common.Propagation.Network v d) (agenda: Aoc.Common.Propagation.Agenda v) (store final: Store v d)
    (ran: network.propagate agenda store = Ok final):
    relates store final
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  let (refl, trans, _) := stepwise
  match popped: agenda.queue.popMin with
    | None =>
      let same: store = final :=
        Result.okInjective
          (rewrite Aoc.Common.Propagation.Network.propagate.eq.none network agenda store popped at ran then ran)
      rewrite <- same then refl store
    | Some (key, queue) =>
      let rest: Aoc.Common.Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match isEntry: network.propagators.get key with
        | None =>
          Network.propagateRelates relates stepwise network rest store final
            (rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.none network agenda store key queue popped
                    isEntry at ran then
              ran)
            [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
        | Some entry =>
          match applied: store.applyAll
            (entry.propagator.narrow store ((agenda.changed.get key).getOrElse Set.empty)) with
            | Err variable =>
              Void.impossible
                (Result.errNotOk
                  (rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.err network agenda store key queue
                          popped entry isEntry variable applied at ran then
                    ran))
            | Ok (next, narrowed) =>
              let woken := narrowed.foldLeft rest (network.wake next)
              let first := Store.applyAllRelates relates stepwise store next _ narrowed applied
              if fewer: next.unbounded < store.unbounded then
                trans store next final first
                  (Network.propagateRelates relates stepwise network woken next final
                    (rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifTrue network agenda store key
                            queue popped entry isEntry next narrowed applied fewer at ran then
                      ran))
              else if same: next.unbounded = store.unbounded then
                if smaller: next.size < store.size then
                  trans store next final first
                    (Network.propagateRelates relates stepwise network woken next final
                      (rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifTrue network
                              agenda store key queue popped entry isEntry next narrowed applied fewer same
                              smaller at ran then
                        ran))
                else
                  Network.propagateRelates relates stepwise network rest store final
                    (rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifFalse network
                            agenda store key queue popped entry isEntry next narrowed applied fewer same
                            smaller at ran then
                      ran)
                    [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
              else
                Network.propagateRelates relates stepwise network rest store final
                  (rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifFalse network agenda
                          store key queue popped entry isEntry next narrowed applied fewer same at ran then
                    ran)
                  [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]

theorem narrowedStepwise [auto ordV: Ord v] [auto ordD: Ord d]: Store.Stepwise v d Store.NarrowedTo :=
  (narrowedRefl, narrowedTrans, Store.applyNarrows)

--| Propagation only narrows the store, lawful propagators or not.
theorem Network.propagateNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store final: Store v d)
    (ran: network.propagate agenda store = Ok final):
    store.NarrowedTo final :=
  Network.propagateRelates Store.NarrowedTo narrowedStepwise network agenda store final ran

--| Every variable whose domain was a `Within` still has one.
def Store.KeepsWithin [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d): Prop :=
  ∀ (x: v) (cs: Set d) => store.domains.get x = Some (Within cs)
    → ∃ (kept: Set d) => next.domains.get x = Some (Within kept)

--| A store that differs only in one variable's domain, a `Within` if it was one, keeps every
--| `Within`.
theorem updateKeepsWithin ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (variable: v) (domain: Domain d)
    (domains: next.domains = store.domains.insert variable domain)
    (atVariable: ∀ (cs: Set d) => store.domains.get variable = Some (Within cs)
      → ∃ (kept: Set d) => domain = Within kept):
    store.KeepsWithin next :=
  x cs there =>
    if same: x = variable then
      let (kept, isWithin) := atVariable cs (rewrite same at there then there)
      (kept, rewrite domains, same, Map.getInsert variable domain store.domains, isWithin)
    else (cs, rewrite domains, Map.getInsertOther variable domain x same then there)

theorem narrowKeepsWithin ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v) (kept: Set d)
    (narrowed: Store.apply.narrowTo store variable kept = Some next):
    store.KeepsWithin next :=
  match narrowToShape store next variable kept narrowed with
    | Inl same => rewrite same then (x cs there => (cs, there))
    | Inr (_, _, domains) => updateKeepsWithin store next variable (Within kept) domains (cs _ => (kept, byComputing))

theorem removeAmongKeepsWithin ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v)
    (values removed all: Set d) (notWithin: ∀ (cs: Set d) => store.domains.get variable = Some (Within cs) → Void)
    (removing: removeAmong store variable values removed all = Some next):
    store.KeepsWithin next :=
  let newly := values.filter (value => value ∈ all && value ∉ removed)
  let shape := removeNewlyShape store next variable newly removed all removing
  match shape with
    | Inl same => rewrite same then (x cs there => (cs, there))
    | Inr (most, _, _, domains) =>
      updateKeepsWithin store next variable (goneDomain most all (removed.union newly)) domains (cs there =>
        Void.impossible (notWithin cs there))

--| A pruning keeps every `Within` domain one. By cases on the pruning, as in `Store.applyNarrows`:
--| `narrowTo` makes one, and `removeNewly` runs only on a variable without one.
theorem Store.applyKeepsWithin ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (p: Pruning v d)
    (applied: store.apply p = Some next):
    store.KeepsWithin next :=
  let unchanged := (same: next = store) => (rewrite same then (x cs there => (cs, there)): store.KeepsWithin next)
  match p with
    | Keep variable values =>
      match m: variable ∈ store.variables with
        | True => narrowKeepsWithin store next variable (values.filter (store.allows variable)) applied
        | False => unchanged (Option.someInjective applied).flipped
    | KeepWhere variable keep =>
      match found: store.candidates variable with
        | Some candidates =>
          match m: variable ∈ store.variables with
            | True => narrowKeepsWithin store next variable (candidates.filter keep) applied
            | False => unchanged (Option.someInjective applied).flipped
        | None => unchanged (Option.someInjective applied).flipped
    | Remove variable values =>
      match m: variable ∈ store.variables with
        | False => unchanged (Option.someInjective applied).flipped
        | True =>
          match some: values.any (store.allows variable) with
            | False => unchanged (Option.someInjective applied).flipped
            | True =>
              match dx: store.domains.get variable, vx: store.values variable with
                | Some (Within candidates), _ =>
                  narrowKeepsWithin store next variable (candidates.difference values) applied
                | Some (Excluding removed), Among all =>
                  removeAmongKeepsWithin store next variable values removed all
                    (cs there => withinNotExcluding (Option.someInjective (Eq.trans there.flipped dx)))
                    applied
                | None, Among all =>
                  removeAmongKeepsWithin store next variable values Set.empty all
                    (cs there => Option.noneNotSome _ (Eq.trans dx.flipped there))
                    applied
                | _, Unrestricted => unchanged (Option.someInjective applied).flipped

theorem keepsWithinStepwise [auto ordV: Ord v] [auto ordD: Ord d]: Store.Stepwise v d Store.KeepsWithin := (
  store x cs there => (cs, there),
  first second third one two x cs there =>
    let (kept, middle) := one x cs there
    two x kept middle,
  Store.applyKeepsWithin
)

--| How many candidates search sees a variable have, as `Problem.search` counts them.
def searchChoices [auto ordV: Ord v] [auto ordD: Ord d] (narrowed: Store v d) (variable: v): Nat :=
  (narrowed.count variable).getOrElse 0

--| One branch of search: `chosen` at `value`, its solutions added to those found so far. It
--| computes to the same term as the step of `Problem.search`'s fold.
def searchStep [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (network: Aoc.Common.Propagation.Network v d) (limit: Option Nat) (pending: Set v) (narrowed: Store v d) (chosen: v)
    (acc: (List (Assignment v d), Set v)) (value: d):
    (List (Assignment v d), Set v) :=
  match acc with
    | (found, unbounded) =>
      match narrowed.apply (Keep chosen (Set.singleton value)) with
        | None => (found, unbounded)
        | Some child =>
          let (more, alsoUnbounded) :=
            problem.search network
              (limit.map (enough => enough - found.length))
              (pending.remove chosen)
              (network.wake child { queue = Set.empty, changed = Map.empty } chosen)
              child
          (found ++ more, unbounded ∪ alsoUnbounded)

theorem searchBranches ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (network: Aoc.Common.Propagation.Network v d) (limit: Option Nat) (pending: Set v)
    (agenda: Aoc.Common.Propagation.Agenda v) (store narrowed: Store v d) (chosen: v)
    (notZero: (limit == Some 0) = False)
    (ran: network.propagate agenda store = Ok narrowed)
    (picked: pending.toList.filter (variable => searchChoices narrowed variable > 1) |> .minBy (searchChoices narrowed)
      = Some chosen):
    problem.search network limit pending agenda store
      = ((narrowed.candidates chosen).getOrElse Set.empty).toList.foldLeft
        ([], Set.empty)
        (searchStep problem network limit pending narrowed chosen) :=
  Problem.search.eq.ifFalse.ok.some problem network limit pending agenda store notZero narrowed ran chosen picked

--| A fold keeps what each step keeps.
theorem foldKeeps ∀ (holds: b → Prop) (step: b → a → b) (xs: List a) (start: b)
    (initially: holds start) (each: ∀ (acc: b) (x: a) => x ∈ xs → holds acc → holds (step acc x)):
    holds (xs.foldLeft start step) :=
  match xs with
    | [] => initially
    | [x, ..rest] => foldKeeps holds step rest (step start x) (each start x (Inl byComputing) initially) (acc y later =>
      each acc y (Inr later))

--| A settled variable's value is allowed.
theorem valueAllows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (value: d)
    (settled: store.value x = Some value):
    store.allows x value :=
  match dx: store.domains.get x, vx: store.values x with
    | Some (Within cs), _ =>
      let (_, least) := settledOne cs cs.size value settled
      Set.containsMin cs value least
    | Some (Excluding removed), Among all =>
      let (_, least) := settledOne (all.difference removed) (all.size - removed.size) value settled
      let (inAll, outRemoved) := (Set.containsDifferenceIff all value removed).forward (Set.containsMin _ value least)
      Bool.andIntro inAll (Bool.notOfFalse _ outRemoved)
    | None, Among all =>
      let (_, least) := settledOne all all.size value settled
      Set.containsMin all value least

--| A key whose pairs all carry one value has that value last.
theorem lookupLastAll ∀ [auto ord: Ord k] (key: k) (xs: List (k, v)) (value: v)
    (member: (key, value) ∈ xs)
    (same: ∀ (other: v) => (key, other) ∈ xs → other = value):
    Map.lookupLast key xs = Some value :=
  match xs with
    | [(kk, vv), ..rest] =>
      match r: Map.lookupLast key rest with
        | Some other => rewrite same other (Inr (lookupLastMem key rest other r))
        | None =>
          match member with
            | Inl pair =>
              let sameKey: key = kk := (Eq.cong Pair.fst pair).flipped
              let sameValue: value = vv := (Eq.cong Pair.snd pair).flipped
              rewrite <- sameKey, <- sameValue then Map.lookupLastConsSame key value rest r
            | Inr later =>
              Void.impossible
                (Option.someNotNone value
                  (Eq.trans (lookupLastAll key rest value later (other held => same other (Inr held))).flipped r))

--| `settled` gives a settled variable of the list its value.
theorem settledGetOf ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (variables: List v) (x: v) (value: d)
    (member: x ∈ variables)
    (settled: store.value x = Some value):
    (store.settled variables).get x = Some value :=
  let pairs := variables.filterMap (variable => (store.value variable).map (value => (variable, value)))
  let listed: (x, value) ∈ pairs := (List.memFilterMap _ (x, value) variables).backward (x, member, rewrite settled)
  rewrite Map.getFromList x pairs then
    lookupLastAll x pairs value listed (other held =>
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

--| A leaf of a store narrowed from the problem's is a solution: every variable is settled, so
--| the assignment gives each its value, which the problem's store allows, and every constraint
--| was checked.
theorem leafSound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (store: Store v d)
    (a: Assignment v d) (narrower: problem.store.NarrowedTo store)
    (found: a ∈ problem.leaf store):
    problem.Solution a :=
  let assignment := store.settled problem.variables
  let (_, _, fewer) := narrower
  match allSettled: problem.variables.all (variable => (store.value variable).isSome) with
    | True =>
      match allHold: problem.constraints.all (.holds assignment) with
        | True =>
          let same: a = assignment := match found with
            | Inl got => got.flipped
            | Inr none => Void.impossible none
          rewrite same then
            (
              (
                x member =>
                  let listed: x ∈ problem.variables := (Set.containsFromListIff problem.variables x).forward member
                  let isSome := List.allMember _ problem.variables allSettled x listed
                  (match settled: store.value x with
                    | Some value => (
                      value,
                      settledGetOf store problem.variables x value listed settled,
                      fewer x value (valueAllows store x value settled)
                    )),
                x out =>
                  match got: assignment.get x with
                    | None => byComputing
                    | Some value =>
                      let (listed, _) := settledGet store problem.variables x value got
                      Void.impossible (out ((Set.containsFromListIff problem.variables x).backward listed))
              ),
              c member => List.allMember _ problem.constraints allHold c member
            )

--| Search returns only leaves of stores narrowed from the one it starts from, so whatever holds of
--| every such leaf holds of everything it returns. By induction on the pending variables, as
--| `search` recurs: propagation and each branch's pruning only narrow the store
--| (`Network.propagateNarrows`, `Store.applyNarrows`), and each branch's solutions are its search's.
theorem searchAll ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (network: Aoc.Common.Propagation.Network v d) (limit: Option Nat) (pending: Set v)
    (agenda: Aoc.Common.Propagation.Agenda v) (store: Store v d) (holds: Assignment v d → Prop)
    (leaves: ∀ (later: Store v d) (b: Assignment v d) => store.NarrowedTo later → b ∈ problem.leaf later → holds b)
    (a: Assignment v d)
    (found: a ∈ (problem.search network limit pending agenda store).fst):
    holds a
    decreasing pending.size
:=
  match zero: limit == Some 0 with
    | True =>
      Void.impossible
        (rewrite Problem.search.eq.ifTrue problem network limit pending agenda store zero at found then found)
    | False =>
      match ran: network.propagate agenda store with
        | Err error =>
          Void.impossible
            (rewrite Problem.search.eq.ifFalse.err problem network limit pending agenda store zero error
                    ran at found then
              found)
        | Ok narrowed =>
          let propagated := Network.propagateNarrows network agenda store narrowed ran
          match picked: pending.toList.filter (variable => searchChoices narrowed variable > 1)
            |> .minBy (searchChoices narrowed) with
            | None =>
              let unbounded := pending.filter (variable => narrowed.count variable == None)
              match none: unbounded.isEmpty with
                | True =>
                  leaves narrowed a propagated
                    (rewrite Problem.search.eq.ifFalse.ok.none.ifTrue problem network limit pending agenda store zero
                            narrowed ran picked none at found then
                      found)
                | False =>
                  Void.impossible
                    (rewrite Problem.search.eq.ifFalse.ok.none.ifFalse problem network limit pending agenda store zero
                            narrowed ran picked none at found then
                      found)
            | Some chosen =>
              let filtered := (List.minBySome _ (searchChoices narrowed) chosen picked).left
              let present := (Set.memToList pending chosen).forward (List.memFilter pending.toList _ filtered).left
              let allHold := (acc: (List (Assignment v d), Set v)) => ∀ (b: Assignment v d) => b ∈ acc.fst → holds b
              foldKeeps allHold
                (searchStep problem network limit pending narrowed chosen)
                ((narrowed.candidates chosen).getOrElse Set.empty).toList
                ([], Set.empty)
                (b inNil => Void.impossible inNil)
                ((sofar, unbounded) value _ before =>
                  match applied: narrowed.apply (Keep chosen (Set.singleton value)) with
                    | None => before
                    | Some child =>
                      (b inBoth =>
                        match List.memAppend b sofar _ inBoth with
                          | Inl earlier => before b earlier
                          | Inr later =>
                            searchAll problem network _
                              (pending.remove chosen) _
                              child
                              holds
                              (deeper b narrower =>
                                leaves deeper b
                                  (narrowedTrans store narrowed deeper propagated
                                    (narrowedTrans narrowed child deeper
                                      (Store.applyNarrows narrowed child _ applied)
                                      narrower)))
                              b
                              later
                              [decreasing := Set.removeSmaller pending chosen present]))
                a
                (rewrite searchBranches problem network limit pending agenda store narrowed chosen zero ran
                        picked at found then
                  found)

--| What `searchFrom` returns is what search from the problem's store finds.
theorem searchFromFound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (limit: Option Nat):
    (problem.searchFrom limit |> Completeness.found)
      = (problem.search problem.network limit problem.variables.toSet problem.network.everything problem.store).fst :=
  match r: problem.search problem.network limit problem.variables.toSet problem.network.everything problem.store with
    | (found, unbounded) =>
      match e: unbounded.isEmpty with
        | True => byComputing
        | False => byComputing

--| Everything search returns is a solution, with or without a limit, finished or not; no
--| lawfulness needed.
theorem Problem.searchFromSound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (limit: Option Nat) (a: Assignment v d)
    (found: a ∈ problem.searchFrom limit |> Completeness.found):
    problem.Solution a :=
  searchAll problem problem.network limit problem.variables.toSet problem.network.everything problem.store
      problem.Solution
      (later b narrower leaf => leafSound problem later b narrower leaf)
      a
      (rewrite searchFromFound problem limit at found then found)

--| The search of one branch, as `Problem.search`'s fold runs it.
def searchChild [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (network: Aoc.Common.Propagation.Network v d) (limit: Option Nat) (pending: Set v) (chosen: v) (child: Store v d):
    (List (Assignment v d), Set v) :=
  problem.search network limit
    (pending.remove chosen)
    (network.wake child { queue = Set.empty, changed = Map.empty } chosen)
    child

--| A leaf gives every variable of the problem the value its store settled.
theorem leafGet ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (store: Store v d)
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
              valueAllows store x value settled
            )

--| A leaf has at most one assignment.
theorem leafDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (store: Store v d):
    (problem.leaf store).Distinct :=
  let assignment := store.settled problem.variables
  match allSettled: problem.variables.all (variable => (store.value variable).isSome) with
    | True =>
      match allHold: problem.constraints.all (.holds assignment) with
        | True => List.distinctCons assignment [] (none => none) (List.distinctNil [a := Assignment v d])
        | False => List.distinctNil [a := Assignment v d]
    | False => List.distinctNil [a := Assignment v d]

--| A variable search sees more than one candidate for has a count, above one.
theorem choicesSeveral ∀ [auto ordV: Ord v] [auto ordD: Ord d] (narrowed: Store v d) (chosen: v)
    (several: (searchChoices narrowed chosen > 1) = True):
    ∃ (count: Nat) => narrowed.count chosen = Some count ∧ 1 < count :=
  match counted: narrowed.count chosen with | Some count => (count, byComputing, arithmetic [several])

--| `narrowTo` keeping fewer values than the variable had changes its domain to them.
theorem narrowToFewer ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d) (variable: v)
    (kept: Set d) (count: Nat)
    (counted: store.count variable = Some count)
    (fewer: kept.size < count)
    (narrowed: Store.apply.narrowTo store variable kept = Some next):
    next.domains.get variable = Some (Within kept) :=
  match e: kept.isEmpty with
    | False =>
      match c: store.count variable with
        | Some before =>
          let same: before = count := Option.someInjective counted
          match s: Nat.equal kept.size before with
            | True => Void.impossible (arithmetic [Nat.equalSound _ _ s, same, fewer])
            | False => rewrite <- Option.someInjective narrowed then Map.getInsert variable _ store.domains

--| Branching on a variable with more than one candidate leaves it only the value branched on.
theorem keepOnly ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store child: Store v d) (chosen: v) (value: d) (count: Nat)
    (counted: store.count chosen = Some count)
    (several: 1 < count)
    (member: chosen ∈ store.variables)
    (applied: store.apply (Keep chosen (Set.singleton value)) = Some child)
    (other: d) (allowed: child.allows chosen other):
    other = value :=
  let kept := (Set.singleton value).filter (store.allows chosen)
  let one: (Set.singleton value).size = 1 := byComputing
  let atMostOne := Set.sizeSubset (Set.singleton value) kept (key held =>
    ((Set.containsFilterIff (Set.singleton value) key (store.allows chosen)).forward held).left)
  match m: chosen ∈ store.variables with
    | True =>
      let there := narrowToFewer store child chosen kept count counted (arithmetic [one, atMostOne, several]) applied
      let inKept: other ∈ kept := rewrite there at allowed then allowed
      let inSingleton := ((Set.containsFilterIff (Set.singleton value) other (store.allows chosen)).forward inKept).left
      match (Set.containsInsertIff Set.empty value other).forward inSingleton with
        | Inl same => same
        | Inr none => Void.impossible (Bool.falseNotTrue none)

--| Branching on a variable with more than one candidate gives it a `Within` domain.
theorem keepWithin ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store child: Store v d) (chosen: v) (value: d) (count: Nat)
    (counted: store.count chosen = Some count)
    (several: 1 < count)
    (member: chosen ∈ store.variables)
    (applied: store.apply (Keep chosen (Set.singleton value)) = Some child):
    ∃ (kept: Set d) => child.domains.get chosen = Some (Within kept) :=
  let kept := (Set.singleton value).filter (store.allows chosen)
  let one: (Set.singleton value).size = 1 := byComputing
  let atMostOne := Set.sizeSubset (Set.singleton value) kept (key held =>
    ((Set.containsFilterIff (Set.singleton value) key (store.allows chosen)).forward held).left)
  match m: chosen ∈ store.variables with
    | True => (kept, narrowToFewer store child chosen kept count counted (arithmetic [one, atMostOne, several]) applied)

--| The fold of `search` over distinct values, whose branches each return distinct assignments
--| with their value, returns distinct assignments. By induction on the values: a branch's
--| assignments give `chosen` its value, which no earlier branch's and no later value is.
theorem foldDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (network: Aoc.Common.Propagation.Network v d) (limit: Option Nat) (pending: Set v) (narrowed: Store v d) (chosen: v)
    (values: List d) (sofar: List (Assignment v d)) (unbounded: Set v)
    (distinctValues: values.Distinct) (distinctSofar: sofar.Distinct)
    (apart: ∀ (b: Assignment v d) (w: d) => b ∈ sofar → w ∈ values → b.get chosen ≠ Some w)
    (children: ∀ (value: d) (child: Store v d) (inner: Option Nat) => narrowed.apply (Keep chosen (Set.singleton value))
      = Some child
      → (searchChild problem network inner pending chosen child).fst.Distinct
        ∧ ∀ (b: Assignment v d) => b ∈ (searchChild problem network inner pending chosen child).fst
          → b.get chosen = Some value):
    (values.foldLeft (sofar, unbounded) (searchStep problem network limit pending narrowed chosen)).fst.Distinct :=
  match values with
    | [] => distinctSofar
    | [value, ..rest] =>
      let (notLater, distinctRest) := distinctValues
      match applied: narrowed.apply (Keep chosen (Set.singleton value)) with
        | None =>
          foldDistinct problem network limit pending narrowed chosen rest sofar unbounded distinctRest distinctSofar
            (b w inSofar inRest => apart b w inSofar (Inr inRest))
            children
        | Some child =>
          let inner := limit.map (enough => enough - sofar.length)
          let more := (searchChild problem network inner pending chosen child).fst
          let (distinctMore, atValue) := children value child inner applied
          let disjoint: List.Disjoint sofar more :=
            List.allOfMem _ sofar (b inSofar inMore => apart b value inSofar (Inl byComputing) (atValue b inMore))
          foldDistinct problem network limit pending narrowed chosen rest
            (sofar ++ more)
            (unbounded ∪ (searchChild problem network inner pending chosen child).snd)
            distinctRest
            (List.distinctAppend sofar more distinctSofar distinctMore disjoint)
            (b w inBoth inRest got =>
              match List.memAppend b sofar more inBoth with
                | Inl inSofar => apart b w inSofar (Inr inRest) got
                | Inr inMore =>
                  let same: value = w := Option.someInjective (Eq.trans (atValue b inMore).flipped got)
                  notLater (rewrite same then inRest))
            children

--| Search returns no assignment twice: two from one branch differ by induction, and two from
--| different branches give the variable branched on different values (`keepOnly`, with `searchAll`
--| carrying the branch's value down to its leaves). The variables still to branch on are the
--| problem's, so a leaf gives each a value.
theorem searchDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (network: Aoc.Common.Propagation.Network v d) (limit: Option Nat) (pending: Set v)
    (agenda: Aoc.Common.Propagation.Agenda v) (store: Store v d) (narrower: problem.store.NarrowedTo store)
    (declared: ∀ (x: v) => x ∈ pending → x ∈ problem.variables):
    (problem.search network limit pending agenda store).fst.Distinct
    decreasing pending.size
:=
  match zero: limit == Some 0 with
    | True =>
      rewrite Problem.search.eq.ifTrue problem network limit pending agenda store zero then
        List.distinctNil [a := Assignment v d]
    | False =>
      match ran: network.propagate agenda store with
        | Err error =>
          rewrite Problem.search.eq.ifFalse.err problem network limit pending agenda store zero error ran then
            List.distinctNil [a := Assignment v d]
        | Ok narrowed =>
          let propagated := Network.propagateNarrows network agenda store narrowed ran
          let narrowerNow := narrowedTrans problem.store store narrowed narrower propagated
          match picked: pending.toList.filter (variable => searchChoices narrowed variable > 1)
            |> .minBy (searchChoices narrowed) with
            | None =>
              let unbounded := pending.filter (variable => narrowed.count variable == None)
              match none: unbounded.isEmpty with
                | True =>
                  rewrite Problem.search.eq.ifFalse.ok.none.ifTrue problem network limit pending agenda store zero
                          narrowed ran picked none then
                    leafDistinct problem narrowed
                | False =>
                  rewrite Problem.search.eq.ifFalse.ok.none.ifFalse problem network limit pending agenda store zero
                          narrowed ran picked none then
                    List.distinctNil [a := Assignment v d]
            | Some chosen =>
              let (filtered, _) := List.minBySome _ (searchChoices narrowed) chosen picked
              let (inPending, several) := List.memFilter pending.toList _ filtered
              let present := (Set.memToList pending chosen).forward inPending
              let listed := declared chosen present
              let (_, variablesNow, _) := narrowerNow
              let member: chosen ∈ narrowed.variables :=
                rewrite variablesNow then (Set.containsFromListIff problem.variables chosen).backward listed
              let (count, counted, more) := choicesSeveral narrowed chosen several
              rewrite searchBranches problem network limit pending agenda store narrowed chosen zero ran picked then
                foldDistinct problem network limit pending narrowed chosen
                  ((narrowed.candidates chosen).getOrElse Set.empty).toList
                  []
                  Set.empty
                  (Set.toListDistinct _)
                  (List.distinctNil [a := Assignment v d])
                  (b w inNil => Void.impossible inNil)
                  (value child inner applied =>
                    let narrowerChild :=
                      narrowedTrans problem.store narrowed child narrowerNow
                        (Store.applyNarrows narrowed child _ applied)
                    (
                      searchDistinct problem network inner
                        (pending.remove chosen) _
                        child
                        narrowerChild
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
                        searchAll problem network inner
                          (pending.remove chosen) _
                          child
                          (b => b.get chosen = Some value)
                          (deeper b narrower leaf =>
                            let (_, _, fewer) := narrower
                            let (w, got, allowed) := leafGet problem deeper b chosen leaf listed
                            rewrite keepOnly narrowed child chosen value count counted more member applied w
                                  (fewer chosen w allowed) at got then
                              got)
                          b
                          found
                    ))

theorem Problem.solutionsDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d):
    (problem.solutions |> Completeness.found).Distinct :=
  let same: (problem.solutions |> Completeness.found)
    = (problem.search problem.network None problem.variables.toSet problem.network.everything problem.store).fst :=
    searchFromFound problem None
  rewrite same then
    searchDistinct problem problem.network None problem.variables.toSet problem.network.everything problem.store
      (narrowedRefl problem.store)
      (x member => (Set.containsFromListIff problem.variables x).forward member)

--| Taking `count` of a list joined to another: what the first gives, then the rest from the
--| second.
theorem takeAppendRest ∀ (xs ys: List a) (count: Nat):
    xs.take count ++ ys.take (count - (xs.take count).length) = (xs ++ ys).take count :=
  match count with
    | Zero => byComputing
    | Succ fewer =>
      match xs with
        | [] => byComputing
        | [x, ..rest] => rewrite takeAppendRest rest ys fewer

--| A leaf has at most one assignment.
theorem leafShort ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (store: Store v d):
    (problem.leaf store).length ≤ 1 :=
  let assignment := store.settled problem.variables
  match allSettled: problem.variables.all (variable => (store.value variable).isSome) with
    | True =>
      match allHold: problem.constraints.all (.holds assignment) with
        | True => byComputing
        | False => byComputing
    | False => byComputing

--| The fold of a search under a limit keeps the first `limit` of the unlimited fold's, when each
--| branch does. By induction on the values, with `takeAppendRest` for each branch.
theorem foldTake ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (network: Aoc.Common.Propagation.Network v d) (limit: Nat) (pending: Set v) (narrowed: Store v d) (chosen: v)
    (values: List d) (limitedSofar sofar: List (Assignment v d)) (limitedUnbounded unbounded: Set v)
    (sameSofar: limitedSofar = sofar.take limit)
    (children: ∀ (value: d) (child: Store v d) (count: Nat) => narrowed.apply (Keep chosen (Set.singleton value))
      = Some child
      → (searchChild problem network (Some count) pending chosen child).fst
        = (searchChild problem network None pending chosen child).fst.take count):
    (values.foldLeft
      (limitedSofar, limitedUnbounded)
      (searchStep problem network (Some limit) pending narrowed chosen)).fst
      = (values.foldLeft (sofar, unbounded) (searchStep problem network None pending narrowed chosen)).fst.take limit :=
  match values with
    | [] => sameSofar
    | [value, ..rest] =>
      match applied: narrowed.apply (Keep chosen (Set.singleton value)) with
        | None =>
          foldTake problem network limit pending narrowed chosen rest limitedSofar sofar limitedUnbounded unbounded
              sameSofar children
        | Some child =>
          let limitedMore := (searchChild problem network (Some (limit - limitedSofar.length)) pending chosen child).fst
          let more := (searchChild problem network None pending chosen child).fst
          let joined: limitedSofar ++ limitedMore = (sofar ++ more).take limit :=
            rewrite children value child (limit - limitedSofar.length) applied, sameSofar then
              takeAppendRest sofar more limit
          foldTake problem network limit pending narrowed chosen rest
            (limitedSofar ++ limitedMore)
            (sofar ++ more)
            (limitedUnbounded
              ∪ (searchChild problem network (Some (limit - limitedSofar.length)) pending chosen child).snd)
            (unbounded ∪ (searchChild problem network None pending chosen child).snd)
            joined
            children

--| Search under a limit finds the first `limit` of what it finds without one. By induction on the
--| pending variables: both searches take the same branches, in the same order (`foldTake`).
theorem searchTake ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (network: Aoc.Common.Propagation.Network v d) (limit: Nat) (pending: Set v)
    (agenda: Aoc.Common.Propagation.Agenda v) (store: Store v d):
    (problem.search network (Some limit) pending agenda store).fst
      = (problem.search network None pending agenda store).fst.take limit
    decreasing pending.size
:=
  match limit with
    | Zero => rewrite Problem.search.eq.ifTrue problem network (Some 0) pending agenda store byComputing
    | Succ fewer =>
      let limited: (Some (Succ fewer) == Some 0) = False := byComputing
      let unlimited: ((None: Option Nat) == Some 0) = False := byComputing
      match ran: network.propagate agenda store with
        | Err error =>
          rewrite Problem.search.eq.ifFalse.err problem network
                (Some (Succ fewer))
                pending
                agenda
                store
                limited
                error
                ran,
              Problem.search.eq.ifFalse.err problem network None pending agenda store unlimited error ran
        | Ok narrowed =>
          match picked: pending.toList.filter (variable => searchChoices narrowed variable > 1)
            |> .minBy (searchChoices narrowed) with
            | None =>
              let unbounded := pending.filter (variable => narrowed.count variable == None)
              match none: unbounded.isEmpty with
                | True =>
                  rewrite Problem.search.eq.ifFalse.ok.none.ifTrue problem network
                        (Some (Succ fewer))
                        pending
                        agenda
                        store
                        limited
                        narrowed
                        ran
                        picked
                        none,
                      Problem.search.eq.ifFalse.ok.none.ifTrue problem network None pending agenda store unlimited
                          narrowed ran picked none then
                    (List.takeAll
                      (problem.leaf narrowed)
                      (Succ fewer)
                      (arithmetic [leafShort problem narrowed])).flipped
                | False =>
                  rewrite Problem.search.eq.ifFalse.ok.none.ifFalse problem network
                        (Some (Succ fewer))
                        pending
                        agenda
                        store
                        limited
                        narrowed
                        ran
                        picked
                        none,
                      Problem.search.eq.ifFalse.ok.none.ifFalse problem network None pending agenda store unlimited
                          narrowed ran picked none
            | Some chosen =>
              let (filtered, _) := List.minBySome _ (searchChoices narrowed) chosen picked
              let present := (Set.memToList pending chosen).forward (List.memFilter pending.toList _ filtered).left
              rewrite searchBranches problem network
                    (Some (Succ fewer))
                    pending
                    agenda
                    store
                    narrowed
                    chosen
                    limited
                    ran
                    picked,
                  searchBranches problem network None pending agenda store narrowed chosen unlimited ran picked then
                foldTake problem network
                  (Succ fewer)
                  pending
                  narrowed
                  chosen
                  ((narrowed.candidates chosen).getOrElse Set.empty).toList
                  []
                  []
                  Set.empty
                  Set.empty
                  byComputing
                  (value child count _ =>
                    searchTake problem network count
                      (pending.remove chosen) _
                      child
                      [decreasing := Set.removeSmaller pending chosen present])

--| A limit only truncates.
theorem Problem.solutionsUpToTake ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (n: Nat):
    (problem.solutionsUpTo n |> Completeness.found) = (problem.solutions |> Completeness.found).take n :=
  let limited: (problem.solutionsUpTo n |> Completeness.found)
    = (problem.search problem.network (Some n) problem.variables.toSet problem.network.everything problem.store).fst :=
    searchFromFound problem (Some n)
  let unlimited: (problem.solutions |> Completeness.found)
    = (problem.search problem.network None problem.variables.toSet problem.network.everything problem.store).fst :=
    searchFromFound problem None
  rewrite limited, unlimited then
    searchTake problem problem.network n problem.variables.toSet problem.network.everything problem.store

--| What search, run to its end, shows about `a`: it found it, or it reached variables it had no
--| finite candidates to try, or it reached its limit.
def Reaches [auto ordV: Ord v] (a: Assignment v d) (limit: Option Nat) (result: (List (Assignment v d), Set v)): Prop :=
  a ∈ result.fst ∨ (∃ (x: v) => x ∈ result.snd) ∨ ∃ (count: Nat) => limit = Some count ∧ count ≤ result.fst.length

--| Every variable of the problem not pending has a `Within` domain that allows only `a`'s value:
--| the invariant "non-pending variables stay settled".
def SettledOff [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (pending: Set v)
    (store: Store v d) (a: Assignment v d):
    Prop :=
  ∀ (x: v) => x ∈ problem.variables
    → x ∉ pending
    → (∃ (cs: Set d) => store.domains.get x = Some (Within cs)) ∧ ∀ (y: d) => store.allows x y → a.get x = Some y

theorem settledOffAfter ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (pending: Set v)
    (store next: Store v d) (a: Assignment v d)
    (off: SettledOff problem pending store a)
    (narrower: store.NarrowedTo next) (keeps: store.KeepsWithin next):
    SettledOff problem pending next a :=
  x listed out =>
    let ((cs, there), only) := off x listed out
    let (_, _, fewer) := narrower
    (keeps x cs there, y allowed => only y (fewer x y allowed))

theorem limitZero ∀ (limit: Option Nat) (zero: (limit == Some 0) = True): limit = Some 0 := match limit with
  | Some count =>
    match count with
      | Zero => byComputing

--| A count is the size of the candidates, in a well-formed store.
theorem countCandidates ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (count: Nat)
    (wf: Store.WellFormed v d store)
    (counted: store.count x = Some count):
    ∃ (cs: Set d) => store.candidates x = Some cs ∧ cs.size = count :=
  match dx: store.domains.get x, vx: store.values x with
    | Some (Within cs), _ => (cs, byComputing, Option.someInjective counted)
    | Some (Excluding removed), Among all =>
      let (declaredAll, isDeclared, subset) := wf.excludingDeclared x removed dx
      let same: declaredAll = all := amongInjective (Eq.trans isDeclared.flipped vx)
      let sizes := Set.sizeDifferenceSubset all removed (rewrite <- same then subset)
      (all.difference removed, byComputing, arithmetic [sizes, Option.someInjective counted])
    | None, Among all => (all, byComputing, Option.someInjective counted)

--| A variable with at most one candidate, in a well-formed store admitting an assignment, is
--| settled: the assignment's value is a candidate, so there is exactly one.
theorem settledOfFew ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d) (x: v) (count: Nat)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (declared: x ∈ store.variables)
    (counted: store.count x = Some count)
    (few: count ≤ 1):
    ∃ (value: d) => store.value x = Some value :=
  let (cs, found, size) := countCandidates store x count wf counted
  let (given, _, allowed) := within.left x declared
  let held := candidatesOfAllows store x cs given found allowed
  let one: count = 1 := arithmetic [Set.sizePositive cs given held, size, few]
  let (least, isLeast) := Set.minOfContains cs given held
  let reads: store.value x = (if store.count x == Some 1 then (store.candidates x).flatMap (.min) else None) :=
    byComputing
  (least, rewrite reads, counted, one, found then isLeast)

--| A variable with a `Within` domain allowing only the assignment's value is settled.
theorem settledOfOnly ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (a: Assignment v d) (x: v) (cs: Set d)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (declared: x ∈ store.variables)
    (there: store.domains.get x = Some (Within cs))
    (only: ∀ (y: d) => store.allows x y → a.get x = Some y):
    ∃ (value: d) => store.value x = Some value :=
  let (given, got, _) := within.left x declared
  let one: (Set.singleton given).size = 1 := byComputing
  let atMostOne := Set.sizeSubset (Set.singleton given) cs (y held =>
    let same: y = given := Option.someInjective (Eq.trans (only y (allowsWithin store x cs y there held)).flipped got)
    (Set.containsInsertIff Set.empty given y).backward (Inl same))
  settledOfFew store a x cs.size wf within declared (rewrite there) (arithmetic [one, atMostOne])

--| A pending variable search found no branch for, nor left without finite candidates, is settled.
theorem pendingSettled ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pending: Set v)
    (a: Assignment v d) (x: v)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (declared: x ∈ store.variables)
    (inPending: x ∈ pending)
    (picked: pending.toList.filter (variable => searchChoices store variable > 1) |> .minBy (searchChoices store)
      = None)
    (none: (pending.filter (variable => store.count variable == None)).isEmpty = True):
    ∃ (value: d) => store.value x = Some value :=
  let empty := List.minByNone _ (searchChoices store) picked
  let listed := (Set.memToList pending x).backward inPending
  let notSeveral: (searchChoices store x > 1) = False := Bool.falseOfNotTrue _ (several =>
    let filtered := List.memFilterIntro pending.toList (variable => searchChoices store variable > 1) listed several
    rewrite empty at filtered then filtered)
  match counted: store.count x with
    | Some count =>
      settledOfFew store a x count wf within declared counted (arithmetic [notSeveral, choicesOf store x count counted])
    | None =>
      let unbounded: x ∈ pending.filter (variable => store.count variable == None) :=
        (Set.containsFilterIff pending x (variable => store.count variable == None)).backward
          (Both inPending (rewrite counted))
      Void.impossible
        (Bool.falseNotTrue
          (Eq.trans
            (Set.notEmptyOfMem (pending.filter (variable => store.count variable == None)) x unbounded).flipped
            none))

theorem choicesOf ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (x: v) (count: Nat)
    (counted: store.count x = Some count):
    searchChoices store x = count :=
  rewrite counted

--| A store that admits a solution and has every variable settled has it as its leaf.
theorem leafComplete ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (store: Store v d) (a: Assignment v d)
    (wf: Store.WellFormed v d store)
    (within: store.Admits a) (solution: problem.Solution a)
    (variables: store.variables = problem.variables.toSet)
    (allSettled: ∀ (x: v) => x ∈ problem.variables → ∃ (value: d) => store.value x = Some value):
    a ∈ problem.leaf store :=
  let assignment := store.settled problem.variables
  let same: assignment = a := Map.ext assignment a (x =>
    match got: assignment.get x with
      | Some value =>
        let (listed, settled) := settledGet store problem.variables x value got
        let declared: x ∈ store.variables :=
          rewrite variables then (Set.containsFromListIff problem.variables x).backward listed
        (Store.valueAdmits store a x value wf within declared settled).flipped
      | None =>
        match m: x ∈ store.variables with
          | True =>
            let listed := (Set.containsFromListIff problem.variables x).forward (rewrite variables at m then m)
            let (value, settled) := allSettled x listed
            Void.impossible
              (Option.noneNotSome value
                (Eq.trans got.flipped (settledGetOf store problem.variables x value listed settled)))
          | False => (within.right x (held => Bool.falseNotTrue (Eq.trans m.flipped held))).flipped)
  let settledAll: problem.variables.all (variable => (store.value variable).isSome) = True :=
    (List.allReads problem.variables _).backward (x listed =>
      let (value, settled) := allSettled x listed
      rewrite settled)
  let holdAll: problem.constraints.all (.holds assignment) = True :=
    (List.allReads problem.constraints _).backward (c member => rewrite same then solution.right c member)
  rewrite settledAll, holdAll then Inl same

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
theorem reachesStep ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (network: Aoc.Common.Propagation.Network v d) (limit: Option Nat) (pending: Set v) (narrowed: Store v d) (chosen: v)
    (a: Assignment v d) (acc: (List (Assignment v d), Set v)) (value: d)
    (reached: Reaches a limit acc):
    Reaches a limit (searchStep problem network limit pending narrowed chosen acc value) :=
  match acc with
    | (sofar, unbounded) =>
      match applied: narrowed.apply (Keep chosen (Set.singleton value)) with
        | None => reached
        | Some child =>
          let more := searchChild problem network (limit.map (enough => enough - sofar.length)) pending chosen child
          match reached with
            | Inl inSofar => Inl (List.memAppendLeft a sofar more.fst inSofar)
            | Inr (Inl (x, inUnbounded)) => Inr (Inl (x, Set.containsUnionLeft unbounded more.snd x inUnbounded))
            | Inr (Inr (count, isLimit, enough)) =>
              Inr (Inr (count, isLimit, arithmetic [enough, List.lengthAppend sofar more.fst]))

--| The branch whose search reaches `a` shows it, whatever was found before it.
theorem reachesBranch ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (network: Aoc.Common.Propagation.Network v d) (limit: Option Nat) (pending: Set v) (narrowed child: Store v d)
    (chosen: v) (a: Assignment v d) (acc: (List (Assignment v d), Set v)) (value: d)
    (applied: narrowed.apply (Keep chosen (Set.singleton value)) = Some child)
    (below: ∀ (inner: Option Nat) => Reaches a inner (searchChild problem network inner pending chosen child)):
    Reaches a limit (searchStep problem network limit pending narrowed chosen acc value) :=
  match acc with
    | (sofar, unbounded) =>
      match again: narrowed.apply (Keep chosen (Set.singleton value)) with
        | Some branch =>
          rewrite Option.someInjective applied then
            let inner := limit.map (enough => enough - sofar.length)
            let more := searchChild problem network inner pending chosen child
            match below inner with
              | Inl inMore => Inl (List.memAppendRight a sofar more.fst inMore)
              | Inr (Inl (x, inAlso)) => Inr (Inl (x, Set.containsUnionRight unbounded more.snd x inAlso))
              | Inr (Inr (count, isLimit, enough)) =>
                match limit with
                  | Some total =>
                    let same: total - sofar.length = count := Option.someInjective isLimit
                    Inr (Inr (total, byComputing, arithmetic [same, enough, List.lengthAppend sofar more.fst]))

--| Search from a store admitting a solution, of a lawful problem, finds it unless it stops at
--| variables without finite candidates or at its limit. By induction on the pending variables, as
--| `search` recurs, with the invariant "non-pending variables stay settled" (`SettledOff`):
--| propagation keeps the solution (`propagateKeeps`); at a leaf every variable is settled, pending
--| ones because search found nothing to branch on, the others by the invariant, so the leaf is the
--| solution (`leafComplete`); else the branch at the solution's value keeps it, settles the
--| variable branched on (`keepWithin`, `keepOnly`), and its search reaches it (`reachesBranch`).
theorem searchComplete ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (a: Assignment v d)
    (lawful: problem.Lawful) (solution: problem.Solution a) (limit: Option Nat) (pending: Set v)
    (agenda: Aoc.Common.Propagation.Agenda v) (store: Store v d)
    (wf: Store.WellFormed v d store) (within: store.Admits a)
    (variables: store.variables = problem.variables.toSet)
    (declared: ∀ (x: v) => x ∈ pending → x ∈ problem.variables)
    (off: SettledOff problem pending store a):
    Reaches a limit (problem.search problem.network limit pending agenda store)
    decreasing pending.size
:=
  let stop := limit == Some 0
  match zero: stop with
    | True =>
      rewrite Problem.search.eq.ifTrue problem problem.network limit pending agenda store zero then
        Inr (Inr (0, limitZero limit zero, arithmetic))
    | False =>
      let (next, ran, admits, wfNext) :=
        Propagation.Network.propagateKeeps problem agenda store a lawful wf solution within
      let narrower := Network.propagateNarrows problem.network agenda store next ran
      let keeps := Network.propagateRelates Store.KeepsWithin keepsWithinStepwise problem.network agenda store next ran
      let (_, variablesNext, _) := narrower
      let variablesNow: next.variables = problem.variables.toSet := Eq.trans variablesNext variables
      let offNext := settledOffAfter problem pending store next a off narrower keeps
      let branching :=
        pending.toList.filter (variable => searchChoices next variable > 1) |> .minBy (searchChoices next)
      match picked: branching with
        | None =>
          let unbounded := pending.filter (variable => next.count variable == None)
          match none: unbounded.isEmpty with
            | True =>
              rewrite Problem.search.eq.ifFalse.ok.none.ifTrue problem problem.network limit pending agenda store zero
                      next ran picked none then
                Inl
                  (leafComplete problem next a wfNext admits solution variablesNow (x listed =>
                    let declaredX: x ∈ next.variables :=
                      rewrite variablesNow then (Set.containsFromListIff problem.variables x).backward listed
                    match inPending: x ∈ pending with
                      | True => pendingSettled next pending a x wfNext admits declaredX inPending picked none
                      | False =>
                        let ((cs, there), only) :=
                          offNext x listed (held => Bool.falseNotTrue (Eq.trans inPending.flipped held))
                        settledOfOnly next a x cs wfNext admits declaredX there only))
            | False =>
              rewrite Problem.search.eq.ifFalse.ok.none.ifFalse problem problem.network limit pending agenda store zero
                      next ran picked none then
                let (x, member) := Set.memOfNotEmpty unbounded none
                Inr (Inl (x, member))
        | Some chosen =>
          let (filtered, _) := List.minBySome _ (searchChoices next) chosen picked
          let (inPending, several) := List.memFilter pending.toList _ filtered
          let present := (Set.memToList pending chosen).forward inPending
          let listed := declared chosen present
          let member: chosen ∈ next.variables :=
            rewrite variablesNow then (Set.containsFromListIff problem.variables chosen).backward listed
          let (count, counted, more) := choicesSeveral next chosen several
          let (value, got, allowed) := admits.left chosen member
          let (cs, found, _) := countCandidates next chosen count wfNext counted
          let inValues: value ∈ ((next.candidates chosen).getOrElse Set.empty).toList :=
            rewrite found then (Set.memToList cs value).backward (candidatesOfAllows next chosen cs value found allowed)
          let permits: (Keep chosen (Set.singleton value): Pruning v d).Permits next a := _ other gotOther =>
            (Set.containsInsertIff Set.empty value other).backward
              (Inl (Option.someInjective (Eq.trans gotOther.flipped got)))
          let (child, applied, childAdmits) :=
            applyAdmits next (Keep chosen (Set.singleton value)) a wfNext admits permits
          let childWf := Store.applyWellFormed next child (Keep chosen (Set.singleton value)) wfNext applied
          let childNarrower := Store.applyNarrows next child (Keep chosen (Set.singleton value)) applied
          let (_, childVariables, _) := childNarrower
          let childOff: SettledOff problem (pending.remove chosen) child a := x listedX out =>
            if same: x = chosen then
              rewrite same then
                (
                  keepWithin next child chosen value count counted more member applied,
                  y allowedY =>
                    rewrite keepOnly next child chosen value count counted more member applied y allowedY then got
                )
            else
              let wasOut: x ∉ pending := held => out (rewrite Set.containsRemoveOther pending chosen x same then held)
              settledOffAfter problem pending next child a offNext childNarrower
                (Store.applyKeepsWithin next child (Keep chosen (Set.singleton value)) applied)
                x
                listedX
                wasOut
          rewrite searchBranches problem problem.network limit pending agenda store next chosen zero ran picked then
            foldReaches
              (Reaches a limit)
              (searchStep problem problem.network limit pending next chosen)
              ((next.candidates chosen).getOrElse Set.empty).toList
              ([], Set.empty)
              value
              inValues
              (acc =>
                reachesBranch problem problem.network limit pending next child chosen a acc value applied (inner =>
                  searchComplete problem a lawful solution inner
                    (pending.remove chosen)
                    (problem.network.wake child { queue = Set.empty, changed = Map.empty } chosen)
                    child
                    childWf
                    childAdmits
                    (Eq.trans childVariables variablesNow)
                    (x inRest =>
                      if same: x = chosen then
                        Void.impossible
                          (Bool.falseNotTrue
                            (Eq.trans (Set.containsRemove pending chosen).flipped (rewrite same at inRest then inRest)))
                      else declared x (rewrite Set.containsRemoveOther pending chosen x same at inRest then inRest))
                    childOff
                    [decreasing := Set.removeSmaller pending chosen present]))
              (acc other reached => reachesStep problem problem.network limit pending next chosen a acc other reached)

--| Search from the problem's start reaches every solution of a lawful problem.
theorem searchFromReaches ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (a: Assignment v d)
    (lawful: problem.Lawful) (solution: problem.Solution a) (limit: Option Nat):
    Reaches a limit
      (problem.search problem.network limit problem.variables.toSet problem.network.everything problem.store) :=
  searchComplete problem a lawful solution limit problem.variables.toSet problem.network.everything problem.store
    (Problem.storeWellFormed problem)
    solution.left
    byComputing
    (x member => (Set.containsFromListIff problem.variables x).forward member)
    (x listed out => Void.impossible (out ((Set.containsFromListIff problem.variables x).backward listed)))

theorem completeInjective ∀ [auto ordV: Ord v] [x y: r] (same: (Complete x: Completeness v d r) = Complete y): x = y :=
  cases

theorem unboundedNotComplete ∀ [auto ordV: Ord v] [variables: Set v] [found: List (Assignment v d)] [result: r]
    (same: (Unbounded variables found: Completeness v d r) = Complete result):
    Void :=
  cases

--| `searchFrom` finishing means search left no variable without finite candidates.
theorem searchFromComplete ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (limit: Option Nat) (found: List (Assignment v d))
    (finished: problem.searchFrom limit = Complete found):
    found = (problem.search problem.network limit problem.variables.toSet problem.network.everything problem.store).fst
      ∧ (problem.search problem.network limit problem.variables.toSet problem.network.everything
          problem.store).snd.isEmpty :=
  match r: problem.search problem.network limit problem.variables.toSet problem.network.everything problem.store with
    | (result, unbounded) =>
      match e: unbounded.isEmpty with
        | True => ((completeInjective finished).flipped, byComputing)

--| A finished unlimited search found every solution.
theorem Problem.solutionsComplete ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (all: List (Assignment v d)) (a: Assignment v d) (lawful: problem.Lawful)
    (finished: problem.solutions = Complete all) (solution: problem.Solution a):
    a ∈ all :=
  let (same, empty) := searchFromComplete problem None all finished
  match searchFromReaches problem a lawful solution None with
    | Inl inFound => rewrite same then inFound
    | Inr (Inl (x, inUnbounded)) =>
      Void.impossible (Bool.falseNotTrue (Eq.trans (Set.notEmptyOfMem _ x inUnbounded).flipped empty))
    | Inr (Inr (count, isLimit, _)) => Void.impossible (Option.noneNotSome count isLimit)

--| Under a limit, `Complete` means "all" only if the limit wasn't reached.
theorem Problem.solutionsUpToComplete ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (n: Nat)
    (found: List (Assignment v d)) (a: Assignment v d) (lawful: problem.Lawful)
    (finished: problem.solutionsUpTo n = Complete found)
    (room: found.length < n) (solution: problem.Solution a):
    a ∈ found :=
  let (same, empty) := searchFromComplete problem (Some n) found finished
  match searchFromReaches problem a lawful solution (Some n) with
    | Inl inFound => rewrite same then inFound
    | Inr (Inl (x, inUnbounded)) =>
      Void.impossible (Bool.falseNotTrue (Eq.trans (Set.notEmptyOfMem _ x inUnbounded).flipped empty))
    | Inr (Inr (count, isLimit, enough)) =>
      let roomThere := rewrite same at room then room
      Void.impossible (arithmetic [Option.someInjective isLimit, enough, roomThere])

theorem oneInjective ∀ [x y: a] (same: (OneSolution x: Uniqueness a) = OneSolution y): x = y := cases

theorem severalFirst ∀ [x y z w: a] (same: (SeveralSolutions x y: Uniqueness a) = SeveralSolutions z w): x = z := cases

theorem severalSecond ∀ [x y z w: a] (same: (SeveralSolutions x y: Uniqueness a) = SeveralSolutions z w): y = w := cases

theorem noneNotOne ∀ [x: a] (same: (NoSolution: Uniqueness a) = OneSolution x): Void := cases

theorem unboundedFound ∀ [auto ordV: Ord v] [variables others: Set v] [found more: List (Assignment v d)]
    (same: (Unbounded variables found: Completeness v d r) = Unbounded others more):
    found = more :=
  cases

--| Everything found under a limit is a solution.
theorem upToSound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (n: Nat) (s: Assignment v d)
    (found: s ∈ problem.solutionsUpTo n |> Completeness.found):
    problem.Solution s :=
  Problem.searchFromSound problem (Some n) s found

--| Nothing is found twice under a limit.
theorem upToDistinct ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (n: Nat):
    (problem.solutionsUpTo n |> Completeness.found).Distinct :=
  let same: (problem.solutionsUpTo n |> Completeness.found)
    = (problem.search problem.network (Some n) problem.variables.toSet problem.network.everything problem.store).fst :=
    searchFromFound problem (Some n)
  rewrite same then
    searchDistinct problem problem.network
      (Some n)
      problem.variables.toSet
      problem.network.everything
      problem.store
      (narrowedRefl problem.store)
      (x member => (Set.containsFromListIff problem.variables x).forward member)

--| The first two found under a limit of two are solutions, and differ.
theorem firstTwo ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (s t: Assignment v d) (rest: List (Assignment v d))
    (listed: (problem.solutionsUpTo 2 |> Completeness.found) = [s, t, ..rest]):
    problem.Solution s ∧ problem.Solution t ∧ s ≠ t :=
  let distinct := upToDistinct problem 2
  let (notLater, _) := rewrite listed at distinct then distinct
  (
    upToSound problem 2 s (rewrite listed then Inl byComputing),
    upToSound problem 2 t (rewrite listed then Inr (Inl byComputing)),
    same => notLater (Inl same.flipped)
  )

--| `only` finding one solution means it is the only one.
theorem Problem.onlyOne ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (s: Assignment v d) (lawful: problem.Lawful)
    (one: problem.only = Complete (OneSolution s)):
    problem.Solution s ∧ ∀ (t: Assignment v d) => problem.Solution t → t = s :=
  match r: problem.solutionsUpTo 2 with
    | Complete found =>
      match found with
        | [x] =>
          let same: x = s := oneInjective (completeInjective one)
          (
            upToSound problem 2 s (rewrite r then Inl same),
            t solution =>
              match Problem.solutionsUpToComplete problem 2 [x] t lawful r byComputing solution with
                | Inl isT => Eq.trans isT.flipped same
                | Inr none => Void.impossible none
          )
    | Unbounded variables found =>
      match found with
        | [x] => Void.impossible (unboundedNotComplete one)

--| `only` finding two means two different solutions; no lawfulness needed.
theorem Problem.onlySeveral ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d) (s t: Assignment v d)
    (two: problem.only = Complete (SeveralSolutions s t)):
    problem.Solution s ∧ problem.Solution t ∧ s ≠ t :=
  match r: problem.solutionsUpTo 2 with
    | Complete found =>
      match found with
        | [x, y, ..rest] =>
          let picked := completeInjective two
          rewrite <- severalFirst picked, <- severalSecond picked then firstTwo problem x y rest (rewrite r)
    | Unbounded variables found =>
      match found with
        | [x, y, ..rest] =>
          let picked := completeInjective two
          rewrite <- severalFirst picked, <- severalSecond picked then firstTwo problem x y rest (rewrite r)

--| `only` finding none means there is none.
theorem Problem.onlyNone ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (a: Assignment v d) (lawful: problem.Lawful)
    (none: problem.only = Complete NoSolution):
    ¬problem.Solution a :=
  solution =>
    match r: problem.solutionsUpTo 2 with
      | Complete found =>
        match found with
          | [] => Problem.solutionsUpToComplete problem 2 [] a lawful r byComputing solution
          | [x] => noneNotOne (completeInjective none).flipped
      | Unbounded variables found =>
        match found with
          | [x] => unboundedNotComplete none

--| `Unbounded` from `only` promises only soundness and at most one solution found.
theorem Problem.onlyUnbounded ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: Problem v d)
    (variables: Set v) (found: List (Assignment v d))
    (unbounded: problem.only = Unbounded variables found):
    found.length ≤ 1 ∧ ∀ (s: Assignment v d) => s ∈ found → problem.Solution s :=
  match r: problem.solutionsUpTo 2 with
    | Unbounded others result =>
      match result with
        | [] =>
          let same := unboundedFound unbounded
          rewrite <- same then (byComputing, s inNil => Void.impossible inNil)
        | [x] =>
          let same := unboundedFound unbounded
          rewrite <- same then (byComputing, s member => upToSound problem 2 s (rewrite r then member))
