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

theorem applyAllNarrowsFrom ∀ [auto ordV: Ord v] [auto ordD: Ord d] (prunings: List (Pruning v d))
    (current next: Store v d) (narrowed after: List v)
    (done: prunings.foldLeft (Ok (current, narrowed)) applyStep = Ok (next, after)):
    current.NarrowedTo next :=
  match prunings with
    | [] =>
      let same: current = next := Eq.cong Pair.fst (Result.okInjective done)
      rewrite <- same then narrowedRefl current
    | [p, ..rest] =>
      match applied: current.apply p with
        | None => Void.impossible (Result.errNotOk (Eq.trans (applyStepErr rest p.variable).flipped done))
        | Some stepped =>
          narrowedTrans current stepped next
            (Store.applyNarrows current stepped p applied)
            (applyAllNarrowsFrom rest stepped next _ after done)

theorem Store.applyAllNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store next: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v)
    (applied: store.applyAll prunings = Ok (next, narrowed)):
    store.NarrowedTo next :=
  applyAllNarrowsFrom prunings store next [] narrowed applied

--| Propagation only narrows the store, lawful propagators or not. By induction along `propagate`
--| (the same measure), as `Network.propagateFrom`: each step is an `applyAll`.
theorem Network.propagateNarrows ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Aoc.Common.Propagation.Network v d)
    (agenda: Aoc.Common.Propagation.Agenda v) (store final: Store v d)
    (ran: network.propagate agenda store = Ok final):
    store.NarrowedTo final
    decreasing (store.unbounded, store.size, agenda.queue.size)
:=
  match popped: agenda.queue.popMin with
    | None =>
      let same: store = final :=
        Result.okInjective
          (rewrite Aoc.Common.Propagation.Network.propagate.eq.none network agenda store popped at ran then ran)
      rewrite <- same then narrowedRefl store
    | Some (key, queue) =>
      let rest: Aoc.Common.Propagation.Agenda v := { queue, changed = agenda.changed.remove key }
      let shorter := Set.sizePopMin agenda.queue key queue popped
      match isEntry: network.propagators.get key with
        | None =>
          Network.propagateNarrows network rest store final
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
              let first := Store.applyAllNarrows store next _ narrowed applied
              if fewer: next.unbounded < store.unbounded then
                narrowedTrans store next final first
                  (Network.propagateNarrows network woken next final
                    (rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifTrue network agenda store key
                            queue popped entry isEntry next narrowed applied fewer at ran then
                      ran))
              else if same: next.unbounded = store.unbounded then
                if smaller: next.size < store.size then
                  narrowedTrans store next final first
                    (Network.propagateNarrows network woken next final
                      (rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifTrue network
                              agenda store key queue popped entry isEntry next narrowed applied fewer same
                              smaller at ran then
                        ran))
                else
                  Network.propagateNarrows network rest store final
                    (rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifTrue.ifFalse network
                            agenda store key queue popped entry isEntry next narrowed applied fewer same
                            smaller at ran then
                      ran)
                    [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]
              else
                Network.propagateNarrows network rest store final
                  (rewrite Aoc.Common.Propagation.Network.propagate.eq.alt2.some.alt2.ifFalse.ifFalse network agenda
                          store key queue popped entry isEntry next narrowed applied fewer same at ran then
                    ran)
                  [decreasing := Nat.LexLess3.Third byComputing byComputing shorter]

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
