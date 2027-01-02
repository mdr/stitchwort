--| (g) What isn't listed as out of date is up to date, and what is listed isn't.
namespace Mk.Proofs
import Mk (..)
import Mk.Spec (..)
import Std (Bool, List, Map, Option, Set, Text)

--| A source is out of date only when it doesn't exist.
theorem staleSource ∀ (graph: Graph) (stamps: Stamps) (phony: Set Text) (name: Text)
    (source: name ∉ graph)
    (stale: OutOfDate graph stamps phony name):
    name ∈ phony ∨ stamps.get name = None :=
  match stale with
    | IsPhony _ isPhony => Inl isPhony
    | DoesNotExist _ absent => Inr absent
    | IsOlder _ _ listed _ _ _ _ _ => (source (listedByTarget graph _ _ listed)).impossible
    | NeedsStale _ _ listed _ => (source (listedByTarget graph _ _ listed)).impossible

--| A key of a map with an entry added is the new one or an old one.
theorem oldOrNew ∀ [v: Type] (map: Map Text v) (key other: Text) (value: v)
    (member: other ∈ map.insert key value):
    other = key ∨ other ∈ map :=
  if same: other = key then Inl same
  let (_, got) := Map.getOfContains (map.insert key value) other member
  Inr (Map.containsOfGet map other _ (rewrite Map.getInsertOther map key value other same at got then got))

theorem notThere ∀ (stamps: Stamps) (name: Text) (lost: name ∉ stamps): stamps.get name = None :=
  match got: stamps.get name with
    | None => byComputing
    | Some time => (lost (Map.containsOfGet stamps name time got)).impossible

--| A reason is found for what is out of date.
theorem reasonFound ∀ (graph: Graph) (stamps: Stamps) (phony: Set Text) (found: Map Text Reason) (name: Text)
    (known: ∀ (need ∈ graph.needs name) => need ∈ graph → OutOfDate graph stamps phony need → need ∈ found)
    (stale: OutOfDate graph stamps phony name):
    reasonFor graph stamps phony found name ≠ None :=
  none =>
    if marked: name ∈ phony then (match (rewrite marked at none then none) with | ())
    rewrite Bool.falseOfNotTrue _ marked at none then
      match made: stamps.get name with
        | Some time =>
          match first: (graph.needs name).find (need => need ∈ found || need ∉ stamps || need ∈ phony) with
            | None =>
              match second: (graph.needs name).find (stamps.newer time) with
                | None =>
                  match stale with
                    | IsPhony _ isPhony => marked isPhony
                    | DoesNotExist _ absent => (match made.flipped.trans absent with | ())
                    | IsOlder _ need listed before changed madeAt changedAt older =>
                      let sameTime: time = before := Option.someInjective (made.flipped.trans madeAt)
                      let notNewer: stamps.newer time need = False := List.findNoneFails _ _ second need listed
                      rewrite changedAt at notNewer then arithmetic
                    | NeedsStale _ need listed old =>
                      let quiet := List.findNoneFails _ _ first need listed
                      if target: need ∈ graph then quiet.left.read (known need listed target old).read
                      match staleSource graph stamps phony need target old with
                        | Inl isPhony => quiet.right.right.read isPhony.read
                        | Inr absent => (rewrite absent at quiet then (match quiet.right with | ()))

--| A reason that is found is one.
theorem reasonTrue ∀ (graph: Graph) (stamps: Stamps) (phony: Set Text) (found: Map Text Reason)
    (name: Text) (reason: Reason)
    (right: ∀ (need ∈ found) => OutOfDate graph stamps phony need)
    (because: reasonFor graph stamps phony found name = Some reason):
    OutOfDate graph stamps phony name :=
  if marked: name ∈ phony then IsPhony name marked
  rewrite Bool.falseOfNotTrue _ marked at because then
    match made: stamps.get name with
      | None => DoesNotExist name made
      | Some time =>
        match first: (graph.needs name).find (need => need ∈ found || need ∉ stamps || need ∈ phony) with
          | Some need =>
            let (passes, listed) := List.findSome _ _ _ first
            match passes with
              | Inl old => NeedsStale name need listed (right need old)
              | Inr (Inr isPhony) => NeedsStale name need listed (IsPhony need isPhony)
              | Inr (Inl lost) =>
                NeedsStale name need listed (DoesNotExist need (notThere stamps need (there => lost.read there.read)))
          | None =>
            match second: (graph.needs name).find (stamps.newer time) with
              | Some need =>
                let (newer, listed) := List.findSome _ _ _ second
                match changedAt: stamps.get need with
                  | Some changed => IsOlder name need listed time changed made changedAt newer

theorem staleFound ∀ (graph: Graph) (stamps: Stamps) (phony: Set Text) (names: List Text)
    (layered: Layered graph names) (name: Text)
    (member: name ∈ names)
    (stale: OutOfDate graph stamps phony name):
    name ∈ staleAmong graph stamps phony names :=
  match names with
    | [first, ..rest] =>
      let (_, below, lower) := layered
      match because: reasonFor graph stamps phony (staleAmong graph stamps phony rest) first with
        | Some reason =>
          match member with
            | Inl same => rewrite same then Map.containsInsertSame _ _ _
            | Inr later =>
              Map.containsInsertKeeps _ first reason name (staleFound graph stamps phony rest lower name later stale)
        | None =>
          match member with
            | Inl same =>
              let known := need listed target old =>
                staleFound graph stamps phony rest lower need (below need listed target) old
              (reasonFound graph stamps phony _ first known (rewrite same then stale) because).impossible
            | Inr later => staleFound graph stamps phony rest lower name later stale

theorem staleTrue ∀ (graph: Graph) (stamps: Stamps) (phony: Set Text) (names: List Text) (name: Text)
    (listed: name ∈ staleAmong graph stamps phony names):
    OutOfDate graph stamps phony name :=
  match names with
    | [first, ..rest] =>
      match because: reasonFor graph stamps phony (staleAmong graph stamps phony rest) first with
        | Some reason =>
          match oldOrNew _ first name reason listed with
            | Inl same =>
              rewrite same then
                reasonTrue graph stamps phony _ first reason
                  (need old => staleTrue graph stamps phony rest need old)
                  because
            | Inr old => staleTrue graph stamps phony rest name old
        | None => staleTrue graph stamps phony rest name listed

--| (g) Of what the target needs, a target that isn't listed by `mk stale` is up
--| to date.
theorem unlistedUpToDate ∀ (graph: Graph) (stamps: Stamps) (phony: Set Text) (target: Text) (done: Done)
    (ran: graph.plan target = Finished done):
    OthersUpToDate graph stamps phony target (done.stale graph stamps phony) :=
  name isTarget needed unlisted stale =>
    let member := finishedHasAll graph target done ran name isTarget needed
    let found :=
      staleFound graph stamps phony done.names (planWalks graph target done ran).sound.layered name member stale
    unlisted (List.memFilter.backward ((List.memReverse name done.names).backward member, found))

--| And what `mk stale` lists is out of date.
theorem listedOutOfDate ∀ (graph: Graph) (stamps: Stamps) (phony: Set Text) (done: Done):
    ∀ (name ∈ done.stale graph stamps phony) => OutOfDate graph stamps phony name :=
  name listed => staleTrue graph stamps phony done.names name (List.memFilter.forward listed).right
