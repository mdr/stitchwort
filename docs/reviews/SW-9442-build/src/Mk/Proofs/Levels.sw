--| (h) No two things of one level need each other.
namespace Mk.Proofs
import Mk (..)
import Mk.Spec (..)
import Std (List, Map, Nat, Option, Text)

--| `need` has a lower level than `name`.
type Lower (levels: Map Text Nat) (need name: Text): Prop = {
  low: ∃ (below level: Nat) => levels.get need = Some below ∧ levels.get name = Some level ∧ below < level
}

theorem belowAbove ∀ (levels: Map Text Nat) (needs: List Text) (need: Text) (level: Nat)
    (listed: need ∈ needs)
    (known: levels.get need = Some level):
    level < above levels needs :=
  match needs with
    | [first, ..rest] =>
      match listed with
        | Inl same =>
          let here: levels.get first = Some level := rewrite same then known
          rewrite here then arithmetic [Nat.leMaxLeft (level + 1) (above levels rest)]
        | Inr later =>
          let more := belowAbove levels rest need level later known
          match levels.get first with
            | Some other => arithmetic [more, Nat.leMaxRight (other + 1) (above levels rest)]
            | None => more

theorem hasLevel ∀ (graph: Graph) (names: List Text) (name: Text)
    (member: name ∈ names):
    name ∈ levelsAmong graph names :=
  match names, member with
    | [first, ..rest], Inl same => rewrite same then Map.containsInsertSame _ _ _
    | [first, ..rest], Inr later => Map.containsInsertKeeps _ first _ name (hasLevel graph rest name later)

theorem Lower.insert ∀ (levels: Map Text Nat) (need name key: Text) (level: Nat)
    (lower: Lower levels need name)
    (notNeed: need ≠ key)
    (notName: name ≠ key):
    Lower (levels.insert key level) need name :=
  let (below, here, needAt, nameAt, less) := lower.low
  {
    low = (
      below,
      here,
      rewrite Map.getInsertOther levels key level need notNeed then needAt,
      rewrite Map.getInsertOther levels key level name notName then nameAt,
      less
    )
  }

theorem levelsDrop ∀ (graph: Graph) (names: List Text)
    (layered: Layered graph names) (name need: Text)
    (member: name ∈ names)
    (listed: need ∈ graph.needs name)
    (target: need ∈ graph):
    Lower (levelsAmong graph names) need name :=
  match names with
    | [first, ..rest] =>
      let (fresh, below, lower) := layered
      let apart: ∀ (other ∈ rest) => other ≠ first := other there same => fresh (rewrite <- same then there)
      match member with
        | Inr later =>
          let needLater := Layered.direct graph rest lower name need later listed target
          Lower.insert _ need name first _
            (levelsDrop graph rest lower name need later listed target)
            (apart need needLater)
            (apart name later)
        | Inl same =>
          let needLater := below need (rewrite same then listed) target
          let (level, known) := Map.getOfContains (levelsAmong graph rest) need (hasLevel graph rest need needLater)
          {
            low = (
              level,
              above (levelsAmong graph rest) (graph.needs first),
              rewrite Map.getInsertOther (levelsAmong graph rest) first _ need (apart need needLater) then known,
              rewrite <- same then Map.getInsert _ first _,
              belowAbove _ (graph.needs first) need level (rewrite same then listed) known
            )
          }

theorem Lower.trans ∀ (levels: Map Text Nat) (one two three: Text)
    (first: Lower levels one two)
    (second: Lower levels two three):
    Lower levels one three :=
  let (low, middle, oneAt, twoAt, less) := first.low
  let (again, high, sameAt, threeAt, more) := second.low
  let same: middle = again := Option.someInjective (twoAt.flipped.trans sameAt)
  { low = (low, high, oneAt, threeAt, arithmetic) }

theorem needsLower ∀ (graph: Graph) (names: List Text)
    (layered: Layered graph names) [name other: Text]
    (way: Needs graph name other)
    (member: name ∈ names)
    (target: other ∈ graph):
    Lower (levelsAmong graph names) other name :=
  match way with
    | Directly _ _ listed => levelsDrop graph names layered _ _ member listed target
    | Through _ _ _ listed more =>
      let middleTarget := needyIsTarget graph more
      let step := levelsDrop graph names layered _ _ member listed middleTarget
      let middle := Layered.direct graph names layered _ _ member listed middleTarget
      Lower.trans _ _ _ _ (needsLower graph names layered more middle target) step

--| What `groupBy` puts in one group has one key, and comes from the list.
theorem oneKey ∀ (names: List Text) (key: Text → Nat) (group: List Text)
    (there: group ∈ (names.groupBy key).values.map .toList):
    ∃ (shared: Nat) => ∀ (name ∈ group) => name ∈ names ∧ key name = shared :=
  let (items, among, same) := List.memMap.forward there
  let (shared, got) := (Map.memValues (names.groupBy key) items).forward among
  let kept: (names.filter (name => Map.Spec.sameKey shared (key name))).nonEmpty = Some items :=
    (Map.getGroupBy key shared names).flipped.trans got
  (
    shared,
    name member =>
      let inItems: name ∈ items.toList := rewrite <- same at member then member
      rewrite List.toListOfNonEmpty _ items kept at inItems then
        let (there, keyed) := List.memFilter.forward inItems
        (there, (Map.Spec.sameKeySound shared (key name) keyed).flipped)
  )

--| (h) No two things of one level need each other, directly or not.
theorem levelsIndependent ∀ (graph: Graph) (target: Text) (done: Done)
    (ran: graph.plan target = Finished done):
    ∀ (group ∈ done.levels graph) => Independent graph group :=
  group there one oneIn other otherIn way =>
    let (_, shared) := oneKey done.order _ group there
    let sound := (planWalks graph target done ran).sound
    let (oneMember, oneLevel) := shared one oneIn
    let (otherMember, otherLevel) := shared other otherIn
    let inNames := name => (List.memReverse name done.names).forward
    let isTarget := sound.targets other (inNames other otherMember)
    let (low, high, otherAt, oneAt, less) :=
      (needsLower graph done.names sound.layered way (inNames one oneMember) isTarget).low
    let levels := levelsAmong graph done.names
    let oneIs := Map.getOrSome levels one high 0 oneAt
    let otherIs := Map.getOrSome levels other low 0 otherAt
    arithmetic [oneLevel, otherLevel, oneIs, otherIs]
