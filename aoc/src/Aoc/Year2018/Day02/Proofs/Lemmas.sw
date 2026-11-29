--| Lemmas for part 2 about what `groupByMulti` files under a key.

namespace Aoc.Year2018.Day02.Proofs
import Aoc.Year2018.Day02 (..)
import Std (Eq, List, Map, NonEmptyList, Ord)

--| What `groupByMulti` files under `key`: each element with `key` among its
--| keys, once for each time, in list order.
theorem getGroupByMulti ∀ [auto ord: Ord k] (xs: List a) (keys: a → List k) (key: k):
    (groupByMulti xs keys).get key = List.nonEmpty [for x in xs, kk in keys x, if Map.Spec.sameKey key kk => x] :=
  rewrite Map.getFromListWith [for x in xs, kk in keys x => (kk, NonEmptyList.singleton x)] key _ then
    Map.lookupWithOntoGroupAll key None xs keys

--| A group `groupByMulti` files under `key` holds exactly the elements with `key` among their keys.
theorem memGroupByMulti ∀ [auto ord: Ord k] (xs: List a) (keys: a → List k) (key: k) (group: NonEmptyList a)
    (filed: (groupByMulti xs keys).get key = Some group) (x: a):
    x ∈ group.toList ↔ x ∈ xs ∧ key ∈ keys x :=
  let elements: group.toList = [for y in xs, kk in keys y, if Map.Spec.sameKey key kk => y] :=
    List.toListOfNonEmpty _ group (rewrite <- getGroupByMulti xs keys key then filed)
  let reading := List.memFlatMapFilterMapIf xs keys (y kk => Map.Spec.sameKey key kk) (y kk => y) x
  rewrite elements then
    {
      forward = member =>
        let (y, kk, inXs, inKeys, same, isY) := reading.forward member
        rewrite isY then (inXs, rewrite Map.Spec.sameKeySound key kk same then inKeys),
      backward = (inXs, inKeys) => reading.backward (x, key, inXs, inKeys, Map.Spec.sameKeySelf key, byComputing)
    }

--| An element with `key` among its keys is in a group `groupByMulti` files under `key`.
theorem groupByMultiHas ∀ [auto ord: Ord k] (xs: List a) (keys: a → List k) (key: k) (x: a)
    (inXs: x ∈ xs)
    (inKeys: key ∈ keys x):
    ∃ (group: NonEmptyList a) => (groupByMulti xs keys).get key = Some group ∧ x ∈ group.toList :=
  let reading := List.memFlatMapFilterMapIf xs keys (y kk => Map.Spec.sameKey key kk) (y kk => y) x
  let member := reading.backward (x, key, inXs, inKeys, Map.Spec.sameKeySelf key, byComputing)
  match e: [for y in xs, kk in keys y, if Map.Spec.sameKey key kk => y] with
    | [first, ..rest] => ({ head = first, tail = rest }, (rewrite getGroupByMulti xs keys key, e), member)

--| A group `groupByMulti` files has no element twice, when the list has none
--| and no element has a key twice.
theorem distinctGroupByMulti ∀ [auto ord: Ord k] (xs: List a) (keys: a → List k) (key: k) (group: NonEmptyList a)
    (distinct: List.Distinct xs)
    (distinctKeys: ∀ (x: a) => x ∈ xs → List.Distinct (keys x))
    (filed: (groupByMulti xs keys).get key = Some group):
    List.Distinct group.toList :=
  let elements: group.toList = [for y in xs, kk in keys y, if Map.Spec.sameKey key kk => y] :=
    List.toListOfNonEmpty _ group (rewrite <- getGroupByMulti xs keys key then filed)
  Eq.subst
    (list => List.Distinct list)
    elements.flipped
    (List.distinctFlatMapFilterMapIf xs keys
      (y kk => Map.Spec.sameKey key kk)
      (y kk => y)
      (y => y)
      distinct
      distinctKeys
      (x _ k1 k2 _ _ same1 same2 _ =>
        calc k1
          _ = key := (Map.Spec.sameKeySound key k1 same1).flipped
          _ = k2 := Map.Spec.sameKeySound key k2 same2)
      (x _ kk _ _ => byComputing))
