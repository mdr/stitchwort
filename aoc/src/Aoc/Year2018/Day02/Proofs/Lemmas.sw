--| Generic lemmas for part 2: what `groupByMulti` files under a key, and how
--| an ID's letters with one position blanked out compare with another's.

namespace Aoc.Year2018.Day02.Proofs
import Aoc.Year2018.Day02 (..)
import Std (Bool, DecEq, Eq, List, Map, NonEmptyList, Option, Ord)

--| A group's elements, or none.
def groupList (group: Option (NonEmptyList a)): List a := match group with
  | None => []
  | Some g => g.toList

theorem nonEmptyGroupList ∀ (group: Option (NonEmptyList a)): List.nonEmpty (groupList group) = group :=
  match group with
    | None => byComputing
    | Some { head, tail } => byComputing

theorem groupListNonEmpty ∀ (xs: List a): groupList (List.nonEmpty xs) = xs := match xs with
  | [] | [_, .._] => byComputing

theorem groupListCombine ∀ (x: a) (found: Option (NonEmptyList a)):
    groupList (Some (Map.Tree.combine (later earlier => earlier.append later) (NonEmptyList.singleton x) found))
      = groupList found ++ [x] :=
  match found with
    | None => byComputing
    | Some old => NonEmptyList.appendToList old (NonEmptyList.singleton x)

--| `lookupWithOnto` over two lists in turn is the second run from the first's result.
theorem lookupWithOntoAppend ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (found: Option v) (ys zs: List (k, v)):
    Map.lookupWithOnto f key found (ys ++ zs) = Map.lookupWithOnto f key (Map.lookupWithOnto f key found ys) zs :=
  match ys with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      match e: Ord.compare key kk with
        | Equal => lookupWithOntoAppend f key (Some (Map.Tree.combine f vv found)) rest zs
        | Less | Greater => lookupWithOntoAppend f key found rest zs

--| `lookupWithOnto` over one element's keys adds the element once for each
--| time `key` is among them.
theorem lookupOntoOne ∀ [auto ord: Ord k] (key: k) (found: Option (NonEmptyList a)) (x: a) (ks: List k):
    Map.lookupWithOnto (later earlier => earlier.append later) key found (ks.map (kk => (kk, NonEmptyList.singleton x)))
      = List.nonEmpty (groupList found ++ [for kk in ks, if Map.Spec.sameKey key kk => x]) :=
  match ks with
    | [] => rewrite List.appendNil (groupList found), nonEmptyGroupList found
    | [kk, ..rest] =>
      match e: Ord.compare key kk with
        | Equal =>
          rewrite lookupOntoOne key
                (Some (Map.Tree.combine (later earlier => earlier.append later) (NonEmptyList.singleton x) found))
                x
                rest,
              groupListCombine x found,
              List.appendAssoc (groupList found) [x] _
        | Less | Greater => lookupOntoOne key found x rest

--| `lookupWithOnto` over every element's keys adds the elements with `key`
--| among their keys, in list order. By induction on the list: each element's
--| pairs are a first run (`lookupWithOntoAppend`), and `lookupOntoOne` says
--| what it adds.
theorem lookupOntoAll ∀ [auto ord: Ord k] (key: k) (found: Option (NonEmptyList a)) (xs: List a) (keys: a → List k):
    Map.lookupWithOnto
      (later earlier => earlier.append later)
      key
      found
      [for x in xs, kk in keys x => (kk, NonEmptyList.singleton x)]
      = List.nonEmpty (groupList found ++ [for x in xs, kk in keys x, if Map.Spec.sameKey key kk => x]) :=
  match xs with
    | [] => rewrite List.appendNil (groupList found), nonEmptyGroupList found
    | [x, ..rest] =>
      let firstThenRest: Map.lookupWithOnto
        (later earlier => earlier.append later)
        key
        found
        [for y in [x, ..rest], kk in keys y => (kk, NonEmptyList.singleton y)]
        = List.nonEmpty
          (groupList (List.nonEmpty (groupList found ++ [for kk in keys x, if Map.Spec.sameKey key kk => x]))
            ++ [for y in rest, kk in keys y, if Map.Spec.sameKey key kk => y]) :=
        rewrite lookupWithOntoAppend _ key found ((keys x).map (kk => (kk, NonEmptyList.singleton x))) _,
            lookupOntoAll key _ rest keys,
            lookupOntoOne key found x (keys x)
      rewrite firstThenRest,
          groupListNonEmpty _,
          List.appendAssoc (groupList found) [for kk in keys x, if Map.Spec.sameKey key kk => x] _

--| What `groupByMulti` files under `key`: each element with `key` among its
--| keys, once for each time, in list order.
theorem getGroupByMulti ∀ [auto ord: Ord k] (xs: List a) (keys: a → List k) (key: k):
    (groupByMulti xs keys).get key = List.nonEmpty [for x in xs, kk in keys x, if Map.Spec.sameKey key kk => x] :=
  rewrite Map.getFromListWith [for x in xs, kk in keys x => (kk, NonEmptyList.singleton x)] key _ then
    lookupOntoAll key None xs keys

theorem toListOfNonEmpty ∀ (xs: List a) (group: NonEmptyList a)
    (made: List.nonEmpty xs = Some group):
    group.toList = xs :=
  calc group.toList
    _ = groupList (Some group) := byComputing
    _ = groupList (List.nonEmpty xs) := rewrite made
    _ = xs := groupListNonEmpty xs

theorem sameKeySelf ∀ [auto ord: Ord k] (key: k): Map.Spec.sameKey key key = True := rewrite Ord.compareSelf key

--| A group `groupByMulti` files under `key` holds exactly the elements with `key` among their keys.
theorem memGroupByMulti ∀ [auto ord: Ord k] (xs: List a) (keys: a → List k) (key: k) (group: NonEmptyList a)
    (filed: (groupByMulti xs keys).get key = Some group) (x: a):
    x ∈ group.toList ↔ x ∈ xs ∧ key ∈ keys x :=
  let elements: group.toList = [for y in xs, kk in keys y, if Map.Spec.sameKey key kk => y] :=
    toListOfNonEmpty _ group (rewrite <- getGroupByMulti xs keys key then filed)
  let reading := List.memFlatMapFilterMapIf xs keys (y kk => Map.Spec.sameKey key kk) (y kk => y) x
  rewrite elements then
    {
      forward = member =>
        let (y, kk, inXs, inKeys, same, isY) := reading.forward member
        rewrite isY then (inXs, rewrite Map.Spec.sameKeySound key kk same then inKeys),
      backward = (inXs, inKeys) => reading.backward (x, key, inXs, inKeys, sameKeySelf key, byComputing)
    }

--| An element with `key` among its keys is in a group `groupByMulti` files under `key`.
theorem groupByMultiHas ∀ [auto ord: Ord k] (xs: List a) (keys: a → List k) (key: k) (x: a)
    (inXs: x ∈ xs)
    (inKeys: key ∈ keys x):
    ∃ (group: NonEmptyList a) => (groupByMulti xs keys).get key = Some group ∧ x ∈ group.toList :=
  let reading := List.memFlatMapFilterMapIf xs keys (y kk => Map.Spec.sameKey key kk) (y kk => y) x
  let member := reading.backward (x, key, inXs, inKeys, sameKeySelf key, byComputing)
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
    toListOfNonEmpty _ group (rewrite <- getGroupByMulti xs keys key then filed)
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

--| A list with no element twice and more than one element has two different ones.
theorem twoApart ∀ (xs: List a)
    (distinct: List.Distinct xs)
    (long: 1 < xs.length):
    ∃ (x: a) (y: a) => x ∈ xs ∧ y ∈ xs ∧ x ≠ y :=
  match xs, distinct with
    | [x, y, ..rest], (notLater, _) =>
      (x, y, Inl byComputing, Inr (Inl byComputing), same => notLater (Inl same.flipped))

--| Two different elements make a list longer than one.
theorem longOfApart ∀ (xs: List a) (x y: a) (hasX: x ∈ xs) (hasY: y ∈ xs) (apart: x ≠ y): 1 < xs.length :=
  match xs, hasX, hasY with
    | [z], Inl isX, Inl isY => (apart (isX.flipped.trans isY)).impossible
    | [z], Inr no, _ => no.impossible
    | [z], Inl _, Inr no => no.impossible
    | [_, _, .._], _, _ => arithmetic

theorem mapSomeInjective ∀ (u v: List c) (same: u.map Some = v.map Some): u = v := match u, v with
  | [], [] => byComputing
  | [x, ..u1], [y, ..v1] =>
    List.consEqOfEq x y u1 v1
      (Option.someInjective (Eq.cong (.headOr None) same))
      (mapSomeInjective u1 v1 (List.consTailEq _ _ _ _ same))

theorem somesMapSome ∀ (u: List c): (u.map Some).somes = u := match u with
  | [] => byComputing
  | [x, ..rest] => rewrite somesMapSome rest

--| A list compared with itself differs nowhere.
theorem noneApartSelf ∀ [auto eq: DecEq c] (u: List c): (List.zip u u).count (pair => pair.fst != pair.snd) = 0 :=
  match u with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.countCons (List.zip rest rest) (MkPair x x) (pair => pair.fst != pair.snd),
          DecEq.neSelf x,
          noneApartSelf rest

--| A list compared with itself has all its elements in common.
theorem commonSelf ∀ [auto eq: DecEq c] (u: List c):
    ((List.zip u u).filter (pair => pair.fst == pair.snd)).map .fst = u :=
  match u with
    | [] => byComputing
    | [x, ..rest] => rewrite DecEq.refl x, commonSelf rest

--| Two lists of one length that differ nowhere are the same.
theorem eqOfNoneApart ∀ [auto eq: DecEq c] (u v: List c)
    (lengths: u.length = v.length)
    (none: (List.zip u v).count (pair => pair.fst != pair.snd) = 0):
    u = v :=
  match u, v with
    | [], [] => byComputing
    | [], [_, .._] => (arithmetic: Void).impossible
    | [_, .._], [] => (arithmetic: Void).impossible
    | [x, ..u1], [y, ..v1] =>
      let counted := rewrite List.countCons (List.zip u1 v1) (MkPair x y) (pair => pair.fst != pair.snd) at none
      match e: ((x != y): Bool) with
        | True => (arithmetic: Void).impossible
        | False => List.consEqOfEq x y u1 v1 (DecEq.neFalse x y e) (eqOfNoneApart u1 v1 (arithmetic) (arithmetic))

--| A list's elements with one position blanked out show where the blank is:
--| two such lists are equal only with the blank at the same position.
theorem blankSamePosition ∀ (u v: List c) (i j: Nat)
    (inU: i < u.length)
    (same: (u.map Some).set i None = (v.map Some).set j None):
    i = j :=
  match u, v, i, j with
    | [x, .._], [y, .._], Zero, Zero => byComputing
    | [x, .._], [y, .._], Zero, Succ _ => (Option.noneNotSome y (Eq.cong (.headOr None) same)).impossible
    | [x, .._], [y, .._], Succ _, Zero => (Option.noneNotSome x (Eq.cong (.headOr None) same).flipped).impossible
    | [x, ..u1], [y, ..v1], Succ i1, Succ j1 =>
      Eq.cong Succ (blankSamePosition u1 v1 i1 j1 (arithmetic) (List.consTailEq _ _ _ _ same))
    | [x, .._], [], Zero, _ => (List.consNotNil _ _ same).impossible

--| Two lists that are the same once position `i` is blanked out in both are
--| equal, or differ at that one position and have the elements left in
--| common. By induction on `i`: before the blank the heads are equal, and at
--| the blank the tails are (`mapSomeInjective`), so only the heads can differ.
theorem sameBlank ∀ [auto eq: DecEq c] (u v: List c) (i: Nat)
    (inU: i < u.length)
    (same: (u.map Some).set i None = (v.map Some).set i None):
    u = v
      ∨ (List.zip u v).count (pair => pair.fst != pair.snd) = 1
        ∧ ((List.zip u v).filter (pair => pair.fst == pair.snd)).map .fst = ((u.map Some).set i None).somes :=
  match u, v, i with
    | [x, ..u1], [y, ..v1], Zero =>
      let rest: u1 = v1 := mapSomeInjective u1 v1 (List.consTailEq _ _ _ _ same)
      let counts := List.countCons (List.zip u1 v1) (MkPair x y) (pair => pair.fst != pair.snd)
      match e: x == y with
        | True => Inl (rewrite DecEq.sound e, rest)
        | False => Inr (
          (rewrite rest then rewrite rest, noneApartSelf v1 at counts then counts),
          (rewrite rest, commonSelf v1, somesMapSome v1)
        )
    | [x, ..u1], [y, ..v1], Succ i1 =>
      let first: x = y := Option.someInjective (Eq.cong (.headOr None) same)
      rewrite first then
        match sameBlank u1 v1 i1 (arithmetic) (List.consTailEq _ _ _ _ same) with
          | Inl rest => Inl (rewrite rest)
          | Inr (counted, common) => Inr (
            (rewrite List.countCons (List.zip u1 v1) (MkPair y y) (pair => pair.fst != pair.snd),
                DecEq.neSelf y,
                counted),
            (rewrite DecEq.refl y, common)
          )
    | [x, .._], [], Zero => (List.consNotNil _ _ same).impossible

--| Two lists of one length that differ at exactly one position are the same
--| once that position is blanked out. By induction on the lists: the blank
--| goes at the first pair that differs, after which nothing differs
--| (`eqOfNoneApart`).
theorem blankOfOneApart ∀ [auto eq: DecEq c] (u v: List c)
    (lengths: u.length = v.length)
    (one: (List.zip u v).count (pair => pair.fst != pair.snd) = 1):
    ∃ (i: Nat) => i < u.length ∧ (u.map Some).set i None = (v.map Some).set i None :=
  match u, v with
    | [], [] => (arithmetic: Void).impossible
    | [], [_, .._] => (arithmetic: Void).impossible
    | [_, .._], [] => (arithmetic: Void).impossible
    | [x, ..u1], [y, ..v1] =>
      let counted := rewrite List.countCons (List.zip u1 v1) (MkPair x y) (pair => pair.fst != pair.snd) at one
      match e: ((x != y): Bool) with
        | True =>
          let rest: u1 = v1 := eqOfNoneApart u1 v1 (arithmetic) (arithmetic)
          (0, arithmetic, rewrite rest)
        | False =>
          let (i1, below, blanked) := blankOfOneApart u1 v1 (arithmetic) (arithmetic)
          (Succ i1, arithmetic, List.consEqOfEq (Some x) (Some y) _ _ (rewrite DecEq.neFalse x y e) blanked)

--| A map with no entry passing a test has none under any key.
theorem mapAnyFalse ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool)
    (none: m.any p = False)
    (key: k) (value: v)
    (got: m.get key = Some value):
    p key value = False :=
  (List.anyReadsFalse (Map.toList m) (e => p e.fst e.snd)).forward none
    (key, value)
    ((Map.memToList m key value).backward got)
