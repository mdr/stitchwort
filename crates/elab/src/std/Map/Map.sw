--| `Map k v`: finite maps from keys to values, with the ordering of the keys
--| in the map's type: `Map Text Nat` is `Map Text Nat [ord := Text.instOrd]`,
--| and a map built with another ordering has another type. A map is a
--| quotient: its representative is a `Map.Raw`, a weight-balanced search tree
--| (std/Map/Raw.sw), and two representatives with the same entries in key
--| order are the same map. So `m = n` exactly when `m` and `n` have the same
--| entries ([`Map.eqIffToListEq`]), for any type of values, and `==` compares
--| the entries. Each operation is the raw one, lifted with the lemma that it
--| respects `Map.Raw.Equiv` (std/Map/Spec.sw). At run time a map is its tree,
--| in one record.
--| Insertion, lookup and removal take O(log n) comparisons: every
--| representative is balanced, so its tree is at most `3 * log2 (n + 1) + 2`
--| levels deep ([`Map.Raw.heightLog`]); `size` is O(1).
--| `union`, `unionWith`, `intersectWith`, `difference` and `filter` are O(n +
--| m), by merging sorted entry lists (std/Map/Spec.sw, "Bulk operations").
-- (docs/proposals/interfaces.md §7.5, D169)
-- (docs/proposals/map-equality.md §8)
-- docs/proposals/map-set.md.

import Std (Eq)

--| A finite map from keys to values, ordered by the keys: `Map Text Nat` maps texts to numbers.
--| It is a record around the quotient, so that dot notation on a map finds `Map`'s
--| functions (`m.insert 3 "c"`).
type Map (k: Type) (v: Type) [auto ord: Ord k] = {
  raw: Quot (Map.Raw k v [ord := ord]) Map.Raw.Equiv
}

--| The map whose entries are the raw map's.
def Map.ofRaw (rawMap: Map.Raw k v [ord := o]): Map k v [ord := o] := { raw = Quot.mk rawMap }

--| To prove something of every map, prove it of the map of every raw map.
theorem Map.indRaw ∀ [p: Map k v [ord := o] → Prop]
    (h: ∀ (r: Map.Raw k v [ord := o]) => p (Map.ofRaw r)) (m: Map k v [ord := o]):
    p m :=
  match m with | { raw = q } => Quot.ind [p := q' => p { raw = q' }] h q

-- Building

--| The map with no entries.
def Map.empty [auto ord: Ord k]: Map k v := Map.ofRaw Map.Raw.empty

--| The map with one entry, `value` at `key`.
def Map.singleton [auto ord: Ord k] (key: k) (value: v): Map k v := Map.ofRaw (Map.Raw.singleton key value)

--| A map of the pairs; a later pair's value replaces an earlier one's ([`Map.getFromList`]).
--| O(n log n), or O(n) when the keys come in ascending order.
def Map.fromList [auto ord: Ord k] (xs: List (k, v)): Map k v := Map.ofRaw (Map.Raw.fromListFast xs)

--| A map of the pairs, a later pair's value replacing an earlier one's:
--| `Map.fromList` with the list first, so `[(1, "a")].toMap` reads as a
--| method ([`List.toMapFromList`]).
def List.toMap [auto ord: Ord k] (items: List (k, v)): Map k v := Map.fromList items

-- Reading

--| The entries, in key order ([`Map.toListSorted`]), each key once ([`Map.keysDistinct`]).
def Map.toList (m: Map k v [ord := o]): List (k, v) := Quot.lift Map.Raw.toList (a b same => same) m.raw

--| A map lists its entries as `(key, value)` pairs in key order: `Map.toList`.
instance Map.instToList: ToList (Map k v [ord := o]) (k, v) := { toList = Map.toList }

--| The value at `key`, if there is one, in O(log n) comparisons ([`Map.getTimeAtMost`]).
def Map.get [auto ord: Ord k] (m: Map k v) (key: k): Option v :=
  Quot.lift (Map.Raw.get key) (a b same => Map.Raw.getRespects key a b same) m.raw

--| The value at `key`, or `fallback`.
def Map.getOr [auto ord: Ord k] (m: Map k v) (key: k) (fallback: v): v := m.get key |> .getOrElse fallback

--| `m.get key |> .getOrElse fallback` is `m.getOr key fallback`: what the `get-or` lint's fix relies on.
theorem Map.getOrElseGet ∀ [auto ord: Ord k] (m: Map k v) (key: k) (fallback: v):
    Option.getOrElse (m.get key) fallback = m.getOr key fallback :=
  byComputing

--| Whether the map has an entry at `key`.
def Map.contains [auto ord: Ord k] (m: Map k v) (key: k): Bool := match Map.get m key with
  | Some _ => True
  | None => False

--| The number of entries, O(1): the length of `Map.toList` ([`Map.sizeToList`]).
def Map.size (m: Map k v [ord := o]): Nat := Quot.lift Map.Raw.size (a b same => Map.Raw.sizeRespects a b same) m.raw

--| Whether the map has no entries.
def Map.isEmpty (m: Map k v [ord := o]): Bool := Nat.equal m.size 0

--| The keys, in order, each once ([`Map.keysDistinct`]); there are `Map.size` of them ([`Map.lengthKeys`]).
def Map.keys (m: Map k v [ord := o]): List k := m.toList.map Pair.fst

--| The values, in the order of their keys.
def Map.values (m: Map k v [ord := o]): List v := m.toList.map Pair.snd

--| Left fold over the entries in key order: `f (f initial k1 v1) k2 v2`.
--|
--| The callbacks of `Map`'s and `Set`'s `map`, `mapWithKey`, `filter`,
--| `filterMap`, `partition`, `foldLeft`, `foldRight`, `any`, `all`, `count` and
--| `sumBy` may perform abilities, as `List`'s do (`{e}` is the callback's row),
--| with `List`'s promises: the effects run in key order, smallest key first
--| (`foldRight`'s run largest key first); the callback is called at most once
--| per entry; `any` and `all` stop calling it once the answer is decided. With
--| a pure callback the row is empty and this is the tree walk, lifted through
--| the quotient as before, so every lemma about it is unchanged. With an
--| effectful one it is the same function over `Map.toList`: the quotient's
--| lift needs a pure function, and a list of entries has a key order for the
--| effects to follow. (docs/proposals/map-set-effectful-callbacks.md)
def Map.foldLeft (m: Map k v [ord := o]) (initial: b) (f: b → k → v → {e} b): {e} b := match e with
  | Effect.Effects.Empty =>
    Quot.lift (Map.Raw.foldLeft f initial) (a b same => Map.Raw.foldLeftRespects f initial a b same) m.raw
  | Effect.Effects.Ops _ _ => List.foldLeft m.toList initial (acc entry => f acc entry.fst entry.snd)

--| The sum of `f key value` over the entries, in key order: 0 for the empty
--| map, without converting the map to a list first. `Map.example.sumBy
--| (key text => key * text.length)` is `6` for the map `{1: "a", 2: "b", 3: "c"}`.
--| `f` may perform abilities, which run in key order.
def Map.sumBy (m: Map k v [ord := o]) (f: k → v → {e} Nat): {e} Nat :=
  Map.foldLeft m 0 (acc key value => acc + f key value)

-- Changing

--| `value` at `key`; if `key` has a value already, `f value old` (so
--| `Map.insertWith counts key 1 Nat.add` counts; [`Map.getInsertWith`]).
def Map.insertWith [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (f: v → v → v): Map k v := {
  raw = Quot.lift
    (rawMap => (Quot.mk (Map.Raw.insertWith f key value rawMap): Quot (Map.Raw k v) Map.Raw.Equiv))
    (a b same => Quot.sound (Map.Raw.insertWithRespects f key value a b same))
    m.raw
}

--| `value` at `key`, replacing any value there ([`Map.getInsert`]); other keys keep theirs ([`Map.getInsertOther`]).
--| O(log n) comparisons ([`Map.insertTimeAtMost`]).
def Map.insert [auto ord: Ord k] (m: Map k v) (key: k) (value: v): Map k v := {
  raw = Quot.lift
    (rawMap => (Quot.mk (Map.Raw.insert key value rawMap): Quot (Map.Raw k v) Map.Raw.Equiv))
    (a b same => Quot.sound (Map.Raw.insertRespects key value a b same))
    m.raw
}

--| Equivalent raw maps give the same `insertNew`: both refuse, or both build the same map.
theorem Map.insertNewRespects ∀ [auto ord: Ord k] (key: k) (value: v) (a b: Map.Raw k v)
    (same: Map.Raw.Equiv a b):
    (Map.Raw.insertNew key value a).map Map.ofRaw = (Map.Raw.insertNew key value b).map Map.ofRaw :=
  let sameGet := Map.Raw.getRespects key a b same
  match ra: Map.Raw.insertNew key value a, rb: Map.Raw.insertNew key value b with
    | None, None => byComputing
    | None, Some r =>
      let there := Map.Raw.insertNewNone key value a ra
      let absent := (Map.Raw.insertNewSome key value b r rb).left
      (Bool.falseNotTrue (rewrite sameGet, absent at there then there)).impossible
    | Some r, None =>
      let there := Map.Raw.insertNewNone key value b rb
      let absent := (Map.Raw.insertNewSome key value a r ra).left
      (Bool.falseNotTrue (rewrite sameGet.flipped, absent at there then there)).impossible
    | Some r, Some s =>
      let left := (Map.Raw.insertNewSome key value a r ra).right
      let right := (Map.Raw.insertNewSome key value b s rb).right
      let between := Map.Raw.insertRespects key value a b same
      let joined: Map.Raw.Equiv r s := calc Map.Raw.toList r
        _ = Map.Raw.toList (Map.Raw.insert key value a) := left
        _ = Map.Raw.toList (Map.Raw.insert key value b) := between
        _ = Map.Raw.toList s := right.flipped
      let quot: (Quot.mk r: Quot (Map.Raw k v) Map.Raw.Equiv) = Quot.mk s := Quot.sound joined
      Eq.cong (q => Some ({ raw = q }: Map k v)) quot

--| `Some` of the map with `value` at `key`, or `None` when `key` is there already, in one O(log n) walk of
--| the tree, not a lookup and then an insert ([`Map.insertNewEq`]).
def Map.insertNew [auto ord: Ord k] (m: Map k v) (key: k) (value: v): Option (Map k v) :=
  Quot.lift
    (rawMap => (Map.Raw.insertNew key value rawMap).map Map.ofRaw)
    (a b same => Map.insertNewRespects key value a b same)
    m.raw

--| Without `key` (the same map if it isn't there): [`Map.getRemove`], [`Map.getRemoveOther`].
def Map.remove [auto ord: Ord k] (m: Map k v) (key: k): Map k v := {
  raw = Quot.lift
    (rawMap => (Quot.mk (Map.Raw.remove key rawMap): Quot (Map.Raw k v) Map.Raw.Equiv))
    (a b same => Quot.sound (Map.Raw.removeRespects key a b same))
    m.raw
}

--| The value at `key` changed by `f`, which sees `None` when there's none
--| and removes the entry by returning `None` ([`Map.getAlter`]).
def Map.alter [auto ord: Ord k] (m: Map k v) (key: k) (f: Option v → Option v): Map k v := {
  raw = Quot.lift
    (rawMap => (Quot.mk (Map.Raw.alter f key rawMap): Quot (Map.Raw k v) Map.Raw.Equiv))
    (a b same => Quot.sound (Map.Raw.alterRespects f key a b same))
    m.raw
}

--| The value at `key` changed by `f`, if there is one ([`Map.getAdjust`]).
def Map.adjust [auto ord: Ord k] (m: Map k v) (key: k) (f: v → v): Map k v := {
  raw = Quot.lift
    (rawMap => (Quot.mk (Map.Raw.adjust f key rawMap): Quot (Map.Raw k v) Map.Raw.Equiv))
    (a b same => Quot.sound (Map.Raw.adjustRespects f key a b same))
    m.raw
}

--| Every value changed by `f`; the keys stay ([`Map.getMap`]).
--| `f` may perform abilities, which run in key order (see `Map.foldLeft`).
def Map.map (m: Map k v [ord := o]) (f: v → {e} w): {e} Map k w [ord := o] := match e with
  | Effect.Effects.Empty => {
    raw = Quot.lift
      (rawMap => (Quot.mk (Map.Raw.map f rawMap): Quot (Map.Raw k w [ord := o]) Map.Raw.Equiv))
      (a b same => Quot.sound (Map.Raw.mapRespects f a b same))
      m.raw
  }
  | Effect.Effects.Ops _ _ => Map.fromList [ord := o] (m.toList.map (entry => (entry.fst, f entry.snd)))

--| The entries for which `p` holds ([`Map.getFilter`]). `p` may perform
--| abilities, which run in key order (see `Map.foldLeft`).
def Map.filter [auto ord: Ord k] (m: Map k v) (p: k → v → {e} Bool): {e} Map k v := match e with
  | Effect.Effects.Empty => {
    raw = Quot.lift
      (rawMap => (Quot.mk (Map.Raw.filter p rawMap): Quot (Map.Raw k v) Map.Raw.Equiv))
      (a b same => Quot.sound (Map.Raw.filterRespects p a b same))
      m.raw
  }
  | Effect.Effects.Ops _ _ => m.toList.filter (entry => p entry.fst entry.snd) |> .toMap

--| `Map.liftBinary` with its first argument a raw map.
def Map.liftBinaryRaw [auto ord: Ord k]
    (op: Map.Raw k v [ord := ord] → Map.Raw k w [ord := ord] → Map.Raw k x [ord := ord])
    (respects: ∀ (a a2: Map.Raw k v) (b b2: Map.Raw k w) => Map.Raw.Equiv a a2
      → Map.Raw.Equiv b b2
      → Map.Raw.Equiv (op a b) (op a2 b2))
    (a: Map.Raw k v) (q: Quot (Map.Raw k w) Map.Raw.Equiv):
    Quot (Map.Raw k x) Map.Raw.Equiv :=
  Quot.lift
    (b => (Quot.mk (op a b): Quot (Map.Raw k x) Map.Raw.Equiv))
    (b b2 same => Quot.sound (respects a a b b2 byComputing same))
    q

--| A raw operation on two maps that gives equivalent results for equivalent
--| arguments, as an operation on maps.
@[noReceiver]
def Map.liftBinary [auto ord: Ord k]
    (op: Map.Raw k v [ord := ord] → Map.Raw k w [ord := ord] → Map.Raw k x [ord := ord])
    (respects: ∀ (a a2: Map.Raw k v) (b b2: Map.Raw k w) => Map.Raw.Equiv a a2
      → Map.Raw.Equiv b b2
      → Map.Raw.Equiv (op a b) (op a2 b2))
    (a: Map k v) (b: Map k w):
    Map k x :=
  {
    raw = Quot.lift
      (rawMap => Map.liftBinaryRaw op respects rawMap b.raw)
      (a1 a2 same =>
        Quot.ind
          [p := q => Map.liftBinaryRaw op respects a1 q = Map.liftBinaryRaw op respects a2 q]
          (rawMap => Quot.sound (respects a1 a2 rawMap rawMap same byComputing))
          b.raw)
      a.raw
  }

--| Both maps' entries; where both have a key, the first map's value ([`Map.getUnion`]).
--| O(n + m) by merging the entry lists, or O(n log m) when one map, of n
--| entries, is much smaller (likewise `unionWith` and `difference`, and
--| `intersectWith` when the first map is the smaller).
def Map.union [auto ord: Ord k] (a b: Map k v): Map k v := Map.liftBinary Map.Raw.union Map.Raw.unionRespects a b

-- More building

--| A map of the pairs; where a key comes again, `f new old` combines its
--| values, in list order (`Map.fromListWith xs Nat.add` sums them; [`Map.getFromListWith`]).
def Map.fromListWith [auto ord: Ord k] (xs: List (k, v)) (f: v → v → v): Map k v :=
  List.foldLeft xs Map.empty (m entry => Map.insertWith m entry.fst entry.snd f)

--| The elements under their keys, each group in list order and never empty:
--| `Map.groupBy [1, 2, 3] (n => n % 2)` is `Map.fromList [(0, [2]), (1, [1, 3])]`
--| ([`Map.getGroupBy`]).
def Map.groupBy [auto ord: Ord k] (xs: List a) (key: a → k): Map k (NonEmptyList a) :=
  List.foldRight xs Map.empty (x m => Map.insertWith m (key x) [x] NonEmptyList.append)

--| `Map.groupBy` with the list first, so `[1, 2, 3].groupBy (n => n % 2)` reads
--| as a method: it is `Map.fromList [(0, [2]), (1, [1, 3])]`, each group in
--| list order and never empty ([`Map.groupBy`], [`Map.getGroupBy`]).
def List.groupBy [auto ord: Ord k] (xs: List a) (key: a → k): Map k (NonEmptyList a) := Map.groupBy xs key

--| The values of the elements under their keys, each group in list order and
--| never empty: `[("a", 1), ("b", 2), ("a", 3)].groupMap Pair.fst Pair.snd` is
--| `Map.fromList [("a", [1, 3]), ("b", [2])]`, so it inverts a relation. The
--| empty list gives `Map.empty`; each insert is O(log n), so O(n log n) for
--| `n` elements ([`Map.groupBy`], [`Map.getGroupMap`]).
def Map.groupMap [auto ord: Ord k] (xs: List a) (key: a → k) (value: a → v): Map k (NonEmptyList v) :=
  List.foldRight xs Map.empty (x m => Map.insertWith m (key x) [value x] NonEmptyList.append)

--| `Map.groupMap` with the list first, so `[("a", 1), ("b", 2)].groupMap
--| Pair.fst Pair.snd` reads as a method: each key with the values of the
--| elements having it, in list order and never empty ([`Map.groupMap`],
--| [`Map.getGroupMap`]).
def List.groupMap [auto ord: Ord k] (xs: List a) (key: a → k) (value: a → v): Map k (NonEmptyList v) :=
  Map.groupMap xs key value

--| Each value of the map, with the keys that have it, in key order:
--| `Map.fromList [(1, "a"), (2, "b"), (3, "a")].invert` is
--| `Map.fromList [("a", [1, 3]), ("b", [2])]`. Every key of a group maps to
--| the value ([`Map.memInvert`]), and the keys of a group ascend
--| ([`Map.invertAscending`]).
def Map.invert [auto ord: Ord v] (m: Map k v [ord := o]): Map v (NonEmptyList k) :=
  Map.groupMap m.toList Pair.snd Pair.fst

--| Each element under its key, the first where elements share a key ([`Map.getIndexBy`]).
--| `Map.indexBy ["ab", "c", "de"] Text.length` is `Map.fromList [(1, "c"), (2, "ab")]`.
--| A left fold (a loop), where the older value wins.
def Map.indexBy [auto ord: Ord k] (xs: List a) (key: a → k): Map k a :=
  List.foldLeft xs Map.empty (index element => Map.insertWith index (key element) element (newer older => older))

-- More looking up

--| The first entry, in key order, for which `p` holds. `p` may perform
--| abilities, which run in key order until the first match. The tree is walked
--| in key order and the walk stops there ([`Map.findToList`]).
def Map.find (m: Map k v [ord := o]) (p: k → v → {e} Bool): {e} Option (k, v) := match e with
  | Effect.Effects.Empty => Quot.lift (Map.Raw.find p) (a b same => Map.Raw.findRespects p a b same) m.raw
  | Effect.Effects.Ops _ _ => m.toList.find (e => p e.fst e.snd)

--| `find` is `List.find` over the entries (for a pure `p`).
theorem Map.findToList ∀ (m: Map k v [ord := o]) (p: k → v → Bool):
    Map.find m p = List.find (Map.toList m) (e => p e.fst e.snd) :=
  Map.indRaw [p := m' => Map.find m' p = List.find (Map.toList m') (e => p e.fst e.snd)] (r => Map.Raw.findToList p r) m

--| One step of `Map.maxBy`: the next entry takes the best's place if its key is
--| larger. The entry itself is the accumulator, so keeping it builds nothing.
def Map.Spec.maxByStep [auto bOrd: Ord b] (f: k → v → b) (best: (k, v)) (key: k) (value: v): (k, v) :=
  match Ord.compare (f best.fst best.snd) (f key value) with
    | Less => (key, value)
    | _ => best

--| Folding `maxByStep` is folding `List.maxByStep` over the entries.
theorem Map.Spec.maxByStepFold ∀ [auto bOrd: Ord b] (f: k → v → b) (entries: List (k, v)) (first: (k, v)):
    Map.Spec.foldLeft (Map.Spec.maxByStep f) first entries
      = List.foldLeft entries first (best y => List.maxByStep (e => f e.fst e.snd) best y) :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] =>
      match first with
        | (bestKey, bestValue) =>
          match Ord.compare (f bestKey bestValue) (f key value) with
            | Less => Map.Spec.maxByStepFold f rest (key, value)
            | Equal => Map.Spec.maxByStepFold f rest (bestKey, bestValue)
            | Greater => Map.Spec.maxByStepFold f rest (bestKey, bestValue)

--| Folding `maxByStep` over the entries from the first of them is `List.maxBy`;
--| meeting the first again changes nothing.
theorem Map.Spec.maxByFromHead ∀ [auto bOrd: Ord b] (f: k → v → b) (key: k) (value: v) (rest: List (k, v)):
    Some (Map.Spec.foldLeft (Map.Spec.maxByStep f) (key, value) [(key, value), ..rest])
      = List.maxBy [(key, value), ..rest] (e => f e.fst e.snd) :=
  rewrite Ord.compareSelf (f key value), Map.Spec.maxByStepFold f rest (key, value)

--| One step of `Map.minBy`: the next entry takes the best's place if its key is
--| smaller. The entry itself is the accumulator, so keeping it builds nothing.
def Map.Spec.minByStep [auto bOrd: Ord b] (f: k → v → b) (best: (k, v)) (key: k) (value: v): (k, v) :=
  match Ord.compare (f best.fst best.snd) (f key value) with
    | Greater => (key, value)
    | _ => best

--| Folding `minByStep` is folding `List.minByStep` over the entries.
theorem Map.Spec.minByStepFold ∀ [auto bOrd: Ord b] (f: k → v → b) (entries: List (k, v)) (first: (k, v)):
    Map.Spec.foldLeft (Map.Spec.minByStep f) first entries
      = List.foldLeft entries first (best y => List.minByStep (e => f e.fst e.snd) best y) :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] =>
      match first with
        | (bestKey, bestValue) =>
          match Ord.compare (f bestKey bestValue) (f key value) with
            | Less => Map.Spec.minByStepFold f rest (bestKey, bestValue)
            | Equal => Map.Spec.minByStepFold f rest (bestKey, bestValue)
            | Greater => Map.Spec.minByStepFold f rest (key, value)

--| Folding `minByStep` over the entries from the first of them is `List.minBy`;
--| meeting the first again changes nothing.
theorem Map.Spec.minByFromHead ∀ [auto bOrd: Ord b] (f: k → v → b) (key: k) (value: v) (rest: List (k, v)):
    Some (Map.Spec.foldLeft (Map.Spec.minByStep f) (key, value) [(key, value), ..rest])
      = List.minBy [(key, value), ..rest] (e => f e.fst e.snd) :=
  rewrite Ord.compareSelf (f key value), Map.Spec.minByStepFold f rest (key, value)

--| The entry with the largest key `f` gives, or `None` for an empty map:
--| `Map.fromList [(1, "a"), (2, "bb"), (3, "c")].maxBy (key value => Text.length value)`
--| is `Some (2, "bb")`. Where keys are largest, the entry with the smallest
--| key wins, the first in key order, as for [`List.maxBy`] ([`Map.maxByToList`]).
def Map.maxBy [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b): Option (k, v) := match m.min with
  | None => None
  | Some first => Some (m.foldLeft first (Map.Spec.maxByStep f))

--| The key of the entry with the largest key `f` gives, or `None` for an empty
--| map: `Map.fromList [(1, "a"), (2, "bb"), (3, "c")].maxKeyBy (key value => Text.length value)`
--| is `Some 2` ([`Map.maxKeyByMaxBy`]). Ties go to the smallest key, as for
--| [`Map.maxBy`].
def Map.maxKeyBy [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b): Option k := (m.maxBy f).map Pair.fst

--| The entry with the smallest key `f` gives, or `None` for an empty map:
--| `Map.fromList [(1, "a"), (2, "bb"), (3, "c")].minBy (key value => Text.length value)`
--| is `Some (1, "a")`. Where keys are smallest, the entry with the smallest
--| key wins, the first in key order, as for [`List.minBy`] ([`Map.minByToList`]).
def Map.minBy [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b): Option (k, v) := match m.min with
  | None => None
  | Some first => Some (m.foldLeft first (Map.Spec.minByStep f))

--| The key of the entry with the smallest key `f` gives, or `None` for an
--| empty map: `Map.fromList [(1, "a"), (2, "bb"), (3, "c")].minKeyBy (key value => Text.length value)`
--| is `Some 1` ([`Map.minKeyByMinBy`]). Ties go to the smallest key, as for
--| [`Map.minBy`].
def Map.minKeyBy [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b): Option k := (m.minBy f).map Pair.fst

--| Every key whose entry has the largest result of `f`, in key order, and `[]`
--| for an empty map: `Map.fromList [(1, "a"), (2, "bb"), (3, "cc")].maxKeysBy (key value => Text.length value)`
--| is `[2, 3]`. Where [`Map.maxKeyBy`] quietly takes the smallest of a tie, this
--| shows all of them ([`Map.maxKeysByToList`], [`Map.memMaxKeysBy`]).
def Map.maxKeysBy [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b): List k :=
  (m.toList.maxAllBy (e => f e.fst e.snd)).map Pair.fst

--| Every key whose entry has the smallest result of `f`, in key order, and `[]`
--| for an empty map: `Map.fromList [(1, "a"), (2, "bb"), (3, "c")].minKeysBy (key value => Text.length value)`
--| is `[1, 3]` ([`Map.minKeysByToList`], [`Map.memMinKeysBy`]).
def Map.minKeysBy [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b): List k :=
  (m.toList.minAllBy (e => f e.fst e.snd)).map Pair.fst

--| The key of the first entry, in key order, for which `p` holds: `m.findKey (key value => value > 2)`
--| is the smallest key with a value above 2, and `None` when there is none ([`Map.findKeyFind`]).
def Map.findKey (m: Map k v [ord := o]) (p: k → v → Bool): Option k := (m.find p).map Pair.fst

--| The value of the first entry, in key order, for which `p` holds: `m.findValue (key value => key > 2)`
--| is the value under the smallest key above 2, and `None` when there is none ([`Map.findValueFind`]).
def Map.findValue (m: Map k v [ord := o]) (p: k → v → Bool): Option v := (m.find p).map Pair.snd

--| The first `Some` that `f` gives over the entries, in key order, like [`List.findMap`]:
--| `m.findMap (key value => if value > 2 then Some (key + value) else None)` ([`Map.findMapSome`]).
--| The walk stops at the first `Some` ([`Map.findMapToList`]).
def Map.findMap (m: Map k v [ord := o]) (f: k → v → Option b): Option b :=
  Quot.lift (Map.Raw.findMap f) (a b same => Map.Raw.findMapRespects f a b same) m.raw

--| `findMap` is `List.findMap` over the entries.
theorem Map.findMapToList ∀ (m: Map k v [ord := o]) (f: k → v → Option b):
    Map.findMap m f = List.findMap (Map.toList m) (e => f e.fst e.snd) :=
  Map.indRaw
    [p := m' => Map.findMap m' f = List.findMap (Map.toList m') (e => f e.fst e.snd)]
    (r => Map.Raw.findMapToList f r)
    m

--| The entry with the smallest key, O(log n): the first of `Map.toList` ([`Map.minToList`]).
def Map.min (m: Map k v [ord := o]): Option (k, v) :=
  Quot.lift Map.Raw.min (a b same => Map.Raw.minRespects a b same) m.raw

--| The entry with the smallest key and the map without it, in one walk,
--| O(log n): `min` and `remove` together ([`Map.popMinSpec`]).
def Map.popMin (m: Map k v [ord := o]): Option ((k, v), Map k v [ord := o]) :=
  Quot.lift Map.popMinRaw (a b same => Map.popMinRespects a b same) m.raw

--| `Map.popMin` of one representative.
def Map.popMinRaw (rawMap: Map.Raw k v [ord := o]): Option ((k, v), Map k v [ord := o]) :=
  Option.map (Map.Raw.popMin rawMap) (view => (view.fst, Map.ofRaw view.snd))

--| The entry with the largest key, O(log n): the last of `Map.toList` ([`Map.maxToList`]).
def Map.max (m: Map k v [ord := o]): Option (k, v) :=
  Quot.lift Map.Raw.max (a b same => Map.Raw.maxRespects a b same) m.raw

--| The entry with the largest key below `key` (strictly), O(log n) ([`Map.belowToList`]).
def Map.below [auto ord: Ord k] (m: Map k v) (key: k): Option (k, v) :=
  Quot.lift (Map.Raw.below key) (a b same => Map.Raw.belowRespects key a b same) m.raw

--| The entry with the smallest key above `key` (strictly), O(log n).
def Map.above [auto ord: Ord k] (m: Map k v) (key: k): Option (k, v) :=
  Quot.lift (Map.Raw.above key) (a b same => Map.Raw.aboveRespects key a b same) m.raw

-- More combining

--| Both maps' entries; where both have a key, `f` of the first map's value
--| and the second's ([`Map.getUnionWith`]).
def Map.unionWith [auto ord: Ord k] (a b: Map k v) (f: v → v → v): Map k v :=
  Map.liftBinary (Map.Raw.unionWith f) (Map.Raw.unionWithRespects f) a b

--| The keys of both maps, with `f` of their values ([`Map.getIntersectWith`]).
def Map.intersectWith [auto ord: Ord k] (a: Map k v) (b: Map k w) (f: v → w → x): Map k x :=
  Map.liftBinary (Map.Raw.intersectWith f) (Map.Raw.intersectWithRespects f) a b

--| The entries of `a` whose keys aren't in `b` ([`Map.getDifference`]).
def Map.difference [auto ord: Ord k] (a: Map k v) (b: Map k w): Map k v :=
  Map.liftBinary Map.Raw.difference Map.Raw.differenceRespects a b

-- More transforming

--| Every value changed by `f`, which also sees its key; the keys stay ([`Map.getMapWithKey`]).
--| `f` may perform abilities, which run in key order (see `Map.foldLeft`).
def Map.mapWithKey (m: Map k v [ord := o]) (f: k → v → {e} w): {e} Map k w [ord := o] := match e with
  | Effect.Effects.Empty => {
    raw = Quot.lift
      (rawMap => (Quot.mk (Map.Raw.mapWithKey f rawMap): Quot (Map.Raw k w [ord := o]) Map.Raw.Equiv))
      (a b same => Quot.sound (Map.Raw.mapWithKeyRespects f a b same))
      m.raw
  }
  | Effect.Effects.Ops _ _ => Map.fromList [ord := o] (m.toList.map (entry => (entry.fst, f entry.fst entry.snd)))

--| The values `f` keeps, changed; `f` sees each key and value ([`Map.getFilterMap`]). O(n).
--| `f` may perform abilities, which run in key order (see `Map.foldLeft`).
def Map.filterMap [auto ord: Ord k] (m: Map k v) (f: k → v → {e} Option w): {e} Map k w := match e with
  | Effect.Effects.Empty => {
    raw = Quot.lift
      (rawMap => (Quot.mk (Map.Raw.mapMaybe f rawMap): Quot (Map.Raw k w) Map.Raw.Equiv))
      (a b same => Quot.sound (Map.Raw.mapMaybeRespects f a b same))
      m.raw
  }
  | Effect.Effects.Ops _ _ =>
    m.toList.filterMap (entry => (f entry.fst entry.snd).map (value => (entry.fst, value))) |> .toMap

--| The entries for which `p` holds, and those for which it doesn't. With an
--| effectful `p`, it is called once per entry.
def Map.partition [auto ord: Ord k] (m: Map k v) (p: k → v → {e} Bool): {e} (Map k v, Map k v) := match e with
  | Effect.Effects.Empty => (Map.filter m p, Map.filter m (key value => ¬(p key value)))
  | Effect.Effects.Ops _ _ =>
    let parts := m.toList.partition (entry => p entry.fst entry.snd)
    (parts.fst.toMap, parts.snd.toMap)

--| Every key changed by `f`, into a map ordered by `j`'s ordering; where two
--| keys go to one, the later (larger) key's value wins ([`Map.getMapKeys`]).
def Map.mapKeys [auto ord: Ord j] (m: Map k v [ord := o]) (f: k → j): Map j v :=
  m.toList.map (e => (f e.fst, e.snd)) |> .toMap

-- More reading

--| Right fold over the entries in key order: `f k1 v1 (f k2 v2 initial)`.
--| `f` may perform abilities, which run largest key first (see `Map.foldLeft`).
def Map.foldRight (m: Map k v [ord := o]) (initial: b) (f: k → v → b → {e} b): {e} b :=
  m.toList.foldRight initial (entry acc => f entry.fst entry.snd acc)

--| Whether some entry satisfies `p`: the tree is walked in key order and the walk stops at the first entry that does
--| ([`Map.anyToList`]). `p` may perform abilities, which run in key order until the first match.
def Map.any (m: Map k v [ord := o]) (p: k → v → {e} Bool): {e} Bool := match e with
  | Effect.Effects.Empty => Quot.lift (Map.Raw.any p) (a b same => Map.Raw.anyRespects p a b same) m.raw
  | Effect.Effects.Ops _ _ => List.any m.toList (entry => p entry.fst entry.snd)

--| `any` is `List.any` over the entries (for a pure `p`).
theorem Map.anyToList ∀ (m: Map k v [ord := o]) (p: k → v → Bool):
    Map.any m p = List.any (Map.toList m) (e => p e.fst e.snd) :=
  Map.indRaw [p := m' => Map.any m' p = List.any (Map.toList m') (e => p e.fst e.snd)] (r => Map.Raw.anyToList p r) m

--| Whether every entry satisfies `p`: the tree is walked in key order and the walk stops at the first entry that
--| doesn't ([`Map.allToList`]). `p` may perform abilities, which run in key order until the first failure.
def Map.all (m: Map k v [ord := o]) (p: k → v → {e} Bool): {e} Bool := match e with
  | Effect.Effects.Empty => Quot.lift (Map.Raw.all p) (a b same => Map.Raw.allRespects p a b same) m.raw
  | Effect.Effects.Ops _ _ => List.all m.toList (entry => p entry.fst entry.snd)

--| `all` is `List.all` over the entries (for a pure `p`).
theorem Map.allToList ∀ (m: Map k v [ord := o]) (p: k → v → Bool):
    Map.all m p = List.all (Map.toList m) (e => p e.fst e.snd) :=
  Map.indRaw [p := m' => Map.all m' p = List.all (Map.toList m') (e => p e.fst e.snd)] (r => Map.Raw.allToList p r) m

--| The lists `f` makes from each entry, joined in key order: `f k1 v1 ++
--| f k2 v2 ++ ...`. `f` sees the key and the value.
--| `Map.example.flatMapToList (key text => [key, key])` is `[1, 1, 2, 2, 3, 3]`.
def Map.flatMapToList (m: Map k v [ord := o]) (f: k → v → List b): List b := m.toList.flatMap (e => f e.fst e.snd)

--| `flatMapToList` is `List.flatMap` over the entries.
theorem Map.flatMapToListEq ∀ (m: Map k v [ord := o]) (f: k → v → List b):
    Map.flatMapToList m f = List.flatMap (Map.toList m) ((key, value) => f key value) :=
  byComputing

--| The number of entries satisfying `p`. `p` may perform abilities, which run in key order.
def Map.count (m: Map k v [ord := o]) (p: k → v → {e} Bool): {e} Nat := m.toList.count (entry => p entry.fst entry.snd)

--| The entries with `lo <= key < hi` ([`Map.getRange`]).
def Map.range [auto ord: Ord k] (m: Map k v) (lo hi: k): Map k v :=
  Map.filter m (key value => ¬(Map.Spec.isLess key lo) ∧ Map.Spec.isLess key hi)

-- Equality: the same entries

--| Two classes with the same entries are the same class.
theorem Map.rawInjective ∀ (p q: Quot (Map.Raw k v [ord := o]) Map.Raw.Equiv):
    Map.toList { raw = p } = Map.toList { raw = q } → p = q :=
  let motive: Quot (Map.Raw k v [ord := o]) Map.Raw.Equiv → Prop := p' =>
    ∀ (q': Quot (Map.Raw k v [ord := o]) Map.Raw.Equiv) => Map.toList { raw = p' } = Map.toList { raw = q' } → p' = q'
  let fromMk: ∀ (a: Map.Raw k v [ord := o]) => motive (Quot.mk a) := a q' =>
    Quot.ind
      [p := q'' => Map.toList { raw = Quot.mk a } = Map.toList { raw = q'' } → Quot.mk a = q'']
      (b same => Quot.sound same)
      q'
  Quot.ind [p := motive] fromMk p q

--| Maps with the same entries are equal, whatever their values' type.
theorem Map.toListInjective ∀ (m n: Map k v [ord := o]) (same: Map.toList m = Map.toList n): m = n := match m, n with
  | { raw = p }, { raw = q } => Eq.cong (r => ({ raw = r }: Map k v [ord := o])) (Map.rawInjective p q same)

--| Equal maps have the same entries, and maps with the same entries are equal.
theorem Map.eqIffToListEq ∀ (m n: Map k v [ord := o]): (m = n) ↔ (Map.toList m = Map.toList n) :=
  { forward = same => Eq.cong Map.toList same, backward = Map.toListInjective m n }

--| The entries are in strictly increasing key order, and `get` looks a key up
--| in them.
theorem Map.toListSorted ∀ (m: Map k v [ord := o]): Map.Spec.Sorted o (Map.toList m) :=
  Map.indRaw [p := m' => Map.Spec.Sorted o (Map.toList m')] (r => Map.Raw.toListSorted r) m

--| No key appears twice.
theorem Map.keysDistinct ∀ (m: Map k v [ord := o]): List.Distinct (Map.keys m) :=
  Map.Spec.keysDistinct o None (Map.toList m) (Map.toListSorted m)

theorem Map.getToList ∀ [auto ord: Ord k] (m: Map k v) (key: k):
    Map.get m key = Map.Tree.lookupList key (Map.toList m) :=
  Map.indRaw [p := m' => Map.get m' key = Map.Tree.lookupList key (Map.toList m')] (r => Map.Raw.getToList key r) m

--| An entry is in `toList` exactly when `get` finds it.
theorem Map.memToList ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v):
    ((key, value) ∈ Map.toList m) ↔ (Map.get m key = Some value) :=
  {
    forward = mem =>
      Eq.trans (Map.getToList m key) (Map.Spec.lookupOfMem key value None (Map.toList m) (Map.toListSorted m) mem),
    backward = found => Map.Spec.memOfLookup key value (Map.toList m) (Eq.trans (Map.getToList m key).flipped found)
  }

--| A value is among a map's values exactly when some key maps to it.
theorem Map.memValues ∀ [auto ord: Ord k] (m: Map k v) (value: v):
    value ∈ m.values ↔ ∃ (key: k) => m.get key = Some value :=
  {
    forward = member =>
      let ((key, found), inList, same) := List.memMapElim Pair.snd value (Map.toList m) member
      (key, rewrite <- same then (Map.memToList m key found).forward inList),
    backward = (key, found) =>
      List.memMapIntro (Map.toList m) (key, value) ((Map.memToList m key value).backward found) Pair.snd
  }

--| `any` is whether `find` finds something.
theorem Map.anyFind ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool): m.any p = Option.isSome (m.find p) :=
  rewrite Map.findToList m p then Eq.trans (Map.anyToList m p) (List.anyFind (e => p e.fst e.snd) (Map.toList m))

--| A map with no entry passing a test has none under any key.
theorem Map.anyFalseGet ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool)
    (none: m.any p = False)
    (key: k) (value: v)
    (got: m.get key = Some value):
    p key value = False :=
  (List.anyReadsFalse (Map.toList m) (e => p e.fst e.snd)).forward
    (Eq.trans (Map.anyToList m p).flipped none)
    (key, value)
    ((Map.memToList m key value).backward got)

--| What `find` finds is an entry of the map, and passes the test.
theorem Map.findSome ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool) (key: k) (value: v)
    (found: m.find p = Some (key, value)):
    m.get key = Some value ∧ p key value = True :=
  match List.findSome (Map.toList m) (e => p e.fst e.snd) (key, value) (rewrite <- Map.findToList m p then found) with
    | Both passes inList => Both ((Map.memToList m key value).forward inList) passes

--| `find` finds nothing exactly when no entry passes the test.
theorem Map.findNone ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool): m.find p = None ↔ m.any p = False := {
  forward = none => rewrite Map.anyFind m p, none then byComputing,
  backward = no => (Option.isSomeReadsFalse (m.find p)).forward (rewrite <- Map.anyFind m p then no)
}

--| `findKey` is the first of `find`'s entry, by its key.
theorem Map.findKeyFind ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool): m.findKey p = (m.find p).map Pair.fst :=
  byComputing

--| `findValue` is the first of `find`'s entry, by its value.
theorem Map.findValueFind ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool): m.findValue p = (m.find p).map Pair.snd :=
  byComputing

--| The key `findKey` finds has a value, and the test passes on them.
theorem Map.findKeySome ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool) (key: k)
    (found: m.findKey p = Some key):
    ∃ (value: v) => m.get key = Some value ∧ p key value = True :=
  match c: m.find p with
    | Some (key2, value) =>
      let same: key2 = key := Option.someInjective found
      (value, rewrite same at Map.findSome m p key2 value c)

--| The value `findValue` finds is under some key, and the test passes on them.
theorem Map.findValueSome ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool) (value: v)
    (found: m.findValue p = Some value):
    ∃ (key: k) => m.get key = Some value ∧ p key value = True :=
  match c: m.find p with
    | Some (key, value2) =>
      let same: value2 = value := Option.someInjective found
      (key, rewrite same at Map.findSome m p key value2 c)

--| `findKey` finds nothing exactly when no entry passes the test.
theorem Map.findKeyNone ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool): m.findKey p = None ↔ m.any p = False := {
  forward = none => (Map.findNone m p).forward (match c: m.find p with | None => byComputing),
  backward = no => rewrite (Map.findNone m p).backward no
}

--| `findValue` finds nothing exactly when no entry passes the test.
theorem Map.findValueNone ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool): m.findValue p = None ↔ m.any p = False :=
  {
    forward = none => (Map.findNone m p).forward (match c: m.find p with | None => byComputing),
    backward = no => rewrite (Map.findNone m p).backward no
  }

--| `maxBy` is `toList`'s: the entries in key order, with `f` on each key and
--| value.
theorem Map.maxByToList ∀ [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b):
    m.maxBy f = m.toList.maxBy (e => f e.fst e.snd) :=
  Map.indRaw
    [p := m' => m'.maxBy f = m'.toList.maxBy (e => f e.fst e.snd)]
    (r =>
      match c: Map.Raw.toList r with
        | [] => rewrite Map.Raw.minToList r, c
        | [(key, value), ..rest] =>
          rewrite Map.Raw.minToList r, c, Map.Raw.foldLeftToList (Map.Spec.maxByStep f) (key, value) r, c then
            Map.Spec.maxByFromHead f key value rest)
    m

--| `maxKeyBy` is the key of `maxBy`'s entry.
theorem Map.maxKeyByMaxBy ∀ [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b):
    m.maxKeyBy f = (m.maxBy f).map Pair.fst :=
  byComputing

--| `minBy` is `toList`'s: the entries in key order, with `f` on each key and
--| value.
theorem Map.minByToList ∀ [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b):
    m.minBy f = m.toList.minBy (e => f e.fst e.snd) :=
  Map.indRaw
    [p := m' => m'.minBy f = m'.toList.minBy (e => f e.fst e.snd)]
    (r =>
      match c: Map.Raw.toList r with
        | [] => rewrite Map.Raw.minToList r, c
        | [(key, value), ..rest] =>
          rewrite Map.Raw.minToList r, c, Map.Raw.foldLeftToList (Map.Spec.minByStep f) (key, value) r, c then
            Map.Spec.minByFromHead f key value rest)
    m

--| `minKeyBy` is the key of `minBy`'s entry.
theorem Map.minKeyByMinBy ∀ [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b):
    m.minKeyBy f = (m.minBy f).map Pair.fst :=
  byComputing

--| `maxKeysBy` is the keys of `toList`'s `maxAllBy`: the entries in key order,
--| with `f` on each key and value.
theorem Map.maxKeysByToList ∀ [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b):
    m.maxKeysBy f = (m.toList.maxAllBy (e => f e.fst e.snd)).map Pair.fst :=
  byComputing

--| `minKeysBy` is the keys of `toList`'s `minAllBy`.
theorem Map.minKeysByToList ∀ [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b):
    m.minKeysBy f = (m.toList.minAllBy (e => f e.fst e.snd)).map Pair.fst :=
  byComputing

--| A key is among `maxKeysBy`'s exactly when the map has an entry for it
--| whose result of `f` no entry's beats.
theorem Map.memMaxKeysBy ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k):
    (key ∈ m.maxKeysBy f)
      ↔ ∃ (value: v) => m.get key = Some value
        ∧ ∀ (other: k) (otherValue: v) => m.get other = Some otherValue → f other otherValue <= f key value :=
  {
    forward = member =>
      let ((entryKey, value), inAll, same) :=
        List.memMapElim Pair.fst key (m.toList.maxAllBy (e => f e.fst e.snd)) member
      let (Both inList atMost) := (List.memMaxAllBy m.toList (e => f e.fst e.snd) (entryKey, value)).forward inAll
      rewrite <- same then
        (
          value,
          (Map.memToList m entryKey value).forward inList,
          (other otherValue there => atMost (other, otherValue) ((Map.memToList m other otherValue).backward there))
        ),
    backward = (value, there, atMost) =>
      List.memMapIntro
        (m.toList.maxAllBy (e => f e.fst e.snd))
        (key, value)
        ((List.memMaxAllBy m.toList (e => f e.fst e.snd) (key, value)).backward
          (Both ((Map.memToList m key value).backward there) (e inList =>
            match e with
              | (other, otherValue) => atMost other otherValue ((Map.memToList m other otherValue).forward inList))))
        Pair.fst
  }

--| A key is among `minKeysBy`'s exactly when the map has an entry for it
--| whose result of `f` no entry's is below.
theorem Map.memMinKeysBy ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k):
    (key ∈ m.minKeysBy f)
      ↔ ∃ (value: v) => m.get key = Some value
        ∧ ∀ (other: k) (otherValue: v) => m.get other = Some otherValue → f key value <= f other otherValue :=
  {
    forward = member =>
      let ((entryKey, value), inAll, same) :=
        List.memMapElim Pair.fst key (m.toList.minAllBy (e => f e.fst e.snd)) member
      let (Both inList atLeast) := (List.memMinAllBy m.toList (e => f e.fst e.snd) (entryKey, value)).forward inAll
      rewrite <- same then
        (
          value,
          (Map.memToList m entryKey value).forward inList,
          (other otherValue there => atLeast (other, otherValue) ((Map.memToList m other otherValue).backward there))
        ),
    backward = (value, there, atLeast) =>
      List.memMapIntro
        (m.toList.minAllBy (e => f e.fst e.snd))
        (key, value)
        ((List.memMinAllBy m.toList (e => f e.fst e.snd) (key, value)).backward
          (Both ((Map.memToList m key value).backward there) (e inList =>
            match e with
              | (other, otherValue) => atLeast other otherValue ((Map.memToList m other otherValue).forward inList))))
        Pair.fst
  }

--| A map with an entry has a winner in `maxKeysBy`: `Map.maxBy` finds one.
theorem Map.maxKeysByNotNil ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k) (value: v)
    (there: m.get key = Some value):
    m.maxKeysBy f ≠ [] :=
  none =>
    let wins: ∃ (winner: k) => winner ∈ m.maxKeysBy f := match found: m.maxBy f with
      | None => (Map.maxByNotNone m f key value there found).impossible
      | Some (best, bestValue) =>
        let (Both bestThere most) := Map.maxBySome m f best bestValue found
        (best, (Map.memMaxKeysBy m f best).backward (bestValue, bestThere, most))
    match wins with | Witness winner member => (rewrite none at member then member)

--| `maxKeysBy` is empty exactly when the map has no entries.
theorem Map.maxKeysByNil ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b):
    (m.maxKeysBy f = []) ↔ (m.size = 0) :=
  {
    forward = none =>
      match entries: m.toList with
        | [] => rewrite Map.sizeToList m, entries
        | [(key, value), ..more] =>
          (Map.maxKeysByNotNil m f key value
            ((Map.memToList m key value).forward (rewrite entries then Inl byComputing))
            none).impossible,
    backward = zero =>
      rewrite Map.maxKeysByToList m f then
        match entries: m.toList with
          | [] => byComputing
          | [entry, ..more] =>
            (Nat.succNotZero (List.length more) (rewrite <- zero, Map.sizeToList m, entries)).impossible
  }

--| `maxKeysBy` names no key twice: the map's keys are distinct
--| ([`Map.keysDistinct`]), and the winners are some of them.
theorem Map.maxKeysByDistinct ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b):
    List.Distinct (m.maxKeysBy f) :=
  rewrite Map.maxKeysByToList m f then
    List.maxAllByDistinctMap m.toList (e => f e.fst e.snd) Pair.fst (Map.keysDistinct m)

--| A lone winner of `maxKeysBy` scores strictly more than every other key
--| of the map. A key scoring at least as much would be a winner too.
theorem Map.maxKeysByLone ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b)
    (winner other: k) (otherValue: v)
    (lone: m.maxKeysBy f = [winner])
    (there: m.get other = Some otherValue)
    (differs: other ≠ winner):
    ∃ (winnerValue: v) => m.get winner = Some winnerValue ∧ f other otherValue < f winner winnerValue :=
  let (winnerValue, winnerThere, most) := (Map.memMaxKeysBy m f winner).forward (rewrite lone then Inl byComputing)
  (
    winnerValue,
    winnerThere,
    match Ord.lessOrLe (f other otherValue) (f winner winnerValue) with
      | Inl beaten => beaten
      | Inr atLeast =>
        let alsoWins: other ∈ m.maxKeysBy f := (Map.memMaxKeysBy m f other).backward (
          otherValue,
          there,
          (key keyValue present => Ord.leTrans _ _ _ (most key keyValue present) atLeast)
        )
        rewrite lone at alsoWins then
          match alsoWins with
            | Inl same => (differs same.flipped).impossible
            | Inr never => never.impossible
  )

--| A key of the map that scores strictly more than every other key is the
--| lone winner of `maxKeysBy`: it is a winner, and any other winner would
--| score both less and at least as much.
theorem Map.maxKeysByOfBeater ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b)
    (best: k) (bestValue: v)
    (there: m.get best = Some bestValue)
    (beats: ∀ (other: k) (otherValue: v) => m.get other = Some otherValue
      → other ≠ best
      → f other otherValue < f best bestValue):
    m.maxKeysBy f = [best] :=
  let bestWins: best ∈ m.maxKeysBy f := (Map.memMaxKeysBy m f best).backward (
    bestValue,
    there,
    (other otherValue otherThere =>
      match same: other == best with
        | True =>
          let sameKey: other = best := same.read
          let sameValue: otherValue = bestValue :=
            Option.someInjective (Eq.trans (rewrite sameKey at otherThere).flipped there)
          rewrite sameKey, sameValue then Ord.leRefl (f best bestValue)
        | False => Ord.lessLe _ _ (beats other otherValue otherThere same.read))
  )
  List.eqSingletonOfAll (m.maxKeysBy f) best (Map.maxKeysByDistinct m f) bestWins (winner won =>
    let (winnerValue, winnerThere, most) := (Map.memMaxKeysBy m f winner).forward won
    match same: winner == best with
      | True => same.read
      | False =>
        let below := beats winner winnerValue winnerThere same.read
        let above := most best bestValue there
        (Ord.lessIrrefl _ (Ord.lessLeTrans _ _ _ below above)).impossible)

--| With two or more winners tied, no key of the map scores strictly more
--| than every other: such a key would be the lone winner
--| ([`Map.maxKeysByOfBeater`]).
theorem Map.maxKeysByTie ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b)
    (first second: k) (rest: List k)
    (tied: m.maxKeysBy f = [first, second, ..rest]):
    ¬∃ (best: k) => ∃ (bestValue: v) => m.get best = Some bestValue
      ∧ ∀ (other: k) (otherValue: v) => m.get other = Some otherValue
        → other ≠ best
        → f other otherValue < f best bestValue :=
  match
    | Witness best (Witness bestValue (Both there beats)) =>
      let lone := Map.maxKeysByOfBeater m f best bestValue there beats
      let sizes := Eq.cong List.length (Eq.trans tied.flipped lone)
      Nat.succNotZero (List.length rest) (Nat.succInjective sizes)

--| A map with an entry has a winner in `minKeysBy`: `Map.minBy` finds one.
theorem Map.minKeysByNotNil ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k) (value: v)
    (there: m.get key = Some value):
    m.minKeysBy f ≠ [] :=
  none =>
    let wins: ∃ (winner: k) => winner ∈ m.minKeysBy f := match found: m.minBy f with
      | None => (Map.minByNotNone m f key value there found).impossible
      | Some (best, bestValue) =>
        let (Both bestThere most) := Map.minBySome m f best bestValue found
        (best, (Map.memMinKeysBy m f best).backward (bestValue, bestThere, most))
    match wins with | Witness winner member => (rewrite none at member then member)

--| `minKeysBy` is empty exactly when the map has no entries.
theorem Map.minKeysByNil ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b):
    (m.minKeysBy f = []) ↔ (m.size = 0) :=
  {
    forward = none =>
      match entries: m.toList with
        | [] => rewrite Map.sizeToList m, entries
        | [(key, value), ..more] =>
          (Map.minKeysByNotNil m f key value
            ((Map.memToList m key value).forward (rewrite entries then Inl byComputing))
            none).impossible,
    backward = zero =>
      rewrite Map.minKeysByToList m f then
        match entries: m.toList with
          | [] => byComputing
          | [entry, ..more] =>
            (Nat.succNotZero (List.length more) (rewrite <- zero, Map.sizeToList m, entries)).impossible
  }

--| `minKeysBy` names no key twice: the map's keys are distinct
--| ([`Map.keysDistinct`]), and the winners are some of them.
theorem Map.minKeysByDistinct ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b):
    List.Distinct (m.minKeysBy f) :=
  rewrite Map.minKeysByToList m f then
    List.minAllByDistinctMap m.toList (e => f e.fst e.snd) Pair.fst (Map.keysDistinct m)

--| A lone winner of `minKeysBy` scores strictly less than every other key
--| of the map. A key scoring at most as much would be a winner too.
theorem Map.minKeysByLone ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b)
    (winner other: k) (otherValue: v)
    (lone: m.minKeysBy f = [winner])
    (there: m.get other = Some otherValue)
    (differs: other ≠ winner):
    ∃ (winnerValue: v) => m.get winner = Some winnerValue ∧ f winner winnerValue < f other otherValue :=
  let (winnerValue, winnerThere, most) := (Map.memMinKeysBy m f winner).forward (rewrite lone then Inl byComputing)
  (
    winnerValue,
    winnerThere,
    match Ord.lessOrLe (f winner winnerValue) (f other otherValue) with
      | Inl beaten => beaten
      | Inr atLeast =>
        let alsoWins: other ∈ m.minKeysBy f := (Map.memMinKeysBy m f other).backward (
          otherValue,
          there,
          (key keyValue present => Ord.leTrans _ _ _ atLeast (most key keyValue present))
        )
        rewrite lone at alsoWins then
          match alsoWins with
            | Inl same => (differs same.flipped).impossible
            | Inr never => never.impossible
  )

--| A key of the map that scores strictly less than every other key is the
--| lone winner of `minKeysBy`: it is a winner, and any other winner would
--| score both more and at most as much.
theorem Map.minKeysByOfBeater ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b)
    (best: k) (bestValue: v)
    (there: m.get best = Some bestValue)
    (beats: ∀ (other: k) (otherValue: v) => m.get other = Some otherValue
      → other ≠ best
      → f best bestValue < f other otherValue):
    m.minKeysBy f = [best] :=
  let bestWins: best ∈ m.minKeysBy f := (Map.memMinKeysBy m f best).backward (
    bestValue,
    there,
    (other otherValue otherThere =>
      match same: other == best with
        | True =>
          let sameKey: other = best := same.read
          let sameValue: otherValue = bestValue :=
            Option.someInjective (Eq.trans (rewrite sameKey at otherThere).flipped there)
          rewrite sameKey, sameValue then Ord.leRefl (f best bestValue)
        | False => Ord.lessLe _ _ (beats other otherValue otherThere same.read))
  )
  List.eqSingletonOfAll (m.minKeysBy f) best (Map.minKeysByDistinct m f) bestWins (winner won =>
    let (winnerValue, winnerThere, most) := (Map.memMinKeysBy m f winner).forward won
    match same: winner == best with
      | True => same.read
      | False =>
        let below := beats winner winnerValue winnerThere same.read
        let above := most best bestValue there
        (Ord.lessIrrefl _ (Ord.lessLeTrans _ _ _ below above)).impossible)

--| With two or more winners tied, no key of the map scores strictly less
--| than every other: such a key would be the lone winner
--| ([`Map.minKeysByOfBeater`]).
theorem Map.minKeysByTie ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b)
    (first second: k) (rest: List k)
    (tied: m.minKeysBy f = [first, second, ..rest]):
    ¬∃ (best: k) => ∃ (bestValue: v) => m.get best = Some bestValue
      ∧ ∀ (other: k) (otherValue: v) => m.get other = Some otherValue
        → other ≠ best
        → f best bestValue < f other otherValue :=
  match
    | Witness best (Witness bestValue (Both there beats)) =>
      let lone := Map.minKeysByOfBeater m f best bestValue there beats
      let sizes := Eq.cong List.length (Eq.trans tied.flipped lone)
      Nat.succNotZero (List.length rest) (Nat.succInjective sizes)

--| `Map.maxBy` finds an entry of the map whose result of `f` no entry's
--| beats.
theorem Map.maxBySome ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k) (value: v)
    (found: m.maxBy f = Some (key, value)):
    m.get key = Some value
      ∧ ∀ (other: k) (otherValue: v) => m.get other = Some otherValue → f other otherValue <= f key value :=
  let (Both isMember atMost) :=
    List.maxBySome m.toList (e => f e.fst e.snd) (key, value) (rewrite <- Map.maxByToList m f then found)
  Both ((Map.memToList m key value).forward isMember) (other otherValue there =>
    atMost (other, otherValue) ((Map.memToList m other otherValue).backward there))

--| `Map.maxBy` finds something in a map with an entry.
theorem Map.maxByNotNone ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k) (value: v)
    (there: m.get key = Some value):
    m.maxBy f ≠ None :=
  rewrite Map.maxByToList m f then
    List.maxByNotNone m.toList (e => f e.fst e.snd) (key, value) ((Map.memToList m key value).backward there)

--| `Map.maxKeyBy` finds a key of the map whose result of `f` no entry's
--| beats.
theorem Map.maxKeyBySome ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k)
    (found: m.maxKeyBy f = Some key):
    ∃ (value: v) => m.get key = Some value
      ∧ ∀ (other: k) (otherValue: v) => m.get other = Some otherValue → f other otherValue <= f key value :=
  rewrite Map.maxKeyByMaxBy m f at found then
    match entry: m.maxBy f with
      | Some (entryKey, value) =>
        let same: entryKey = key := Option.someInjective found
        let (Both there atMost) := Map.maxBySome m f entryKey value entry
        rewrite <- same then (value, there, atMost)

--| `Map.maxKeyBy` finds something in a map with an entry.
theorem Map.maxKeyByNotNone ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k) (value: v)
    (there: m.get key = Some value):
    m.maxKeyBy f ≠ None :=
  rewrite Map.maxKeyByMaxBy m f then
    match entry: m.maxBy f with
      | None => (Map.maxByNotNone m f key value there entry).impossible
      | Some found => Option.someNotNone _

--| `Map.minBy` finds an entry of the map whose result of `f` no entry's is
--| below.
theorem Map.minBySome ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k) (value: v)
    (found: m.minBy f = Some (key, value)):
    m.get key = Some value
      ∧ ∀ (other: k) (otherValue: v) => m.get other = Some otherValue → f key value <= f other otherValue :=
  let (Both isMember atLeast) :=
    List.minBySome m.toList (e => f e.fst e.snd) (key, value) (rewrite <- Map.minByToList m f then found)
  Both ((Map.memToList m key value).forward isMember) (other otherValue there =>
    atLeast (other, otherValue) ((Map.memToList m other otherValue).backward there))

--| `Map.minBy` finds something in a map with an entry.
theorem Map.minByNotNone ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k) (value: v)
    (there: m.get key = Some value):
    m.minBy f ≠ None :=
  rewrite Map.minByToList m f then
    List.minByNotNone m.toList (e => f e.fst e.snd) (key, value) ((Map.memToList m key value).backward there)

--| `Map.minKeyBy` finds a key of the map whose result of `f` no entry's is
--| below.
theorem Map.minKeyBySome ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k)
    (found: m.minKeyBy f = Some key):
    ∃ (value: v) => m.get key = Some value
      ∧ ∀ (other: k) (otherValue: v) => m.get other = Some otherValue → f key value <= f other otherValue :=
  rewrite Map.minKeyByMinBy m f at found then
    match entry: m.minBy f with
      | Some (entryKey, value) =>
        let same: entryKey = key := Option.someInjective found
        let (Both there atLeast) := Map.minBySome m f entryKey value entry
        rewrite <- same then (value, there, atLeast)

--| `Map.minKeyBy` finds something in a map with an entry.
theorem Map.minKeyByNotNone ∀ [auto ord: Ord k] [auto bOrd: Ord b] (m: Map k v) (f: k → v → b) (key: k) (value: v)
    (there: m.get key = Some value):
    m.minKeyBy f ≠ None :=
  rewrite Map.minKeyByMinBy m f then
    match entry: m.minBy f with
      | None => (Map.minByNotNone m f key value there entry).impossible
      | Some found => Option.someNotNone _

--| What `findMap` finds, `f` gives for some entry of the map.
theorem Map.findMapSome ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Option b) (y: b)
    (found: m.findMap f = Some y):
    ∃ (key: k) => ∃ (value: v) => m.get key = Some value ∧ f key value = Some y :=
  match List.memOfFindMap (e => f e.fst e.snd) (Map.toList m) y (rewrite <- Map.findMapToList m f then found) with
    | Witness (key, value) (Both inList made) => (key, value, (Map.memToList m key value).forward inList, made)

--| A key is among the keys exactly when the map contains it.
theorem Map.containsOfGet ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v)
    (h: Map.get m key = Some value):
    key ∈ m :=
  rewrite h

theorem Map.containsOfMemToList ∀ [auto ord: Ord k] (m: Map k v) (key: k) (e: (k, v))
    (inList: e ∈ Map.toList m)
    (same: Pair.fst e = key):
    key ∈ m :=
  match e with | (k1, v1) => rewrite <- same then Map.containsOfGet m k1 v1 ((Map.memToList m k1 v1).forward inList)

theorem Map.memKeysOfContains ∀ [auto ord: Ord k] (m: Map k v) (key: k) (h: key ∈ m): key ∈ Map.keys m :=
  match c: Map.get m key with
    | Some value => List.memMapIntro (Map.toList m) (key, value) ((Map.memToList m key value).backward c) Pair.fst

theorem Map.memKeys ∀ [auto ord: Ord k] (m: Map k v) (key: k): key ∈ Map.keys m ↔ key ∈ m := {
  forward = inKeys =>
    List.anyElim
      (e => Pair.fst e = key)
      (key ∈ m)
      (Map.toList m)
      (List.memMapAny (Map.toList m) Pair.fst key inKeys)
      (e inList same => Map.containsOfMemToList m key e inList same),
  backward = Map.memKeysOfContains m key
}

--| `m.contains key` reads as `key` being one of the map's keys, so a fact
--| `m.contains key = True` is taken apart as `key ∈ m.keys` and built from one.
@[reading]
theorem Map.containsReads ∀ [auto ord: Ord k] (m: Map k v) (key: k): (key ∈ m) ↔ (key ∈ Map.keys m) :=
  { forward = (Map.memKeys m key).backward, backward = (Map.memKeys m key).forward }

--| `m.contains key = False` reads as `key` not being one of the map's keys.
@[reading]
theorem Map.containsReadsFalse ∀ [auto ord: Ord k] (m: Map k v) (key: k):
    (Map.contains m key = False) ↔ key ∉ Map.keys m :=
  {
    forward = h m2 => Bool.falseNotTrue (Eq.trans h.flipped ((Map.memKeys m key).forward m2)),
    backward = no =>
      match c: Map.contains m key with
        | True => Void.impossible (no ((Map.memKeys m key).backward c))
        | False => byComputing
  }

--| Maps that agree on every key are equal, whatever their values' type.
theorem Map.ext ∀ (m n: Map k v [ord := o]) (h: ∀ (key: k) => Map.get m key = Map.get n key): m = n :=
  Map.toListInjective m n
    (Map.Spec.extLookup None (Map.toList m) (Map.toList n) (Map.toListSorted m) (Map.toListSorted n) (key =>
      calc Map.Tree.lookupList key (Map.toList m)
        _ = Map.get m key := (Map.getToList m key).flipped
        _ = Map.get n key := h key
        _ = Map.Tree.lookupList key (Map.toList n) := Map.getToList n key))

--| `==`: compare the entry lists, the keys by the map's ordering. The branch
--| is chosen by the list comparison; `Quot.sound` is only inside the yes
--| proof, so `==` computes.
def Map.decEq [auto dv: DecEq v] (m n: Map k v [ord := o]): Decidable (m = n) :=
  Decidable.elim
    (List.decEq (Pair.decEq o.eq.decide dv.decide) (Map.toList m) (Map.toList n))
    (same => Decidable.yes (Map.toListInjective m n same))
    (differ => Decidable.no (same => differ (Eq.cong Map.toList same)))

--| `==` on maps: the same entries.
instance Map.instDecEq [auto dv: DecEq v]: DecEq (Map k v [ord := o]) := { decide = Map.decEq }

--| `compare`: the entry lists, lexicographically, the keys by the map's
--| ordering.
-- Each law comes from the list order's, `equal` through `toListInjective`.
def Map.compare [auto vord: Ord v] (m n: Map k v [ord := o]): Ordering :=
  List.compareLex (Pair.compareWith o.compare vord.compare) (Map.toList m) (Map.toList n)

--| Maps in the order of their entry lists, lexicographically (`Map.compare`).
instance Map.instOrd [auto vord: Ord v]: Ord (Map k v [ord := o]) :=
  Ord.fromCompare
    [decEq := Map.instDecEq [dv := vord.eq]]
    Map.compare
    (m n same =>
      Map.toListInjective m n
        (List.compareLexEqual
          (Pair.compareWith o.compare vord.compare)
          (Pair.compareWithEqual o.compare vord.compare o.equal vord.equal)
          (Map.toList m)
          (Map.toList n)
          same))
    (m n =>
      List.compareLexFlip
        (Pair.compareWith o.compare vord.compare)
        (Pair.compareWithFlip o.compare vord.compare o.flip vord.flip)
        (Map.toList m)
        (Map.toList n))
    (m n p =>
      List.compareLexTrans
        (Pair.compareWith o.compare vord.compare)
        (Pair.compareWithEqual o.compare vord.compare o.equal vord.equal)
        (Pair.compareWithTrans o.compare vord.compare o.equal o.trans vord.trans)
        (Map.toList m)
        (Map.toList n)
        (Map.toList p))

--| `Map.fromList [(1, "a"), (2, "b")]`, in key order, whatever the ordering.
instance Map.instShow [auto showK: Show k] [auto showV: Show v]: Show (Map k v [ord := o]) := Show.fromText (m =>
  Text.append "Map.fromList "
    (Show.list (p => Pair.showWith (x => Show.toSource x) (y => Show.toSource y) p) (Map.toList m)))

-- What each operation does to the entries (the raw maps' lemmas, for every
-- map)

theorem Map.toListEmpty [auto ord: Ord k]: Map.toList (Map.empty: Map k v) = [] := byComputing

theorem Map.toListSingleton ∀ [auto ord: Ord k] (key: k) (value: v):
    Map.toList (Map.singleton key value: Map k v) = [(key, value)] :=
  byComputing

theorem Map.toListFromList ∀ [auto ord: Ord k] (xs: List (k, v)):
    Map.toList (Map.fromList xs: Map k v) = Map.Spec.fromList xs :=
  Map.Raw.toListFromListFast xs

theorem List.toMapFromList ∀ [auto ord: Ord k] (items: List (k, v)): items.toMap = Map.fromList items := byComputing

theorem Map.toListInsertWith ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (f: v → v → v):
    Map.toList (Map.insertWith m key value f) = Map.Spec.insertWith f key value (Map.toList m) :=
  Map.indRaw
    [p := m' => Map.toList (Map.insertWith m' key value f) = Map.Spec.insertWith f key value (Map.toList m')]
    (r => Map.Raw.toListInsertWith f key value r)
    m

theorem Map.toListInsert ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v):
    Map.toList (Map.insert m key value) = Map.Spec.insert key value (Map.toList m) :=
  Map.indRaw
    [p := m' => Map.toList (Map.insert m' key value) = Map.Spec.insert key value (Map.toList m')]
    (r => Map.Raw.toListInsert key value r)
    m

theorem Map.toListRemove ∀ [auto ord: Ord k] (m: Map k v) (key: k):
    Map.toList (Map.remove m key) = Map.Spec.remove key (Map.toList m) :=
  Map.indRaw
    [p := m' => Map.toList (Map.remove m' key) = Map.Spec.remove key (Map.toList m')]
    (r => Map.Raw.toListRemove key r)
    m

theorem Map.toListAlter ∀ [auto ord: Ord k] (m: Map k v) (key: k) (f: Option v → Option v):
    Map.toList (Map.alter m key f) = Map.Spec.alter f key (Map.toList m) :=
  Map.indRaw
    [p := m' => Map.toList (Map.alter m' key f) = Map.Spec.alter f key (Map.toList m')]
    (r => Map.Raw.toListAlter f key r)
    m

theorem Map.toListAdjust ∀ [auto ord: Ord k] (m: Map k v) (key: k) (f: v → v):
    Map.toList (Map.adjust m key f) = Map.Spec.adjust f key (Map.toList m) :=
  Map.indRaw
    [p := m' => Map.toList (Map.adjust m' key f) = Map.Spec.adjust f key (Map.toList m')]
    (r => Map.Raw.toListAdjust f key r)
    m

theorem Map.toListMap ∀ (f: v → w) (m: Map k v [ord := o]):
    Map.toList (Map.map m f) = Map.Spec.mapValues f (Map.toList m) :=
  Map.indRaw
    [p := m' => Map.toList (Map.map m' f) = Map.Spec.mapValues f (Map.toList m')]
    (r => Map.Raw.toListMap f r)
    m

theorem Map.toListFilter ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool):
    Map.toList (Map.filter m p) = Map.Spec.filter p (Map.toList m) :=
  Map.indRaw
    [p := m' => Map.toList (Map.filter m' p) = Map.Spec.filter p (Map.toList m')]
    (r => Map.Raw.toListFilter p r)
    m

--| `filter` keeps the entries for which the test holds, in key order.
theorem Map.toListFilterList ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool):
    Map.toList (Map.filter m p) = List.filter (Map.toList m) (e => p e.fst e.snd) :=
  Map.indRaw
    [p := m' => Map.toList (Map.filter m' p) = List.filter (Map.toList m') (e => p e.fst e.snd)]
    (r => Map.Raw.toListFilterList r p)
    m

--| Filtering a map just to count it: the size of the filter is `count`.
theorem Map.sizeFilter ∀ [auto ord: Ord k] (m: Map k v) (p: k → v → Bool): Map.size (Map.filter m p) = Map.count m p :=
  calc (m.filter p).size
    _ = (m.filter p).toList.length := Map.sizeToList (Map.filter m p)
    _ = (m.toList.filter (e => p e.fst e.snd)).length := Eq.cong List.length (Map.toListFilterList m p)
    _ = m.toList.count (e => p e.fst e.snd) := List.lengthFilter (Map.toList m) (e => p e.fst e.snd)

theorem Map.toListUnion ∀ [auto ord: Ord k] (a b: Map k v):
    Map.toList (Map.union a b) = Map.Spec.union (Map.toList a) (Map.toList b) :=
  Map.indRaw
    [p := a' => Map.toList (Map.union a' b) = Map.Spec.union (Map.toList a') (Map.toList b)]
    (ra =>
      Map.indRaw
        [p := b' =>
          Map.toList (Map.union (Map.ofRaw ra) b') = Map.Spec.union (Map.toList (Map.ofRaw ra)) (Map.toList b')]
        (rb => Map.Raw.toListUnion ra rb)
        b)
    a

theorem Map.foldLeftToList ∀ (f: b → k → v → b) (z: b) (m: Map k v [ord := o]):
    Map.foldLeft m z f = Map.Spec.foldLeft f z (Map.toList m) :=
  Map.indRaw
    [p := m' => Map.foldLeft m' z f = Map.Spec.foldLeft f z (Map.toList m')]
    (r => Map.Raw.foldLeftToList f z r)
    m

theorem Map.Spec.foldLeftSumBy ∀ (f: k → v → Nat) (entries: List (k, v)) (initial: Nat):
    Map.Spec.foldLeft (acc key value => acc + f key value) initial entries
      = List.foldLeft entries initial (acc entry => acc + f entry.fst entry.snd) :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] => Map.Spec.foldLeftSumBy f rest (initial + f key value)

--| Summing over a map sums over its list of entries.
theorem Map.sumByToList ∀ (m: Map k v [ord := o]) (f: k → v → Nat):
    Map.sumBy m f = List.sumBy (Map.toList m) (entry => f entry.fst entry.snd) :=
  rewrite Map.foldLeftToList (acc key value => acc + f key value) 0 m then Map.Spec.foldLeftSumBy f (Map.toList m) 0

theorem Map.sizeToList ∀ (m: Map k v [ord := o]): Map.size m = List.length (Map.toList m) :=
  Map.indRaw [p := m' => Map.size m' = List.length (Map.toList m')] (r => Map.Raw.sizeToList r) m

--| A map has as many keys as entries.
theorem Map.lengthKeys ∀ (m: Map k v [ord := o]): List.length (Map.keys m) = Map.size m :=
  Eq.trans (List.lengthMap (Map.toList m) Pair.fst) (Map.sizeToList m).flipped

--| Inserting adds an entry unless the key is there already.
theorem Map.sizeInsert ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v):
    Map.size (Map.insert m key value) = (if key ∈ m then Map.size m else Map.size m + 1) :=
  rewrite Map.sizeToList (Map.insert m key value), Map.toListInsert m key value, Map.sizeToList m then
    match c: Map.get m key with
      | Some found =>
        Map.Spec.lengthInsertPresent key value found None
          (Map.toList m)
          (Map.toListSorted m)
          (Eq.trans (Map.getToList m key).flipped c)
      | None =>
        Eq.trans
          (Map.Spec.lengthInsertAbsent key value (Map.toList m) (Eq.trans (Map.getToList m key).flipped c))
          (Eq.flipped (Nat.addOne (List.length (Map.toList m))))

--| Removing takes an entry away if the key is there.
theorem Map.sizeRemove ∀ [auto ord: Ord k] (m: Map k v) (key: k):
    Map.size (Map.remove m key) = (if key ∈ m then Map.size m - 1 else Map.size m) :=
  rewrite Map.sizeToList (Map.remove m key), Map.toListRemove m key, Map.sizeToList m then
    match c: Map.get m key with
      | Some found =>
        Eq.cong
          (n => n - 1)
          (Map.Spec.lengthRemovePresent key found None
            (Map.toList m)
            (Map.toListSorted m)
            (Eq.trans (Map.getToList m key).flipped c))
      | None =>
        Eq.cong List.length (Map.Spec.removeAbsent key (Map.toList m) (Eq.trans (Map.getToList m key).flipped c))

--| A map holding a key isn't empty.
theorem Map.sizePositive ∀ [auto ord: Ord k] (map: Map k v) (key: k) (present: key ∈ map): 1 ≤ Map.size map :=
  match found: map.get key with
    | Some value =>
      let listed: (key, value) ∈ map.toList := (Map.memToList map key value).backward found
      match entries: map.toList with
        | [first, ..rest] => rewrite Map.sizeToList map, entries then arithmetic

--| Removing a key the map holds leaves strictly fewer entries: the measure that a loop removing a key per step
--| decreases on ([`Map.sizeRemove`]).
theorem Map.removeSmaller ∀ [auto ord: Ord k] (map: Map k v) (key: k)
    (present: key ∈ map):
    Map.size (map.remove key) < Map.size map :=
  let some := Map.sizePositive map key present
  rewrite Map.sizeRemove map key, present then arithmetic

theorem Map.toListMapWithKey ∀ (f: k → v → w) (m: Map k v [ord := o]):
    Map.toList (Map.mapWithKey m f) = Map.Spec.mapWithKey f (Map.toList m) :=
  Map.indRaw
    [p := m' => Map.toList (Map.mapWithKey m' f) = Map.Spec.mapWithKey f (Map.toList m')]
    (r => Map.Raw.toListMapWithKey f r)
    m

theorem Map.minToList ∀ (m: Map k v [ord := o]): Map.min m = List.head (Map.toList m) :=
  Map.indRaw [p := m' => Map.min m' = List.head (Map.toList m')] (r => Map.Raw.minToList r) m

--| Views of two maps with the same entries left agree.
theorem Map.viewsAgree ∀ (x y: Option ((k, v), Map.Raw k v [ord := o]))
    (same: Option.map x (view => (view.fst, Map.Raw.toList view.snd))
      = Option.map y (view => (view.fst, Map.Raw.toList view.snd))):
    Option.map x (view => (view.fst, Map.ofRaw view.snd)) = Option.map y (view => (view.fst, Map.ofRaw view.snd)) :=
  match x, y with
    | None, None => byComputing
    | Some (smallest, rest), Some (other, otherRest) =>
      let pairs := Option.someInjective same
      rewrite Eq.cong Pair.fst pairs then
        Eq.cong
          (left => Some (other, left))
          (Map.toListInjective (Map.ofRaw rest) (Map.ofRaw otherRest) (Eq.cong Pair.snd pairs))

theorem Map.popMinRespects ∀ (a b: Map.Raw k v [ord := o])
    (same: Map.Raw.Equiv a b):
    Map.popMinRaw a = Map.popMinRaw b :=
  Map.viewsAgree
    (Map.Raw.popMin a)
    (Map.Raw.popMin b)
    (calc Option.map (Map.Raw.popMin a) (view => (view.fst, Map.Raw.toList view.snd))
      _ = Map.Spec.uncons (Map.Raw.toList a) := Map.Raw.popMinToList a
      _ = Map.Spec.uncons (Map.Raw.toList b) := Eq.cong Map.Spec.uncons same
      _ = Option.map (Map.Raw.popMin b) (view => (view.fst, Map.Raw.toList view.snd)) :=
        (Map.Raw.popMinToList b).flipped)

--| `popMinSpec` for one representative, given its view and its entries.
theorem Map.popMinSpecRaw ∀ [auto ord: Ord k] (r: Map.Raw k v) (x: Option ((k, v), Map.Raw k v)) (entries: List (k, v))
    (viewed: Option.map x (view => (view.fst, Map.Raw.toList view.snd)) = Map.Spec.uncons entries)
    (listed: Map.Raw.toList r = entries):
    Option.map x (view => (view.fst, Map.ofRaw view.snd))
      = Option.map (List.head entries) (entry => (entry, Map.remove (Map.ofRaw r) entry.fst)) :=
  match x, entries with
    | None, [] => byComputing
    | Some ((key, value), rest), [entry, ..more] =>
      let pairs := Option.someInjective viewed
      let first: (key, value) = entry := Eq.cong Pair.fst pairs
      let whole: Map.Raw.toList r = [(key, value), ..Map.Raw.toList rest] :=
        rewrite first, Eq.cong Pair.snd pairs then listed
      let left: Map.Raw.toList rest = Map.Raw.toList (Map.Raw.remove key r) :=
        rewrite Map.Raw.toListRemove key r, whole, Ord.compareSelf key
      rewrite <- first then
        Eq.cong
          (later => Some ((key, value), later))
          (Map.toListInjective (Map.ofRaw rest) (Map.ofRaw (Map.Raw.remove key r)) left)

--| `popMin` is `min` and `remove` together.
theorem Map.popMinSpec ∀ [auto ord: Ord k] (m: Map k v):
    Map.popMin m = Option.map (Map.min m) (entry => (entry, Map.remove m entry.fst)) :=
  Map.indRaw
    [p := m' => Map.popMin m' = Option.map (Map.min m') (entry => (entry, Map.remove m' entry.fst))]
    (r =>
      rewrite Map.minToList (Map.ofRaw r) then
        Map.popMinSpecRaw r (Map.Raw.popMin r) (Map.Raw.toList r) (Map.Raw.popMinToList r) byComputing)
    m

theorem Map.maxToList ∀ (m: Map k v [ord := o]): Map.max m = List.last (Map.toList m) :=
  Map.indRaw [p := m' => Map.max m' = List.last (Map.toList m')] (r => Map.Raw.maxToList r) m

theorem Map.belowToList ∀ [auto ord: Ord k] (m: Map k v) (key: k):
    Map.below m key = List.last (List.filter (Map.toList m) (e => Map.Spec.isLess e.fst key)) :=
  Map.indRaw
    [p := m' => Map.below m' key = List.last (List.filter (Map.toList m') (e => Map.Spec.isLess e.fst key))]
    (r => Map.Raw.belowToList r key)
    m

theorem Map.aboveToList ∀ [auto ord: Ord k] (m: Map k v) (key: k):
    Map.above m key = List.find (Map.toList m) (e => Map.Spec.isLess key e.fst) :=
  Map.indRaw
    [p := m' => Map.above m' key = List.find (Map.toList m') (e => Map.Spec.isLess key e.fst)]
    (r => Map.Raw.aboveToList r key)
    m

theorem Map.belowLastBelow ∀ [auto ord: Ord k] (m: Map k v) (key: k):
    Map.below m key = Map.Spec.lastBelow key None (Map.toList m) :=
  Eq.trans
    (Map.belowToList m key)
    (Eq.flipped
      (Eq.trans
        (Map.Spec.lastBelowFilter key None (Map.toList m))
        (Map.Spec.lastOrNone (List.filter (Map.toList m) (e => Map.Spec.isLess e.fst key)))))

--| What `below` finds: an entry with a key below `key`, and no key of the
--| map between the two.
theorem Map.belowSome ∀ [auto ord: Ord k] (m: Map k v) (key found: k) (value: v)
    (h: Map.below m key = Some (found, value)):
    (Map.get m found = Some value)
      ∧ ((found < key) ∧ (∀ (other: k) => found < other → other < key → Map.contains m other = False)) :=
  let lastBelow: Map.Spec.lastBelow key None (Map.toList m) = Some (found, value) :=
    Eq.trans (Map.belowLastBelow m key).flipped h
  match Map.Spec.lastBelowFrom key None (Map.toList m) (found, value) lastBelow with
    | Inl none => Void.impossible (Option.noneNotSome (found, value) none)
    | Inr (Both inList less) =>
      Both
        ((Map.memToList m found value).forward inList)
        (Both (ord.lessThanOf found key less) (other between beforeKey =>
          match has: Map.contains m other with
            | False => byComputing
            | True =>
              Void.impossible
                (Map.Spec.lastBelowGreatest key None None
                  (Map.toList m)
                  (Map.toListSorted m)
                  (found, value)
                  lastBelow
                  other
                  (Map.memKeysOfContains m other has)
                  (ord.lessThanTo other key beforeKey)
                  (ord.lessThanTo found other between))))

--| When `below` finds nothing, no key of the map is below `key`.
theorem Map.belowNone ∀ [auto ord: Ord k] (m: Map k v) (key: k)
    (h: Map.below m key = None) (other: k)
    (less: other < key):
    Map.contains m other = False :=
  match has: Map.contains m other with
    | False => byComputing
    | True =>
      Void.impossible
        (Map.Spec.lastBelowNone key None
          (Map.toList m)
          (Eq.trans (Map.belowLastBelow m key).flipped h)
          other
          (Map.memKeysOfContains m other has)
          (ord.lessThanTo other key less))

--| What `above` finds: an entry with a key above `key`, and no key of the
--| map between the two.
theorem Map.aboveSome ∀ [auto ord: Ord k] (m: Map k v) (key found: k) (value: v)
    (h: Map.above m key = Some (found, value)):
    (Map.get m found = Some value)
      ∧ ((key < found) ∧ (∀ (other: k) => key < other → other < found → Map.contains m other = False)) :=
  let first: List.find (Map.toList m) (e => Map.Spec.isLess key e.fst) = Some (found, value) :=
    Eq.trans (Map.aboveToList m key).flipped h
  match List.findSome (Map.toList m) (e => Map.Spec.isLess key e.fst) (found, value) first with
    | Both passes inList =>
      Both
        ((Map.memToList m found value).forward inList)
        (Both (ord.lessThanOf key found (Map.Spec.isLessSound key found passes)) (other afterKey beforeFound =>
          match has: Map.contains m other with
            | False => byComputing
            | True =>
              Void.impossible
                (Map.Spec.findAboveLeast key None
                  (Map.toList m)
                  (Map.toListSorted m)
                  (found, value)
                  first
                  other
                  (Map.memKeysOfContains m other has)
                  (ord.lessThanTo key other afterKey)
                  (ord.lessThanTo other found beforeFound))))

--| When `above` finds nothing, no key of the map is above `key`.
theorem Map.aboveNone ∀ [auto ord: Ord k] (m: Map k v) (key: k)
    (h: Map.above m key = None) (other: k)
    (more: key < other):
    Map.contains m other = False :=
  match got: Map.get m other with
    | None => byComputing
    | Some value =>
      Void.impossible
        (List.findNoneNotMem
          (Map.toList m)
          (e => Map.Spec.isLess key e.fst)
          (other, value)
          (Map.Spec.isLessOf key other (ord.lessThanTo key other more))
          ((Map.memToList m other value).backward got)
          (Eq.trans (Map.aboveToList m key).flipped h))

-- What `get` says about each operation

theorem Map.getEmpty ∀ [auto ord: Ord k] (key: k): Map.get (Map.empty: Map k v) key = None := byComputing

theorem Map.getInsert ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v):
    (m |> Map.insert key value |> Map.get key) = Some value :=
  Map.indRaw
    [p := m' => (m' |> Map.insert key value |> Map.get key) = Some value]
    (r => Map.Raw.getInsert key value r)
    m

--| Inserting at one key leaves every other key's value.
theorem Map.getInsertOther ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (other: k)
    (ne: other ≠ key):
    (m |> Map.insert key value |> Map.get other) = Map.get m other :=
  Map.indRaw
    [p := m' => (m' |> Map.insert key value |> Map.get other) = Map.get m' other]
    (r => Map.Raw.getInsertOther key value other ne r)
    m

theorem Map.getInsertWith ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (f: v → v → v):
    Map.get (Map.insertWith m key value f) key = Some (Map.Tree.combine f value (Map.get m key)) :=
  Map.indRaw
    [p := m' => Map.get (Map.insertWith m' key value f) key = Some (Map.Tree.combine f value (Map.get m' key))]
    (r => Map.Raw.getInsertWith f key value r)
    m

--| What `Map.insertWith m key value f` stores at `key`, given what was there: `value` when
--| nothing was, else `f value old` ([`Map.getInsertWithCombine`]).
def Map.combine (f: v → v → v) (value: v) (old: Option v): v := Map.Tree.combine f value old

--| `insertWith` stores `Map.combine f value old` at the key, `old` being what `get` found before.
theorem Map.getInsertWithCombine ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (f: v → v → v):
    Map.get (Map.insertWith m key value f) key = Some (Map.combine f value (Map.get m key)) :=
  Map.getInsertWith m key value f

theorem Map.getMap ∀ [auto ord: Ord k] (m: Map k v) (key: k) (f: v → w):
    Map.get (Map.map m f) key = Option.map (Map.get m key) f :=
  Map.indRaw [p := m' => Map.get (Map.map m' f) key = Option.map (Map.get m' key) f] (r => Map.Raw.getMap r key f) m

theorem Map.getFromList ∀ [auto ord: Ord k] (key: k) (xs: List (k, v)):
    Map.get (Map.fromList xs) key = Map.lookupLast key xs :=
  Map.Raw.getFromListFast key xs

--| A map is the map of its own entries: `Map.fromList m.toList = m`, and so
--| `m.toList.toMap = m`.
-- Both sides find the same value at every key (`Map.ext`): `toList` has each
-- key once, in order, so the last pair for a key is the only one.
theorem Map.fromListToList ∀ [auto ord: Ord k] (m: Map k v): Map.fromList (Map.toList m) = m :=
  Map.ext (Map.fromList (Map.toList m)) m (key =>
    calc Map.get (Map.fromList (Map.toList m)) key
      _ = Map.lookupLast key (Map.toList m) := Map.getFromList key (Map.toList m)
      _ = Map.Tree.lookupList key (Map.toList m) :=
        Map.Spec.lookupLastAscending key None (Map.toList m) (Map.toListSorted m)
      _ = Map.get m key := (Map.getToList m key).flipped)

--| The last pair for a key is in the second list, if it has one.
theorem Map.lookupLastAppendRight ∀ [auto ord: Ord k] (key: k) (ys: List (k, v)) [found: v]
    (got: Map.lookupLast key ys = Some found) (xs: List (k, v)):
    Map.lookupLast key (xs ++ ys) = Some found :=
  match xs with
    | [] => got
    | [(kk, vv), ..rest] => rewrite Map.lookupLastAppendRight key ys got rest

--| With no pair for the key in the second list, the last is the first list's.
theorem Map.lookupLastAppendLeft ∀ [auto ord: Ord k] (key: k) (ys: List (k, v))
    (missing: Map.lookupLast key ys = None) (xs: List (k, v)):
    Map.lookupLast key (xs ++ ys) = Map.lookupLast key xs :=
  match xs with
    | [] => missing
    | [(kk, vv), ..rest] => rewrite Map.lookupLastAppendLeft key ys missing rest

--| A first pair with another key doesn't change the last pair for `key`.
theorem Map.lookupLastConsOther ∀ [auto ord: Ord k] (key kk: k) (vv: v) (rest: List (k, v))
    (apart: key ≠ kk):
    Map.lookupLast key [(kk, vv), ..rest] = Map.lookupLast key rest :=
  match found: Map.lookupLast key rest with
    | Some x => byComputing
    | None =>
      match e: Ord.compare key kk with
        | Equal => Void.impossible (apart (ord.equal key kk e))
        | Less | Greater => byComputing

--| A first pair for `key` is the last one when the rest has none.
theorem Map.lookupLastConsSame ∀ [auto ord: Ord k] (key: k) (vv: v) (rest: List (k, v))
    (missing: Map.lookupLast key rest = None):
    Map.lookupLast key [(key, vv), ..rest] = Some vv :=
  rewrite missing, Ord.compareSelf key

--| The value `lookupLast` finds is in the list, under the key looked up.
theorem Map.lookupLastMem ∀ [auto ord: Ord k] (key: k) (xs: List (k, v)) (value: v)
    (found: Map.lookupLast key xs = Some value):
    (key, value) ∈ xs :=
  match xs with
    | [(kk, vv), ..rest] =>
      match r: Map.lookupLast key rest with
        | Some x =>
          let same: x = value := Option.someInjective found
          Inr (Map.lookupLastMem key rest value (rewrite <- same then r))
        | None =>
          match c: Ord.compare key kk with
            | Equal =>
              let sameKey: key = kk := ord.equal key kk c
              let sameValue: vv = value := Option.someInjective found
              Inl (rewrite <- sameKey, <- sameValue)

--| A key with a pair in the list has a last pair.
theorem Map.lookupLastSome ∀ [auto ord: Ord k] (key: k) (xs: List (k, v)) (value: v)
    (member: (key, value) ∈ xs):
    ∃ (found: v) => Map.lookupLast key xs = Some found :=
  match xs with
    | [(kk, vv), ..rest] =>
      match r: Map.lookupLast key rest with
        | Some x => (x, byComputing)
        | None =>
          match member with
            | Inl same => (vv, rewrite <- Eq.cong Pair.fst same, Ord.compareSelf kk)
            | Inr inRest =>
              let (x, e) := Map.lookupLastSome key rest value inRest
              Void.impossible (Option.noneNotSome _ (Eq.trans r.flipped e))

--| A key whose pairs all carry one value has that value last.
theorem Map.lookupLastAll ∀ [auto ord: Ord k] (key: k) (xs: List (k, v)) (value: v)
    (member: (key, value) ∈ xs)
    (same: ∀ (other: v) => (key, other) ∈ xs → other = value):
    Map.lookupLast key xs = Some value :=
  match xs with
    | [(kk, vv), ..rest] =>
      match r: Map.lookupLast key rest with
        | Some other => rewrite same other (Inr (Map.lookupLastMem key rest other r))
        | None =>
          match member with
            | Inl pair =>
              let sameKey: key = kk := (Eq.cong Pair.fst pair).flipped
              let sameValue: value = vv := (Eq.cong Pair.snd pair).flipped
              rewrite <- sameKey, <- sameValue then Map.lookupLastConsSame key value rest r
            | Inr later =>
              Void.impossible
                (Option.someNotNone value
                  (Eq.trans (Map.lookupLastAll key rest value later (other held => same other (Inr held))).flipped r))

--| A key the map built from pairs has is among the pairs.
theorem Map.getFromListMem ∀ [auto ord: Ord k] (pairs: List (k, v)) (key: k) (value: v)
    (found: Map.get (Map.fromList pairs) key = Some value):
    (key, value) ∈ pairs :=
  Map.lookupLastMem key pairs value (Eq.trans (Map.getFromList key pairs).flipped found)

--| In a map's own list each key appears once, so the last pair for a key is
--| what `get` finds.
theorem Map.lookupLastToList ∀ [auto ord: Ord k] (m: Map k v) (key: k):
    Map.lookupLast key (Map.toList m) = Map.get m key :=
  Eq.trans (Map.Spec.lookupLastAscending key None (Map.toList m) (Map.toListSorted m)) (Map.getToList m key).flipped

theorem Map.getInsertWithOther ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (other: k)
    (ne: other ≠ key) (f: v → v → v):
    Map.get (Map.insertWith m key value f) other = Map.get m other :=
  Map.indRaw
    [p := m' => Map.get (Map.insertWith m' key value f) other = Map.get m' other]
    (r => Map.Raw.getInsertWithOther f key value other ne r)
    m

--| A map of lists built by `insertWith (new old => new ++ old)` only grows: if
--| `x` has the list `ws`, then after adding `[added]` under any key `y`, `x`
--| still has a list that contains every element of `ws`. Use it to carry
--| "this element is listed under `x`" through a fold of such inserts.
theorem Map.getInsertWithAppendKeeps ∀ [auto ord: Ord k] (m: Map k (List a)) (y: k) (added: a) (x: k) (ws: List a)
    (got: Map.get m x = Some ws):
    ∃ (ws': List a) => Map.get (Map.insertWith m y [added] (new old => new ++ old)) x = Some ws' ∧ ws ⊆ ws' :=
  if same: x = y then
    let atY: Map.get m y = Some ws := rewrite <- same then got
    (
      [added] ++ ws,
      Both (rewrite same, Map.getInsertWith m y [added] (new old => new ++ old), atY) (w inWs => Inr inWs)
    )
  else (ws, Both (Eq.trans (Map.getInsertWithOther m y [added] x same (new old => new ++ old)) got) (w inWs => inWs))

--| After `insertWith (new old => new ++ old)` with `[added]` under `y`, `y` has
--| a list that contains `added`, whether or not it had one before.
theorem Map.getInsertWithAppendHit ∀ [auto ord: Ord k] (m: Map k (List a)) (y: k) (added: a):
    ∃ (ws: List a) => Map.get (Map.insertWith m y [added] (new old => new ++ old)) y = Some ws ∧ added ∈ ws :=
  match g: Map.get m y with
    | Some old =>
      ([added] ++ old, Both (rewrite Map.getInsertWith m y [added] (new old => new ++ old), g) (Inl byComputing))
    | None => ([added], Both (rewrite Map.getInsertWith m y [added] (new old => new ++ old), g) (Inl byComputing))

--| What a map holds after an insert: the new entry, or what it held before.
theorem Map.getInsertCases ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (other: k) (found: v)
    (there: Map.get (Map.insert m key value) other = Some found):
    ((other = key) ∧ (found = value)) ∨ (Map.get m other = Some found) :=
  match same: other == key with
    | True =>
      let equal := same.read
      Inl (Both equal (Option.someInjective (Eq.trans there.flipped (rewrite equal then Map.getInsert m key value))))
    | False => Inr (Eq.trans (Eq.flipped (Map.getInsertOther m key value other same.read)) there)

--| Inserting a key not there keeps every entry.
theorem Map.getInsertKeeps ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v)
    (fresh: Map.contains m key = False)
    (other: k) (found: v)
    (there: Map.get m other = Some found):
    Map.get (Map.insert m key value) other = Some found :=
  match same: other == key with
    | True =>
      let equal := same.read
      Void.impossible
        (Bool.falseNotTrue (Eq.trans fresh.flipped (rewrite <- equal then Map.containsOfGet m other found there)))
    | False => Eq.trans (Map.getInsertOther m key value other same.read) there

--| A key the map holds reads as its value, whatever the fallback.
theorem Map.getOrSome ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value fallback: v)
    (found: m.get key = Some value):
    m.getOr key fallback = value :=
  rewrite found

--| A key the map lacks reads as the fallback.
theorem Map.getOrNone ∀ [auto ord: Ord k] (m: Map k v) (key: k) (fallback: v)
    (missing: m.get key = None):
    m.getOr key fallback = fallback :=
  rewrite missing

--| Reading after an insert gives the new value at the key and what was there
--| elsewhere.
theorem Map.getOrInsert ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (other: k) (fallback: v):
    (m.insert key value).getOr other fallback = (if key == other then value else m.getOr other fallback) :=
  match same: key == other with
    | True => rewrite <- same.read then (rewrite Map.getInsert m key value)
    | False =>
      let apart: other ≠ key := isSame => Bool.trueNotFalse (rewrite isSame, DecEq.refl key at same then same)
      rewrite Map.getInsertOther m key value other apart

--| Inserting one value at each of several keys: reading a key among them
--| gives the value, any other key gives what the map held.
theorem Map.getOrInsertAll ∀ [auto ord: Ord k] (m: Map k v) (value: v) (other: k) (fallback: v) (keys: List k):
    (keys.foldLeft m (written key => written.insert key value)).getOr other fallback
      = (if keys.contains other then value else m.getOr other fallback) :=
  match keys with
    | [] => byComputing
    | [key, ..rest] =>
      rewrite Map.getOrInsertAll (m.insert key value) value other fallback rest,
          Map.getOrInsert m key value other fallback then
        cases

--| The values add up to the same as `f` over the keys, when `f` reads the map
--| (with 0 for a key not in it): the way to sum a map's values with a spec
--| function over its keys.
theorem Map.sumValuesEqSumByKeys ∀ [auto ord: Ord k] (m: Map k Nat) (f: k → Nat)
    (reads: ∀ (key: k) => f key = m.getOr key 0):
    m.values.sum = m.keys.sumBy f :=
  calc m.values.sum
    _ = m.toList.sumBy Pair.snd := List.foldLeftMap m.toList 0 Nat.add Pair.snd
    _ = m.toList.sumBy (entry => f entry.fst) :=
      List.sumByCongMem m.toList Pair.snd (entry => f entry.fst) ((key, value) member =>
        Eq.flipped (Eq.trans (reads key) (rewrite (Map.memToList m key value).forward member)))
    _ = m.keys.sumBy f := Eq.flipped (List.foldLeftMap m.toList 0 (total key => total + f key) Pair.fst)

--| A key `contains` finds has a value.
theorem Map.getOfContains ∀ [auto ord: Ord k] (m: Map k v) (key: k)
    (there: key ∈ m):
    Exists v (value => Map.get m key = Some value) :=
  match found: Map.get m key with | Some value => Witness value byComputing

--| A key the map doesn't have is found at no value.
theorem Map.getNoneOfNotMem ∀ [auto ord: Ord k] (m: Map k v) (key: k) (missing: key ∉ m): Map.get m key = None :=
  match found: Map.get m key with
    | Some value => Void.impossible (missing (Map.containsOfGet m key value found))
    | None => byComputing

--| A key the map finds no value at is not one of its keys.
theorem Map.notMemOfGetNone ∀ [auto ord: Ord k] (m: Map k v) (key: k) (missing: Map.get m key = None): key ∉ m :=
  held =>
    let (value, found) := Map.getOfContains m key held
    Option.noneNotSome value (Eq.trans missing.flipped found)

--| The smallest entry is the one `get` finds at its key.
theorem Map.minGet ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v)
    (least: m.min = Some (key, value)):
    m.get key = Some value :=
  match entries: Map.toList m with
    | [] => rewrite Map.minToList m, entries at least then cases
    | [first, ..rest] =>
      let head: Some first = Some (key, value) := rewrite Map.minToList m, entries at least then least
      let isFirst := Option.someInjective head
      (Map.memToList m key value).forward (rewrite <- isFirst, entries then Inl byComputing)

--| A map with a key has a smallest entry.
theorem Map.minSome ∀ [auto ord: Ord k] (m: Map k v) (key: k)
    (there: key ∈ m):
    ∃ (least: k) (found: v) => m.min = Some (least, found) :=
  let (value, found) := Map.getOfContains m key there
  let member := (Map.memToList m key value).backward found
  match entries: Map.toList m with | [(start, shape), ..rest] => (start, shape, rewrite Map.minToList m, entries)

--| A map that isn't empty has a key.
theorem Map.memOfNotEmpty ∀ [auto ord: Ord k] (m: Map k v) (notEmpty: m.isEmpty = False): ∃ (key: k) => key ∈ m :=
  let sizeNotZero: Map.size m ≠ 0 := notEmpty.read
  match entries: Map.toList m with
    | [] =>
      let zero: Map.size m = 0 := rewrite Map.sizeToList m, entries
      Void.impossible (sizeNotZero zero)
    | [(key, value), ..rest] =>
      Witness key (Map.containsOfMemToList m key (key, value) (rewrite entries then Inl byComputing) byComputing)

--| The empty map is empty.
theorem Map.isEmptyEmpty ∀ [auto ord: Ord k]: (Map.empty: Map k v).isEmpty := byComputing

--| A map is empty just when its size is 0.
theorem Map.isEmptyIffSize ∀ (m: Map k v [ord := o]): m.isEmpty ↔ m.size = 0 :=
  { forward = .read, backward = zero => zero }

--| A map with a key isn't empty.
theorem Map.notEmptyOfMem ∀ [auto ord: Ord k] (m: Map k v) (key: k) (present: key ∈ m): m.isEmpty = False :=
  match empty: m.isEmpty with
    | False => byComputing
    | True =>
      let zero: Map.size m = 0 := empty.read
      Void.impossible (arithmetic [Map.sizePositive m key present])

--| An empty map holds no key.
theorem Map.missingOfIsEmpty ∀ [auto ord: Ord k] (m: Map k v)
    (empty: m.isEmpty = True) (key: k):
    Map.contains m key = False :=
  match there: Map.contains m key with
    | False => byComputing
    | True => (Bool.falseNotTrue (Eq.trans (Map.notEmptyOfMem m key there).flipped empty)).impossible

--| A map is empty just when it holds no key.
theorem Map.isEmptyIffNotMem ∀ [auto ord: Ord k] (m: Map k v): m.isEmpty ↔ (∀ (key: k) => key ∉ m) := {
  forward = none => key held => Bool.falseNotTrue (Eq.trans (Map.notEmptyOfMem m key held).flipped none),
  backward = no =>
    match empty: m.isEmpty with
      | True => byComputing
      | False =>
        let (key, held) := Map.memOfNotEmpty m empty
        (no key held).impossible
}

--| A map is empty just when `get` finds nothing at any key.
theorem Map.isEmptyIffGet ∀ [auto ord: Ord k] (m: Map k v): m.isEmpty ↔ (∀ (key: k) => m.get key = None) := {
  forward = none => key => Map.getNoneOfNotMem m key ((Map.isEmptyIffNotMem m).forward none key),
  backward = gets =>
    (Map.isEmptyIffNotMem m).backward (key held =>
      let (value, found) := Map.getOfContains m key held
      Option.noneNotSome value ((gets key).flipped.trans found))
}

--| `insertNew` is `insert` when the key is absent, and `None` when it is there: the one-pass walk gives the
--| same answers as a lookup followed by an insert.
--|
--| Proof idea: on a raw map, split on what `Raw.insertNew` gave; a map means the key was absent and its entries
--| are `insert`'s ([`Map.Raw.insertNewSome`]), `None` means the key is there ([`Map.Raw.insertNewNone`]).
theorem Map.insertNewEq ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v):
    Map.insertNew m key value
      = (match Map.get m key with
        | None => Some (Map.insert m key value)
        | Some _ => None) :=
  Map.indRaw
    [p := (m' =>
      Map.insertNew m' key value
        = (match Map.get m' key with
          | None => Some (Map.insert m' key value)
          | Some _ => None))]
    (r =>
      match c: Map.Raw.insertNew key value r with
        | None =>
          match g: Map.Raw.get key r with
            | None =>
              let there := Map.Raw.insertNewNone key value r c
              (Bool.falseNotTrue (rewrite g at there then there)).impossible
            | Some _ => byComputing
        | Some built =>
          let facts := Map.Raw.insertNewSome key value r built c
          let quot: (Quot.mk built: Quot (Map.Raw k v) Map.Raw.Equiv) = Quot.mk (Map.Raw.insert key value r) :=
            Quot.sound facts.right
          rewrite facts.left then Eq.cong (q => Some ({ raw = q }: Map k v)) quot)
    m

--| A key just inserted is there.
theorem Map.containsInsertSame ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v): key ∈ Map.insert m key value :=
  rewrite Map.getInsert m key value

--| Inserting keeps the keys already there.
theorem Map.containsInsertKeeps ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (other: k)
    (there: other ∈ m):
    other ∈ Map.insert m key value :=
  match same: other == key with
    | True => rewrite same.read then Map.containsInsertSame m key value
    | False => rewrite Map.getInsertOther m key value other same.read then there

--| After an insert, a map has exactly the key inserted and the keys it had before.
theorem Map.containsInsertIff ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (other: k):
    (other ∈ Map.insert m key value) ↔ (other = key ∨ other ∈ m) :=
  {
    forward = held =>
      if same: other = key then Inl same else Inr (rewrite Map.getInsertOther m key value other same at held then held),
    backward = match
      | Inl same => rewrite same then Map.containsInsertSame m key value
      | Inr there => Map.containsInsertKeeps m key value other there
  }

theorem Map.getRemove ∀ [auto ord: Ord k] (m: Map k v) (key: k): Map.get (Map.remove m key) key = None :=
  Map.indRaw [p := m' => Map.get (Map.remove m' key) key = None] (r => Map.Raw.getRemove key r) m

theorem Map.getRemoveOther ∀ [auto ord: Ord k] (m: Map k v) (key other: k)
    (ne: other ≠ key):
    Map.get (Map.remove m key) other = Map.get m other :=
  Map.indRaw
    [p := m' => Map.get (Map.remove m' key) other = Map.get m' other]
    (r => Map.Raw.getRemoveOther key other ne r)
    m

theorem Map.getAlter ∀ [auto ord: Ord k] (m: Map k v) (key: k) (f: Option v → Option v):
    Map.get (Map.alter m key f) key = f (Map.get m key) :=
  Map.indRaw [p := m' => Map.get (Map.alter m' key f) key = f (Map.get m' key)] (r => Map.Raw.getAlter f key r) m

theorem Map.getAlterOther ∀ [auto ord: Ord k] (m: Map k v) (key other: k)
    (ne: other ≠ key) (f: Option v → Option v):
    Map.get (Map.alter m key f) other = Map.get m other :=
  Map.indRaw
    [p := m' => Map.get (Map.alter m' key f) other = Map.get m' other]
    (r => Map.Raw.getAlterOther f key other ne r)
    m

theorem Map.getAdjust ∀ [auto ord: Ord k] (m: Map k v) (key: k) (f: v → v):
    Map.get (Map.adjust m key f) key = Option.map (Map.get m key) f :=
  Map.indRaw
    [p := m' => Map.get (Map.adjust m' key f) key = Option.map (Map.get m' key) f]
    (r => Map.Raw.getAdjust r key f)
    m

theorem Map.getAdjustOther ∀ [auto ord: Ord k] (m: Map k v) (key other: k)
    (ne: other ≠ key) (f: v → v):
    Map.get (Map.adjust m key f) other = Map.get m other :=
  Map.indRaw
    [p := m' => Map.get (Map.adjust m' key f) other = Map.get m' other]
    (r => Map.Raw.getAdjustOther f key other ne r)
    m

--| `filter` keeps the value at `key` if `p` holds of it.
theorem Map.getFilter ∀ [auto ord: Ord k] (m: Map k v) (key: k) (p: k → v → Bool):
    Map.get (Map.filter m p) key = Option.filter (Map.get m key) (p key) :=
  calc (m.filter p).get key
    _ = Map.Tree.lookupList key (m.filter p).toList := Map.getToList (Map.filter m p) key
    _ = Map.Tree.lookupList key (m.toList.filter (e => p e.fst e.snd)) :=
      Eq.cong (Map.Tree.lookupList key) (Map.toListFilterList m p)
    _ = (Map.Tree.lookupList key m.toList).filter (p key) :=
      Map.Spec.lookupFilter p key None (Map.toList m) (Map.toListSorted m)
    _ = (m.get key).filter (p key) := Eq.cong (.filter (p key)) (Map.getToList m key).flipped

--| A key is in a filtered map exactly when it is in the map with a value `p`
--| keeps.
theorem Map.containsFilter ∀ [auto ord: Ord k] (m: Map k v) (key: k) (p: k → v → Bool):
    Map.contains (Map.filter m p) key = Option.any (Map.get m key) (p key) :=
  rewrite Map.getFilter m key p then
    match Map.get m key with
      | Some value =>
        match p key value with
          | True | False => byComputing
      | None => byComputing

--| What a fold over sorted entries leaves at `key`, for a step that changes
--| only the key it's given (`atKey`, `elsewhere`), such as inserting each
--| entry in turn. A sorted list has at most one entry at `key`.
theorem Map.getFold ∀ [auto ord: Ord k] (step: Map k w → k → v → Map k w) (h: v → Option w → Option w) (key: k)
    (atKey: ∀ (m: Map k w) (value: v) => Map.get (step m key value) key = h value (Map.get m key))
    (elsewhere: ∀ (m: Map k w) (kk: k) (value: v) => key ≠ kk → Map.get (step m kk value) key = Map.get m key)
    (lo: Option k) (xs: List (k, v)) (m: Map k w)
    (asc: Map.Spec.Ascending ord lo xs):
    Map.get (Map.Spec.foldLeft step m xs) key = Map.Spec.atKey h (Map.Tree.lookupList key xs) (Map.get m key) :=
  match xs, asc with
    | [], asc => byComputing
    | [(kk, vv), ..rest], Both a arest =>
      rewrite Map.getFold step h key atKey elsewhere (Some kk) rest (step m kk vv) arest then
        match d: Ord.compare key kk with
          | Equal =>
            rewrite Map.Spec.lookupBelow key kk rest arest (z => Ordering.equalNotGreater (Eq.trans d.flipped z)),
                Eq.flipped (ord.equal key kk d) then
              atKey m vv
          | Less =>
            Eq.cong
              (Map.Spec.atKey h (Map.Tree.lookupList key rest))
              (elsewhere m kk vv
                (Map.Spec.notEqualOfCompare key kk (z => Ordering.lessNotEqual (Eq.trans d.flipped z))))
          | Greater =>
            Eq.cong
              (Map.Spec.atKey h (Map.Tree.lookupList key rest))
              (elsewhere m kk vv
                (Map.Spec.notEqualOfCompare key kk (z => Ordering.greaterNotEqual (Eq.trans d.flipped z))))

--| `unionWith`: the values there are, with `f` where both maps have one.
theorem Map.getUnionWith ∀ [auto ord: Ord k] (a: Map k v) (key: k) (b: Map k v) (f: v → v → v):
    Map.get (Map.unionWith a b f) key = Option.merge (Map.get a key) (Map.get b key) f :=
  Map.indRaw
    [p := a' => Map.get (Map.unionWith a' b f) key = Option.merge (Map.get a' key) (Map.get b key) f]
    (ra =>
      Map.indRaw
        [p := b' =>
          Map.get (Map.unionWith (Map.ofRaw ra) b' f) key
            = Option.merge (Map.get (Map.ofRaw ra) key) (Map.get b' key) f]
        (rb => Map.Raw.getUnionWith ra key rb f)
        b)
    a

--| Merging that keeps the first value is `orElse`.
theorem Map.Spec.mergeFirst ∀ (a b: Option v): Option.merge a b (x y => x) = Option.orElse a b := match a, b with
  | Some _ | None, Some _ | None => byComputing

--| Inserting into a raw map, then taking its class, is inserting into the class.
theorem Map.ofRawFoldInsert ∀ [auto ord: Ord k] (xs: List (k, v)) (r: Map.Raw k v):
    Map.ofRaw (Map.Spec.foldLeft (acc key value => Map.Raw.insert key value acc) r xs)
      = Map.Spec.foldLeft (acc key value => Map.insert acc key value) (Map.ofRaw r) xs :=
  match xs with
    | [] => byComputing
    | [(kk, vv), ..rest] => Map.ofRawFoldInsert rest (Map.Raw.insert kk vv r)

theorem Map.getUnionRaw ∀ [auto ord: Ord k] (key: k) (ra rb: Map.Raw k v):
    Map.get (Map.union (Map.ofRaw ra) (Map.ofRaw rb)) key = Option.orElse (Map.Raw.get key ra) (Map.Raw.get key rb) :=
  Eq.trans
    (Map.Raw.getUnionWith ra key rb (new old => new))
    (Map.Spec.mergeFirst (Map.Raw.get key ra) (Map.Raw.get key rb))

--| `union`: the first map's value, else the second's.
theorem Map.getUnion ∀ [auto ord: Ord k] (a: Map k v) (key: k) (b: Map k v):
    Map.get (Map.union a b) key = Option.orElse (Map.get a key) (Map.get b key) :=
  Map.indRaw
    [p := a' => Map.get (Map.union a' b) key = Option.orElse (Map.get a' key) (Map.get b key)]
    (ra =>
      Map.indRaw
        [p := b' =>
          Map.get (Map.union (Map.ofRaw ra) b') key = Option.orElse (Map.get (Map.ofRaw ra) key) (Map.get b' key)]
        (rb => Map.getUnionRaw key ra rb)
        b)
    a

--| A key the left map has keeps its value in the union, which prefers it.
theorem Map.getUnionLeft ∀ [auto ord: Ord k] (a b: Map k v) (key: k) (value: v)
    (found: Map.get a key = Some value):
    Map.get (Map.union a b) key = Some value :=
  rewrite Map.getUnion a key b, found

--| A key only the right map has is found in the union at its value.
theorem Map.getUnionRight ∀ [auto ord: Ord k] (a b: Map k v) (key: k) (value: v)
    (missing: Map.get a key = None)
    (found: Map.get b key = Some value):
    Map.get (Map.union a b) key = Some value :=
  rewrite Map.getUnion a key b, missing, found

--| A value a union is found at is one of its sides' (the left, if it has one).
theorem Map.getUnionElim ∀ [auto ord: Ord k] (a b: Map k v) (key: k) (value: v)
    (found: Map.get (Map.union a b) key = Some value):
    Map.get a key = Some value ∨ Map.get b key = Some value :=
  let either: Option.orElse (Map.get a key) (Map.get b key) = Some value :=
    rewrite Map.getUnion a key b at found then found
  match first: Map.get a key with
    | Some before => Inl either
    | None => Inr either

--| What `Map.fromListWith xs f` keeps at `key`: each value with the key in turn,
--| combined by `f new old` with what was found before.
@[tailrec]
def Map.lookupWithOnto [auto ord: Ord k] (f: v → v → v) (key: k): (found: Option v) → (entries: List (k, v)) → Option v
  | found, [] => found
  | found, [(kk, vv), ..rest] =>
    match Ord.compare key kk with
      | Equal => Map.lookupWithOnto f key (Some (Map.Tree.combine f vv found)) rest
      | _ => Map.lookupWithOnto f key found rest

--| What `Map.fromListWith xs f` holds at `key`: its values in `xs` combined by `f new old`, if there are any.
def Map.lookupWith [auto ord: Ord k] (f: v → v → v) (key: k) (xs: List (k, v)): Option v :=
  Map.lookupWithOnto f key None xs

theorem Map.getFoldInsertWith ∀ [auto ord: Ord k] (m: Map k v) (key: k) (xs: List (k, v)) (f: v → v → v):
    Map.get (List.foldLeft xs m (acc entry => Map.insertWith acc entry.fst entry.snd f)) key
      = Map.lookupWithOnto f key (Map.get m key) xs :=
  match xs with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      rewrite Map.getFoldInsertWith (Map.insertWith m kk vv f) key rest f then
        match e: Ord.compare key kk with
          | Less =>
            rewrite Map.getInsertWithOther m kk vv key
              (Map.Spec.notEqualOfCompare key kk (z => Ordering.lessNotEqual (Eq.trans e.flipped z)))
              f
          | Equal => rewrite ord.equal key kk e, Map.getInsertWith m kk vv f
          | Greater =>
            rewrite Map.getInsertWithOther m kk vv key
              (Map.Spec.notEqualOfCompare key kk (z => Ordering.greaterNotEqual (Eq.trans e.flipped z)))
              f

theorem Map.getFromListWith ∀ [auto ord: Ord k] (xs: List (k, v)) (key: k) (f: v → v → v):
    Map.get (Map.fromListWith xs f) key = Map.lookupWith f key xs :=
  Map.getFoldInsertWith Map.empty key xs f

--| `lookupWithOnto` over two lists in turn is the second run from the first's result.
theorem Map.lookupWithOntoAppend ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (found: Option v) (ys zs: List (k, v)):
    Map.lookupWithOnto f key found (ys ++ zs) = Map.lookupWithOnto f key (Map.lookupWithOnto f key found ys) zs :=
  match ys with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      match e: Ord.compare key kk with
        | Equal => Map.lookupWithOntoAppend f key (Some (Map.Tree.combine f vv found)) rest zs
        | Less | Greater => Map.lookupWithOntoAppend f key found rest zs

--| Combining a one-element group by `earlier.append later` (the way a multimap
--| appends to a group) with what is found has the found elements, then `x`.
theorem Map.orEmptyCombineAppend ∀ (x: a) (found: Option (NonEmptyList a)):
    NonEmptyList.orEmpty
      (Some (Map.Tree.combine (later earlier => earlier.append later) (NonEmptyList.singleton x) found))
      = NonEmptyList.orEmpty found ++ [x] :=
  match found with
    | None => byComputing
    | Some old => NonEmptyList.appendToList old [x]

--| `lookupWithOnto`, filing one element's singleton groups under its keys by
--| `earlier.append later`, adds the element once for each time `key` is
--| among them.
theorem Map.lookupWithOntoGroupOne ∀ [auto ord: Ord k] (key: k) (found: Option (NonEmptyList a)) (x: a) (ks: List k):
    Map.lookupWithOnto (later earlier => earlier.append later) key found (ks.map (kk => (kk, NonEmptyList.singleton x)))
      = List.nonEmpty (NonEmptyList.orEmpty found ++ [for kk in ks, if Map.Spec.sameKey key kk => x]) :=
  match ks with
    | [] => rewrite List.appendNil (NonEmptyList.orEmpty found), List.nonEmptyOrEmpty found
    | [kk, ..rest] =>
      match e: Ord.compare key kk with
        | Equal =>
          rewrite Map.lookupWithOntoGroupOne key
                (Some (Map.Tree.combine (later earlier => earlier.append later) [x] found))
                x
                rest,
              Map.orEmptyCombineAppend x found,
              List.appendAssoc (NonEmptyList.orEmpty found) [x] _
        | Less | Greater => Map.lookupWithOntoGroupOne key found x rest

--| `lookupWithOnto`, filing each element's singleton groups under all its
--| keys by `earlier.append later` (a multimap, as `groupByMulti` builds),
--| adds the elements with `key` among their keys, in list order. By induction
--| on the list: each element's pairs are a first run
--| ([`Map.lookupWithOntoAppend`]), and [`Map.lookupWithOntoGroupOne`] says what
--| it adds.
theorem Map.lookupWithOntoGroupAll ∀ [auto ord: Ord k] (key: k) (found: Option (NonEmptyList a))
    (xs: List a) (keys: a → List k):
    Map.lookupWithOnto
      (later earlier => earlier.append later)
      key
      found
      [for x in xs, kk in keys x => (kk, NonEmptyList.singleton x)]
      = List.nonEmpty (NonEmptyList.orEmpty found ++ [for x in xs, kk in keys x, if Map.Spec.sameKey key kk => x]) :=
  match xs with
    | [] => rewrite List.appendNil (NonEmptyList.orEmpty found), List.nonEmptyOrEmpty found
    | [x, ..rest] =>
      let firstThenRest: Map.lookupWithOnto
        (later earlier => earlier.append later)
        key
        found
        [for y in [x, ..rest], kk in keys y => (kk, [y])]
        = List.nonEmpty
          (NonEmptyList.orEmpty
            (List.nonEmpty (NonEmptyList.orEmpty found ++ [for kk in keys x, if Map.Spec.sameKey key kk => x]))
            ++ [for y in rest, kk in keys y, if Map.Spec.sameKey key kk => y]) :=
        rewrite Map.lookupWithOntoAppend _ key found ((keys x).map (kk => (kk, [x]))) _,
            Map.lookupWithOntoGroupAll key _ rest keys,
            Map.lookupWithOntoGroupOne key found x (keys x)
      rewrite firstThenRest,
          NonEmptyList.orEmptyNonEmpty _,
          List.appendAssoc (NonEmptyList.orEmpty found) [for kk in keys x, if Map.Spec.sameKey key kk => x] _

--| Weighing a map of counts: each count times `f` of its key, added up. Adding
--| `n` at `key` with `Nat.add` adds `n * f key`, whether the key is new or
--| already there.
theorem Map.specInsertWithWeight ∀ [auto ord: Ord k] (f: k → Nat) (key: k) (n: Nat) (entries: List (k, Nat)):
    List.sumBy (Map.Spec.insertWith Nat.add key n entries) (entry => entry.snd * f entry.fst)
      = n * f key + List.sumBy entries (entry => entry.snd * f entry.fst) :=
  match entries with
    | [] => arithmetic
    | [(kk, vv), ..rest] =>
      match e: Ord.compare key kk with
        | Less => arithmetic [List.sumByCons [(kk, vv), ..rest] (key, n) (entry => entry.snd * f entry.fst)]
        | Equal =>
          let same := ord.equal key kk e
          let spread: (n + vv) * f kk = n * f kk + vv * f kk := algebra
          rewrite same then
            arithmetic [
              List.sumByCons rest (kk, n + vv) (entry => entry.snd * f entry.fst),
              List.sumByCons rest (kk, vv) (entry => entry.snd * f entry.fst)
            ]
        | Greater =>
          arithmetic [
            List.sumByCons (Map.Spec.insertWith Nat.add key n rest) (kk, vv) (entry => entry.snd * f entry.fst),
            List.sumByCons rest (kk, vv) (entry => entry.snd * f entry.fst),
            Map.specInsertWithWeight f key n rest
          ]

--| The `insertWith` step: the weight of a map of counts, after adding `n` at
--| `key`, is `n * f key` more.
theorem Map.weightInsertWith ∀ [auto ord: Ord k] (m: Map k Nat) (key: k) (n: Nat) (f: k → Nat):
    List.sumBy (Map.toList (Map.insertWith m key n Nat.add)) (entry => entry.snd * f entry.fst)
      = n * f key + List.sumBy (Map.toList m) (entry => entry.snd * f entry.fst) :=
  rewrite Map.toListInsertWith m key n Nat.add then Map.specInsertWithWeight f key n (Map.toList m)

--| A total over a sorted list of entries after `key`'s value changes from
--| `old` to `new`: `f key old` out, `f key new` in (added to both sides,
--| so nothing is subtracted). Sortedness is what says `key` is nowhere
--| later in the list.
theorem Map.Spec.sumByInsertFound ∀ [auto ord: Ord k] (f: k → v → Nat) (key: k) (old new: v)
    (lo: Option k) (entries: List (k, v))
    (asc: Map.Spec.Ascending ord lo entries)
    (found: Map.Tree.lookupList key entries = Some old):
    List.sumBy (Map.Spec.insert key new entries) (entry => f entry.fst entry.snd) + f key old
      = List.sumBy entries (entry => f entry.fst entry.snd) + f key new :=
  match entries, asc, found with
    | [(kk, vv), ..rest], Both above later, found =>
      match e: Ord.compare key kk with
        | Less =>
          let gone := Map.Spec.lookupBelow key kk rest later (z => Ordering.lessNotGreater (Eq.trans e.flipped z))
          (Option.someNotNone old (Eq.trans found.flipped gone)).impossible
        | Equal =>
          rewrite ord.equal key kk e, <- Option.someInjective found then
            arithmetic [
              List.sumByCons rest (kk, new) (entry => f entry.fst entry.snd),
              List.sumByCons rest (kk, vv) (entry => f entry.fst entry.snd)
            ]
        | Greater =>
          arithmetic [
            List.sumByCons (Map.Spec.insert key new rest) (kk, vv) (entry => f entry.fst entry.snd),
            List.sumByCons rest (kk, vv) (entry => f entry.fst entry.snd),
            Map.Spec.sumByInsertFound f key old new (Some kk) rest later found
          ]

--| A total over a list of entries after a new key goes in: `f key value`
--| more.
theorem Map.Spec.sumByInsertNew ∀ [auto ord: Ord k] (f: k → v → Nat) (key: k) (value: v) (entries: List (k, v))
    (absent: Map.Tree.lookupList key entries = None):
    List.sumBy (Map.Spec.insert key value entries) (entry => f entry.fst entry.snd)
      = List.sumBy entries (entry => f entry.fst entry.snd) + f key value :=
  match entries, absent with
    | [], absent => arithmetic
    | [(kk, vv), ..rest], absent =>
      match e: Ord.compare key kk with
        | Less => arithmetic [List.sumByCons [(kk, vv), ..rest] (key, value) (entry => f entry.fst entry.snd)]
        | Greater =>
          arithmetic [
            List.sumByCons (Map.Spec.insert key value rest) (kk, vv) (entry => f entry.fst entry.snd),
            List.sumByCons rest (kk, vv) (entry => f entry.fst entry.snd),
            Map.Spec.sumByInsertNew f key value rest absent
          ]

--| A map's total after the value at `key` changes from `old` to `new`:
--| `f key old` out and `f key new` in, added to both sides so that nothing
--| is subtracted. For a ledger kept as a map: a balance replaced changes
--| the total by the difference.
theorem Map.sumByInsertFound ∀ [auto ord: Ord k] (m: Map k v) (key: k) (old new: v) (f: k → v → Nat)
    (found: m.get key = Some old):
    (m.insert key new).sumBy f + f key old = m.sumBy f + f key new :=
  rewrite Map.sumByToList (m.insert key new) f, Map.sumByToList m f, Map.toListInsert m key new then
    Map.Spec.sumByInsertFound f key old new None m.toList
      (Map.toListSorted m)
      (Eq.trans (Map.getToList m key).flipped found)

--| A map's total after a new key goes in: `f key value` more.
theorem Map.sumByInsertNew ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (f: k → v → Nat)
    (absent: m.get key = None):
    (m.insert key value).sumBy f = m.sumBy f + f key value :=
  rewrite Map.sumByToList (m.insert key value) f, Map.sumByToList m f, Map.toListInsert m key value then
    Map.Spec.sumByInsertNew f key value m.toList (Eq.trans (Map.getToList m key).flipped absent)

--| A map's total after `Map.adjust` changes the value at `key` from `old`
--| to `change old`: `f key old` out and `f key (change old)` in.
theorem Map.sumByAdjustFound ∀ [auto ord: Ord k] (m: Map k v) (key: k) (old: v) (change: v → v) (f: k → v → Nat)
    (found: m.get key = Some old):
    (m.adjust key change).sumBy f + f key old = m.sumBy f + f key (change old) :=
  let inList := Eq.trans (Map.getToList m key).flipped found
  let adjusted: Map.Spec.adjust change key m.toList = Map.Spec.insert key (change old) m.toList := rewrite inList
  rewrite Map.sumByToList (m.adjust key change) f, Map.sumByToList m f, Map.toListAdjust m key change, adjusted then
    Map.Spec.sumByInsertFound f key old (change old) None m.toList (Map.toListSorted m) inList

--| `Map.adjust` at a key the map doesn't have changes no total.
theorem Map.sumByAdjustAbsent ∀ [auto ord: Ord k] (m: Map k v) (key: k) (change: v → v) (f: k → v → Nat)
    (absent: m.get key = None):
    (m.adjust key change).sumBy f = m.sumBy f :=
  let inList := Eq.trans (Map.getToList m key).flipped absent
  let adjusted: Map.Spec.adjust change key m.toList = m.toList := rewrite inList
  rewrite Map.sumByToList (m.adjust key change) f, Map.sumByToList m f, Map.toListAdjust m key change, adjusted

--| `groupBy`: the elements whose key is `kk`, in list order, if there are any.
theorem Map.getGroupBy ∀ [auto ord: Ord k] (key: a → k) (kk: k) (xs: List a):
    Map.get (Map.groupBy xs key) kk = List.nonEmpty (List.filter xs (x => Map.Spec.sameKey kk (key x))) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.foldRightCons rest x Map.empty (x m =>
            Map.insertWith m (key x) (NonEmptyList.singleton x) NonEmptyList.append) then
        match e: Ord.compare kk (key x) with
          | Equal =>
            rewrite ord.equal kk (key x) e,
                Map.getInsertWith (Map.groupBy rest key) (key x) [x] NonEmptyList.append,
                Map.getGroupBy key (key x) rest then
              match c: List.filter rest (y => Map.Spec.sameKey (key x) (key y)) with
                | [] | [_, .._] => byComputing
          | Less =>
            rewrite Map.getInsertWithOther
                  (Map.groupBy rest key)
                  (key x)
                  [x]
                  kk
                  (Map.Spec.notEqualOfCompare kk (key x) (z => Ordering.lessNotEqual (Eq.trans e.flipped z)))
                  NonEmptyList.append then
              Map.getGroupBy key kk rest
          | Greater =>
            rewrite Map.getInsertWithOther
                  (Map.groupBy rest key)
                  (key x)
                  [x]
                  kk
                  (Map.Spec.notEqualOfCompare kk (key x) (z => Ordering.greaterNotEqual (Eq.trans e.flipped z)))
                  NonEmptyList.append then
              Map.getGroupBy key kk rest

--| `groupMap`: the values of the elements whose key is `kk`, in list order, if
--| there are any ([`Map.groupMap`], [`Map.groupBy`]).
theorem Map.getGroupMap ∀ [auto ord: Ord k] (key: a → k) (value: a → v) (kk: k) (xs: List a):
    Map.get (Map.groupMap xs key value) kk
      = List.nonEmpty (List.map (List.filter xs (x => Map.Spec.sameKey kk (key x))) value) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.foldRightCons rest x Map.empty (x m =>
            Map.insertWith m (key x) (NonEmptyList.singleton (value x)) NonEmptyList.append) then
        match e: Ord.compare kk (key x) with
          | Equal =>
            rewrite ord.equal kk (key x) e,
                Map.getInsertWith (Map.groupMap rest key value) (key x) [value x] NonEmptyList.append,
                Map.getGroupMap key value (key x) rest then
              match c: List.filter rest (y => Map.Spec.sameKey (key x) (key y)) with
                | [] | [_, .._] => byComputing
          | Less =>
            rewrite Map.getInsertWithOther
                  (Map.groupMap rest key value)
                  (key x)
                  [value x]
                  kk
                  (Map.Spec.notEqualOfCompare kk (key x) (z => Ordering.lessNotEqual (Eq.trans e.flipped z)))
                  NonEmptyList.append then
              Map.getGroupMap key value kk rest
          | Greater =>
            rewrite Map.getInsertWithOther
                  (Map.groupMap rest key value)
                  (key x)
                  [value x]
                  kk
                  (Map.Spec.notEqualOfCompare kk (key x) (z => Ordering.greaterNotEqual (Eq.trans e.flipped z)))
                  NonEmptyList.append then
              Map.getGroupMap key value kk rest

theorem Map.orElseNone ∀ (o: Option a): Option.orElse o None = o := match o with | None | Some _ => byComputing

--| `indexBy` from a starting map: what the map has, else the first element
--| whose key is `kk`.
theorem Map.getIndexByFrom ∀ [auto ord: Ord k] (key: a → k) (kk: k) (xs: List a) (m: Map k a):
    Map.get (List.foldLeft xs m (index element => Map.insertWith index (key element) element (newer older => older))) kk
      = Option.orElse (Map.get m kk) (List.find xs (x => Map.Spec.sameKey kk (key x))) :=
  match xs with
    | [] => Eq.flipped (Map.orElseNone (Map.get m kk))
    | [x, ..rest] =>
      match e: Ord.compare kk (key x) with
        | Equal =>
          rewrite ord.equal kk (key x) e then
            calc Map.get
              (List.foldLeft rest
                (Map.insertWith m (key x) x (newer older => older))
                (index element => Map.insertWith index (key element) element (newer older => older)))
              (key x)
              _ = Option.orElse
                  (Map.get (Map.insertWith m (key x) x (newer older => older)) (key x))
                  (List.find rest (y => Map.Spec.sameKey (key x) (key y))) :=
                Map.getIndexByFrom key (key x) rest (Map.insertWith m (key x) x (newer older => older))
              _ = Option.orElse
                  (Some (Map.Tree.combine (newer older => older) x (Map.get m (key x))))
                  (List.find rest (y => Map.Spec.sameKey (key x) (key y))) :=
                Eq.cong
                  (o => Option.orElse o (List.find rest (y => Map.Spec.sameKey (key x) (key y))))
                  (Map.getInsertWith m (key x) x (newer older => older))
              _ = Option.orElse (Map.get m (key x)) (Some x) := match c: Map.get m (key x) with
                | None | Some _ => byComputing
        | Less =>
          Eq.trans
            (Map.getIndexByFrom key kk rest (Map.insertWith m (key x) x (newer older => older)))
            (Eq.cong
              (o => Option.orElse o (List.find rest (y => Map.Spec.sameKey kk (key y))))
              (Map.getInsertWithOther m
                (key x)
                x
                kk
                (Map.Spec.notEqualOfCompare kk (key x) (z => Ordering.lessNotEqual (Eq.trans e.flipped z)))
                (newer older => older)))
        | Greater =>
          Eq.trans
            (Map.getIndexByFrom key kk rest (Map.insertWith m (key x) x (newer older => older)))
            (Eq.cong
              (o => Option.orElse o (List.find rest (y => Map.Spec.sameKey kk (key y))))
              (Map.getInsertWithOther m
                (key x)
                x
                kk
                (Map.Spec.notEqualOfCompare kk (key x) (z => Ordering.greaterNotEqual (Eq.trans e.flipped z)))
                (newer older => older)))

--| `indexBy`: the first element whose key is `kk`.
theorem Map.getIndexBy ∀ [auto ord: Ord k] (key: a → k) (kk: k) (xs: List a):
    Map.get (Map.indexBy xs key) kk = List.find xs (x => Map.Spec.sameKey kk (key x)) :=
  Map.getIndexByFrom key kk xs Map.empty

--| What `indexBy` has under a key is the first element with that key, found with `==`, as a program finding by key writes it.
theorem Map.getIndexByEq ∀ [auto ord: Ord k] (xs: List a) (kk: k) (key: a → k):
    Map.get (Map.indexBy xs key) kk = List.find xs (x => key x == kk) :=
  Eq.trans
    (Map.getIndexBy key kk xs)
    (List.findCong xs (x => Map.Spec.sameKey kk (key x)) (x => key x == kk) (x => Map.Spec.sameKeyDecide kk (key x)))

--| What `indexBy` has under `kk` has key `kk`.
theorem Map.indexByKey ∀ [auto ord: Ord k] (xs: List a) (kk: k) (key: a → k) (y: a)
    (h: Map.get (Map.indexBy xs key) kk = Some y):
    key y = kk :=
  match List.findSome xs (x => Map.Spec.sameKey kk (key x)) y (Eq.trans (Map.getIndexBy key kk xs).flipped h) with
    | Both py m => Eq.flipped (Map.Spec.sameKeySound kk (key y) py)

--| What `indexBy` has under a text key is the first element with that key by `Text`'s own `==`.
theorem Map.getIndexByText ∀ (xs: List a) (kk: Text) (key: a → Text):
    Map.get (Map.indexBy xs key) kk = List.find xs (x => key x == kk) :=
  Map.getIndexByEq xs kk key

--| With distinct keys, `indexBy` has each element under its own key.
theorem Map.getIndexByMem ∀ [auto ord: Ord k] (xs: List a) (key: a → k)
    (d: List.Distinct (List.map xs key)) (x: a)
    (m: x ∈ xs):
    Map.get (Map.indexBy xs key) (key x) = Some x :=
  Eq.trans (Map.getIndexByEq xs (key x) key) (List.findKeyDistinct key xs d x m)

--| `indexBy` has a key exactly when some element has it: its keys are the
--| elements' keys.
theorem Map.containsIndexBy ∀ [auto ord: Ord k] (xs: List a) (key: a → k) (kk: k):
    Map.contains (Map.indexBy xs key) kk = List.any xs (x => key x == kk) :=
  rewrite Map.getIndexByEq xs kk key, List.anyFind (x => key x == kk) xs then
    match c: List.find xs (x => key x == kk) with | Some _ | None => byComputing

theorem Map.memKeysIndexBy ∀ [auto ord: Ord k] (xs: List a) (key: a → k) (kk: k):
    kk ∈ Map.keys (Map.indexBy xs key) ↔ kk ∈ List.map xs key :=
  {
    forward = inKeys =>
      let found: xs.any (x => key x == kk) :=
        Eq.trans (Map.containsIndexBy xs key kk).flipped ((Map.memKeys (Map.indexBy xs key) kk).forward inKeys)
      let Witness x (Both inXs e) := found
      rewrite <- e.read then List.memMapIntro xs x inXs key,
    backward = inMap =>
      (Map.memKeys (Map.indexBy xs key) kk).backward
        (Eq.trans
          (Map.containsIndexBy xs key kk)
          (List.anyElim
            (x => key x = kk)
            (List.any xs (x => key x == kk) = True)
            xs
            (List.memMapAny xs key kk inMap)
            (x inXs e => Witness x (Both inXs (rewrite e then DecEq.refl kk)))))
  }

theorem Map.getIndexByMemExample: Map.get (Map.indexBy ["ab", "c"] Text.length) 2 = Some "ab" := byComputing

--| Whatever the keys, what `indexBy` has under `kk` is an element of the
--| list with key `kk`.
theorem Map.memOfGetIndexBy ∀ [auto ord: Ord k] (xs: List a) (key: a → k) (kk: k) (y: a)
    (h: Map.get (Map.indexBy xs key) kk = Some y):
    y ∈ xs ∧ key y = kk :=
  match List.findSome xs (x => Map.Spec.sameKey kk (key x)) y (Eq.trans (Map.getIndexBy key kk xs).flipped h) with
    | Both py m => Both m (Eq.flipped (Map.Spec.sameKeySound kk (key y) py))

--| `indexBy` has every element's key, with an element that has that key under it.
--| That is the first such element ([`Map.getIndexByEq`]), and with distinct
--| keys the element itself ([`Map.getIndexByMem`]).
theorem Map.getIndexByOfMem ∀ [auto ord: Ord k] (xs: List a) (key: a → k) (x: a)
    (m: x ∈ xs):
    ∃ (y: a) => Map.get (Map.indexBy xs key) (key x) = Some y ∧ y ∈ xs ∧ key y = key x :=
  match c: Map.get (Map.indexBy xs key) (key x) with
    | Some y => Witness y (Both byComputing (Map.memOfGetIndexBy xs key (key x) y c))
    | None =>
      Void.impossible
        (List.findKeySome xs key
          (key x)
          (List.memMapIntro xs x m key)
          (Eq.trans (Eq.flipped (Map.getIndexByEq xs (key x) key)) c))

--| Indexing words by length, any word's length finds a word of that length.
theorem Map.getIndexByOfMemExample ∀ (words: List Text) (word: Text)
    (m: word ∈ words):
    ∃ (y: Text) => Map.get (Map.indexBy words Text.length) (Text.length word) = Some y
      ∧ y ∈ words
      ∧ Text.length y = Text.length word :=
  Map.getIndexByOfMem words Text.length word m

theorem Map.getMapWithKey ∀ [auto ord: Ord k] (m: Map k v) (key: k) (f: k → v → w):
    Map.get (Map.mapWithKey m f) key = Option.map (Map.get m key) (f key) :=
  Map.indRaw
    [p := m' => Map.get (Map.mapWithKey m' f) key = Option.map (Map.get m' key) (f key)]
    (r => Map.Raw.getMapWithKey r key f)
    m

--| `filterMap`: `f` of the value at `key`, if there is one.
theorem Map.getFilterMap ∀ [auto ord: Ord k] (m: Map k v) (key: k) (f: k → v → Option w):
    Map.get (Map.filterMap m f) key = Option.flatMap (Map.get m key) (f key) :=
  Map.indRaw
    [p := m' => Map.get (Map.filterMap m' f) key = Option.flatMap (Map.get m' key) (f key)]
    (r => Map.Raw.getMapMaybe r key f)
    m

theorem Map.getIntersectWith ∀ [auto ord: Ord k] (a: Map k v) (key: k) (b: Map k w) (f: v → w → x):
    Map.get (Map.intersectWith a b f) key
      = Option.flatMap (Map.get a key) (value => Option.map (Map.get b key) (f value)) :=
  Map.indRaw
    [p := a' =>
      Map.get (Map.intersectWith a' b f) key
        = Option.flatMap (Map.get a' key) (value => Option.map (Map.get b key) (f value))]
    (ra =>
      Map.indRaw
        [p := b' =>
          Map.get (Map.intersectWith (Map.ofRaw ra) b' f) key
            = Option.flatMap (Map.get (Map.ofRaw ra) key) (value => Option.map (Map.get b' key) (f value))]
        (rb => Map.Raw.getIntersectWith ra key rb f)
        b)
    a

theorem Map.getDifference ∀ [auto ord: Ord k] (a: Map k v) (key: k) (b: Map k w):
    Map.get (Map.difference a b) key = Option.filter (Map.get a key) (value => key ∉ b) :=
  Map.indRaw
    [p := a' => Map.get (Map.difference a' b) key = Option.filter (Map.get a' key) (value => key ∉ b)]
    (ra =>
      Map.indRaw
        [p := b' =>
          Map.get (Map.difference (Map.ofRaw ra) b') key
            = Option.filter (Map.get (Map.ofRaw ra) key) (value => key ∉ b')]
        (rb => Map.Raw.getDifference ra key rb)
        b)
    a

--| `range`: the value at `key` if `lo <= key < hi`.
theorem Map.getRange ∀ [auto ord: Ord k] (m: Map k v) (lo hi key: k):
    Map.get (Map.range m lo hi) key
      = (if ¬(Map.Spec.isLess key lo) ∧ Map.Spec.isLess key hi then Map.get m key else None) :=
  rewrite Map.getFilter m key (key2 value => ¬(Map.Spec.isLess key2 lo) ∧ Map.Spec.isLess key2 hi) then
    match c: ¬(Map.Spec.isLess key lo) ∧ Map.Spec.isLess key hi with
      | True | False =>
        match d: Map.get m key with
          | None | Some _ => byComputing

--| `mapKeys`: the last entry, in key order, whose new key is `key`.
theorem Map.getMapKeys ∀ [auto ord: Ord j] (f: k → j) (key: j)
    (m: Map k v [ord := o]):
    Map.get (Map.mapKeys m f) key = Map.lookupLast key (List.map (Map.toList m) (e => (f e.fst, e.snd))) :=
  Map.getFromList key (List.map (Map.toList m) (e => (f e.fst, e.snd)))

-- Equations between maps

--| Inserting two different keys in either order gives the same map.
theorem Map.insertComm ∀ [auto ord: Ord k] (a: k) (x: v) (b: k) (y: v)
    (ne: a ≠ b) (m: Map k v):
    (m |> Map.insert a x |> Map.insert b y) = (m |> Map.insert b y |> Map.insert a x) :=
  Map.ext ((m.insert a x).insert b y) ((m.insert b y).insert a x) (key =>
    if hb: key = b then
      rewrite hb then
        Eq.trans
          (Map.getInsert (m.insert a x) b y)
          (Eq.flipped (Eq.trans (Map.getInsertOther (m.insert b y) a x b (e => ne e.flipped)) (Map.getInsert m b y)))
    else if ha: key = a then
      rewrite ha then
        calc ((m.insert a x).insert b y).get a
          _ = (m.insert a x).get a := Map.getInsertOther (m.insert a x) b y a ne
          _ = Some x := Map.getInsert m a x
          _ = ((m.insert b y).insert a x).get a := Eq.flipped (Map.getInsert (m.insert b y) a x)
    else
      calc ((m.insert a x).insert b y).get key
        _ = (m.insert a x).get key := Map.getInsertOther (m.insert a x) b y key hb
        _ = m.get key := Map.getInsertOther m a x key ha
        _ = ((m.insert b y).insert a x).get key :=
          Eq.flipped (Eq.trans (Map.getInsertOther (m.insert b y) a x key ha) (Map.getInsertOther m b y key hb)))

--| Inserting the value a key already has changes nothing.
theorem Map.insertGet ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v)
    (h: Map.get m key = Some value):
    Map.insert m key value = m :=
  Map.ext (m.insert key value) m (other =>
    if e: other = key then rewrite e then Eq.trans (Map.getInsert m key value) h.flipped
    else Map.getInsertOther m key value other e)

--| Inserting at a key twice keeps the second value.
theorem Map.insertInsert ∀ [auto ord: Ord k] (m: Map k v) (key: k) (x y: v):
    (m |> Map.insert key x |> Map.insert key y) = Map.insert m key y :=
  Map.ext ((m.insert key x).insert key y) (m.insert key y) (other =>
    if e: other = key then
      rewrite e then Eq.trans (Map.getInsert (m.insert key x) key y) (Map.getInsert m key y).flipped
    else
      calc ((m.insert key x).insert key y).get other
        _ = (m.insert key x).get other := Map.getInsertOther (m.insert key x) key y other e
        _ = m.get other := Map.getInsertOther m key x other e
        _ = (m.insert key y).get other := Eq.flipped (Map.getInsertOther m key y other e))

--| Removing a key just inserted removes it from the map before.
theorem Map.removeInsert ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v):
    (m |> Map.insert key value |> Map.remove key) = Map.remove m key :=
  Map.ext ((m.insert key value).remove key) (m.remove key) (other =>
    if e: other = key then
      rewrite e then Eq.trans (Map.getRemove (m.insert key value) key) (Map.getRemove m key).flipped
    else
      calc ((m.insert key value).remove key).get other
        _ = (m.insert key value).get other := Map.getRemoveOther (m.insert key value) key other e
        _ = m.get other := Map.getInsertOther m key value other e
        _ = (m.remove key).get other := (Map.getRemoveOther m key other e).flipped)

-- Induction over maps

--| [`Map.induction`] on the map whose entries are `xs`: take the first entry
--| off, and the rest is the smaller map it was inserted into.
theorem Map.inductionToList ∀ [auto ord: Ord k] [p: Map k v → Prop] (base: p Map.empty)
    (step: ∀ (key: k) (value: v) (m: Map k v) => p m → Map.get m key = None → p (Map.insert m key value))
    (xs: List (k, v)) (m: Map k v)
    (h: Map.toList m = xs):
    p m :=
  match xs with
    | [] => rewrite Map.toListInjective m Map.empty h then base
    | [(kk, vv), ..rest] =>
      let found: Map.get m kk = Some vv := calc Map.get m kk
        _ = Map.Tree.lookupList kk (Map.toList m) := Map.getToList m kk
        _ = Map.Tree.lookupList kk [(kk, vv), ..rest] := Eq.cong (Map.Tree.lookupList kk) h
        _ = Some vv := Map.Spec.lookupHead kk vv rest
      let back: Map.insert (Map.remove m kk) kk vv = m := Map.ext ((m.remove kk).insert kk vv) m (other =>
        if e: other = kk then rewrite e then Eq.trans (Map.getInsert (m.remove kk) kk vv) found.flipped
        else Eq.trans (Map.getInsertOther (m.remove kk) kk vv other e) (Map.getRemoveOther m kk other e))
      let smaller: Map.toList (Map.remove m kk) = rest := calc Map.toList (Map.remove m kk)
        _ = Map.Spec.remove kk (Map.toList m) := Map.toListRemove m kk
        _ = Map.Spec.remove kk [(kk, vv), ..rest] := Eq.cong (Map.Spec.remove kk) h
        _ = rest := Map.Spec.removeEqual kk kk vv rest (Ord.compareSelf kk)
      rewrite Eq.flipped back then
        step kk vv
          (Map.remove m kk)
          (Map.inductionToList [p := p] base step rest (Map.remove m kk) smaller)
          (Map.getRemove m kk)

--| To prove something of every map, prove it of the empty map, and of a map
--| with a new key inserted, given it of the map before.
theorem Map.induction ∀ [auto ord: Ord k] [p: Map k v → Prop] (base: p Map.empty)
    (step: ∀ (key: k) (value: v) (m: Map k v) => p m → Map.get m key = None → p (Map.insert m key value)) (m: Map k v):
    p m :=
  Map.inductionToList [p := p] base step (Map.toList m) m byComputing

--| A small map for the tests below: 1, 2 and 3 to "a", "b" and "c".
def Map.example: Map Nat Text := Map.fromList [(3, "c"), (1, "a"), (2, "b")]

test "map: toList is in key order" := Map.toList Map.example == [(1, "a"), (2, "b"), (3, "c")]
test "map: get" := Map.get Map.example 2 == Some "b" ∧ Map.get Map.example 4 == None
test "map: getOr" := Map.getOr Map.example 4 "?" == "?"
test "map: contains" := Map.contains Map.example 1 ∧ ¬(Map.contains Map.example 0)
test "map: insert replaces" := Map.toList (Map.insert Map.example 2 "B") == [(1, "a"), (2, "B"), (3, "c")]
test "map: insertWith counts" :=
  Map.toList (List.foldLeft ['b', 'a', 'b'] Map.empty (m c => Map.insertWith m c 1 Nat.add)) == [('a', 1), ('b', 2)]
test "map: remove" :=
  Map.toList (Map.remove Map.example 2) == [(1, "a"), (3, "c")] ∧ Map.size (Map.remove Map.example 9) == 3
test "map: alter" :=
  Map.toList (Map.alter (Map.alter Map.example 4 (old => Some "d")) 1 (old => None)) == [(2, "b"), (3, "c"), (4, "d")]
test "map: adjust" := Map.get (Map.adjust Map.example 3 (t => Text.append t "!")) 3 == Some "c!"
test "map: size" := Map.size Map.example == 3 ∧ Map.isEmpty (Map.empty: Map Nat Nat)
test "map: size after insert and remove" :=
  Map.size (Map.insert Map.example 2 "B") == 3
    ∧ Map.size (Map.insert Map.example 4 "d") == 4
    ∧ Map.size (Map.remove Map.example 2) == 2
    ∧ Map.size (Map.remove Map.example 4) == 3
    ∧ Map.size (Map.remove (Map.empty: Map Nat Nat) 1) == 0
test "map: toList holds what get finds" :=
  List.all (Map.toList Map.example) (e => Map.get Map.example e.fst == Some e.snd)
test "map: keys and values" := Map.keys Map.example == [1, 2, 3] ∧ Map.values Map.example == ["a", "b", "c"]
test "map: fromList, later wins" := Map.toList (Map.fromList [(1, 1), (1, 2)]) == [(1, 2)]
test "map: List.toMap" := [(3, "c"), (1, "a"), (2, "b"), (1, "z")].toMap == Map.fromList [(1, "z"), (2, "b"), (3, "c")]
test "map: toMap of keys sorted, reversed, shuffled and repeated" :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 33].all (n =>
    let sorted := [for i in 0 ..< n => (i, i * 2)]
    let shuffled := [for i in 0 ..< n => (i * 13 % n, i * 13 % n * 2)]
    let repeated := [for i in 0 ..< n, j in 0 ..< 2 => (i, i * 2 + j)]
    sorted.toMap.toList == sorted
      && sorted.reverse.toMap.toList == sorted
      && shuffled.toMap.toList == sorted
      && repeated.toMap.toList == [for i in 0 ..< n => (i, i * 2 + 1)])
test "map: foldLeft" := Map.foldLeft Map.example 0 (acc key t => acc + key) == 6
test "map: sumBy" :=
  Map.sumBy Map.example (key text => key * text.length) == 6
    ∧ Map.sumBy (Map.empty: Map Nat Nat) (key value => key + value) == 0
    ∧ Map.sumBy (Map.fromList [(1, 10), (2, 20), (1, 5)]) (key value => key + value) == 28
test "map: flatMapToList" :=
  Map.flatMapToList Map.example (key text => if key == 2 then [] else [text, text]) == ["a", "a", "c", "c"]
test "map: flatMapToList empty" := Map.flatMapToList (Map.empty: Map Nat Text) (key text => [text]) == []
test "map: map" := Map.values (Map.map Map.example Text.length) == [1, 1, 1]
test "map: get after map" :=
  Map.get (Map.map Map.example Text.length) 2 == Some 1 ∧ Map.get (Map.map Map.example Text.length) 4 == None
test "map: filter" := Map.keys (Map.filter Map.example (key t => Nat.leq 2 key)) == [2, 3]
test "map: union" := Map.toList (Map.union (Map.singleton 1 "x") Map.example) == [(1, "x"), (2, "b"), (3, "c")]
test "map: show" := "${Map.example}" == "Map.fromList [(1, \"a\"), (2, \"b\"), (3, \"c\")]"
test "map: equal in any order" :=
  Map.example == Map.fromList [(1, "a"), (2, "b"), (3, "c")] ∧ Map.example ≠ Map.insert Map.example 2 "B"
test "map: ordered by entries" :=
  Map.insert Map.example 2 "B" < Map.example ≤ Map.fromList [(2, "b"), (1, "a"), (3, "c")]

--| A larger map for the tests below: 1, 2, 3, 5 and 7 to their letters.
def Map.example2: Map Nat Text := Map.fromList [(3, "c"), (1, "a"), (2, "b"), (7, "g"), (5, "e")]

test "map: fromListWith combines in list order" :=
  Map.toList (Map.fromListWith [(1, "a"), (2, "b"), (1, "c")] (new old => Text.append old new)) == [(1, "ac"), (2, "b")]
test "map: groupBy keeps list order" :=
  Map.toList (Map.groupBy [1, 2, 3, 4, 5, 6] (n => n % 3)) |> .map (entry => (entry.fst, entry.snd.toList))
    == [(0, [3, 6]), (1, [1, 4]), (2, [2, 5])]
test "map: List.groupBy" :=
  Map.toList ([1, 2, 3, 4, 5, 6].groupBy (n => n % 3)) |> .map (entry => (entry.fst, entry.snd.toList))
    == [(0, [3, 6]), (1, [1, 4]), (2, [2, 5])]
test "map: groupMap keeps list order" :=
  Map.toList (Map.groupMap [(1, "a"), (2, "b"), (1, "c"), (3, "d")] Pair.fst Pair.snd)
    |> .map (entry => (entry.fst, entry.snd.toList))
    == [(1, ["a", "c"]), (2, ["b"]), (3, ["d"])]
test "map: List.groupMap" :=
  Map.toList ([(1, "a"), (2, "b"), (1, "c")].groupMap Pair.fst Pair.snd)
    |> .map (entry => (entry.fst, entry.snd.toList))
    == [(1, ["a", "c"]), (2, ["b"])]
test "map: invert groups the keys of each value" :=
  Map.toList (Map.invert (Map.fromList [(1, "a"), (2, "b"), (3, "a")])) |> .map (entry => (entry.fst, entry.snd.toList))
    == [("a", [1, 3]), ("b", [2])]
test "map: invert of the empty map" := Map.isEmpty (Map.invert (Map.empty: Map Nat Text))
test "map: groupMap empty" := Map.isEmpty (Map.groupMap ([]: List (Nat, Text)) Pair.fst Pair.snd)
test "map: indexBy keeps the first" :=
  Map.toList (Map.indexBy ["ab", "c", "de", "f"] Text.length) == [(1, "c"), (2, "ab")]
test "map: indexBy empty" := Map.toList (Map.indexBy [] Text.length) == []
test "map: find" :=
  Map.find Map.example2 (key t => key > 2) == Some (3, "c") ∧ Map.find Map.example2 (key t => key > 7) == None
test "map: findKey, findValue and findMap" :=
  Map.findKey Map.example2 (key t => key > 2) == Some 3
    ∧ Map.findValue Map.example2 (key t => key > 2) == Some "c"
    ∧ Map.findKey Map.example2 (key t => key > 7) == None
    ∧ Map.findValue Map.example2 (key t => key > 7) == None
    ∧ Map.findMap Map.example2 (key t => if key > 2 then Some (key + 1) else None) == Some 4
test "map: find and findMap on empty and one-entry maps" :=
  Map.find (Map.empty: Map Nat Nat) (key v => True) == None
    ∧ Map.findMap (Map.empty: Map Nat Nat) (key v => Some key) == None
    ∧ Map.find (Map.fromList [(1, 2)]) (key v => v == 2) == Some (1, 2)
    ∧ Map.findMap (Map.fromList [(1, 2)]) (key v => if v > 2 then Some v else None) == None
test "map: find at the first, last and no key of a larger map" :=
  let m := Map.fromList (List.range 0 50 |> .map (n => (n, n % 10)))
  Map.find m (key v => True) == Some (0, 0)
    ∧ Map.find m (key v => key == 49) == Some (49, 9)
    ∧ Map.find m (key v => key == 50) == None
    ∧ Map.findMap m (key v => if key == 49 then Some v else None) == Some 9
    ∧ Map.findMap m (key v => if key == 50 then Some v else None) == None
test "map: find and findMap take the first in key order of several matches" :=
  let m := Map.fromList (List.range 0 50 |> .map (n => (n, n % 10)))
  Map.find m (key v => v == 7) == Some (7, 7) ∧ Map.findMap m (key v => if v == 7 then Some key else None) == Some 7
test "map: find stops calling at the first match" :=
  Fail.toResult (() =>
    Map.find Map.example (key t =>
      if key == 2 then True
      else if key > 2 then Fail.fail "${key}"
      else False))
    == Ok (Some (2, "b"))
test "map: maxBy" :=
  Map.maxBy (Map.fromList [(1, "a"), (2, "bb"), (3, "c")]) (key value => Text.length value) == Some (2, "bb")
test "map: maxBy empty" := Map.maxBy (Map.empty: Map Nat Nat) (key value => value) == None
test "map: maxBy tie takes the smallest key" :=
  Map.maxBy (Map.fromList [(1, 10), (2, 30), (3, 30), (4, 20)]) (key value => value) == Some (2, 30)
test "map: minBy" :=
  Map.minBy (Map.fromList [(1, "aa"), (2, "b"), (3, "cc")]) (key value => Text.length value) == Some (2, "b")
test "map: minBy empty" := Map.minBy (Map.empty: Map Nat Nat) (key value => value) == None
test "map: minBy tie takes the smallest key" :=
  Map.minBy (Map.fromList [(1, 10), (2, 30), (3, 10), (4, 20)]) (key value => value) == Some (1, 10)
test "map: maxKeysBy" :=
  Map.maxKeysBy (Map.fromList [(1, 10), (2, 30), (3, 20), (4, 30)]) (key value => value) == [2, 4]
test "map: maxKeysBy a single winner" :=
  Map.maxKeysBy (Map.fromList [(1, 10), (2, 30), (3, 20)]) (key value => value) == [2]
test "map: maxKeysBy on the key" := Map.maxKeysBy (Map.fromList [(1, 5), (2, 5)]) (key value => key + value) == [2]
test "map: maxKeysBy empty" := Map.maxKeysBy (Map.empty: Map Nat Nat) (key value => value) == []
test "map: minKeysBy" :=
  Map.minKeysBy (Map.fromList [(1, 10), (2, 30), (3, 10), (4, 20)]) (key value => value) == [1, 3]
test "map: minKeysBy a single winner" :=
  Map.minKeysBy (Map.fromList [(1, 10), (2, 30), (3, 20)]) (key value => value) == [1]
test "map: minKeysBy empty" := Map.minKeysBy (Map.empty: Map Nat Nat) (key value => value) == []
test "map: maxKeysBy text keys" :=
  Map.maxKeysBy (Map.fromList [("a", 3), ("b", 1), ("c", 3)]) (key value => value) == ["a", "c"]
test "map: maxKeyBy" := Map.maxKeyBy (Map.fromList [(1, 10), (2, 30), (3, 20)]) (key value => value) == Some 2
test "map: maxKeyBy empty" := Map.maxKeyBy (Map.empty: Map Nat Nat) (key value => value) == None
test "map: maxKeyBy tie takes the smallest key" :=
  Map.maxKeyBy (Map.fromList [(1, 10), (2, 30), (3, 30)]) (key value => value) == Some 2
test "map: minKeyBy" := Map.minKeyBy (Map.fromList [(1, 10), (2, 30), (3, 5)]) (key value => value) == Some 3
test "map: minKeyBy empty" := Map.minKeyBy (Map.empty: Map Nat Nat) (key value => value) == None
test "map: minKeyBy tie takes the smallest key" :=
  Map.minKeyBy (Map.fromList [(1, 10), (2, 5), (3, 5)]) (key value => value) == Some 2
test "map: min and max" :=
  Map.min Map.example2 == Some (1, "a")
    ∧ Map.max Map.example2 == Some (7, "g")
    ∧ Map.min (Map.empty: Map Nat Nat) == None
test "map: popMin" :=
  Map.popMin Map.example2 == Some ((1, "a"), Map.remove Map.example2 1) ∧ Map.popMin (Map.empty: Map Nat Nat) == None
test "map: below" :=
  Map.below Map.example2 5 == Some (3, "c")
    ∧ Map.below Map.example2 6 == Some (5, "e")
    ∧ Map.below Map.example2 1 == None
    ∧ Map.below Map.example2 100 == Some (7, "g")
test "map: above" :=
  Map.above Map.example2 5 == Some (7, "g")
    ∧ Map.above Map.example2 0 == Some (1, "a")
    ∧ Map.above Map.example2 7 == None
    ∧ Map.above Map.example2 4 == Some (5, "e")
test "map: unionWith" :=
  Map.toList (Map.unionWith (Map.fromList [(1, 10), (2, 20)]) (Map.fromList [(2, 1), (3, 1)]) Nat.add)
    == [(1, 10), (2, 21), (3, 1)]
test "map: intersectWith" :=
  Map.toList (Map.intersectWith Map.example2 (Map.fromList [(2, 20), (4, 40), (5, 50)]) (t n => n))
    == [(2, 20), (5, 50)]
test "map: difference" := Map.keys (Map.difference Map.example2 (Map.fromList [(2, ()), (5, ())])) == [1, 3, 7]
test "map: combining with an empty map" :=
  Map.toList (Map.union Map.empty Map.example2) == Map.toList Map.example2
    ∧ Map.toList (Map.union Map.example2 Map.empty) == Map.toList Map.example2
    ∧ Map.isEmpty (Map.intersectWith Map.example2 (Map.empty: Map Nat Text) (t u => t))
    ∧ Map.isEmpty (Map.intersectWith (Map.empty: Map Nat Text) Map.example2 (t u => t))
    ∧ Map.toList (Map.difference Map.example2 (Map.empty: Map Nat Text)) == Map.toList Map.example2
    ∧ Map.isEmpty (Map.difference (Map.empty: Map Nat Text) Map.example2)
test "map: combining disjoint maps" :=
  Map.toList (Map.union Map.example (Map.fromList [(0, "z"), (9, "y")]))
    == [(0, "z"), (1, "a"), (2, "b"), (3, "c"), (9, "y")]
    ∧ Map.isEmpty (Map.intersectWith Map.example (Map.fromList [(0, "z"), (9, "y")]) (t u => t))
    ∧ Map.toList (Map.difference Map.example (Map.fromList [(0, "z"), (9, "y")])) == Map.toList Map.example
test "map: combining a map with itself" :=
  Map.toList (Map.unionWith Map.example Map.example Text.append) == [(1, "aa"), (2, "bb"), (3, "cc")]
    ∧ Map.toList (Map.intersectWith Map.example Map.example Text.append) == [(1, "aa"), (2, "bb"), (3, "cc")]
    ∧ Map.isEmpty (Map.difference Map.example Map.example)
test "map: union keeps the first map's value where keys overlap" :=
  Map.toList (Map.union (Map.fromList [(2, "x"), (4, "y")]) Map.example) == [(1, "a"), (2, "x"), (3, "c"), (4, "y")]
    ∧ Map.toList (Map.union Map.example (Map.fromList [(2, "x"), (4, "y")])) == [(1, "a"), (2, "b"), (3, "c"), (4, "y")]
test "map: unionWith passes the first map's value first" :=
  Map.toList (Map.unionWith (Map.fromList [(1, 10), (2, 20)]) (Map.fromList [(2, 1), (3, 1)]) Nat.sub)
    == [(1, 10), (2, 19), (3, 1)]
    ∧ Map.toList (Map.unionWith (Map.fromList [(2, "x")]) Map.example2 Text.append)
      == [(1, "a"), (2, "xb"), (3, "c"), (5, "e"), (7, "g")]
    ∧ Map.toList (Map.unionWith Map.example2 (Map.fromList [(2, "x")]) Text.append)
      == [(1, "a"), (2, "bx"), (3, "c"), (5, "e"), (7, "g")]
test "map: intersectWith passes the first map's value first" :=
  Map.toList (Map.intersectWith (Map.fromList [(1, 10), (2, 20)]) (Map.fromList [(2, 1), (3, 1)]) Nat.sub) == [(2, 19)]
test "map: mapWithKey" :=
  Map.toList (Map.mapWithKey Map.example2 (key t => Text.append t (Nat.toText key)))
    == [(1, "a1"), (2, "b2"), (3, "c3"), (5, "e5"), (7, "g7")]
test "map: filterMap" :=
  Map.toList (Map.filterMap Map.example2 (key t => if key > 2 then Some key else None)) == [(3, 3), (5, 5), (7, 7)]
test "map: partition" :=
  Map.keys (Map.partition Map.example2 (key t => key > 2)).fst == [3, 5, 7]
    ∧ Map.keys (Map.partition Map.example2 (key t => key > 2)).snd == [1, 2]
test "map: mapKeys, later wins" :=
  Map.toList (Map.mapKeys Map.example2 (key => key / 2)) == [(0, "a"), (1, "c"), (2, "e"), (3, "g")]
test "map: foldRight" := Map.foldRight Map.example2 "" (key t acc => Text.append t acc) == "abceg"
test "map: any, all, count" :=
  Map.any Map.example2 (key t => key == 5)
    ∧ ¬(Map.all Map.example2 (key t => key < 7))
    ∧ Map.count Map.example2 (key t => key > 2) == 3
test "map: range" := Map.keys (Map.range Map.example2 2 6) == [2, 3, 5] ∧ Map.keys (Map.range Map.example2 6 2) == []

--| Each element of a list by its position, counting from 0, for lookup in
--| O(log n): `Map.byPosition ["a", "b"]` maps 0 to "a" and 1 to "b".
def Map.byPosition (xs: List a): Map Nat a := xs.withIndex |> .toMap

test "map: byPosition" :=
  Map.toList (Map.byPosition ["a", "b"]) == [(0, "a"), (1, "b")] ∧ Map.get (Map.byPosition ["a", "b"]) 2 == None

--| What `invert` finds for `value` is the keys of the entries with that value.
theorem Map.orEmptyGetInvert ∀ [auto ord: Ord k] [auto vOrd: Ord v] (m: Map k v) (value: v):
    NonEmptyList.orEmpty (Map.get (Map.invert m) value)
      = List.map (List.filter (Map.toList m) (e => Map.Spec.sameKey value e.snd)) Pair.fst :=
  Eq.trans
    (Eq.cong NonEmptyList.orEmpty (Map.getGroupMap Pair.snd Pair.fst value (Map.toList m)))
    (NonEmptyList.orEmptyNonEmpty (List.map (List.filter (Map.toList m) (e => Map.Spec.sameKey value e.snd)) Pair.fst))

--| A key is in the group of `value` exactly when the map sends it to `value`.
theorem Map.memInvert ∀ [auto ord: Ord k] [auto vOrd: Ord v] (m: Map k v) (key: k) (value: v):
    key ∈ NonEmptyList.orEmpty (Map.get (Map.invert m) value) ↔ Map.get m key = Some value :=
  rewrite Map.orEmptyGetInvert m value then
    {
      forward = member =>
        let ((found, other), kept, same) :=
          List.memMapElim Pair.fst key (List.filter (Map.toList m) (e => Map.Spec.sameKey value e.snd)) member
        let Both inList passes := List.memFilterElim (Map.toList m) (e => Map.Spec.sameKey value e.snd) kept
        let sameKey: found = key := same
        let sameValue: value = other := Map.Spec.sameKeySound value other passes
        rewrite <- sameKey, sameValue then (Map.memToList m found other).forward inList,
      backward = found =>
        List.memMapIntro
          (List.filter (Map.toList m) (e => Map.Spec.sameKey value e.snd))
          (key, value)
          (List.memFilterIntro
            (Map.toList m)
            (e => Map.Spec.sameKey value e.snd)
            ((Map.memToList m key value).backward found)
            (Map.Spec.sameKeySelf value))
          Pair.fst
    }

--| The keys of a group ascend, strictly, as the map's own keys do.
theorem Map.invertAscending ∀ [auto ord: Ord k] [auto vOrd: Ord v] (m: Map k v) (value: v):
    List.Pairwise (a b => Ord.compare a b = Less) (NonEmptyList.orEmpty (Map.get (Map.invert m) value)) :=
  rewrite Map.orEmptyGetInvert m value then
    Map.Spec.pairwiseKeys ord None
      (List.filter (Map.toList m) (e => Map.Spec.sameKey value e.snd))
      (Map.Spec.filterAscending (key other => Map.Spec.sameKey value other) None (Map.toList m) (Map.toListSorted m))

-- Time
--
-- The times of `insertWith` and `toList` (docs/syntax.md, "Declared
-- times"). A map is a quotient: the runtime holds one of the trees with its
-- entries, and which one depends on how the map was built, so an
-- operation's call count isn't a function of the map and can't be derived.
-- Each time here is a bound in what every tree of the map shares (its size,
-- its entries), declared by a theorem with `@[time]` that proves it for
-- every tree. Every tree of a map is balanced ([`Map.Raw.heightLog`]), so
-- a walk down one takes O(log n) steps.

-- Small calls

theorem Map.Tree.sizeTimeIs ∀ (t: Map.Tree k v): Map.Tree.size.time t = 1 := match t with
  | Map.Tree.Tip => byComputing
  | Map.Tree.Bin _ _ _ _ _ => byComputing

theorem Map.Tree.binTimeIs ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v):
    Map.Tree.bin.time l key value r = 4 :=
  arithmetic [Map.Tree.sizeTimeIs l, Map.Tree.sizeTimeIs r]

theorem Map.Raw.treeTimeIs ∀ (r: Map.Raw k v [ord := o]): Map.Raw.tree.time r = 1 := match r with
  | { tree = _, ordered = _, sized = _, balanced = _ } => byComputing

theorem Map.rawTimeIs ∀ (m: Map k v [ord := o]): Map.raw.time m = 1 := match m with | { raw = _ } => byComputing

-- Rebalancing a node is a constant number of calls

theorem Map.Tree.singleLTimeAtMost ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v):
    Map.Tree.singleL.time l key value r ≤ 9 :=
  match r with
    | Map.Tree.Tip => arithmetic [Map.Tree.binTimeIs l key value Map.Tree.Tip]
    | Map.Tree.Bin _ rl rk rv rr =>
      arithmetic [Map.Tree.binTimeIs l key value rl, Map.Tree.binTimeIs (Map.Tree.bin l key value rl) rk rv rr]

theorem Map.Tree.singleRTimeAtMost ∀ (key: k) (value: v) (r l: Map.Tree k v): Map.Tree.singleR.time key value r l ≤ 9 :=
  match l with
    | Map.Tree.Tip => arithmetic [Map.Tree.binTimeIs Map.Tree.Tip key value r]
    | Map.Tree.Bin _ ll lk lv lr =>
      arithmetic [Map.Tree.binTimeIs lr key value r, Map.Tree.binTimeIs ll lk lv (Map.Tree.bin lr key value r)]

theorem Map.Tree.doubleLTimeAtMost ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v):
    Map.Tree.doubleL.time l key value r ≤ 13 :=
  match r with
    | Map.Tree.Tip => arithmetic [Map.Tree.binTimeIs l key value Map.Tree.Tip]
    | Map.Tree.Bin s rl rk rv rr =>
      match rl with
        | Map.Tree.Tip => arithmetic [Map.Tree.binTimeIs l key value (Map.Tree.Bin s Map.Tree.Tip rk rv rr)]
        | Map.Tree.Bin _ rll rlk rlv rlr =>
          arithmetic [Map.Tree.binTimeIs l key value rll, Map.Tree.binTimeIs rlr rk rv rr]

theorem Map.Tree.doubleRTimeAtMost ∀ (key: k) (value: v) (r l: Map.Tree k v):
    Map.Tree.doubleR.time key value r l ≤ 13 :=
  match l with
    | Map.Tree.Tip => arithmetic [Map.Tree.binTimeIs Map.Tree.Tip key value r]
    | Map.Tree.Bin s ll lk lv lr =>
      match lr with
        | Map.Tree.Tip => arithmetic [Map.Tree.binTimeIs (Map.Tree.Bin s ll lk lv Map.Tree.Tip) key value r]
        | Map.Tree.Bin _ lrl lrk lrv lrr =>
          arithmetic [Map.Tree.binTimeIs ll lk lv lrl, Map.Tree.binTimeIs lrr key value r]

theorem Map.Tree.rebuildTimeAtMost ∀ (shape: Map.Tree.Shape) (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v):
    Map.Tree.rebuild.time shape l key value r ≤ 14 :=
  match shape with
    | Map.Tree.Shape.Keep => arithmetic [Map.Tree.binTimeIs l key value r]
    | Map.Tree.Shape.SingleL => arithmetic [Map.Tree.singleLTimeAtMost l key value r]
    | Map.Tree.Shape.DoubleL => arithmetic [Map.Tree.doubleLTimeAtMost l key value r]
    | Map.Tree.Shape.SingleR => arithmetic [Map.Tree.singleRTimeAtMost key value r l]
    | Map.Tree.Shape.DoubleR => arithmetic [Map.Tree.doubleRTimeAtMost key value r l]

theorem Map.Tree.shapeLTimeAtMost ∀ (t: Map.Tree k v): Map.Tree.shapeL.time t ≤ 5 := match t with
  | Map.Tree.Tip => arithmetic
  | Map.Tree.Bin _ rl _ _ rr =>
    match Nat.leq (Succ (Map.Tree.size rl)) (Map.Tree.size rr * 2) with
      | True => arithmetic [Map.Tree.sizeTimeIs rl, Map.Tree.sizeTimeIs rr]
      | False => arithmetic [Map.Tree.sizeTimeIs rl, Map.Tree.sizeTimeIs rr]

theorem Map.Tree.shapeRTimeAtMost ∀ (t: Map.Tree k v): Map.Tree.shapeR.time t ≤ 5 := match t with
  | Map.Tree.Tip => arithmetic
  | Map.Tree.Bin _ ll _ _ lr =>
    match Nat.leq (Succ (Map.Tree.size lr)) (Map.Tree.size ll * 2) with
      | True => arithmetic [Map.Tree.sizeTimeIs ll, Map.Tree.sizeTimeIs lr]
      | False => arithmetic [Map.Tree.sizeTimeIs ll, Map.Tree.sizeTimeIs lr]

theorem Map.Tree.shapeTimeAtMost ∀ (l r: Map.Tree k v): Map.Tree.shape.time l r ≤ 14 :=
  let sizeL := Map.Tree.size l
  let sizeR := Map.Tree.size r
  match Nat.leq (Succ (sizeL * 3)) sizeR with
    | True => arithmetic [Map.Tree.sizeTimeIs l, Map.Tree.sizeTimeIs r, Map.Tree.shapeLTimeAtMost r]
    | False =>
      match Nat.leq (Succ (sizeR * 3)) sizeL with
        | True => arithmetic [Map.Tree.sizeTimeIs l, Map.Tree.sizeTimeIs r, Map.Tree.shapeRTimeAtMost l]
        | False => arithmetic [Map.Tree.sizeTimeIs l, Map.Tree.sizeTimeIs r]

--| Rebalancing a node after an insertion is at most 29 calls, whatever
--| the trees.
theorem Map.Tree.balanceTimeAtMost ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v):
    Map.Tree.balance.time l key value r ≤ 29 :=
  arithmetic [Map.Tree.shapeTimeAtMost l r, Map.Tree.rebuildTimeAtMost (Map.Tree.shape l r) l key value r]

-- The largest cost over a tree's entries

--| The largest of `start` and `g key value` over the tree's entries.
@[noReceiver]
def Map.Tree.costFrom (g: k → v → Nat) (start: Nat) (t: Map.Tree k v): Nat :=
  Map.Tree.foldLeft (most key value => Nat.max most (g key value)) start t

--| The largest `g key value` over the tree's entries, 0 for none.
@[noReceiver]
def Map.Tree.maxOf (g: k → v → Nat) (t: Map.Tree k v): Nat := Map.Tree.costFrom g 0 t

theorem Map.Tree.costFromAbove ∀ (g: k → v → Nat) (t: Map.Tree k v) (start: Nat): start ≤ Map.Tree.costFrom g start t :=
  match t with
    | Map.Tree.Tip => Nat.leRefl start
    | Map.Tree.Bin _ l kk vv r =>
      let left := Map.Tree.costFrom g start l
      let inner := Map.Tree.costFromAbove g l start
      let step := Nat.leMaxLeft left (g kk vv)
      let outer := Map.Tree.costFromAbove g r (Nat.max left (g kk vv))
      Nat.leTrans start
        (Nat.max left (g kk vv))
        (Map.Tree.costFrom g start (Map.Tree.Bin _ l kk vv r))
        (Nat.leTrans start left (Nat.max left (g kk vv)) inner step)
        outer

theorem Map.Tree.costFromMono ∀ (g: k → v → Nat) (t: Map.Tree k v) (a b: Nat)
    (h: a ≤ b):
    Map.Tree.costFrom g a t ≤ Map.Tree.costFrom g b t :=
  match t with
    | Map.Tree.Tip => h
    | Map.Tree.Bin _ l kk vv r =>
      let inner := Map.Tree.costFromMono g l a b h
      let bigger := Nat.max (Map.Tree.costFrom g b l) (g kk vv)
      let step :=
        Nat.maxLe
          (Map.Tree.costFrom g a l)
          (g kk vv)
          bigger
          (Nat.leTrans
            (Map.Tree.costFrom g a l)
            (Map.Tree.costFrom g b l)
            bigger
            inner
            (Nat.leMaxLeft (Map.Tree.costFrom g b l) (g kk vv)))
          (Nat.leMaxRight (Map.Tree.costFrom g b l) (g kk vv))
      Map.Tree.costFromMono g r (Nat.max (Map.Tree.costFrom g a l) (g kk vv)) bigger step

--| A node's entry, and the largest over each child, are at most the
--| largest over the node.
theorem Map.Tree.maxOfBin ∀ (g: k → v → Nat) (s: Nat) (l: Map.Tree k v) (kk: k) (vv: v) (r: Map.Tree k v):
    (g kk vv ≤ Map.Tree.maxOf g (Map.Tree.Bin s l kk vv r))
      ∧ ((Map.Tree.maxOf g l ≤ Map.Tree.maxOf g (Map.Tree.Bin s l kk vv r))
        ∧ (Map.Tree.maxOf g r ≤ Map.Tree.maxOf g (Map.Tree.Bin s l kk vv r))) :=
  let left := Map.Tree.maxOf g l
  let middle := Nat.max left (g kk vv)
  let whole := Map.Tree.costFromAbove g r middle
  Both
    (Nat.leTrans (g kk vv) middle (Map.Tree.maxOf g (Map.Tree.Bin s l kk vv r)) (Nat.leMaxRight left (g kk vv)) whole)
    (Both
      (Nat.leTrans left middle (Map.Tree.maxOf g (Map.Tree.Bin s l kk vv r)) (Nat.leMaxLeft left (g kk vv)) whole)
      (Map.Tree.costFromMono g r 0 middle arithmetic))

-- Insertion

--| Inserting into a tree makes at most `maxOf g + 35` calls per level, for
--| `g kk vv` the cost of comparing `key` with `kk` and of combining `value`
--| with `vv`: a comparison and a rebalancing on each level down, and at
--| most one combination.
--|
--| Proof idea: induction on the tree; a level costs its comparison, at most
--| `maxOf g`, and a rebalancing (29) or the combination, and the child is
--| one level lower and its largest cost is at most the node's.
theorem Map.Tree.insertWithTimeAtMost ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (t: Map.Tree k v)
    (fTime: v → v → Nat) (compareTime: k → k → Nat):
    Map.Tree.insertWith.time f key value t fTime compareTime
      ≤ (Map.Tree.height t + 1) * (Map.Tree.maxOf (kk vv => compareTime key kk + fTime value vv) t + 35) :=
  match t with
    | Map.Tree.Tip => arithmetic
    | Map.Tree.Bin s l kk vv r =>
      let g := (kk' vv' => compareTime key kk' + fTime value vv')
      let most := Map.Tree.maxOf g (Map.Tree.Bin s l kk vv r)
      let facts := Map.Tree.maxOfBin g s l kk vv r
      let h := Map.Tree.height (Map.Tree.Bin s l kk vv r)
      let hl := Map.Tree.height l
      let hr := Map.Tree.height r
      let belowL: hl + 1 ≤ h := Nat.leMaxLeft hl hr
      let belowR: hr + 1 ≤ h := Nat.leMaxRight hl hr
      let levels: (h + 1) * (most + 35) = h * (most + 35) + (most + 35) := algebra
      match Ord.compare key kk with
        | Less =>
          let ih := Map.Tree.insertWithTimeAtMost f key value l fTime compareTime
          let wider := Cost.mulLe (hl + 1) (Map.Tree.maxOf g l + 35) (most + 35) arithmetic
          let deeper := Nat.leMulRight (hl + 1) h (most + 35) belowL
          arithmetic [Map.Tree.balanceTimeAtMost (Map.Tree.insertWith f key value l) kk vv r]
        | Equal =>
          let one: most + 35 ≤ h * (most + 35) := Nat.leMulRight 1 h (most + 35) arithmetic
          arithmetic
        | Greater =>
          let ih := Map.Tree.insertWithTimeAtMost f key value r fTime compareTime
          let wider := Cost.mulLe (hr + 1) (Map.Tree.maxOf g r + 35) (most + 35) arithmetic
          let deeper := Nat.leMulRight (hr + 1) h (most + 35) belowR
          arithmetic [Map.Tree.balanceTimeAtMost l kk vv (Map.Tree.insertWith f key value r)]

--| `insertNew` is one walk: a comparison and a rebalancing on each level down, at most.
theorem Map.Tree.insertNewTimeAtMost ∀ [auto ord: Ord k] (key: k) (value: v)
    (t: Map.Tree k v) (compareTime: k → k → Nat):
    Map.Tree.insertNew.time key value t compareTime
      ≤ (Map.Tree.height t + 1) * (Map.Tree.maxOf (kk vv => compareTime key kk) t + 35) :=
  match t with
    | Map.Tree.Tip => arithmetic
    | Map.Tree.Bin s l kk vv r =>
      let g := (kk' vv' => compareTime key kk')
      let most := Map.Tree.maxOf g (Map.Tree.Bin s l kk vv r)
      let facts := Map.Tree.maxOfBin g s l kk vv r
      let h := Map.Tree.height (Map.Tree.Bin s l kk vv r)
      let hl := Map.Tree.height l
      let hr := Map.Tree.height r
      let belowL: hl + 1 ≤ h := Nat.leMaxLeft hl hr
      let belowR: hr + 1 ≤ h := Nat.leMaxRight hl hr
      let levels: (h + 1) * (most + 35) = h * (most + 35) + (most + 35) := algebra
      match Ord.compare key kk with
        | Less =>
          let ih := Map.Tree.insertNewTimeAtMost key value l compareTime
          let mapped: Option.map.time (Map.Tree.insertNew key value l) (l' => Map.Tree.balance l' kk vv r) (l' =>
            Map.Tree.balance.time l' kk vv r)
            ≤ 31 :=
            match Map.Tree.insertNew key value l with
              | None => arithmetic
              | Some l' => arithmetic [Map.Tree.balanceTimeAtMost l' kk vv r]
          let wider := Cost.mulLe (hl + 1) (Map.Tree.maxOf g l + 35) (most + 35) arithmetic
          let deeper := Nat.leMulRight (hl + 1) h (most + 35) belowL
          arithmetic
        | Equal =>
          let one: most + 35 ≤ h * (most + 35) := Nat.leMulRight 1 h (most + 35) arithmetic
          arithmetic
        | Greater =>
          let ih := Map.Tree.insertNewTimeAtMost key value r compareTime
          let mapped: Option.map.time (Map.Tree.insertNew key value r) (r' => Map.Tree.balance l kk vv r') (r' =>
            Map.Tree.balance.time l kk vv r')
            ≤ 31 :=
            match Map.Tree.insertNew key value r with
              | None => arithmetic
              | Some r' => arithmetic [Map.Tree.balanceTimeAtMost l kk vv r']
          let wider := Cost.mulLe (hr + 1) (Map.Tree.maxOf g r + 35) (most + 35) arithmetic
          let deeper := Nat.leMulRight (hr + 1) h (most + 35) belowR
          arithmetic

-- The declared times

--| A map made of a raw map is that raw map's.
theorem Map.ofRawSame ∀ (m: Map k v [ord := o]) (r: Map.Raw k v [ord := o])
    (same: m.raw = Quot.mk r):
    m = Map.ofRaw r :=
  match m with | { raw = q } => rewrite same

--| The time of `Map.toList`: the walk visits each entry once.
def Map.toListTime (m: Map k v [ord := o]): Nat := 2 * m.size + 5

theorem Map.Tree.toListOntoTimeIs ∀ (t: Map.Tree k v) (acc: List (k, v))
    (sized: Map.Tree.Sized t):
    Map.Tree.toListOnto.time t acc = 2 * Map.Tree.size t + 1 :=
  match t, sized with
    | Map.Tree.Tip, _ => byComputing
    | Map.Tree.Bin s l kk vv r, Both e (Both sl sr) =>
      arithmetic [
        Map.Tree.toListOntoTimeIs r acc sr,
        Map.Tree.toListOntoTimeIs l [(kk, vv), ..Map.Tree.toListOnto r acc] sl
      ]

--| `Map.toList` makes `2 * m.size + 5` calls, on every tree of the map.
@[time "Map.toList"]
theorem Map.toListTimeBound ∀ (m: Map k v [ord := o]) (r: Map.Raw k v [ord := o])
    (same: m.raw = Quot.mk r):
    1 + (Map.raw.time m + Map.Raw.toList.time r) ≤ Map.toListTime m :=
  rewrite Map.ofRawSame m r same then arithmetic [Map.Tree.toListOntoTimeIs r.tree [] r.sized]

--| One more than the most levels a tree of the map can have
--| ([`Map.Raw.heightLog`]): what a walk from the root to a leaf visits at
--| most, O(log n) for a map of `n` entries.
def Map.levels (m: Map k v [ord := o]): Nat := 3 * Nat.log2 (m.size + 1) + 3

--| The largest `g key value` over the map's entries, 0 for none. A walk
--| down a tree meets some of the map's keys, and which ones depends on the
--| tree; this bounds what one of them costs whichever they are.
def Map.maxCost (m: Map k v [ord := o]) (g: k → v → Nat): Nat := m.foldLeft 0 (most kk vv => Nat.max most (g kk vv))

--| A walk down a raw map's tree that costs at most `g` of an entry plus `c`
--| on each level costs at most `Map.levels` times that for the largest `g`
--| over the map: the step from a bound on trees to one on maps.
theorem Map.Raw.pathCostAtMost ∀ (r: Map.Raw k v [ord := o]) (g: k → v → Nat) (c: Nat):
    (Map.Tree.height r.tree + 1) * (Map.Tree.maxOf g r.tree + c)
      ≤ (Map.ofRaw r).levels * ((Map.ofRaw r).maxCost g + c) :=
  Nat.leMulRight
    (Map.Tree.height r.tree + 1)
    (3 * Nat.log2 (Map.Raw.size r + 1) + 3)
    (Map.Tree.maxOf g r.tree + c)
    (arithmetic [Map.Raw.heightLog r])

--| The time of `Map.insertWith`: per level of a tree of the map
--| ([`Map.levels`]), the largest cost of comparing `key` with a key of the
--| map and combining `value` with its value, and 35 more.
def Map.insertWithTime [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (f: v → v → v)
    (fTime: v → v → Nat) (compareTime: k → k → Nat):
    Nat :=
  m.levels * (m.maxCost (kk vv => compareTime key kk + fTime value vv) + 35) + 4

@[time "Map.insertWith"]
theorem Map.insertWithTimeBound ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (f: v → v → v) (fTime: v → v → Nat)
    (compareTime: k → k → Nat) (r: Map.Raw k v)
    (same: m.raw = Quot.mk r):
    1 + (Map.raw.time m + Map.Raw.insertWith.time f key value r fTime compareTime)
      ≤ Map.insertWithTime m key value f fTime compareTime :=
  rewrite Map.ofRawSame m r same then
    let tree := Map.Tree.insertWithTimeAtMost f key value r.tree fTime compareTime
    let path := Map.Raw.pathCostAtMost r (kk vv => compareTime key kk + fTime value vv) 35
    arithmetic

theorem Map.Tree.costFromAtMost ∀ (g: k → v → Nat) (start: Nat) (t: Map.Tree k v) (bound: Nat)
    (h: start ≤ bound)
    (most: ∀ (kk: k) (vv: v) => g kk vv ≤ bound):
    Map.Tree.costFrom g start t ≤ bound :=
  match t with
    | Map.Tree.Tip => h
    | Map.Tree.Bin _ l kk vv r =>
      let left := Map.Tree.costFromAtMost g start l bound h most
      Map.Tree.costFromAtMost g
        (Nat.max (Map.Tree.costFrom g start l) (g kk vv))
        r
        bound
        (Nat.maxLe (Map.Tree.costFrom g start l) (g kk vv) bound left (most kk vv))
        most

--| The largest `g key value` over a map's entries is at most a bound on
--| every `g key value`.
theorem Map.foldMaxAtMost ∀ (m: Map k v [ord := o]) (g: k → v → Nat) (bound: Nat)
    (most: ∀ (kk: k) (vv: v) => g kk vv ≤ bound):
    m.foldLeft 0 (top kk vv => Nat.max top (g kk vv)) ≤ bound :=
  Map.indRaw
    [p := (.foldLeft 0 (top kk vv => Nat.max top (g kk vv)) ≤ bound)]
    (r => Map.Tree.costFromAtMost g 0 r.tree bound arithmetic most)
    m

--| Inserting never takes an entry away.
theorem Map.sizeInsertWithAbove ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (f: v → v → v):
    m.size ≤ (m.insertWith key value f).size :=
  Map.indRaw
    [p := m' => m'.size ≤ (m'.insertWith key value f).size]
    (r => (Map.Tree.sizeInsertWith f key value r.tree r.sized).left)
    m

--| `Map.insertWith` with a comparison and a combination that cost at most
--| `bound` together: O(log n) for a map of `n` entries.
theorem Map.insertWithTimeAtMost ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (f: v → v → v)
    (fTime: v → v → Nat) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (kk: k) (vv: v) => compareTime key kk + fTime value vv ≤ bound):
    Map.insertWithTime m key value f fTime compareTime ≤ (3 * Nat.log2 (m.size + 1) + 3) * (bound + 35) + 4 :=
  let top := m.foldLeft 0 (most kk vv => Nat.max most (compareTime key kk + fTime value vv))
  let most := Map.foldMaxAtMost m (kk vv => compareTime key kk + fTime value vv) bound cheap
  let wider := Cost.mulLe (3 * Nat.log2 (m.size + 1) + 3) (top + 35) (bound + 35) arithmetic
  arithmetic

-- Lookup, plain insertion and size

--| Looking a key up in a tree makes at most `maxOf g + 2` calls per level,
--| for `g kk vv` the cost of comparing `key` with `kk`.
--|
--| Proof idea: induction on the tree; a level costs its comparison, at most
--| `maxOf g`, and two calls, and the child is one level lower with a
--| largest cost at most the node's.
theorem Map.Tree.getTimeAtMost ∀ [auto ord: Ord k] (key: k) (t: Map.Tree k v) (compareTime: k → k → Nat):
    Map.Tree.get.time key t compareTime
      ≤ (Map.Tree.height t + 1) * (Map.Tree.maxOf (kk (vv: v) => compareTime key kk) t + 2) :=
  match t with
    | Map.Tree.Tip => arithmetic
    | Map.Tree.Bin s l kk vv r =>
      let g := (kk' (vv': v) => compareTime key kk')
      let most := Map.Tree.maxOf g (Map.Tree.Bin s l kk vv r)
      let facts := Map.Tree.maxOfBin g s l kk vv r
      let h := Map.Tree.height (Map.Tree.Bin s l kk vv r)
      let hl := Map.Tree.height l
      let hr := Map.Tree.height r
      let belowL: hl + 1 ≤ h := Nat.leMaxLeft hl hr
      let belowR: hr + 1 ≤ h := Nat.leMaxRight hl hr
      let levels: (h + 1) * (most + 2) = h * (most + 2) + (most + 2) := algebra
      match Ord.compare key kk with
        | Less =>
          let ih := Map.Tree.getTimeAtMost key l compareTime
          let wider := Cost.mulLe (hl + 1) (Map.Tree.maxOf g l + 2) (most + 2) arithmetic
          let deeper := Nat.leMulRight (hl + 1) h (most + 2) belowL
          arithmetic
        | Equal => arithmetic
        | Greater =>
          let ih := Map.Tree.getTimeAtMost key r compareTime
          let wider := Cost.mulLe (hr + 1) (Map.Tree.maxOf g r + 2) (most + 2) arithmetic
          let deeper := Nat.leMulRight (hr + 1) h (most + 2) belowR
          arithmetic

--| The time of `Map.get`: per level of a tree of the map ([`Map.levels`]),
--| the largest cost of comparing `key` with a key of the map, and 2 more.
def Map.getTime [auto ord: Ord k] (m: Map k v) (key: k) (compareTime: k → k → Nat): Nat :=
  m.levels * (m.maxCost (kk vv => compareTime key kk) + 2) + 4

@[time "Map.get"]
theorem Map.getTimeBound ∀ [auto ord: Ord k] (m: Map k v) (key: k) (compareTime: k → k → Nat) (r: Map.Raw k v)
    (same: m.raw = Quot.mk r):
    1 + (Map.raw.time m + Map.Raw.get.time key r compareTime) ≤ Map.getTime m key compareTime :=
  rewrite Map.ofRawSame m r same then
    let tree := Map.Tree.getTimeAtMost key r.tree compareTime
    let path := Map.Raw.pathCostAtMost r (kk vv => compareTime key kk) 2
    arithmetic

--| `Map.get` with a comparison that costs at most `bound`: O(log n) for a
--| map of `n` entries.
theorem Map.getTimeAtMost ∀ [auto ord: Ord k] (m: Map k v) (key: k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (kk: k) => compareTime key kk ≤ bound):
    Map.get.time m key compareTime ≤ (3 * Nat.log2 (m.size + 1) + 3) * (bound + 2) + 4 :=
  let most := Map.foldMaxAtMost m (kk vv => compareTime key kk) bound (kk vv => cheap kk)
  let wider :=
    Cost.mulLe (3 * Nat.log2 (m.size + 1) + 3) (m.maxCost (kk vv => compareTime key kk) + 2) (bound + 2) arithmetic
  arithmetic

--| `Map.contains` with a comparison that costs at most `bound`: O(log n).
theorem Map.containsTimeAtMost ∀ [auto ord: Ord k] (m: Map k v) (key: k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (kk: k) => compareTime key kk ≤ bound):
    Map.contains.time m key compareTime ≤ (3 * Nat.log2 (m.size + 1) + 3) * (bound + 2) + 5 :=
  let get := Map.getTimeAtMost m key compareTime bound cheap
  match Map.get m key with
    | Some _ => arithmetic
    | None => arithmetic

--| The time of `Map.insert`: per level of a tree of the map
--| ([`Map.levels`]), the largest cost of comparing `key` with a key of the
--| map, and 35 more for the rebalancing.
def Map.insertTime [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (compareTime: k → k → Nat): Nat :=
  m.levels * (m.maxCost (kk vv => compareTime key kk) + 35) + 5

@[time "Map.insert"]
theorem Map.insertTimeBound ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v)
    (compareTime: k → k → Nat) (r: Map.Raw k v)
    (same: m.raw = Quot.mk r):
    1 + (Map.raw.time m + Map.Raw.insert.time key value r compareTime) ≤ Map.insertTime m key value compareTime :=
  rewrite Map.ofRawSame m r same then
    let tree := Map.Tree.insertWithTimeAtMost (new old => new) key value r.tree (new old => 0) compareTime
    let path := Map.Raw.pathCostAtMost r (kk vv => compareTime key kk) 35
    arithmetic

--| Building the result after the walk is a constant number of calls.
theorem Map.Raw.insertNewFromTimeAtMost ∀ [auto ord: Ord k] (key: k) (value: v)
    (r: Map.Raw k v) (walked: Option (Map.Tree k v))
    (found: Map.Tree.insertNew key value r.tree = walked):
    Map.Raw.insertNewFrom.time key value r walked found ≤ 10 :=
  match walked, found with
    | None, _ => arithmetic
    | Some t, found => arithmetic

--| The time of `Map.insertNew`: per level of a tree of the map ([`Map.levels`]), the largest cost of comparing
--| `key` with a key of the map, and 35 more for the rebalancing.
def Map.insertNewTime [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (compareTime: k → k → Nat): Nat :=
  m.levels * (m.maxCost (kk vv => compareTime key kk) + 35) + 30

@[time "Map.insertNew"]
theorem Map.insertNewTimeBound ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v)
    (compareTime: k → k → Nat) (r: Map.Raw k v)
    (same: m.raw = Quot.mk r):
    1
      + (Map.raw.time m
        + (Map.Raw.insertNew.time key value r compareTime
          + Option.map.time (Map.Raw.insertNew key value r) Map.ofRaw (rawMap => Map.ofRaw.time rawMap)))
      ≤ Map.insertNewTime m key value compareTime :=
  rewrite Map.ofRawSame m r same then
    let tree := Map.Tree.insertNewTimeAtMost key value r.tree compareTime
    let path := Map.Raw.pathCostAtMost r (kk vv => compareTime key kk) 35
    let built := Map.Raw.insertNewFromTimeAtMost key value r (Map.Tree.insertNew key value r.tree) byComputing
    let mapped: Option.map.time (Map.Raw.insertNew key value r) Map.ofRaw (rawMap => Map.ofRaw.time rawMap) ≤ 10 :=
      match Map.Raw.insertNew key value r with
        | None => arithmetic
        | Some _ => arithmetic
    arithmetic

--| `Map.insert` with a comparison that costs at most `bound`: O(log n) for
--| a map of `n` entries.
theorem Map.insertTimeAtMost ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v)
    (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (kk: k) => compareTime key kk ≤ bound):
    Map.insert.time m key value compareTime ≤ (3 * Nat.log2 (m.size + 1) + 3) * (bound + 35) + 5 :=
  let most := Map.foldMaxAtMost m (kk vv => compareTime key kk) bound (kk vv => cheap kk)
  let wider :=
    Cost.mulLe (3 * Nat.log2 (m.size + 1) + 3) (m.maxCost (kk vv => compareTime key kk) + 35) (bound + 35) arithmetic
  arithmetic

--| `Map.insertNew` with a comparison that costs at most `bound`: O(log n) for a map of `n` entries.
theorem Map.insertNewTimeAtMost ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v)
    (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (kk: k) => compareTime key kk ≤ bound):
    Map.insertNew.time m key value compareTime ≤ (3 * Nat.log2 (m.size + 1) + 3) * (bound + 35) + 30 :=
  let most := Map.foldMaxAtMost m (kk vv => compareTime key kk) bound (kk vv => cheap kk)
  let wider :=
    Cost.mulLe (3 * Nat.log2 (m.size + 1) + 3) (m.maxCost (kk vv => compareTime key kk) + 35) (bound + 35) arithmetic
  arithmetic

--| Inserting never takes an entry away.
theorem Map.sizeInsertAbove ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v): m.size ≤ (m.insert key value).size :=
  Map.indRaw
    [p := m' => m'.size ≤ (m'.insert key value).size]
    (r => (Map.Tree.sizeInsertWith (new old => new) key value r.tree r.sized).left)
    m

--| The time of `Map.size`: the tree stores its size.
def Map.sizeTime (m: Map k v [ord := o]): Nat := 5

@[time "Map.size"]
theorem Map.sizeTimeBound ∀ (m: Map k v [ord := o]) (r: Map.Raw k v [ord := o])
    (same: m.raw = Quot.mk r):
    1 + (Map.raw.time m + Map.Raw.size.time r) ≤ Map.sizeTime m :=
  arithmetic [Map.Tree.sizeTimeIs r.tree]
