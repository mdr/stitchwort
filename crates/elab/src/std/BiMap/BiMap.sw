--| `BiMap k v`: a one-to-one map, each key with its value and each value with its key, looked up
--| both ways in O(log n): `m.get key` gives the value of a key and `m.keyOf value` the key of a
--| value. A key has at most one value and a value at most one key; `m.inverse` turns the pairs
--| round, so every function that works on keys works on values too (`m.inverse.remove value`).
--|
--| Build one with `BiMap.empty`, `BiMap.singleton key value` or `BiMap.fromList pairs` (also
--| `pairs.toBiMap`), and add a pair with `m.insertNew key value`. The add is checked: it gives
--| `None` when the key or the value is already bound, even to each other, as `Set.insertNew` does
--| for a set, and `fromList` gives `None` on any repeated key or value. A caller that knows a pair
--| is fresh writes `.orFail "…"`. Take a pair out with `m.remove key`. Read it with `get`, `keyOf`,
--| `contains`, `containsValue`, `size`, `isEmpty`, `toList` (pairs in key order) and `toMap` (the
--| forward `Map`). `==` and `Show` go by the pairs.
--|
--| `BiMap` is abstract: outside `Std.BiMap` it is used only through these functions and their
--| lemmas (docs/syntax.md, "Abstract types"). Inside, it is a forward `Map`, a backward `Map` and a
--| proof that they [`BiMap.Agree`]; the proof is erased when the program runs, so a bimap is
--| two trees, each change two tree operations.
--|
--| Planned, to be written with their first user: a replacing `insert` (drops the old pair of the
--| key and of the value, then binds), `removeValue`, `Ord`, `map`, `filter` and `union`.
-- docs/proposals/bimap.md (D3986-D3988).

--| Every key bound to a value exactly when that value is bound back to the key: the invariant a `BiMap` keeps.
def BiMap.Agree (forward: Map k v [ord := ok]) (backward: Map v k [ord := ov]): Prop :=
  ∀ (key: k) (value: v) => forward.get key = Some value ↔ backward.get value = Some key

--| A one-to-one map from keys of type `k` to values of type `v`, both ordered: `BiMap Nat Text`.
abstract type BiMap (k: Type) (v: Type) [auto ordKey: Ord k] [auto ordValue: Ord v] = {
  forward: Map k v [ord := ordKey],
  backward: Map v k [ord := ordValue],
  agree: BiMap.Agree forward backward
}

--| No pairs agree trivially.
theorem BiMap.agreeEmpty ∀ [auto ordKey: Ord k] [auto ordValue: Ord v]:
    BiMap.Agree (Map.empty: Map k v) (Map.empty: Map v k) :=
  key value =>
    {
      forward = found => (Option.noneNotSome value (rewrite Map.getEmpty key at found)).impossible,
      backward = found => (Option.noneNotSome key (rewrite Map.getEmpty value at found)).impossible
    }

--| Binding a key and a value that are both free keeps the two maps in agreement.
theorem BiMap.agreeInsert ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (forward: Map k v) (backward: Map v k)
    (agree: BiMap.Agree forward backward)
    (key: k) (value: v)
    (freshKey: forward.get key = None)
    (freshValue: backward.get value = None):
    BiMap.Agree (forward.insert key value) (backward.insert value key) :=
  a c =>
    match same: a == key with
      | True =>
        rewrite same.read, Map.getInsert key value forward then
          match sameValue: c == value with
            | True =>
              rewrite sameValue.read, Map.getInsert value key backward then
                { forward = found => byComputing, backward = found => byComputing }
            | False => {
              forward = found => Void.impossible (sameValue.read (Option.someInjective found).flipped),
              backward = found =>
                Void.impossible
                  (Option.noneNotSome c
                    (Eq.trans freshKey.flipped
                      ((agree key c).backward
                        (rewrite Map.getInsertOther value key c sameValue.read backward at found))))
            }
      | False =>
        rewrite Map.getInsertOther key value a same.read forward then
          match sameValue: c == value with
            | True =>
              rewrite sameValue.read, Map.getInsert value key backward then
                {
                  forward = found =>
                    Void.impossible
                      (Option.noneNotSome a (Eq.trans freshValue.flipped ((agree a value).forward found))),
                  backward = found => Void.impossible (same.read (Option.someInjective found).flipped)
                }
            | False => rewrite Map.getInsertOther value key c sameValue.read backward then agree a c

--| Removing a key and the value it is bound to keeps the two maps in agreement.
theorem BiMap.agreeRemove ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (forward: Map k v) (backward: Map v k)
    (agree: BiMap.Agree forward backward)
    (key: k) (value: v)
    (bound: forward.get key = Some value):
    BiMap.Agree (forward.remove key) (backward.remove value) :=
  a c =>
    match same: a == key with
      | True =>
        rewrite same.read, Map.getRemove forward key then
          match sameValue: c == value with
            | True =>
              rewrite sameValue.read, Map.getRemove backward value then
                {
                  forward = found => Void.impossible (Option.noneNotSome value found),
                  backward = found => Void.impossible (Option.noneNotSome key found)
                }
            | False => {
              forward = found => Void.impossible (Option.noneNotSome c found),
              backward = found =>
                Void.impossible
                  (sameValue.read
                    (Eq.flipped
                      (Option.someInjective
                        (Eq.trans bound.flipped
                          ((agree key c).backward
                            (rewrite Map.getRemoveOther backward value c sameValue.read at found))))))
            }
      | False =>
        rewrite Map.getRemoveOther forward key a same.read then
          match sameValue: c == value with
            | True =>
              rewrite sameValue.read, Map.getRemove backward value then
                {
                  forward = found =>
                    Void.impossible
                      (same.read
                        (Option.someInjective
                          (Eq.trans ((agree a value).forward found).flipped ((agree key value).forward bound)))),
                  backward = found => Void.impossible (Option.noneNotSome a found)
                }
            | False => rewrite Map.getRemoveOther backward value c sameValue.read then agree a c

--| The bimap with no pairs ([`BiMap.getEmpty`], [`BiMap.keyOfEmpty`]).
def BiMap.empty [auto ordKey: Ord k] [auto ordValue: Ord v]: BiMap k v :=
  { forward = Map.empty, backward = Map.empty, agree = BiMap.agreeEmpty }

--| The value of `key`, if it has one ([`BiMap.getKeyOf`]). O(log n).
def BiMap.get [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k): Option v := m.forward.get key
--| The key of `value`, if it has one ([`BiMap.getKeyOf`]). O(log n).
def BiMap.keyOf [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (value: v): Option k := m.backward.get value

--| Adds a pair whose key and value are both unbound; the proofs say so. `insertNew` checks and calls it.
def BiMap.insertFresh [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v)
    (freshKey: m.forward.get key = None)
    (freshValue: m.backward.get value = None):
    BiMap k v :=
  {
    forward = m.forward.insert key value,
    backward = m.backward.insert value key,
    agree = BiMap.agreeInsert m.forward m.backward m.agree key value freshKey freshValue
  }

--| What `insertNew` does, stated after two lookups (a `get` on each map) instead of the walks `insertNew`
--| makes, so a proof can split on their results; `insertNew` is not defined by it.
def BiMap.insertNewFrom [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v):
    (a: Option v) → (b: Option k) → m.forward.get key = a → m.backward.get value = b → Option (BiMap k v)
  | None, None, freshKey, freshValue => Some (m.insertFresh key value freshKey freshValue)
  | _, _, _, _ => None

--| What `Map.insertNew` giving a map says: the key was absent, and the map is the insert.
theorem BiMap.mapInsertNewSome ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v) (result: Map k v)
    (built: m.insertNew key value = Some result):
    m.get key = None ∧ result = m.insert key value :=
  rewrite Map.insertNewEq m key value at built then
    match g: m.get key with | None => Both byComputing (Option.someInjective built).flipped

--| `insertNew` after the two one-walk `Map.insertNew`s, so a proof can split on their results.
def BiMap.insertNewWalks [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v):
    (a: Option (Map k v))
      → (b: Option (Map v k))
      → m.forward.insertNew key value = a
      → m.backward.insertNew value key = b
      → Option (BiMap k v)
  | Some forward, Some backward, walkedKey, walkedValue =>
    let factKey := BiMap.mapInsertNewSome m.forward key value forward walkedKey
    let factValue := BiMap.mapInsertNewSome m.backward value key backward walkedValue
    Some {
      forward = forward,
      backward = backward,
      agree = rewrite factKey.right, factValue.right then
        BiMap.agreeInsert m.forward m.backward m.agree key value factKey.left factValue.left
    }
  | _, _, _, _ => None

--| `Some` of the bimap with the pair added, or `None` when `key` or `value` is already bound (even to
--| each other): [`BiMap.insertNewNone`], [`BiMap.insertNewFresh`], [`BiMap.getInsertNew`],
--| [`BiMap.getInsertNewOther`], [`BiMap.keyOfInsertNew`], [`BiMap.keyOfInsertNewOther`],
--| [`BiMap.sizeInsertNew`]. Two walks of the trees, one `Map.insertNew` on each (the second is skipped
--| when the key is taken), not a lookup and an insert on each. O(log n).
def BiMap.insertNew [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v):
    Option (BiMap k v) :=
  m.insertNewWalks key value (m.forward.insertNew key value) (m.backward.insertNew value key) byComputing byComputing

--| What `insertNewWalks` returning `Some` says: both walks gave maps, the key and the value were free, and
--| the maps are the old ones with the pair inserted.
@[allow "conjunction-record"] -- as `insertNewFromSome`: a conjunction is the only way to state these facts here
theorem BiMap.insertNewWalksSome ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v)
    (a: Option (Map k v)) (b: Option (Map v k))
    (ek: m.forward.insertNew key value = a)
    (ev: m.backward.insertNew value key = b) (result: BiMap k v)
    (built: m.insertNewWalks key value a b ek ev = Some result):
    m.forward.get key = None
      ∧ m.backward.get value = None
      ∧ result.forward = m.forward.insert key value
      ∧ result.backward = m.backward.insert value key :=
  match a, b with
    | Some forward, Some backward =>
      let factKey := BiMap.mapInsertNewSome m.forward key value forward ek
      let factValue := BiMap.mapInsertNewSome m.backward value key backward ev
      rewrite <- Option.someInjective built then
        Both factKey.left (Both factValue.left (Both factKey.right factValue.right))

--| What `insertNewFrom` returning `Some` says: both lookups were empty and the maps are the old ones with the pair inserted.
@[allow "conjunction-record"] -- a record type for these facts reads `result.forward`, and a `type` declaration is not inside `BiMap`'s home (`E-ABSTRACT`), so only a conjunction can state them here
theorem BiMap.insertNewFromSome ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v)
    (a: Option v) (b: Option k)
    (ek: m.forward.get key = a)
    (ev: m.backward.get value = b) (result: BiMap k v)
    (built: m.insertNewFrom key value a b ek ev = Some result):
    a = None ∧ b = None ∧ result.forward = m.forward.insert key value ∧ result.backward = m.backward.insert value key :=
  match a, b with
    | None, None =>
      rewrite <- Option.someInjective built then Both byComputing (Both byComputing (Both byComputing byComputing))

--| `Map.insertNew` gives a map when the key is absent.
theorem BiMap.mapInsertNewIsSome ∀ [auto ord: Ord k] (m: Map k v) (key: k) (value: v)
    (absent: m.get key = None):
    (m.insertNew key value).isSome = True :=
  rewrite Map.insertNewEq m key value, absent

--| `insertNewWalks` returns `Some` when both walks gave maps.
theorem BiMap.insertNewWalksFresh ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v)
    (a: Option (Map k v)) (b: Option (Map v k))
    (ek: m.forward.insertNew key value = a)
    (ev: m.backward.insertNew value key = b)
    (ka: a.isSome = True)
    (kb: b.isSome = True):
    (m.insertNewWalks key value a b ek ev).isSome = True :=
  match a, b with | Some _, Some _ => byComputing

--| `insertNewFrom` returns `Some` when both lookups were empty.
theorem BiMap.insertNewFromFresh ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v)
    (a: Option v) (b: Option k)
    (ek: m.forward.get key = a)
    (ev: m.backward.get value = b)
    (ka: a = None)
    (kb: b = None):
    (m.insertNewFrom key value a b ek ev).isSome = True :=
  match a, b with | None, None => byComputing

--| Whether `key` is bound ([`BiMap.containsReads`]). O(log n).
def BiMap.contains [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k): Bool := key ∈ m.forward
--| Whether `value` is bound ([`BiMap.containsValueReads`]). O(log n).
def BiMap.containsValue [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (value: v): Bool :=
  value ∈ m.backward
--| The number of pairs ([`BiMap.sizeToList`]). O(1).
def BiMap.size (m: BiMap k v [ordKey := ok] [ordValue := ov]): Nat := m.forward.size
--| Whether there are no pairs. O(1).
def BiMap.isEmpty (m: BiMap k v [ordKey := ok] [ordValue := ov]): Bool := m.forward.isEmpty
--| The pairs, in key order ([`BiMap.memToList`]). O(n).
def BiMap.toList (m: BiMap k v [ordKey := ok] [ordValue := ov]): List (k, v) := m.forward.toList
--| Whether some pair `(key, value)` satisfies `p key value`, in key order ([`BiMap.anyReads`]). O(n).
def BiMap.any (m: BiMap k v [ordKey := ok] [ordValue := ov]) (p: k → v → Bool): Bool :=
  m.toList.any (e => p e.fst e.snd)
--| Whether every pair `(key, value)` satisfies `p key value`, in key order ([`BiMap.allReads`]). O(n).
def BiMap.all (m: BiMap k v [ordKey := ok] [ordValue := ov]) (p: k → v → Bool): Bool :=
  m.toList.all (e => p e.fst e.snd)
--| The forward map, key to value ([`BiMap.getToMap`]). O(1); `m.inverse.toMap` is the backward one.
def BiMap.toMap (m: BiMap k v [ordKey := ok] [ordValue := ov]): Map k v [ord := ok] := m.forward

--| Agreement is symmetric.
theorem BiMap.agreeSwap ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (forward: Map k v) (backward: Map v k)
    (agree: BiMap.Agree forward backward):
    BiMap.Agree backward forward :=
  value key => Iff.symm (agree key value)

--| The same pairs turned round, values as keys ([`BiMap.getInverse`], [`BiMap.keyOfInverse`],
--| [`BiMap.inverseInverse`], [`BiMap.sizeInverse`]). O(1): it swaps the two maps.
def BiMap.inverse [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v): BiMap v k :=
  { forward = m.backward, backward = m.forward, agree = BiMap.agreeSwap m.forward m.backward m.agree }

--| The bimap with just this pair.
def BiMap.singleton [auto ordKey: Ord k] [auto ordValue: Ord v] (key: k) (value: v): BiMap k v :=
  BiMap.empty.insertFresh key value byComputing byComputing

--| `get` reads the forward map.
theorem BiMap.getEq ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k):
    m.get key = Map.get m.forward key :=
  byComputing

--| `keyOf` reads the backward map.
theorem BiMap.keyOfEq ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (value: v):
    m.keyOf value = Map.get m.backward value :=
  byComputing

-- Agreement and injectivity

--| A key has a value exactly when that value has the key: the agreement of the two lookups.
theorem BiMap.getKeyOf ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v):
    m.get key = Some value ↔ m.keyOf value = Some key :=
  m.agree key value

--| Two keys with the same value are the same key.
theorem BiMap.getInjective ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (a b: k) (value: v)
    (atA: m.get a = Some value)
    (atB: m.get b = Some value):
    a = b :=
  Option.someInjective
    (Eq.trans ((BiMap.getKeyOf m a value).forward atA).flipped ((BiMap.getKeyOf m b value).forward atB))

--| Two values with the same key are the same value.
theorem BiMap.keyOfInjective ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (a b: v) (key: k)
    (atA: m.keyOf a = Some key)
    (atB: m.keyOf b = Some key):
    a = b :=
  Option.someInjective
    (Eq.trans ((BiMap.getKeyOf m key a).backward atA).flipped ((BiMap.getKeyOf m key b).backward atB))

--| Bimaps with the same forward and backward maps are equal: the proofs are too.
theorem BiMap.sameMaps ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (a b: BiMap k v)
    (sameForward: a.forward = b.forward)
    (sameBackward: a.backward = b.backward):
    a = b :=
  match a, b with
    | { forward = fa, backward = ba, agree = aa }, { forward = fb, backward = bb, agree = ab } =>
      let first :=
        J
          (bb' e =>
            ∀ (q: BiMap.Agree fa bb') => ({ forward = fa, backward = ba, agree = aa }: BiMap k v)
              = { forward = fa, backward = bb', agree = q })
          (q => byComputing)
          sameBackward
      let second :=
        J
          (fb' e =>
            ∀ (p: BiMap.Agree fa bb) (q: BiMap.Agree fb' bb) => ({ forward = fa, backward = bb, agree = p }: BiMap k v)
              = { forward = fb', backward = bb, agree = q })
          (p q => byComputing)
          sameForward
      let p: BiMap.Agree fa bb := rewrite sameForward then ab
      Eq.trans (first p) (second p ab)

--| Bimaps that give every key the same value are equal.
theorem BiMap.ext ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (a b: BiMap k v)
    (same: ∀ (key: k) => a.get key = b.get key):
    a = b :=
  BiMap.sameMaps a b
    (Map.ext a.forward b.forward same)
    (Map.ext a.backward b.backward (value =>
      match ga: Map.get a.backward value with
        | Some key =>
          let atKey: b.get key = Some value := rewrite <- same key then (BiMap.getKeyOf a key value).backward ga
          Eq.flipped ((BiMap.getKeyOf b key value).forward atKey)
        | None =>
          match gb: Map.get b.backward value with
            | None => byComputing
            | Some key =>
              let atKey: a.get key = Some value := rewrite same key then (BiMap.getKeyOf b key value).backward gb
              Void.impossible
                (Option.noneNotSome key (Eq.trans ga.flipped ((BiMap.getKeyOf a key value).forward atKey)))))

-- Reading

--| The empty bimap has no value for any key.
theorem BiMap.getEmpty ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (key: k):
    (BiMap.empty: BiMap k v).get key = None :=
  byComputing

--| The empty bimap has no key for any value.
theorem BiMap.keyOfEmpty ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (value: v):
    (BiMap.empty: BiMap k v).keyOf value = None :=
  byComputing

--| `contains` is `get` finding something.
theorem BiMap.containsReads ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k):
    key ∈ m ↔ m.get key ≠ None :=
  {
    forward = holds =>
      missing =>
        match Map.getOfContains m.forward key holds with
          | Witness value found => Option.noneNotSome value (Eq.trans missing.flipped found),
    backward = present =>
      match g: Map.get m.forward key with
        | None => Void.impossible (present g)
        | Some value => Map.containsOfGet m.forward key value g
  }

--| `containsValue` is `keyOf` finding something.
theorem BiMap.containsValueReads ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (value: v):
    m.containsValue value = True ↔ m.keyOf value ≠ None :=
  {
    forward = holds =>
      missing =>
        match Map.getOfContains m.backward value holds with
          | Witness key found => Option.noneNotSome key (Eq.trans missing.flipped found),
    backward = present =>
      match g: Map.get m.backward value with
        | None => Void.impossible (present g)
        | Some key => Map.containsOfGet m.backward value key g
  }

--| The inverse's `get` is `keyOf`.
theorem BiMap.getInverse ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (value: v):
    m.inverse.get value = m.keyOf value :=
  byComputing

--| The inverse's `keyOf` is `get`.
theorem BiMap.keyOfInverse ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k):
    m.inverse.keyOf key = m.get key :=
  byComputing

--| Turning a bimap round twice gives it back.
theorem BiMap.inverseInverse ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v): m.inverse.inverse = m :=
  BiMap.sameMaps m.inverse.inverse m byComputing byComputing

--| `toMap` gives each key its value.
theorem BiMap.getToMap ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k):
    m.toMap.get key = m.get key :=
  byComputing

--| A pair is listed exactly when its key's value is its value.
theorem BiMap.memToList ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v):
    (key, value) ∈ m.toList ↔ m.get key = Some value :=
  Map.memToList m.forward key value

--| `all` holds exactly when `p` holds of every key with the value `get` finds for it.
theorem BiMap.allReads ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (p: k → v → Bool):
    m.all p = True ↔ ∀ (key: k) (value: v) => m.get key = Some value → p key value = True :=
  {
    forward = h key value found =>
      List.allMember (e => p e.fst e.snd) m.toList h (key, value) ((BiMap.memToList m key value).backward found),
    backward = h =>
      List.allOfAll
        (e => p e.fst e.snd)
        m.toList
        (List.allOfMem (e => p e.fst e.snd = True) m.toList (e mem =>
          h e.fst e.snd ((BiMap.memToList m e.fst e.snd).forward mem)))
  }

--| `any` holds exactly when `p` holds of some key with the value `get` finds for it.
theorem BiMap.anyReads ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (p: k → v → Bool):
    m.any p = True ↔ ∃ (key: k) (value: v) => m.get key = Some value ∧ p key value = True :=
  {
    forward = h =>
      List.anyTrueElim m.toList
        (e => p e.fst e.snd)
        (∃ (key: k) (value: v) => m.get key = Some value ∧ p key value = True)
        h
        (e mem hit => (e.fst, e.snd, Both ((BiMap.memToList m e.fst e.snd).forward mem) hit)),
    backward = match
      | (key, value, Both got hit) =>
        List.anyOfMem m.toList (e => p e.fst e.snd) (key, value) hit ((BiMap.memToList m key value).backward got)
  }

--| `size` is the length of `toList`.
theorem BiMap.sizeToList ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v): m.size = m.toList.length :=
  Map.sizeToList m.forward

--| The two maps have as many entries: `agree` pairs them off. Proof idea: the forward values and the
--| backward keys are both lists without repeats (by injectivity, by `Map.keysDistinct`) with the
--| same members, so they have the same length, which is each map's size.
theorem BiMap.sizeBackward ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v):
    m.backward.size = m.forward.size :=
  let injective: ∀ (x y: (k, v)) => x ∈ m.forward.toList → y ∈ m.forward.toList → x.snd = y.snd → x = y :=
    (x y inX inY same =>
      match x, y with
        | (a, c), (b, d) =>
          let atA: m.get a = Some c := (Map.memToList m.forward a c).forward inX
          let atB: m.get b = Some d := (Map.memToList m.forward b d).forward inY
          let sameKey: a = b := BiMap.getInjective m a b c atA (rewrite same then atB)
          rewrite sameKey, same)
  let valuesDistinct: List.Distinct m.forward.values :=
    List.distinctMapOn Pair.snd m.forward.toList
      (List.distinctOfMap Pair.fst m.forward.toList (Map.keysDistinct m.forward))
      injective
  let sameMembers: ∀ (value: v) => value ∈ m.forward.values ↔ value ∈ m.backward.keys :=
    (value =>
      {
        forward = member =>
          match (Map.memValues m.forward value).forward member with
            | Witness key found =>
              (Map.memKeys m.backward value).backward
                (Map.containsOfGet m.backward value key ((m.agree key value).forward found)),
        backward = member =>
          match Map.getOfContains m.backward value ((Map.memKeys m.backward value).forward member) with
            | Witness key found =>
              (Map.memValues m.forward value).backward (Witness key ((m.agree key value).backward found))
      })
  let sameLength: List.length m.forward.values = List.length m.backward.keys :=
    List.lengthEqOfDistinctSameMembers m.forward.values m.backward.keys valuesDistinct
      (Map.keysDistinct m.backward)
      sameMembers
  calc m.backward.size
    _ = List.length m.backward.keys := Eq.flipped (Map.lengthKeys m.backward)
    _ = List.length m.forward.values := Eq.flipped sameLength
    _ = List.length (Map.toList m.forward) := List.lengthMap (Map.toList m.forward) Pair.snd
    _ = m.forward.size := Eq.flipped (Map.sizeToList m.forward)

--| The inverse has as many pairs.
theorem BiMap.sizeInverse ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v): m.inverse.size = m.size :=
  BiMap.sizeBackward m

-- insertNew

--| A key with no value is not contained.
theorem BiMap.containsFalseOfNone ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k)
    (missing: m.get key = None):
    m.contains key = False :=
  match ck: m.contains key with
    | False => byComputing
    | True => Void.impossible ((BiMap.containsReads m key).forward ck missing)

--| A value with no key is not contained.
theorem BiMap.containsValueFalseOfNone ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (value: v)
    (missing: m.keyOf value = None):
    m.containsValue value = False :=
  match ck: m.containsValue value with
    | False => byComputing
    | True => Void.impossible ((BiMap.containsValueReads m value).forward ck missing)

--| After a successful `insertNew`, the key and the value were free and the maps are the old ones with the pair inserted.
@[allow "conjunction-record"] -- a record type for these facts reads `result.forward`, and a `type` declaration is not inside `BiMap`'s home (`E-ABSTRACT`), so only a conjunction can state them here
theorem BiMap.insertNewSome ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k)
    (value: v) (result: BiMap k v)
    (inserted: m.insertNew key value = Some result):
    m.get key = None
      ∧ m.keyOf value = None
      ∧ result.forward = m.forward.insert key value
      ∧ result.backward = m.backward.insert value key :=
  BiMap.insertNewWalksSome m key value
    (m.forward.insertNew key value)
    (m.backward.insertNew value key)
    byComputing
    byComputing
    result
    inserted

--| After a successful `insertNew`, neither the key nor the value was contained.
theorem BiMap.insertNewFreshBoth ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k)
    (value: v) (result: BiMap k v)
    (inserted: m.insertNew key value = Some result):
    m.contains key = False ∧ m.containsValue value = False :=
  (match
    | Both freshKey (Both freshValue rest) =>
      Both (BiMap.containsFalseOfNone m key freshKey) (BiMap.containsValueFalseOfNone m value freshValue))
    (BiMap.insertNewSome m key value result inserted)

--| After a successful `insertNew`, the key has the new value.
theorem BiMap.getInsertNew ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k)
    (value: v) (result: BiMap k v)
    (inserted: m.insertNew key value = Some result):
    result.get key = Some value :=
  match BiMap.insertNewSome m key value result inserted with
    | Both freshKey (Both freshValue (Both forwardIs backwardIs)) =>
      rewrite BiMap.getEq result key, forwardIs then Map.getInsert key value m.forward

--| After a successful `insertNew`, the key has the new value.
theorem BiMap.getInsertNewOther ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k)
    (value: v) (result: BiMap k v)
    (inserted: m.insertNew key value = Some result) (other: k)
    (ne: other ≠ key):
    result.get other = m.get other :=
  match BiMap.insertNewSome m key value result inserted with
    | Both freshKey (Both freshValue (Both forwardIs backwardIs)) =>
      rewrite BiMap.getEq result other, forwardIs, BiMap.getEq m other then
        Map.getInsertOther key value other ne m.forward

--| After a successful `insertNew`, the value has the new key.
theorem BiMap.keyOfInsertNew ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k)
    (value: v) (result: BiMap k v)
    (inserted: m.insertNew key value = Some result):
    result.keyOf value = Some key :=
  match BiMap.insertNewSome m key value result inserted with
    | Both freshKey (Both freshValue (Both forwardIs backwardIs)) =>
      rewrite BiMap.keyOfEq result value, backwardIs then Map.getInsert value key m.backward

--| After a successful `insertNew`, the value has the new key.
theorem BiMap.keyOfInsertNewOther ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k)
    (value: v) (result: BiMap k v)
    (inserted: m.insertNew key value = Some result) (other: v)
    (ne: other ≠ value):
    result.keyOf other = m.keyOf other :=
  match BiMap.insertNewSome m key value result inserted with
    | Both freshKey (Both freshValue (Both forwardIs backwardIs)) =>
      rewrite BiMap.keyOfEq result other, backwardIs, BiMap.keyOfEq m other then
        Map.getInsertOther value key other ne m.backward

--| A successful `insertNew` adds one pair.
theorem BiMap.sizeInsertNew ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k)
    (value: v) (result: BiMap k v)
    (inserted: m.insertNew key value = Some result):
    result.size = m.size + 1 :=
  match BiMap.insertNewSome m key value result inserted with
    | Both freshKey (Both freshValue (Both forwardIs backwardIs)) =>
      let sized: result.size = Map.size (Map.insert m.forward key value) := rewrite forwardIs
      rewrite sized, Map.sizeInsert m.forward key value, BiMap.containsFalseOfNone m key freshKey

--| A fresh pair is always taken.
theorem BiMap.insertNewFresh ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v)
    (freshKey: m.contains key = False)
    (freshValue: m.containsValue value = False):
    (m.insertNew key value).isSome = True :=
  BiMap.insertNewWalksFresh m key value
    (m.forward.insertNew key value)
    (m.backward.insertNew value key)
    byComputing
    byComputing
    (BiMap.mapInsertNewIsSome m.forward key value (match g: Map.get m.forward key with | None => byComputing))
    (BiMap.mapInsertNewIsSome m.backward value key (match g: Map.get m.backward value with | None => byComputing))

--| `insertNew` refuses exactly when the key or the value is taken.
theorem BiMap.insertNewNone ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v):
    m.insertNew key value = None ↔ (key ∈ m ∨ m.containsValue value = True) :=
  {
    forward = refused =>
      match ck: m.contains key with
        | True => Inl byComputing
        | False =>
          match cv: m.containsValue value with
            | True => Inr byComputing
            | False =>
              let fresh := BiMap.insertNewFresh m key value ck cv
              Void.impossible (Bool.falseNotTrue (rewrite refused at fresh then fresh)),
    backward = taken =>
      match r: m.insertNew key value with
        | None => byComputing
        | Some result =>
          match BiMap.insertNewFreshBoth m key value result r with
            | Both freshKey freshValue =>
              match taken with
                | Inl c => Void.impossible (Bool.trueNotFalse (Eq.trans c.flipped freshKey))
                | Inr c => Void.impossible (Bool.trueNotFalse (Eq.trans c.flipped freshValue))
  }

-- remove

--| `remove` after the lookup, so a proof can split on its result.
def BiMap.removeFrom [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k):
    (a: Option v) → m.forward.get key = a → BiMap k v
  | None, _ => m
  | Some value, bound => {
    forward = m.forward.remove key,
    backward = m.backward.remove value,
    agree = BiMap.agreeRemove m.forward m.backward m.agree key value bound
  }

--| Without `key` and its value; the same bimap when `key` isn't bound ([`BiMap.getRemove`],
--| [`BiMap.getRemoveOther`], [`BiMap.keyOfRemove`], [`BiMap.removeAbsent`], [`BiMap.sizeRemove`]).
--| O(log n). Removing by value is `m.inverse.remove value |> .inverse`.
def BiMap.remove [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k): BiMap k v :=
  m.removeFrom key (m.forward.get key) byComputing

--| `removeFrom` either found nothing and changed nothing, or took the key and its value out of the two maps.
theorem BiMap.removeFromCases ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (a: Option v)
    (e: m.forward.get key = a):
    (a = None ∧ m.removeFrom key a e = m)
      ∨ (∃ (value: v) => a = Some value
        ∧ (m.removeFrom key a e).forward = m.forward.remove key
        ∧ (m.removeFrom key a e).backward = m.backward.remove value) :=
  match a with
    | None => Inl (Both byComputing byComputing)
    | Some value => Inr (Witness value (Both byComputing (Both byComputing byComputing)))

--| `remove` either found nothing and changed nothing, or took the key and its value out of the two maps.
theorem BiMap.removeCases ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k):
    (m.get key = None ∧ m.remove key = m)
      ∨ (∃ (value: v) => m.get key = Some value
        ∧ (m.remove key).forward = m.forward.remove key
        ∧ (m.remove key).backward = m.backward.remove value) :=
  BiMap.removeFromCases m key (m.forward.get key) byComputing

--| A removed key has no value.
theorem BiMap.getRemove ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k):
    (m.remove key).get key = None :=
  match BiMap.removeCases m key with
    | Inl (Both missing same) => rewrite same then missing
    | Inr (Witness value (Both found (Both forwardIs backwardIs))) =>
      rewrite BiMap.getEq (m.remove key) key, forwardIs then Map.getRemove m.forward key

--| A removed key has no value.
theorem BiMap.getRemoveOther ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key other: k)
    (ne: other ≠ key):
    (m.remove key).get other = m.get other :=
  match BiMap.removeCases m key with
    | Inl (Both missing same) => rewrite same
    | Inr (Witness value (Both found (Both forwardIs backwardIs))) =>
      rewrite BiMap.getEq (m.remove key) other, forwardIs, BiMap.getEq m other then
        Map.getRemoveOther m.forward key other ne

--| `keyOfRemove`, after the lookup of the removed key.
theorem BiMap.keyOfRemoveFrom ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k)
    (value: v) (a: Option v)
    (e: m.forward.get key = a):
    (m.removeFrom key a e).keyOf value = (if a = Some value then None else m.keyOf value) :=
  match a with
    | None => byComputing
    | Some old =>
      match same: old == value with
        | True => rewrite <- DecEq.sound same then Map.getRemove m.backward old
        | False => Map.getRemoveOther m.backward old value (e => DecEq.soundFalse old value same e.flipped)

--| Removing `key` takes away the value it was bound to, and no other value's key.
theorem BiMap.keyOfRemove ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k) (value: v):
    (m.remove key).keyOf value = (if m.get key = Some value then None else m.keyOf value) :=
  BiMap.keyOfRemoveFrom m key value (m.forward.get key) byComputing

--| Removing a key that isn't there changes nothing.
theorem BiMap.removeAbsent ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k)
    (absent: m.contains key = False):
    m.remove key = m :=
  match BiMap.removeCases m key with
    | Inl (Both missing same) => same
    | Inr (Witness value (Both found rest)) =>
      Void.impossible (Bool.trueNotFalse (Eq.trans (Map.containsOfGet m.forward key value found).flipped absent))

--| Removing takes one pair away if the key is bound.
theorem BiMap.sizeRemove ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (key: k):
    (m.remove key).size = (if key ∈ m then m.size - 1 else m.size) :=
  match BiMap.removeCases m key with
    | Inl (Both missing same) => rewrite same, BiMap.containsFalseOfNone m key missing
    | Inr (Witness value (Both found (Both forwardIs backwardIs))) =>
      let sized: (m.remove key).size = Map.size (Map.remove m.forward key) := rewrite forwardIs
      rewrite sized, Map.sizeRemove m.forward key

-- fromList

--| `insertNew` over the pairs in order, `None` as soon as one is refused.
def BiMap.insertAll [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v):
    (pairs: List (k, v)) → Option (BiMap k v)
  | [] => Some m
  | [(key, value), ..rest] => (m.insertNew key value).flatMap (next => BiMap.insertAll next rest)

--| `Some` of the bimap of the pairs, or `None` when two pairs share a key or a value (equal pairs
--| included): `insertNew` over the list ([`BiMap.fromListNone`], [`BiMap.getFromList`],
--| [`BiMap.sizeFromList`]).
def BiMap.fromList [auto ordKey: Ord k] [auto ordValue: Ord v] (pairs: List (k, v)): Option (BiMap k v) :=
  BiMap.insertAll BiMap.empty pairs

--| `BiMap.fromList` with the list first, so `pairs.toBiMap` reads as a method.
def List.toBiMap [auto ordKey: Ord k] [auto ordValue: Ord v] (pairs: List (k, v)): Option (BiMap k v) :=
  BiMap.fromList pairs

--| `insertAll` after the first `insertNew`: that one gave `Some`, and the rest were added to its result.
theorem BiMap.insertAllAfter ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (rest: List (k, v))
    (r: BiMap k v) (o: Option (BiMap k v))
    (built: o.flatMap (next => BiMap.insertAll next rest) = Some r):
    ∃ (next: BiMap k v) => o = Some next ∧ BiMap.insertAll next rest = Some r :=
  match o with | Some next => Witness next (Both byComputing built)

--| What `insertAll` needs of `m` and the pairs: keys and values each without repeats and not yet in `m`.
def BiMap.Fits [auto ordKey: Ord k] [auto ordValue: Ord v] (m: BiMap k v) (pairs: List (k, v)): Prop :=
  (List.Distinct (pairs.map Pair.fst) ∧ ∀ (x ∈ pairs.map Pair.fst) => m.get x = None)
    ∧ (List.Distinct (pairs.map Pair.snd) ∧ ∀ (y ∈ pairs.map Pair.snd) => m.keyOf y = None)

--| If the pair went in and the rest fit the result, the pair and the rest fit.
theorem BiMap.fitsStep ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m next: BiMap k v) (key: k)
    (value: v) (rest: List (k, v))
    (inserted: m.insertNew key value = Some next)
    (fits: BiMap.Fits next rest):
    BiMap.Fits m [(key, value), ..rest] :=
  match BiMap.insertNewSome m key value next inserted, fits with
    | Both freshKey (Both freshValue moved), Both (Both dk fk) (Both dv fv) =>
      let notKey: key ∉ rest.map Pair.fst := inRest =>
        Option.noneNotSome value (Eq.trans (fk key inRest).flipped (BiMap.getInsertNew m key value next inserted))
      let notValue: value ∉ rest.map Pair.snd := inRest =>
        Option.noneNotSome key (Eq.trans (fv value inRest).flipped (BiMap.keyOfInsertNew m key value next inserted))
      Both
        (Both (Both notKey dk) (x mem =>
          match mem with
            | Inl same => rewrite <- same then freshKey
            | Inr inRest =>
              Eq.trans
                (BiMap.getInsertNewOther m key value next inserted x (same => notKey (rewrite same at inRest))).flipped
                (fk x inRest)))
        (Both (Both notValue dv) (y mem =>
          match mem with
            | Inl same => rewrite <- same then freshValue
            | Inr inRest =>
              Eq.trans
                (BiMap.keyOfInsertNewOther m key value next inserted y (same =>
                  notValue (rewrite same at inRest))).flipped
                (fv y inRest)))

--| If the pair went in and the pair and the rest fit, the rest fit the result.
theorem BiMap.fitsRest ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m next: BiMap k v) (key: k)
    (value: v) (rest: List (k, v))
    (inserted: m.insertNew key value = Some next)
    (fits: BiMap.Fits m [(key, value), ..rest]):
    BiMap.Fits next rest :=
  match fits with
    | Both (Both (Both notKey dk) fk) (Both (Both notValue dv) fv) =>
      Both
        (Both dk (x inRest =>
          rewrite BiMap.getInsertNewOther m key value next inserted x (same => notKey (rewrite same at inRest)) then
            fk x (Inr inRest)))
        (Both dv (y inRest =>
          rewrite BiMap.keyOfInsertNewOther m key value next inserted y (same => notValue (rewrite same at inRest)) then
            fv y (Inr inRest)))

--| `insertAll` succeeding means the pairs fit.
theorem BiMap.insertAllFits ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (pairs: List (k, v)) (m r: BiMap k v)
    (built: BiMap.insertAll m pairs = Some r):
    BiMap.Fits m pairs :=
  match pairs with
    | [] => Both (Both Trivial (x mem => mem.impossible)) (Both Trivial (y mem => mem.impossible))
    | [(key, value), ..rest] =>
      match BiMap.insertAllAfter rest r (m.insertNew key value) built with
        | Witness next (Both inserted built2) =>
          BiMap.fitsStep m next key value rest inserted (BiMap.insertAllFits rest next r built2)

--| Pairs that fit are all added.
theorem BiMap.insertAllSome ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (pairs: List (k, v)) (m: BiMap k v)
    (fits: BiMap.Fits m pairs):
    (BiMap.insertAll m pairs).isSome = True :=
  match pairs with
    | [] => byComputing
    | [(key, value), ..rest] =>
      match fits with
        | Both (Both (Both notKey dk) fk) (Both (Both notValue dv) fv) =>
          let fresh: (m.insertNew key value).isSome = True :=
            BiMap.insertNewFresh m key value
              (BiMap.containsFalseOfNone m key (fk key (Inl byComputing)))
              (BiMap.containsValueFalseOfNone m value (fv value (Inl byComputing)))
          match (Option.isSomeReads (m.insertNew key value)).forward fresh with
            | Witness next inserted =>
              rewrite inserted then BiMap.insertAllSome rest next (BiMap.fitsRest m next key value rest inserted fits)

--| After a successful `insertNew`, a key has a value if it did, or if it is the new pair's.
theorem BiMap.insertNewGet ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (m next: BiMap k v) (key: k) (value: v)
    (inserted: m.insertNew key value = Some next)
    (a: k) (b: v):
    next.get a = Some b ↔ (m.get a = Some b ∨ (a = key ∧ b = value)) :=
  match same: a == key with
    | True =>
      match BiMap.insertNewSome m key value next inserted with
        | Both freshKey rest =>
          rewrite DecEq.sound same then
            {
              forward = h =>
                Inr
                  (Both byComputing
                    (Eq.flipped
                      (Option.someInjective (Eq.trans (BiMap.getInsertNew m key value next inserted).flipped h)))),
              backward = match
                | Inl c => Void.impossible (Option.noneNotSome b (Eq.trans freshKey.flipped c))
                | Inr (Both ea eb) => rewrite eb then BiMap.getInsertNew m key value next inserted
            }
    | False =>
      let ne: a ≠ key := DecEq.soundFalse a key same
      rewrite BiMap.getInsertNewOther m key value next inserted a ne then
        {
          forward = h => Inl h,
          backward = match
            | Inl c => c
            | Inr (Both ea eb) => Void.impossible (ne ea)
        }

--| `insertAll` binds what `m` bound and what the pairs give.
theorem BiMap.insertAllGet ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (pairs: List (k, v)) (m r: BiMap k v)
    (built: BiMap.insertAll m pairs = Some r)
    (a: k) (b: v):
    r.get a = Some b ↔ (m.get a = Some b ∨ (a, b) ∈ pairs) :=
  match pairs with
    | [] =>
      rewrite <- Option.someInjective built then
        {
          forward = h => Inl h,
          backward = match
            | Inl c => c
            | Inr mem => mem.impossible
        }
    | [(key, value), ..rest] =>
      match BiMap.insertAllAfter rest r (m.insertNew key value) built with
        | Witness next (Both inserted built2) =>
          let ih := BiMap.insertAllGet rest next r built2 a b
          let step := BiMap.insertNewGet m next key value inserted a b
          {
            forward = h =>
              match ih.forward h with
                | Inl atNext =>
                  match step.forward atNext with
                    | Inl c => Inl c
                    | Inr (Both ea eb) => Inr (Inl (rewrite ea, eb))
                | Inr inRest => Inr (Inr inRest),
            backward = match
              | Inl c => ih.backward (Inl (step.backward (Inl c)))
              | Inr (Inl head) =>
                ih.backward
                  (Inl
                    (step.backward
                      (Inr (Both (Eq.flipped (Eq.cong Pair.fst head)) (Eq.flipped (Eq.cong Pair.snd head))))))
              | Inr (Inr inRest) => ih.backward (Inr inRest)
          }

--| `insertAll` adds as many pairs as the list has.
theorem BiMap.insertAllSize ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (pairs: List (k, v)) (m r: BiMap k v)
    (built: BiMap.insertAll m pairs = Some r):
    r.size = m.size + pairs.length :=
  match pairs with
    | [] => rewrite <- Option.someInjective built then arithmetic
    | [(key, value), ..rest] =>
      match BiMap.insertAllAfter rest r (m.insertNew key value) built with
        | Witness next (Both inserted built2) =>
          arithmetic [BiMap.insertAllSize rest next r built2, BiMap.sizeInsertNew m key value next inserted]

--| `fromList` refuses exactly when the keys or the values have a repeat.
theorem BiMap.fromListNone ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (pairs: List (k, v)):
    BiMap.fromList pairs = None ↔ (¬(pairs.map Pair.fst).Distinct ∨ ¬(pairs.map Pair.snd).Distinct) :=
  {
    forward = refused =>
      match dk: List.isDistinct (pairs.map Pair.fst) with
        | False => Inl ((List.isDistinctReadsFalse (pairs.map Pair.fst)).forward dk)
        | True =>
          match dv: List.isDistinct (pairs.map Pair.snd) with
            | False => Inr ((List.isDistinctReadsFalse (pairs.map Pair.snd)).forward dv)
            | True =>
              let fits: BiMap.Fits (BiMap.empty: BiMap k v) pairs :=
                Both
                  (Both ((List.isDistinctIff (pairs.map Pair.fst)).forward dk) (x mem => byComputing))
                  (Both ((List.isDistinctIff (pairs.map Pair.snd)).forward dv) (y mem => byComputing))
              let some: (BiMap.fromList pairs).isSome = True := BiMap.insertAllSome pairs BiMap.empty fits
              Void.impossible (Bool.falseNotTrue (rewrite refused at some then some)),
    backward = repeated =>
      match built: BiMap.fromList pairs with
        | None => byComputing
        | Some result =>
          match BiMap.insertAllFits pairs BiMap.empty result built with
            | Both (Both dk fk) (Both dv fv) =>
              match repeated with
                | Inl no => Void.impossible (no dk)
                | Inr no => Void.impossible (no dv)
  }

--| The pairs `fromList` keeps are the list's.
theorem BiMap.getFromList ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (pairs: List (k, v)) (m: BiMap k v)
    (built: BiMap.fromList pairs = Some m)
    (key: k) (value: v):
    m.get key = Some value ↔ (key, value) ∈ pairs :=
  {
    forward = h =>
      match (BiMap.insertAllGet pairs BiMap.empty m built key value).forward h with
        | Inl c => Void.impossible (Option.noneNotSome value c)
        | Inr mem => mem,
    backward = mem => (BiMap.insertAllGet pairs BiMap.empty m built key value).backward (Inr mem)
  }

--| `fromList` keeps every pair.
theorem BiMap.sizeFromList ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (pairs: List (k, v)) (m: BiMap k v)
    (built: BiMap.fromList pairs = Some m):
    m.size = pairs.length :=
  arithmetic [BiMap.insertAllSize pairs BiMap.empty m built]

--| `pairs.toBiMap` is `BiMap.fromList pairs`.
theorem BiMap.toBiMapFromList ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (pairs: List (k, v)):
    pairs.toBiMap = BiMap.fromList pairs :=
  byComputing

-- Equality and printing

--| Bimaps with the same forward map are equal.
theorem BiMap.sameForward ∀ [auto ordKey: Ord k] [auto ordValue: Ord v] (a b: BiMap k v)
    (same: a.toMap = b.toMap):
    a = b :=
  BiMap.ext a b (key => Eq.cong (m => Map.get m key) same)

--| `==`: the same pairs, decided by comparing the forward maps.
def BiMap.decEq (a b: BiMap k v [ordKey := ok] [ordValue := ov]): Decidable (a = b) :=
  Decidable.elim (Map.decEq a.toMap b.toMap) (same => Decidable.yes (BiMap.sameForward a b same)) (differ =>
    Decidable.no (same => differ (Eq.cong BiMap.toMap same)))

--| `==` on bimaps: the same pairs ([`BiMap.ext`]).
instance BiMap.instDecEq: DecEq (BiMap k v [ordKey := ok] [ordValue := ov]) := { decide = BiMap.decEq }

--| `BiMap.fromList [(1, "a"), (2, "b")]`: the pairs in key order, as source, whatever the ordering.
instance BiMap.instShow [auto showK: Show k] [auto showV: Show v]: Show (BiMap k v [ordKey := ok] [ordValue := ov]) :=
  Show.fromText (m =>
    Text.append "BiMap.fromList "
      (Show.list (p => Pair.showWith (x => Show.toSource x) (y => Show.toSource y) p) (BiMap.toList m)))

def BiMap.example: BiMap Nat Text := (BiMap.fromList [(1, "a"), (2, "b"), (3, "c")]).getOrElse BiMap.empty

test "bimap: get and keyOf" :=
  BiMap.example.get 2 == Some "b"
    && BiMap.example.keyOf "c" == Some 3
    && BiMap.example.get 9 == None
    && BiMap.example.keyOf "z" == None
test "bimap: contains, containsValue" :=
  BiMap.example.contains 1
    && !BiMap.example.contains 7
    && BiMap.example.containsValue "a"
    && !BiMap.example.containsValue "q"
test "bimap: size, isEmpty" :=
  BiMap.example.size == 3 && !BiMap.example.isEmpty && (BiMap.empty: BiMap Nat Text).isEmpty
test "bimap: toList, toMap" :=
  BiMap.example.toList == [(1, "a"), (2, "b"), (3, "c")] && BiMap.example.toMap.get 2 == Some "b"
test "bimap: inverse" :=
  BiMap.example.inverse.get "b" == Some 2
    && BiMap.example.inverse.keyOf 3 == Some "c"
    && BiMap.example.inverse.inverse == BiMap.example
test "bimap: insertNew a fresh pair" := (BiMap.example.insertNew 4 "d").map (m => m.size) == Some 4
test "bimap: insertNew refuses a taken key" := !(BiMap.example.insertNew 1 "z").isSome
test "bimap: insertNew refuses a taken value" := !(BiMap.example.insertNew 7 "a").isSome
test "bimap: insertNew refuses the pair that is already there" := !(BiMap.example.insertNew 1 "a").isSome
test "bimap: remove" :=
  (BiMap.example.remove 2).toList == [(1, "a"), (3, "c")] && (BiMap.example.remove 2).keyOf "b" == None
test "bimap: remove of an absent key" := BiMap.example.remove 9 == BiMap.example
test "bimap: singleton" := (BiMap.singleton 1 "a").get 1 == Some "a" && (BiMap.singleton 1 "a").keyOf "a" == Some 1
test "bimap: fromList refuses a repeated key" := !(BiMap.fromList [(1, "a"), (1, "b")]).isSome
test "bimap: fromList refuses a repeated value" := !(BiMap.fromList [(1, "a"), (2, "a")]).isSome
test "bimap: fromList refuses equal pairs" := !(BiMap.fromList [(1, "a"), (1, "a")]).isSome
test "bimap: fromList of nothing" := (([]: List (Nat, Text)).toBiMap).map (m => m.size) == Some 0
test "bimap: equal whichever way it was built" :=
  BiMap.fromList [(1, "a"), (2, "b")] == BiMap.fromList [(2, "b"), (1, "a")]
test "bimap: show" := "${BiMap.example}" == "BiMap.fromList [(1, \"a\"), (2, \"b\"), (3, \"c\")]"
