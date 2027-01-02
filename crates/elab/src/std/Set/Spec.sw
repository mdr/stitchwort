--| What each set operation does to the keys, from `Map`'s (std/Map/Map.sw),
--| and [`Set.ext`]: sets with the same keys are equal, whatever order the keys
--| were inserted in (a set's map is a quotient).
-- (docs/proposals/map-equality.md §8)

import Std (Eq)

--| What the operations do to the keys in order.

theorem Set.toListInsert ∀ [auto ord: Ord k] (s: Set k) (key: k):
    Set.toList (Set.insert s key) = List.map (Map.Spec.insert key () (Map.toList s.items)) Pair.fst :=
  Eq.cong (.map Pair.fst) (Map.toListInsert s.items key ())

theorem Set.toListRemove ∀ [auto ord: Ord k] (s: Set k) (key: k):
    Set.toList (Set.remove s key) = List.map (Map.Spec.remove key (Map.toList s.items)) Pair.fst :=
  Eq.cong (.map Pair.fst) (Map.toListRemove s.items key)

theorem Set.sizeToList ∀ (s: Set k [ord := o]): Set.size s = List.length (Set.toList s) :=
  Eq.trans (Map.sizeToList s.items) (Eq.flipped (List.lengthMap (Map.toList s.items) Pair.fst))

--| Whether an option has a value: how `Set.contains` reads what `Map.get` finds.
-- `contains` is `get` finding `()`, so the same `contains` everywhere means
-- the same keys.
def Set.present: (option: Option ()) → Bool
  | Some _ => True
  | None => False

theorem Set.containsPresent ∀ [auto ord: Ord k] (key: k) (m: Map k ()):
    Map.contains m key = Set.present (Map.get m key) :=
  match c: Map.get m key with | None | Some _ => byComputing

theorem Set.presentInjective ∀ (x y: Option ()) (h: Set.present x = Set.present y): x = y := match x, y with
  | None, None => byComputing
  | Some u, Some w => Eq.cong Some (Set.unitEq u w)

theorem Set.ext ∀ [auto ord: Ord k] (s t: Set k) (h: ∀ (key: k) => Set.contains s key = (key ∈ t)): s = t :=
  match s, t with
    | { items = m }, { items = n } =>
      Eq.cong
        (i => ({ items = i }: Set k))
        (Map.ext m n (key =>
          Set.presentInjective
            (Map.get m key)
            (Map.get n key)
            (calc Set.present (Map.get m key)
              _ = (key ∈ m) := (Set.containsPresent key m).flipped
              _ = (key ∈ n) := h key
              _ = Set.present (Map.get n key) := Set.containsPresent key n)))

-- Maps and sets

theorem Map.containsKeySet ∀ [auto ord: Ord k] (m: Map k v) (key: k): Set.contains (Map.keySet m) key = (key ∈ m) :=
  rewrite Map.getMap m key (value => ()) then match c: Map.get m key with | None | Some _ => byComputing

--| A map's set of keys has as many keys as the map has entries.
theorem Map.keySetSize ∀ [auto ord: Ord k] (m: Map k v): (Map.keySet m).size = m.size := calc (Map.keySet m).size
  _ = List.length (Map.toList (Map.map m (value => ()))) := Map.sizeToList (Map.map m (value => ()))
  _ = List.length (Map.Spec.mapValues (value => ()) (Map.toList m)) := rewrite Map.toListMap (value => ()) m
  _ = List.length (Map.toList m) := Map.Spec.lengthMapValues (value => ()) (Map.toList m)
  _ = m.size := (Map.sizeToList m).flipped

theorem Map.getFromKeys ∀ [auto ord: Ord k] (ks: Set k) (f: k → v) (key: k):
    Map.get (Map.fromKeys ks f) key = (if key ∈ ks then Some (f key) else None) :=
  rewrite Map.getMapWithKey ks.items key (key2 u => f key2) then
    match c: Map.get ks.items key with | None | Some _ => byComputing

theorem Map.getRemoveAll ∀ [auto ord: Ord k] (m: Map k v) (ks: Set k) (key: k):
    Map.get (Map.removeAll m ks) key = (if key ∈ ks then None else Map.get m key) :=
  rewrite Map.getFilter m key (key2 value => key2 ∉ ks) then
    match c: Set.contains ks key with
      | True | False =>
        match d: Map.get m key with
          | None | Some _ => byComputing

theorem Map.getKeepOnly ∀ [auto ord: Ord k] (m: Map k v) (ks: Set k) (key: k):
    Map.get (Map.keepOnly m ks) key = (if key ∈ ks then Map.get m key else None) :=
  rewrite Map.getFilter m key (key2 value => key2 ∈ ks) then
    match c: Set.contains ks key with
      | True | False =>
        match d: Map.get m key with
          | None | Some _ => byComputing

-- The smallest and largest keys, and what `contains` says about each
-- operation

theorem Set.minToList ∀ (s: Set k [ord := o]): Set.min s = List.head (Set.toList s) :=
  rewrite Map.minToList s.items then match c: Map.toList s.items with | [] | [_, .._] => byComputing

theorem Set.maxToList ∀ (s: Set k [ord := o]): Set.max s = List.last (Set.toList s) :=
  rewrite Map.maxToList s.items then Set.lastMapFst (Map.toList s.items)

--| The smallest key is in the set.
theorem Set.containsMin ∀ [auto ord: Ord k] (s: Set k) (least: k) (found: Set.min s = Some least): least ∈ s :=
  match entries: Map.toList s.items with
    | [] => Void.impossible (Option.someNotNone least (Eq.trans found.flipped (rewrite Map.minToList s.items, entries)))
    | [entry, ..rest] =>
      let first: Set.min s = Some entry.fst := rewrite Map.minToList s.items, entries
      Map.containsOfMemToList s.items least entry
        (rewrite entries then Inl byComputing)
        (Option.someInjective (Eq.trans first.flipped found))

--| The smallest key is at most every key of the set.
theorem Set.minLeast ∀ [auto ord: Ord k] (s: Set k) (least: k)
    (found: Set.min s = Some least) (key: k)
    (there: key ∈ s):
    least <= key :=
  match entries: Map.toList s.items with
    | [] => Void.impossible (Option.someNotNone least (Eq.trans found.flipped (rewrite Map.minToList s.items, entries)))
    | [(first, unit), ..rest] =>
      let isMin: Set.min s = Some first := rewrite Map.minToList s.items, entries
      let same: first = least := Option.someInjective (Eq.trans isMin.flipped found)
      let member := Map.memKeysOfContains s.items key there
      rewrite entries at member then
        match member with
          | Inl here => rewrite <- same, <- here then Ord.leRefl first
          | Inr later =>
            let sorted := Map.toListSorted s.items
            rewrite entries at sorted then
              let (Both bottom ascending) := sorted
              let above := Map.Spec.keysAbove ord key (Some first) rest ascending later
              rewrite <- same then Ord.lessLe first key (ord.lessThanOf first key above)

--| A set holding a key has a smallest one.
theorem Set.minOfContains ∀ [auto ord: Ord k] (s: Set k) (key: k)
    (there: key ∈ s):
    ∃ (least: k) => Set.min s = Some least :=
  match least: Set.min s with
    | Some smallest => Witness smallest byComputing
    | None => Void.impossible (Bool.falseNotTrue (Eq.trans (Set.missingOfMinNone s least key).flipped there))

--| `popMin` is `min` and `remove` together.
theorem Set.popMinSpec ∀ [auto ord: Ord k] (s: Set k):
    Set.popMin s = Option.map (Set.min s) (key => (key, Set.remove s key)) :=
  rewrite Map.popMinSpec s.items then match Map.min s.items with | None | Some _ => byComputing

--| What `popMin` finds: the smallest key, and the set without it.
theorem Set.popMinSome ∀ [auto ord: Ord k] (s: Set k) (key: k) (rest: Set k)
    (found: Set.popMin s = Some (key, rest)):
    (Set.min s = Some key) ∧ (rest = Set.remove s key) :=
  let spec := Set.popMinSpec s
  match least: Set.min s with
    | None => Void.impossible (Option.noneNotSome (key, rest) (Eq.trans spec.flipped found))
    | Some smallest =>
      let pairs: (smallest, Set.remove s smallest) = (key, rest) := Option.someInjective (Eq.trans spec.flipped found)
      rewrite <- Eq.cong Pair.fst pairs, <- Eq.cong Pair.snd pairs then Both byComputing byComputing

--| What `popMin` leaves still has every other key it had.
theorem Set.memPopMinRestIntro ∀ [auto ord: Ord k] (s rest: Set k) (least key: k)
    (popped: s.popMin = Some (least, rest))
    (member: key ∈ s)
    (other: key ≠ least):
    key ∈ rest :=
  let (_, same) := Set.popMinSome s least rest popped
  rewrite same, Set.containsRemoveOther s least key other then member

--| `popMin` finds nothing only in an empty set.
theorem Set.popMinNone ∀ [auto ord: Ord k] (s: Set k) (found: Set.popMin s = None): Set.min s = None :=
  let spec := Set.popMinSpec s
  match least: Set.min s with
    | None => byComputing
    | Some smallest => Void.impossible (Option.someNotNone _ (Eq.trans spec.flipped found))

--| What `popMin` leaves is one smaller.
theorem Set.sizePopMin ∀ [auto ord: Ord k] (s: Set k) (key: k) (rest: Set k)
    (found: Set.popMin s = Some (key, rest)):
    Set.size rest < Set.size s :=
  let (Both least restIs) := Set.popMinSome s key rest found
  let present := Set.containsMin s key least
  rewrite restIs, Set.sizeRemovePresent s key present then arithmetic [Set.sizePositive s key present]

--| A set with no smallest key holds nothing.
theorem Set.missingOfMinNone ∀ [auto ord: Ord k] (s: Set k)
    (empty: Set.min s = None) (key: k):
    Set.contains s key = False :=
  match there: Set.contains s key with
    | False => byComputing
    | True =>
      let member := Map.memKeysOfContains s.items key there
      match entries: Map.toList s.items with
        | [entry, ..rest] =>
          let first: Set.min s = Some entry.fst := rewrite Map.minToList s.items, entries
          Void.impossible (Option.someNotNone entry.fst (Eq.trans first.flipped empty))

--| What's left after removing a key was there before.
theorem Set.containsOfRemove ∀ [auto ord: Ord k] (s: Set k) (key other: k)
    (there: other ∈ Set.remove s key):
    other ∈ s :=
  match same: other == key with
    | True =>
      let moved := Eq.cong (found => Set.contains (Set.remove s key) found) same.read.flipped
      Void.impossible
        (Bool.falseNotTrue
          (calc False
            _ = (key ∈ Set.remove s key) := (Set.containsRemove s key).flipped
            _ = (other ∈ Set.remove s key) := moved
            _ = True := there))
    | False => Eq.trans (Eq.flipped (Set.containsRemoveOther s key other same.read)) there

theorem Set.lastMapFst ∀ (xs: List (k, ())): Option.map (List.last xs) Pair.fst = List.last (List.map xs Pair.fst) :=
  match xs with
    | [] | [_] => byComputing
    | [e, f, ..rest] => Set.lastMapFst [f, ..rest]

--| What `below` finds: a member below `key`, and no member between the two.
theorem Set.belowSome ∀ [auto ord: Ord k] (s: Set k) (key found: k)
    (h: Set.below s key = Some found):
    (found ∈ s) ∧ ((found < key) ∧ (∀ (other: k) => found < other → other < key → Set.contains s other = False)) :=
  match below: Map.below s.items key with
    | Some (nearest, unit) =>
      rewrite <- Option.someInjective h then
        match Map.belowSome s.items key nearest unit below with
          | Both got rest => Both (Map.containsOfGet s.items nearest unit got) rest

--| When `below` finds nothing, no member is below `key`.
theorem Set.belowNone ∀ [auto ord: Ord k] (s: Set k) (key: k)
    (h: Set.below s key = None) (other: k)
    (less: other < key):
    Set.contains s other = False :=
  match below: Map.below s.items key with | None => Map.belowNone s.items key below other less

--| What `above` finds: a member above `key`, and no member between the two.
theorem Set.aboveSome ∀ [auto ord: Ord k] (s: Set k) (key found: k)
    (h: Set.above s key = Some found):
    (found ∈ s) ∧ ((key < found) ∧ (∀ (other: k) => key < other → other < found → Set.contains s other = False)) :=
  match above: Map.above s.items key with
    | Some (nearest, unit) =>
      rewrite <- Option.someInjective h then
        match Map.aboveSome s.items key nearest unit above with
          | Both got rest => Both (Map.containsOfGet s.items nearest unit got) rest

--| When `above` finds nothing, no member is above `key`.
theorem Set.aboveNone ∀ [auto ord: Ord k] (s: Set k) (key: k)
    (h: Set.above s key = None) (other: k)
    (more: key < other):
    Set.contains s other = False :=
  match above: Map.above s.items key with | None => Map.aboveNone s.items key above other more

--| `above` finds a member at most any member above `key`: the nearest member up.
theorem Set.aboveLeOfContains ∀ [auto ord: Ord k] (s: Set k) (key other: k)
    (more: key < other)
    (there: other ∈ s):
    ∃ (found: k) => Set.above s key = Some found ∧ found ≤ other :=
  match above: Set.above s key with
    | None => Void.impossible (Bool.falseNotTrue (Eq.trans (Set.aboveNone s key above other more).flipped there))
    | Some found =>
      let (Both _ (Both _ between)) := Set.aboveSome s key found above
      Witness found (
        above,
        match order: Ord.compare found other with
          | Greater =>
            let flipped: Ord.compare other found = Less := rewrite order at ord.flip found other
            Void.impossible
              (Bool.falseNotTrue (Eq.trans (between other more (ord.lessThanOf other found flipped)).flipped there))
          | Equal => rewrite ord.equal found other order then Ord.leRefl other
          | Less => Ord.lessLe found other (ord.lessThanOf found other order)
      )

--| `below` finds a member at least any member below `key`: the nearest member down.
theorem Set.belowGeOfContains ∀ [auto ord: Ord k] (s: Set k) (key other: k)
    (less: other < key)
    (there: other ∈ s):
    ∃ (found: k) => Set.below s key = Some found ∧ other ≤ found :=
  match below: Set.below s key with
    | None => Void.impossible (Bool.falseNotTrue (Eq.trans (Set.belowNone s key below other less).flipped there))
    | Some found =>
      let (Both _ (Both _ between)) := Set.belowSome s key found below
      Witness found (
        below,
        match order: Ord.compare other found with
          | Greater =>
            let flipped: Ord.compare found other = Less := rewrite order at ord.flip other found
            Void.impossible
              (Bool.falseNotTrue (Eq.trans (between other (ord.lessThanOf found other flipped) less).flipped there))
          | Equal => rewrite ord.equal other found order then Ord.leRefl found
          | Less => Ord.lessLe other found (ord.lessThanOf other found order)
      )

theorem Set.containsRemove ∀ [auto ord: Ord k] (s: Set k) (key: k): Set.contains (Set.remove s key) key = False :=
  rewrite Map.getRemove s.items key

theorem Set.containsRemoveOther ∀ [auto ord: Ord k] (s: Set k) (key other: k)
    (ne: other ≠ key):
    Set.contains (Set.remove s key) other = (other ∈ s) :=
  rewrite Map.getRemoveOther s.items key other ne

--| Removing `key` keeps every other key that was there.
theorem Set.memRemoveIntro ∀ [auto ord: Ord k] (s: Set k) (key other: k)
    (ne: other ≠ key)
    (there: other ∈ s):
    other ∈ Set.remove s key :=
  rewrite Set.containsRemoveOther s key other ne then there

--| What is left after removing a key: the other keys that were there.
theorem Set.memRemove ∀ [auto ord: Ord k] [s: Set k] [key other: k]:
    other ∈ Set.remove s key ↔ other ∈ s ∧ other ≠ key :=
  {
    forward = held =>
      (Set.containsOfRemove s key other held, (same => (rewrite same, Set.containsRemove s key at held then cases))),
    backward = both => Set.memRemoveIntro s key other both.right both.left
  }

--| What `popMin` leaves holds the set's keys other than the least.
theorem Set.memPopMinRest ∀ [auto ord: Ord k] [s rest: Set k] [least key: k]
    (popped: s.popMin = Some (least, rest)):
    key ∈ rest ↔ key ∈ s ∧ key ≠ least :=
  {
    forward = held =>
      let (_, same) := Set.popMinSome s least rest popped
      Set.memRemove.forward (rewrite same at held then held),
    backward = both => Set.memPopMinRestIntro s rest least key popped both.left both.right
  }

--| Removing a key doesn't put a key that wasn't there into the set.
theorem Set.notMemRemove ∀ [auto ord: Ord k] (s: Set k) (key other: k) (missing: other ∉ s): other ∉ Set.remove s key :=
  held => missing (Set.containsOfRemove s key other held)

--| Removing the same key from both sets keeps the first a subset of the second.
theorem Set.subsetRemove ∀ [auto ord: Ord k] (s t: Set k) (key other: k)
    (within: s ⊆ t)
    (held: other ∈ Set.remove s key):
    other ∈ Set.remove t key :=
  match DecEq.split other key with
    | Inl same =>
      Void.impossible (Bool.falseNotTrue (Eq.trans (Set.containsRemove s key).flipped (rewrite same at held then held)))
    | Inr different =>
      rewrite Set.containsRemoveOther t key other different then
        within other (rewrite Set.containsRemoveOther s key other different at held then held)

theorem Set.containsUnion ∀ [auto ord: Ord k] (a: Set k) (key: k) (b: Set k):
    Set.contains (Set.union a b) key = (key ∈ a ∨ key ∈ b) :=
  rewrite Map.getUnion a.items key b.items then match c: Map.get a.items key with | None | Some _ => byComputing

theorem Set.containsFilter ∀ [auto ord: Ord k] (s: Set k) (key: k) (p: k → Bool):
    Set.contains (Set.filter s p) key = (key ∈ s ∧ p key) :=
  rewrite Map.getFilter s.items key (key2 u => p key2) then
    match c: Map.get s.items key with
      | None => byComputing
      | Some u =>
        match d: p key with
          | True | False => byComputing

theorem Set.containsIntersect ∀ [auto ord: Ord k] (a: Set k) (key: k) (b: Set k):
    Set.contains (Set.intersect a b) key = (key ∈ a ∧ key ∈ b) :=
  rewrite Map.getIntersectWith a.items key b.items (here there => ()) then
    match c: Map.get a.items key with
      | None => byComputing
      | Some u =>
        match d: Map.get b.items key with
          | None | Some _ => byComputing

theorem Set.containsDifference ∀ [auto ord: Ord k] (a: Set k) (key: k) (b: Set k):
    Set.contains (Set.difference a b) key = (key ∈ a ∧ key ∉ b) :=
  rewrite Map.getDifference a.items key b.items then
    match c: Map.get a.items key with
      | None => byComputing
      | Some u =>
        match d: Map.contains b.items key with
          | True | False => byComputing

theorem Set.containsInsertOther ∀ [auto ord: Ord k] (s: Set k) (key other: k)
    (ne: other ≠ key):
    Set.contains (Set.insert s key) other = (other ∈ s) :=
  rewrite Map.getInsertOther s.items key () other ne

--| `insertNew` is a `contains` and then an `insert`, in one walk.
theorem Set.insertNewEq ∀ [auto ord: Ord k] (set: Set k) (key: k):
    set.insertNew key = (if key ∈ set then None else Some (set.insert key)) :=
  let eq := Map.insertNewEq set.items key ()
  match g: Map.get set.items key with
    | None => rewrite eq
    | Some _ => rewrite eq

--| `insertNew` gives `None` exactly when the key was in the set.
theorem Set.insertNewNone ∀ [auto ord: Ord k] (set: Set k) (key: k): set.insertNew key = None ↔ key ∈ set :=
  rewrite Set.insertNewEq set key then
    match c: set.contains key with
      | True => { forward = none => byComputing, backward = present => byComputing }
      | False => {
        forward = none => (Option.noneNotSome (set.insert key) none.flipped).impossible,
        backward = present => (Bool.falseNotTrue present).impossible
      }

--| When `insertNew` gives a set, the key was not there and the set is the insert.
theorem Set.insertNewSome ∀ [auto ord: Ord k] (set: Set k) (key: k) (result: Set k)
    (found: set.insertNew key = Some result):
    result = set.insert key ∧ set.contains key = False :=
  rewrite Set.insertNewEq set key at found then
    match c: set.contains key with | False => Both (Option.someInjective found).flipped byComputing

--| A key that is not in the set is added by `insertNew`.
theorem Set.insertNewOfAbsent ∀ [auto ord: Ord k] (set: Set k) (key: k)
    (absent: set.contains key = False):
    set.insertNew key = Some (set.insert key) :=
  rewrite Set.insertNewEq set key, absent

-- What a set has, it still has after an insert, and a union has what
-- either side has.

--| What a set has, it still has after an insert.
theorem Set.containsInsertMono ∀ [auto ord: Ord k] (s: Set k) (key other: k) (h: other ∈ s): other ∈ Set.insert s key :=
  match e: other == key with
    | True => rewrite e.read then Set.containsInsert s key
    | False => rewrite Set.containsInsertOther s key other e.read then h

--| A union has what its first set has.
theorem Set.containsUnionLeft ∀ [auto ord: Ord k] (a b: Set k) (key: k) (h: key ∈ a): key ∈ Set.union a b :=
  rewrite Set.containsUnion a key b, h

--| A union has what its second set has.
theorem Set.containsUnionRight ∀ [auto ord: Ord k] (a b: Set k) (key: k) (h: key ∈ b): key ∈ Set.union a b :=
  rewrite Set.containsUnion a key b, h then Bool.orTrue (key ∈ a)

theorem Set.containsInsertMonoExample ∀ (s: Set Nat) (h: 2 ∈ s): 2 ∈ Set.union (Set.insert s 5) (Set.singleton 7) :=
  Set.containsUnionLeft (Set.insert s 5) (Set.singleton 7) 2 (Set.containsInsertMono s 5 2 h)

--| Inserting the list's keys:`key` is there if it was, or if the list has it.
theorem Set.containsFoldInsert ∀ [auto ord: Ord k] (s: Set k) (key: k) (xs: List k):
    Set.contains (List.foldLeft xs s (acc x => Set.insert acc x)) key
      = (key ∈ s ∨ List.any xs (x => Map.Spec.sameKey key x)) :=
  match xs with
    | [] =>
      match c: Set.contains s key with
        | True | False => byComputing
    | [x, ..rest] =>
      rewrite Set.containsFoldInsert (Set.insert s x) key rest then
        match e: Ord.compare key x with
          | Equal =>
            rewrite ord.equal key x e, Set.containsInsert s x then
              match c: Set.contains s x with
                | True | False => byComputing
          | Less =>
            rewrite Set.containsInsertOther s x key
              (Map.Spec.notEqualOfCompare key x (z => Ordering.lessNotEqual (Eq.trans e.flipped z)))
          | Greater =>
            rewrite Set.containsInsertOther s x key
              (Map.Spec.notEqualOfCompare key x (z => Ordering.greaterNotEqual (Eq.trans e.flipped z)))

theorem Set.containsFromList ∀ [auto ord: Ord k] (key: k) (xs: List k):
    Set.contains (Set.fromList xs) key = List.any xs (x => Map.Spec.sameKey key x) :=
  Set.containsFoldInsert Set.empty key xs

--| `contains` on a set built from a list is membership. This serves a fold that builds the set too:
--| `xs.foldLeft Set.empty Set.insert` is `Set.fromList xs` by computing.
theorem Set.containsFromListIff ∀ [auto ord: Ord k] (xs: List k) (key: k): (key ∈ Set.fromList xs) ↔ (key ∈ xs) := {
  forward = there =>
    let found: xs.any (x => Map.Spec.sameKey key x) := rewrite Set.containsFromList key xs at there then there
    let Witness x (Both member same) := found
    rewrite Map.Spec.sameKeySound key x same then member,
  backward = member =>
    rewrite Set.containsFromList key xs then
      Witness key (Both member (rewrite Map.Spec.sameKeyDecide key key then DecEq.refl key))
}

-- `isSubset`: every key of `a` is in `b`

--| `all`'s fold over a set's entries is `List.all` over them.
theorem Set.foldAll ∀ (q: k → Bool) (z: Bool) (xs: List (k, ())):
    Map.Spec.foldLeft (acc key unit => acc ∧ q key) z xs = (z ∧ List.all xs (e => q e.fst)) :=
  match z, xs with
    | True | False, [] => byComputing
    | z, [(kk, u), ..rest] => rewrite Set.foldAll q (z ∧ q kk) rest

theorem Set.allEntriesElim ∀ (q: k → Bool) (key: k) (xs: List (k, ()))
    (h: List.all xs (e => q e.fst) = True)
    (mem: (key, ()) ∈ xs):
    q key = True :=
  match xs with
    | [(kk, u), ..rest] =>
      match c: q kk with
        | True =>
          match mem with
            | Inl e => Eq.trans (Eq.cong q (Eq.cong Pair.fst e).flipped) c
            | Inr later => Set.allEntriesElim q key rest h later

theorem Set.allEntriesIntro ∀ (q: k → Bool) (xs: List (k, ()))
    (h: ∀ (key: k) => (key, ()) ∈ xs → q key = True):
    List.all xs (e => q e.fst) = True :=
  match xs with
    | [] => byComputing
    | [(kk, u), ..rest] =>
      rewrite h kk (Inl (Eq.cong (w => (kk, w)) (Set.unitEq u ()))) then
        Set.allEntriesIntro q rest (key mem => h key (Inr mem))

--| Whether every key of `a` is in `b` ([`Set.isSubsetReads`]). It is declared here, beside its reading, which needs the lemmas below.
def Set.isSubset [auto ord: Ord k] (a b: Set k): Bool := Set.all a (key => key ∈ b)

theorem Set.isSubsetToList ∀ [auto ord: Ord k] (a b: Set k):
    Set.isSubset a b = List.all (Map.toList a.items) (e => e.fst ∈ b) :=
  Map.allToList a.items (key unit => key ∈ b)

--| A set has `key` exactly when its map's entries have `(key, ())`.
theorem Set.containsToList ∀ [auto ord: Ord k] (s: Set k) (key: k): (key ∈ s) ↔ ((key, ()) ∈ Map.toList s.items) := {
  forward = h =>
    match c: Map.get s.items key with
      | Some u => (Map.memToList s.items key ()).backward (Eq.trans c (Eq.cong Some (Set.unitEq u ()))),
  backward = mem => rewrite (Map.memToList s.items key ()).forward mem
}

--| A `Set.any` is true when a member passes.
theorem Set.anyOfMem ∀ [auto ord: Ord k] (s: Set k) (p: k → Bool) (x: k)
    (held: x ∈ s)
    (passes: p x = True):
    s.any p = True :=
  rewrite Map.anyToList s.items (key unit => p key) then
    (List.anyReads (Map.toList s.items) (e => p e.fst)).backward (
      (x, ()),
      (Set.containsToList s x).forward held,
      passes
    )

--| A `Set.any` that holds has a member that passes.
theorem Set.anyHeld ∀ [auto ord: Ord k] (s: Set k) (p: k → Bool) (held: s.any p = True): ∃ (x ∈ s) => p x = True :=
  let listed: (Map.toList s.items).any (e => p e.fst) = True :=
    rewrite Map.anyToList s.items (key unit => p key) at held then held
  let ((x, unit), inEntries, passes) := (List.anyReads (Map.toList s.items) (e => p e.fst)).forward listed
  (x, (Set.containsToList s x).backward (match unit with | () => inEntries), passes)

--| Searching entries for a key that passes is searching their keys.
theorem Set.Spec.findMapKeys ∀ (p: k → Bool) (entries: List (k, ())):
    List.findMap entries (e => if p e.fst then Some e.fst else None) = List.find (List.map entries Pair.fst) p :=
  match entries with
    | [] => byComputing
    | [(key, unit), ..rest] =>
      match c: p key with
        | True => byComputing
        | False => Set.Spec.findMapKeys p rest

--| `findMap` over entries, by their keys, is `findMap` over the keys.
theorem Set.Spec.findMapMapKeys ∀ (f: k → Option b) (entries: List (k, ())):
    List.findMap entries (e => f e.fst) = List.findMap (List.map entries Pair.fst) f :=
  match entries with
    | [] => byComputing
    | [(key, unit), ..rest] =>
      match c: f key with
        | Some _ => byComputing
        | None => Set.Spec.findMapMapKeys f rest

--| `find` is `List.find` over the keys in order.
theorem Set.findEq ∀ (set: Set k [ord := o]) (p: k → Bool): set.find p = List.find set.toList p :=
  Eq.trans
    (Map.findMapToList set.items (key unit => if p key then Some key else None))
    (Set.Spec.findMapKeys p (Map.toList set.items))

--| `findMap` is `List.findMap` over the keys in order.
theorem Set.findMapEq ∀ (set: Set k [ord := o]) (f: k → Option b): set.findMap f = List.findMap set.toList f :=
  Eq.trans (Map.findMapToList set.items (key unit => f key)) (Set.Spec.findMapMapKeys f (Map.toList set.items))

--| What `find` finds is a key of the set that passes `p`.
theorem Set.findSomeMem ∀ [auto ord: Ord k] (set: Set k) (p: k → Bool) (x: k)
    (found: set.find p = Some x):
    (x ∈ set) ∧ p x = True :=
  let (passes, member) := List.findSome set.toList p x (Eq.trans (Set.findEq set p).flipped found)
  ((Set.memToList set x).backward member, passes)

theorem Set.isSubsetElim ∀ [auto ord: Ord k] (a b: Set k)
    (h: Set.isSubset a b = True) (key: k)
    (inA: key ∈ a):
    key ∈ b :=
  Set.allEntriesElim
    (key2 => key2 ∈ b)
    key
    (Map.toList a.items)
    (Eq.trans (Set.isSubsetToList a b).flipped h)
    ((Set.containsToList a key).forward inA)

theorem Set.isSubsetIntro ∀ [auto ord: Ord k] [a b: Set k] (h: a ⊆ b): Set.isSubset a b = True :=
  Eq.trans
    (Set.isSubsetToList a b)
    (Set.allEntriesIntro (key2 => key2 ∈ b) (Map.toList a.items) (key mem =>
      h key ((Set.containsToList a key).backward mem)))

test "set: isSubset" :=
  Set.isSubset (Set.fromList [1, 2]) Set.example ∧ ¬(Set.isSubset (Set.fromList [1, 4]) Set.example)
test "set: isSubset, edge cases" :=
  Set.isSubset Set.empty Set.example ∧ Set.isSubset Set.example Set.example ∧ ¬(Set.isSubset Set.example Set.empty)

--| `a.isSubset b` reads as "every key of `a` is in `b`".
@[reading]
theorem Set.isSubsetReads ∀ [auto ord: Ord k] (a b: Set k): Set.isSubset a b ↔ a ⊆ b :=
  { forward = Set.isSubsetElim a b, backward = Set.isSubsetIntro }

--| Decides `a ⊆ b` on two sets by `a.isSubset b`, so `if h: a ⊆ b` names
--| the proof that every key of `a` is in `b`.
-- Its type spells out what `a ⊆ b` is, as `List.decMem`'s does.
instance Set.decSubset (a b: Set k [ord := o]): Decidable (a ⊆ b) :=
  { holds = Set.isSubset a b, sound = h => Set.isSubsetElim a b h, complete = h => Set.isSubsetIntro h }

test "Set.decSubset" :=
  (if h: Set.fromList [1, 2] ⊆ Set.example then True else False)
    ∧ (if h: Set.fromList [1, 4] ⊆ Set.example then False else True)

test "set: ⊆ as a test" :=
  Set.fromList [1, 2] ⊆ Set.example ∧ Set.example ⊇ Set.fromList [1, 2] ∧ ¬(Set.fromList [1, 4] ⊆ Set.example)

-- Folds and `map`

theorem Set.foldEntries ∀ (f: b → k → b) (entries: List (k, ())) (initial: b):
    Map.Spec.foldLeft (acc key unit => f acc key) initial entries
      = List.foldLeft (List.map entries Pair.fst) initial f :=
  match entries with
    | [] => byComputing
    | [(key, unit), ..rest] => Set.foldEntries f rest (f initial key)

--| A fold over a set is a fold over its keys in order.
theorem Set.foldLeftToList ∀ (s: Set k [ord := o]) (initial: b) (f: b → k → b):
    Set.foldLeft s initial f = List.foldLeft (Set.toList s) initial f :=
  rewrite Map.foldLeftToList (acc key unit => f acc key) initial s.items then
    Set.foldEntries f (Map.toList s.items) initial

--| Counting in a set counts in its list of keys.
theorem Set.countToList ∀ (s: Set k [ord := o]) (p: k → Bool): Set.count s p = List.count (Set.toList s) p :=
  Set.foldLeftToList s 0 (n key => Nat.succIf n (p key))

--| Summing over a set sums over its list of keys.
theorem Set.sumByToList ∀ (s: Set k [ord := o]) (f: k → Nat): Set.sumBy s f = List.sumBy (Set.toList s) f :=
  Set.foldLeftToList s 0 (acc key => acc + f key)

--| A set's list of keys holds what the set holds.
theorem Set.memToList ∀ [auto ord: Ord k] (s: Set k) (key: k): (key ∈ Set.toList s) ↔ (key ∈ s) :=
  Map.memKeys s.items key

--| `Set.only` gives `x` exactly for the one-element list `[x]`.
theorem Set.onlySome ∀ (set: Set k [ord := o]) (x: k): set.only = Some x ↔ set.toList = [x] :=
  List.onlySome set.toList x

--| A singleton set lists its one element.
theorem Set.toListSingleton ∀ [auto ord: Ord k] (x: k): Set.toList (Set.singleton x) = [x] := byComputing

--| `Set.only` gives `x` exactly for the set holding only `x`.
theorem Set.onlySingleton ∀ [auto ord: Ord k] (set: Set k) (x: k): set.only = Some x ↔ set = Set.singleton x := {
  forward = only =>
    Set.toListInjective set (Set.singleton x) (rewrite Set.toListSingleton x then (Set.onlySome set x).forward only),
  backward = same => (Set.onlySome set x).backward (rewrite same, Set.toListSingleton x)
}

--| The keys of a set built from a list are the list's elements: what `Set.containsReads` gives for `(Set.fromList xs).contains x`, as the list's own membership.
theorem Set.memToListFromList ∀ [auto ord: Ord k] (xs: List k) (key: k):
    (key ∈ Set.toList (Set.fromList xs)) ↔ (key ∈ xs) :=
  {
    forward = m => (Set.containsFromListIff xs key).forward ((Set.memToList (Set.fromList xs) key).forward m),
    backward = m => (Set.memToList (Set.fromList xs) key).backward ((Set.containsFromListIff xs key).backward m)
  }

--| Two sets holding the same keys are equal.
theorem Set.extIff ∀ [auto ord: Ord k] (s t: Set k) (same: ∀ (key: k) => (key ∈ s) ↔ (key ∈ t)): s = t :=
  Set.ext s t (key => Bool.eqOf (key ∈ s) (key ∈ t) (same key).forward (same key).backward)

--| A set built again from its list of keys is the same set.
theorem Set.fromListToList ∀ [auto ord: Ord k] (set: Set k): Set.fromList set.toList = set :=
  Set.extIff (Set.fromList set.toList) set (key =>
    {
      forward = there => (Set.memToList set key).forward ((Set.containsFromListIff set.toList key).forward there),
      backward = there => (Set.containsFromListIff set.toList key).backward ((Set.memToList set key).backward there)
    })

--| After an insert, a set holds the key inserted and what it held before.
theorem Set.containsInsertElim ∀ [auto ord: Ord k] (s: Set k) (key other: k)
    (held: other ∈ Set.insert s key):
    (other = key) ∨ (other ∈ s) :=
  if same: other = key then Inl same else Inr (rewrite Set.containsInsertOther s key other same at held)

-- The facts above as `Iff`s, for a proof that goes from membership in one
-- direction or the other: each says what holding the key means for the sets
-- the operation was made from.

--| After an insert, a set holds exactly the key inserted and what it held before.
theorem Set.containsInsertIff ∀ [auto ord: Ord k] (s: Set k) (key other: k):
    (other ∈ Set.insert s key) ↔ ((other = key) ∨ (other ∈ s)) :=
  {
    forward = Set.containsInsertElim s key other,
    backward = match
      | Inl same => rewrite same then Set.containsInsert s key
      | Inr held => Set.containsInsertMono s key other held
  }

--| A union holds exactly what either set holds.
theorem Set.containsUnionIff ∀ [auto ord: Ord k] (a: Set k) (key: k) (b: Set k):
    (key ∈ Set.union a b) ↔ ((key ∈ a) ∨ (key ∈ b)) :=
  {
    forward = h => (rewrite Set.containsUnion a key b at h then h).read,
    backward = either =>
      rewrite Set.containsUnion a key b then
        match either with
          | Inl inA => Inl inA
          | Inr inB => Inr inB
  }

--| An intersection holds exactly what both sets hold.
theorem Set.containsIntersectIff ∀ [auto ord: Ord k] (a: Set k) (key: k) (b: Set k):
    (key ∈ Set.intersect a b) ↔ ((key ∈ a) ∧ (key ∈ b)) :=
  {
    forward = h => (rewrite Set.containsIntersect a key b at h then h).read,
    backward = (Both inA inB) => rewrite Set.containsIntersect a key b then Both inA inB
  }

--| A difference `a` minus `b` holds exactly what `a` holds and `b` doesn't.
theorem Set.containsDifferenceIff ∀ [auto ord: Ord k] (a: Set k) (key: k) (b: Set k):
    (key ∈ Set.difference a b) ↔ ((key ∈ a) ∧ (Set.contains b key = False)) :=
  {
    forward = h =>
      let Both inA outB := rewrite Set.containsDifference a key b at h then h
      Both inA outB.read,
    backward = (Both inA outB) => rewrite Set.containsDifference a key b then Both inA (Bool.notOfFalse _ outB)
  }

--| A filtered set holds exactly the keys of the set that pass the test.
theorem Set.containsFilterIff ∀ [auto ord: Ord k] (s: Set k) (key: k) (p: k → Bool):
    (key ∈ Set.filter s p) ↔ ((key ∈ s) ∧ (p key = True)) :=
  {
    forward = h => (rewrite Set.containsFilter s key p at h then h).read,
    backward = (Both inS kept) => rewrite Set.containsFilter s key p then Both inS kept
  }

--| Removing each of `keys` leaves what the set held and `keys` doesn't.
theorem Set.containsFoldRemove ∀ [auto ord: Ord k] (keys: List k) (s: Set k) (key: k):
    (key ∈ List.foldLeft keys s Set.remove) ↔ ((key ∈ s) ∧ (key ∉ keys)) :=
  match keys with
    | [] => { forward = held => Both held (none => none), backward = .left }
    | [first, ..rest] =>
      let later := Set.containsFoldRemove rest (Set.remove s first) key
      {
        forward = held =>
          match later.forward held with
            | Both inRemoved notRest =>
              if same: key = first then
                Void.impossible
                  (Bool.trueNotFalse (Eq.trans inRemoved.flipped (rewrite same then Set.containsRemove s first)))
              else
                Both (rewrite Set.containsRemoveOther s first key same at inRemoved) (match
                  | Inl equal => same equal.flipped
                  | Inr inRest => notRest inRest),
        backward = held =>
          let different: key ≠ first := same => And.right held (Inl same.flipped)
          later.backward
            (Both (rewrite Set.containsRemoveOther s first key different then And.left held) (inRest =>
              And.right held (Inr inRest)))
      }

--| Inserting `f` of each of `keys` gives what the set held and `f` of each.
theorem Set.containsFoldInsertMap ∀ [auto ord: Ord j] (f: k → j) (keys: List k) (s: Set j) (key: j):
    (key ∈ List.foldLeft keys s (acc x => Set.insert acc (f x))) ↔ ((key ∈ s) ∨ (∃ (x ∈ keys) => f x = key)) :=
  match keys with
    | [] => {
      forward = held => Inl held,
      backward = match
        | Inl inSet => inSet
        | Inr (Witness x (Both none same)) => none.impossible
    }
    | [first, ..rest] =>
      let later := Set.containsFoldInsertMap f rest (Set.insert s (f first)) key
      {
        forward = held =>
          match later.forward held with
            | Inl inInserted =>
              match Set.containsInsertElim s (f first) key inInserted with
                | Inl same => Inr (Witness first (Both (Inl byComputing) same.flipped))
                | Inr inSet => Inl inSet
            | Inr (Witness x (Both inRest same)) => Inr (Witness x (Both (Inr inRest) same)),
        backward = match
          | Inl inSet => later.backward (Inl (Set.containsInsertMono s (f first) key inSet))
          | Inr (Witness x (Both (Inl isFirst) same)) =>
            later.backward (Inl (rewrite <- same, <- isFirst then Set.containsInsert s (f first)))
          | Inr (Witness x (Both (Inr inRest) same)) => later.backward (Inr (Witness x (Both inRest same)))
      }

--| `map` holds `f` of each key, and nothing else.
theorem Set.containsFlatMap ∀ [auto ordKeys: Ord k] [auto ord: Ord j] (s: Set k) (f: k → List j) (key: j):
    (key ∈ Set.flatMap s f) ↔ (∃ (x ∈ s) => key ∈ f x) :=
  let listed := List.memFlatMap [f := f] [y := key] [xs := Set.toList s]
  let fromList := Set.containsFromListIff (List.flatMap (Set.toList s) f) key
  {
    forward = held =>
      let Witness x (Both member inF) := listed.forward (fromList.forward held)
      Witness x (Both ((Set.memToList s x).forward member) inF),
    backward = (Witness x (Both member inF)) =>
      fromList.backward (listed.backward (Witness x (Both ((Set.memToList s x).backward member) inF)))
  }

theorem Set.containsMap ∀ [auto ordKeys: Ord k] [auto ord: Ord j] (s: Set k) (f: k → j) (key: j):
    (key ∈ Set.map s f) ↔ (∃ (x ∈ s) => f x = key) :=
  let folded := Set.containsFoldInsertMap f (Set.toList s) Set.empty key
  {
    forward = held =>
      match folded.forward (rewrite <- Set.foldLeftToList s Set.empty (acc x => Set.insert acc (f x)) then held) with
        | Inl none => cases
        | Inr (Witness x (Both member same)) => Witness x (Both ((Set.memToList s x).forward member) same),
    backward = match
      | Witness x (Both inSet same) =>
        rewrite Set.foldLeftToList s Set.empty (acc x => Set.insert acc (f x)) then
          folded.backward (Inr (Witness x (Both ((Set.memToList s x).backward inSet) same)))
  }

theorem Set.mapInsert ∀ [auto ordKeys: Ord k] [auto ord: Ord j] (s: Set k) (f: k → j) (key: k):
    Set.map (Set.insert s key) f = Set.insert (Set.map s f) (f key) :=
  Set.extIff (Set.map (Set.insert s key) f) (Set.insert (Set.map s f) (f key)) (other =>
    {
      forward = held =>
        match (Set.containsMap (Set.insert s key) f other).forward held with
          | Witness x (Both inInserted same) =>
            match Set.containsInsertElim s key x inInserted with
              | Inl isKey => rewrite <- same, isKey then Set.containsInsert (Set.map s f) (f key)
              | Inr inSet =>
                Set.containsInsertMono
                  (Set.map s f)
                  (f key)
                  other
                  ((Set.containsMap s f other).backward (Witness x (Both inSet same))),
      backward = held =>
        match Set.containsInsertElim (Set.map s f) (f key) other held with
          | Inl isImage =>
            (Set.containsMap (Set.insert s key) f other).backward
              (Witness key (Both (Set.containsInsert s key) isImage.flipped))
          | Inr inImage =>
            match (Set.containsMap s f other).forward inImage with
              | Witness x (Both inSet same) =>
                (Set.containsMap (Set.insert s key) f other).backward
                  (Witness x (Both (Set.containsInsertMono s key x inSet) same))
    })

-- Induction and sizes

--| To prove something of every set, prove it of the empty set, and of a set
--| with a new key inserted, given it of the set before.
theorem Set.induction ∀ [auto ord: Ord k] [p: Set k → Prop] (base: p Set.empty)
    (step: ∀ (key: k) (s: Set k) => p s → Set.contains s key = False → p (Set.insert s key)) (s: Set k):
    p s :=
  match s with
    | { items = m } =>
      Map.induction
        [p := n => p ({ items = n }: Set k)]
        base
        (key value n held absent =>
          rewrite Set.unitEq value () then
            step key ({ items = n }: Set k) held (Eq.trans (Set.containsPresent key n) (Eq.cong Set.present absent)))
        m

theorem Set.sizeEmpty [auto ord: Ord k]: Set.size (Set.empty: Set k) = 0 := byComputing

--| A set's list of keys has no repeats.
theorem Set.toListDistinct ∀ (s: Set k [ord := o]): List.Distinct (Set.toList s) := Map.keysDistinct s.items

--| Inserting adds one key unless the set holds it already.
theorem Set.sizeInsert ∀ [auto ord: Ord k] (s: Set k) (key: k):
    Set.size (Set.insert s key) = (if key ∈ s then Set.size s else Set.size s + 1) :=
  Map.sizeInsert s.items key ()

--| Removing takes one key away if the set holds it, and changes nothing otherwise.
theorem Set.sizeRemove ∀ [auto ord: Ord k] (s: Set k) (key: k):
    Set.size (Set.remove s key) = (if key ∈ s then Set.size s - 1 else Set.size s) :=
  Map.sizeRemove s.items key

--| Inserting a new key adds one.
theorem Set.sizeInsertNew ∀ [auto ord: Ord k] (s: Set k) (key: k)
    (absent: Set.contains s key = False):
    Set.size (Set.insert s key) = Set.size s + 1 :=
  rewrite Map.sizeInsert s.items key (), absent

--| Inserting adds at most one key.
theorem Set.sizeInsertAtMost ∀ [auto ord: Ord k] (s: Set k) (key: k): Set.size (Set.insert s key) ≤ Set.size s + 1 :=
  match c: Set.contains s key with
    | True => rewrite Set.sizeInsert s key, c then arithmetic
    | False => rewrite Set.sizeInsertNew s key c then arithmetic

--| Inserting never takes a key away.
theorem Set.sizeInsertAbove ∀ [auto ord: Ord k] (s: Set k) (key: k): Set.size s ≤ Set.size (Set.insert s key) :=
  Map.sizeInsertAbove s.items key ()

theorem Set.sizeFoldInsertAtMost ∀ [auto ord: Ord k] (xs: List k) (s: Set k):
    Set.size (List.foldLeft xs s (set key => Set.insert set key)) ≤ Set.size s + xs.length :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] => arithmetic [Set.sizeFoldInsertAtMost rest (Set.insert s x), Set.sizeInsertAtMost s x]

--| A list's set has at most as many keys as the list has elements.
theorem Set.sizeFromList ∀ [auto ord: Ord k] (xs: List k): Set.size xs.toSet ≤ xs.length :=
  arithmetic [Set.sizeFoldInsertAtMost xs Set.empty]

--| Inserting a list's elements one by one into `s` adds one key per element only if the list has
--| no repeats and none of its elements is in `s`: when the size grows by the list's length, the list
--| is [`List.Distinct`] and misses `s`. The general form of [`Set.distinctOfSizeFromList`].
--| Proof: by induction on the list. If the head were already in `s`, inserting it adds nothing and
--| the rest can add at most its own length ([`Set.sizeFoldInsertAtMost`]), too few. So the head is
--| new, and the rest grows the larger set by its length; the head isn't in the rest or in `s`
--| because the rest misses the larger set, which holds the head.
theorem Set.distinctOfSizeFoldInsert ∀ [auto ord: Ord k] (xs: List k) (s: Set k)
    (full: Set.size (List.foldLeft xs s (set key => Set.insert set key)) = Set.size s + xs.length):
    List.Distinct xs ∧ (∀ (y ∈ xs) => Set.contains s y = False) :=
  match xs with
    | [] => Both () (y member => member.impossible)
    | [x, ..rest] =>
      let atMost := Set.sizeFoldInsertAtMost rest (Set.insert s x)
      match c: Set.contains s x with
        | True => rewrite Set.sizeInsert s x, c at atMost then Void.impossible arithmetic
        | False =>
          let grown := Set.sizeInsertNew s x c
          let Both distinctRest missesRest := Set.distinctOfSizeFoldInsert rest (Set.insert s x) arithmetic
          let holdsX := Set.containsInsert s x
          Both (z => Bool.falseNotTrue (Eq.trans (missesRest x z).flipped holdsX), distinctRest) (y member =>
            match member with
              | Inl same => rewrite <- same then c
              | Inr inRest =>
                match d: Set.contains s y with
                  | False => d
                  | True =>
                    Void.impossible
                      (Bool.falseNotTrue (Eq.trans (missesRest y inRest).flipped (Set.containsInsertMono s x y d))))

--| A list whose set is as large as the list is long has no repeats: `xs.toSet.size = xs.length`
--| gives `xs.Distinct`. ([`Set.sizeFromList`] gives at most; [`Set.sizeFromListOfDistinct`] is the
--| converse.)
theorem Set.distinctOfSizeFromList ∀ [auto ord: Ord k] (xs: List k)
    (full: xs.toSet.size = xs.length):
    List.Distinct xs :=
  (Set.distinctOfSizeFoldInsert xs Set.empty arithmetic).left

--| Inserting the elements of a list with no repeats, none of them in `s`, adds one key per element.
--| Proof: by induction on the list; the head is new, so inserting it adds one, and the rest misses
--| the larger set because the list's elements are all different from the head.
theorem Set.sizeFoldInsertDistinct ∀ [auto ord: Ord k] (xs: List k) (s: Set k)
    (distinct: List.Distinct xs)
    (misses: ∀ (y ∈ xs) => Set.contains s y = False):
    Set.size (List.foldLeft xs s (set key => Set.insert set key)) = Set.size s + xs.length :=
  match xs, distinct with
    | [], _ => byComputing
    | [x, ..rest], (notLater, distinctRest) =>
      let fresh := misses x (Inl byComputing)
      let grown := Set.sizeInsertNew s x fresh
      let step := Set.sizeFoldInsertDistinct rest (Set.insert s x) distinctRest (y inRest =>
        match d: Set.contains (Set.insert s x) y with
          | False => d
          | True =>
            let elim := Set.containsInsertElim s x y d
            match elim with
              | Inl same => (notLater (rewrite <- same then inRest)).impossible
              | Inr held => Bool.falseNotTrue (Eq.trans (misses y (Inr inRest)).flipped held) |> Void.impossible)
      arithmetic

--| A list with no repeats has as many keys in its set as it has elements: the converse of
--| [`Set.distinctOfSizeFromList`].
theorem Set.sizeFromListOfDistinct ∀ [auto ord: Ord k] (xs: List k)
    (distinct: List.Distinct xs):
    xs.toSet.size = xs.length :=
  arithmetic [Set.sizeFoldInsertDistinct xs Set.empty distinct (y _ => byComputing)]

--| Removing a key the set holds takes one away.
theorem Set.sizeRemovePresent ∀ [auto ord: Ord k] (s: Set k) (key: k)
    (present: key ∈ s):
    Set.size (Set.remove s key) = Set.size s - 1 :=
  rewrite Map.sizeRemove s.items key, present

--| A set holding a key isn't empty.
theorem Set.sizePositive ∀ [auto ord: Ord k] (s: Set k) (key: k) (present: key ∈ s): 1 ≤ Set.size s :=
  match c: Set.toList s with
    | [] => Void.impossible (rewrite c at ((Set.memToList s key).backward present: key ∈ Set.toList s))
    | [first, ..rest] => rewrite Set.sizeToList s, c then arithmetic

--| A set of one key holds only its least.
theorem Set.sizeOneOnlyMin ∀ [auto ord: Ord k] (s: Set k) (least key: k)
    (one: Set.size s = 1)
    (found: Set.min s = Some least)
    (held: key ∈ s):
    key = least :=
  if same: key = least then same
  else
    let leastHeld := Set.containsMin s least found
    let rest: key ∈ Set.remove s least := rewrite Set.containsRemoveOther s least key same then held
    Void.impossible
      (arithmetic [Set.sizeRemovePresent s least leastHeld, Set.sizePositive (Set.remove s least) key rest])

--| A set of one key holds no other.
theorem Set.sizeOneOnly ∀ [auto ord: Ord k] (s: Set k) (key other: k)
    (one: Set.size s = 1)
    (held: key ∈ s)
    (otherHeld: other ∈ s):
    other = key :=
  if same: other = key then same
  else
    let left: other ∈ Set.remove s key := rewrite Set.containsRemoveOther s key other same then otherHeld
    Void.impossible (arithmetic [Set.sizeRemovePresent s key held, Set.sizePositive (Set.remove s key) other left])

--| A set holding a key and nothing else has one key.
theorem Set.sizeOneOf ∀ [auto ord: Ord k] (s: Set k) (key: k)
    (held: key ∈ s)
    (only: ∀ (other ∈ s) => other = key):
    Set.size s = 1 :=
  let within: s ⊆ Set.singleton key := other inSet => rewrite only other inSet then Set.containsInsert Set.empty key
  arithmetic [Set.sizeSubset (Set.singleton key) s within, Set.sizePositive s key held]

--| Removing a key the set holds leaves strictly fewer keys: the measure that a loop removing a key per step
--| decreases on ([`Set.sizeRemovePresent`]).
theorem Set.removeSmaller ∀ [auto ord: Ord k] (set: Set k) (key: k)
    (present: key ∈ set):
    Set.size (set.remove key) < Set.size set :=
  let fewer := Set.sizeRemovePresent set key present
  let some := Set.sizePositive set key present
  arithmetic

--| A set that isn't empty has an element.
theorem Set.memOfNotEmpty ∀ [auto ord: Ord k] (s: Set k) (notEmpty: s.isEmpty = False): ∃ (x: k) => x ∈ s :=
  Map.memOfNotEmpty s.items notEmpty

--| A set with an element isn't empty.
theorem Set.notEmptyOfMem ∀ [auto ord: Ord k] (s: Set k) (key: k) (present: key ∈ s): s.isEmpty = False :=
  match empty: s.isEmpty with
    | False => byComputing
    | True =>
      let zero: Set.size s = 0 := empty.read
      Void.impossible (arithmetic [Set.sizePositive s key present])

--| The empty set is empty.
theorem Set.isEmptyEmpty ∀ [auto ord: Ord k]: (Set.empty: Set k).isEmpty := byComputing

--| A set is empty just when its size is 0.
theorem Set.isEmptyIffSize ∀ (s: Set k [ord := o]): s.isEmpty ↔ s.size = 0 :=
  { forward = .read, backward = zero => zero }

--| A set is empty just when it has no element.
theorem Set.isEmptyIffNotMem ∀ [auto ord: Ord k] (s: Set k): s.isEmpty ↔ (∀ (key: k) => key ∉ s) := {
  forward = none => key held => Bool.falseNotTrue (Eq.trans (Set.notEmptyOfMem s key held).flipped none),
  backward = no =>
    match empty: s.isEmpty with
      | True => byComputing
      | False =>
        let (key, held) := Set.memOfNotEmpty s empty
        (no key held).impossible
}

theorem Set.unionEmpty ∀ [auto ord: Ord k] (a: Set k): Set.union a Set.empty = a :=
  Set.ext (Set.union a Set.empty) a (key => rewrite Set.containsUnion a key Set.empty then Bool.orFalse (key ∈ a))

theorem Set.unionInsert ∀ [auto ord: Ord k] (a b: Set k) (key: k):
    Set.union a (Set.insert b key) = Set.insert (Set.union a b) key :=
  Set.ext (Set.union a (Set.insert b key)) (Set.insert (Set.union a b) key) (other =>
    if same: other = key then
      rewrite same,
          Set.containsUnion a key (Set.insert b key),
          Set.containsInsert b key,
          Set.containsInsert (Set.union a b) key then
        Bool.orTrue (key ∈ a)
    else
      rewrite Set.containsUnion a other (Set.insert b key),
          Set.containsInsertOther b key other same,
          Set.containsInsertOther (Set.union a b) key other same,
          Set.containsUnion a other b)

--| The size of a union of sets with no key in common is the sum of theirs
--| (Mathlib's `Finset.card_disjUnion`).
theorem Set.sizeUnionDisjoint ∀ [auto ord: Ord k] (a b: Set k)
    (disjoint: ∀ (key ∈ a) => Set.contains b key = False):
    Set.size (Set.union a b) = Set.size a + Set.size b :=
  Set.induction
    [p := t => (∀ (key ∈ a) => Set.contains t key = False) → Set.size (Set.union a t) = Set.size a + Set.size t]
    (apart => Eq.trans (Eq.cong Set.size (Set.unionEmpty a)) (Eq.flipped (Nat.addZero (Set.size a))))
    (key t held absent apart =>
      let apartT := (other: k) (inA: other ∈ a) =>
        Bool.falseOfNotTrue (other ∈ t) (inT =>
          Bool.falseNotTrue (Eq.trans (apart other inA).flipped (Set.containsInsertMono t key other inT)))
      let notInA: Set.contains a key = False := inA =>
        Bool.falseNotTrue (Eq.trans (apart key inA).flipped (Set.containsInsert t key))
      let newKey: Set.contains (Set.union a t) key = False := rewrite Set.containsUnion a key t, notInA, absent
      arithmetic [
        Eq.cong Set.size (Set.unionInsert a t key),
        Set.sizeInsertNew (Set.union a t) key newKey,
        Set.sizeInsertNew t key absent,
        held apartT
      ])
    b
    disjoint

--| `map` with a function that sends no two keys to the same place keeps the
--| size (Mathlib's `Finset.card_image_of_injective`).
theorem Set.sizeMapInjective ∀ [auto ordKeys: Ord k] [auto ord: Ord j] (s: Set k) (f: k → j)
    (injective: ∀ (x y: k) => x ∈ s → y ∈ s → f x = f y → x = y):
    Set.size (Set.map s f) = Set.size s :=
  Set.induction
    [p := t => (∀ (x y: k) => x ∈ t → y ∈ t → f x = f y → x = y) → Set.size (Set.map t f) = Set.size t]
    (none => byComputing)
    (key t held absent injectiveInserted =>
      let injectiveT := (x y: k) (inX: x ∈ t) (inY: y ∈ t) (same: f x = f y) =>
        injectiveInserted x y (Set.containsInsertMono t key x inX) (Set.containsInsertMono t key y inY) same
      let newImage: Set.contains (Set.map t f) (f key) = False := inImage =>
        match (Set.containsMap t f (f key)).forward inImage with
          | Witness x (Both inT same) =>
            let isKey := injectiveInserted x key (Set.containsInsertMono t key x inT) (Set.containsInsert t key) same
            Bool.falseNotTrue
              (calc False
                _ = (key ∈ t) := absent.flipped
                _ = (x ∈ t) := (Eq.cong (Set.contains t) isKey).flipped
                _ = True := inT)
      rewrite Set.mapInsert t f key then
        arithmetic [Set.sizeInsertNew (Set.map t f) (f key) newImage, Set.sizeInsertNew t key absent, held injectiveT])
    s
    injective

theorem Set.differenceEmpty ∀ [auto ord: Ord k] (a: Set k): Set.difference a Set.empty = a :=
  Set.ext (Set.difference a Set.empty) a (key =>
    rewrite Set.containsDifference a key Set.empty then
      match c: Set.contains a key with
        | True => byComputing
        | False => byComputing)

theorem Set.differenceInsert ∀ [auto ord: Ord k] (a b: Set k) (key: k):
    Set.difference a (Set.insert b key) = Set.remove (Set.difference a b) key :=
  Set.ext (Set.difference a (Set.insert b key)) (Set.remove (Set.difference a b) key) (other =>
    if same: other = key then
      rewrite same,
          Set.containsDifference a key (Set.insert b key),
          Set.containsInsert b key,
          Set.containsRemove (Set.difference a b) key then
        match c: Set.contains a key with | True | False => byComputing
    else
      rewrite Set.containsDifference a other (Set.insert b key),
          Set.containsInsertOther b key other same,
          Set.containsRemoveOther (Set.difference a b) key other same,
          Set.containsDifference a other b)

--| Taking away a subset leaves the rest (Mathlib's `Finset.card_sdiff`).
theorem Set.sizeDifferenceSubset ∀ [auto ord: Ord k] (a b: Set k)
    (subset: b ⊆ a):
    Set.size (Set.difference a b) + Set.size b = Set.size a :=
  Set.induction
    [p := t => (∀ ((key: k) ∈ t) => key ∈ a) → Set.size (Set.difference a t) + Set.size t = Set.size a]
    (inside =>
      Eq.trans (Nat.addZero (Set.size (Set.difference a Set.empty))) (Eq.cong Set.size (Set.differenceEmpty a)))
    (key t held absent inside =>
      let insideT := (other: k) (inT: other ∈ t) => inside other (Set.containsInsertMono t key other inT)
      let present: key ∈ Set.difference a t :=
        rewrite Set.containsDifference a key t, inside key (Set.containsInsert t key), absent
      arithmetic [
        Eq.cong Set.size (Set.differenceInsert a t key),
        Set.sizeRemovePresent (Set.difference a t) key present,
        Set.sizePositive (Set.difference a t) key present,
        Set.sizeInsertNew t key absent,
        held insideT
      ])
    b
    subset

--| A subset is no larger (Mathlib's `Finset.card_le_card`).
theorem Set.sizeSubset ∀ [auto ord: Ord k] (a b: Set k) (subset: b ⊆ a): Set.size b ≤ Set.size a :=
  arithmetic [Set.sizeDifferenceSubset a b subset]

--| A filter that keeps as many keys as the set has keeps every key.
theorem Set.filterSizeKeeps ∀ [auto ord: Ord k] (s: Set k) (p: k → Bool) (key: k)
    (same: Set.size (Set.filter s p) = Set.size s)
    (held: key ∈ s):
    p key = True :=
  match passes: p key with
    | True => byComputing
    | False =>
      let subset: Set.filter s p ⊆ s := other inFilter => ((Set.containsFilterIff s other p).forward inFilter).left
      let dropped: key ∉ Set.filter s p := inFilter =>
        Bool.falseNotTrue (Eq.trans passes.flipped ((Set.containsFilterIff s key p).forward inFilter).right)
      let out: key ∈ Set.difference s (Set.filter s p) :=
        (Set.containsDifferenceIff s key (Set.filter s p)).backward (held, Bool.falseOfNotTrue _ dropped)
      Void.impossible
        (arithmetic [
          Set.sizeDifferenceSubset s (Set.filter s p) subset,
          Set.sizePositive (Set.difference s (Set.filter s p)) key out
        ])

--| An intersection is no larger than either side (Mathlib's
--| `Finset.card_inter_le_left` and `card_inter_le_right`).
theorem Set.sizeIntersectLeft ∀ [auto ord: Ord k] (a b: Set k): Set.size (Set.intersect a b) ≤ Set.size a :=
  Set.sizeSubset a (Set.intersect a b) (key held => rewrite Set.containsIntersect a key b at held then held.left)

theorem Set.sizeIntersectRight ∀ [auto ord: Ord k] (a b: Set k): Set.size (Set.intersect a b) ≤ Set.size b :=
  Set.sizeSubset b (Set.intersect a b) (key held => rewrite Set.containsIntersect a key b at held then held.right)

--| A set holding `count` different keys, `at 0` to `at (count - 1)`, has at
--| least `count` (Mathlib's `Finset.card_le_card_of_injOn`).
theorem Set.countAtMostSize ∀ [auto ord: Ord k] (at: Nat → k) (count: Nat) (s: Set k)
    (members: ∀ (i: Nat) => i < count → at i ∈ s)
    (different: ∀ (i j: Nat) => i < count → j < count → at i = at j → i = j):
    count ≤ Set.size s :=
  match count with
    | Zero => arithmetic
    | Succ count =>
      let rest := Set.remove s (at count)
      let restMembers: ∀ (i: Nat) => i < count → at i ∈ rest := i below =>
        rewrite Set.containsRemoveOther s (at count) (at i) (same =>
              arithmetic [different i count arithmetic arithmetic same]) then
          members i arithmetic
      let smaller := Set.countAtMostSize at count rest restMembers (i j below belowJ same =>
        different i j arithmetic arithmetic same)
      arithmetic [
        Set.sizeRemovePresent s (at count) (members count arithmetic),
        Set.sizePositive s (at count) (members count arithmetic)
      ]

--| Folding a list of sets into `acc` by union holds what `acc` holds or some
--| set in the list does.
theorem Set.containsFoldUnion ∀ [auto ord: Ord k] (key: k) (ss: List (Set k)) (acc: Set k):
    Set.contains (List.foldLeft ss acc Set.union) key = (key ∈ acc ∨ List.any ss (s => key ∈ s)) :=
  match ss with
    | [] => Eq.flipped (Bool.orFalse (key ∈ acc))
    | [s, ..ss] =>
      rewrite Set.containsFoldUnion key ss (Set.union acc s), Set.containsUnion acc key s then
        Bool.orAssoc (key ∈ acc) (key ∈ s) (List.any ss (t => key ∈ t))

--| `Set.unionAll` of a list of sets holds what some set in the list holds.
theorem Set.containsUnionAll ∀ [auto ord: Ord k] (sets: List (Set k)) (key: k):
    Set.contains (Set.unionAll sets) key = List.any sets (s => key ∈ s) :=
  Set.containsFoldUnion key sets Set.empty

--| Folding a list of sets into `acc` by intersection holds what `acc` holds
--| and every set in the list does.
theorem Set.containsFoldIntersect ∀ [auto ord: Ord k] (key: k) (ss: List (Set k)) (acc: Set k):
    Set.contains (List.foldLeft ss acc Set.intersect) key = (key ∈ acc ∧ List.all ss (s => key ∈ s)) :=
  match ss with
    | [] => Eq.flipped (Bool.andTrue (key ∈ acc))
    | [s, ..ss] =>
      rewrite Set.containsFoldIntersect key ss (Set.intersect acc s), Set.containsIntersect acc key s then
        Bool.andAssoc (key ∈ acc) (key ∈ s) (List.all ss (t => key ∈ t))

--| A set whose members are among the distinct keys of `universe`, and
--| agree with `yes` there, has as many members as `universe` has keys that
--| satisfy `yes`.
theorem Set.sizeOfMembers ∀ [auto ord: Ord k] (set: Set k) (universe: List k) (yes: k → Bool)
    (distinct: List.Distinct universe)
    (inside: ∀ (key ∈ set) => List.contains universe key = True)
    (agree: ∀ (key: k) => List.contains universe key = True → Set.contains set key = yes key):
    Set.size set = List.length (List.filter universe yes) :=
  let same: List.Perm (Set.toList set) (List.filter universe yes) :=
    List.permOfSameMembers
      (Set.toList set)
      (List.filter universe yes)
      (Map.keysDistinct set.items)
      (List.distinctFilter universe yes distinct)
      (key member =>
        let found := (Set.memToList set key).forward member
        let known := inside key found
        List.memFilterIntro universe yes known.read (rewrite <- agree key known then found))
      (key member =>
        match List.memFilterElim universe yes member with
          | Both there held => (Set.memToList set key).backward (rewrite agree key there then held))
  Eq.trans (Set.sizeToList set) (List.permLength (Set.toList set) (List.filter universe yes) same)

--| An empty set holds no key.
theorem Set.missingOfIsEmpty ∀ [auto ord: Ord k] (s: Set k)
    (empty: Set.isEmpty s = True) (key: k):
    Set.contains s key = False :=
  match there: Set.contains s key with
    | False => byComputing
    | True =>
      let zero: Set.size s = 0 := empty.read
      Void.impossible (arithmetic [Set.sizePositive s key there])

-- Maps of sets: what `get` finds after each operation, then `containsIn`

theorem Map.containsInEq ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k) (item: v):
    m.containsIn key item = (item ∈ (m.get key).getOrElse Set.empty) :=
  byComputing

theorem Map.getInsertIn ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k) (item: v):
    (m.insertIn key item).get key = Some (((m.get key).getOrElse Set.empty).insert item) :=
  Map.getAlter m key (items => items.getOrElse Set.empty |> .insert item |> Some)

theorem Map.getInsertInOther ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k)
    (item: v) (otherKey: k)
    (ne: otherKey ≠ key):
    (m.insertIn key item).get otherKey = m.get otherKey :=
  Map.getAlterOther m key otherKey ne (items => items.getOrElse Set.empty |> .insert item |> Some)

theorem Map.getRemoveIn ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k) (item: v):
    (m.removeIn key item).get key = ((m.get key).map (.remove item) |> .filter (rest => !rest.isEmpty)) :=
  Map.getAlter m key (items => items.map (.remove item) |> .filter (rest => !rest.isEmpty))

theorem Map.getRemoveInOther ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k)
    (item: v) (otherKey: k)
    (ne: otherKey ≠ key):
    (m.removeIn key item).get otherKey = m.get otherKey :=
  Map.getAlterOther m key otherKey ne (items => items.map (.remove item) |> .filter (rest => !rest.isEmpty))

theorem Map.containsInEmpty ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (key: k) (item: v):
    (Map.empty: Map k (Set v)).containsIn key item = False :=
  byComputing

--| The pair just inserted is there.
theorem Map.containsInInsertIn ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k) (item: v):
    (m.insertIn key item).containsIn key item = True :=
  rewrite Map.containsInEq (m.insertIn key item) key item, Map.getInsertIn m key item then
    Set.containsInsert ((m.get key).getOrElse Set.empty) item

--| Inserting a pair leaves every other pair as it was.
theorem Map.containsInInsertInOther ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k) (item: v)
    (otherKey: k) (otherItem: v)
    (ne: ¬(otherKey = key ∧ otherItem = item)):
    (m.insertIn key item).containsIn otherKey otherItem = m.containsIn otherKey otherItem :=
  match sameKey: otherKey == key with
    | False =>
      rewrite Map.containsInEq (m.insertIn key item) otherKey otherItem,
          Map.containsInEq m otherKey otherItem,
          Map.getInsertInOther m key item otherKey sameKey.read
    | True =>
      let isKey: otherKey = key := sameKey.read
      match sameItem: otherItem == item with
        | True => Void.impossible (ne (Both isKey sameItem.read))
        | False =>
          rewrite isKey,
              Map.containsInEq (m.insertIn key item) key otherItem,
              Map.containsInEq m key otherItem,
              Map.getInsertIn m key item then
            Set.containsInsertOther ((m.get key).getOrElse Set.empty) item otherItem sameItem.read

--| The pair just removed is gone.
theorem Map.containsInRemoveIn ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k) (item: v):
    (m.removeIn key item).containsIn key item = False :=
  rewrite Map.containsInEq (m.removeIn key item) key item, Map.getRemoveIn m key item then
    match found: m.get key with
      | None => byComputing
      | Some s =>
        match gone: Set.isEmpty (Set.remove s item) with
          | True => byComputing
          | False => Set.containsRemove s item

--| Removing a pair leaves every other pair as it was.
theorem Map.containsInRemoveInOther ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k) (item: v)
    (otherKey: k) (otherItem: v)
    (ne: ¬(otherKey = key ∧ otherItem = item)):
    (m.removeIn key item).containsIn otherKey otherItem = m.containsIn otherKey otherItem :=
  match sameKey: otherKey == key with
    | False =>
      rewrite Map.containsInEq (m.removeIn key item) otherKey otherItem,
          Map.containsInEq m otherKey otherItem,
          Map.getRemoveInOther m key item otherKey sameKey.read
    | True =>
      let isKey: otherKey = key := sameKey.read
      match sameItem: otherItem == item with
        | True => Void.impossible (ne (Both isKey sameItem.read))
        | False =>
          let differs: otherItem ≠ item := sameItem.read
          rewrite isKey,
              Map.containsInEq (m.removeIn key item) key otherItem,
              Map.containsInEq m key otherItem,
              Map.getRemoveIn m key item then
            match found: m.get key with
              | None => byComputing
              | Some s =>
                match gone: Set.isEmpty (Set.remove s item) with
                  | True =>
                    rewrite <- Set.containsRemoveOther s item otherItem differs then
                      Eq.flipped (Set.missingOfIsEmpty (Set.remove s item) gone otherItem)
                  | False => Set.containsRemoveOther s item otherItem differs

theorem Map.containsInInsertInIff ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k) (item: v)
    (otherKey: k) (otherItem: v):
    ((m.insertIn key item).containsIn otherKey otherItem = True)
      ↔ ((otherKey = key ∧ otherItem = item) ∨ m.containsIn otherKey otherItem = True) :=
  {
    forward = there =>
      match same: otherKey == key with
        | False =>
          Inr
            (rewrite <- Map.containsInInsertInOther m key item otherKey otherItem (pair => same.read pair.left) then
              there)
        | True =>
          match sameItem: otherItem == item with
            | True => Inl (Both same.read sameItem.read)
            | False =>
              Inr
                (rewrite <- Map.containsInInsertInOther m key item otherKey otherItem (pair =>
                      sameItem.read pair.right) then
                  there),
    backward = match
      | Inl pair => rewrite pair.left, pair.right then Map.containsInInsertIn m key item
      | Inr old =>
        match same: otherKey == key with
          | False =>
            rewrite Map.containsInInsertInOther m key item otherKey otherItem (pair => same.read pair.left) then old
          | True =>
            match sameItem: otherItem == item with
              | True => rewrite same.read, sameItem.read then Map.containsInInsertIn m key item
              | False =>
                rewrite Map.containsInInsertInOther m key item otherKey otherItem (pair =>
                      sameItem.read pair.right) then
                  old
  }

theorem Map.containsInRemoveInIff ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k) (item: v)
    (otherKey: k) (otherItem: v):
    ((m.removeIn key item).containsIn otherKey otherItem = True)
      ↔ (¬(otherKey = key ∧ otherItem = item) ∧ m.containsIn otherKey otherItem = True) :=
  {
    forward = there =>
      let differs: ¬(otherKey = key ∧ otherItem = item) := pair =>
        Bool.falseNotTrue
          (Eq.trans (Eq.flipped (rewrite pair.left, pair.right then Map.containsInRemoveIn m key item)) there)
      Both differs (rewrite <- Map.containsInRemoveInOther m key item otherKey otherItem differs then there),
    backward = found => rewrite Map.containsInRemoveInOther m key item otherKey otherItem found.left then found.right
  }

--| The entries `toList` walks hold exactly the pairs.
theorem Map.containsInToList ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k) (item: v):
    (m.containsIn key item = True) ↔ (∃ (items: Set v) => ((key, items) ∈ m.toList) ∧ (item ∈ items)) :=
  {
    forward = there =>
      match found: m.get key with | Some s => Witness s (Both ((Map.memToList m key s).backward found) there),
    backward = found =>
      let (Witness s (Both member there)) := found
      rewrite Map.containsInEq m key item, (Map.memToList m key s).forward member then there
  }

-- Undirected edges as a map of neighbour sets

--| One edge's step: the pair `(a, b)` is held after adding both ends of `e`
--| exactly when it was before, or `(a, b)` or `(b, a)` is `e`.
theorem Map.undirectedStepIff ∀ [auto ord: Ord v] (m: Map v (Set v)) (e: (v, v)) (a b: v):
    ((m.insertIn e.fst e.snd).insertIn e.snd e.fst).containsIn a b = True
      ↔ ((m.containsIn a b = True) ∨ (e = (a, b)) ∨ (e = (b, a))) :=
  match e with
    | (x, y) => {
      forward = there =>
        match (Map.containsInInsertInIff (m.insertIn x y) y x a b).forward there with
          | Inl both => Inr (Inr (rewrite both.left, both.right))
          | Inr inner =>
            match (Map.containsInInsertInIff m x y a b).forward inner with
              | Inl both => Inr (Inl (rewrite both.left, both.right))
              | Inr old => Inl old,
      backward = match
        | Inl old =>
          (Map.containsInInsertInIff (m.insertIn x y) y x a b).backward
            (Inr ((Map.containsInInsertInIff m x y a b).backward (Inr old)))
        | Inr (Inl same) =>
          (Map.containsInInsertInIff (m.insertIn x y) y x a b).backward
            (Inr
              ((Map.containsInInsertInIff m x y a b).backward
                (Inl (Both (Pair.mkInjectiveFst same).flipped (Pair.mkInjectiveSnd same).flipped))))
        | Inr (Inr same) =>
          (Map.containsInInsertInIff (m.insertIn x y) y x a b).backward
            (Inl (Both (Pair.mkInjectiveSnd same).flipped (Pair.mkInjectiveFst same).flipped))
    }

--| Folding the edges' steps onto any map: a pair is held at the end exactly
--| when it was held at the start or an edge has it, either way round.
theorem Map.undirectedFoldIff ∀ [auto ord: Ord v] (edges: List (v, v)) (m: Map v (Set v)) (a b: v):
    (edges.foldLeft m (acc edge => (acc.insertIn edge.fst edge.snd).insertIn edge.snd edge.fst)).containsIn a b = True
      ↔ ((m.containsIn a b = True) ∨ (((a, b) ∈ edges) ∨ ((b, a) ∈ edges))) :=
  match edges with
    | [] => {
      forward = there => Inl there,
      backward = match
        | Inl old => old
        | Inr (Inl none) => Void.impossible none
        | Inr (Inr none) => Void.impossible none
    }
    | [e, ..rest] =>
      let step := Map.undirectedStepIff m e a b
      let ih := Map.undirectedFoldIff rest ((m.insertIn e.fst e.snd).insertIn e.snd e.fst) a b
      {
        forward = there =>
          let reached := ih.forward there
          match reached with
            | Inl moved =>
              let stepped := step.forward moved
              match stepped with
                | Inl old => Inl old
                | Inr (Inl same) => Inr (Inl (Inl same))
                | Inr (Inr same) => Inr (Inr (Inl same))
            | Inr (Inl later) => Inr (Inl (Inr later))
            | Inr (Inr later) => Inr (Inr (Inr later)),
        backward = match
          | Inl old => ih.backward (Inl (step.backward (Inl old)))
          | Inr (Inl (Inl same)) => ih.backward (Inl (step.backward (Inr (Inl same))))
          | Inr (Inl (Inr later)) => ih.backward (Inr (Inl later))
          | Inr (Inr (Inl same)) => ih.backward (Inl (step.backward (Inr (Inr same))))
          | Inr (Inr (Inr later)) => ih.backward (Inr (Inr later))
      }

--| A vertex's neighbours in `Map.fromUndirectedEdges edges`: `other` is one
--| exactly when an edge joins the two, given from either end.
theorem Map.fromUndirectedEdgesNeighbour ∀ [auto ord: Ord v] (edges: List (v, v)) (vertex other: v):
    (other ∈ (Map.fromUndirectedEdges edges).getOr vertex Set.empty)
      ↔ (((vertex, other) ∈ edges) ∨ ((other, vertex) ∈ edges)) :=
  {
    forward = there =>
      match (Map.undirectedFoldIff edges Map.empty vertex other).forward
        (rewrite <- Map.containsInEq (Map.fromUndirectedEdges edges) vertex other then there) with
        | Inl none =>
          Void.impossible (Bool.falseNotTrue (Eq.trans (Eq.flipped (Map.containsInEmpty vertex other)) none))
        | Inr found => found,
    backward = found =>
      rewrite Map.containsInEq (Map.fromUndirectedEdges edges) vertex other then
        (Map.undirectedFoldIff edges Map.empty vertex other).backward (Inr found)
  }

--| Neighbours are mutual.
theorem Map.fromUndirectedEdgesSymmetric ∀ [auto ord: Ord v] (edges: List (v, v)) (vertex other: v)
    (held: other ∈ (Map.fromUndirectedEdges edges).getOr vertex Set.empty):
    vertex ∈ (Map.fromUndirectedEdges edges).getOr other Set.empty :=
  (Map.fromUndirectedEdgesNeighbour edges other vertex).backward
    (match (Map.fromUndirectedEdgesNeighbour edges vertex other).forward held with
      | Inl here => Inr here
      | Inr there => Inl there)

--| After `insertIn`, the map has the key inserted at and the keys it had.
theorem Map.containsInsertInIff ∀ [auto ord: Ord k] [auto itemOrd: Ord v] (m: Map k (Set v)) (key: k)
    (item: v) (other: k):
    (other ∈ m.insertIn key item) ↔ ((other = key) ∨ (other ∈ m)) :=
  {
    forward = there =>
      match same: other == key with
        | True => Inl same.read
        | False => Inr (rewrite Map.getInsertInOther m key item other same.read at there then there),
    backward = match
      | Inl same => rewrite same then (rewrite Map.getInsertIn m key item)
      | Inr held =>
        match same: other == key with
          | True => rewrite same.read then (rewrite Map.getInsertIn m key item)
          | False => rewrite Map.getInsertInOther m key item other same.read then held
  }

--| Folding the edges' steps onto any map: a vertex is a key at the end exactly
--| when it was one at the start or an edge touches it.
theorem Map.undirectedFoldKeyIff ∀ [auto ord: Ord v] (edges: List (v, v)) (m: Map v (Set v)) (vertex: v):
    (vertex ∈ edges.foldLeft m (acc edge => (acc.insertIn edge.fst edge.snd).insertIn edge.snd edge.fst))
      ↔ ((vertex ∈ m) ∨ (∃ (other: v) => ((vertex, other) ∈ edges) ∨ ((other, vertex) ∈ edges))) :=
  match edges with
    | [] => {
      forward = there => Inl there,
      backward = match
        | Inl old => old
        | Inr (Witness _ (Inl none)) => Void.impossible none
        | Inr (Witness _ (Inr none)) => Void.impossible none
    }
    | [(x, y), ..rest] =>
      let ih := Map.undirectedFoldKeyIff rest ((m.insertIn x y).insertIn y x) vertex
      let outer := Map.containsInsertInIff (m.insertIn x y) y x vertex
      let inner := Map.containsInsertInIff m x y vertex
      {
        forward = there =>
          let reached := ih.forward there
          match reached with
            | Inl moved =>
              let stepped := outer.forward moved
              match stepped with
                | Inl atSnd => Inr (Witness x (Inr (Inl (rewrite atSnd))))
                | Inr viaFst =>
                  match inner.forward viaFst with
                    | Inl atFst => Inr (Witness y (Inl (Inl (rewrite atFst))))
                    | Inr old => Inl old
            | Inr (Witness other (Inl later)) => Inr (Witness other (Inl (Inr later)))
            | Inr (Witness other (Inr later)) => Inr (Witness other (Inr (Inr later))),
        backward = match
          | Inl old => ih.backward (Inl (outer.backward (Inr (inner.backward (Inr old)))))
          | Inr (Witness other (Inl (Inl same))) =>
            ih.backward (Inl (outer.backward (Inr (inner.backward (Inl (Pair.mkInjectiveFst same).flipped)))))
          | Inr (Witness other (Inl (Inr later))) => ih.backward (Inr (Witness other (Inl later)))
          | Inr (Witness other (Inr (Inl same))) =>
            ih.backward (Inl (outer.backward (Inl (Pair.mkInjectiveSnd same).flipped)))
          | Inr (Witness other (Inr (Inr later))) => ih.backward (Inr (Witness other (Inr later)))
      }

--| A vertex is a key of `Map.fromUndirectedEdges edges` exactly when some edge touches it.
theorem Map.fromUndirectedEdgesKey ∀ [auto ord: Ord v] (edges: List (v, v)) (vertex: v):
    (vertex ∈ Map.fromUndirectedEdges edges)
      ↔ (∃ (other: v) => ((vertex, other) ∈ edges) ∨ ((other, vertex) ∈ edges)) :=
  {
    forward = there =>
      match (Map.undirectedFoldKeyIff edges Map.empty vertex).forward there with
        | Inl none => Void.impossible (Bool.falseNotTrue none)
        | Inr touched => touched,
    backward = touched => (Map.undirectedFoldKeyIff edges Map.empty vertex).backward (Inr touched)
  }

test "Set.aboveLeOfContains, Set.belowGeOfContains" :=
  (Set.fromList [2, 5, 9]).above 3 == Some 5 ∧ (Set.fromList [2, 5, 9]).below 8 == Some 5
