--| What each `Map.Raw` operation does to the entries in key order
--| (`Map.Raw.toList`), stated with sorted association lists (`Map.Spec`), and
--| `Map.Raw.Equiv`: two raw maps are equivalent when they have the same
--| entries, whatever their trees' shapes. Each operation respects
--| `Map.Raw.Equiv`, proved from its agreement lemma; that is what lets `Map`
--| (std/Map/Map.sw) lift it to the quotient. `Map.Raw.same` decides it.
-- Stage 0 of docs/proposals/map-equality.md ("Stage 0 results" lists what is
-- and isn't proved).

import Std (Eq)
import Map.Tree (Tip, Bin)

-- Sorted association lists

--| A map's entries in key order, as a list: what the functions below act on.
-- (A type of its own, so that `Map.Spec` belongs to this file, and a dot
-- call such as `xs.filter` on a list doesn't load it.)
type Map.Spec (k: Type) (v: Type) = List (k, v)

--| `value` at `key` in a list sorted by key, as `Map.insertWith` does it:
--| before the first larger key, or combined with the value at an equal key.
def Map.Spec.insertWith [auto ord: Ord k] (f: v → v → v) (key: k) (value: v): (entries: List (k, v)) → List (k, v)
  | [] => [(key, value)]
  | [(kk, vv), ..rest] =>
    match Ord.compare key kk with
      | Less => [(key, value), (kk, vv), ..rest]
      | Equal => [(kk, f value vv), ..rest]
      | Greater => [(kk, vv), ..Map.Spec.insertWith f key value rest]

--| `value` at `key` in a list sorted by key, replacing any value there, as `Map.insert` does it.
def Map.Spec.insert [auto ord: Ord k] (key: k) (value: v) (xs: List (k, v)): List (k, v) :=
  Map.Spec.insertWith (new old => new) key value xs

--| Without the entry at `key`.
def Map.Spec.remove [auto ord: Ord k] (key: k): (entries: List (k, v)) → List (k, v)
  | [] => []
  | [(kk, vv), ..rest] =>
    match Ord.compare key kk with
      | Less => [(kk, vv), ..rest]
      | Equal => rest
      | Greater => [(kk, vv), ..Map.Spec.remove key rest]

--| Every value changed by `f`.
def Map.Spec.mapValues (f: v → w): (entries: List (k, v)) → List (k, w)
  | [] => []
  | [(kk, vv), ..rest] => [(kk, f vv), ..Map.Spec.mapValues f rest]

--| Every value changed by `f`, which also sees its key.
def Map.Spec.mapWithKey (f: k → v → w): (entries: List (k, v)) → List (k, w)
  | [] => []
  | [(kk, vv), ..rest] => [(kk, f kk vv), ..Map.Spec.mapWithKey f rest]

--| Left fold over the entries: `f (f z k1 v1) k2 v2`.
@[tailrec]
def Map.Spec.foldLeft (f: b → k → v → b): (initial: b) → (entries: List (k, v)) → b
  | z, [] => z
  | z, [(kk, vv), ..rest] => Map.Spec.foldLeft f (f z kk vv) rest

--| The pairs inserted in turn into an empty list; a later pair wins.
def Map.Spec.fromList [auto ord: Ord k] (xs: List (k, v)): List (k, v) :=
  List.foldLeft xs [] (l entry => Map.Spec.insert entry.fst entry.snd l)

--| What `Map.filter` does: the entries for which `p` holds, inserted in turn.
def Map.Spec.filter [auto ord: Ord k] (p: k → v → Bool) (xs: List (k, v)): List (k, v) :=
  Map.Spec.foldLeft (l key value => if p key value then Map.Spec.insert key value l else l) [] xs

--| What `Map.union` does: `a`'s entries inserted into `b`'s, so `a`'s values win.
def Map.Spec.union [auto ord: Ord k] (a b: List (k, v)): List (k, v) :=
  Map.Spec.foldLeft (l key value => Map.Spec.insert key value l) b a

--| The value at `key` changed by `f`, as `Map.alter` does it: `None` removes the entry.
def Map.Spec.alter [auto ord: Ord k] (f: Option v → Option v) (key: k) (xs: List (k, v)): List (k, v) :=
  match f (Map.Tree.lookupList key xs) with
    | None => Map.Spec.remove key xs
    | Some value => Map.Spec.insert key value xs

--| The value at `key` changed by `f`, if there is one, as `Map.adjust` does it.
def Map.Spec.adjust [auto ord: Ord k] (f: v → v) (key: k) (xs: List (k, v)): List (k, v) :=
  match Map.Tree.lookupList key xs with
    | None => xs
    | Some old => Map.Spec.insert key (f old) xs

--| `key` is below the list's first key (or the list is empty).
def Map.Spec.BelowHead (ord: Ord k) (key: k): (entries: List (k, v)) → Prop
  | [] => Unit
  | [(kk, _), .._] => Ord.compare key kk = Less

-- One step of each, at a smaller, equal or larger first key.

theorem Map.Spec.insertWithLess ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (kk: k)
    (vv: v) (rest: List (k, v))
    (e: Ord.compare key kk = Less):
    Map.Spec.insertWith f key value [(kk, vv), ..rest] = [(key, value), (kk, vv), ..rest] :=
  rewrite e

theorem Map.Spec.insertWithEqual ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (kk: k)
    (vv: v) (rest: List (k, v))
    (e: Ord.compare key kk = Equal):
    Map.Spec.insertWith f key value [(kk, vv), ..rest] = [(kk, f value vv), ..rest] :=
  rewrite e

theorem Map.Spec.insertWithGreater ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (kk: k)
    (vv: v) (rest: List (k, v))
    (e: Ord.compare key kk = Greater):
    Map.Spec.insertWith f key value [(kk, vv), ..rest] = [(kk, vv), ..Map.Spec.insertWith f key value rest] :=
  rewrite e

theorem Map.Spec.removeLess ∀ [auto ord: Ord k] (key kk: k) (vv: v) (rest: List (k, v))
    (e: Ord.compare key kk = Less):
    Map.Spec.remove key [(kk, vv), ..rest] = [(kk, vv), ..rest] :=
  rewrite e

theorem Map.Spec.removeEqual ∀ [auto ord: Ord k] (key kk: k) (vv: v) (rest: List (k, v))
    (e: Ord.compare key kk = Equal):
    Map.Spec.remove key [(kk, vv), ..rest] = rest :=
  rewrite e

theorem Map.Spec.removeGreater ∀ [auto ord: Ord k] (key kk: k) (vv: v) (rest: List (k, v))
    (e: Ord.compare key kk = Greater):
    Map.Spec.remove key [(kk, vv), ..rest] = [(kk, vv), ..Map.Spec.remove key rest] :=
  rewrite e

-- Trees and their entries

--| Rebalancing doesn't change the entries.
theorem Map.Tree.balanceOnto ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v) (acc: List (k, v)):
    Map.Tree.toListOnto (Map.Tree.balance l key value r) acc = Map.Tree.toListOnto (Map.Tree.bin l key value r) acc :=
  Map.Tree.rebuildOnto (Map.Tree.shape l r) l key value r acc

--| A list operation that passes over every entry below `key` passes over a
--| whole tree whose keys are below `hi`, when `key` isn't below `hi`.
theorem Map.Tree.pastOnto ∀ [auto ord: Ord k] (g: List (k, v) → List (k, v)) (key: k)
    (step: ∀ (kk: k) (vv: v) (rest: List (k, v)) => Ord.compare key kk = Greater
      → g [(kk, vv), ..rest] = [(kk, vv), ..g rest])
    (lo: Option k) (hi: k) (t: Map.Tree k v) (ys: List (k, v))
    (w: Map.Tree.Within ord lo (Some hi) t)
    (h: Ord.compare key hi ≠ Less):
    g (Map.Tree.toListOnto t ys) = Map.Tree.toListOnto t (g ys) :=
  match t, w with
    | Tip, w => byComputing
    | Bin s l kk vv r, Both (Both a b) (Both wl wr) =>
      match e: Ord.compare key kk with
        | Less => Void.impossible (h (ord.trans key kk hi e b))
        | Equal => Void.impossible (h (rewrite ord.equal key kk e then b))
        | Greater =>
          Eq.trans
            (Map.Tree.pastOnto g key step lo kk l [(kk, vv), ..Map.Tree.toListOnto r ys] wl (x =>
              Ordering.greaterNotLess (Eq.trans e.flipped x)))
            (Eq.cong
              (zs => Map.Tree.toListOnto l zs)
              (Eq.trans
                (step kk vv (Map.Tree.toListOnto r ys) e)
                (Eq.cong (zs => [(kk, vv), ..zs]) (Map.Tree.pastOnto g key step (Some kk) hi r ys wr h))))

-- Agreement: what each operation does to the entries

theorem Map.Tree.insertWithOnto ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (lo hi: Option k)
    (t: Map.Tree k v) (acc: List (k, v))
    (w: Map.Tree.Within ord lo hi t)
    (bh: Map.Spec.BelowHead ord key acc):
    Map.Tree.toListOnto (Map.Tree.insertWith f key value t) acc
      = Map.Spec.insertWith f key value (Map.Tree.toListOnto t acc) :=
  match t, acc, w with
    | Tip, [], w => byComputing
    | Tip, [(a, x), ..rest], w => Eq.flipped (Map.Spec.insertWithLess f key value a x rest bh)
    | Bin s l kk vv r, acc, Both (Both akk bkk) (Both wl wr) =>
      match e: Ord.compare key kk with
        | Less =>
          Eq.trans
            (Map.Tree.balanceOnto (Map.Tree.insertWith f key value l) kk vv r acc)
            (Map.Tree.insertWithOnto f key value lo (Some kk) l [(kk, vv), ..Map.Tree.toListOnto r acc] wl e)
        | Equal =>
          Eq.flipped
            (Eq.trans
              (Map.Tree.pastOnto
                (Map.Spec.insertWith f key value)
                key
                (Map.Spec.insertWithGreater f key value)
                lo
                kk
                l
                [(kk, vv), ..Map.Tree.toListOnto r acc]
                wl
                (x => Ordering.equalNotLess (Eq.trans e.flipped x)))
              (Eq.cong
                (zs => Map.Tree.toListOnto l zs)
                (Map.Spec.insertWithEqual f key value kk vv (Map.Tree.toListOnto r acc) e)))
        | Greater =>
          calc Map.Tree.toListOnto (Map.Tree.balance l kk vv (Map.Tree.insertWith f key value r)) acc
            _ = Map.Tree.toListOnto l [(kk, vv), ..Map.Tree.toListOnto (Map.Tree.insertWith f key value r) acc] :=
              Map.Tree.balanceOnto l kk vv (Map.Tree.insertWith f key value r) acc
            _ = Map.Tree.toListOnto l [(kk, vv), ..Map.Spec.insertWith f key value (Map.Tree.toListOnto r acc)] :=
              Eq.cong
                (zs => Map.Tree.toListOnto l [(kk, vv), ..zs])
                (Map.Tree.insertWithOnto f key value (Some kk) hi r acc wr bh)
            _ = Map.Tree.toListOnto l (Map.Spec.insertWith f key value [(kk, vv), ..Map.Tree.toListOnto r acc]) :=
              Eq.cong
                (zs => Map.Tree.toListOnto l zs)
                (Eq.flipped (Map.Spec.insertWithGreater f key value kk vv (Map.Tree.toListOnto r acc) e))
            _ = Map.Spec.insertWith f key value (Map.Tree.toListOnto l [(kk, vv), ..Map.Tree.toListOnto r acc]) :=
              Eq.flipped
                (Map.Tree.pastOnto
                  (Map.Spec.insertWith f key value)
                  key
                  (Map.Spec.insertWithGreater f key value)
                  lo
                  kk
                  l
                  [(kk, vv), ..Map.Tree.toListOnto r acc]
                  wl
                  (x => Ordering.greaterNotLess (Eq.trans e.flipped x)))

--| Taking the smallest entry off a node leaves the rest in order.
theorem Map.Tree.deleteMinOnto ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v) (acc: List (k, v)):
    [(Map.Tree.minKey key l, Map.Tree.minValue value l), ..Map.Tree.toListOnto (Map.Tree.deleteMin l key value r) acc]
      = Map.Tree.toListOnto l [(key, value), ..Map.Tree.toListOnto r acc] :=
  match l with
    | Tip => byComputing
    | Bin s ll lk lv lr =>
      Eq.trans
        (Eq.cong
          (zs => [(Map.Tree.minKey lk ll, Map.Tree.minValue lv ll), ..zs])
          (Map.Tree.balanceOnto (Map.Tree.deleteMin ll lk lv lr) key value r acc))
        (Map.Tree.deleteMinOnto ll lk lv lr [(key, value), ..Map.Tree.toListOnto r acc])

theorem Map.Tree.glueOnto ∀ (l r: Map.Tree k v) (acc: List (k, v)):
    Map.Tree.toListOnto (Map.Tree.glue l r) acc = Map.Tree.toListOnto l (Map.Tree.toListOnto r acc) :=
  match l, r with
    | Tip, r => byComputing
    | Bin s ll lk lv lr, Tip => byComputing
    | Bin s ll lk lv lr, Bin s2 rl rk rv rr =>
      Eq.trans
        (Map.Tree.balanceOnto
          (Bin s ll lk lv lr)
          (Map.Tree.minKey rk rl)
          (Map.Tree.minValue rv rl)
          (Map.Tree.deleteMin rl rk rv rr)
          acc)
        (Eq.cong (zs => Map.Tree.toListOnto (Bin s ll lk lv lr) zs) (Map.Tree.deleteMinOnto rl rk rv rr acc))

theorem Map.Tree.removeOnto ∀ [auto ord: Ord k] (key: k) (lo hi: Option k) (t: Map.Tree k v) (acc: List (k, v))
    (w: Map.Tree.Within ord lo hi t)
    (bh: Map.Spec.BelowHead ord key acc):
    Map.Tree.toListOnto (Map.Tree.remove key t) acc = Map.Spec.remove key (Map.Tree.toListOnto t acc) :=
  match t, acc, w with
    | Tip, [], w => byComputing
    | Tip, [(a, x), ..rest], w => Eq.flipped (Map.Spec.removeLess key a x rest bh)
    | Bin s l kk vv r, acc, Both (Both akk bkk) (Both wl wr) =>
      match e: Ord.compare key kk with
        | Less =>
          Eq.trans
            (Map.Tree.balanceOnto (Map.Tree.remove key l) kk vv r acc)
            (Map.Tree.removeOnto key lo (Some kk) l [(kk, vv), ..Map.Tree.toListOnto r acc] wl e)
        | Equal =>
          Eq.trans
            (Map.Tree.glueOnto l r acc)
            (Eq.flipped
              (Eq.trans
                (Map.Tree.pastOnto
                  (Map.Spec.remove key)
                  key
                  (Map.Spec.removeGreater key)
                  lo
                  kk
                  l
                  [(kk, vv), ..Map.Tree.toListOnto r acc]
                  wl
                  (x => Ordering.equalNotLess (Eq.trans e.flipped x)))
                (Eq.cong
                  (zs => Map.Tree.toListOnto l zs)
                  (Map.Spec.removeEqual key kk vv (Map.Tree.toListOnto r acc) e))))
        | Greater =>
          calc Map.Tree.toListOnto (Map.Tree.balance l kk vv (Map.Tree.remove key r)) acc
            _ = Map.Tree.toListOnto l [(kk, vv), ..Map.Tree.toListOnto (Map.Tree.remove key r) acc] :=
              Map.Tree.balanceOnto l kk vv (Map.Tree.remove key r) acc
            _ = Map.Tree.toListOnto l [(kk, vv), ..Map.Spec.remove key (Map.Tree.toListOnto r acc)] :=
              Eq.cong (zs => Map.Tree.toListOnto l [(kk, vv), ..zs]) (Map.Tree.removeOnto key (Some kk) hi r acc wr bh)
            _ = Map.Tree.toListOnto l (Map.Spec.remove key [(kk, vv), ..Map.Tree.toListOnto r acc]) :=
              Eq.cong
                (zs => Map.Tree.toListOnto l zs)
                (Eq.flipped (Map.Spec.removeGreater key kk vv (Map.Tree.toListOnto r acc) e))
            _ = Map.Spec.remove key (Map.Tree.toListOnto l [(kk, vv), ..Map.Tree.toListOnto r acc]) :=
              Eq.flipped
                (Map.Tree.pastOnto
                  (Map.Spec.remove key)
                  key
                  (Map.Spec.removeGreater key)
                  lo
                  kk
                  l
                  [(kk, vv), ..Map.Tree.toListOnto r acc]
                  wl
                  (x => Ordering.greaterNotLess (Eq.trans e.flipped x)))

theorem Map.Tree.mapOnto ∀ (f: v → w) (t: Map.Tree k v) (acc: List (k, v)):
    Map.Tree.toListOnto (Map.Tree.map f t) (Map.Spec.mapValues f acc)
      = Map.Spec.mapValues f (Map.Tree.toListOnto t acc) :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      Eq.trans
        (Eq.cong (zs => Map.Tree.toListOnto (Map.Tree.map f l) [(kk, f vv), ..zs]) (Map.Tree.mapOnto f r acc))
        (Map.Tree.mapOnto f l [(kk, vv), ..Map.Tree.toListOnto r acc])

theorem Map.Tree.mapWithKeyOnto ∀ (f: k → v → w) (t: Map.Tree k v) (acc: List (k, v)):
    Map.Tree.toListOnto (Map.Tree.mapWithKey f t) (Map.Spec.mapWithKey f acc)
      = Map.Spec.mapWithKey f (Map.Tree.toListOnto t acc) :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      Eq.trans
        (Eq.cong
          (zs => Map.Tree.toListOnto (Map.Tree.mapWithKey f l) [(kk, f kk vv), ..zs])
          (Map.Tree.mapWithKeyOnto f r acc))
        (Map.Tree.mapWithKeyOnto f l [(kk, vv), ..Map.Tree.toListOnto r acc])

theorem Map.Tree.foldLeftOnto ∀ (f: b → k → v → b) (z: b) (t: Map.Tree k v) (acc: List (k, v)):
    Map.Spec.foldLeft f z (Map.Tree.toListOnto t acc) = Map.Spec.foldLeft f (Map.Tree.foldLeft f z t) acc :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      Eq.trans
        (Map.Tree.foldLeftOnto f z l [(kk, vv), ..Map.Tree.toListOnto r acc])
        (Map.Tree.foldLeftOnto f (f (Map.Tree.foldLeft f z l) kk vv) r acc)

--| A property of the accumulator that every step keeps holds at the end of a
--| `Map.Spec.foldLeft` if it holds at the start ([`Map.Spec.foldLeftHits`] is
--| the version where one entry establishes it).
theorem Map.Spec.foldLeftKeeps ∀ [q: b → Prop] (f: b → k → v → b) (xs: List (k, v)) (z: b)
    (keeps: ∀ (acc: b) (kk: k) (vv: v) => q acc → q (f acc kk vv)) (start: q z):
    q (Map.Spec.foldLeft f z xs) :=
  match xs with
    | [] => start
    | [(kk, vv), ..rest] => Map.Spec.foldLeftKeeps [q := q] f rest (f z kk vv) keeps (keeps z kk vv start)

--| A fold over entries reaches a property `q` once it meets an entry that sets
--| it: if every step keeps `q` and the step on `(kk, vv)` makes `q` true
--| whatever the accumulator was, `q` holds at the end of `Map.Spec.foldLeft`
--| whenever `(kk, vv) ∈ xs`. With `Map.foldLeftToList` it speaks of
--| `Map.foldLeft` on a map: use it to show the fold has the contribution of
--| a particular entry (found by `Map.memToList`).
theorem Map.Spec.foldLeftHits ∀ [q: b → Prop] (f: b → k → v → b) (xs: List (k, v)) (z: b) (kk: k) (vv: v)
    (member: (kk, vv) ∈ xs)
    (keeps: ∀ (acc: b) (x: k) (y: v) => q acc → q (f acc x y)) (hits: ∀ (acc: b) => q (f acc kk vv)):
    q (Map.Spec.foldLeft f z xs) :=
  match xs with
    | [(k1, v1), ..rest] =>
      match member with
        | Inl same =>
          Map.Spec.foldLeftKeeps
            [q := q]
            f
            rest
            (f z k1 v1)
            keeps
            (rewrite Eq.cong Pair.fst same, Eq.cong Pair.snd same then hits z)
        | Inr inRest => Map.Spec.foldLeftHits [q := q] f rest (f z k1 v1) kk vv inRest keeps hits

--| With the stored sizes right, a tree has `size` entries.
theorem Map.Tree.lengthOnto ∀ (t: Map.Tree k v) (acc: List (k, v))
    (st: Map.Tree.Sized t):
    List.length (Map.Tree.toListOnto t acc) = Map.Tree.size t + List.length acc :=
  match t, st with
    | Tip, st => byComputing
    | Bin s l kk vv r, Both e (Both sl sr) =>
      calc (l.toListOnto [(kk, vv), ..r.toListOnto acc]).length
        _ = l.size + (r.toListOnto acc).length + 1 := Map.Tree.lengthOnto l [(kk, vv), ..Map.Tree.toListOnto r acc] sl
        _ = l.size + (r.size + acc.length) + 1 := Eq.cong (n => Map.Tree.size l + Succ n) (Map.Tree.lengthOnto r acc sr)
        _ = l.size + (r.size + acc.length) + 1 := Nat.addSucc (Map.Tree.size l) (Map.Tree.size r + List.length acc)
        _ = Succ (l.size + r.size + acc.length) :=
          Eq.cong Succ (Eq.flipped (Nat.addAssoc (Map.Tree.size l) (Map.Tree.size r) (List.length acc)))
        _ = s + acc.length := Eq.cong (n => n + List.length acc) e.flipped

-- The same for raw maps.

theorem Map.Raw.toListEmpty [auto ord: Ord k]: Map.Raw.toList (Map.Raw.empty: Map.Raw k v) = [] := byComputing

theorem Map.Raw.toListInsertWith ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (m: Map.Raw k v):
    Map.Raw.toList (Map.Raw.insertWith f key value m) = Map.Spec.insertWith f key value (Map.Raw.toList m) :=
  Map.Tree.insertWithOnto f key value None None m.tree [] m.ordered Trivial

theorem Map.Raw.toListInsert ∀ [auto ord: Ord k] (key: k) (value: v) (m: Map.Raw k v):
    Map.Raw.toList (Map.Raw.insert key value m) = Map.Spec.insert key value (Map.Raw.toList m) :=
  Map.Raw.toListInsertWith (new old => new) key value m

theorem Map.Raw.toListSingleton ∀ [auto ord: Ord k] (key: k) (value: v):
    Map.Raw.toList (Map.Raw.singleton key value: Map.Raw k v) = [(key, value)] :=
  byComputing

theorem Map.Raw.toListRemove ∀ [auto ord: Ord k] (key: k) (m: Map.Raw k v):
    Map.Raw.toList (Map.Raw.remove key m) = Map.Spec.remove key (Map.Raw.toList m) :=
  Map.Tree.removeOnto key None None m.tree [] m.ordered Trivial

theorem Map.Raw.toListMap ∀ (f: v → w) (m: Map.Raw k v [ord := o]):
    Map.Raw.toList (Map.Raw.map f m) = Map.Spec.mapValues f (Map.Raw.toList m) :=
  Map.Tree.mapOnto f m.tree []

theorem Map.Raw.toListMapWithKey ∀ (f: k → v → w) (m: Map.Raw k v [ord := o]):
    Map.Raw.toList (Map.Raw.mapWithKey f m) = Map.Spec.mapWithKey f (Map.Raw.toList m) :=
  Map.Tree.mapWithKeyOnto f m.tree []

--| Changing every value leaves as many entries.
theorem Map.Spec.lengthMapValues ∀ (f: v → w) (entries: List (k, v)):
    List.length (Map.Spec.mapValues f entries) = List.length entries :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] => rewrite Map.Spec.lengthMapValues f rest

theorem Map.Raw.foldLeftToList ∀ (f: b → k → v → b) (z: b) (m: Map.Raw k v [ord := o]):
    Map.Raw.foldLeft f z m = Map.Spec.foldLeft f z (Map.Raw.toList m) :=
  Eq.flipped (Map.Tree.foldLeftOnto f z m.tree [])

--| `Map.Tree.any` over a tree is `List.any` over its entries followed by `acc`.
theorem Map.Tree.anyOnto ∀ (p: k → v → Bool) (t: Map.Tree k v) (acc: List (k, v)):
    List.any (Map.Tree.toListOnto t acc) (e => p e.fst e.snd)
      = (if Map.Tree.any p t then True else List.any acc (e => p e.fst e.snd)) :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      rewrite Map.Tree.anyOnto p l [(kk, vv), ..Map.Tree.toListOnto r acc], Map.Tree.anyOnto p r acc then
        match Map.Tree.any p l with
          | True => byComputing
          | False =>
            match p kk vv with
              | True => byComputing
              | False =>
                match Map.Tree.any p r with
                  | True => byComputing
                  | False => byComputing

--| `Map.Tree.all` over a tree is `List.all` over its entries followed by `acc`.
theorem Map.Tree.allOnto ∀ (p: k → v → Bool) (t: Map.Tree k v) (acc: List (k, v)):
    List.all (Map.Tree.toListOnto t acc) (e => p e.fst e.snd)
      = (if Map.Tree.all p t then List.all acc (e => p e.fst e.snd) else False) :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      rewrite Map.Tree.allOnto p l [(kk, vv), ..Map.Tree.toListOnto r acc], Map.Tree.allOnto p r acc then
        match Map.Tree.all p l with
          | False => byComputing
          | True =>
            match p kk vv with
              | False => byComputing
              | True =>
                match Map.Tree.all p r with
                  | True => byComputing
                  | False => byComputing

--| `Map.Tree.find` over a tree is `List.find` over its entries followed by `acc`.
theorem Map.Tree.findOnto ∀ (p: k → v → Bool) (t: Map.Tree k v) (acc: List (k, v)):
    List.find (Map.Tree.toListOnto t acc) (e => p e.fst e.snd)
      = (match Map.Tree.find p t with
        | Some found => Some found
        | None => List.find acc (e => p e.fst e.snd)) :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      rewrite Map.Tree.findOnto p l [(kk, vv), ..Map.Tree.toListOnto r acc] then
        match Map.Tree.find p l with
          | Some _ => byComputing
          | None =>
            match p kk vv with
              | True => byComputing
              | False =>
                rewrite Map.Tree.findOnto p r acc then
                  match Map.Tree.find p r with
                    | Some _ => byComputing
                    | None => byComputing

--| `Map.Tree.findMap` over a tree is `List.findMap` over its entries followed by `acc`.
theorem Map.Tree.findMapOnto ∀ (f: k → v → Option b) (t: Map.Tree k v) (acc: List (k, v)):
    List.findMap (Map.Tree.toListOnto t acc) (e => f e.fst e.snd)
      = (match Map.Tree.findMap f t with
        | Some found => Some found
        | None => List.findMap acc (e => f e.fst e.snd)) :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      rewrite Map.Tree.findMapOnto f l [(kk, vv), ..Map.Tree.toListOnto r acc] then
        match Map.Tree.findMap f l with
          | Some _ => byComputing
          | None =>
            match f kk vv with
              | Some _ => byComputing
              | None =>
                rewrite Map.Tree.findMapOnto f r acc then
                  match Map.Tree.findMap f r with
                    | Some _ => byComputing
                    | None => byComputing

theorem Map.Raw.findToList ∀ (p: k → v → Bool) (m: Map.Raw k v [ord := o]):
    Map.Raw.find p m = List.find (Map.Raw.toList m) (e => p e.fst e.snd) :=
  match c: Map.Tree.find p m.tree with
    | Some _ => rewrite Map.Tree.findOnto p m.tree [], c
    | None => rewrite Map.Tree.findOnto p m.tree [], c

theorem Map.Raw.findMapToList ∀ (f: k → v → Option b) (m: Map.Raw k v [ord := o]):
    Map.Raw.findMap f m = List.findMap (Map.Raw.toList m) (e => f e.fst e.snd) :=
  match c: Map.Tree.findMap f m.tree with
    | Some _ => rewrite Map.Tree.findMapOnto f m.tree [], c
    | None => rewrite Map.Tree.findMapOnto f m.tree [], c

theorem Map.Raw.findRespects ∀ (p: k → v → Bool) (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.Equiv m n):
    Map.Raw.find p m = Map.Raw.find p n :=
  calc Map.Raw.find p m
    _ = List.find (Map.Raw.toList m) (e => p e.fst e.snd) := Map.Raw.findToList p m
    _ = List.find (Map.Raw.toList n) (e => p e.fst e.snd) := Eq.cong (l => List.find l (e => p e.fst e.snd)) h
    _ = Map.Raw.find p n := (Map.Raw.findToList p n).flipped

theorem Map.Raw.findMapRespects ∀ (f: k → v → Option b) (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.Equiv m n):
    Map.Raw.findMap f m = Map.Raw.findMap f n :=
  calc Map.Raw.findMap f m
    _ = List.findMap (Map.Raw.toList m) (e => f e.fst e.snd) := Map.Raw.findMapToList f m
    _ = List.findMap (Map.Raw.toList n) (e => f e.fst e.snd) := Eq.cong (l => List.findMap l (e => f e.fst e.snd)) h
    _ = Map.Raw.findMap f n := (Map.Raw.findMapToList f n).flipped

theorem Map.Raw.anyToList ∀ (p: k → v → Bool) (m: Map.Raw k v [ord := o]):
    Map.Raw.any p m = List.any (Map.Raw.toList m) (e => p e.fst e.snd) :=
  match c: Map.Tree.any p m.tree with
    | True => rewrite Map.Tree.anyOnto p m.tree [], c
    | False => rewrite Map.Tree.anyOnto p m.tree [], c

theorem Map.Raw.allToList ∀ (p: k → v → Bool) (m: Map.Raw k v [ord := o]):
    Map.Raw.all p m = List.all (Map.Raw.toList m) (e => p e.fst e.snd) :=
  match c: Map.Tree.all p m.tree with
    | True => rewrite Map.Tree.allOnto p m.tree [], c
    | False => rewrite Map.Tree.allOnto p m.tree [], c

theorem Map.Raw.anyRespects ∀ (p: k → v → Bool) (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.Equiv m n):
    Map.Raw.any p m = Map.Raw.any p n :=
  calc Map.Raw.any p m
    _ = List.any (Map.Raw.toList m) (e => p e.fst e.snd) := Map.Raw.anyToList p m
    _ = List.any (Map.Raw.toList n) (e => p e.fst e.snd) := Eq.cong (l => List.any l (e => p e.fst e.snd)) h
    _ = Map.Raw.any p n := (Map.Raw.anyToList p n).flipped

theorem Map.Raw.allRespects ∀ (p: k → v → Bool) (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.Equiv m n):
    Map.Raw.all p m = Map.Raw.all p n :=
  calc Map.Raw.all p m
    _ = List.all (Map.Raw.toList m) (e => p e.fst e.snd) := Map.Raw.allToList p m
    _ = List.all (Map.Raw.toList n) (e => p e.fst e.snd) := Eq.cong (l => List.all l (e => p e.fst e.snd)) h
    _ = Map.Raw.all p n := (Map.Raw.allToList p n).flipped

theorem Map.Raw.getToList ∀ [auto ord: Ord k] (key: k) (m: Map.Raw k v):
    Map.Raw.get key m = Map.Tree.lookupList key (Map.Raw.toList m) :=
  Map.Tree.getLookup key None None m.tree m.ordered

theorem Map.Raw.sizeToList ∀ (m: Map.Raw k v [ord := o]): Map.Raw.size m = List.length (Map.Raw.toList m) :=
  Eq.flipped (Eq.trans (Map.Tree.lengthOnto m.tree [] m.sized) (Nat.addZero (Map.Tree.size m.tree)))

--| A fold whose step agrees with a list step gives the list fold's entries.
theorem Map.Raw.toListFold ∀ [auto ord: Ord k]
    (g: Map.Raw k v → k → v → Map.Raw k v) (h: List (k, v) → k → v → List (k, v))
    (step: ∀ (m: Map.Raw k v) (key: k) (value: v) => Map.Raw.toList (g m key value) = h (Map.Raw.toList m) key value)
    (m: Map.Raw k v) (xs: List (k, v)):
    Map.Raw.toList (Map.Spec.foldLeft g m xs) = Map.Spec.foldLeft h (Map.Raw.toList m) xs :=
  match xs with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      Eq.trans (Map.Raw.toListFold g h step (g m kk vv) rest) (Eq.cong (l => Map.Spec.foldLeft h l rest) (step m kk vv))

theorem Map.Raw.toListFromListOnto ∀ [auto ord: Ord k] (m: Map.Raw k v) (xs: List (k, v)):
    Map.Raw.toList (List.foldLeft xs m (acc entry => Map.Raw.insert entry.fst entry.snd acc))
      = List.foldLeft xs (Map.Raw.toList m) (l entry => Map.Spec.insert entry.fst entry.snd l) :=
  match xs with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      Eq.trans
        (Map.Raw.toListFromListOnto (Map.Raw.insert kk vv m) rest)
        (Eq.cong
          (l => List.foldLeft rest l (l2 entry => Map.Spec.insert entry.fst entry.snd l2))
          (Map.Raw.toListInsert kk vv m))

theorem Map.Raw.toListFromList ∀ [auto ord: Ord k] (xs: List (k, v)):
    Map.Raw.toList (Map.Raw.fromList xs: Map.Raw k v) = Map.Spec.fromList xs :=
  Map.Raw.toListFromListOnto Map.Raw.empty xs

theorem Map.Raw.toListFilterStep ∀ [auto ord: Ord k] (p: k → v → Bool) (m: Map.Raw k v) (key: k) (value: v):
    Map.Raw.toList (if p key value then Map.Raw.insert key value m else m)
      = (if p key value then Map.Spec.insert key value (Map.Raw.toList m) else Map.Raw.toList m) :=
  match c: p key value with
    | True => Map.Raw.toListInsert key value m
    | False => byComputing

theorem Map.Raw.toListAlter ∀ [auto ord: Ord k] (f: Option v → Option v) (key: k) (m: Map.Raw k v):
    Map.Raw.toList (Map.Raw.alter f key m) = Map.Spec.alter f key (Map.Raw.toList m) :=
  rewrite Map.Raw.getToList key m then
    match c: f (Map.Tree.lookupList key (Map.Raw.toList m)) with
      | None => Map.Raw.toListRemove key m
      | Some value => Map.Raw.toListInsert key value m

theorem Map.Raw.toListAdjust ∀ [auto ord: Ord k] (f: v → v) (key: k) (m: Map.Raw k v):
    Map.Raw.toList (Map.Raw.adjust f key m) = Map.Spec.adjust f key (Map.Raw.toList m) :=
  rewrite Map.Raw.getToList key m then
    match c: Map.Tree.lookupList key (Map.Raw.toList m) with
      | None => byComputing
      | Some old => Map.Raw.toListInsert key (f old) m

-- The entries are in strictly increasing key order

--| Every key is above `bound`, each above the one before.
def Map.Spec.Ascending (ord: Ord k): (bound: Option k) → (entries: List (k, v)) → Prop
  | _, [] => Unit
  | lo, [(kk, _), ..rest] => (Map.Tree.Above ord lo kk) ∧ (Map.Spec.Ascending ord (Some kk) rest)

--| The keys are in ascending order by `ord`, each above the one before.
def Map.Spec.Sorted (ord: Ord k) (xs: List (k, v)): Prop := Map.Spec.Ascending ord None xs

--| The list can follow keys below `bound`: it's empty, or its first key isn't below `bound`.
def Map.Spec.Fits (ord: Ord k): (bound: Option k) → (entries: List (k, v)) → Prop
  | _, [] => Unit
  | None, [(_, _), .._] => Void
  | Some h, [(kk, _), .._] => Ord.compare kk h ≠ Less

--| `x < y` and `y <= z` give `x < z`.
theorem Map.Spec.lessOfLessLe ∀ (ord: Ord k) (x y z: k)
    (e: Ord.compare x y = Less)
    (h: Ord.compare z y ≠ Less):
    Ord.compare x z = Less :=
  match c: Ord.compare y z with
    | Less => ord.trans x y z e c
    | Equal => rewrite Eq.flipped (ord.equal y z c) then e
    | Greater => Void.impossible (h (Map.Tree.lessOfGreater ord y z c))

--| Every key of an ascending list is above its lower bound.
theorem Map.Spec.keysAbove ∀ (ord: Ord k) (key: k) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs)
    (h: key ∈ List.map xs Pair.fst):
    Map.Tree.Above ord lo key :=
  match lo, xs, asc, h with
    | lo, [], asc, m => m.impossible
    | lo, [(kk, vv), ..rest], Both above arest, Inl e => rewrite <- e then above
    | None, [(kk, vv), ..rest], Both above arest, Inr m => Trivial
    | Some low, [(kk, vv), ..rest], Both above arest, Inr m =>
      ord.trans low kk key above (Map.Spec.keysAbove ord key (Some kk) rest arest m)

--| The keys of an ascending list ascend: each is below all the ones after it.
theorem Map.Spec.pairwiseKeys ∀ (ord: Ord k) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs):
    List.Pairwise (a b => Ord.compare a b = Less) (List.map xs Pair.fst) :=
  match xs, asc with
    | [], asc => Trivial
    | [(kk, vv), ..rest], Both above arest =>
      Both
        (List.allOfMem (b => Ord.compare kk b = Less) (List.map rest Pair.fst) (key member =>
          Map.Spec.keysAbove ord key (Some kk) rest arest member))
        (Map.Spec.pairwiseKeys ord (Some kk) rest arest)

--| The keys of an ascending list don't repeat.
theorem Map.Spec.keysDistinct ∀ (ord: Ord k) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs):
    List.Distinct (List.map xs Pair.fst) :=
  match xs, asc with
    | [], asc => Trivial
    | [(kk, vv), ..rest], Both above arest =>
      Both
        (m =>
          Ordering.lessNotEqual
            (Eq.trans (Eq.flipped (Map.Spec.keysAbove ord kk (Some kk) rest arest m)) (Ord.compareSelf kk)))
        (Map.Spec.keysDistinct ord (Some kk) rest arest)

theorem Map.Spec.ascendingAbove ∀ (ord: Ord k) (lo: Option k) (kk: k) (hi: Option k) (acc: List (k, v))
    (b: Map.Tree.Below ord kk hi)
    (asc: Map.Spec.Ascending ord lo acc)
    (fits: Map.Spec.Fits ord hi acc):
    Map.Spec.Ascending ord (Some kk) acc :=
  match hi, acc, asc with
    | hi, [], asc => Trivial
    | Some h, [(a, x), ..rest], Both aa arest => Both (Map.Spec.lessOfLessLe ord kk h a b fits) arest

theorem Map.Tree.ascendingOnto ∀ (ord: Ord k) (lo hi: Option k) (t: Map.Tree k v) (acc: List (k, v))
    (w: Map.Tree.Within ord lo hi t)
    (asc: Map.Spec.Ascending ord lo acc)
    (fits: Map.Spec.Fits ord hi acc):
    Map.Spec.Ascending ord lo (Map.Tree.toListOnto t acc) :=
  match t, w with
    | Tip, w => asc
    | Bin s l kk vv r, Both (Both akk bkk) (Both wl wr) =>
      Map.Tree.ascendingOnto ord lo
        (Some kk)
        l
        [(kk, vv), ..Map.Tree.toListOnto r acc]
        wl
        (Both akk
          (Map.Tree.ascendingOnto ord
            (Some kk)
            hi
            r
            acc
            wr
            (Map.Spec.ascendingAbove ord lo kk hi acc bkk asc fits)
            fits))
        (x => Ordering.equalNotLess (Eq.trans (Ord.compareSelf kk).flipped x))

theorem Map.Raw.toListSorted ∀ [auto ord: Ord k] (m: Map.Raw k v): Map.Spec.Sorted ord (Map.Raw.toList m) :=
  Map.Tree.ascendingOnto ord None None m.tree [] m.ordered Trivial Trivial

--| In a list whose keys are all above `lo`, no key at or below `lo` is found.
theorem Map.Spec.lookupBelow ∀ [auto ord: Ord k] (key lo: k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord (Some lo) xs)
    (h: Ord.compare key lo ≠ Greater):
    Map.Tree.lookupList key xs = None :=
  match xs, asc with
    | [], asc => byComputing
    | [(a, x), ..rest], Both la arest =>
      rewrite Map.Tree.lessOfLeLess ord key lo a h la then
        Map.Spec.lookupBelow key a rest arest (z =>
          Ordering.lessNotGreater (Eq.trans (Eq.flipped (Map.Tree.lessOfLeLess ord key lo a h la)) z))

theorem Map.Spec.lookupHead ∀ [auto ord: Ord k] (key: k) (value: v) (rest: List (k, v)):
    Map.Tree.lookupList key [(key, value), ..rest] = Some value :=
  rewrite Ord.compareSelf key

theorem Map.Spec.lookupEqualHead ∀ [auto ord: Ord k] (key kk: k) (vv: v) (rest: List (k, v))
    (e: Ord.compare key kk = Equal):
    Map.Tree.lookupList key [(kk, vv), ..rest] = Some vv :=
  rewrite e

theorem Map.Spec.lookupSkip ∀ [auto ord: Ord k] (key kk: k) (vv: v) (rest: List (k, v))
    (ne: Ord.compare key kk ≠ Equal):
    Map.Tree.lookupList key [(kk, vv), ..rest] = Map.Tree.lookupList key rest :=
  match c: Ord.compare key kk with
    | Less => byComputing
    | Equal => (ne byComputing).impossible
    | Greater => byComputing

--| A key below the first of a sorted list isn't in it.
theorem Map.Spec.lookupAbsentHead ∀ [auto ord: Ord k] (key kk: k) (vv: v) (rest: List (k, v))
    (e: Ord.compare key kk = Less)
    (asc: Map.Spec.Ascending ord (Some kk) rest):
    Map.Tree.lookupList key [(kk, vv), ..rest] = None :=
  Eq.trans
    (Map.Spec.lookupSkip key kk vv rest (z => Ordering.lessNotEqual (Eq.trans e.flipped z)))
    (Map.Spec.lookupBelow key kk rest asc (z => Ordering.lessNotGreater (Eq.trans e.flipped z)))

--| Two sorted lists with equal first keys that find the same thing
--| everywhere find the same thing in their tails.
theorem Map.Spec.tailsAgree ∀ [auto ord: Ord k] (a: k) (x: v) (xs: List (k, v)) (b: k) (y: v) (ys: List (k, v))
    (eab: Ord.compare a b = Equal)
    (axs: Map.Spec.Ascending ord (Some a) xs)
    (bys: Map.Spec.Ascending ord (Some b) ys)
    (same: ∀ (key: k) => Map.Tree.lookupList key [(a, x), ..xs] = Map.Tree.lookupList key [(b, y), ..ys]) (key: k):
    Map.Tree.lookupList key xs = Map.Tree.lookupList key ys :=
  match d: Ord.compare key a with
    | Less =>
      Eq.trans
        (Map.Spec.lookupBelow key a xs axs (z => Ordering.lessNotGreater (Eq.trans d.flipped z)))
        (Eq.flipped
          (Map.Spec.lookupBelow key b ys bys (z =>
            Ordering.lessNotGreater (Eq.trans d.flipped (rewrite ord.equal a b eab then z)))))
    | Equal =>
      Eq.trans
        (Map.Spec.lookupBelow key a xs axs (z => Ordering.equalNotGreater (Eq.trans d.flipped z)))
        (Eq.flipped
          (Map.Spec.lookupBelow key b ys bys (z =>
            Ordering.equalNotGreater (Eq.trans d.flipped (rewrite ord.equal a b eab then z)))))
    | Greater =>
      calc Map.Tree.lookupList key xs
        _ = Map.Tree.lookupList key [(a, x), ..xs] :=
          Eq.flipped (Map.Spec.lookupSkip key a x xs (z => Ordering.greaterNotEqual (Eq.trans d.flipped z)))
        _ = Map.Tree.lookupList key [(b, y), ..ys] := same key
        _ = Map.Tree.lookupList key ys := Map.Spec.lookupSkip key b y ys (z =>
          Ordering.greaterNotEqual (Eq.trans d.flipped (rewrite ord.equal a b eab then z)))

--| Sorted lists in which every key finds the same thing are the same list.
theorem Map.Spec.extLookup ∀ [auto ord: Ord k] (lo: Option k) (xs ys: List (k, v))
    (ax: Map.Spec.Ascending ord lo xs)
    (ay: Map.Spec.Ascending ord lo ys)
    (same: ∀ (key: k) => Map.Tree.lookupList key xs = Map.Tree.lookupList key ys):
    xs = ys :=
  match xs, ys, ax, ay with
    | [], [], ax, ay => byComputing
    | [], [(b, y), ..ys], ax, ay =>
      Void.impossible (Option.noneNotSome y (Eq.trans (same b) (Map.Spec.lookupHead b y ys)))
    | [(a, x), ..xs], [], ax, ay =>
      Void.impossible (Option.someNotNone x (Eq.trans (Map.Spec.lookupHead a x xs).flipped (same a)))
    | [(a, x), ..xs], [(b, y), ..ys], Both la axs, Both lb bys =>
      match c: Ord.compare a b with
        | Less =>
          Void.impossible
            (Option.someNotNone x
              (calc Some x
                _ = Map.Tree.lookupList a [(a, x), ..xs] := (Map.Spec.lookupHead a x xs).flipped
                _ = Map.Tree.lookupList a [(b, y), ..ys] := same a
                _ = None := Map.Spec.lookupAbsentHead a b y ys c bys))
        | Equal =>
          rewrite Eq.flipped (ord.equal a b c),
              Eq.cong
                (.getOrElse x)
                (calc Some x
                  _ = Map.Tree.lookupList a [(a, x), ..xs] := (Map.Spec.lookupHead a x xs).flipped
                  _ = Map.Tree.lookupList a [(b, y), ..ys] := same a
                  _ = Some y := Map.Spec.lookupEqualHead a b y ys c),
              Map.Spec.extLookup
                (Some a)
                xs
                ys
                axs
                (rewrite ord.equal a b c then bys)
                (Map.Spec.tailsAgree a x xs b y ys c axs bys same)
        | Greater =>
          Void.impossible
            (Option.noneNotSome y
              (calc None
                _ = Map.Tree.lookupList b [(a, x), ..xs] :=
                  Eq.flipped (Map.Spec.lookupAbsentHead b a x xs (Map.Tree.lessOfGreater ord a b c) axs)
                _ = Map.Tree.lookupList b [(b, y), ..ys] := same b
                _ = Some y := Map.Spec.lookupHead b y ys))

-- So `filter` keeps the entries for which `p` holds, in order.

--| In a sorted list, a key is below every later one.
theorem Map.Spec.belowLater ∀ [auto ord: Ord k] (c: k) (ys: List (k, v)) (a: k) (b: v) (rest: List (k, v))
    (h: Map.Spec.Ascending ord (Some c) (List.append ys [(a, b), ..rest])):
    Ord.compare c a = Less :=
  match ys, h with
    | [], Both ca r => ca
    | [(e, f), ..ys2], Both ce r => ord.trans c e a ce (Map.Spec.belowLater e ys2 a b rest r)

--| Inserting a key above every key of a list puts it at the end.
theorem Map.Spec.insertLast ∀ [auto ord: Ord k] (lo: Option k) (ys: List (k, v)) (a: k) (b: v) (rest: List (k, v))
    (asc: Map.Spec.Ascending ord lo (List.append ys [(a, b), ..rest])):
    Map.Spec.insert a b ys = List.append ys [(a, b)] :=
  match ys, asc with
    | [], asc => byComputing
    | [(c, d), ..ys2], Both lc r =>
      Eq.trans
        (Map.Spec.insertWithGreater
          (new old => new)
          a
          b
          c
          d
          ys2
          (Eq.trans (ord.flip c a) (Eq.cong Ordering.flip (Map.Spec.belowLater c ys2 a b rest r))))
        (Eq.cong (zs => [(c, d), ..zs]) (Map.Spec.insertLast (Some c) ys2 a b rest r))

--| Leaving an entry out of a sorted list keeps it sorted.
theorem Map.Spec.ascendingDrop ∀ [auto ord: Ord k] (lo: Option k) (ys: List (k, v)) (a: k) (b: v) (zs: List (k, v))
    (asc: Map.Spec.Ascending ord lo (List.append ys [(a, b), ..zs])):
    Map.Spec.Ascending ord lo (List.append ys zs) :=
  match ys, zs, asc with
    | [], [], asc => Trivial
    | [], [(c, d), ..zs2], Both la (Both ac r) => Both (Map.Tree.aboveTrans ord lo a c la ac) r
    | [(c, d), ..ys2], zs, Both lc r => Both lc (Map.Spec.ascendingDrop (Some c) ys2 a b zs r)

theorem Map.Spec.filterOnto ∀ [auto ord: Ord k] (p: k → v → Bool) (ys xs: List (k, v))
    (asc: Map.Spec.Ascending ord None (List.append ys xs)):
    Map.Spec.foldLeft (l key value => if p key value then Map.Spec.insert key value l else l) ys xs
      = List.append ys (List.filter xs (e => p e.fst e.snd)) :=
  match xs with
    | [] => (List.appendNil ys).flipped
    | [(a, b), ..rest] =>
      match c: p a b with
        | True =>
          rewrite Map.Spec.insertLast None ys a b rest asc then
            Eq.trans
              (Map.Spec.filterOnto p
                (List.append ys [(a, b)])
                rest
                (rewrite List.appendAssoc ys [(a, b)] rest then asc))
              (List.appendAssoc ys [(a, b)] (List.filter rest (e => p e.fst e.snd)))
        | False => Map.Spec.filterOnto p ys rest (Map.Spec.ascendingDrop None ys a b rest asc)

-- What `get` finds after removing, altering and adjusting

--| `key` isn't `kk` when they compare unequal.
theorem Map.Spec.notEqualOfCompare ∀ [auto ord: Ord k] (key kk: k) (d: Ord.compare key kk ≠ Equal): key ≠ kk := e =>
  d (rewrite e then Ord.compareSelf kk)

theorem Map.Spec.lookupRemove ∀ [auto ord: Ord k] (key: k) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs):
    Map.Tree.lookupList key (Map.Spec.remove key xs) = None :=
  match xs, asc with
    | [], asc => byComputing
    | [(kk, vv), ..rest], Both a arest =>
      match d: Ord.compare key kk with
        | Less =>
          rewrite d then Map.Spec.lookupBelow key kk rest arest (z => Ordering.lessNotGreater (Eq.trans d.flipped z))
        | Equal => Map.Spec.lookupBelow key kk rest arest (z => Ordering.equalNotGreater (Eq.trans d.flipped z))
        | Greater => rewrite d then Map.Spec.lookupRemove key (Some kk) rest arest

theorem Map.Spec.lookupRemoveOther ∀ [auto ord: Ord k] (key other: k)
    (ne: other ≠ key) (xs: List (k, v)):
    Map.Tree.lookupList other (Map.Spec.remove key xs) = Map.Tree.lookupList other xs :=
  match xs with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      match d: Ord.compare key kk with
        | Less => byComputing
        | Equal =>
          Eq.flipped
            (Map.Spec.lookupSkip other kk vv rest (z =>
              ne (Eq.trans (ord.equal other kk z) (ord.equal key kk d).flipped)))
        | Greater =>
          match c: Ord.compare other kk with
            | Equal => byComputing
            | Less | Greater => Map.Spec.lookupRemoveOther key other ne rest

theorem Map.Spec.lookupFilter ∀ [auto ord: Ord k] (p: k → v → Bool) (key: k) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs):
    Map.Tree.lookupList key (List.filter xs (e => p e.fst e.snd))
      = Option.filter (Map.Tree.lookupList key xs) (p key) :=
  match xs, asc with
    | [], asc => byComputing
    | [(kk, vv), ..rest], Both a arest =>
      match d: Ord.compare key kk with
        | Less | Greater =>
          match c: p kk vv with
            | True => rewrite d then Map.Spec.lookupFilter p key (Some kk) rest arest
            | False => Map.Spec.lookupFilter p key (Some kk) rest arest
        | Equal =>
          rewrite ord.equal key kk d then
            match c: p kk vv with
              | True => Map.Spec.lookupHead kk vv _
              | False =>
                rewrite Map.Spec.lookupFilter p kk (Some kk) rest arest,
                    Map.Spec.lookupBelow kk kk rest arest (z =>
                      Ordering.equalNotGreater (Eq.trans (Ord.compareSelf kk).flipped z))

--| In a sorted list, an entry is there exactly when looking its key up finds
--| its value.
theorem Map.Spec.lookupOfMem ∀ [auto ord: Ord k] (key: k) (value: v) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs)
    (mem: (key, value) ∈ xs):
    Map.Tree.lookupList key xs = Some value :=
  match xs, asc, mem with
    | [], asc, mem => mem.impossible
    | [(kk, vv), ..rest], Both a arest, Inl e =>
      Eq.trans (Eq.cong (x => Map.Tree.lookupList key [x, ..rest]) e) (Map.Spec.lookupHead key value rest)
    | [(kk, vv), ..rest], Both a arest, Inr later =>
      match d: Ord.compare key kk with
        | Equal =>
          Void.impossible
            (Option.noneNotSome value
              (Eq.trans
                (Eq.flipped
                  (Map.Spec.lookupBelow key kk rest arest (z => Ordering.equalNotGreater (Eq.trans d.flipped z))))
                (Map.Spec.lookupOfMem key value (Some kk) rest arest later)))
        | Less | Greater => Map.Spec.lookupOfMem key value (Some kk) rest arest later

theorem Map.Spec.memOfLookup ∀ [auto ord: Ord k] (key: k) (value: v) (xs: List (k, v))
    (h: Map.Tree.lookupList key xs = Some value):
    (key, value) ∈ xs :=
  match xs with
    | [(kk, vv), ..rest] =>
      match d: Ord.compare key kk with
        | Equal => Inl (rewrite ord.equal key kk d, Eq.cong (.getOrElse vv) h)
        | Less | Greater => Inr (Map.Spec.memOfLookup key value rest h)

-- How many entries inserting and removing leave: inserting a new key adds
-- one, inserting a key that is there adds none; removing a key that is there
-- takes one away, removing one that isn't changes nothing.

theorem Map.Spec.lengthInsertAbsent ∀ [auto ord: Ord k] (key: k) (value: v) (xs: List (k, v))
    (h: Map.Tree.lookupList key xs = None):
    List.length (Map.Spec.insert key value xs) = Succ (List.length xs) :=
  match xs with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      match d: Ord.compare key kk with
        | Less => byComputing
        | Greater => Eq.cong Succ (Map.Spec.lengthInsertAbsent key value rest h)

theorem Map.Spec.lengthInsertPresent ∀ [auto ord: Ord k] (key: k) (value found: v) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs)
    (h: Map.Tree.lookupList key xs = Some found):
    List.length (Map.Spec.insert key value xs) = List.length xs :=
  match xs, asc with
    | [(kk, vv), ..rest], Both a arest =>
      match d: Ord.compare key kk with
        | Less =>
          Void.impossible
            (Option.noneNotSome found
              (Eq.trans
                (Eq.flipped
                  (Map.Spec.lookupBelow key kk rest arest (z => Ordering.lessNotGreater (Eq.trans d.flipped z))))
                h))
        | Equal => byComputing
        | Greater => Eq.cong Succ (Map.Spec.lengthInsertPresent key value found (Some kk) rest arest h)

theorem Map.Spec.removeAbsent ∀ [auto ord: Ord k] (key: k) (xs: List (k, v))
    (h: Map.Tree.lookupList key xs = None):
    Map.Spec.remove key xs = xs :=
  match xs with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      match d: Ord.compare key kk with
        | Less => byComputing
        | Greater => Eq.cong (ys => [(kk, vv), ..ys]) (Map.Spec.removeAbsent key rest h)

theorem Map.Spec.lengthRemovePresent ∀ [auto ord: Ord k] (key: k) (found: v) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs)
    (h: Map.Tree.lookupList key xs = Some found):
    Succ (List.length (Map.Spec.remove key xs)) = List.length xs :=
  match xs, asc with
    | [(kk, vv), ..rest], Both a arest =>
      match d: Ord.compare key kk with
        | Less =>
          Void.impossible
            (Option.noneNotSome found
              (Eq.trans
                (Eq.flipped
                  (Map.Spec.lookupBelow key kk rest arest (z => Ordering.lessNotGreater (Eq.trans d.flipped z))))
                h))
        | Equal => byComputing
        | Greater => Eq.cong Succ (Map.Spec.lengthRemovePresent key found (Some kk) rest arest h)

theorem Map.Raw.getRemove ∀ [auto ord: Ord k] (key: k) (m: Map.Raw k v):
    Map.Raw.get key (Map.Raw.remove key m) = None :=
  Eq.trans
    (Map.Raw.getToList key (Map.Raw.remove key m))
    (rewrite Map.Raw.toListRemove key m then Map.Spec.lookupRemove key None (Map.Raw.toList m) (Map.Raw.toListSorted m))

theorem Map.Raw.getRemoveOther ∀ [auto ord: Ord k] (key other: k)
    (ne: other ≠ key) (m: Map.Raw k v):
    Map.Raw.get other (Map.Raw.remove key m) = Map.Raw.get other m :=
  calc Map.Raw.get other (Map.Raw.remove key m)
    _ = Map.Tree.lookupList other (Map.Raw.remove key m).toList := Map.Raw.getToList other (Map.Raw.remove key m)
    _ = Map.Tree.lookupList other (Map.Spec.remove key m.toList) :=
      Eq.cong (Map.Tree.lookupList other) (Map.Raw.toListRemove key m)
    _ = Map.Tree.lookupList other m.toList := Map.Spec.lookupRemoveOther key other ne (Map.Raw.toList m)
    _ = Map.Raw.get other m := (Map.Raw.getToList other m).flipped

theorem Map.Raw.getAlter ∀ [auto ord: Ord k] (f: Option v → Option v) (key: k) (m: Map.Raw k v):
    Map.Raw.get key (Map.Raw.alter f key m) = f (Map.Raw.get key m) :=
  match c: f (Map.Raw.get key m) with
    | None => Map.Raw.getRemove key m
    | Some value => Map.Raw.getInsert key value m

theorem Map.Raw.getAlterOther ∀ [auto ord: Ord k] (f: Option v → Option v) (key other: k)
    (ne: other ≠ key) (m: Map.Raw k v):
    Map.Raw.get other (Map.Raw.alter f key m) = Map.Raw.get other m :=
  match c: f (Map.Raw.get key m) with
    | None => Map.Raw.getRemoveOther key other ne m
    | Some value => Map.Raw.getInsertOther key value other ne m

theorem Map.Raw.getAdjust ∀ [auto ord: Ord k] (m: Map.Raw k v) (key: k) (f: v → v):
    Map.Raw.get key (Map.Raw.adjust f key m) = Option.map (Map.Raw.get key m) f :=
  match c: Map.Raw.get key m with
    | None => c
    | Some old => Map.Raw.getInsert key (f old) m

theorem Map.Raw.getAdjustOther ∀ [auto ord: Ord k] (f: v → v) (key other: k)
    (ne: other ≠ key) (m: Map.Raw k v):
    Map.Raw.get other (Map.Raw.adjust f key m) = Map.Raw.get other m :=
  match c: Map.Raw.get key m with
    | None => byComputing
    | Some old => Map.Raw.getInsertOther key (f old) other ne m

-- The smallest and largest entries, and the nearest below or above a key

--| The last element of the list, or `found` for an empty list.
def Map.Spec.lastOr (found: Option a) (xs: List a): Option a := xs.foldLeft found (_ x => Some x)

theorem Map.Spec.lastOrCons ∀ (found: Option a) (x: a) (rest: List a):
    Map.Spec.lastOr found [x, ..rest] = List.last [x, ..rest] :=
  match rest with
    | [] => byComputing
    | [y, ..ys] => Map.Spec.lastOrCons (Some x) y ys

theorem Map.Spec.lastOrNone ∀ (xs: List a): Map.Spec.lastOr None xs = List.last xs := match xs with
  | [] => byComputing
  | [x, ..rest] => Map.Spec.lastOrCons None x rest

--| `minFrom` is `minOr` seeded with the same entry, wrapped in `Some`.
theorem Map.Tree.minFromOr ∀ (kk: k) (vv: v) (l: Map.Tree k v):
    Some (Map.Tree.minFrom kk vv l) = Map.Tree.minOr (Some (kk, vv)) l :=
  match l with | Tip | Bin _ _ _ _ _ => byComputing

--| `maxFrom` is `maxOr` seeded with the same entry, wrapped in `Some`.
theorem Map.Tree.maxFromOr ∀ (kk: k) (vv: v) (r: Map.Tree k v):
    Some (Map.Tree.maxFrom kk vv r) = Map.Tree.maxOr (Some (kk, vv)) r :=
  match r with | Tip | Bin _ _ _ _ _ => byComputing

theorem Map.Tree.minOnto ∀ (t: Map.Tree k v) (acc: List (k, v)):
    List.head (Map.Tree.toListOnto t acc) = Map.Tree.minOr (List.head acc) t :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      rewrite Map.Tree.minFromOr kk vv l then Map.Tree.minOnto l [(kk, vv), ..Map.Tree.toListOnto r acc]

theorem Map.Tree.maxOnto ∀ (found: Option (k, v)) (t: Map.Tree k v) (acc: List (k, v)):
    Map.Spec.lastOr found (Map.Tree.toListOnto t acc) = Map.Spec.lastOr (Map.Tree.maxOr found t) acc :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      rewrite Map.Tree.maxFromOr kk vv r then
        Eq.trans
          (Map.Tree.maxOnto found l [(kk, vv), ..Map.Tree.toListOnto r acc])
          (Map.Tree.maxOnto (Some (kk, vv)) r acc)

theorem Map.Raw.minToList ∀ (m: Map.Raw k v [ord := o]): Map.Raw.min m = List.head (Map.Raw.toList m) :=
  Eq.flipped (Map.Tree.minOnto m.tree [])

--| A list's first element and the rest.
def Map.Spec.uncons: (xs: List a) → Option (a, List a)
  | [] => None
  | [x, ..rest] => Some (x, rest)

--| `popMin` takes the first entry off the entries in key order.
theorem Map.Tree.popMinOnto ∀ (t: Map.Tree k v):
    Option.map (Map.Tree.popMin t) (view => (view.fst, Map.Tree.toListOnto view.snd []))
      = Map.Spec.uncons (Map.Tree.toListOnto t []) :=
  match t with
    | Tip => byComputing
    | Bin s l key value r =>
      rewrite Map.Tree.minViewSplit l key value r then Eq.cong Map.Spec.uncons (Map.Tree.deleteMinOnto l key value r [])

theorem Map.Raw.popMinFromToList ∀ (m: Map.Raw k v [ord := o]) (popped: Option ((k, v), Map.Tree k v))
    (found: Map.Tree.popMin m.tree = popped):
    Option.map (Map.Raw.popMinFrom m popped found) (view => (view.fst, Map.Raw.toList view.snd))
      = Map.Spec.uncons (Map.Raw.toList m) :=
  match popped with
    | None =>
      let same: Option.map (Map.Raw.popMinFrom m None found) (view => (view.fst, Map.Raw.toList view.snd))
        = Option.map (Map.Tree.popMin m.tree) (view => (view.fst, Map.Tree.toListOnto view.snd [])) :=
        rewrite found
      Eq.trans same (Map.Tree.popMinOnto m.tree)
    | Some (smallest, rest) =>
      let same: Option.map (Map.Raw.popMinFrom m (Some (smallest, rest)) found) (view =>
        (view.fst, Map.Raw.toList view.snd))
        = Option.map (Map.Tree.popMin m.tree) (view => (view.fst, Map.Tree.toListOnto view.snd [])) :=
        rewrite found
      Eq.trans same (Map.Tree.popMinOnto m.tree)

theorem Map.Raw.popMinToList ∀ (m: Map.Raw k v [ord := o]):
    Option.map (Map.Raw.popMin m) (view => (view.fst, Map.Raw.toList view.snd)) = Map.Spec.uncons (Map.Raw.toList m) :=
  Map.Raw.popMinFromToList m (Map.Tree.popMin m.tree) byComputing

theorem Map.Raw.maxToList ∀ (m: Map.Raw k v [ord := o]): Map.Raw.max m = List.last (Map.Raw.toList m) :=
  Eq.trans (Eq.flipped (Map.Tree.maxOnto None m.tree [])) (Map.Spec.lastOrNone (Map.Raw.toList m))

--| Whether `a` is below `b` by the ordering, as a `Bool`.
def Map.Spec.isLess [auto ord: Ord k] (a b: k): Bool := Ord.compare a b |> matches | Less

--| The last entry whose key is below `key`, or `found` if there is none.
@[tailrec]
def Map.Spec.lastBelow [auto ord: Ord k] (key: k) (found: Option (k, v)): (entries: List (k, v)) → Option (k, v)
  | [] => found
  | [(kk, vv), ..rest] =>
    match Ord.compare kk key with
      | Less => Map.Spec.lastBelow key (Some (kk, vv)) rest
      | _ => Map.Spec.lastBelow key found rest

theorem Map.Spec.lastBelowFilter ∀ [auto ord: Ord k] (key: k) (found: Option (k, v)) (xs: List (k, v)):
    Map.Spec.lastBelow key found xs = Map.Spec.lastOr found (List.filter xs (e => Map.Spec.isLess e.fst key)) :=
  match xs with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      match d: Ord.compare kk key with
        | Less => Map.Spec.lastBelowFilter key (Some (kk, vv)) rest
        | Equal | Greater => Map.Spec.lastBelowFilter key found rest

--| A tree whose keys are all above `lo`, where `lo` isn't below `key`, has no entry below `key`.
theorem Map.Tree.lastBelowPast ∀ [auto ord: Ord k] (key: k) (found: Option (k, v)) (lo: k) (hi: Option k)
    (t: Map.Tree k v) (acc: List (k, v))
    (w: Map.Tree.Within ord (Some lo) hi t)
    (h: Ord.compare lo key ≠ Less):
    Map.Spec.lastBelow key found (Map.Tree.toListOnto t acc) = Map.Spec.lastBelow key found acc :=
  match t, w with
    | Tip, w => byComputing
    | Bin s l kk vv r, Both (Both akk bkk) (Both wl wr) =>
      rewrite Map.Tree.lastBelowPast key found lo (Some kk) l [(kk, vv), ..Map.Tree.toListOnto r acc] wl h then
        match d: Ord.compare kk key with
          | Less => Void.impossible (h (ord.trans lo kk key akk d))
          | Equal => Map.Tree.lastBelowPast key found kk hi r acc wr (z => Ordering.equalNotLess (Eq.trans d.flipped z))
          | Greater =>
            Map.Tree.lastBelowPast key found kk hi r acc wr (z => Ordering.greaterNotLess (Eq.trans d.flipped z))

theorem Map.Tree.belowOnto ∀ [auto ord: Ord k] (key: k) (found: Option (k, v)) (lo hi: Option k)
    (t: Map.Tree k v) (acc: List (k, v))
    (w: Map.Tree.Within ord lo hi t):
    Map.Spec.lastBelow key found (Map.Tree.toListOnto t acc)
      = Map.Spec.lastBelow key (Map.Tree.nearestBelow key found t) acc :=
  match t, w with
    | Tip, w => byComputing
    | Bin s l kk vv r, Both (Both akk bkk) (Both wl wr) =>
      rewrite Map.Tree.belowOnto key found lo (Some kk) l [(kk, vv), ..Map.Tree.toListOnto r acc] wl then
        match d: Ord.compare kk key with
          | Less => Map.Tree.belowOnto key (Some (kk, vv)) (Some kk) hi r acc wr
          | Equal => Map.Tree.lastBelowPast key (Map.Tree.nearestBelow key found l) kk hi r acc wr (z =>
            Ordering.equalNotLess (Eq.trans d.flipped z))
          | Greater => Map.Tree.lastBelowPast key (Map.Tree.nearestBelow key found l) kk hi r acc wr (z =>
            Ordering.greaterNotLess (Eq.trans d.flipped z))

--| A tree whose keys are all below `hi`, where `key` isn't below `hi`, has no entry above `key`.
theorem Map.Tree.abovePast ∀ [auto ord: Ord k] (key: k) (found: Option (k, v)) (lo: Option k) (hi: k) (t: Map.Tree k v)
    (w: Map.Tree.Within ord lo (Some hi) t)
    (h: Ord.compare key hi ≠ Less):
    Map.Tree.nearestAbove key found t = found :=
  match t, w with
    | Tip, w => byComputing
    | Bin s l kk vv r, Both (Both akk bkk) (Both wl wr) =>
      match d: Ord.compare key kk with
        | Less => Void.impossible (h (ord.trans key kk hi d bkk))
        | Equal | Greater => Map.Tree.abovePast key found (Some kk) hi r wr h

theorem Map.Tree.aboveOnto ∀ [auto ord: Ord k] (key: k) (lo hi: Option k) (t: Map.Tree k v) (acc: List (k, v))
    (w: Map.Tree.Within ord lo hi t):
    List.find (Map.Tree.toListOnto t acc) (e => Map.Spec.isLess key e.fst)
      = Map.Tree.nearestAbove key (List.find acc (e => Map.Spec.isLess key e.fst)) t :=
  match t, w with
    | Tip, w => byComputing
    | Bin s l kk vv r, Both (Both akk bkk) (Both wl wr) =>
      rewrite Map.Tree.aboveOnto key lo (Some kk) l [(kk, vv), ..Map.Tree.toListOnto r acc] wl then
        match d: Ord.compare key kk with
          | Less => byComputing
          | Equal =>
            rewrite Map.Tree.aboveOnto key (Some kk) hi r acc wr then
              Map.Tree.abovePast key _ lo kk l wl (z => Ordering.equalNotLess (Eq.trans d.flipped z))
          | Greater =>
            rewrite Map.Tree.aboveOnto key (Some kk) hi r acc wr then
              Map.Tree.abovePast key _ lo kk l wl (z => Ordering.greaterNotLess (Eq.trans d.flipped z))

theorem Map.Raw.belowToList ∀ [auto ord: Ord k] (m: Map.Raw k v) (key: k):
    Map.Raw.below key m = List.last (List.filter (Map.Raw.toList m) (e => Map.Spec.isLess e.fst key)) :=
  calc Map.Tree.nearestBelow key None m.tree
    _ = Map.Spec.lastBelow key None (m.tree.toListOnto []) :=
      Eq.flipped (Map.Tree.belowOnto key None None None m.tree [] m.ordered)
    _ = Map.Spec.lastOr None (m.toList.filter (e => Map.Spec.isLess e.fst key)) :=
      Map.Spec.lastBelowFilter key None (Map.Raw.toList m)
    _ = (m.toList.filter (e => Map.Spec.isLess e.fst key)).last :=
      Map.Spec.lastOrNone (List.filter (Map.Raw.toList m) (e => Map.Spec.isLess e.fst key))

theorem Map.Raw.aboveToList ∀ [auto ord: Ord k] (m: Map.Raw k v) (key: k):
    Map.Raw.above key m = List.find (Map.Raw.toList m) (e => Map.Spec.isLess key e.fst) :=
  Eq.flipped (Map.Tree.aboveOnto key None None m.tree [] m.ordered)

-- What `below` and `above` find, over sorted lists: the nearest key on that
-- side of `key`, with nothing between.

--| `a < b` rules out `b < a`.
theorem Map.Spec.notLessOfLess ∀ (ord: Ord k) (a b: k) (e: Ord.compare a b = Less): Ord.compare b a ≠ Less := z =>
  Ordering.greaterNotLess (Eq.trans (Eq.flipped (Eq.trans (ord.flip a b) (Eq.cong Ordering.flip e))) z)

--| When `isLess a b`, comparing `a` with `b` gives `Less`.
theorem Map.Spec.isLessSound ∀ [auto ord: Ord k] (a b: k) (h: Map.Spec.isLess a b = True): Ord.compare a b = Less :=
  match e: Ord.compare a b with | Less => byComputing

theorem Map.Spec.isLessOf ∀ [auto ord: Ord k] (a b: k) (h: Ord.compare a b = Less): Map.Spec.isLess a b = True :=
  rewrite h

--| Started with an entry, `lastBelow` finds one.
theorem Map.Spec.lastBelowSomeNotNone ∀ [auto ord: Ord k] (key: k) (entry: (k, v)) (xs: List (k, v)):
    Map.Spec.lastBelow key (Some entry) xs ≠ None :=
  match xs with
    | [] => h => Option.someNotNone entry h
    | [(kk, vv), ..rest] => h =>
      match d: Ord.compare kk key with
        | Less => Map.Spec.lastBelowSomeNotNone key (kk, vv) rest h
        | Equal | Greater => Map.Spec.lastBelowSomeNotNone key entry rest h

--| `lastBelow` finds what it started with, or an entry of the list below `key`.
theorem Map.Spec.lastBelowFrom ∀ [auto ord: Ord k] (key: k) (found: Option (k, v)) (xs: List (k, v)) (entry: (k, v))
    (h: Map.Spec.lastBelow key found xs = Some entry):
    (found = Some entry) ∨ ((entry ∈ xs) ∧ (Ord.compare entry.fst key = Less)) :=
  match xs with
    | [] => Inl h
    | [(kk, vv), ..rest] =>
      match d: Ord.compare kk key with
        | Less =>
          match Map.Spec.lastBelowFrom key (Some (kk, vv)) rest entry h with
            | Inl same =>
              let isHead: (kk, vv) = entry := Option.someInjective same
              Inr (Both (Inl isHead) (rewrite <- isHead then d))
            | Inr (Both inRest less) => Inr (Both (Inr inRest) less)
        | Equal | Greater =>
          match Map.Spec.lastBelowFrom key found rest entry h with
            | Inl same => Inl same
            | Inr (Both inRest less) => Inr (Both (Inr inRest) less)

--| In an ascending list, no key below `key` is above what `lastBelow` finds.
theorem Map.Spec.lastBelowGreatest ∀ [auto ord: Ord k] (key: k):
    ∀ (lo: Option k) (found: Option (k, v)) (xs: List (k, v)) => Map.Spec.Ascending ord lo xs
      → ∀ (entry: (k, v)) => Map.Spec.lastBelow key found xs = Some entry
        → ∀ (other ∈ List.map xs Pair.fst) => Ord.compare other key = Less → Ord.compare entry.fst other ≠ Less
  | lo, found, [], asc, entry, h, other, m, less, wrong => m.impossible
  | lo, found, [(kk, vv), ..rest], Both above arest, entry, h, other, Inl isHead, less, wrong =>
    match d: Ord.compare kk key with
      | Less =>
        match Map.Spec.lastBelowFrom key (Some (kk, vv)) rest entry h with
          | Inl same =>
            let lessSelf: Ord.compare kk kk = Less :=
              rewrite Eq.cong Pair.fst (Option.someInjective same).flipped, <- isHead at wrong
            Ordering.equalNotLess (Eq.trans (Ord.compareSelf kk).flipped lessSelf)
          | Inr (Both inRest below) =>
            Map.Spec.notLessOfLess ord kk entry.fst
              (Map.Spec.keysAbove ord entry.fst (Some kk) rest arest (List.memMap rest entry inRest Pair.fst))
              (rewrite <- isHead at wrong)
      | Equal => Ordering.equalNotLess (Eq.trans d.flipped (rewrite <- isHead at less))
      | Greater => Ordering.greaterNotLess (Eq.trans d.flipped (rewrite <- isHead at less))
  | lo, found, [(kk, vv), ..rest], Both above arest, entry, h, other, Inr inRest, less, wrong =>
    match d: Ord.compare kk key with
      | Less => Map.Spec.lastBelowGreatest key (Some kk) (Some (kk, vv)) rest arest entry h other inRest less wrong
      | Equal | Greater => Map.Spec.lastBelowGreatest key (Some kk) found rest arest entry h other inRest less wrong

--| Finding nothing, `lastBelow` passed no key below `key`.
theorem Map.Spec.lastBelowNone ∀ [auto ord: Ord k] (key: k):
    ∀ (found: Option (k, v)) (xs: List (k, v)) => Map.Spec.lastBelow key found xs = None
      → ∀ (other ∈ List.map xs Pair.fst) => Ord.compare other key ≠ Less
  | found, [], h, other, m, less => m.impossible
  | found, [(kk, vv), ..rest], h, other, Inl isHead, less =>
    match d: Ord.compare kk key with
      | Less => Map.Spec.lastBelowSomeNotNone key (kk, vv) rest h
      | Equal => Ordering.equalNotLess (Eq.trans d.flipped (rewrite <- isHead at less))
      | Greater => Ordering.greaterNotLess (Eq.trans d.flipped (rewrite <- isHead at less))
  | found, [(kk, vv), ..rest], h, other, Inr inRest, less =>
    match d: Ord.compare kk key with
      | Less => Map.Spec.lastBelowSomeNotNone key (kk, vv) rest h
      | Equal | Greater => Map.Spec.lastBelowNone key found rest h other inRest less

--| In an ascending list, no key above `key` is below the first entry above it.
theorem Map.Spec.findAboveLeast ∀ [auto ord: Ord k] (key: k):
    ∀ (lo: Option k) (xs: List (k, v)) => Map.Spec.Ascending ord lo xs
      → ∀ (entry: (k, v)) => List.find xs (e => Map.Spec.isLess key e.fst) = Some entry
        → ∀ (other ∈ List.map xs Pair.fst) => Ord.compare key other = Less → Ord.compare other entry.fst ≠ Less
  | lo, [], asc, entry, h, other, m, more, wrong => m.impossible
  | lo, [(kk, vv), ..rest], Both above arest, entry, h, other, Inl isHead, more, wrong =>
    match d: Ord.compare key kk with
      | Less =>
        let lessSelf: Ord.compare kk kk = Less :=
          rewrite Eq.cong Pair.fst (Option.someInjective h).flipped, <- isHead at wrong
        Ordering.equalNotLess (Eq.trans (Ord.compareSelf kk).flipped lessSelf)
      | Equal => Ordering.equalNotLess (Eq.trans d.flipped (rewrite <- isHead at more))
      | Greater => Ordering.greaterNotLess (Eq.trans d.flipped (rewrite <- isHead at more))
  | lo, [(kk, vv), ..rest], Both above arest, entry, h, other, Inr inRest, more, wrong =>
    match d: Ord.compare key kk with
      | Less =>
        Map.Spec.notLessOfLess ord kk other
          (Map.Spec.keysAbove ord other (Some kk) rest arest inRest)
          (rewrite Eq.cong Pair.fst (Option.someInjective h).flipped at wrong)
      | Equal | Greater => Map.Spec.findAboveLeast key (Some kk) rest arest entry h other inRest more wrong

-- What a fold over the entries leaves at one key (for `Map`'s lemmas)

--| What a fold finds at `key`.
def Map.Spec.atKey (h: v → Option w → Option w): (left: Option v) → (right: Option w) → Option w
  | None, old => old
  | Some value, old => h value old

theorem Map.Spec.atKeyCombine ∀ (f: v → v → v) (x y: Option v):
    Map.Spec.atKey (value old => Some (Map.Tree.combine f value old)) x y = Option.merge x y f :=
  match x, y with | None | Some _, None | Some _ => byComputing

theorem Map.Spec.atKeyFirst ∀ (x y: Option v): Map.Spec.atKey (value old => Some value) x y = Option.orElse x y :=
  match x with | None | Some _ => byComputing

theorem Map.Spec.atKeyFilterMap ∀ (f: v → Option w) (x: Option v):
    Map.Spec.atKey (value old => Option.orElse (f value) old) x None = Option.flatMap x f :=
  match x with
    | None => byComputing
    | Some value => Option.orElseNone (f value)

--| Whether `a` and `b` compare `Equal` by the ordering, as a `Bool`.
def Map.Spec.sameKey [auto ord: Ord k] (a b: k): Bool := Ord.compare a b |> matches | Equal

--| `sameKey` says equal, and is `==` (the `DecEq` in the `Ord`).
theorem Map.Spec.sameKeySound ∀ [auto ord: Ord k] (a b: k) (h: Map.Spec.sameKey a b = True): a = b :=
  match e: Ord.compare a b with | Equal => ord.equal a b e

--| A key is the same as itself.
theorem Map.Spec.sameKeySelf ∀ [auto ord: Ord k] (key: k): Map.Spec.sameKey key key = True :=
  rewrite Ord.compareSelf key

theorem Map.Spec.sameKeyDecide ∀ [auto ord: Ord k] (a b: k): Map.Spec.sameKey a b = (b == a) :=
  match e: Ord.compare a b with
    | Less =>
      Eq.flipped
        (Decidable.toBoolOfNot (DecEq.decide b a) (q =>
          Map.Spec.notEqualOfCompare a b (z => Ordering.lessNotEqual (Eq.trans e.flipped z)) q.flipped))
    | Equal => Eq.flipped ((DecEq.decide b a).complete (ord.equal a b e).flipped)
    | Greater =>
      Eq.flipped
        (Decidable.toBoolOfNot (DecEq.decide b a) (q =>
          Map.Spec.notEqualOfCompare a b (z => Ordering.greaterNotEqual (Eq.trans e.flipped z)) q.flipped))

-- Bulk operations, through sorted lists (docs/proposals/maps.md §4.6)
--
-- `union`, `unionWith`, `intersectWith`, `difference`, `filter` and
-- `filterMap` take the entries in key order, combine them in one pass
-- (`Map.Spec.merge`, `Map.Spec.mapMaybe`, `List.filter`), and build a balanced
-- tree from the sorted result in one more (`Map.Raw.fromSorted`): O(n + m).
-- When one map is much smaller than the other, `union`, `unionWith` and
-- `difference` work key by key over the smaller one instead, O(n log m)
-- for its n keys, and so does `intersectWith` when the first map is the
-- smaller (`Map.Raw.isSmall`).

--| `rest`, with `(key, value)` in front if there is a value.
-- (A function of its own, like `List.filterStep`, so the rest is written once.)
def Map.Spec.consEntry (key: k) (rest: List (k, x)): (value: Option x) → List (k, x)
  | Some value => [(key, value), ..rest]
  | None => rest

--| The entries `f` keeps, with the values it gives; `f` sees each key and value.
def Map.Spec.mapMaybe (f: k → v → Option x): (entries: List (k, v)) → List (k, x)
  | [] => []
  | [(kk, vv), ..rest] => Map.Spec.consEntry kk (Map.Spec.mapMaybe f rest) (f kk vv)

--| Two lists sorted by key, combined in one pass. A key in both goes to
--| `both`, a key in one only to `onlyLeft` or `onlyRight`, and each says what
--| value the result keeps there, if any.
def Map.Spec.merge [auto ord: Ord k] (both: k → v → w → Option x)
    (onlyLeft: k → v → Option x) (onlyRight: k → w → Option x):
    (left: List (k, v)) → (right: List (k, w)) → List (k, x)
  | [], ys => Map.Spec.mapMaybe onlyRight ys
  | [x, ..xs], [] => Map.Spec.mapMaybe onlyLeft [x, ..xs]
  | [x, ..xs], [y, ..ys] =>
    if Map.Spec.isLess x.fst y.fst then
      Map.Spec.consEntry x.fst (Map.Spec.merge both onlyLeft onlyRight xs [y, ..ys]) (onlyLeft x.fst x.snd)
    else if Map.Spec.isLess y.fst x.fst then
      Map.Spec.consEntry y.fst (Map.Spec.merge both onlyLeft onlyRight [x, ..xs] ys) (onlyRight y.fst y.snd)
    else Map.Spec.consEntry x.fst (Map.Spec.merge both onlyLeft onlyRight xs ys) (both x.fst x.snd y.snd)

--| Both lists' entries, with `f` of both values where both have a key, as `Map.unionWith` does it.
def Map.Spec.unionWith [auto ord: Ord k] (f: v → v → v) (xs ys: List (k, v)): List (k, v) :=
  Map.Spec.merge (key x y => Some (f x y)) (key x => Some x) (key y => Some y) xs ys

--| The keys of both lists, with `f` of their values, as `Map.intersectWith` does it.
def Map.Spec.intersectWith [auto ord: Ord k] (f: v → w → x) (xs: List (k, v)) (ys: List (k, w)): List (k, x) :=
  Map.Spec.merge (key a b => Some (f a b)) (key a => None) (key b => None) xs ys

--| The entries of `xs` whose keys aren't in `ys`, as `Map.difference` does it.
def Map.Spec.difference [auto ord: Ord k] (xs: List (k, v)) (ys: List (k, w)): List (k, v) :=
  Map.Spec.merge (key a b => None) (key a => Some a) (key b => None) xs ys

-- One step of `merge`, at a smaller, equal or larger first key.

theorem Map.Spec.mergeLess ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (kx: k) (vx: v) (xs: List (k, v)) (ky: k) (vy: w) (ys: List (k, w))
    (c: Ord.compare kx ky = Less):
    Map.Spec.merge both onlyLeft onlyRight [(kx, vx), ..xs] [(ky, vy), ..ys]
      = Map.Spec.consEntry kx (Map.Spec.merge both onlyLeft onlyRight xs [(ky, vy), ..ys]) (onlyLeft kx vx) :=
  rewrite c

theorem Map.Spec.mergeEqual ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (kx: k) (vx: v) (xs: List (k, v)) (ky: k) (vy: w) (ys: List (k, w))
    (c: Ord.compare kx ky = Equal):
    Map.Spec.merge both onlyLeft onlyRight [(kx, vx), ..xs] [(ky, vy), ..ys]
      = Map.Spec.consEntry kx (Map.Spec.merge both onlyLeft onlyRight xs ys) (both kx vx vy) :=
  rewrite c, Eq.trans (ord.flip kx ky) (Eq.cong Ordering.flip c)

theorem Map.Spec.mergeGreater ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (kx: k) (vx: v) (xs: List (k, v)) (ky: k) (vy: w) (ys: List (k, w))
    (c: Ord.compare kx ky = Greater):
    Map.Spec.merge both onlyLeft onlyRight [(kx, vx), ..xs] [(ky, vy), ..ys]
      = Map.Spec.consEntry ky (Map.Spec.merge both onlyLeft onlyRight [(kx, vx), ..xs] ys) (onlyRight ky vy) :=
  rewrite c, Map.Tree.lessOfGreater ord kx ky c

theorem Map.Spec.mergeNilRight ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (xs: List (k, v)):
    Map.Spec.merge both onlyLeft onlyRight xs [] = Map.Spec.mapMaybe onlyLeft xs :=
  match xs with | [] | [(_, _), .._] => byComputing

--| A key below every key of `xs` is merged first.
theorem Map.Spec.mergeBelow ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (key: k) (value: w) (rest: List (k, w)) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord (Some key) xs):
    Map.Spec.merge both onlyLeft onlyRight xs [(key, value), ..rest]
      = Map.Spec.consEntry key (Map.Spec.merge both onlyLeft onlyRight xs rest) (onlyRight key value) :=
  match xs, asc with
    | [], asc => byComputing
    | [(kx, vx), ..xs], Both a axs =>
      Map.Spec.mergeGreater both onlyLeft onlyRight kx vx xs key value rest
        (Eq.trans (ord.flip key kx) (Eq.cong Ordering.flip a))

-- The results are sorted.

--| A list above `key` is above whatever `key` is above.
theorem Map.Spec.ascendingWeaken ∀ (ord: Ord k) (lo: Option k) (key: k)
    (h: Map.Tree.Above ord lo key) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord (Some key) xs):
    Map.Spec.Ascending ord lo xs :=
  match xs, asc with
    | [], asc => Trivial
    | [(a, x), ..rest], Both ka arest => Both (Map.Tree.aboveTrans ord lo key a h ka) arest

theorem Map.Spec.ascendingConsEntry ∀ (ord: Ord k) (lo: Option k) (key: k) (rest: List (k, x))
    (h: Map.Tree.Above ord lo key)
    (asc: Map.Spec.Ascending ord (Some key) rest) (o: Option x):
    Map.Spec.Ascending ord lo (Map.Spec.consEntry key rest o) :=
  match o with
    | Some value => Both h asc
    | None => Map.Spec.ascendingWeaken ord lo key h rest asc

theorem Map.Spec.mapMaybeAscending ∀ (ord: Ord k) (f: k → v → Option x) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs):
    Map.Spec.Ascending ord lo (Map.Spec.mapMaybe f xs) :=
  match xs, asc with
    | [], asc => Trivial
    | [(kk, vv), ..rest], Both a arest =>
      Map.Spec.ascendingConsEntry ord lo kk
        (Map.Spec.mapMaybe f rest)
        a
        (Map.Spec.mapMaybeAscending ord f (Some kk) rest arest)
        (f kk vv)

theorem Map.Spec.mergeAscending ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (lo: Option k) (xs: List (k, v)) (ys: List (k, w))
    (ax: Map.Spec.Ascending ord lo xs)
    (ay: Map.Spec.Ascending ord lo ys):
    Map.Spec.Ascending ord lo (Map.Spec.merge both onlyLeft onlyRight xs ys) :=
  match xs with
    | [] => Map.Spec.mapMaybeAscending ord onlyRight lo ys ay
    | [(kx, vx), ..xs] =>
      Map.Spec.mergeAscendingCons both onlyLeft onlyRight kx vx xs
        (lo2 ys2 ax2 ay2 => Map.Spec.mergeAscending both onlyLeft onlyRight lo2 xs ys2 ax2 ay2)
        lo
        ys
        ax
        ay

--| `mergeAscending` for a nonempty first list, given it for the list's tail.
-- Each proof recurses on one list.
theorem Map.Spec.mergeAscendingCons ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (kx: k) (vx: v) (xs: List (k, v))
    (tail: ∀ (lo: Option k) (ys: List (k, w)) => Map.Spec.Ascending ord lo xs
      → Map.Spec.Ascending ord lo ys
      → Map.Spec.Ascending ord lo (Map.Spec.merge both onlyLeft onlyRight xs ys))
    (lo: Option k) (ys: List (k, w))
    (ax: Map.Spec.Ascending ord lo [(kx, vx), ..xs])
    (ay: Map.Spec.Ascending ord lo ys):
    Map.Spec.Ascending ord lo (Map.Spec.merge both onlyLeft onlyRight [(kx, vx), ..xs] ys) :=
  match ys, ax, ay with
    | [], ax, ay => Map.Spec.mapMaybeAscending ord onlyLeft lo [(kx, vx), ..xs] ax
    | [(ky, vy), ..ys], Both lx axs, Both ly ays =>
      match c: Ord.compare kx ky with
        | Less =>
          Map.Spec.ascendingConsEntry ord lo kx
            (Map.Spec.merge both onlyLeft onlyRight xs [(ky, vy), ..ys])
            lx
            (tail (Some kx) [(ky, vy), ..ys] axs (Both c ays))
            (onlyLeft kx vx)
        | Equal =>
          rewrite Eq.trans (ord.flip kx ky) (Eq.cong Ordering.flip c) then
            Map.Spec.ascendingConsEntry ord lo kx
              (Map.Spec.merge both onlyLeft onlyRight xs ys)
              lx
              (tail (Some kx) ys axs (rewrite ord.equal kx ky c then ays))
              (both kx vx vy)
        | Greater =>
          rewrite Map.Tree.lessOfGreater ord kx ky c then
            Map.Spec.ascendingConsEntry ord lo ky
              (Map.Spec.merge both onlyLeft onlyRight [(kx, vx), ..xs] ys)
              ly
              (Map.Spec.mergeAscendingCons both onlyLeft onlyRight kx vx xs tail
                (Some ky)
                ys
                (Both (Map.Tree.lessOfGreater ord kx ky c) axs)
                ays)
              (onlyRight ky vy)

theorem Map.Spec.filterAscending ∀ [auto ord: Ord k] (p: k → v → Bool) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs):
    Map.Spec.Ascending ord lo (List.filter xs (e => p e.fst e.snd)) :=
  match xs, asc with
    | [], asc => Trivial
    | [(kk, vv), ..rest], Both a arest =>
      match c: p kk vv with
        | True => Both a (Map.Spec.filterAscending p (Some kk) rest arest)
        | False =>
          Map.Spec.ascendingWeaken ord lo kk a
            (List.filter rest (e => p e.fst e.snd))
            (Map.Spec.filterAscending p (Some kk) rest arest)

-- What `lookupList` finds in the results.

theorem Map.Spec.lookupConsEntryEqual ∀ [auto ord: Ord k] (key kk: k) (rest: List (k, x))
    (e: Ord.compare key kk = Equal)
    (asc: Map.Spec.Ascending ord (Some kk) rest) (o: Option x):
    Map.Tree.lookupList key (Map.Spec.consEntry kk rest o) = o :=
  match o with
    | Some value => Map.Spec.lookupEqualHead key kk value rest e
    | None => Map.Spec.lookupBelow key kk rest asc (z => Ordering.equalNotGreater (Eq.trans e.flipped z))

theorem Map.Spec.lookupConsEntrySkip ∀ [auto ord: Ord k] (key kk: k) (rest: List (k, x))
    (ne: Ord.compare key kk ≠ Equal) (o: Option x):
    Map.Tree.lookupList key (Map.Spec.consEntry kk rest o) = Map.Tree.lookupList key rest :=
  match o with
    | Some value => Map.Spec.lookupSkip key kk value rest ne
    | None => byComputing

theorem Map.Spec.lookupMapMaybe ∀ [auto ord: Ord k] (f: k → v → Option x) (key: k) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs):
    Map.Tree.lookupList key (Map.Spec.mapMaybe f xs) = Option.flatMap (Map.Tree.lookupList key xs) (f key) :=
  match xs, asc with
    | [], asc => byComputing
    | [(kk, vv), ..rest], Both a arest =>
      match d: Ord.compare key kk with
        | Equal =>
          rewrite Map.Spec.lookupConsEntryEqual key kk
                (Map.Spec.mapMaybe f rest)
                d
                (Map.Spec.mapMaybeAscending ord f (Some kk) rest arest)
                (f kk vv),
              ord.equal key kk d
        | Less =>
          rewrite Map.Spec.lookupConsEntrySkip key kk
                (Map.Spec.mapMaybe f rest)
                (z => Ordering.lessNotEqual (Eq.trans d.flipped z))
                (f kk vv) then
            Map.Spec.lookupMapMaybe f key (Some kk) rest arest
        | Greater =>
          rewrite Map.Spec.lookupConsEntrySkip key kk
                (Map.Spec.mapMaybe f rest)
                (z => Ordering.greaterNotEqual (Eq.trans d.flipped z))
                (f kk vv) then
            Map.Spec.lookupMapMaybe f key (Some kk) rest arest

--| What a merge has at `key`, from what each list has there.
def Map.Spec.mergeAt (both: k → v → w → Option x) (onlyLeft: k → v → Option x) (onlyRight: k → w → Option x) (key: k):
    (left: Option v) → (right: Option w) → Option x
  | Some a, Some b => both key a b
  | Some a, None => onlyLeft key a
  | None, Some b => onlyRight key b
  | None, None => None

theorem Map.Spec.mergeAtNoneLeft ∀ (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (key: k) (o: Option w):
    Map.Spec.mergeAt both onlyLeft onlyRight key None o = Option.flatMap o (onlyRight key) :=
  match o with | None | Some _ => byComputing

theorem Map.Spec.mergeAtNoneRight ∀ (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (key: k) (o: Option v):
    Map.Spec.mergeAt both onlyLeft onlyRight key o None = Option.flatMap o (onlyLeft key) :=
  match o with | None | Some _ => byComputing

theorem Map.Spec.lookupMerge ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (key: k) (lo: Option k) (xs: List (k, v)) (ys: List (k, w))
    (ax: Map.Spec.Ascending ord lo xs)
    (ay: Map.Spec.Ascending ord lo ys):
    Map.Tree.lookupList key (Map.Spec.merge both onlyLeft onlyRight xs ys)
      = Map.Spec.mergeAt both onlyLeft onlyRight key (Map.Tree.lookupList key xs) (Map.Tree.lookupList key ys) :=
  match xs with
    | [] =>
      Eq.trans
        (Map.Spec.lookupMapMaybe onlyRight key lo ys ay)
        (Eq.flipped (Map.Spec.mergeAtNoneLeft both onlyLeft onlyRight key (Map.Tree.lookupList key ys)))
    | [(kx, vx), ..xs] =>
      Map.Spec.lookupMergeCons both onlyLeft onlyRight key kx vx xs
        (lo2 ys2 ax2 ay2 => Map.Spec.lookupMerge both onlyLeft onlyRight key lo2 xs ys2 ax2 ay2)
        lo
        ys
        ax
        ay

--| `lookupMerge` for a nonempty first list, given it for the list's tail.
theorem Map.Spec.lookupMergeCons ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (key kx: k) (vx: v) (xs: List (k, v))
    (tail: ∀ (lo: Option k) (ys: List (k, w)) => Map.Spec.Ascending ord lo xs
      → Map.Spec.Ascending ord lo ys
      → Map.Tree.lookupList key (Map.Spec.merge both onlyLeft onlyRight xs ys)
        = Map.Spec.mergeAt both onlyLeft onlyRight key (Map.Tree.lookupList key xs) (Map.Tree.lookupList key ys))
    (lo: Option k) (ys: List (k, w))
    (ax: Map.Spec.Ascending ord lo [(kx, vx), ..xs])
    (ay: Map.Spec.Ascending ord lo ys):
    Map.Tree.lookupList key (Map.Spec.merge both onlyLeft onlyRight [(kx, vx), ..xs] ys)
      = Map.Spec.mergeAt both onlyLeft onlyRight key
        (Map.Tree.lookupList key [(kx, vx), ..xs])
        (Map.Tree.lookupList key ys) :=
  match ys, ax, ay with
    | [], ax, ay =>
      Eq.trans
        (Map.Spec.lookupMapMaybe onlyLeft key lo [(kx, vx), ..xs] ax)
        (Eq.flipped (Map.Spec.mergeAtNoneRight both onlyLeft onlyRight key (Map.Tree.lookupList key [(kx, vx), ..xs])))
    | [(ky, vy), ..ys], Both lx axs, Both ly ays =>
      match c: Ord.compare kx ky with
        | Less =>
          match d: Ord.compare key kx with
            | Equal =>
              rewrite Map.Spec.lookupConsEntryEqual key kx
                    (Map.Spec.merge both onlyLeft onlyRight xs [(ky, vy), ..ys])
                    d
                    (Map.Spec.mergeAscending both onlyLeft onlyRight (Some kx) xs [(ky, vy), ..ys] axs (Both c ays))
                    (onlyLeft kx vx),
                  Map.Spec.lookupAbsentHead key ky vy ys (rewrite ord.equal key kx d then c) ays,
                  ord.equal key kx d
            | Less =>
              rewrite Map.Spec.lookupConsEntrySkip key kx
                    (Map.Spec.merge both onlyLeft onlyRight xs [(ky, vy), ..ys])
                    (z => Ordering.lessNotEqual (Eq.trans d.flipped z))
                    (onlyLeft kx vx) then
                tail (Some kx) [(ky, vy), ..ys] axs (Both c ays)
            | Greater =>
              rewrite Map.Spec.lookupConsEntrySkip key kx
                    (Map.Spec.merge both onlyLeft onlyRight xs [(ky, vy), ..ys])
                    (z => Ordering.greaterNotEqual (Eq.trans d.flipped z))
                    (onlyLeft kx vx) then
                tail (Some kx) [(ky, vy), ..ys] axs (Both c ays)
        | Equal =>
          rewrite Eq.trans (ord.flip kx ky) (Eq.cong Ordering.flip c) then
            match d: Ord.compare key kx with
              | Equal =>
                rewrite Map.Spec.lookupConsEntryEqual key kx
                      (Map.Spec.merge both onlyLeft onlyRight xs ys)
                      d
                      (Map.Spec.mergeAscending both onlyLeft onlyRight
                        (Some kx)
                        xs
                        ys
                        axs
                        (rewrite ord.equal kx ky c then ays))
                      (both kx vx vy),
                    Map.Spec.lookupEqualHead key ky vy ys (rewrite Eq.flipped (ord.equal kx ky c) then d),
                    ord.equal key kx d
              | Less =>
                rewrite Map.Spec.lookupConsEntrySkip key kx
                      (Map.Spec.merge both onlyLeft onlyRight xs ys)
                      (z => Ordering.lessNotEqual (Eq.trans d.flipped z))
                      (both kx vx vy),
                    Map.Spec.lookupSkip key ky vy ys (z =>
                      Ordering.lessNotEqual (Eq.trans d.flipped (rewrite ord.equal kx ky c then z))) then
                  tail (Some kx) ys axs (rewrite ord.equal kx ky c then ays)
              | Greater =>
                rewrite Map.Spec.lookupConsEntrySkip key kx
                      (Map.Spec.merge both onlyLeft onlyRight xs ys)
                      (z => Ordering.greaterNotEqual (Eq.trans d.flipped z))
                      (both kx vx vy),
                    Map.Spec.lookupSkip key ky vy ys (z =>
                      Ordering.greaterNotEqual (Eq.trans d.flipped (rewrite ord.equal kx ky c then z))) then
                  tail (Some kx) ys axs (rewrite ord.equal kx ky c then ays)
        | Greater =>
          rewrite Map.Tree.lessOfGreater ord kx ky c then
            match d: Ord.compare key ky with
              | Equal =>
                rewrite Map.Spec.lookupConsEntryEqual key ky
                      (Map.Spec.merge both onlyLeft onlyRight [(kx, vx), ..xs] ys)
                      d
                      (Map.Spec.mergeAscending both onlyLeft onlyRight
                        (Some ky)
                        [(kx, vx), ..xs]
                        ys
                        (Both (Map.Tree.lessOfGreater ord kx ky c) axs)
                        ays)
                      (onlyRight ky vy),
                    Map.Spec.lookupAbsentHead key kx vx xs
                      (rewrite ord.equal key ky d then Map.Tree.lessOfGreater ord kx ky c)
                      axs,
                    ord.equal key ky d
              | Less =>
                rewrite Map.Spec.lookupConsEntrySkip key ky
                      (Map.Spec.merge both onlyLeft onlyRight [(kx, vx), ..xs] ys)
                      (z => Ordering.lessNotEqual (Eq.trans d.flipped z))
                      (onlyRight ky vy) then
                  Map.Spec.lookupMergeCons both onlyLeft onlyRight key kx vx xs tail
                    (Some ky)
                    ys
                    (Both (Map.Tree.lessOfGreater ord kx ky c) axs)
                    ays
              | Greater =>
                rewrite Map.Spec.lookupConsEntrySkip key ky
                      (Map.Spec.merge both onlyLeft onlyRight [(kx, vx), ..xs] ys)
                      (z => Ordering.greaterNotEqual (Eq.trans d.flipped z))
                      (onlyRight ky vy) then
                  Map.Spec.lookupMergeCons both onlyLeft onlyRight key kx vx xs tail
                    (Some ky)
                    ys
                    (Both (Map.Tree.lessOfGreater ord kx ky c) axs)
                    ays

-- `unionWith` agrees with the fold of `insertWith` (`Map.Spec.foldInsertWith`),
-- so `Map.Raw.unionWith` may take either route.

--| Inserting a key below every key of `xs` and merging is merging it in.
theorem Map.Spec.unionWithInsert ∀ [auto ord: Ord k] (f: v → v → v) (kx: k) (vx: v) (xs: List (k, v))
    (axs: Map.Spec.Ascending ord (Some kx) xs) (ys: List (k, v)):
    Map.Spec.merge (key x y => Some (f x y)) (key x => Some x) (key y => Some y) xs (Map.Spec.insertWith f kx vx ys)
      = Map.Spec.merge (key x y => Some (f x y)) (key x => Some x) (key y => Some y) [(kx, vx), ..xs] ys :=
  match ys with
    | [] =>
      Eq.trans
        (Map.Spec.mergeBelow (key x y => Some (f x y)) (key x => Some x) (key y => Some y) kx vx [] xs axs)
        (Eq.cong
          (zs => [(kx, vx), ..zs])
          (Map.Spec.mergeNilRight (key x y => Some (f x y)) (key x => Some x) (key y => Some y) xs))
    | [(ky, vy), ..ys] =>
      match c: Ord.compare kx ky with
        | Less =>
          Map.Spec.mergeBelow
            (key x y => Some (f x y))
            (key x => Some x)
            (key y => Some y)
            kx
            vx
            [(ky, vy), ..ys]
            xs
            axs
        | Equal =>
          rewrite Eq.trans (ord.flip kx ky) (Eq.cong Ordering.flip c),
              Map.Spec.mergeBelow
                (key x y => Some (f x y))
                (key x => Some x)
                (key y => Some y)
                ky
                (f vx vy)
                ys
                xs
                (rewrite Eq.flipped (ord.equal kx ky c) then axs),
              ord.equal kx ky c
        | Greater =>
          rewrite Map.Tree.lessOfGreater ord kx ky c,
              Map.Spec.mergeBelow
                (key x y => Some (f x y))
                (key x => Some x)
                (key y => Some y)
                ky
                vy
                (Map.Spec.insertWith f kx vx ys)
                xs
                (Map.Spec.ascendingWeaken ord (Some ky) kx (Map.Tree.lessOfGreater ord kx ky c) xs axs),
              Map.Spec.unionWithInsert f kx vx xs axs ys

theorem Map.Spec.mapMaybeSome ∀ (ys: List (k, v)): Map.Spec.mapMaybe (key y => Some y) ys = ys := match ys with
  | [] => byComputing
  | [(ky, vy), ..ys] => Eq.cong (zs => [(ky, vy), ..zs]) (Map.Spec.mapMaybeSome ys)

--| Inserting a sorted list's entries in turn, combining with `f`, is merging it in.
theorem Map.Spec.foldInsertWith ∀ [auto ord: Ord k] (f: v → v → v) (lo: Option k) (xs ys: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs):
    Map.Spec.foldLeft (l key value => Map.Spec.insertWith f key value l) ys xs = Map.Spec.unionWith f xs ys :=
  match xs, asc with
    | [], asc => (Map.Spec.mapMaybeSome ys).flipped
    | [(kx, vx), ..xs], Both a axs =>
      Eq.trans
        (Map.Spec.foldInsertWith f (Some kx) xs (Map.Spec.insertWith f kx vx ys) axs)
        (Map.Spec.unionWithInsert f kx vx xs axs ys)

-- What `lookupList` finds after each.

theorem Map.Spec.mergeAtUnionWith ∀ (f: v → v → v) (key: k) (a b: Option v):
    Map.Spec.mergeAt (key2 x y => Some (f x y)) (key2 x => Some x) (key2 y => Some y) key a b = Option.merge a b f :=
  match a, b with | Some _ | None, Some _ | None => byComputing

theorem Map.Spec.mergeAtIntersectWith ∀ (f: v → w → x) (key: k) (a: Option v) (b: Option w):
    Map.Spec.mergeAt (key2 x y => Some (f x y)) (key2 x => None) (key2 y => None) key a b
      = Option.flatMap a (value => Option.map b (f value)) :=
  match a, b with | Some _ | None, Some _ | None => byComputing

theorem Map.Spec.mergeAtDifference ∀ (key: k) (a: Option v) (b: Option w):
    Map.Spec.mergeAt (key2 x y => None) (key2 x => Some x) (key2 y => None) key a b
      = Option.filter a (value => ¬(Option.isSome b)) :=
  match a, b with | Some _ | None, Some _ | None => byComputing

-- Building a balanced tree from a sorted list, in one pass

theorem Map.Tree.halfLe ∀ (m: Nat): m / 2 ≤ m :=
  Nat.leTrans (m / 2) (m / 2 * 2) m (Nat.leMulPos (m / 2) 2 byComputing) (Nat.divFuelLe m m 2)

--| The first key, if any.
def Map.Spec.headKey: (entries: List (k, v)) → Option k
  | [] => None
  | [(kk, _), .._] => Some kk

--| A node from a left tree and the entries after it: the next entry is its
--| key, and `buildRight` builds its right tree from the ones after that. If
--| there's no next entry, the left tree is all there is.
def Map.Tree.joinBuilt (buildRight: List (k, v) → (Map.Tree k v, List (k, v))) (left: (Map.Tree k v, List (k, v))):
    (Map.Tree k v, List (k, v)) :=
  match left.snd with
    | [] => left
    | [(key, value), ..rest] =>
      let right := buildRight rest
      (Map.Tree.bin left.fst key value right.fst, right.snd)

--| A tree of the first `size` entries of `entries` (all of them if there are
--| fewer), half on each side of each node, and the entries after them: O(size).
--| It is `Map.Tree.joinBuilt` of the two halves ([`Map.Tree.buildStep`]).
-- `fuel` keeps the recursion structural; it is never less than `size`, so it
-- never runs out.
-- `joinBuilt` is written out, and a node of one key is made directly: a
-- closure for the right half and two calls for a leaf's empty subtrees are a
-- third of the cost of building a map from a sorted list.
def Map.Tree.buildFuel: (fuel: Nat) → (size: Nat) → (entries: List (k, v)) → (Map.Tree k v, List (k, v))
  | Zero, _, entries => (Tip, entries)
  | Succ _, Zero, entries => (Tip, entries)
  | Succ _, Succ Zero, [(key, value), ..rest] => (Bin 1 Tip key value Tip, rest)
  | Succ fuel, Succ m, entries =>
    match Map.Tree.buildFuel fuel (m / 2) entries with
      | (l, []) => (l, [])
      | (l, [(key, value), ..rest]) =>
        match Map.Tree.buildFuel fuel (m - m / 2) rest with
          | (r, after) => (Map.Tree.bin l key value r, after)

--| A tree of no keys takes no entries, whatever the fuel.
theorem Map.Tree.buildNone ∀ (fuel: Nat) (xs: List (k, v)): Map.Tree.buildFuel fuel 0 xs = (Tip, xs) := match fuel with
  | Zero => byComputing
  | Succ _ => byComputing

--| A node's two halves joined: what `buildFuel` writes out.
theorem Map.Tree.buildStep ∀ (fuel m: Nat) (xs: List (k, v)):
    Map.Tree.buildFuel (Succ fuel) (Succ m) xs
      = Map.Tree.joinBuilt (rest => Map.Tree.buildFuel fuel (m - m / 2) rest) (Map.Tree.buildFuel fuel (m / 2) xs) :=
  match m, xs with
    | Zero, [(key, value), ..rest] =>
      rewrite Map.Tree.buildNone fuel [(key, value), ..rest], Map.Tree.buildNone fuel rest
    | Zero, [] => rewrite Map.Tree.buildNone fuel ([]: List (k, v))
    | Succ n, xs =>
      match found: Map.Tree.buildFuel fuel (Succ n / 2) xs with
        | (l, []) => byComputing
        | (l, [(key, value), ..rest]) =>
          match other: Map.Tree.buildFuel fuel (Succ n - Succ n / 2) rest with
            | (r, after) => byComputing

--| The tree's entries, followed by those left over, are the entries.
theorem Map.Tree.joinBuiltOnto ∀ (buildRight: List (k, v) → (Map.Tree k v, List (k, v)))
    (h: ∀ (rest: List (k, v)) => Map.Tree.toListOnto (buildRight rest).fst (buildRight rest).snd = rest)
    (left: (Map.Tree k v, List (k, v))) (xs: List (k, v))
    (hl: Map.Tree.toListOnto left.fst left.snd = xs):
    Map.Tree.toListOnto (Map.Tree.joinBuilt buildRight left).fst (Map.Tree.joinBuilt buildRight left).snd = xs :=
  match left with
    | (l, []) => hl
    | (l, [(key, value), ..rest]) => rewrite h rest then hl

theorem Map.Tree.buildOnto ∀ (fuel n: Nat) (xs: List (k, v)):
    Map.Tree.toListOnto (Map.Tree.buildFuel fuel n xs).fst (Map.Tree.buildFuel fuel n xs).snd = xs :=
  match fuel, n with
    | Zero, n => byComputing
    | Succ fuel, Zero => byComputing
    | Succ fuel, Succ m =>
      rewrite Map.Tree.buildStep fuel m xs then
        Map.Tree.joinBuiltOnto
          (rest => Map.Tree.buildFuel fuel (m - m / 2) rest)
          (rest => Map.Tree.buildOnto fuel (m - m / 2) rest)
          (Map.Tree.buildFuel fuel (m / 2) xs)
          xs
          (Map.Tree.buildOnto fuel (m / 2) xs)

theorem Map.Tree.joinBuiltSized ∀ (buildRight: List (k, v) → (Map.Tree k v, List (k, v)))
    (h: ∀ (rest: List (k, v)) => Map.Tree.Sized (buildRight rest).fst) (left: (Map.Tree k v, List (k, v)))
    (sl: Map.Tree.Sized left.fst):
    Map.Tree.Sized (Map.Tree.joinBuilt buildRight left).fst :=
  match left with
    | (l, []) => sl
    | (l, [(key, value), ..rest]) => Map.Tree.binSized l key value (buildRight rest).fst sl (h rest)

theorem Map.Tree.buildSized ∀ (fuel n: Nat) (xs: List (k, v)): Map.Tree.Sized (Map.Tree.buildFuel fuel n xs).fst :=
  match fuel, n with
    | Zero, n => Trivial
    | Succ fuel, Zero => Trivial
    | Succ fuel, Succ m =>
      rewrite Map.Tree.buildStep fuel m xs then
        Map.Tree.joinBuiltSized
          (rest => Map.Tree.buildFuel fuel (m - m / 2) rest)
          (rest => Map.Tree.buildSized fuel (m - m / 2) rest)
          (Map.Tree.buildFuel fuel (m / 2) xs)
          (Map.Tree.buildSized fuel (m / 2) xs)

--| Keys in order: the tree's keys are above `lo` and below the first key
--| left over, and the entries left over stay above `lo`.
def Map.Tree.BuiltWithin (ord: Ord k) (lo: Option k) (built: (Map.Tree k v, List (k, v))): Prop :=
  (Map.Tree.Within ord lo (Map.Spec.headKey built.snd) built.fst) ∧ (Map.Spec.Ascending ord lo built.snd)

theorem Map.Spec.belowHeadKey ∀ (ord: Ord k) (key: k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord (Some key) xs):
    Map.Tree.Below ord key (Map.Spec.headKey xs) :=
  match xs, asc with
    | [], asc => Trivial
    | [(a, x), ..rest], Both ka arest => ka

theorem Map.Tree.joinBuiltWithin ∀ (ord: Ord k) (buildRight: List (k, v) → (Map.Tree k v, List (k, v)))
    (h: ∀ (lo: Option k) (rest: List (k, v)) => Map.Spec.Ascending ord lo rest
      → Map.Tree.BuiltWithin ord lo (buildRight rest))
    (left: (Map.Tree k v, List (k, v))) (lo: Option k)
    (hl: Map.Tree.BuiltWithin ord lo left):
    Map.Tree.BuiltWithin ord lo (Map.Tree.joinBuilt buildRight left) :=
  match left, hl with
    | (l, []), hl => hl
    | (l, [(key, value), ..rest]), Both wl (Both akey arest) =>
      match h (Some key) rest arest with
        | Both wr asc =>
          Both
            (Both (Both akey (Map.Spec.belowHeadKey ord key (buildRight rest).snd asc)) (Both wl wr))
            (Map.Spec.ascendingWeaken ord lo key akey (buildRight rest).snd asc)

theorem Map.Tree.buildWithin ∀ (ord: Ord k) (fuel n: Nat) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs):
    Map.Tree.BuiltWithin ord lo (Map.Tree.buildFuel fuel n xs) :=
  match fuel, n with
    | Zero, n => Both Trivial asc
    | Succ fuel, Zero => Both Trivial asc
    | Succ fuel, Succ m =>
      rewrite Map.Tree.buildStep fuel m xs then
        Map.Tree.joinBuiltWithin ord
          (rest => Map.Tree.buildFuel fuel (m - m / 2) rest)
          (lo2 rest asc2 => Map.Tree.buildWithin ord fuel (m - m / 2) lo2 rest asc2)
          (Map.Tree.buildFuel fuel (m / 2) xs)
          lo
          (Map.Tree.buildWithin ord fuel (m / 2) lo xs asc)

--| With enough fuel, what's left over is what `drop` leaves.
theorem Map.Tree.joinBuiltRest ∀ (buildRight: List (k, v) → (Map.Tree k v, List (k, v))) (r: Nat)
    (h: ∀ (rest: List (k, v)) => (buildRight rest).snd = List.drop rest r)
    (left: (Map.Tree k v, List (k, v))) (a: Nat) (xs: List (k, v))
    (hl: left.snd = List.drop xs a):
    (Map.Tree.joinBuilt buildRight left).snd = List.drop xs (a + Succ r) :=
  match left with
    | (l, []) => rewrite List.dropAdd a (Succ r) xs, hl.flipped
    | (l, [(key, value), ..rest]) => rewrite List.dropAdd a (Succ r) xs, hl.flipped then h rest

theorem Map.Tree.buildRest ∀ (fuel n: Nat) (xs: List (k, v))
    (h: n ≤ fuel):
    (Map.Tree.buildFuel fuel n xs).snd = List.drop xs n :=
  match fuel, n with
    | Zero | Succ _, Zero => byComputing
    | Succ fuel, Succ m =>
      rewrite Map.Tree.buildStep fuel m xs then
        Eq.trans
          (Map.Tree.joinBuiltRest
            (rest => Map.Tree.buildFuel fuel (m - m / 2) rest)
            (m - m / 2)
            (rest => Map.Tree.buildRest fuel (m - m / 2) rest (Nat.leTrans (m - m / 2) m fuel (Nat.subLe m (m / 2)) h))
            (Map.Tree.buildFuel fuel (m / 2) xs)
            (m / 2)
            xs
            (Map.Tree.buildRest fuel (m / 2) xs (Nat.leTrans (m / 2) m fuel (Map.Tree.halfLe m) h)))
          (Eq.cong
            (n => List.drop xs n)
            (Eq.trans
              (Nat.addSucc (m / 2) (m - m / 2))
              (Eq.cong Succ (Nat.addSubCancel (m / 2) m (Map.Tree.halfLe m)))))

theorem Map.Tree.withinNoneHigh ∀ (ord: Ord k) (lo: Option k) (t: Map.Tree k v) (hi: Option k)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.Within ord lo None t :=
  match hi with
    | None => w
    | Some a => Map.Tree.withinHigh ord lo a None t Trivial w

--| The number of entries, counted onto `count` in a loop: `List.length`
--| recurses once per entry, which overflows the stack in JS for long lists.
def Map.Spec.countOnto (count: Nat) (entries: List (k, v)): Nat := entries.foldLeft count (total _ => Succ total)

--| The number of entries, counted in a loop.
def Map.Spec.countEntries (xs: List (k, v)): Nat := Map.Spec.countOnto 0 xs

theorem Map.Spec.countOntoLength ∀ (count: Nat) (xs: List (k, v)):
    Map.Spec.countOnto count xs = List.length xs + count :=
  match xs with
    | [] => byComputing
    | [entry, ..rest] => Eq.trans (Map.Spec.countOntoLength (Succ count) rest) (Nat.addSucc (List.length rest) count)

theorem Map.Spec.countEntriesLength ∀ (xs: List (k, v)): Map.Spec.countEntries xs = List.length xs :=
  Eq.trans (Map.Spec.countOntoLength 0 xs) (Nat.addZero (List.length xs))

--| The entries counted are no more than the list has. A theorem of its own, so
--| that `List.length`, which its statement names, isn't a term of a run-time
--| definition that uses it as a proof.
theorem Map.Spec.countEntriesLe ∀ (xs: List (k, v)): Map.Spec.countEntries xs ≤ List.length xs :=
  Nat.leOfEq (Map.Spec.countEntries xs) (List.length xs) (Map.Spec.countEntriesLength xs)

theorem Map.Spec.dropCountEntries ∀ (xs: List (k, v)): List.drop xs (Map.Spec.countEntries xs) = [] :=
  rewrite Map.Spec.countEntriesLength xs then List.dropLength xs

--| A node joined from a left tree of `a` keys and a right one of `b`, with
--| `a ≤ b ≤ a + 1`, is balanced and holds `a + b + 1` keys, when there are
--| entries enough for its key and right tree.
theorem Map.Tree.joinBuiltBalanced ∀ (buildRight: List (k, v) → (Map.Tree k v, List (k, v))) (a b: Nat)
    (h: ∀ (rest: List (k, v)) => b ≤ List.length rest
      → Map.Tree.Balanced (buildRight rest).fst ∧ Map.Tree.size (buildRight rest).fst = b)
    (left: (Map.Tree k v, List (k, v)))
    (bl: Map.Tree.Balanced left.fst)
    (sizeLeft: Map.Tree.size left.fst = a)
    (enough: Succ b ≤ List.length left.snd)
    (halves: a ≤ b ∧ b ≤ a + 1):
    Map.Tree.Balanced (Map.Tree.joinBuilt buildRight left).fst
      ∧ Map.Tree.size (Map.Tree.joinBuilt buildRight left).fst = Succ (a + b) :=
  match left with
    | (l, [(key, value), ..rest]) =>
      let right := h rest (arithmetic: b ≤ List.length rest)
      Both
        (Both
          (Both
            (arithmetic [right.right, halves.left, halves.right])
            (arithmetic [right.right, halves.left, halves.right]))
          (Both bl right.left))
        (arithmetic [right.right])

--| With enough fuel and entries, `buildFuel` makes a balanced tree of
--| exactly `n` keys: each node's two halves differ by at most one key.
theorem Map.Tree.buildBalanced ∀ (fuel n: Nat) (xs: List (k, v))
    (h: n ≤ fuel)
    (enough: n ≤ List.length xs):
    Map.Tree.Balanced (Map.Tree.buildFuel fuel n xs).fst ∧ Map.Tree.size (Map.Tree.buildFuel fuel n xs).fst = n :=
  match fuel, n with
    | Zero, n => Both Trivial arithmetic
    | Succ fuel, Zero => Both Trivial byComputing
    | Succ fuel, Succ m =>
      let left := Map.Tree.buildBalanced fuel (m / 2) xs arithmetic arithmetic
      let rest := Map.Tree.buildRest fuel (m / 2) xs arithmetic
      let dropped := List.lengthDrop xs (m / 2) arithmetic
      let joined :=
        Map.Tree.joinBuiltBalanced
          (rest => Map.Tree.buildFuel fuel (m - m / 2) rest)
          (m / 2)
          (m - m / 2)
          (rest more => Map.Tree.buildBalanced fuel (m - m / 2) rest arithmetic more)
          (Map.Tree.buildFuel fuel (m / 2) xs)
          left.left
          left.right
          (rewrite rest then arithmetic)
          (Both arithmetic arithmetic)
      rewrite Map.Tree.buildStep fuel m xs then Both joined.left (arithmetic [joined.right])

--| The raw map of a sorted list's entries, O(n). The entries are counted once: the count is both the number of keys
--| and the fuel the tree is built with.
def Map.Raw.fromSorted [auto ord: Ord k] (xs: List (k, v)) (sorted: Map.Spec.Sorted ord xs): Map.Raw k v :=
  let n := Map.Spec.countEntries xs
  let built := Map.Tree.buildFuel n n xs
  {
    tree = built.fst,
    ordered = Map.Tree.withinNoneHigh ord None built.fst
      (Map.Spec.headKey built.snd)
      (Map.Tree.buildWithin ord n n None xs sorted).left,
    sized = Map.Tree.buildSized n n xs,
    balanced = (Map.Tree.buildBalanced n n xs (Nat.leRefl n) (Map.Spec.countEntriesLe xs)).left
  }

theorem Map.Raw.toListFromSorted ∀ [auto ord: Ord k] (xs: List (k, v))
    (sorted: Map.Spec.Sorted ord xs):
    Map.Raw.toList (Map.Raw.fromSorted xs sorted) = xs :=
  Eq.trans
    (Eq.cong
      (rest =>
        Map.Tree.toListOnto (Map.Tree.buildFuel (Map.Spec.countEntries xs) (Map.Spec.countEntries xs) xs).fst rest)
      (Eq.flipped
        (Eq.trans
          (Map.Tree.buildRest
            (Map.Spec.countEntries xs)
            (Map.Spec.countEntries xs)
            xs
            (Nat.leRefl (Map.Spec.countEntries xs)))
          (Map.Spec.dropCountEntries xs))))
    (Map.Tree.buildOnto (Map.Spec.countEntries xs) (Map.Spec.countEntries xs) xs)

--| Whether the keys are ascending, each above `lo`: one pass, O(n).
@[tailrec]
def Map.Spec.isAscending [auto ord: Ord k]: (bound: Option k) → (entries: List (k, v)) → Bool
  | _, [] => True
  | None, [(kk, _), ..rest] => Map.Spec.isAscending (Some kk) rest
  | Some lo, [(kk, _), ..rest] => if Map.Spec.isLess lo kk then Map.Spec.isAscending (Some kk) rest else False

theorem Map.Spec.ascendingOfCheck ∀ [auto ord: Ord k] (lo: Option k) (xs: List (k, v))
    (h: Map.Spec.isAscending lo xs = True):
    Map.Spec.Ascending ord lo xs :=
  match lo, xs with
    | lo, [] => Trivial
    | None, [(kk, vv), ..rest] => Both Trivial (Map.Spec.ascendingOfCheck (Some kk) rest h)
    | Some lo, [(kk, vv), ..rest] =>
      match c: Ord.compare lo kk with
        | Less => Both byComputing (Map.Spec.ascendingOfCheck (Some kk) rest h)

--| On ascending keys the last entry for a key is the only one.
theorem Map.Spec.lookupLastAscending ∀ [auto ord: Ord k] (key: k) (lo: Option k) (xs: List (k, v))
    (asc: Map.Spec.Ascending ord lo xs):
    Map.lookupLast key xs = Map.Tree.lookupList key xs :=
  match xs, asc with
    | [], asc => byComputing
    | [(kk, vv), ..rest], Both a arest =>
      rewrite Map.Spec.lookupLastAscending key (Some kk) rest arest then
        match d: Ord.compare key kk with
          | Equal =>
            rewrite Map.Spec.lookupBelow key kk rest arest (z => Ordering.equalNotGreater (Eq.trans d.flipped z)), d
          | Less =>
            rewrite Map.Spec.lookupBelow key kk rest arest (z => Ordering.lessNotGreater (Eq.trans d.flipped z)), d
          | Greater =>
            match e: Map.Tree.lookupList key rest with
              | Some x => byComputing
              | None => rewrite d

--| `fromList`, but O(n) when the keys come in ascending order: then the tree
--| is built from the list directly.
def Map.Raw.fromListFast [auto ord: Ord k] (xs: List (k, v)): Map.Raw k v :=
  Map.Raw.fromListChecked xs (Map.Spec.isAscending None xs) byComputing

--| `fromListFast`, given whether the keys are ascending.
def Map.Raw.fromListChecked [auto ord: Ord k] (xs: List (k, v)):
    (ascending: Bool) → (h: Map.Spec.isAscending None xs = ascending) → Map.Raw k v
  | True, h => Map.Raw.fromSorted xs (Map.Spec.ascendingOfCheck None xs h)
  | False, _ => Map.Raw.fromList xs

theorem Map.Raw.toListFromListFast ∀ [auto ord: Ord k] (xs: List (k, v)):
    Map.Raw.toList (Map.Raw.fromListFast xs) = Map.Spec.fromList xs :=
  Map.Raw.toListFromListChecked xs (Map.Spec.isAscending None xs) byComputing

theorem Map.Raw.toListFromListChecked ∀ [auto ord: Ord k] (xs: List (k, v)) (ascending: Bool)
    (c: Map.Spec.isAscending None xs = ascending):
    Map.Raw.toList (Map.Raw.fromListChecked xs ascending c) = Map.Spec.fromList xs :=
  match ascending with
    | True =>
      Eq.trans
        (Map.Raw.toListFromSorted xs (Map.Spec.ascendingOfCheck None xs c))
        (Map.Spec.extLookup None xs
          (Map.Spec.fromList xs)
          (Map.Spec.ascendingOfCheck None xs c)
          (rewrite <- Map.Raw.toListFromList xs then Map.Raw.toListSorted (Map.Raw.fromList xs))
          (key =>
            calc Map.Tree.lookupList key xs
              _ = Map.lookupLast key xs :=
                Eq.flipped (Map.Spec.lookupLastAscending key None xs (Map.Spec.ascendingOfCheck None xs c))
              _ = Map.Raw.get key (Map.Raw.fromList xs) := (Map.Raw.getFromList key xs).flipped
              _ = Map.Tree.lookupList key (Map.Raw.fromList xs).toList := Map.Raw.getToList key (Map.Raw.fromList xs)
              _ = Map.Tree.lookupList key (Map.Spec.fromList xs) :=
                Eq.cong (Map.Tree.lookupList key) (Map.Raw.toListFromList xs)))
    | False => Map.Raw.toListFromList xs

theorem Map.Raw.getFromListFast ∀ [auto ord: Ord k] (key: k) (xs: List (k, v)):
    Map.Raw.get key (Map.Raw.fromListFast xs) = Map.lookupLast key xs :=
  calc Map.Raw.get key (Map.Raw.fromListFast xs)
    _ = Map.Tree.lookupList key (Map.Raw.fromListFast xs).toList := Map.Raw.getToList key (Map.Raw.fromListFast xs)
    _ = Map.Tree.lookupList key (Map.Spec.fromList xs) :=
      Eq.cong (Map.Tree.lookupList key) (Map.Raw.toListFromListFast xs)
    _ = Map.Tree.lookupList key (Map.Raw.fromList xs).toList :=
      Eq.flipped (Eq.cong (Map.Tree.lookupList key) (Map.Raw.toListFromList xs))
    _ = Map.Raw.get key (Map.Raw.fromList xs) := Eq.flipped (Map.Raw.getToList key (Map.Raw.fromList xs))
    _ = Map.lookupLast key xs := Map.Raw.getFromList key xs

-- The raw operations

--| Two raw maps merged entry by entry (see `Map.Spec.merge`).
@[noReceiver]
def Map.Raw.merge [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (a: Map.Raw k v) (b: Map.Raw k w):
    Map.Raw k x :=
  Map.Raw.fromSorted
    (Map.Spec.merge both onlyLeft onlyRight (Map.Raw.toList a) (Map.Raw.toList b))
    (Map.Spec.mergeAscending both onlyLeft onlyRight None
      (Map.Raw.toList a)
      (Map.Raw.toList b)
      (Map.Raw.toListSorted a)
      (Map.Raw.toListSorted b))

theorem Map.Raw.toListMerge ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (a: Map.Raw k v) (b: Map.Raw k w):
    Map.Raw.toList (Map.Raw.merge both onlyLeft onlyRight a b)
      = Map.Spec.merge both onlyLeft onlyRight (Map.Raw.toList a) (Map.Raw.toList b) :=
  Map.Raw.toListFromSorted
    (Map.Spec.merge both onlyLeft onlyRight (Map.Raw.toList a) (Map.Raw.toList b))
    (Map.Spec.mergeAscending both onlyLeft onlyRight None
      (Map.Raw.toList a)
      (Map.Raw.toList b)
      (Map.Raw.toListSorted a)
      (Map.Raw.toListSorted b))

--| The entries `f` keeps, with the values it gives, O(n).
@[noReceiver]
def Map.Raw.mapMaybe [auto ord: Ord k] (f: k → v → Option w) (m: Map.Raw k v): Map.Raw k w :=
  Map.Raw.fromSorted
    (Map.Spec.mapMaybe f (Map.Raw.toList m))
    (Map.Spec.mapMaybeAscending ord f None (Map.Raw.toList m) (Map.Raw.toListSorted m))

theorem Map.Raw.toListMapMaybe ∀ [auto ord: Ord k] (f: k → v → Option w) (m: Map.Raw k v):
    Map.Raw.toList (Map.Raw.mapMaybe f m) = Map.Spec.mapMaybe f (Map.Raw.toList m) :=
  Map.Raw.toListFromSorted
    (Map.Spec.mapMaybe f (Map.Raw.toList m))
    (Map.Spec.mapMaybeAscending ord f None (Map.Raw.toList m) (Map.Raw.toListSorted m))

--| The entries for which `p` holds, O(n).
@[noReceiver]
def Map.Raw.filter [auto ord: Ord k] (p: k → v → Bool) (m: Map.Raw k v): Map.Raw k v :=
  Map.Raw.fromSorted
    (List.filter (Map.Raw.toList m) (e => p e.fst e.snd))
    (Map.Spec.filterAscending p None (Map.Raw.toList m) (Map.Raw.toListSorted m))

--| Whether `a` is small enough beside `b` to work key by key: O(n log m)
--| against the merge's O(n + m).
def Map.Raw.isSmall (a: Map.Raw k v [ord := o]) (b: Map.Raw k w [ord := o]): Bool :=
  Nat.leq (Map.Raw.size a * 8) (Map.Raw.size b)

--| Both maps' entries; where both have a key, `f` of the first map's value
--| and the second's.
@[noReceiver]
def Map.Raw.unionWith [auto ord: Ord k] (f: v → v → v) (a b: Map.Raw k v): Map.Raw k v :=
  if Map.Raw.isSmall a b then Map.Raw.foldLeft (acc key value => Map.Raw.insertWith f key value acc) b a
  else if Map.Raw.isSmall b a then
    Map.Raw.foldLeft (acc key value => Map.Raw.insertWith (new old => f old new) key value acc) a b
  else Map.Raw.merge (key x y => Some (f x y)) (key x => Some x) (key y => Some y) a b

--| Both maps' entries; where both have a key, the first map's value.
def Map.Raw.union [auto ord: Ord k] (a b: Map.Raw k v): Map.Raw k v := Map.Raw.unionWith (new old => new) a b

--| The keys of both maps, with `f` of their values.
@[noReceiver]
def Map.Raw.intersectWith [auto ord: Ord k] (f: v → w → x) (a: Map.Raw k v) (b: Map.Raw k w): Map.Raw k x :=
  if Map.Raw.isSmall a b then Map.Raw.mapMaybe (key value => Option.map (Map.Raw.get key b) (f value)) a
  else Map.Raw.merge (key x y => Some (f x y)) (key x => None) (key y => None) a b

--| The entries of `a` whose keys aren't in `b`.
def Map.Raw.difference [auto ord: Ord k] (a: Map.Raw k v) (b: Map.Raw k w): Map.Raw k v :=
  if Map.Raw.isSmall a b then Map.Raw.mapMaybe (key value => if Map.Raw.contains key b then None else Some value) a
  else if Map.Raw.isSmall b a then Map.Raw.foldLeft (acc key value => Map.Raw.remove key acc) a b
  else Map.Raw.merge (key x y => None) (key x => Some x) (key y => None) a b

-- What they do to the entries.

theorem Map.Raw.toListFilterList ∀ [auto ord: Ord k] (m: Map.Raw k v) (p: k → v → Bool):
    Map.Raw.toList (Map.Raw.filter p m) = List.filter (Map.Raw.toList m) (e => p e.fst e.snd) :=
  Map.Raw.toListFromSorted
    (List.filter (Map.Raw.toList m) (e => p e.fst e.snd))
    (Map.Spec.filterAscending p None (Map.Raw.toList m) (Map.Raw.toListSorted m))

theorem Map.Raw.toListFilter ∀ [auto ord: Ord k] (p: k → v → Bool) (m: Map.Raw k v):
    Map.Raw.toList (Map.Raw.filter p m) = Map.Spec.filter p (Map.Raw.toList m) :=
  Eq.trans
    (Map.Raw.toListFilterList m p)
    (Eq.flipped (Map.Spec.filterOnto p [] (Map.Raw.toList m) (Map.Raw.toListSorted m)))

theorem Map.Raw.toListUnionWith ∀ [auto ord: Ord k] (f: v → v → v) (a b: Map.Raw k v):
    Map.Raw.toList (Map.Raw.unionWith f a b) = Map.Spec.unionWith f (Map.Raw.toList a) (Map.Raw.toList b) :=
  match c: Map.Raw.isSmall a b with
    | True =>
      rewrite Map.Raw.foldLeftToList (acc key value => Map.Raw.insertWith f key value acc) b a then
        Eq.trans
          (Map.Raw.toListFold
            (acc key value => Map.Raw.insertWith f key value acc)
            ((l: List (k, v)) (key: k) (value: v) => Map.Spec.insertWith f key value l)
            (m key value => Map.Raw.toListInsertWith f key value m)
            b
            (Map.Raw.toList a))
          (Map.Spec.foldInsertWith f None (Map.Raw.toList a) (Map.Raw.toList b) (Map.Raw.toListSorted a))
    | False =>
      match d: Map.Raw.isSmall b a with
        | True =>
          rewrite Map.Raw.foldLeftToList
                (acc key value => Map.Raw.insertWith (new old => f old new) key value acc)
                a
                b then
            calc (Map.Spec.foldLeft
              (acc key value => Map.Raw.insertWith (new old => f old new) key value acc)
              a
              b.toList).toList
              _ = Map.Spec.foldLeft
                  (l key value => Map.Spec.insertWith (new old => f old new) key value l)
                  a.toList
                  b.toList :=
                Map.Raw.toListFold
                  (acc key value => Map.Raw.insertWith (new old => f old new) key value acc)
                  ((l: List (k, v)) (key: k) (value: v) => Map.Spec.insertWith (new old => f old new) key value l)
                  (m key value => Map.Raw.toListInsertWith (new old => f old new) key value m)
                  a
                  (Map.Raw.toList b)
              _ = Map.Spec.unionWith (new old => f old new) b.toList a.toList :=
                Map.Spec.foldInsertWith
                  (new old => f old new)
                  None
                  (Map.Raw.toList b)
                  (Map.Raw.toList a)
                  (Map.Raw.toListSorted b)
              _ = Map.Spec.unionWith f a.toList b.toList :=
                Map.Spec.unionWithFlip f
                  (Map.Raw.toList a)
                  (Map.Raw.toList b)
                  (Map.Raw.toListSorted a)
                  (Map.Raw.toListSorted b)
        | False => Map.Raw.toListMerge (key x y => Some (f x y)) (key x => Some x) (key y => Some y) a b

theorem Map.Raw.toListUnion ∀ [auto ord: Ord k] (a b: Map.Raw k v):
    Map.Raw.toList (Map.Raw.union a b) = Map.Spec.union (Map.Raw.toList a) (Map.Raw.toList b) :=
  Eq.trans
    (Map.Raw.toListUnionWith (new old => new) a b)
    (Eq.flipped
      (Map.Spec.foldInsertWith (new old => new) None (Map.Raw.toList a) (Map.Raw.toList b) (Map.Raw.toListSorted a)))

--| Sorted lists in which `lookupList` finds what the merge finds are the merge.
theorem Map.Spec.mergeExt ∀ [auto ord: Ord k] (both: k → v → w → Option x) (onlyLeft: k → v → Option x)
    (onlyRight: k → w → Option x) (xs: List (k, v)) (ys: List (k, w)) (zs: List (k, x))
    (ax: Map.Spec.Sorted ord xs)
    (ay: Map.Spec.Sorted ord ys)
    (az: Map.Spec.Sorted ord zs)
    (same: ∀ (key: k) => Map.Tree.lookupList key zs
      = Map.Spec.mergeAt both onlyLeft onlyRight key (Map.Tree.lookupList key xs) (Map.Tree.lookupList key ys)):
    zs = Map.Spec.merge both onlyLeft onlyRight xs ys :=
  Map.Spec.extLookup None zs
    (Map.Spec.merge both onlyLeft onlyRight xs ys)
    az
    (Map.Spec.mergeAscending both onlyLeft onlyRight None xs ys ax ay)
    (key => Eq.trans (same key) (Eq.flipped (Map.Spec.lookupMerge both onlyLeft onlyRight key None xs ys ax ay)))

theorem Option.mergeFlip ∀ (f: v → v → v) (a b: Option v):
    Option.merge b a (new old => f old new) = Option.merge a b f :=
  match a, b with | Some _ | None, Some _ | None => byComputing

--| Merging sorted lists the other way round, with `f`'s arguments swapped,
--| gives the same entries.
theorem Map.Spec.unionWithFlip ∀ [auto ord: Ord k] (f: v → v → v) (xs ys: List (k, v))
    (ax: Map.Spec.Sorted ord xs)
    (ay: Map.Spec.Sorted ord ys):
    Map.Spec.unionWith (new old => f old new) ys xs = Map.Spec.unionWith f xs ys :=
  Map.Spec.mergeExt
    (key x y => Some (f x y))
    (key x => Some x)
    (key y => Some y)
    xs
    ys
    (Map.Spec.unionWith (new old => f old new) ys xs)
    ax
    ay
    (Map.Spec.mergeAscending (key x y => Some (f y x)) (key x => Some x) (key y => Some y) None ys xs ay ax)
    (key =>
      calc Map.Tree.lookupList key (Map.Spec.unionWith (new old => f old new) ys xs)
        _ = Map.Spec.mergeAt
            (key2 x y => Some (f y x))
            (key2 x => Some x)
            (key2 y => Some y)
            key
            (Map.Tree.lookupList key ys)
            (Map.Tree.lookupList key xs) :=
          Map.Spec.lookupMerge (key2 x y => Some (f y x)) (key2 x => Some x) (key2 y => Some y) key None ys xs ay ax
        _ = Option.merge (Map.Tree.lookupList key ys) (Map.Tree.lookupList key xs) (new old => f old new) :=
          Map.Spec.mergeAtUnionWith (new old => f old new) key (Map.Tree.lookupList key ys) (Map.Tree.lookupList key xs)
        _ = Option.merge (Map.Tree.lookupList key xs) (Map.Tree.lookupList key ys) f :=
          Option.mergeFlip f (Map.Tree.lookupList key xs) (Map.Tree.lookupList key ys)
        _ = Map.Spec.mergeAt
            (key2 x y => Some (f x y))
            (key2 x => Some x)
            (key2 y => Some y)
            key
            (Map.Tree.lookupList key xs)
            (Map.Tree.lookupList key ys) :=
          Eq.flipped (Map.Spec.mergeAtUnionWith f key (Map.Tree.lookupList key xs) (Map.Tree.lookupList key ys)))

theorem Map.Raw.containsIsSome ∀ [auto ord: Ord k] (key: k) (m: Map.Raw k v):
    Map.Raw.contains key m = Option.isSome (Map.Raw.get key m) :=
  match c: Map.Raw.get key m with | Some _ | None => byComputing

theorem Map.Raw.toListIntersectWith ∀ [auto ord: Ord k] (f: v → w → x) (a: Map.Raw k v) (b: Map.Raw k w):
    Map.Raw.toList (Map.Raw.intersectWith f a b) = Map.Spec.intersectWith f (Map.Raw.toList a) (Map.Raw.toList b) :=
  match c: Map.Raw.isSmall a b with
    | True =>
      Map.Spec.mergeExt
        (key x y => Some (f x y))
        (key x => None)
        (key y => None)
        (Map.Raw.toList a)
        (Map.Raw.toList b)
        (Map.Raw.toList (Map.Raw.mapMaybe (key value => Option.map (Map.Raw.get key b) (f value)) a))
        (Map.Raw.toListSorted a)
        (Map.Raw.toListSorted b)
        (Map.Raw.toListSorted (Map.Raw.mapMaybe (key value => Option.map (Map.Raw.get key b) (f value)) a))
        (key =>
          calc Map.Tree.lookupList key
            (Map.Raw.toList (Map.Raw.mapMaybe (key2 value => Option.map (Map.Raw.get key2 b) (f value)) a))
            _ = Map.Tree.lookupList key
                (Map.Spec.mapMaybe (key2 value => Option.map (Map.Raw.get key2 b) (f value)) (Map.Raw.toList a)) :=
              Eq.cong
                (Map.Tree.lookupList key)
                (Map.Raw.toListMapMaybe (key2 value => Option.map (Map.Raw.get key2 b) (f value)) a)
            _ = Option.flatMap (Map.Tree.lookupList key (Map.Raw.toList a)) (value =>
                Option.map (Map.Raw.get key b) (f value)) :=
              Map.Spec.lookupMapMaybe
                (key2 value => Option.map (Map.Raw.get key2 b) (f value))
                key
                None
                (Map.Raw.toList a)
                (Map.Raw.toListSorted a)
            _ = Option.flatMap (Map.Tree.lookupList key (Map.Raw.toList a)) (value =>
                Option.map (Map.Tree.lookupList key (Map.Raw.toList b)) (f value)) :=
              Eq.cong
                (o => Option.flatMap (Map.Tree.lookupList key (Map.Raw.toList a)) (value => Option.map o (f value)))
                (Map.Raw.getToList key b)
            _ = Map.Spec.mergeAt
                (key2 x y => Some (f x y))
                (key2 x => None)
                (key2 y => None)
                key
                (Map.Tree.lookupList key (Map.Raw.toList a))
                (Map.Tree.lookupList key (Map.Raw.toList b)) :=
              Eq.flipped
                (Map.Spec.mergeAtIntersectWith f key
                  (Map.Tree.lookupList key (Map.Raw.toList a))
                  (Map.Tree.lookupList key (Map.Raw.toList b))))
    | False => Map.Raw.toListMerge (key x y => Some (f x y)) (key x => None) (key y => None) a b

--| `difference`'s key-by-key step finds what the merge finds.
theorem Map.Spec.mergeAtDifferenceStep ∀ (key: k) (present: Bool) (a: Option v) (b: Option w)
    (h: present = Option.isSome b):
    Option.flatMap a (value => if present then None else Some value)
      = Map.Spec.mergeAt (key2 x y => None) (key2 x => Some x) (key2 y => None) key a b :=
  match a, b with
    | None, None | Some _ => byComputing
    | Some _, None | Some _ => rewrite h

theorem Map.Raw.toListDifference ∀ [auto ord: Ord k] (a: Map.Raw k v) (b: Map.Raw k w):
    Map.Raw.toList (Map.Raw.difference a b) = Map.Spec.difference (Map.Raw.toList a) (Map.Raw.toList b) :=
  match c: Map.Raw.isSmall a b with
    | True =>
      Map.Spec.mergeExt
        (key x y => None)
        (key x => Some x)
        (key y => None)
        (Map.Raw.toList a)
        (Map.Raw.toList b)
        (Map.Raw.toList (Map.Raw.mapMaybe (key value => if Map.Raw.contains key b then None else Some value) a))
        (Map.Raw.toListSorted a)
        (Map.Raw.toListSorted b)
        (Map.Raw.toListSorted (Map.Raw.mapMaybe (key value => if Map.Raw.contains key b then None else Some value) a))
        (key =>
          calc Map.Tree.lookupList key
            (Map.Raw.toList (Map.Raw.mapMaybe (key2 value => if Map.Raw.contains key2 b then None else Some value) a))
            _ = Map.Tree.lookupList key
                (Map.Spec.mapMaybe
                  (key2 value => if Map.Raw.contains key2 b then None else Some value)
                  (Map.Raw.toList a)) :=
              Eq.cong
                (Map.Tree.lookupList key)
                (Map.Raw.toListMapMaybe (key2 value => if Map.Raw.contains key2 b then None else Some value) a)
            _ = Option.flatMap (Map.Tree.lookupList key (Map.Raw.toList a)) (value =>
                if Map.Raw.contains key b then None else Some value) :=
              Map.Spec.lookupMapMaybe
                (key2 value => if Map.Raw.contains key2 b then None else Some value)
                key
                None
                (Map.Raw.toList a)
                (Map.Raw.toListSorted a)
            _ = Map.Spec.mergeAt
                (key2 x y => None)
                (key2 x => Some x)
                (key2 y => None)
                key
                (Map.Tree.lookupList key (Map.Raw.toList a))
                (Map.Tree.lookupList key (Map.Raw.toList b)) :=
              Map.Spec.mergeAtDifferenceStep key
                (Map.Raw.contains key b)
                (Map.Tree.lookupList key (Map.Raw.toList a))
                (Map.Tree.lookupList key (Map.Raw.toList b))
                (Eq.trans (Map.Raw.containsIsSome key b) (Eq.cong Option.isSome (Map.Raw.getToList key b))))
    | False =>
      match d: Map.Raw.isSmall b a with
        | True =>
          rewrite Map.Raw.foldLeftToList (acc key value => Map.Raw.remove key acc) a b then
            Map.Spec.mergeExt
              (key x y => None)
              (key x => Some x)
              (key y => None)
              (Map.Raw.toList a)
              (Map.Raw.toList b)
              (Map.Raw.toList (Map.Spec.foldLeft (acc key value => Map.Raw.remove key acc) a (Map.Raw.toList b)))
              (Map.Raw.toListSorted a)
              (Map.Raw.toListSorted b)
              (Map.Raw.toListSorted (Map.Spec.foldLeft (acc key value => Map.Raw.remove key acc) a (Map.Raw.toList b)))
              (key =>
                calc Map.Tree.lookupList key
                  (Map.Raw.toList (Map.Spec.foldLeft (acc key2 value => Map.Raw.remove key2 acc) a (Map.Raw.toList b)))
                  _ = Map.Raw.get key
                      (Map.Spec.foldLeft (acc key2 value => Map.Raw.remove key2 acc) a (Map.Raw.toList b)) :=
                    Eq.flipped
                      (Map.Raw.getToList key
                        (Map.Spec.foldLeft (acc key2 value => Map.Raw.remove key2 acc) a (Map.Raw.toList b)))
                  _ = Option.filter (Map.Raw.get key a) (value =>
                      ¬(Option.isSome (Map.Tree.lookupList key (Map.Raw.toList b)))) :=
                    Map.Raw.getFoldRemove key a (Map.Raw.toList b)
                  _ = Map.Spec.mergeAt
                      (key2 x y => None)
                      (key2 x => Some x)
                      (key2 y => None)
                      key
                      (Map.Tree.lookupList key (Map.Raw.toList a))
                      (Map.Tree.lookupList key (Map.Raw.toList b)) :=
                    rewrite Map.Raw.getToList key a then
                      Eq.flipped
                        (Map.Spec.mergeAtDifference key
                          (Map.Tree.lookupList key (Map.Raw.toList a))
                          (Map.Tree.lookupList key (Map.Raw.toList b))))
        | False => Map.Raw.toListMerge (key x y => None) (key x => Some x) (key y => None) a b

--| Removing each key of a list: what is left is what the list doesn't have.
theorem Map.Raw.getFoldRemove ∀ [auto ord: Ord k] (key: k) (m: Map.Raw k v) (ys: List (k, w)):
    Map.Raw.get key (Map.Spec.foldLeft (acc key2 value => Map.Raw.remove key2 acc) m ys)
      = Option.filter (Map.Raw.get key m) (value => ¬(Option.isSome (Map.Tree.lookupList key ys))) :=
  match ys with
    | [] =>
      match c: Map.Raw.get key m with
        | None | Some _ => byComputing
    | [(kk, vv), ..rest] =>
      rewrite Map.Raw.getFoldRemove key (Map.Raw.remove kk m) rest then
        match e: Ord.compare key kk with
          | Equal =>
            let gone: Map.Raw.get key (Map.Raw.remove kk m) = None :=
              rewrite ord.equal key kk e then Map.Raw.getRemove kk m
            rewrite gone then
              match c: Map.Raw.get key m with
                | None | Some _ => byComputing
          | Less =>
            rewrite Map.Raw.getRemoveOther kk key
              (Map.Spec.notEqualOfCompare key kk (z => Ordering.lessNotEqual (Eq.trans e.flipped z)))
              m
          | Greater =>
            rewrite Map.Raw.getRemoveOther kk key
              (Map.Spec.notEqualOfCompare key kk (z => Ordering.greaterNotEqual (Eq.trans e.flipped z)))
              m

-- What `get` finds after each.

theorem Map.Raw.getUnionWith ∀ [auto ord: Ord k] (a: Map.Raw k v) (key: k) (b: Map.Raw k v) (f: v → v → v):
    Map.Raw.get key (Map.Raw.unionWith f a b) = Option.merge (Map.Raw.get key a) (Map.Raw.get key b) f :=
  rewrite Map.Raw.getToList key a, Map.Raw.getToList key b then
    calc Map.Raw.get key (Map.Raw.unionWith f a b)
      _ = Map.Tree.lookupList key (Map.Raw.toList (Map.Raw.unionWith f a b)) :=
        Map.Raw.getToList key (Map.Raw.unionWith f a b)
      _ = Map.Tree.lookupList key (Map.Spec.unionWith f (Map.Raw.toList a) (Map.Raw.toList b)) :=
        Eq.cong (Map.Tree.lookupList key) (Map.Raw.toListUnionWith f a b)
      _ = Map.Spec.mergeAt
          (key2 x y => Some (f x y))
          (key2 x => Some x)
          (key2 y => Some y)
          key
          (Map.Tree.lookupList key (Map.Raw.toList a))
          (Map.Tree.lookupList key (Map.Raw.toList b)) :=
        Map.Spec.lookupMerge
          (key2 x y => Some (f x y))
          (key2 x => Some x)
          (key2 y => Some y)
          key
          None
          (Map.Raw.toList a)
          (Map.Raw.toList b)
          (Map.Raw.toListSorted a)
          (Map.Raw.toListSorted b)
      _ = Option.merge (Map.Tree.lookupList key (Map.Raw.toList a)) (Map.Tree.lookupList key (Map.Raw.toList b)) f :=
        Map.Spec.mergeAtUnionWith f key
          (Map.Tree.lookupList key (Map.Raw.toList a))
          (Map.Tree.lookupList key (Map.Raw.toList b))

theorem Map.Raw.getIntersectWith ∀ [auto ord: Ord k] (a: Map.Raw k v) (key: k) (b: Map.Raw k w) (f: v → w → x):
    Map.Raw.get key (Map.Raw.intersectWith f a b)
      = Option.flatMap (Map.Raw.get key a) (value => Option.map (Map.Raw.get key b) (f value)) :=
  rewrite Map.Raw.getToList key a, Map.Raw.getToList key b then
    calc Map.Raw.get key (Map.Raw.intersectWith f a b)
      _ = Map.Tree.lookupList key (Map.Raw.toList (Map.Raw.intersectWith f a b)) :=
        Map.Raw.getToList key (Map.Raw.intersectWith f a b)
      _ = Map.Tree.lookupList key (Map.Spec.intersectWith f (Map.Raw.toList a) (Map.Raw.toList b)) :=
        Eq.cong (Map.Tree.lookupList key) (Map.Raw.toListIntersectWith f a b)
      _ = Map.Spec.mergeAt
          (key2 x y => Some (f x y))
          (key2 x => None)
          (key2 y => None)
          key
          (Map.Tree.lookupList key (Map.Raw.toList a))
          (Map.Tree.lookupList key (Map.Raw.toList b)) :=
        Map.Spec.lookupMerge
          (key2 x y => Some (f x y))
          (key2 x => None)
          (key2 y => None)
          key
          None
          (Map.Raw.toList a)
          (Map.Raw.toList b)
          (Map.Raw.toListSorted a)
          (Map.Raw.toListSorted b)
      _ = Option.flatMap (Map.Tree.lookupList key (Map.Raw.toList a)) (value =>
          Option.map (Map.Tree.lookupList key (Map.Raw.toList b)) (f value)) :=
        Map.Spec.mergeAtIntersectWith f key
          (Map.Tree.lookupList key (Map.Raw.toList a))
          (Map.Tree.lookupList key (Map.Raw.toList b))

theorem Map.Raw.getDifference ∀ [auto ord: Ord k] (a: Map.Raw k v) (key: k) (b: Map.Raw k w):
    Map.Raw.get key (Map.Raw.difference a b) = Option.filter (Map.Raw.get key a) (value => ¬(Map.Raw.contains key b)) :=
  rewrite Map.Raw.containsIsSome key b, Map.Raw.getToList key a, Map.Raw.getToList key b then
    calc Map.Raw.get key (Map.Raw.difference a b)
      _ = Map.Tree.lookupList key (Map.Raw.toList (Map.Raw.difference a b)) :=
        Map.Raw.getToList key (Map.Raw.difference a b)
      _ = Map.Tree.lookupList key (Map.Spec.difference (Map.Raw.toList a) (Map.Raw.toList b)) :=
        Eq.cong (Map.Tree.lookupList key) (Map.Raw.toListDifference a b)
      _ = Map.Spec.mergeAt
          (key2 x y => None)
          (key2 x => Some x)
          (key2 y => None)
          key
          (Map.Tree.lookupList key (Map.Raw.toList a))
          (Map.Tree.lookupList key (Map.Raw.toList b)) :=
        Map.Spec.lookupMerge
          (key2 x y => None)
          (key2 x => Some x)
          (key2 y => None)
          key
          None
          (Map.Raw.toList a)
          (Map.Raw.toList b)
          (Map.Raw.toListSorted a)
          (Map.Raw.toListSorted b)
      _ = Option.filter (Map.Tree.lookupList key (Map.Raw.toList a)) (value =>
          ¬(Option.isSome (Map.Tree.lookupList key (Map.Raw.toList b)))) :=
        Map.Spec.mergeAtDifference key
          (Map.Tree.lookupList key (Map.Raw.toList a))
          (Map.Tree.lookupList key (Map.Raw.toList b))

theorem Map.Raw.getMapMaybe ∀ [auto ord: Ord k] (m: Map.Raw k v) (key: k) (f: k → v → Option w):
    Map.Raw.get key (Map.Raw.mapMaybe f m) = Option.flatMap (Map.Raw.get key m) (f key) :=
  calc Map.Raw.get key (Map.Raw.mapMaybe f m)
    _ = Map.Tree.lookupList key (Map.Raw.mapMaybe f m).toList := Map.Raw.getToList key (Map.Raw.mapMaybe f m)
    _ = Map.Tree.lookupList key (Map.Spec.mapMaybe f m.toList) :=
      Eq.cong (Map.Tree.lookupList key) (Map.Raw.toListMapMaybe f m)
    _ = (Map.Tree.lookupList key m.toList).flatMap (f key) :=
      Map.Spec.lookupMapMaybe f key None (Map.Raw.toList m) (Map.Raw.toListSorted m)
    _ = (Map.Raw.get key m).flatMap (f key) := Eq.cong (.flatMap (f key)) (Map.Raw.getToList key m).flipped

-- Equivalent raw maps: the same entries, whatever their trees' shapes

--| Two raw maps have the same entries in key order, whatever their trees' shapes.
def Map.Raw.Equiv (m n: Map.Raw k v [ord := o]): Prop := Map.Raw.toList m = Map.Raw.toList n

theorem Map.Raw.equivRefl ∀ (m: Map.Raw k v [ord := o]): Map.Raw.Equiv m m := byComputing

theorem Map.Raw.equivSym ∀ (m n: Map.Raw k v [ord := o]) (h: Map.Raw.Equiv m n): Map.Raw.Equiv n m := h.flipped

theorem Map.Raw.equivTrans ∀ (m n p: Map.Raw k v [ord := o])
    (h1: Map.Raw.Equiv m n)
    (h2: Map.Raw.Equiv n p):
    Map.Raw.Equiv m p :=
  Eq.trans h1 h2

--| Raw maps with the same `get` for every key have the same entries; with
--| [`Map.Raw.getRespects`], `Map.Raw.Equiv` is exactly "the same `get` everywhere".
theorem Map.Raw.equivOfGet ∀ [auto ord: Ord k] (m n: Map.Raw k v)
    (h: ∀ (key: k) => Map.Raw.get key m = Map.Raw.get key n):
    Map.Raw.Equiv m n :=
  Map.Spec.extLookup None
    (Map.Raw.toList m)
    (Map.Raw.toList n)
    (Map.Raw.toListSorted m)
    (Map.Raw.toListSorted n)
    (key =>
      calc Map.Tree.lookupList key (Map.Raw.toList m)
        _ = Map.Raw.get key m := (Map.Raw.getToList key m).flipped
        _ = Map.Raw.get key n := h key
        _ = Map.Tree.lookupList key (Map.Raw.toList n) := Map.Raw.getToList key n)

-- Each operation respects `Map.Raw.Equiv`: equivalent maps give equal results,
-- or equivalent maps.

theorem Map.Raw.getRespects ∀ [auto ord: Ord k] (key: k) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.get key m = Map.Raw.get key n :=
  calc Map.Raw.get key m
    _ = Map.Tree.lookupList key (Map.Raw.toList m) := Map.Raw.getToList key m
    _ = Map.Tree.lookupList key (Map.Raw.toList n) := Eq.cong (Map.Tree.lookupList key) h
    _ = Map.Raw.get key n := (Map.Raw.getToList key n).flipped

theorem Map.Raw.getOrRespects ∀ [auto ord: Ord k] (key: k) (d: v) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.getOr m key d = Map.Raw.getOr n key d :=
  Eq.cong (.getOrElse d) (Map.Raw.getRespects key m n h)

theorem Map.Raw.containsRespects ∀ [auto ord: Ord k] (key: k) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.contains key m = Map.Raw.contains key n :=
  rewrite Map.Raw.getRespects key m n h

theorem Map.Raw.sizeRespects ∀ (m n: Map.Raw k v [ord := o]) (h: Map.Raw.Equiv m n): Map.Raw.size m = Map.Raw.size n :=
  calc Map.Raw.size m
    _ = List.length (Map.Raw.toList m) := Map.Raw.sizeToList m
    _ = List.length (Map.Raw.toList n) := Eq.cong List.length h
    _ = Map.Raw.size n := (Map.Raw.sizeToList n).flipped

theorem Map.Raw.isEmptyRespects ∀ (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.Equiv m n):
    Map.Raw.isEmpty m = Map.Raw.isEmpty n :=
  Eq.cong (s => Nat.equal s 0) (Map.Raw.sizeRespects m n h)

theorem Map.Raw.keysRespects ∀ (m n: Map.Raw k v [ord := o]) (h: Map.Raw.Equiv m n): Map.Raw.keys m = Map.Raw.keys n :=
  Eq.cong (.map Pair.fst) h

theorem Map.Raw.valuesRespects ∀ (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.Equiv m n):
    Map.Raw.values m = Map.Raw.values n :=
  Eq.cong (.map Pair.snd) h

theorem Map.Raw.foldLeftRespects ∀ (f: b → k → v → b) (z: b) (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.Equiv m n):
    Map.Raw.foldLeft f z m = Map.Raw.foldLeft f z n :=
  calc Map.Raw.foldLeft f z m
    _ = Map.Spec.foldLeft f z m.toList := Map.Raw.foldLeftToList f z m
    _ = Map.Spec.foldLeft f z n.toList := Eq.cong (Map.Spec.foldLeft f z) h
    _ = Map.Raw.foldLeft f z n := (Map.Raw.foldLeftToList f z n).flipped

theorem Map.Raw.insertWithRespects ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.Equiv (Map.Raw.insertWith f key value m) (Map.Raw.insertWith f key value n) :=
  calc (Map.Raw.insertWith f key value m).toList
    _ = Map.Spec.insertWith f key value m.toList := Map.Raw.toListInsertWith f key value m
    _ = Map.Spec.insertWith f key value n.toList := Eq.cong (Map.Spec.insertWith f key value) h
    _ = (Map.Raw.insertWith f key value n).toList := Eq.flipped (Map.Raw.toListInsertWith f key value n)

theorem Map.Raw.insertRespects ∀ [auto ord: Ord k] (key: k) (value: v) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.Equiv (Map.Raw.insert key value m) (Map.Raw.insert key value n) :=
  Map.Raw.insertWithRespects (new old => new) key value m n h

--| What `insertNewFrom` giving a map says: the key was absent, and the map has the entries `insert` would give.
theorem Map.Raw.insertNewFromSome ∀ [auto ord: Ord k] (key: k) (value: v)
    (m: Map.Raw k v) (walked: Option (Map.Tree k v))
    (found: Map.Tree.insertNew key value m.tree = walked) (r: Map.Raw k v)
    (built: Map.Raw.insertNewFrom key value m walked found = Some r):
    Map.Raw.get key m = None ∧ Map.Raw.Equiv r (Map.Raw.insert key value m) :=
  match walked, found with
    | Some t, found =>
      let same := Map.Tree.insertNewSome key value m.tree t found
      let treeEq: t = r.tree := Eq.cong (.tree) (Option.someInjective built)
      let eq := Map.Tree.insertNewEq key value m.tree
      let absent: Map.Tree.get key m.tree = None := match g: Map.Tree.get key m.tree with
        | None => byComputing
        | Some _ => (Option.noneNotSome t (rewrite found at eq then eq.flipped)).impossible
      Both absent (Eq.cong (tree => Map.Tree.toListOnto tree []) (treeEq.flipped.trans same))

--| `insertNewFrom` giving `None` says the key is there.
theorem Map.Raw.insertNewFromNone ∀ [auto ord: Ord k] (key: k) (value: v)
    (m: Map.Raw k v) (walked: Option (Map.Tree k v))
    (found: Map.Tree.insertNew key value m.tree = walked)
    (built: Map.Raw.insertNewFrom key value m walked found = None):
    (Map.Raw.get key m).isSome = True :=
  match walked, found with | None, found => Map.Tree.insertNewNone key value m.tree found

--| What `Raw.insertNew` giving a map says: the key was absent, and the map has the entries `insert` would give.
theorem Map.Raw.insertNewSome ∀ [auto ord: Ord k] (key: k) (value: v) (m r: Map.Raw k v)
    (built: Map.Raw.insertNew key value m = Some r):
    Map.Raw.get key m = None ∧ Map.Raw.Equiv r (Map.Raw.insert key value m) :=
  Map.Raw.insertNewFromSome key value m (Map.Tree.insertNew key value m.tree) byComputing r built

--| `Raw.insertNew` giving `None` says the key is there.
theorem Map.Raw.insertNewNone ∀ [auto ord: Ord k] (key: k) (value: v) (m: Map.Raw k v)
    (built: Map.Raw.insertNew key value m = None):
    (Map.Raw.get key m).isSome = True :=
  Map.Raw.insertNewFromNone key value m (Map.Tree.insertNew key value m.tree) byComputing built

theorem Map.Raw.removeRespects ∀ [auto ord: Ord k] (key: k) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.Equiv (Map.Raw.remove key m) (Map.Raw.remove key n) :=
  calc (Map.Raw.remove key m).toList
    _ = Map.Spec.remove key m.toList := Map.Raw.toListRemove key m
    _ = Map.Spec.remove key n.toList := Eq.cong (Map.Spec.remove key) h
    _ = (Map.Raw.remove key n).toList := (Map.Raw.toListRemove key n).flipped

theorem Map.Raw.alterRespects ∀ [auto ord: Ord k] (f: Option v → Option v) (key: k) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.Equiv (Map.Raw.alter f key m) (Map.Raw.alter f key n) :=
  calc (Map.Raw.alter f key m).toList
    _ = Map.Spec.alter f key m.toList := Map.Raw.toListAlter f key m
    _ = Map.Spec.alter f key n.toList := Eq.cong (Map.Spec.alter f key) h
    _ = (Map.Raw.alter f key n).toList := (Map.Raw.toListAlter f key n).flipped

theorem Map.Raw.adjustRespects ∀ [auto ord: Ord k] (f: v → v) (key: k) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.Equiv (Map.Raw.adjust f key m) (Map.Raw.adjust f key n) :=
  calc (Map.Raw.adjust f key m).toList
    _ = Map.Spec.adjust f key m.toList := Map.Raw.toListAdjust f key m
    _ = Map.Spec.adjust f key n.toList := Eq.cong (Map.Spec.adjust f key) h
    _ = (Map.Raw.adjust f key n).toList := (Map.Raw.toListAdjust f key n).flipped

theorem Map.Raw.mapRespects ∀ (f: v → w) (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.Equiv m n):
    Map.Raw.Equiv (Map.Raw.map f m) (Map.Raw.map f n) :=
  calc Map.Raw.toList (Map.Raw.map f m)
    _ = Map.Spec.mapValues f (Map.Raw.toList m) := Map.Raw.toListMap f m
    _ = Map.Spec.mapValues f (Map.Raw.toList n) := Eq.cong (Map.Spec.mapValues f) h
    _ = Map.Raw.toList (Map.Raw.map f n) := (Map.Raw.toListMap f n).flipped

theorem Map.Raw.filterRespects ∀ [auto ord: Ord k] (p: k → v → Bool) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.Equiv (Map.Raw.filter p m) (Map.Raw.filter p n) :=
  calc Map.Raw.toList (Map.Raw.filter p m)
    _ = Map.Spec.filter p (Map.Raw.toList m) := Map.Raw.toListFilter p m
    _ = Map.Spec.filter p (Map.Raw.toList n) := Eq.cong (Map.Spec.filter p) h
    _ = Map.Raw.toList (Map.Raw.filter p n) := (Map.Raw.toListFilter p n).flipped

theorem Map.Raw.unionRespects ∀ [auto ord: Ord k] (a a2 b b2: Map.Raw k v)
    (ha: Map.Raw.Equiv a a2)
    (hb: Map.Raw.Equiv b b2):
    Map.Raw.Equiv (Map.Raw.union a b) (Map.Raw.union a2 b2) :=
  calc (a.union b).toList
    _ = Map.Spec.union a.toList b.toList := Map.Raw.toListUnion a b
    _ = Map.Spec.union a2.toList b.toList := Eq.cong (l => Map.Spec.union l (Map.Raw.toList b)) ha
    _ = Map.Spec.union a2.toList b2.toList := Eq.cong (l => Map.Spec.union (Map.Raw.toList a2) l) hb
    _ = (a2.union b2).toList := (Map.Raw.toListUnion a2 b2).flipped

theorem Map.Raw.unionWithRespects ∀ [auto ord: Ord k] (f: v → v → v) (a a2 b b2: Map.Raw k v)
    (ha: Map.Raw.Equiv a a2)
    (hb: Map.Raw.Equiv b b2):
    Map.Raw.Equiv (Map.Raw.unionWith f a b) (Map.Raw.unionWith f a2 b2) :=
  calc (Map.Raw.unionWith f a b).toList
    _ = Map.Spec.unionWith f a.toList b.toList := Map.Raw.toListUnionWith f a b
    _ = Map.Spec.unionWith f a2.toList b.toList := Eq.cong (l => Map.Spec.unionWith f l (Map.Raw.toList b)) ha
    _ = Map.Spec.unionWith f a2.toList b2.toList := Eq.cong (l => Map.Spec.unionWith f (Map.Raw.toList a2) l) hb
    _ = (Map.Raw.unionWith f a2 b2).toList := (Map.Raw.toListUnionWith f a2 b2).flipped

theorem Map.Raw.intersectWithRespects ∀ [auto ord: Ord k] (f: v → w → x) (a a2: Map.Raw k v) (b b2: Map.Raw k w)
    (ha: Map.Raw.Equiv a a2)
    (hb: Map.Raw.Equiv b b2):
    Map.Raw.Equiv (Map.Raw.intersectWith f a b) (Map.Raw.intersectWith f a2 b2) :=
  calc (Map.Raw.intersectWith f a b).toList
    _ = Map.Spec.intersectWith f a.toList b.toList := Map.Raw.toListIntersectWith f a b
    _ = Map.Spec.intersectWith f a2.toList b.toList := Eq.cong (l => Map.Spec.intersectWith f l (Map.Raw.toList b)) ha
    _ = Map.Spec.intersectWith f a2.toList b2.toList := Eq.cong (l => Map.Spec.intersectWith f (Map.Raw.toList a2) l) hb
    _ = (Map.Raw.intersectWith f a2 b2).toList := Eq.flipped (Map.Raw.toListIntersectWith f a2 b2)

theorem Map.Raw.differenceRespects ∀ [auto ord: Ord k] (a a2: Map.Raw k v) (b b2: Map.Raw k w)
    (ha: Map.Raw.Equiv a a2)
    (hb: Map.Raw.Equiv b b2):
    Map.Raw.Equiv (Map.Raw.difference a b) (Map.Raw.difference a2 b2) :=
  calc (a.difference b).toList
    _ = Map.Spec.difference a.toList b.toList := Map.Raw.toListDifference a b
    _ = Map.Spec.difference a2.toList b.toList := Eq.cong (l => Map.Spec.difference l (Map.Raw.toList b)) ha
    _ = Map.Spec.difference a2.toList b2.toList := Eq.cong (l => Map.Spec.difference (Map.Raw.toList a2) l) hb
    _ = (a2.difference b2).toList := (Map.Raw.toListDifference a2 b2).flipped

theorem Map.Raw.mapMaybeRespects ∀ [auto ord: Ord k] (f: k → v → Option w) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.Equiv (Map.Raw.mapMaybe f m) (Map.Raw.mapMaybe f n) :=
  calc (Map.Raw.mapMaybe f m).toList
    _ = Map.Spec.mapMaybe f m.toList := Map.Raw.toListMapMaybe f m
    _ = Map.Spec.mapMaybe f n.toList := Eq.cong (Map.Spec.mapMaybe f) h
    _ = (Map.Raw.mapMaybe f n).toList := (Map.Raw.toListMapMaybe f n).flipped

theorem Map.Raw.minRespects ∀ (m n: Map.Raw k v [ord := o]) (h: Map.Raw.Equiv m n): Map.Raw.min m = Map.Raw.min n :=
  calc Map.Raw.min m
    _ = List.head (Map.Raw.toList m) := Map.Raw.minToList m
    _ = List.head (Map.Raw.toList n) := Eq.cong List.head h
    _ = Map.Raw.min n := (Map.Raw.minToList n).flipped

theorem Map.Raw.maxRespects ∀ (m n: Map.Raw k v [ord := o]) (h: Map.Raw.Equiv m n): Map.Raw.max m = Map.Raw.max n :=
  calc Map.Raw.max m
    _ = List.last (Map.Raw.toList m) := Map.Raw.maxToList m
    _ = List.last (Map.Raw.toList n) := Eq.cong List.last h
    _ = Map.Raw.max n := (Map.Raw.maxToList n).flipped

theorem Map.Raw.belowRespects ∀ [auto ord: Ord k] (key: k) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.below key m = Map.Raw.below key n :=
  calc Map.Raw.below key m
    _ = (m.toList.filter (e => Map.Spec.isLess e.fst key)).last := Map.Raw.belowToList m key
    _ = (n.toList.filter (e => Map.Spec.isLess e.fst key)).last :=
      Eq.cong (xs => List.last (List.filter xs (e => Map.Spec.isLess e.fst key))) h
    _ = Map.Raw.below key n := (Map.Raw.belowToList n key).flipped

theorem Map.Raw.aboveRespects ∀ [auto ord: Ord k] (key: k) (m n: Map.Raw k v)
    (h: Map.Raw.Equiv m n):
    Map.Raw.above key m = Map.Raw.above key n :=
  calc Map.Raw.above key m
    _ = (m.toList.find (e => Map.Spec.isLess key e.fst)) := Map.Raw.aboveToList m key
    _ = (n.toList.find (e => Map.Spec.isLess key e.fst)) :=
      Eq.cong (xs => List.find xs (e => Map.Spec.isLess key e.fst)) h
    _ = Map.Raw.above key n := (Map.Raw.aboveToList n key).flipped

theorem Map.Raw.mapWithKeyRespects ∀ (f: k → v → w) (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.Equiv m n):
    Map.Raw.Equiv (Map.Raw.mapWithKey f m) (Map.Raw.mapWithKey f n) :=
  calc (Map.Raw.mapWithKey f m).toList
    _ = Map.Spec.mapWithKey f m.toList := Map.Raw.toListMapWithKey f m
    _ = Map.Spec.mapWithKey f n.toList := Eq.cong (Map.Spec.mapWithKey f) h
    _ = (Map.Raw.mapWithKey f n).toList := (Map.Raw.toListMapWithKey f n).flipped

--| Folds whose steps agree give the same result; so `filter` with
--| predicates that agree keeps the same entries.
theorem Map.Spec.foldLeftCong ∀ (f1 f2: b → k → v → b) (z: b) (xs: List (k, v))
    (h: ∀ (acc: b) (key: k) (value: v) => f1 acc key value = f2 acc key value):
    Map.Spec.foldLeft f1 z xs = Map.Spec.foldLeft f2 z xs :=
  match xs with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      Eq.trans
        (Map.Spec.foldLeftCong f1 f2 (f1 z kk vv) rest h)
        (Eq.cong (y => Map.Spec.foldLeft f2 y rest) (h z kk vv))

theorem Map.Raw.filterCongEquiv ∀ [auto ord: Ord k] (p q: k → v → Bool)
    (same: ∀ (key: k) (value: v) => p key value = q key value) (m: Map.Raw k v):
    Map.Raw.Equiv (Map.Raw.filter p m) (Map.Raw.filter q m) :=
  calc (Map.Raw.filter p m).toList
    _ = Map.Spec.filter p m.toList := Map.Raw.toListFilter p m
    _ = Map.Spec.foldLeft (l key value => if q key value then Map.Spec.insert key value l else l) [] m.toList :=
      Map.Spec.foldLeftCong
        ((l: List (k, v)) (key: k) (value: v) => if p key value then Map.Spec.insert key value l else l)
        ((l: List (k, v)) (key: k) (value: v) => if q key value then Map.Spec.insert key value l else l)
        []
        (Map.Raw.toList m)
        (l key value => rewrite same key value)
    _ = (Map.Raw.filter q m).toList := (Map.Raw.toListFilter q m).flipped

--| Deciding `Map.Raw.Equiv` by comparing the entry lists. It needs `DecEq` for
--| the values (the keys have one in their `Ord`): a test that said "same"
--| exactly when the entries are equal would decide equality of any two values,
--| through one-entry maps.
def Map.Raw.same [auto dv: DecEq v] (m n: Map.Raw k v [ord := o]): Bool := Map.Raw.toList m == Map.Raw.toList n

theorem Map.Raw.sameSound ∀ [auto dv: DecEq v] (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.same m n = True):
    Map.Raw.Equiv m n :=
  h.read

theorem Map.Raw.sameComplete ∀ [auto dv: DecEq v] (m n: Map.Raw k v [ord := o])
    (h: Map.Raw.Equiv m n):
    Map.Raw.same m n = True :=
  (DecEq.decide (Map.Raw.toList m) (Map.Raw.toList n)).complete h

theorem Map.Raw.sameIff ∀ [auto dv: DecEq v] (m n: Map.Raw k v [ord := o]):
    (Map.Raw.same m n = True) ↔ (Map.Raw.Equiv m n) :=
  { forward = Map.Raw.sameSound m n, backward = Map.Raw.sameComplete m n }

--| A small sorted entry list for the tests below.
def Map.Spec.example: List (Nat, Text) := [(1, "a"), (3, "c")]

test "map spec: insert" :=
  Map.Spec.insert 2 "b" Map.Spec.example == [(1, "a"), (2, "b"), (3, "c")]
    ∧ Map.Spec.insert 3 "C" Map.Spec.example == [(1, "a"), (3, "C")]
    ∧ Map.Spec.insert 4 "d" Map.Spec.example == [(1, "a"), (3, "c"), (4, "d")]
test "map spec: remove" :=
  Map.Spec.remove 1 Map.Spec.example == [(3, "c")] ∧ Map.Spec.remove 2 Map.Spec.example == Map.Spec.example
test "map spec: fromList, later wins" := Map.Spec.fromList [(2, "x"), (1, "a"), (2, "b")] == [(1, "a"), (2, "b")]
test "raw map: same in any order" :=
  Map.Raw.same
    (Map.Raw.fromList [(1, "a"), (2, "b"), (3, "c")]: Map.Raw Nat Text)
    (Map.Raw.fromList [(3, "c"), (1, "a"), (2, "b")])
test "raw map: same sees a changed value" :=
  ¬(Map.Raw.same (Map.Raw.fromList [(1, "a"), (2, "b")]: Map.Raw Nat Text) (Map.Raw.fromList [(1, "a"), (2, "B")]))

--| A raw map of nine entries for the tests below: 1 to 9, each to ten times itself.
def Map.Raw.example9: Map.Raw Nat Nat :=
  Map.Raw.fromList [(1, 10), (2, 20), (3, 30), (4, 40), (5, 50), (6, 60), (7, 70), (8, 80), (9, 90)]

test "raw map: filter" := Map.Raw.keys (Map.Raw.filter (key t => Nat.leq 2 key) Map.Raw.example) == [2, 3]
test "raw map: filter keeps none, or all" :=
  Map.Raw.isEmpty (Map.Raw.filter (key t => False) Map.Raw.example)
    ∧ Map.Raw.toList (Map.Raw.filter (key t => True) Map.Raw.example) == Map.Raw.toList Map.Raw.example
test "raw map: union" :=
  Map.Raw.toList (Map.Raw.union (Map.Raw.singleton 1 "x") Map.Raw.example) == [(1, "x"), (2, "b"), (3, "c")]
test "raw map: mapMaybe" :=
  Map.Raw.toList (Map.Raw.mapMaybe (key value => if Nat.leq 2 key then Some (key * 2) else None) Map.Raw.example)
    == [(2, 4), (3, 6)]
--| Each way of combining: inserting or removing a much smaller map's entries,
--| whichever side it is, and merging the entry lists.
test "raw map: unionWith, small first map, small second map and merged" :=
  Map.Raw.toList (Map.Raw.unionWith Nat.sub (Map.Raw.singleton 3 100) Map.Raw.example9)
    == [(1, 10), (2, 20), (3, 70), (4, 40), (5, 50), (6, 60), (7, 70), (8, 80), (9, 90)]
    ∧ Map.Raw.toList (Map.Raw.unionWith Nat.sub Map.Raw.example9 (Map.Raw.singleton 3 1))
      == [(1, 10), (2, 20), (3, 29), (4, 40), (5, 50), (6, 60), (7, 70), (8, 80), (9, 90)]
    ∧ Map.Raw.toList (Map.Raw.unionWith Nat.sub Map.Raw.example9 (Map.Raw.fromList [(3, 1), (12, 5)]))
      == [(1, 10), (2, 20), (3, 29), (4, 40), (5, 50), (6, 60), (7, 70), (8, 80), (9, 90), (12, 5)]
test "raw map: intersectWith, small first map and merged" :=
  Map.Raw.toList
    (Map.Raw.intersectWith Nat.sub (Map.Raw.fromList [(3, 100), (12, 1)]: Map.Raw Nat Nat) Map.Raw.example9)
    == [(3, 70)]
    ∧ Map.Raw.toList (Map.Raw.intersectWith Nat.sub Map.Raw.example9 (Map.Raw.fromList [(3, 1), (12, 1)])) == [(3, 29)]
test "raw map: difference, small first map, small second map and merged" :=
  Map.Raw.keys (Map.Raw.difference (Map.Raw.fromList [(3, 100), (12, 1)]: Map.Raw Nat Nat) Map.Raw.example9) == [12]
    ∧ Map.Raw.keys (Map.Raw.difference Map.Raw.example9 (Map.Raw.fromList [(3, 1), (12, 1)]))
      == [1, 2, 4, 5, 6, 7, 8, 9]
    ∧ Map.Raw.keys (Map.Raw.difference Map.Raw.example9 (Map.Raw.singleton 3 1)) == [1, 2, 4, 5, 6, 7, 8, 9]
    ∧ Map.Raw.keys (Map.Raw.difference Map.Raw.example9 (Map.Raw.singleton 12 1)) == [1, 2, 3, 4, 5, 6, 7, 8, 9]
test "raw map: fromListFast, ascending or not" :=
  Map.Spec.isAscending None [(1, "a"), (2, "b"), (5, "e")]
    ∧ ¬(Map.Spec.isAscending None [(1, "a"), (1, "b")])
    ∧ ¬(Map.Spec.isAscending None [(2, "b"), (1, "a")])
    ∧ Map.Raw.toList (Map.Raw.fromListFast [(1, "a"), (2, "b"), (5, "e")]) == [(1, "a"), (2, "b"), (5, "e")]
    ∧ Map.Raw.toList (Map.Raw.fromListFast [(1, "a"), (1, "b"), (0, "z")]) == [(0, "z"), (1, "b")]
    ∧ Map.Raw.isEmpty (Map.Raw.fromListFast ([]: List (Nat, Text)))
test "raw map: fromSorted builds every size" := List.all [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] (n =>
  Map.Raw.keys (Map.Raw.filter (key t => Nat.leq key n) Map.Raw.example9)
    == List.filter [1, 2, 3, 4, 5, 6, 7, 8, 9] (key => Nat.leq key n))
