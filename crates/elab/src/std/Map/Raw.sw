--| `Map.Raw k v`: the representation of a `Map` (std/Map/Map.sw), a
--| weight-balanced binary search tree (Adams's trees, as in Haskell's
--| `Data.Map`) with the ordering of the keys in the type. The tree carries
--| proofs that its keys are in order (`Map.Tree.Ordered`), that its stored
--| sizes are right (`Map.Tree.Sized`) and that it is weight-balanced
--| (`Map.Tree.Balanced`), erased at run time. Two raw maps with
--| the same entries can be different trees; `Map` is the quotient that
--| identifies them. What each operation does to the entries, `Map.Raw.Equiv`,
--| and the lemmas that each operation respects it are in std/Map/Spec.sw.
--| Insertion, lookup and removal take O(log n) comparisons, since a balanced
--| tree is O(log n) deep (`Map.Tree.heightLog`); `size` is O(1).
-- (docs/proposals/interfaces.md §7.5, D169)
-- (docs/proposals/map-equality.md §8)
-- docs/proposals/map-set.md.

import Std (Eq)
import Map.Tree (Tip, Bin)
import Map.Tree.Shape (Keep, SingleL, DoubleL, SingleR, DoubleR)

--| A balanced binary search tree of keys and values, the representation of a
--| `Map`: each node stores the number of keys under it.
type Map.Tree (k: Type) (v: Type): Type =
  | Tip
  | Bin (size: Nat) (left: Map.Tree k v) (key: k) (value: v) (right: Map.Tree k v)

--| The number of keys in the tree, as stored at its root.
def Map.Tree.size: (tree: Map.Tree k v) → Nat
  | Tip => 0
  | Bin s _ _ _ _ => s

--| A node, with its size worked out.
def Map.Tree.bin (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v): Map.Tree k v :=
  Bin (Succ (Map.Tree.size l + Map.Tree.size r)) l key value r

--| A rotation that rebalances a node, or `Keep` for none. `Map.Tree.shape`
--| picks one from the sizes alone, and `Map.Tree.rebuild` performs it; a
--| rotation that doesn't fit the tree's shape just makes a node.
-- So rebuilding keeps the keys in order whatever the sizes say, and the
-- proofs below never look at them.
type Map.Tree.Shape: Type = | Keep | SingleL | DoubleL | SingleR | DoubleR

--| A node rotated once to the left: the right child's left subtree moves under the new left node.
def Map.Tree.singleL (l: Map.Tree k v) (key: k) (value: v): (r: Map.Tree k v) → Map.Tree k v
  | Bin _ rl rk rv rr => Map.Tree.bin (Map.Tree.bin l key value rl) rk rv rr
  | Tip => Map.Tree.bin l key value Tip

--| A node rotated twice to the left: the right child's left child becomes the root.
def Map.Tree.doubleL (l: Map.Tree k v) (key: k) (value: v): (r: Map.Tree k v) → Map.Tree k v
  | Bin _ (Bin _ rll rlk rlv rlr) rk rv rr =>
    Map.Tree.bin (Map.Tree.bin l key value rll) rlk rlv (Map.Tree.bin rlr rk rv rr)
  | r => Map.Tree.bin l key value r

--| A node rotated once to the right, the mirror image of `Map.Tree.singleL`.
@[noReceiver]
def Map.Tree.singleR (key: k) (value: v) (r: Map.Tree k v): (l: Map.Tree k v) → Map.Tree k v
  | Bin _ ll lk lv lr => Map.Tree.bin ll lk lv (Map.Tree.bin lr key value r)
  | Tip => Map.Tree.bin Tip key value r

--| A node rotated twice to the right, the mirror image of `Map.Tree.doubleL`.
@[noReceiver]
def Map.Tree.doubleR (key: k) (value: v) (r: Map.Tree k v): (l: Map.Tree k v) → Map.Tree k v
  | Bin _ ll lk lv (Bin _ lrl lrk lrv lrr) =>
    Map.Tree.bin (Map.Tree.bin ll lk lv lrl) lrk lrv (Map.Tree.bin lrr key value r)
  | l => Map.Tree.bin l key value r

--| A node built from its parts with the given rotation.
@[noReceiver]
def Map.Tree.rebuild: (shape: Map.Tree.Shape)
      → (l: Map.Tree k v)
      → (key: k)
      → (value: v)
      → (r: Map.Tree k v)
      → Map.Tree k v
  | Keep, l, key, value, r => Map.Tree.bin l key value r
  | SingleL, l, key, value, r => Map.Tree.singleL l key value r
  | DoubleL, l, key, value, r => Map.Tree.doubleL l key value r
  | SingleR, l, key, value, r => Map.Tree.singleR key value r l
  | DoubleR, l, key, value, r => Map.Tree.doubleR key value r l

--| The left rotation for a right-heavy node: single or double, by the sizes of the right child's children.
def Map.Tree.shapeL: (tree: Map.Tree k v) → Map.Tree.Shape
  | Bin _ rl _ _ rr => if Nat.leq (Succ (Map.Tree.size rl)) (Map.Tree.size rr * 2) then SingleL else DoubleL
  | Tip => Keep

--| The right rotation for a left-heavy node: single or double, by the sizes of the left child's children.
def Map.Tree.shapeR: (tree: Map.Tree k v) → Map.Tree.Shape
  | Bin _ ll _ _ lr => if Nat.leq (Succ (Map.Tree.size lr)) (Map.Tree.size ll * 2) then SingleR else DoubleR
  | Tip => Keep

--| A rotation when one side has more than three times the other's keys
--| (Data.Map's delta 3 and ratio 2). With one key or none in all, the
--| rotation picked doesn't fit, so it makes a plain node.
def Map.Tree.shape (l r: Map.Tree k v): Map.Tree.Shape :=
  let sizeL := Map.Tree.size l
  let sizeR := Map.Tree.size r
  if Nat.leq (Succ (sizeL * 3)) sizeR then Map.Tree.shapeL r
  else if Nat.leq (Succ (sizeR * 3)) sizeL then Map.Tree.shapeR l
  else Keep

--| A node, rebalanced: `l` and `r` were balanced, and one has changed by at
--| most one key since.
def Map.Tree.balance (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v): Map.Tree k v :=
  Map.Tree.rebuild (Map.Tree.shape l r) l key value r

-- Operations on trees

--| The tree with no entries.
--|
--| `Map.Tree` is the search tree a `Map` is made of. Unlike a `Map`, it can be a field of the type of its own
--| values, as an interpreter's closure holds its environment (`Closure (env: Map.Tree Text Value)`). Two trees
--| with the same entries can have different shapes, which `==` tells apart.
def Map.Tree.empty: Map.Tree k v := Tip

--| `value` at `key`; if `key` is there already, `f value old`.
@[noReceiver]
def Map.Tree.insertWith [auto ord: Ord k] (f: v → v → v) (key: k) (value: v): (tree: Map.Tree k v) → Map.Tree k v
  | Tip => Bin 1 Tip key value Tip
  | Bin s l kk vv r =>
    match Ord.compare key kk with
      | Less => Map.Tree.balance (Map.Tree.insertWith f key value l) kk vv r
      | Equal => Bin s l kk (f value vv) r
      | Greater => Map.Tree.balance l kk vv (Map.Tree.insertWith f key value r)

--| `value` at `key`, replacing any value there.
@[noReceiver]
def Map.Tree.insert [auto ord: Ord k] (key: k) (value: v) (tree: Map.Tree k v): Map.Tree k v :=
  Map.Tree.insertWith (new old => new) key value tree

--| `Some` of the tree with `value` at `key`, or `None` when `key` is there already, in one walk down and
--| back up: the same rebalancing as [`Map.Tree.insertWith`] on the way back, and nothing built when the key is
--| found ([`Map.Tree.insertNewEq`]).
@[noReceiver]
def Map.Tree.insertNew [auto ord: Ord k] (key: k) (value: v): (tree: Map.Tree k v) → Option (Map.Tree k v)
  | Tip => Some (Bin 1 Tip key value Tip)
  | Bin _ l kk vv r =>
    match Ord.compare key kk with
      | Less => (Map.Tree.insertNew key value l).map (l' => Map.Tree.balance l' kk vv r)
      | Equal => None
      | Greater => (Map.Tree.insertNew key value r).map (r' => Map.Tree.balance l kk vv r')

--| The value at `key` in the tree, if there is one, found by comparing down one path.
@[noReceiver]
@[tailrec]
def Map.Tree.get [auto ord: Ord k] (key: k): (tree: Map.Tree k v) → Option v
  | Tip => None
  | Bin _ l kk vv r =>
    match Ord.compare key kk with
      | Less => Map.Tree.get key l
      | Equal => Some vv
      | Greater => Map.Tree.get key r

--| The smallest key of a node whose key is `key` and whose left subtree is
--| the tree given, and its value.
@[noReceiver]
@[tailrec]
def Map.Tree.minKey (key: k): (tree: Map.Tree k v) → k
  | Tip => key
  | Bin _ l lk _ _ => Map.Tree.minKey lk l

--| The value at the smallest key of the tree, or `value` for an empty tree.
@[noReceiver]
@[tailrec]
def Map.Tree.minValue (value: v): (tree: Map.Tree k v) → v
  | Tip => value
  | Bin _ l _ lv _ => Map.Tree.minValue lv l

--| The node `l key value r` without its smallest key.
def Map.Tree.deleteMin: (l: Map.Tree k v) → (key: k) → (value: v) → (r: Map.Tree k v) → Map.Tree k v
  | Tip, _, _, r => r
  | Bin _ ll lk lv lr, key, value, r => Map.Tree.balance (Map.Tree.deleteMin ll lk lv lr) key value r

--| The node `l key value r`'s smallest entry and the node without it, in one
--| walk down the left spine (`minKey`, `minValue` and `deleteMin` together).
def Map.Tree.minView: (l: Map.Tree k v) → (key: k) → (value: v) → (r: Map.Tree k v) → ((k, v), Map.Tree k v)
  | Tip, key, value, r => ((key, value), r)
  | Bin _ ll lk lv lr, key, value, r =>
    let (smallest, rest) := Map.Tree.minView ll lk lv lr
    (smallest, Map.Tree.balance rest key value r)

--| The smallest entry and the tree without it; none for an empty tree.
def Map.Tree.popMin: (tree: Map.Tree k v) → Option ((k, v), Map.Tree k v)
  | Tip => None
  | Bin _ l key value r => Some (Map.Tree.minView l key value r)

--| Two trees, every key of the first below every key of the second, as one.
def Map.Tree.glue: (l: Map.Tree k v) → (r: Map.Tree k v) → Map.Tree k v
  | Tip, r => r
  | l, Tip => l
  | l, Bin _ rl rk rv rr =>
    Map.Tree.balance l (Map.Tree.minKey rk rl) (Map.Tree.minValue rv rl) (Map.Tree.deleteMin rl rk rv rr)

--| The tree without `key`, rebalanced.
@[noReceiver]
def Map.Tree.remove [auto ord: Ord k] (key: k): (tree: Map.Tree k v) → Map.Tree k v
  | Tip => Tip
  | Bin _ l kk vv r =>
    match Ord.compare key kk with
      | Less => Map.Tree.balance (Map.Tree.remove key l) kk vv r
      | Equal => Map.Tree.glue l r
      | Greater => Map.Tree.balance l kk vv (Map.Tree.remove key r)

--| The entries in key order, followed by `acc`.
def Map.Tree.toListOnto: (tree: Map.Tree k v) → (acc: List (k, v)) → List (k, v)
  | Tip, acc => acc
  | Bin _ l kk vv r, acc => Map.Tree.toListOnto l [(kk, vv), ..Map.Tree.toListOnto r acc]

--| Left fold over the tree's entries in key order.
@[noReceiver]
def Map.Tree.foldLeft (f: b → k → v → b): (initial: b) → (tree: Map.Tree k v) → b
  | z, Tip => z
  | z, Bin _ l kk vv r => Map.Tree.foldLeft f (f (Map.Tree.foldLeft f z l) kk vv) r

--| Whether some entry satisfies `p`, looking in key order and stopping at the first that does
--| ([`Map.Tree.anyOnto`]).
@[noReceiver]
def Map.Tree.any (p: k → v → Bool): (tree: Map.Tree k v) → Bool
  | Tip => False
  | Bin _ l kk vv r =>
    if Map.Tree.any p l then True
    else if p kk vv then True
    else Map.Tree.any p r

--| Whether every entry satisfies `p`, looking in key order and stopping at the first that doesn't
--| ([`Map.Tree.allOnto`]).
@[noReceiver]
def Map.Tree.all (p: k → v → Bool): (tree: Map.Tree k v) → Bool
  | Tip => True
  | Bin _ l kk vv r => if Map.Tree.all p l then if p kk vv then Map.Tree.all p r else False else False

--| The first entry in key order for which `p` holds, looking no further
--| ([`Map.Tree.findOnto`]).
@[noReceiver]
def Map.Tree.find (p: k → v → Bool): (tree: Map.Tree k v) → Option (k, v)
  | Tip => None
  | Bin _ l kk vv r =>
    let inLeft := Map.Tree.find p l
    match inLeft with
      | Some _ => inLeft
      | None => if p kk vv then Some (kk, vv) else Map.Tree.find p r

--| The first `Some` that `f` gives over the entries in key order, looking no
--| further ([`Map.Tree.findMapOnto`]).
@[noReceiver]
def Map.Tree.findMap (f: k → v → Option b): (tree: Map.Tree k v) → Option b
  | Tip => None
  | Bin _ l kk vv r =>
    let inLeft := Map.Tree.findMap f l
    match inLeft with
      | Some _ => inLeft
      | None =>
        let here := f kk vv
        match here with
          | Some _ => here
          | None => Map.Tree.findMap f r

--| Every value of the tree changed by `f`, in the same shape.
@[noReceiver]
def Map.Tree.map (f: v → w): (tree: Map.Tree k v) → Map.Tree k w
  | Tip => Tip
  | Bin s l kk vv r => Bin s (Map.Tree.map f l) kk (f vv) (Map.Tree.map f r)

--| Every value of the tree changed by `f`, which also sees its key, in the same shape.
@[noReceiver]
def Map.Tree.mapWithKey (f: k → v → w): (tree: Map.Tree k v) → Map.Tree k w
  | Tip => Tip
  | Bin s l kk vv r => Bin s (Map.Tree.mapWithKey f l) kk (f kk vv) (Map.Tree.mapWithKey f r)

--| The entry with the smallest key of the tree, given the entry `(foundKey, foundValue)`
--| to answer if the tree is empty. Key and value travel as two arguments so the pair is
--| built once, at the end, not at every level.
@[noReceiver]
@[tailrec]
def Map.Tree.minFrom (foundKey: k) (foundValue: v): (tree: Map.Tree k v) → (k, v)
  | Tip => (foundKey, foundValue)
  | Bin _ l kk vv _ => Map.Tree.minFrom kk vv l

--| The entry with the smallest key of the tree, or `found` for an empty tree.
@[noReceiver]
def Map.Tree.minOr (found: Option (k, v)): (tree: Map.Tree k v) → Option (k, v)
  | Tip => found
  | Bin _ l kk vv _ => Some (Map.Tree.minFrom kk vv l)

--| The entry with the largest key of the tree, given the entry `(foundKey, foundValue)`
--| to answer if the tree is empty (see `minFrom`).
@[noReceiver]
@[tailrec]
def Map.Tree.maxFrom (foundKey: k) (foundValue: v): (tree: Map.Tree k v) → (k, v)
  | Tip => (foundKey, foundValue)
  | Bin _ _ kk vv r => Map.Tree.maxFrom kk vv r

--| The entry with the largest key of the tree, or `found` for an empty tree.
@[noReceiver]
def Map.Tree.maxOr (found: Option (k, v)): (tree: Map.Tree k v) → Option (k, v)
  | Tip => found
  | Bin _ _ kk vv r => Some (Map.Tree.maxFrom kk vv r)

--| The entry with the largest key below `key` in the tree, or `found` if there is none.
@[noReceiver]
@[tailrec]
def Map.Tree.nearestBelow [auto ord: Ord k] (key: k) (found: Option (k, v)): (tree: Map.Tree k v) → Option (k, v)
  | Tip => found
  | Bin _ l kk vv r =>
    match Ord.compare kk key with
      | Less => Map.Tree.nearestBelow key (Some (kk, vv)) r
      | _ => Map.Tree.nearestBelow key found l

--| The entry with the smallest key above `key` in the tree, or `found` if there is none.
@[noReceiver]
@[tailrec]
def Map.Tree.nearestAbove [auto ord: Ord k] (key: k) (found: Option (k, v)): (tree: Map.Tree k v) → Option (k, v)
  | Tip => found
  | Bin _ l kk vv r =>
    match Ord.compare key kk with
      | Less => Map.Tree.nearestAbove key (Some (kk, vv)) l
      | _ => Map.Tree.nearestAbove key found r

-- Keys in order

--| `x` is above the lower bound: `lo < x`, where no bound is below everything.
def Map.Tree.Above (ord: Ord k): (bound: Option k) → (x: k) → Prop
  | None, _ => Unit
  | Some lo, x => Ord.compare lo x = Less

--| `x` is below the upper bound: `x < hi`, where no bound is above everything.
def Map.Tree.Below (ord: Ord k) (x: k): (bound: Option k) → Prop
  | None => Unit
  | Some hi => Ord.compare x hi = Less

--| Every key is strictly between the bounds, and in order: a binary search tree.
@[noReceiver]
def Map.Tree.Within (ord: Ord k): (low: Option k) → (high: Option k) → (tree: Map.Tree k v) → Prop
  | _, _, Tip => Unit
  | lo, hi, Bin _ l kk _ r =>
    ((Map.Tree.Above ord lo kk) ∧ (Map.Tree.Below ord kk hi))
      ∧ ((Map.Tree.Within ord lo (Some kk) l) ∧ (Map.Tree.Within ord (Some kk) hi r))

--| The keys are in order by `ord`.
@[noReceiver]
def Map.Tree.Ordered (ord: Ord k) (t: Map.Tree k v): Prop := Map.Tree.Within ord None None t

--| Each node's stored size is the number of keys under it, so `size` counts
--| the entries. Rebalancing reads the sizes, but `get`, `toList` and the
--| rest never depend on them; `Map.size` does.
def Map.Tree.Sized: (tree: Map.Tree k v) → Prop
  | Tip => Unit
  | Bin s l _ _ r => (s = Succ (Map.Tree.size l + Map.Tree.size r)) ∧ ((Map.Tree.Sized l) ∧ (Map.Tree.Sized r))

--| Weight balance, Adams's invariant with `Data.Map`'s delta of 3: at every
--| node, neither subtree holds more than three times the other's keys, except
--| that a single key may sit beside an empty side. (`Data.Map` writes it
--| `size l + size r <= 1 || (size l <= 3 * size r && size r <= 3 * size l)`;
--| the `max` with 1 says the same.) It bounds the height by a logarithm of the
--| size (`Map.Tree.heightLog`). It reads the stored sizes, as `balance` does.
def Map.Tree.Balanced: (tree: Map.Tree k v) → Prop
  | Tip => Unit
  | Bin _ l _ _ r =>
    (Map.Tree.size l ≤ Nat.max (3 * Map.Tree.size r) 1 ∧ Map.Tree.size r ≤ Nat.max (3 * Map.Tree.size l) 1)
      ∧ (Map.Tree.Balanced l ∧ Map.Tree.Balanced r)

--| A raw map: a tree, the proof that its keys are in order, and the proof
--| that its stored sizes are right, and the proof that it is balanced (all
--| erased at run time). So every raw map's tree is O(log n) deep
--| (`Map.Raw.heightLog`). `==` on raw maps compares trees, not entries:
--| compare `Map`s.
type Map.Raw (k: Type) (v: Type) [auto ord: Ord k] = {
  tree: Map.Tree k v,
  ordered: Map.Tree.Ordered ord tree,
  sized: Map.Tree.Sized tree,
  balanced: Map.Tree.Balanced tree
}

-- Proofs: rebalancing, insertion and removal keep the keys in order.

theorem Map.Tree.aboveTrans ∀ (ord: Ord k) (lo: Option k) (a b: k)
    (h: Map.Tree.Above ord lo a)
    (e: Ord.compare a b = Less):
    Map.Tree.Above ord lo b :=
  match lo with
    | None => Trivial
    | Some x => ord.trans x a b h e

theorem Map.Tree.belowTrans ∀ (ord: Ord k) (hi: Option k) (a b: k)
    (e: Ord.compare a b = Less)
    (h: Map.Tree.Below ord b hi):
    Map.Tree.Below ord a hi :=
  match hi with
    | None => Trivial
    | Some y => ord.trans a b y e h

--| `compare y x` is `Less` when `compare x y` is `Greater`.
theorem Map.Tree.lessOfGreater ∀ (ord: Ord k) (x y: k) (e: Ord.compare x y = Greater): Ord.compare y x = Less :=
  Eq.trans (ord.flip x y) (Eq.cong Ordering.flip e)

--| `x <= y < z` gives `x < z`.
theorem Map.Tree.lessOfLeLess ∀ (ord: Ord k) (x y z: k)
    (h: Ord.compare x y ≠ Greater)
    (e: Ord.compare y z = Less):
    Ord.compare x z = Less :=
  match c: Ord.compare x y with
    | Less => ord.trans x y z c e
    | Equal => rewrite ord.equal x y c then e
    | Greater => (h byComputing).impossible

--| A tree within narrower bounds is within wider ones.
theorem Map.Tree.withinLow ∀ (ord: Ord k) (lo: Option k) (a: k) (hi: Option k) (t: Map.Tree k v)
    (h: Map.Tree.Above ord lo a)
    (w: Map.Tree.Within ord (Some a) hi t):
    Map.Tree.Within ord lo hi t :=
  match t, w with
    | Tip, w => Trivial
    | Bin _ l kk _ r, Both (Both akk bkk) (Both wl wr) =>
      Both (Both (Map.Tree.aboveTrans ord lo a kk h akk) bkk) (Both (Map.Tree.withinLow ord lo a (Some kk) l h wl) wr)

theorem Map.Tree.withinHigh ∀ (ord: Ord k) (lo: Option k) (a: k) (hi: Option k) (t: Map.Tree k v)
    (h: Map.Tree.Below ord a hi)
    (w: Map.Tree.Within ord lo (Some a) t):
    Map.Tree.Within ord lo hi t :=
  match t, w with
    | Tip, w => Trivial
    | Bin _ l kk _ r, Both (Both akk bkk) (Both wl wr) =>
      Both (Both akk (Map.Tree.belowTrans ord hi kk a bkk h)) (Both wl (Map.Tree.withinHigh ord (Some kk) a hi r h wr))

theorem Map.Tree.singleLWithin ∀ (ord: Ord k) (lo hi: Option k) (l: Map.Tree k v) (key: k) (value: v)
    (ab: Map.Tree.Above ord lo key)
    (wl: Map.Tree.Within ord lo (Some key) l) (r: Map.Tree k v)
    (be: Map.Tree.Below ord key hi)
    (wr: Map.Tree.Within ord (Some key) hi r):
    Map.Tree.Within ord lo hi (Map.Tree.singleL l key value r) :=
  match r, wr with
    | Tip, wr => Both (Both ab be) (Both wl wr)
    | Bin _ rl rk rv rr, Both (Both krk brk) (Both wrl wrr) =>
      Both (Both (Map.Tree.aboveTrans ord lo key rk ab krk) brk) (Both (Both (Both ab krk) (Both wl wrl)) wrr)

theorem Map.Tree.doubleLWithin ∀ (ord: Ord k) (lo hi: Option k) (l: Map.Tree k v) (key: k) (value: v)
    (ab: Map.Tree.Above ord lo key)
    (wl: Map.Tree.Within ord lo (Some key) l) (r: Map.Tree k v)
    (be: Map.Tree.Below ord key hi)
    (wr: Map.Tree.Within ord (Some key) hi r):
    Map.Tree.Within ord lo hi (Map.Tree.doubleL l key value r) :=
  match r, wr with
    | Tip | Bin _ Tip _ _ _, wr => Both (Both ab be) (Both wl wr)
    | Bin _ (Bin _ rll rlk rlv rlr) rk rv rr, Both
        (Both krk brk)
        (Both (Both (Both krlk rlkrk) (Both wrll wrlr)) wrr) =>
      Both
        (Both (Map.Tree.aboveTrans ord lo key rlk ab krlk) (Map.Tree.belowTrans ord hi rlk rk rlkrk brk))
        (Both (Both (Both ab krlk) (Both wl wrll)) (Both (Both rlkrk brk) (Both wrlr wrr)))

theorem Map.Tree.singleRWithin ∀ (ord: Ord k) (lo hi: Option k) (key: k) (value: v) (r: Map.Tree k v)
    (be: Map.Tree.Below ord key hi)
    (wr: Map.Tree.Within ord (Some key) hi r) (l: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (wl: Map.Tree.Within ord lo (Some key) l):
    Map.Tree.Within ord lo hi (Map.Tree.singleR key value r l) :=
  match l, wl with
    | Tip, wl => Both (Both ab be) (Both wl wr)
    | Bin _ ll lk lv lr, Both (Both alk lkk) (Both wll wlr) =>
      Both (Both alk (Map.Tree.belowTrans ord hi lk key lkk be)) (Both wll (Both (Both lkk be) (Both wlr wr)))

theorem Map.Tree.doubleRWithin ∀ (ord: Ord k) (lo hi: Option k) (key: k) (value: v) (r: Map.Tree k v)
    (be: Map.Tree.Below ord key hi)
    (wr: Map.Tree.Within ord (Some key) hi r) (l: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (wl: Map.Tree.Within ord lo (Some key) l):
    Map.Tree.Within ord lo hi (Map.Tree.doubleR key value r l) :=
  match l, wl with
    | Tip | Bin _ _ _ _ Tip, wl => Both (Both ab be) (Both wl wr)
    | Bin _ ll lk lv (Bin _ lrl lrk lrv lrr), Both
        (Both alk lkk)
        (Both wll (Both (Both lklrk lrkk) (Both wlrl wlrr))) =>
      Both
        (Both (Map.Tree.aboveTrans ord lo lk lrk alk lklrk) (Map.Tree.belowTrans ord hi lrk key lrkk be))
        (Both (Both (Both alk lklrk) (Both wll wlrl)) (Both (Both lrkk be) (Both wlrr wr)))

--| Rebuilding keeps the keys in order, whichever rotation is chosen.
theorem Map.Tree.rebuildWithin ∀ (ord: Ord k) (lo hi: Option k) (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (be: Map.Tree.Below ord key hi)
    (wl: Map.Tree.Within ord lo (Some key) l)
    (wr: Map.Tree.Within ord (Some key) hi r) (s: Map.Tree.Shape):
    Map.Tree.Within ord lo hi (Map.Tree.rebuild s l key value r) :=
  match s with
    | Keep => Both (Both ab be) (Both wl wr)
    | SingleL => Map.Tree.singleLWithin ord lo hi l key value ab wl r be wr
    | DoubleL => Map.Tree.doubleLWithin ord lo hi l key value ab wl r be wr
    | SingleR => Map.Tree.singleRWithin ord lo hi key value r be wr l ab wl
    | DoubleR => Map.Tree.doubleRWithin ord lo hi key value r be wr l ab wl

theorem Map.Tree.balanceWithin ∀ (ord: Ord k) (lo hi: Option k) (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (be: Map.Tree.Below ord key hi)
    (wl: Map.Tree.Within ord lo (Some key) l)
    (wr: Map.Tree.Within ord (Some key) hi r):
    Map.Tree.Within ord lo hi (Map.Tree.balance l key value r) :=
  Map.Tree.rebuildWithin ord lo hi l key value r ab be wl wr (Map.Tree.shape l r)

theorem Map.Tree.insertWithWithin ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v)
    (lo hi: Option k) (t: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (be: Map.Tree.Below ord key hi)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.Within ord lo hi (Map.Tree.insertWith f key value t) :=
  match t, w with
    | Tip, w => Both (Both ab be) (Both Trivial Trivial)
    | Bin s l kk vv r, Both (Both akk bkk) (Both wl wr) =>
      match e: Ord.compare key kk with
        | Less =>
          Map.Tree.balanceWithin ord lo hi
            (Map.Tree.insertWith f key value l)
            kk
            vv
            r
            akk
            bkk
            (Map.Tree.insertWithWithin f key value lo (Some kk) l ab e wl)
            wr
        | Equal => Both (Both akk bkk) (Both wl wr)
        | Greater =>
          Map.Tree.balanceWithin ord lo hi l kk vv
            (Map.Tree.insertWith f key value r)
            akk
            bkk
            wl
            (Map.Tree.insertWithWithin f key value (Some kk) hi r (Map.Tree.lessOfGreater ord key kk e) be wr)

--| The smallest key is above whatever the node's key is above, and below
--| whatever it's below.
theorem Map.Tree.minKeyAbove ∀ (ord: Ord k) (lo: Option k) (key: k) (l: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (w: Map.Tree.Within ord lo (Some key) l):
    Map.Tree.Above ord lo (Map.Tree.minKey key l) :=
  match l, w with
    | Tip, w => ab
    | Bin _ ll lk _ lr, Both (Both alk lkk) (Both wll wlr) => Map.Tree.minKeyAbove ord lo lk ll alk wll

theorem Map.Tree.minKeyBelow ∀ (ord: Ord k) (lo hi: Option k) (key: k) (l: Map.Tree k v)
    (be: Map.Tree.Below ord key hi)
    (w: Map.Tree.Within ord lo (Some key) l):
    Map.Tree.Below ord (Map.Tree.minKey key l) hi :=
  match l, w with
    | Tip, w => be
    | Bin _ ll lk _ lr, Both (Both alk lkk) (Both wll wlr) =>
      Map.Tree.minKeyBelow ord lo hi lk ll (Map.Tree.belowTrans ord hi lk key lkk be) wll

theorem Map.Tree.deleteMinWithin ∀ (ord: Ord k) (lo hi: Option k) (l: Map.Tree k v) (key: k)
    (value: v) (r: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (be: Map.Tree.Below ord key hi)
    (wl: Map.Tree.Within ord lo (Some key) l)
    (wr: Map.Tree.Within ord (Some key) hi r):
    Map.Tree.Within ord (Some (Map.Tree.minKey key l)) hi (Map.Tree.deleteMin l key value r) :=
  match l, wl with
    | Tip, wl => wr
    | Bin _ ll lk lv lr, Both (Both alk lkk) (Both wll wlr) =>
      Map.Tree.balanceWithin ord
        (Some (Map.Tree.minKey lk ll))
        hi
        (Map.Tree.deleteMin ll lk lv lr)
        key
        value
        r
        (Map.Tree.minKeyBelow ord lo (Some key) lk ll lkk wll)
        be
        (Map.Tree.deleteMinWithin ord lo (Some key) ll lk lv lr alk lkk wll wlr)
        wr

theorem Map.Tree.glueWithin ∀ (ord: Ord k) (lo hi: Option k) (key: k)
    (ab: Map.Tree.Above ord lo key)
    (be: Map.Tree.Below ord key hi) (l r: Map.Tree k v)
    (wl: Map.Tree.Within ord lo (Some key) l)
    (wr: Map.Tree.Within ord (Some key) hi r):
    Map.Tree.Within ord lo hi (Map.Tree.glue l r) :=
  match l, r, wr with
    | Tip, r, wr => Map.Tree.withinLow ord lo key hi r ab wr
    | Bin s ll lk lv lr, Tip, wr => Map.Tree.withinHigh ord lo key hi (Bin s ll lk lv lr) be wl
    | Bin s ll lk lv lr, Bin _ rl rk rv rr, Both (Both krk brk) (Both wrl wrr) =>
      Map.Tree.balanceWithin ord lo hi
        (Bin s ll lk lv lr)
        (Map.Tree.minKey rk rl)
        (Map.Tree.minValue rv rl)
        (Map.Tree.deleteMin rl rk rv rr)
        (Map.Tree.aboveTrans ord lo key (Map.Tree.minKey rk rl) ab (Map.Tree.minKeyAbove ord (Some key) rk rl krk wrl))
        (Map.Tree.minKeyBelow ord (Some key) hi rk rl brk wrl)
        (Map.Tree.withinHigh ord lo key
          (Some (Map.Tree.minKey rk rl))
          (Bin s ll lk lv lr)
          (Map.Tree.minKeyAbove ord (Some key) rk rl krk wrl)
          wl)
        (Map.Tree.deleteMinWithin ord (Some key) hi rl rk rv rr krk brk wrl wrr)

theorem Map.Tree.removeWithin ∀ [auto ord: Ord k] (key: k) (lo hi: Option k) (t: Map.Tree k v)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.Within ord lo hi (Map.Tree.remove key t) :=
  match t, w with
    | Tip, w => Trivial
    | Bin s l kk vv r, Both (Both akk bkk) (Both wl wr) =>
      match e: Ord.compare key kk with
        | Less =>
          Map.Tree.balanceWithin ord lo hi
            (Map.Tree.remove key l)
            kk
            vv
            r
            akk
            bkk
            (Map.Tree.removeWithin key lo (Some kk) l wl)
            wr
        | Equal => Map.Tree.glueWithin ord lo hi kk akk bkk l r wl wr
        | Greater =>
          Map.Tree.balanceWithin ord lo hi l kk vv
            (Map.Tree.remove key r)
            akk
            bkk
            wl
            (Map.Tree.removeWithin key (Some kk) hi r wr)

--| Changing the values doesn't move the keys.
theorem Map.Tree.mapWithin ∀ (ord: Ord k) (f: v → w) (lo hi: Option k) (t: Map.Tree k v)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.Within ord lo hi (Map.Tree.map f t) :=
  match t, w with
    | Tip, w => Trivial
    | Bin s l kk vv r, Both b (Both wl wr) =>
      Both b (Both (Map.Tree.mapWithin ord f lo (Some kk) l wl) (Map.Tree.mapWithin ord f (Some kk) hi r wr))

theorem Map.Tree.mapWithKeyWithin ∀ (ord: Ord k) (f: k → v → w) (lo hi: Option k) (t: Map.Tree k v)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.Within ord lo hi (Map.Tree.mapWithKey f t) :=
  match t, w with
    | Tip, w => Trivial
    | Bin s l kk vv r, Both b (Both wl wr) =>
      Both b
        (Both (Map.Tree.mapWithKeyWithin ord f lo (Some kk) l wl) (Map.Tree.mapWithKeyWithin ord f (Some kk) hi r wr))

-- Proofs: every operation keeps the stored sizes right. `bin` works the
-- size out, and each rotation is built from `bin`s.

theorem Map.Tree.binSized ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r):
    Map.Tree.Sized (Map.Tree.bin l key value r) :=
  Both byComputing (Both sl sr)

theorem Map.Tree.singleLSized ∀ (l: Map.Tree k v) (key: k) (value: v)
    (sl: Map.Tree.Sized l) (r: Map.Tree k v)
    (sr: Map.Tree.Sized r):
    Map.Tree.Sized (Map.Tree.singleL l key value r) :=
  match r, sr with
    | Tip, sr => Map.Tree.binSized l key value Tip sl sr
    | Bin _ rl rk rv rr, Both e (Both srl srr) =>
      Map.Tree.binSized (Map.Tree.bin l key value rl) rk rv rr (Map.Tree.binSized l key value rl sl srl) srr

theorem Map.Tree.doubleLSized ∀ (l: Map.Tree k v) (key: k) (value: v)
    (sl: Map.Tree.Sized l) (r: Map.Tree k v)
    (sr: Map.Tree.Sized r):
    Map.Tree.Sized (Map.Tree.doubleL l key value r) :=
  match r, sr with
    | Tip, sr => Map.Tree.binSized l key value Tip sl sr
    | Bin s Tip rk rv rr, sr => Map.Tree.binSized l key value (Bin s Tip rk rv rr) sl sr
    | Bin _ (Bin _ rll rlk rlv rlr) rk rv rr, Both e (Both (Both e2 (Both srll srlr)) srr) =>
      Map.Tree.binSized
        (Map.Tree.bin l key value rll)
        rlk
        rlv
        (Map.Tree.bin rlr rk rv rr)
        (Map.Tree.binSized l key value rll sl srll)
        (Map.Tree.binSized rlr rk rv rr srlr srr)

theorem Map.Tree.singleRSized ∀ (key: k) (value: v) (r: Map.Tree k v)
    (sr: Map.Tree.Sized r) (l: Map.Tree k v)
    (sl: Map.Tree.Sized l):
    Map.Tree.Sized (Map.Tree.singleR key value r l) :=
  match l, sl with
    | Tip, sl => Map.Tree.binSized Tip key value r sl sr
    | Bin _ ll lk lv lr, Both e (Both sll slr) =>
      Map.Tree.binSized ll lk lv (Map.Tree.bin lr key value r) sll (Map.Tree.binSized lr key value r slr sr)

theorem Map.Tree.doubleRSized ∀ (key: k) (value: v) (r: Map.Tree k v)
    (sr: Map.Tree.Sized r) (l: Map.Tree k v)
    (sl: Map.Tree.Sized l):
    Map.Tree.Sized (Map.Tree.doubleR key value r l) :=
  match l, sl with
    | Tip, sl => Map.Tree.binSized Tip key value r sl sr
    | Bin s ll lk lv Tip, sl => Map.Tree.binSized (Bin s ll lk lv Tip) key value r sl sr
    | Bin _ ll lk lv (Bin _ lrl lrk lrv lrr), Both e (Both sll (Both e2 (Both slrl slrr))) =>
      Map.Tree.binSized
        (Map.Tree.bin ll lk lv lrl)
        lrk
        lrv
        (Map.Tree.bin lrr key value r)
        (Map.Tree.binSized ll lk lv lrl sll slrl)
        (Map.Tree.binSized lrr key value r slrr sr)

theorem Map.Tree.rebuildSized ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r) (s: Map.Tree.Shape):
    Map.Tree.Sized (Map.Tree.rebuild s l key value r) :=
  match s with
    | Keep => Map.Tree.binSized l key value r sl sr
    | SingleL => Map.Tree.singleLSized l key value sl r sr
    | DoubleL => Map.Tree.doubleLSized l key value sl r sr
    | SingleR => Map.Tree.singleRSized key value r sr l sl
    | DoubleR => Map.Tree.doubleRSized key value r sr l sl

theorem Map.Tree.balanceSized ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r):
    Map.Tree.Sized (Map.Tree.balance l key value r) :=
  Map.Tree.rebuildSized l key value r sl sr (Map.Tree.shape l r)

theorem Map.Tree.insertWithSized ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (t: Map.Tree k v)
    (st: Map.Tree.Sized t):
    Map.Tree.Sized (Map.Tree.insertWith f key value t) :=
  match t, st with
    | Tip, st => Both byComputing (Both Trivial Trivial)
    | Bin s l kk vv r, Both e (Both sl sr) =>
      match c: Ord.compare key kk with
        | Less =>
          Map.Tree.balanceSized
            (Map.Tree.insertWith f key value l)
            kk
            vv
            r
            (Map.Tree.insertWithSized f key value l sl)
            sr
        | Equal => Both e (Both sl sr)
        | Greater =>
          Map.Tree.balanceSized l kk vv
            (Map.Tree.insertWith f key value r)
            sl
            (Map.Tree.insertWithSized f key value r sr)

theorem Map.Tree.deleteMinSized ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r):
    Map.Tree.Sized (Map.Tree.deleteMin l key value r) :=
  match l, sl with
    | Tip, sl => sr
    | Bin _ ll lk lv lr, Both e (Both sll slr) =>
      Map.Tree.balanceSized
        (Map.Tree.deleteMin ll lk lv lr)
        key
        value
        r
        (Map.Tree.deleteMinSized ll lk lv lr sll slr)
        sr

--| `minView` is `minKey`, `minValue` and `deleteMin` in one walk.
theorem Map.Tree.minViewSplit ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v):
    Map.Tree.minView l key value r
      = ((Map.Tree.minKey key l, Map.Tree.minValue value l), Map.Tree.deleteMin l key value r) :=
  match l with
    | Tip => byComputing
    | Bin _ ll lk lv lr => rewrite Map.Tree.minViewSplit ll lk lv lr

--| What `popMin` leaves of a non-empty tree is `deleteMin`'s.
theorem Map.Tree.popMinRest ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v) (s: Nat)
    (smallest: (k, v)) (rest: Map.Tree k v)
    (found: Map.Tree.popMin (Bin s l key value r) = Some (smallest, rest)):
    rest = Map.Tree.deleteMin l key value r :=
  Eq.cong Pair.snd (Eq.trans (Option.someInjective found).flipped (Map.Tree.minViewSplit l key value r))

--| Taking the smallest entry off keeps the keys in order.
theorem Map.Tree.popMinOrdered ∀ (ord: Ord k) (t: Map.Tree k v) (smallest: (k, v)) (rest: Map.Tree k v)
    (w: Map.Tree.Ordered ord t)
    (found: Map.Tree.popMin t = Some (smallest, rest)):
    Map.Tree.Ordered ord rest :=
  match t, w with
    | Bin s l key value r, Both (Both ab be) (Both wl wr) =>
      rewrite Map.Tree.popMinRest l key value r s smallest rest found then
        Map.Tree.withinLow ord None
          (Map.Tree.minKey key l)
          None
          (Map.Tree.deleteMin l key value r)
          Trivial
          (Map.Tree.deleteMinWithin ord None None l key value r ab be wl wr)

--| Taking the smallest entry off keeps the stored sizes right.
theorem Map.Tree.popMinSized ∀ (t: Map.Tree k v) (smallest: (k, v)) (rest: Map.Tree k v)
    (st: Map.Tree.Sized t)
    (found: Map.Tree.popMin t = Some (smallest, rest)):
    Map.Tree.Sized rest :=
  match t, st with
    | Bin s l key value r, Both e (Both sl sr) =>
      rewrite Map.Tree.popMinRest l key value r s smallest rest found then Map.Tree.deleteMinSized l key value r sl sr

theorem Map.Tree.glueSized ∀ (l r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r):
    Map.Tree.Sized (Map.Tree.glue l r) :=
  match l, r, sr with
    | Tip, r, sr => sr
    | Bin s ll lk lv lr, Tip, sr => sl
    | Bin s ll lk lv lr, Bin _ rl rk rv rr, Both e (Both srl srr) =>
      Map.Tree.balanceSized
        (Bin s ll lk lv lr)
        (Map.Tree.minKey rk rl)
        (Map.Tree.minValue rv rl)
        (Map.Tree.deleteMin rl rk rv rr)
        sl
        (Map.Tree.deleteMinSized rl rk rv rr srl srr)

theorem Map.Tree.removeSized ∀ [auto ord: Ord k] (key: k) (t: Map.Tree k v)
    (st: Map.Tree.Sized t):
    Map.Tree.Sized (Map.Tree.remove key t) :=
  match t, st with
    | Tip, st => Trivial
    | Bin s l kk vv r, Both e (Both sl sr) =>
      match c: Ord.compare key kk with
        | Less => Map.Tree.balanceSized (Map.Tree.remove key l) kk vv r (Map.Tree.removeSized key l sl) sr
        | Equal => Map.Tree.glueSized l r sl sr
        | Greater => Map.Tree.balanceSized l kk vv (Map.Tree.remove key r) sl (Map.Tree.removeSized key r sr)

theorem Map.Tree.sizeMap ∀ (f: v → w) (t: Map.Tree k v): Map.Tree.size (Map.Tree.map f t) = Map.Tree.size t :=
  match t with | Tip | Bin _ _ _ _ _ => byComputing

theorem Map.Tree.mapSized ∀ (f: v → w) (t: Map.Tree k v) (st: Map.Tree.Sized t): Map.Tree.Sized (Map.Tree.map f t) :=
  match t, st with
    | Tip, st => Trivial
    | Bin s l kk vv r, Both e (Both sl sr) =>
      Both
        (rewrite Map.Tree.sizeMap f l, Map.Tree.sizeMap f r then e)
        (Both (Map.Tree.mapSized f l sl) (Map.Tree.mapSized f r sr))

theorem Map.Tree.sizeMapWithKey ∀ (f: k → v → w) (t: Map.Tree k v):
    Map.Tree.size (Map.Tree.mapWithKey f t) = Map.Tree.size t :=
  match t with | Tip | Bin _ _ _ _ _ => byComputing

theorem Map.Tree.mapWithKeySized ∀ (f: k → v → w) (t: Map.Tree k v)
    (st: Map.Tree.Sized t):
    Map.Tree.Sized (Map.Tree.mapWithKey f t) :=
  match t, st with
    | Tip, st => Trivial
    | Bin s l kk vv r, Both e (Both sl sr) =>
      Both
        (rewrite Map.Tree.sizeMapWithKey f l, Map.Tree.sizeMapWithKey f r then e)
        (Both (Map.Tree.mapWithKeySized f l sl) (Map.Tree.mapWithKeySized f r sr))

-- Proofs: every operation keeps the tree weight-balanced. `balance` is
-- called on a node whose two sides were balanced against each other before
-- one of them gained or lost a key, so neither side has more than three times
-- the other's keys plus three (`nearL`, `nearR`); with delta 3 and ratio 2 one
-- rotation then restores the balance (Straka, "Adams' Trees Revisited", 2011).

--| A right-heavy node rotated left is balanced.
theorem Map.Tree.rotateLBalanced ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (bl: Map.Tree.Balanced l)
    (sr: Map.Tree.Sized r)
    (br: Map.Tree.Balanced r)
    (heavy: Succ (Map.Tree.size l * 3) ≤ Map.Tree.size r)
    (near: Map.Tree.size r ≤ 3 * Map.Tree.size l + 3):
    Map.Tree.Balanced (Map.Tree.rebuild (Map.Tree.shapeL r) l key value r) :=
  match r, sr, br with
    | Bin s rl rk rv rr, Both e (Both srl srr), Both (Both xy yx) (Both brl brr) =>
      match single: Nat.leq (Succ (Map.Tree.size rl)) (Map.Tree.size rr * 2) with
        | True => Both (Both arithmetic arithmetic) (Both (Both (Both arithmetic arithmetic) (Both bl brl)) brr)
        | False =>
          match rl, srl, brl with
            | Tip, srl, brl => Both (Both arithmetic arithmetic) (Both bl (Both (Both xy yx) (Both brl brr)))
            | Bin s2 rll rlk rlv rlr, Both e2 (Both srll srlr), Both (Both pq qp) (Both brll brlr) =>
              Both
                (Both arithmetic arithmetic)
                (Both
                  (Both (Both arithmetic arithmetic) (Both bl brll))
                  (Both (Both arithmetic arithmetic) (Both brlr brr)))

--| A left-heavy node rotated right is balanced, the mirror image of `rotateLBalanced`.
theorem Map.Tree.rotateRBalanced ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (bl: Map.Tree.Balanced l)
    (br: Map.Tree.Balanced r)
    (heavy: Succ (Map.Tree.size r * 3) ≤ Map.Tree.size l)
    (near: Map.Tree.size l ≤ 3 * Map.Tree.size r + 3):
    Map.Tree.Balanced (Map.Tree.rebuild (Map.Tree.shapeR l) l key value r) :=
  match l, sl, bl with
    | Bin s ll lk lv lr, Both e (Both sll slr), Both (Both xy yx) (Both bll blr) =>
      match single: Nat.leq (Succ (Map.Tree.size lr)) (Map.Tree.size ll * 2) with
        | True => Both (Both arithmetic arithmetic) (Both bll (Both (Both arithmetic arithmetic) (Both blr br)))
        | False =>
          match lr, slr, blr with
            | Tip, slr, blr => Both (Both arithmetic arithmetic) (Both (Both (Both xy yx) (Both bll blr)) br)
            | Bin s2 lrl lrk lrv lrr, Both e2 (Both slrl slrr), Both (Both pq qp) (Both blrl blrr) =>
              Both
                (Both arithmetic arithmetic)
                (Both
                  (Both (Both arithmetic arithmetic) (Both bll blrl))
                  (Both (Both arithmetic arithmetic) (Both blrr br)))

--| `balance` gives a balanced node when its sides are balanced and neither
--| has more than three times the other's keys plus three: so after a side of
--| a balanced node gains or loses one key.
theorem Map.Tree.balanceBalanced ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r)
    (bl: Map.Tree.Balanced l)
    (br: Map.Tree.Balanced r)
    (nearL: Map.Tree.size l ≤ 3 * Map.Tree.size r + 3)
    (nearR: Map.Tree.size r ≤ 3 * Map.Tree.size l + 3):
    Map.Tree.Balanced (Map.Tree.balance l key value r) :=
  match heavyR: Nat.leq (Succ (Map.Tree.size l * 3)) (Map.Tree.size r) with
    | True => Map.Tree.rotateLBalanced l key value r bl sr br heavyR nearR
    | False =>
      match heavyL: Nat.leq (Succ (Map.Tree.size r * 3)) (Map.Tree.size l) with
        | True => Map.Tree.rotateRBalanced l key value r sl bl br heavyL nearL
        | False => Both (Both arithmetic arithmetic) (Both bl br)

--| Rebuilding counts the node's keys, whichever rotation is chosen.
theorem Map.Tree.sizeRebuild ∀ (s: Map.Tree.Shape) (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r):
    Map.Tree.size (Map.Tree.rebuild s l key value r) = Succ (Map.Tree.size l + Map.Tree.size r) :=
  match s, l, r, sl, sr with
    | Keep, l, r, sl, sr => byComputing
    | SingleL, l, Tip, sl, sr => byComputing
    | SingleL, l, Bin _ rl _ _ rr, sl, Both e sr2 => arithmetic
    | DoubleL, l, Tip, sl, sr => byComputing
    | DoubleL, l, Bin _ Tip _ _ _, sl, sr => byComputing
    | DoubleL, l, Bin _ (Bin _ _ _ _ _) _ _ _, sl, Both e (Both (Both e2 srl) srr) => arithmetic
    | SingleR, Tip, r, sl, sr => byComputing
    | SingleR, Bin _ _ _ _ _, r, Both e sl2, sr => arithmetic
    | DoubleR, Tip, r, sl, sr => byComputing
    | DoubleR, Bin _ _ _ _ Tip, r, sl, sr => byComputing
    | DoubleR, Bin _ _ _ _ (Bin _ _ _ _ _), r, Both e (Both sll (Both e2 slr)), sr => arithmetic

theorem Map.Tree.sizeBalance ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r):
    Map.Tree.size (Map.Tree.balance l key value r) = Succ (Map.Tree.size l + Map.Tree.size r) :=
  Map.Tree.sizeRebuild (Map.Tree.shape l r) l key value r sl sr

--| Inserting adds one key, or none when the key was there.
theorem Map.Tree.sizeInsertWith ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (t: Map.Tree k v)
    (st: Map.Tree.Sized t):
    Map.Tree.size t ≤ Map.Tree.size (Map.Tree.insertWith f key value t)
      ∧ Map.Tree.size (Map.Tree.insertWith f key value t) ≤ Map.Tree.size t + 1 :=
  match t, st with
    | Tip, st => Both byComputing byComputing
    | Bin s l kk vv r, Both e (Both sl sr) =>
      match c: Ord.compare key kk with
        | Less =>
          let grown := Map.Tree.sizeInsertWith f key value l sl
          let total :=
            Map.Tree.sizeBalance
              (Map.Tree.insertWith f key value l)
              kk
              vv
              r
              (Map.Tree.insertWithSized f key value l sl)
              sr
          Both (arithmetic [grown.left]) (arithmetic [grown.right])
        | Equal => Both arithmetic arithmetic
        | Greater =>
          let grown := Map.Tree.sizeInsertWith f key value r sr
          let total :=
            Map.Tree.sizeBalance l kk vv
              (Map.Tree.insertWith f key value r)
              sl
              (Map.Tree.insertWithSized f key value r sr)
          Both (arithmetic [grown.left]) (arithmetic [grown.right])

theorem Map.Tree.insertWithBalanced ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (t: Map.Tree k v)
    (st: Map.Tree.Sized t)
    (bt: Map.Tree.Balanced t):
    Map.Tree.Balanced (Map.Tree.insertWith f key value t) :=
  match t, st, bt with
    | Tip, st, bt => Both (Both byComputing byComputing) (Both Trivial Trivial)
    | Bin s l kk vv r, Both e (Both sl sr), Both (Both lr rl) (Both bl br) =>
      match c: Ord.compare key kk with
        | Less =>
          let grown := Map.Tree.sizeInsertWith f key value l sl
          Map.Tree.balanceBalanced
            (Map.Tree.insertWith f key value l)
            kk
            vv
            r
            (Map.Tree.insertWithSized f key value l sl)
            sr
            (Map.Tree.insertWithBalanced f key value l sl bl)
            br
            (arithmetic [grown.right])
            (arithmetic [grown.left])
        | Equal => Both (Both lr rl) (Both bl br)
        | Greater =>
          let grown := Map.Tree.sizeInsertWith f key value r sr
          Map.Tree.balanceBalanced l kk vv
            (Map.Tree.insertWith f key value r)
            sl
            (Map.Tree.insertWithSized f key value r sr)
            bl
            (Map.Tree.insertWithBalanced f key value r sr br)
            (arithmetic [grown.left])
            (arithmetic [grown.right])

--| `deleteMin` takes one key off the node.
theorem Map.Tree.sizeDeleteMin ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r):
    Map.Tree.size (Map.Tree.deleteMin l key value r) = Map.Tree.size l + Map.Tree.size r :=
  match l, sl with
    | Tip, sl => byComputing
    | Bin s ll lk lv lr, Both e (Both sll slr) =>
      let total :=
        Map.Tree.sizeBalance
          (Map.Tree.deleteMin ll lk lv lr)
          key
          value
          r
          (Map.Tree.deleteMinSized ll lk lv lr sll slr)
          sr
      arithmetic [Map.Tree.sizeDeleteMin ll lk lv lr sll slr]

--| `deleteMin` of a balanced node is balanced.
theorem Map.Tree.deleteMinBalanced ∀ (l: Map.Tree k v) (key: k) (value: v) (r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r)
    (bl: Map.Tree.Balanced l)
    (br: Map.Tree.Balanced r)
    (lr: Map.Tree.size l ≤ Nat.max (3 * Map.Tree.size r) 1)
    (rl: Map.Tree.size r ≤ Nat.max (3 * Map.Tree.size l) 1):
    Map.Tree.Balanced (Map.Tree.deleteMin l key value r) :=
  match l, sl, bl with
    | Tip, sl, bl => br
    | Bin s ll lk lv lr2, Both e (Both sll slr), Both (Both a b) (Both bll blr) =>
      let shrunk := Map.Tree.sizeDeleteMin ll lk lv lr2 sll slr
      Map.Tree.balanceBalanced
        (Map.Tree.deleteMin ll lk lv lr2)
        key
        value
        r
        (Map.Tree.deleteMinSized ll lk lv lr2 sll slr)
        sr
        (Map.Tree.deleteMinBalanced ll lk lv lr2 sll slr bll blr a b)
        br
        (arithmetic)
        (arithmetic)

theorem Map.Tree.sizeGlue ∀ (l r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r):
    Map.Tree.size (Map.Tree.glue l r) = Map.Tree.size l + Map.Tree.size r :=
  match l, r, sr with
    | Tip, r, sr => byComputing
    | Bin s ll lk lv lr, Tip, sr => arithmetic
    | Bin s ll lk lv lr, Bin s2 rl rk rv rr, Both e (Both srl srr) =>
      let total :=
        Map.Tree.sizeBalance
          (Bin s ll lk lv lr)
          (Map.Tree.minKey rk rl)
          (Map.Tree.minValue rv rl)
          (Map.Tree.deleteMin rl rk rv rr)
          sl
          (Map.Tree.deleteMinSized rl rk rv rr srl srr)
      arithmetic [Map.Tree.sizeDeleteMin rl rk rv rr srl srr]

--| Gluing the two sides of a balanced node gives a balanced tree.
theorem Map.Tree.glueBalanced ∀ (l r: Map.Tree k v)
    (sl: Map.Tree.Sized l)
    (sr: Map.Tree.Sized r)
    (bl: Map.Tree.Balanced l)
    (br: Map.Tree.Balanced r)
    (lr: Map.Tree.size l ≤ Nat.max (3 * Map.Tree.size r) 1)
    (rl: Map.Tree.size r ≤ Nat.max (3 * Map.Tree.size l) 1):
    Map.Tree.Balanced (Map.Tree.glue l r) :=
  match l, r, sr, br with
    | Tip, r, sr, br => br
    | Bin s ll lk lv lr2, Tip, sr, br => bl
    | Bin s ll lk lv lr2, Bin s2 rl2 rk rv rr, Both e (Both srl srr), Both (Both a b) (Both brl brr) =>
      let shrunk := Map.Tree.sizeDeleteMin rl2 rk rv rr srl srr
      Map.Tree.balanceBalanced
        (Bin s ll lk lv lr2)
        (Map.Tree.minKey rk rl2)
        (Map.Tree.minValue rv rl2)
        (Map.Tree.deleteMin rl2 rk rv rr)
        sl
        (Map.Tree.deleteMinSized rl2 rk rv rr srl srr)
        bl
        (Map.Tree.deleteMinBalanced rl2 rk rv rr srl srr brl brr a b)
        (arithmetic)
        (arithmetic)

--| Removing takes off one key, or none when the key wasn't there.
theorem Map.Tree.sizeRemove ∀ [auto ord: Ord k] (key: k) (t: Map.Tree k v)
    (st: Map.Tree.Sized t):
    Map.Tree.size t ≤ Map.Tree.size (Map.Tree.remove key t) + 1
      ∧ Map.Tree.size (Map.Tree.remove key t) ≤ Map.Tree.size t :=
  match t, st with
    | Tip, st => Both byComputing byComputing
    | Bin s l kk vv r, Both e (Both sl sr) =>
      match c: Ord.compare key kk with
        | Less =>
          let shrunk := Map.Tree.sizeRemove key l sl
          let total := Map.Tree.sizeBalance (Map.Tree.remove key l) kk vv r (Map.Tree.removeSized key l sl) sr
          Both (arithmetic [shrunk.left]) (arithmetic [shrunk.right])
        | Equal =>
          let total := Map.Tree.sizeGlue l r sl sr
          Both (arithmetic) (arithmetic)
        | Greater =>
          let shrunk := Map.Tree.sizeRemove key r sr
          let total := Map.Tree.sizeBalance l kk vv (Map.Tree.remove key r) sl (Map.Tree.removeSized key r sr)
          Both (arithmetic [shrunk.left]) (arithmetic [shrunk.right])

theorem Map.Tree.removeBalanced ∀ [auto ord: Ord k] (key: k) (t: Map.Tree k v)
    (st: Map.Tree.Sized t)
    (bt: Map.Tree.Balanced t):
    Map.Tree.Balanced (Map.Tree.remove key t) :=
  match t, st, bt with
    | Tip, st, bt => Trivial
    | Bin s l kk vv r, Both e (Both sl sr), Both (Both lr rl) (Both bl br) =>
      match c: Ord.compare key kk with
        | Less =>
          let shrunk := Map.Tree.sizeRemove key l sl
          Map.Tree.balanceBalanced
            (Map.Tree.remove key l)
            kk
            vv
            r
            (Map.Tree.removeSized key l sl)
            sr
            (Map.Tree.removeBalanced key l sl bl)
            br
            (arithmetic [shrunk.right])
            (arithmetic [shrunk.left])
        | Equal => Map.Tree.glueBalanced l r sl sr bl br lr rl
        | Greater =>
          let shrunk := Map.Tree.sizeRemove key r sr
          Map.Tree.balanceBalanced l kk vv
            (Map.Tree.remove key r)
            sl
            (Map.Tree.removeSized key r sr)
            bl
            (Map.Tree.removeBalanced key r sr br)
            (arithmetic [shrunk.left])
            (arithmetic [shrunk.right])

--| Taking the smallest entry off keeps the tree balanced.
theorem Map.Tree.popMinBalanced ∀ (t: Map.Tree k v) (smallest: (k, v)) (rest: Map.Tree k v)
    (st: Map.Tree.Sized t)
    (bt: Map.Tree.Balanced t)
    (found: Map.Tree.popMin t = Some (smallest, rest)):
    Map.Tree.Balanced rest :=
  match t, st, bt with
    | Bin s l key value r, Both e (Both sl sr), Both (Both lr rl) (Both bl br) =>
      rewrite Map.Tree.popMinRest l key value r s smallest rest found then
        Map.Tree.deleteMinBalanced l key value r sl sr bl br lr rl

theorem Map.Tree.mapBalanced ∀ (f: v → w) (t: Map.Tree k v)
    (bt: Map.Tree.Balanced t):
    Map.Tree.Balanced (Map.Tree.map f t) :=
  match t, bt with
    | Tip, bt => Trivial
    | Bin s l kk vv r, Both sizes (Both bl br) =>
      Both
        (rewrite Map.Tree.sizeMap f l, Map.Tree.sizeMap f r then sizes)
        (Both (Map.Tree.mapBalanced f l bl) (Map.Tree.mapBalanced f r br))

theorem Map.Tree.mapWithKeyBalanced ∀ (f: k → v → w) (t: Map.Tree k v)
    (bt: Map.Tree.Balanced t):
    Map.Tree.Balanced (Map.Tree.mapWithKey f t) :=
  match t, bt with
    | Tip, bt => Trivial
    | Bin s l kk vv r, Both sizes (Both bl br) =>
      Both
        (rewrite Map.Tree.sizeMapWithKey f l, Map.Tree.sizeMapWithKey f r then sizes)
        (Both (Map.Tree.mapWithKeyBalanced f l bl) (Map.Tree.mapWithKeyBalanced f r br))

-- Proofs: a balanced tree's height is logarithmic in its size. Counting a
-- tree of `n` keys as weighing `n + 1`, a child of a balanced node weighs at
-- most three quarters of the node, so `4 ^ height ≤ 3 ^ height * weight`;
-- and since `(4/3)^3 ≥ 2`, every three levels at least halve the weight.

--| The number of nodes on the longest path from the root down to a leaf.
def Map.Tree.height: (tree: Map.Tree k v) → Nat
  | Tip => 0
  | Bin _ l _ _ r => Succ (Nat.max (Map.Tree.height l) (Map.Tree.height r))

--| One level of `heightPow`: a child of weight `wc` under a node of weight `w`.
theorem Map.Tree.powStep ∀ (h wc w: Nat)
    (child: Nat.pow 4 h ≤ Nat.pow 3 h * wc)
    (lighter: 4 * wc ≤ 3 * w):
    Nat.pow 4 (Succ h) ≤ Nat.pow 3 (Succ h) * w :=
  calc Nat.pow 4 (Succ h)
    _ = Nat.pow 4 h * 4 := byComputing
    _ ≤ Nat.pow 3 h * wc * 4 := Nat.leMulRight (Nat.pow 4 h) (Nat.pow 3 h * wc) 4 child
    _ = 4 * wc * Nat.pow 3 h := algebra
    _ ≤ 3 * w * Nat.pow 3 h := Nat.leMulRight (4 * wc) (3 * w) (Nat.pow 3 h) lighter
    _ = Nat.pow 3 h * 3 * w := algebra
    _ = Nat.pow 3 (Succ h) * w := (byComputing: Nat.pow 3 h * 3 * w = Nat.pow 3 (Succ h) * w)

--| A balanced tree of height `h` and `n` keys has `4 ^ h ≤ 3 ^ h * (n + 1)`.
theorem Map.Tree.heightPow ∀ (t: Map.Tree k v)
    (st: Map.Tree.Sized t)
    (bt: Map.Tree.Balanced t):
    Nat.pow 4 (Map.Tree.height t) ≤ Nat.pow 3 (Map.Tree.height t) * (Map.Tree.size t + 1) :=
  match t, st, bt with
    | Tip, st, bt => byComputing
    | Bin s l _ _ r, Both e (Both sl sr), Both (Both lr rl) (Both bl br) =>
      match taller: Nat.leq (Map.Tree.height l) (Map.Tree.height r) with
        | True =>
          Map.Tree.powStep (Map.Tree.height r) (Map.Tree.size r + 1) (s + 1) (Map.Tree.heightPow r sr br) arithmetic
        | False =>
          Map.Tree.powStep (Map.Tree.height l) (Map.Tree.size l + 1) (s + 1) (Map.Tree.heightPow l sl bl) arithmetic

--| `4 ^ h * x ≤ 3 ^ h * y` gives `2 ^ k * x ≤ y` for `3 * k ≤ h`, since
--| `(4/3)^3 ≥ 2`.
-- By induction on `h`: one level at a time while `3 * k ≤ h - 1`, else three
-- at once, trading `64 * x ≤ 27 * y` for `2 * x ≤ y`.
theorem Map.Tree.powThirds ∀ (h k x y: Nat)
    (thirds: 3 * k ≤ h)
    (le: Nat.pow 4 h * x ≤ Nat.pow 3 h * y):
    Nat.pow 2 k * x ≤ y :=
  match h, k with
    | Zero, Zero => arithmetic [Nat.oneMul x, Nat.oneMul y]
    | Succ h1, k =>
      match fits: Nat.leq (3 * k) h1 with
        | True =>
          let shifted: Nat.pow 4 h1 * (4 * x) ≤ Nat.pow 3 h1 * (3 * y) := calc Nat.pow 4 h1 * (4 * x)
            _ = Nat.pow 4 h1 * 4 * x := algebra
            _ = Nat.pow 4 (Succ h1) * x := byComputing
            _ ≤ Nat.pow 3 (Succ h1) * y := le
            _ = Nat.pow 3 h1 * 3 * y := (byComputing: Nat.pow 3 (Succ h1) * y = Nat.pow 3 h1 * 3 * y)
            _ = Nat.pow 3 h1 * (3 * y) := algebra
          let fewer := Map.Tree.powThirds h1 k (4 * x) (3 * y) fits shifted
          let regroup: Nat.pow 2 k * (4 * x) = 4 * (Nat.pow 2 k * x) := algebra
          arithmetic
        | False =>
          match h1, k with
            | Succ (Succ h3), Succ k3 =>
              let shifted: Nat.pow 4 h3 * (64 * x) ≤ Nat.pow 3 h3 * (27 * y) := calc Nat.pow 4 h3 * (64 * x)
                _ = Nat.pow 4 h3 * 4 * 4 * 4 * x := algebra
                _ = Nat.pow 4 (Succ (Succ (Succ h3))) * x := byComputing
                _ ≤ Nat.pow 3 (Succ (Succ (Succ h3))) * y := le
                _ = Nat.pow 3 h3 * 3 * 3 * 3 * y :=
                  (byComputing: Nat.pow 3 (Succ (Succ (Succ h3))) * y = Nat.pow 3 h3 * 3 * 3 * 3 * y)
                _ = Nat.pow 3 h3 * (27 * y) := algebra
              let fewer := Map.Tree.powThirds h3 k3 (64 * x) (27 * y) (arithmetic) shifted
              let regroup: Nat.pow 2 k3 * (64 * x) = 64 * (Nat.pow 2 k3 * x) := algebra
              let doubled: Nat.pow 2 (Succ k3) * x = 2 * (Nat.pow 2 k3 * x) := calc Nat.pow 2 (Succ k3) * x
                _ = Nat.pow 2 k3 * 2 * x := byComputing
                _ = 2 * (Nat.pow 2 k3 * x) := algebra
              arithmetic
            | _, _ => Void.impossible (arithmetic: Void)

--| A balanced tree of `n` keys is at most `3 * log2 (n + 1) + 2` levels
--| deep, so walking down it takes O(log n) steps.
theorem Map.Tree.heightLog ∀ (t: Map.Tree k v)
    (st: Map.Tree.Sized t)
    (bt: Map.Tree.Balanced t):
    Map.Tree.height t ≤ 3 * Nat.log2 (Map.Tree.size t + 1) + 2 :=
  let weighed := Map.Tree.heightPow t st bt
  let doubled :=
    Map.Tree.powThirds
      (Map.Tree.height t)
      (Map.Tree.height t / 3)
      1
      (Map.Tree.size t + 1)
      arithmetic
      (arithmetic [Nat.mulOne (Nat.pow 4 (Map.Tree.height t))])
  let logged :=
    Nat.leLog2OfPowLe
      (Map.Tree.height t / 3)
      (Map.Tree.size t + 1)
      (arithmetic [Nat.mulOne (Nat.pow 2 (Map.Tree.height t / 3))])
  arithmetic

-- Proofs: what `get` finds.

--| The value for the first entry with that key.
@[tailrec]
def Map.Tree.lookupList [auto ord: Ord k] (key: k): (entries: List (k, v)) → Option v
  | [] => None
  | [(kk, vv), ..rest] =>
    match Ord.compare key kk with
      | Equal => Some vv
      | _ => Map.Tree.lookupList key rest

--| The first option if it has a value, otherwise the second.
def Map.Tree.orElse: (first: Option v) → (second: Option v) → Option v
  | Some x, _ => Some x
  | None, m => m

theorem Map.Tree.orElseNone ∀ (m: Option v): Map.Tree.orElse m None = m := match m with | Some _ | None => byComputing

--| No key at or below the lower bound is in the tree.
theorem Map.Tree.getAbsentLow ∀ [auto ord: Ord k] (key lo: k) (hi: Option k) (t: Map.Tree k v)
    (w: Map.Tree.Within ord (Some lo) hi t)
    (h: Ord.compare key lo ≠ Greater):
    Map.Tree.get key t = None :=
  match t, w with
    | Tip, w => byComputing
    | Bin s l kk vv r, Both (Both a b) (Both wl wr) =>
      match e: Ord.compare key kk with
        | Less => Map.Tree.getAbsentLow key lo (Some kk) l wl h
        | Equal =>
          Void.impossible (Ordering.equalNotLess (Eq.trans e.flipped (Map.Tree.lessOfLeLess ord key lo kk h a)))
        | Greater =>
          Void.impossible (Ordering.greaterNotLess (Eq.trans e.flipped (Map.Tree.lessOfLeLess ord key lo kk h a)))

--| No key at or above the upper bound is in the tree.
theorem Map.Tree.getAbsentHigh ∀ [auto ord: Ord k] (key: k) (lo: Option k) (hi: k) (t: Map.Tree k v)
    (w: Map.Tree.Within ord lo (Some hi) t)
    (h: Ord.compare key hi ≠ Less):
    Map.Tree.get key t = None :=
  match t, w with
    | Tip, w => byComputing
    | Bin s l kk vv r, Both (Both a b) (Both wl wr) =>
      match e: Ord.compare key kk with
        | Less => Void.impossible (h (ord.trans key kk hi e b))
        | Equal => Void.impossible (h (rewrite ord.equal key kk e then b))
        | Greater => Map.Tree.getAbsentHigh key (Some kk) hi r wr h

--| `get` finds what a search of the entries in order finds.
theorem Map.Tree.lookupOnto ∀ [auto ord: Ord k] (key: k) (lo hi: Option k) (t: Map.Tree k v) (acc: List (k, v))
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.lookupList key (Map.Tree.toListOnto t acc)
      = Map.Tree.orElse (Map.Tree.get key t) (Map.Tree.lookupList key acc) :=
  match t, w with
    | Tip, w => byComputing
    | Bin s l kk vv r, Both (Both a b) (Both wl wr) =>
      rewrite Map.Tree.lookupOnto key lo (Some kk) l [(kk, vv), ..Map.Tree.toListOnto r acc] wl then
        match e: Ord.compare key kk with
          | Less =>
            rewrite Map.Tree.lookupOnto key (Some kk) hi r acc wr,
                Map.Tree.getAbsentLow key kk hi r wr (x => Ordering.lessNotGreater (Eq.trans e.flipped x))
          | Equal => rewrite Map.Tree.getAbsentHigh key lo kk l wl (x => Ordering.equalNotLess (Eq.trans e.flipped x))
          | Greater =>
            rewrite Map.Tree.getAbsentHigh key lo kk l wl (x => Ordering.greaterNotLess (Eq.trans e.flipped x)),
                Map.Tree.lookupOnto key (Some kk) hi r acc wr

theorem Map.Tree.getLookup ∀ [auto ord: Ord k] (key: k) (lo hi: Option k) (t: Map.Tree k v)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.get key t = Map.Tree.lookupList key (Map.Tree.toListOnto t []) :=
  Eq.flipped (Eq.trans (Map.Tree.lookupOnto key lo hi t [] w) (Map.Tree.orElseNone (Map.Tree.get key t)))

--| Rotations keep the entries in order.
theorem Map.Tree.rebuildOnto ∀ (s: Map.Tree.Shape) (l: Map.Tree k v) (key: k) (value: v)
    (r: Map.Tree k v) (acc: List (k, v)):
    Map.Tree.toListOnto (Map.Tree.rebuild s l key value r) acc = Map.Tree.toListOnto (Map.Tree.bin l key value r) acc :=
  match s, l, r with
    | Keep, l, r => byComputing
    | SingleL, _, Tip | Bin _ _ _ _ _ => byComputing
    | DoubleL, _, Tip | Bin _ Tip _ _ _ | Bin _ (Bin _ _ _ _ _) _ _ _ => byComputing
    | SingleR, Tip | Bin _ _ _ _ _, _ => byComputing
    | DoubleR, Tip | Bin _ _ _ _ Tip | Bin _ _ _ _ (Bin _ _ _ _ _), _ => byComputing

--| `get` on a rebalanced node is `get` on the node.
theorem Map.Tree.getBalance ∀ [auto ord: Ord k] (key: k) (lo hi: Option k) (l: Map.Tree k v) (kk: k)
    (vv: v) (r: Map.Tree k v)
    (ab: Map.Tree.Above ord lo kk)
    (be: Map.Tree.Below ord kk hi)
    (wl: Map.Tree.Within ord lo (Some kk) l)
    (wr: Map.Tree.Within ord (Some kk) hi r):
    Map.Tree.get key (Map.Tree.balance l kk vv r) = Map.Tree.get key (Map.Tree.bin l kk vv r) :=
  calc Map.Tree.get key (l.balance kk vv r)
    _ = Map.Tree.lookupList key ((l.balance kk vv r).toListOnto []) :=
      Map.Tree.getLookup key lo hi (Map.Tree.balance l kk vv r) (Map.Tree.balanceWithin ord lo hi l kk vv r ab be wl wr)
    _ = Map.Tree.lookupList key ((l.bin kk vv r).toListOnto []) :=
      Eq.cong (Map.Tree.lookupList key) (Map.Tree.rebuildOnto (Map.Tree.shape l r) l kk vv r [])
    _ = Map.Tree.get key (l.bin kk vv r) :=
      Eq.flipped (Map.Tree.getLookup key lo hi (Map.Tree.bin l kk vv r) (Both (Both ab be) (Both wl wr)))

--| What `insertWith` stores: `value`, or `f value old`.
def Map.Tree.combine (f: v → v → v) (value: v): (old: Option v) → v
  | None => value
  | Some old => f value old

theorem Map.Tree.getInsertWith ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v)
    (lo hi: Option k) (t: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (be: Map.Tree.Below ord key hi)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.get key (Map.Tree.insertWith f key value t) = Some (Map.Tree.combine f value (Map.Tree.get key t)) :=
  match t, w with
    | Tip, w => rewrite Ord.compareSelf key
    | Bin s l kk vv r, Both (Both akk bkk) (Both wl wr) =>
      match e: Ord.compare key kk with
        | Less =>
          rewrite Map.Tree.getBalance key lo hi
                (Map.Tree.insertWith f key value l)
                kk
                vv
                r
                akk
                bkk
                (Map.Tree.insertWithWithin f key value lo (Some kk) l ab e wl)
                wr,
              e then
            Map.Tree.getInsertWith f key value lo (Some kk) l ab e wl
        | Equal => rewrite e
        | Greater =>
          rewrite Map.Tree.getBalance key lo hi l kk vv
                (Map.Tree.insertWith f key value r)
                akk
                bkk
                wl
                (Map.Tree.insertWithWithin f key value (Some kk) hi r (Map.Tree.lessOfGreater ord key kk e) be wr),
              e then
            Map.Tree.getInsertWith f key value (Some kk) hi r (Map.Tree.lessOfGreater ord key kk e) be wr

theorem Map.Tree.getInsertWithOther ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (other: k)
    (ne: other ≠ key)
    (lo hi: Option k) (t: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (be: Map.Tree.Below ord key hi)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.get other (Map.Tree.insertWith f key value t) = Map.Tree.get other t :=
  match t, w with
    | Tip, w =>
      match e: Ord.compare other key with
        | Less => byComputing
        | Equal => Void.impossible (ne (ord.equal other key e))
        | Greater => byComputing
    | Bin s l kk vv r, Both (Both akk bkk) (Both wl wr) =>
      match e: Ord.compare key kk with
        | Less =>
          rewrite Map.Tree.getBalance other lo hi
                (Map.Tree.insertWith f key value l)
                kk
                vv
                r
                akk
                bkk
                (Map.Tree.insertWithWithin f key value lo (Some kk) l ab e wl)
                wr then
            match c: Ord.compare other kk with
              | Less => Map.Tree.getInsertWithOther f key value other ne lo (Some kk) l ab e wl
              | Equal | Greater => byComputing
        | Equal =>
          match c: Ord.compare other kk with
            | Less => byComputing
            | Equal => Void.impossible (ne (Eq.trans (ord.equal other kk c) (ord.equal key kk e).flipped))
            | Greater => byComputing
        | Greater =>
          rewrite Map.Tree.getBalance other lo hi l kk vv
                (Map.Tree.insertWith f key value r)
                akk
                bkk
                wl
                (Map.Tree.insertWithWithin f key value (Some kk) hi r (Map.Tree.lessOfGreater ord key kk e) be wr) then
            match c: Ord.compare other kk with
              | Less | Equal => byComputing
              | Greater =>
                Map.Tree.getInsertWithOther f key value other ne
                  (Some kk)
                  hi
                  r
                  (Map.Tree.lessOfGreater ord key kk e)
                  be
                  wr

--| [`Map.Tree.insert`] keeps the keys within their bounds.
theorem Map.Tree.insertWithin ∀ [auto ord: Ord k] (key: k) (value: v) (lo hi: Option k) (t: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (be: Map.Tree.Below ord key hi)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.Within ord lo hi (Map.Tree.insert key value t) :=
  Map.Tree.insertWithWithin (new old => new) key value lo hi t ab be w

--| [`Map.Tree.insert`] keeps the stored sizes right.
theorem Map.Tree.insertSized ∀ [auto ord: Ord k] (key: k) (value: v) (t: Map.Tree k v)
    (st: Map.Tree.Sized t):
    Map.Tree.Sized (Map.Tree.insert key value t) :=
  Map.Tree.insertWithSized (new old => new) key value t st

--| [`Map.Tree.insert`] keeps the tree balanced.
theorem Map.Tree.insertBalanced ∀ [auto ord: Ord k] (key: k) (value: v) (t: Map.Tree k v)
    (st: Map.Tree.Sized t)
    (bt: Map.Tree.Balanced t):
    Map.Tree.Balanced (Map.Tree.insert key value t) :=
  Map.Tree.insertWithBalanced (new old => new) key value t st bt

--| The empty tree has no value at any key.
theorem Map.Tree.getEmpty ∀ [auto ord: Ord k] (key: k): Map.Tree.get key (Map.Tree.empty: Map.Tree k v) = None :=
  byComputing

--| After [`Map.Tree.insert`], the key has the new value.
theorem Map.Tree.getInsert ∀ [auto ord: Ord k] (key: k) (value: v) (lo hi: Option k) (t: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (be: Map.Tree.Below ord key hi)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.get key (Map.Tree.insert key value t) = Some value :=
  Eq.trans
    (Map.Tree.getInsertWith (new old => new) key value lo hi t ab be w)
    (match Map.Tree.get key t with | None | Some _ => byComputing)

--| [`Map.Tree.insert`] leaves every other key's value alone.
theorem Map.Tree.getInsertOther ∀ [auto ord: Ord k] (key: k) (value: v) (other: k)
    (ne: other ≠ key)
    (lo hi: Option k) (t: Map.Tree k v)
    (ab: Map.Tree.Above ord lo key)
    (be: Map.Tree.Below ord key hi)
    (w: Map.Tree.Within ord lo hi t):
    Map.Tree.get other (Map.Tree.insert key value t) = Map.Tree.get other t :=
  Map.Tree.getInsertWithOther (new old => new) key value other ne lo hi t ab be w

--| `insertNew` is `insertWith` (keeping the new value) when the key is absent, and `None` when it is there.
--|
--| Proof idea: induction on the tree; at a node, split on the comparison, and the recursive call's result decides
--| whether the key is in that subtree.
theorem Map.Tree.insertNewEq ∀ [auto ord: Ord k] (key: k) (value: v) (t: Map.Tree k v):
    Map.Tree.insertNew key value t
      = (match Map.Tree.get key t with
        | None => Some (Map.Tree.insertWith (new old => new) key value t)
        | Some _ => None) :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      match e: Ord.compare key kk with
        | Less =>
          rewrite Map.Tree.insertNewEq key value l then
            match c: Map.Tree.get key l with
              | None => byComputing
              | Some _ => byComputing
        | Equal => byComputing
        | Greater =>
          rewrite Map.Tree.insertNewEq key value r then
            match c: Map.Tree.get key r with
              | None => byComputing
              | Some _ => byComputing

--| When `insertNew` builds a tree, it is the one `insertWith` builds.
theorem Map.Tree.insertNewSome ∀ [auto ord: Ord k] (key: k) (value: v) (t result: Map.Tree k v)
    (found: Map.Tree.insertNew key value t = Some result):
    result = Map.Tree.insertWith (new old => new) key value t :=
  let eq := Map.Tree.insertNewEq key value t
  match c: Map.Tree.get key t with
    | None => rewrite found at eq then Option.someInjective eq
    | Some _ => (Option.noneNotSome result (rewrite found at eq then eq.flipped)).impossible

--| `insertNew` gives `None` exactly when the key is in the tree.
theorem Map.Tree.insertNewNone ∀ [auto ord: Ord k] (key: k) (value: v) (t: Map.Tree k v)
    (found: Map.Tree.insertNew key value t = None):
    (Map.Tree.get key t).isSome = True :=
  let eq := Map.Tree.insertNewEq key value t
  match c: Map.Tree.get key t with
    | None =>
      (Option.noneNotSome (Map.Tree.insertWith (new old => new) key value t) (rewrite found at eq then eq)).impossible
    | Some _ => byComputing

theorem Map.Tree.combineFirst ∀ (value: v) (old: Option v): Map.Tree.combine (new o => new) value old = value :=
  match old with | None | Some _ => byComputing

-- Raw maps

--| The raw map with no entries.
def Map.Raw.empty [auto ord: Ord k]: Map.Raw k v :=
  { tree = Tip, ordered = Trivial, sized = Trivial, balanced = Trivial }

--| `value` at `key`; if `key` has a value already, `f value old` (so
--| `Map.insertWith counts key 1 Nat.add` counts).
@[noReceiver]
def Map.Raw.insertWith [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (m: Map.Raw k v): Map.Raw k v := {
  tree = Map.Tree.insertWith f key value m.tree,
  ordered = Map.Tree.insertWithWithin f key value None None m.tree Trivial Trivial m.ordered,
  sized = Map.Tree.insertWithSized f key value m.tree m.sized,
  balanced = Map.Tree.insertWithBalanced f key value m.tree m.sized m.balanced
}

--| `value` at `key`, replacing any value there.
@[noReceiver]
def Map.Raw.insert [auto ord: Ord k] (key: k) (value: v) (m: Map.Raw k v): Map.Raw k v :=
  Map.Raw.insertWith (new old => new) key value m

--| `insertNew` after the walk, with its result `walked` and the proof that it is the walk's: split out
--| so a proof can take `walked` apart.
@[noReceiver]
def Map.Raw.insertNewFrom [auto ord: Ord k] (key: k) (value: v) (m: Map.Raw k v):
    (walked: Option (Map.Tree k v)) → (found: Map.Tree.insertNew key value m.tree = walked) → Option (Map.Raw k v)
  | None, _ => None
  | Some t, found =>
    let same := Map.Tree.insertNewSome key value m.tree t found
    Some {
      tree = t,
      ordered = rewrite same then
        Map.Tree.insertWithWithin (new old => new) key value None None m.tree Trivial Trivial m.ordered,
      sized = rewrite same then Map.Tree.insertWithSized (new old => new) key value m.tree m.sized,
      balanced = rewrite same then Map.Tree.insertWithBalanced (new old => new) key value m.tree m.sized m.balanced
    }

--| `Some` of the raw map with `value` at `key`, or `None` when `key` is there already, in one walk
--| ([`Map.Tree.insertNew`]).
@[noReceiver]
def Map.Raw.insertNew [auto ord: Ord k] (key: k) (value: v) (m: Map.Raw k v): Option (Map.Raw k v) :=
  Map.Raw.insertNewFrom key value m (Map.Tree.insertNew key value m.tree) byComputing

--| The raw map with one entry, `value` at `key`.
def Map.Raw.singleton [auto ord: Ord k] (key: k) (value: v): Map.Raw k v := Map.Raw.insert key value Map.Raw.empty

--| The value at `key`, if there is one.
@[noReceiver]
def Map.Raw.get [auto ord: Ord k] (key: k) (m: Map.Raw k v): Option v := Map.Tree.get key m.tree

--| The value at `key`, or `d`.
def Map.Raw.getOr [auto ord: Ord k] (m: Map.Raw k v) (key: k) (d: v): v := Option.getOrElse (Map.Raw.get key m) d

--| Whether the raw map has an entry at `key`.
@[noReceiver]
def Map.Raw.contains [auto ord: Ord k] (key: k) (m: Map.Raw k v): Bool := match Map.Raw.get key m with
  | Some _ => True
  | None => False

--| Without `key` (the same map if it isn't there).
@[noReceiver]
def Map.Raw.remove [auto ord: Ord k] (key: k) (m: Map.Raw k v): Map.Raw k v := {
  tree = Map.Tree.remove key m.tree,
  ordered = Map.Tree.removeWithin key None None m.tree m.ordered,
  sized = Map.Tree.removeSized key m.tree m.sized,
  balanced = Map.Tree.removeBalanced key m.tree m.sized m.balanced
}

--| The value at `key` changed by `f`, which sees `None` when there's none
--| and removes the entry by returning `None`.
@[noReceiver]
def Map.Raw.alter [auto ord: Ord k] (f: Option v → Option v) (key: k) (m: Map.Raw k v): Map.Raw k v :=
  match f (Map.Raw.get key m) with
    | None => Map.Raw.remove key m
    | Some value => Map.Raw.insert key value m

--| The value at `key` changed by `f`, if there is one.
@[noReceiver]
def Map.Raw.adjust [auto ord: Ord k] (f: v → v) (key: k) (m: Map.Raw k v): Map.Raw k v := match Map.Raw.get key m with
  | None => m
  | Some old => Map.Raw.insert key (f old) m

--| The number of entries, O(1).
def Map.Raw.size (m: Map.Raw k v [ord := o]): Nat := Map.Tree.size m.tree

--| Whether the raw map has no entries.
def Map.Raw.isEmpty (m: Map.Raw k v [ord := o]): Bool := Nat.equal (Map.Raw.size m) 0

--| Every raw map's tree is at most `3 * log2 (size + 1) + 2` levels deep,
--| whichever tree represents the map: so `get`, `insert` and `remove` walk
--| O(log n) nodes.
theorem Map.Raw.heightLog ∀ (m: Map.Raw k v [ord := o]):
    Map.Tree.height m.tree ≤ 3 * Nat.log2 (Map.Raw.size m + 1) + 2 :=
  Map.Tree.heightLog m.tree m.sized m.balanced

--| The entries, in key order.
def Map.Raw.toList (m: Map.Raw k v [ord := o]): List (k, v) := Map.Tree.toListOnto m.tree []

--| The keys, in order.
def Map.Raw.keys (m: Map.Raw k v [ord := o]): List k := List.map (Map.Raw.toList m) Pair.fst

--| The values, in the order of their keys.
def Map.Raw.values (m: Map.Raw k v [ord := o]): List v := List.map (Map.Raw.toList m) Pair.snd

--| A map of the pairs; a later pair's value replaces an earlier one's.
def Map.Raw.fromList [auto ord: Ord k] (xs: List (k, v)): Map.Raw k v :=
  List.foldLeft xs Map.Raw.empty (m entry => Map.Raw.insert entry.fst entry.snd m)

--| Left fold over the entries in key order: `f (f z k1 v1) k2 v2`.
@[noReceiver]
def Map.Raw.foldLeft (f: b → k → v → b) (z: b) (m: Map.Raw k v [ord := o]): b := Map.Tree.foldLeft f z m.tree

--| Whether some entry satisfies `p`, stopping at the first that does ([`Map.Raw.anyToList`]).
@[noReceiver]
def Map.Raw.any (p: k → v → Bool) (m: Map.Raw k v [ord := o]): Bool := Map.Tree.any p m.tree

--| Whether every entry satisfies `p`, stopping at the first that doesn't ([`Map.Raw.allToList`]).
@[noReceiver]
def Map.Raw.all (p: k → v → Bool) (m: Map.Raw k v [ord := o]): Bool := Map.Tree.all p m.tree

--| The first entry for which `p` holds ([`Map.Raw.findToList`]).
@[noReceiver]
def Map.Raw.find (p: k → v → Bool) (m: Map.Raw k v [ord := o]): Option (k, v) := Map.Tree.find p m.tree

--| The first `Some` that `f` gives over the entries ([`Map.Raw.findMapToList`]).
@[noReceiver]
def Map.Raw.findMap (f: k → v → Option b) (m: Map.Raw k v [ord := o]): Option b := Map.Tree.findMap f m.tree

--| Every value changed by `f`; the keys stay.
@[noReceiver]
def Map.Raw.map (f: v → w) (m: Map.Raw k v [ord := o]): Map.Raw k w [ord := o] := {
  tree = Map.Tree.map f m.tree,
  ordered = Map.Tree.mapWithin o f None None m.tree m.ordered,
  sized = Map.Tree.mapSized f m.tree m.sized,
  balanced = Map.Tree.mapBalanced f m.tree m.balanced
}

--| Every value changed by `f`, which also sees its key; the keys stay.
@[noReceiver]
def Map.Raw.mapWithKey (f: k → v → w) (m: Map.Raw k v [ord := o]): Map.Raw k w [ord := o] := {
  tree = Map.Tree.mapWithKey f m.tree,
  ordered = Map.Tree.mapWithKeyWithin o f None None m.tree m.ordered,
  sized = Map.Tree.mapWithKeySized f m.tree m.sized,
  balanced = Map.Tree.mapWithKeyBalanced f m.tree m.balanced
}

--| The entry with the smallest key, O(log n).
def Map.Raw.min (m: Map.Raw k v [ord := o]): Option (k, v) := Map.Tree.minOr None m.tree

--| The entry with the largest key, O(log n).
def Map.Raw.max (m: Map.Raw k v [ord := o]): Option (k, v) := Map.Tree.maxOr None m.tree

--| `popMin` given the tree's `popMin` and its equation.
def Map.Raw.popMinFrom (m: Map.Raw k v [ord := o]):
    (popped: Option ((k, v), Map.Tree k v)) → Map.Tree.popMin m.tree = popped → Option ((k, v), Map.Raw k v [ord := o])
  | None, _ => None
  | Some (smallest, rest), found => Some (
    smallest,
    {
      tree = rest,
      ordered = Map.Tree.popMinOrdered o m.tree smallest rest m.ordered found,
      sized = Map.Tree.popMinSized m.tree smallest rest m.sized found,
      balanced = Map.Tree.popMinBalanced m.tree smallest rest m.sized m.balanced found
    }
  )

--| The smallest entry and the map without it, in one walk.
def Map.Raw.popMin (m: Map.Raw k v [ord := o]): Option ((k, v), Map.Raw k v [ord := o]) :=
  Map.Raw.popMinFrom m (Map.Tree.popMin m.tree) byComputing

--| The entry with the largest key below `key` (strictly), O(log n).
@[noReceiver]
def Map.Raw.below [auto ord: Ord k] (key: k) (m: Map.Raw k v): Option (k, v) := Map.Tree.nearestBelow key None m.tree

--| The entry with the smallest key above `key` (strictly), O(log n).
@[noReceiver]
def Map.Raw.above [auto ord: Ord k] (key: k) (m: Map.Raw k v): Option (k, v) := Map.Tree.nearestAbove key None m.tree

-- What `get` says about `insert`, whatever the map was.

theorem Map.Raw.getEmpty ∀ [auto ord: Ord k] (key: k): Map.Raw.get key (Map.Raw.empty: Map.Raw k v) = None :=
  byComputing

theorem Map.Raw.getInsert ∀ [auto ord: Ord k] (key: k) (value: v) (m: Map.Raw k v):
    Map.Raw.get key (Map.Raw.insert key value m) = Some value :=
  Eq.trans
    (Map.Tree.getInsertWith (new old => new) key value None None m.tree Trivial Trivial m.ordered)
    (Eq.cong Some (Map.Tree.combineFirst value (Map.Raw.get key m)))

theorem Map.Raw.getInsertOther ∀ [auto ord: Ord k] (key: k) (value: v) (other: k)
    (ne: other ≠ key) (m: Map.Raw k v):
    Map.Raw.get other (Map.Raw.insert key value m) = Map.Raw.get other m :=
  Map.Tree.getInsertWithOther (new old => new) key value other ne None None m.tree Trivial Trivial m.ordered

theorem Map.Raw.getInsertWith ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (m: Map.Raw k v):
    Map.Raw.get key (Map.Raw.insertWith f key value m) = Some (Map.Tree.combine f value (Map.Raw.get key m)) :=
  Map.Tree.getInsertWith f key value None None m.tree Trivial Trivial m.ordered

theorem Map.Raw.getInsertWithOther ∀ [auto ord: Ord k] (f: v → v → v) (key: k) (value: v) (other: k)
    (ne: other ≠ key) (m: Map.Raw k v):
    Map.Raw.get other (Map.Raw.insertWith f key value m) = Map.Raw.get other m :=
  Map.Tree.getInsertWithOther f key value other ne None None m.tree Trivial Trivial m.ordered

--| What `get` says about `map`: it finds what it did, with `f` applied.
-- (The tree's keys stay where they are, so the proof needs no ordering facts.)
theorem Map.Tree.getMap ∀ [auto ord: Ord k] (t: Map.Tree k v) (key: k) (f: v → w):
    Map.Tree.get key (Map.Tree.map f t) = Option.map (Map.Tree.get key t) f :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      match e: Ord.compare key kk with
        | Less => Map.Tree.getMap l key f
        | Equal => byComputing
        | Greater => Map.Tree.getMap r key f

theorem Map.Raw.getMap ∀ [auto ord: Ord k] (m: Map.Raw k v) (key: k) (f: v → w):
    Map.Raw.get key (Map.Raw.map f m) = Option.map (Map.Raw.get key m) f :=
  Map.Tree.getMap m.tree key f

theorem Map.Tree.getMapWithKey ∀ [auto ord: Ord k] (t: Map.Tree k v) (key: k) (f: k → v → w):
    Map.Tree.get key (Map.Tree.mapWithKey f t) = Option.map (Map.Tree.get key t) (f key) :=
  match t with
    | Tip => byComputing
    | Bin s l kk vv r =>
      match e: Ord.compare key kk with
        | Less => Map.Tree.getMapWithKey l key f
        | Equal => rewrite ord.equal key kk e
        | Greater => Map.Tree.getMapWithKey r key f

theorem Map.Raw.getMapWithKey ∀ [auto ord: Ord k] (m: Map.Raw k v) (key: k) (f: k → v → w):
    Map.Raw.get key (Map.Raw.mapWithKey f m) = Option.map (Map.Raw.get key m) (f key) :=
  Map.Tree.getMapWithKey m.tree key f

--| The value of the last pair with that key, which is what `fromList` keeps.
def Map.lookupLast [auto ord: Ord k] (key: k): (entries: List (k, v)) → Option v
  | [] => None
  | [(kk, vv), ..rest] =>
    match Map.lookupLast key rest with
      | Some x => Some x
      | None =>
        Ord.compare key kk
          |> match some
            | Equal => vv

--| Adding the pairs to any map: the last pair with the key wins, and if there is none, the map's value stays.
theorem Map.Raw.getFoldInsert ∀ [auto ord: Ord k] (m: Map.Raw k v) (key: k) (xs: List (k, v)):
    Map.Raw.get key (List.foldLeft xs m (acc entry => Map.Raw.insert entry.fst entry.snd acc))
      = Map.Tree.orElse (Map.lookupLast key xs) (Map.Raw.get key m) :=
  match xs with
    | [] => byComputing
    | [(kk, vv), ..rest] =>
      rewrite Map.Raw.getFoldInsert (Map.Raw.insert kk vv m) key rest then
        match found: Map.lookupLast key rest with
          | Some x => byComputing
          | None =>
            match e: Ord.compare key kk with
              | Less =>
                rewrite Map.Raw.getInsertOther kk vv key
                  (x => Ordering.lessNotEqual (Eq.trans e.flipped (rewrite x then Ord.compareSelf kk)))
                  m
              | Equal => rewrite ord.equal key kk e, Map.Raw.getInsert kk vv m
              | Greater =>
                rewrite Map.Raw.getInsertOther kk vv key
                  (x => Ordering.greaterNotEqual (Eq.trans e.flipped (rewrite x then Ord.compareSelf kk)))
                  m

--| What `get` says about `fromList`.
theorem Map.Raw.getFromList ∀ [auto ord: Ord k] (key: k) (xs: List (k, v)):
    Map.Raw.get key (Map.Raw.fromList xs) = Map.lookupLast key xs :=
  Eq.trans (Map.Raw.getFoldInsert Map.Raw.empty key xs) (Map.Tree.orElseNone (Map.lookupLast key xs))

--| A small raw map for the tests below: 1, 2 and 3 to "a", "b" and "c".
def Map.Raw.example: Map.Raw Nat Text := Map.Raw.fromList [(3, "c"), (1, "a"), (2, "b")]

test "raw map: toList is in key order" := Map.Raw.toList Map.Raw.example == [(1, "a"), (2, "b"), (3, "c")]
test "raw map: get" := Map.Raw.get 2 Map.Raw.example == Some "b" ∧ Map.Raw.get 4 Map.Raw.example == None
test "raw map: getOr" := Map.Raw.getOr Map.Raw.example 4 "?" == "?"
test "raw map: contains" := Map.Raw.contains 1 Map.Raw.example ∧ ¬(Map.Raw.contains 0 Map.Raw.example)
test "raw map: insert replaces" :=
  Map.Raw.toList (Map.Raw.insert 2 "B" Map.Raw.example) == [(1, "a"), (2, "B"), (3, "c")]
test "raw map: insertWith counts" :=
  Map.Raw.toList (List.foldLeft ['b', 'a', 'b'] Map.Raw.empty (m c => Map.Raw.insertWith Nat.add c 1 m))
    == [('a', 1), ('b', 2)]
test "raw map: remove" :=
  Map.Raw.toList (Map.Raw.remove 2 Map.Raw.example) == [(1, "a"), (3, "c")]
    ∧ Map.Raw.size (Map.Raw.remove 9 Map.Raw.example) == 3
test "raw map: alter" :=
  Map.Raw.toList (Map.Raw.alter (old => None) 1 (Map.Raw.alter (old => Some "d") 4 Map.Raw.example))
    == [(2, "b"), (3, "c"), (4, "d")]
test "raw map: adjust" := Map.Raw.get 3 (Map.Raw.adjust (t => Text.append t "!") 3 Map.Raw.example) == Some "c!"
test "raw map: size" := Map.Raw.size Map.Raw.example == 3 ∧ Map.Raw.isEmpty (Map.Raw.empty: Map.Raw Nat Nat)
test "raw map: keys and values" :=
  Map.Raw.keys Map.Raw.example == [1, 2, 3] ∧ Map.Raw.values Map.Raw.example == ["a", "b", "c"]
test "raw map: fromList, later wins" := Map.Raw.toList (Map.Raw.fromList [(1, 1), (1, 2)]) == [(1, 2)]
test "raw map: foldLeft" := Map.Raw.foldLeft (acc key t => acc + key) 0 Map.Raw.example == 6
test "raw map: map" := Map.Raw.values (Map.Raw.map Text.length Map.Raw.example) == [1, 1, 1]
test "raw map: get after map" :=
  Map.Raw.get 2 (Map.Raw.map Text.length Map.Raw.example) == Some 1
    ∧ Map.Raw.get 4 (Map.Raw.map Text.length Map.Raw.example) == None
test "raw map: lookupLast, later wins" :=
  Map.lookupLast 1 [(1, "a"), (2, "b"), (1, "c")] == Some "c" ∧ Map.lookupLast 3 [(1, "a")] == None
