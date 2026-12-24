--| `Vec a n`: lists of exactly n elements, as an indexed data type (Agda's
--| `Vec`, Idris's `Vect`). Matching `VCons` tells the checker the length is a
--| successor, so `head` needs no default and `zipWith` needs no arm for
--| vectors of different lengths. Indexing is by `Fin n` (`Vec.get`), or by a
--| `Nat` with a proof that it is in range (`Vec.getLt`). The lemmas connect a
--| vector to its `toList`, so the list lemmas apply to it, and give `get` of
--| each operation.
-- docs/proposals/vec.md.

--| A list of exactly n elements, the length in its type: `VCons 1 (VCons 2 VNil)` is a `Vec Nat 2`.
type Vec (a: Type): Nat → Type =
  | VNil: Vec a 0
  | VCons (x: a) (xs: Vec a n): Vec a (Succ n)

--| The length, which the type already says.
def Vec.length (v: Vec a n): Nat := n

--| The first element of a vector that has one: no default is needed.
def Vec.head: (xs: Vec a (Succ n)) → a
  | [x, ..(_)] => x

--| A non-empty vector without its first element, one shorter.
def Vec.tail: (xs: Vec a (Succ n)) → Vec a n
  | [_, ..xs] => xs

--| The first element, or `fallback` if there is none: for a look ahead along a
--| vector of unknown length.
def Vec.headOr: (xs: Vec a n) → (fallback: a) → a
  | [], fallback => fallback
  | [x, ..(_)], _ => x

--| `n` copies of `x`.
def Vec.replicate: (n: Nat) → (x: a) → Vec a n
  | Zero, _ => []
  | Succ k, x => [x, ..Vec.replicate k x]

--| A vector from a function of the position: `Vec.tabulate 3 f` is
--| `[f 0, f 1, f 2]` (Lean's `Vector.ofFn`, Agda's `tabulate`). The position
--| is a `Fin n`, as `Vec.get` takes, so `Vec.get (Vec.tabulate n f) i` is
--| `f i`; `Fin.toNat` gives its number.
def Vec.tabulate: (n: Nat) → (f: Fin n → a) → Vec a n
  | Zero, _ => []
  | Succ k, f => [f FZero, ..Vec.tabulate k (i => f (FSucc i))]

--| `f` on each element, in order, keeping the length ([`Vec.toListMap`], [`Vec.getMap`]).
def Vec.map: (xs: Vec a n) → (f: a → {e} b) → {e} Vec b n
  | [], _ => []
  | [x, ..xs], f => [f x, ..Vec.map xs f]

--| `f` of the elements of two vectors of the same length, position by position.
def Vec.zipWith: (xs: Vec a n) → (ys: Vec b n) → (f: a → b → c) → Vec c n
  | [], [], _ => []
  | [x, ..xs], [y, ..ys], f => [f x y, ..Vec.zipWith xs ys f]

--| `f` of the elements of three vectors of the same length, position by position.
def Vec.zipWith3: (xs: Vec a n) → (ys: Vec b n) → (zs: Vec c n) → (f: a → b → c → d) → Vec d n
  | [], [], [], _ => []
  | [x, ..xs], [y, ..ys], [z, ..zs], f => [f x y z, ..Vec.zipWith3 xs ys zs f]

--| Left fold, tail-recursive: `Vec.foldLeft [x, y] initial f` is `f (f initial x) y`.
@[tailrec]
def Vec.foldLeft: (xs: Vec a n) → (initial: b) → (f: b → a → b) → b
  | [], initial, _ => initial
  | [x, ..xs], initial, f => Vec.foldLeft xs (f initial x) f

--| The sum of a vector of numbers.
def Vec.sum (v: Vec Nat n): Nat := Vec.foldLeft v 0 Nat.add

--| The sum of `f` over the elements, as `List.sumBy`.
def Vec.sumBy (v: Vec a n) (f: a → Nat): Nat := Vec.foldLeft v 0 (acc x => acc + f x)

--| How many elements satisfy `p`, as `List.count`.
def Vec.count (v: Vec a n) (p: a → Bool): Nat := Vec.foldLeft v 0 (k x => Nat.succIf k (p x))

--| The elements as a list, of length n ([`Vec.lengthToList`]).
def Vec.toList: (xs: Vec a n) → List a
  | [] => []
  | [x, ..xs] => [x, ..Vec.toList xs]

--| A vector lists its elements: `Vec.toList`.
instance Vec.instToList: ToList (Vec a n) a := { toList = Vec.toList }

--| A list as a vector of its length, given the length: each `VCons`'s length
--| `n` is a number already computed.
-- (Building `VCons x (fromList xs)` against the type `Vec a (List.length (Cons
-- x xs))` would compute `List.length xs` at every element where the length is
-- stored (the reference evaluator, JS), which is quadratic: indexed-families.md
-- §8.1.)
def Vec.fromListN: (n: Nat) → (xs: List a) → (lengthEq: List.length xs = n) → Vec a n
  | Zero, [], _ => []
  | Succ k, [x, ..xs], ok => VCons [n := k] x (Vec.fromListN k xs (Nat.succInjective ok))
  | Zero, [_, ..xs], ok => Void.absurd (Nat.succNotZero (List.length xs) ok)
  | Succ k, [], ok => Void.absurd (Nat.zeroNotSucc k ok)

--| A list as a vector of its length.
def Vec.fromList (xs: List a): Vec a (List.length xs) := Vec.fromListN (List.length xs) xs byComputing

--| The list as a vector of length n, given whether its length is n.
def Vec.ofListDec (n: Nat) (xs: List a) (isLength: Decidable (List.length xs = n)): Option (Vec a n) :=
  Decidable.elim isLength (ok => Some (Vec.fromListN n xs ok)) (r => None)

--| The list as a vector of length n, or `None` if its length isn't n. Two
--| loops, `List.length` then `Vec.fromListN`, so stack-safe on long lists.
def Vec.ofList (n: Nat) (xs: List a): Option (Vec a n) := Vec.ofListDec n xs (Nat.decEq (List.length xs) n)

--| `f` of every element, or `None` if any is `None`: parsing a vector of
--| lines into a vector of rows of a fixed width. A loop into a list, then
--| `Vec.ofList`, so stack-safe on long vectors; [`Vec.traverseOptionVCons`] is
--| its step.
def Vec.traverseOption (v: Vec a n) (f: a → Option b): Option (Vec b n) :=
  Option.flatMap (Vec.traverseOptionLoop f [] v) (Vec.ofList n)

--| The loop of `Vec.traverseOption`: `done` holds the values so far, last
--| first. It stops at the first `None`.
@[noReceiver]
@[tailrec]
def Vec.traverseOptionLoop (f: a → Option b) (done: List b): (xs: Vec a k) → Option (List b)
  | [] => Some (List.reverseOnto done [])
  | [x, ..xs] =>
    match f x with
      | Some y => Vec.traverseOptionLoop f [y, ..done] xs
      | None => None

--| The element at a position.
@[tailrec]
def Vec.get: (xs: Vec a n) → (i: Fin n) → a
  | [x, ..(_)], FZero => x
  | [_, ..xs], FSucc i => Vec.get xs i

--| The element at a `Nat` index in range: `Vec.getLt v 2` when `v` is known
--| to be longer than 2, or with the proof passed by name.
def Vec.getLt (v: Vec a n) (i: Nat) [auto ok: i < n]: a := Vec.get v (Fin.ofNatLt n i ok)

--| The element at a `Nat` index, or `fallback` past the end: `Vec.getOr [7, 8] 1 0`
--| is 8 and `Vec.getOr [7, 8] 5 0` is 0. No proof that the index is in range,
--| so a proof about one column of a grid can read every row at it. It is
--| `List.getOr` of the `toList`; the lemmas below give it for each operation.
def Vec.getOr (v: Vec a n) (i: Nat) (fallback: a): a := List.getOr (Vec.toList v) i fallback

--| Whether some element satisfies `p`.
@[tailrec]
def Vec.any: (xs: Vec a n) → (p: a → Bool) → Bool
  | [], _ => False
  | [x, ..xs], p => p x ∨ Vec.any xs p

--| The elements of `u`, then those of `v`: `[..u, ..v]` where a `Vec` is
--| expected. The length is `n + m` with `u`'s first, as `+` recurses on its
--| first argument, so it computes as `u` is taken apart: appending to
--| `VCons x u` has length `Succ (n + m)`. A length written the other way
--| round, `m + n`, is equal only by `Nat.addComm`: see `Vec.cast`.
def Vec.append: (u: Vec a n) → (v: Vec a m) → Vec a (n + m)
  | [], v => v
  | [x, ..xs], v => [x, ..Vec.append xs v]

--| `v` with `x` added at the end: `[..v, x]`. Costs the length of `v`.
def Vec.snoc (v: Vec a n) (x: a): Vec a (Succ n) := [..v, x]

--| `v` as a vector of a length proved equal to its own, such as `m + n` for
--| `n + m` (`v.cast (Nat.addComm n m)`), where the two don't compute to
--| the same number. Its elements are `v`'s (`Vec.toListCast`).
def Vec.cast (v: Vec a n) (h: n = m): Vec a m := J (k e => Vec a k) v h

-- Lemmas: `toList`.

theorem Vec.lengthToList ∀ (v: Vec a n): List.length (Vec.toList v) = n := match v with
  | [] => byComputing
  | [x, ..xs] => Eq.cong Succ (Vec.lengthToList xs)

--| Vectors with the same list are equal (so `Vec.toList u == Vec.toList v`
--| decides `u = v`).
theorem Vec.toListInjective ∀ (u v: Vec a n) (h: Vec.toList u = Vec.toList v): u = v := match u, v with
  | [], [] => byComputing
  | [x, ..xs], [y, ..ys] =>
    Eq.trans
      (Eq.cong (z => VCons z xs) (Eq.cong (.headOr x) h))
      (Eq.cong (VCons y) (Vec.toListInjective xs ys (Eq.cong List.tailOf h)))

--| `==` on vectors: they're equal exactly when their lists are.
-- A library file may declare instances for its own types: they're loaded with
-- the type, so they're there wherever a vector is
-- (docs/proposals/interfaces.md, "As built (stage 2)").
instance Vec.instDecEq [auto decEq: DecEq a]: DecEq (Vec a n) := {
  decide = u v =>
    if h: Vec.toList u = Vec.toList v then Decidable.yes (Vec.toListInjective u v h)
    else Decidable.no (e => h (Eq.cong Vec.toList e))
}

--| Vectors in order: lexicographic, as their lists (`List.instOrd`).
instance Vec.instOrd [auto ord: Ord a]: Ord (Vec a n) := Ord.byKey Vec.toList Vec.toListInjective

theorem Vec.toListFromListN ∀ (n: Nat) (xs: List a) (ok: List.length xs = n): Vec.toList (Vec.fromListN n xs ok) = xs :=
  match n, xs with
    | Zero, [] => byComputing
    | Succ k, [x, ..xs] => Eq.cong (Cons x) (Vec.toListFromListN k xs (Nat.succInjective ok))

theorem Vec.toListFromList ∀ (xs: List a): Vec.toList (Vec.fromList xs) = xs :=
  Vec.toListFromListN (List.length xs) xs byComputing

theorem Vec.ofListCons ∀ (x y: a) (ys: Vec a k) (m: Option (Vec a k))
    (h: Option.map m (rest => VCons x rest) = Some (VCons y ys)):
    (x = y) ∧ (m = Some ys) :=
  match m with
    | Some w =>
      let e := Eq.cong (.getOrElse [x, ..w]) h
      Both (Eq.cong Vec.head e) (Eq.cong Some (Eq.cong Vec.tail e))

theorem Vec.ofListDecToList ∀ (n: Nat) (xs: List a)
    (v: Vec a n)
    (d: Decidable (List.length xs = n))
    (h: Vec.ofListDec n xs d = Some v):
    Vec.toList v = xs :=
  match d with
    | { holds = True, sound = s, complete = c } =>
      Eq.trans
        (Eq.cong Vec.toList (Eq.flipped (Eq.cong (.getOrElse (Vec.fromListN n xs (s byComputing))) h)))
        (Vec.toListFromListN n xs (s byComputing))

--| What `ofList` accepts is the list it was given.
theorem Vec.ofListToList ∀ (n: Nat) (xs: List a) (v: Vec a n) (h: Vec.ofList n xs = Some v): Vec.toList v = xs :=
  Vec.ofListDecToList n xs v (Nat.decEq (List.length xs) n) h

theorem Vec.toListReplicate ∀ (x: a) (n: Nat): Vec.toList (Vec.replicate n x) = List.replicate n x := match n with
  | Zero => byComputing
  | Succ k => Eq.cong (Cons x) (Vec.toListReplicate x k)

theorem Vec.toListMap ∀ (v: Vec a n) (f: a → b): Vec.toList (Vec.map v f) = List.map (Vec.toList v) f := match v with
  | [] => byComputing
  | [x, ..xs] => Eq.cong (Cons (f x)) (Vec.toListMap xs f)

theorem Vec.toListZipWith ∀ (u: Vec a n) (v: Vec b n) (f: a → b → c):
    Vec.toList (Vec.zipWith u v f) = List.zipWith (Vec.toList u) (Vec.toList v) f :=
  match u, v with
    | [], [] => byComputing
    | [x, ..xs], [y, ..ys] => Eq.cong (Cons (f x y)) (Vec.toListZipWith xs ys f)

theorem Vec.toListZipWith3 ∀ (u: Vec a n) (v: Vec b n) (w: Vec c n) (f: a → b → c → d):
    Vec.toList (Vec.zipWith3 u v w f) = List.zipWith3 (Vec.toList u) (Vec.toList v) (Vec.toList w) f :=
  match u, v, w with
    | [], [], [] => byComputing
    | [x, ..xs], [y, ..ys], [z, ..zs] => Eq.cong (Cons (f x y z)) (Vec.toListZipWith3 xs ys zs f)

theorem Vec.foldLeftToList ∀ (v: Vec a n) (z: b) (f: b → a → b):
    Vec.foldLeft v z f = List.foldLeft (Vec.toList v) z f :=
  match v with
    | [] => byComputing
    | [x, ..xs] => Vec.foldLeftToList xs (f z x) f

theorem Vec.sumByToList ∀ (v: Vec a n) (f: a → Nat): Vec.sumBy v f = List.sumBy (Vec.toList v) f :=
  Vec.foldLeftToList v 0 (acc x => acc + f x)

theorem Vec.sumToList ∀ (v: Vec Nat n): Vec.sum v = List.sum (Vec.toList v) := Vec.foldLeftToList v 0 Nat.add

--| The proof of the length doesn't matter.
theorem Vec.fromListNProofs ∀ (n: Nat) (xs: List a)
    (p q: List.length xs = n):
    Vec.fromListN n xs p = Vec.fromListN n xs q :=
  Vec.toListInjective
    (Vec.fromListN n xs p)
    (Vec.fromListN n xs q)
    (Eq.trans (Vec.toListFromListN n xs p) (Vec.toListFromListN n xs q).flipped)

theorem Vec.ofListDecSucc ∀ (y: a) (zs: List a) (k: Nat)
    (d: Decidable (List.length zs = k))
    (d2: Decidable (List.length [y, ..zs] = Succ k)):
    Vec.ofListDec (Succ k) [y, ..zs] d2 = Option.map (Vec.ofListDec k zs d) (ys => VCons y ys) :=
  match d, d2 with
    | { holds = True, sound = s, complete = c }, { holds = True, sound = s2, complete = c2 } =>
      Eq.cong Some (Eq.cong (VCons y) (Vec.fromListNProofs k zs (Nat.succInjective (s2 byComputing)) (s byComputing)))
    | { holds = True, sound = s, complete = c }, { holds = False, sound = s2, complete = c2 } =>
      Void.impossible (Bool.falseNotTrue (c2 (Eq.cong Succ (s byComputing))))
    | { holds = False, sound = s, complete = c }, { holds = True, sound = s2, complete = c2 } =>
      Void.impossible (Bool.falseNotTrue (c (Nat.succInjective (s2 byComputing))))
    | { holds = False, sound = s, complete = c }, { holds = False, sound = s2, complete = c2 } => byComputing

--| `ofList` of a list one longer: its tail's vector, with the head in front.
theorem Vec.ofListSucc ∀ (y: a) (zs: List a) (k: Nat):
    Vec.ofList (Succ k) [y, ..zs] = Option.map (Vec.ofList k zs) (ys => VCons y ys) :=
  Vec.ofListDecSucc y zs k (Nat.decEq (List.length zs) k) (Nat.decEq (List.length [y, ..zs]) (Succ k))

--| The values done so far go in front of what the rest gives.
theorem Vec.traverseOptionLoopDone ∀ (f: a → Option b) (v: Vec a k) (done: List b):
    Vec.traverseOptionLoop f done v = Option.map (Vec.traverseOptionLoop f [] v) (ys => List.reverseOnto done ys) :=
  match v with
    | [] => byComputing
    | [x, ..xs] =>
      match e: f x with
        | Some y =>
          rewrite Vec.traverseOptionLoopDone f xs [y, ..done],
              Vec.traverseOptionLoopDone f xs [y],
              Option.mapMap
                (ys => List.reverseOnto [y] ys)
                (ys => List.reverseOnto done ys)
                (Vec.traverseOptionLoop f [] xs)
        | None => byComputing

theorem Vec.traverseOptionStep ∀ (y: b) (k: Nat) (m: Option (List b)):
    Option.flatMap (Option.map m (ys => List.reverseOnto [y] ys)) (Vec.ofList (Succ k))
      = Option.map (Option.flatMap m (Vec.ofList k)) (ys => VCons y ys) :=
  match m with
    | None => byComputing
    | Some zs => Vec.ofListSucc y zs k

--| The step of `traverseOption`, which the loop form hides.
theorem Vec.traverseOptionVCons ∀ (f: a → Option b) (x: a) (xs: Vec a k):
    Vec.traverseOption (VCons x xs) f
      = Option.flatMap (f x) (y => Option.map (Vec.traverseOption xs f) (ys => VCons y ys)) :=
  match e: f x with
    | Some y =>
      rewrite Vec.traverseOptionLoopDone f xs [y] then Vec.traverseOptionStep y k (Vec.traverseOptionLoop f [] xs)
    | None => byComputing

--| What `traverseOption` accepts is `f` of each element.
theorem Vec.traverseOptionCons ∀ (f: a → Option b) (x: a) (xs: Vec a n) (y: b) (ys: Vec b n) (m: Option b)
    (e: f x = m)
    (h: Vec.traverseOption (VCons x xs) f = Some (VCons y ys)):
    (f x = Some y) ∧ (Vec.traverseOption xs f = Some ys) :=
  match m with
    | None =>
      Void.impossible
        (Option.noneNotSome
          (VCons y ys)
          (calc Option.flatMap None (z => Option.map (Vec.traverseOption xs f) (zs => VCons z zs))
            _ = Option.flatMap (f x) (z => Option.map (Vec.traverseOption xs f) (zs => [z, ..zs])) :=
              Eq.cong (.flatMap (z => Option.map (Vec.traverseOption xs f) (zs => VCons z zs))) e.flipped
            _ = Vec.traverseOption [x, ..xs] f := (Vec.traverseOptionVCons f x xs).flipped
            _ = Some [y, ..ys] := h))
    | Some z =>
      let parts :=
        Vec.ofListCons z y ys
          (Vec.traverseOption xs f)
          (calc Option.flatMap (Some z) (w => Option.map (Vec.traverseOption xs f) (zs => VCons w zs))
            _ = Option.flatMap (f x) (w => Option.map (Vec.traverseOption xs f) (zs => [w, ..zs])) :=
              Eq.cong (.flatMap (w => Option.map (Vec.traverseOption xs f) (zs => VCons w zs))) e.flipped
            _ = Vec.traverseOption [x, ..xs] f := (Vec.traverseOptionVCons f x xs).flipped
            _ = Some [y, ..ys] := h)
      Both (Eq.trans e (Eq.cong Some parts.left)) parts.right

theorem Vec.traverseOptionGet ∀ (f: a → Option b):
    ∀ (v: Vec a n) (out: Vec b n) => Vec.traverseOption v f = Some out
      → ∀ (i: Fin n) => f (Vec.get v i) = Some (Vec.get out i)
  | [x, ..xs], [y, ..ys], h, FZero => And.left (Vec.traverseOptionCons f x xs y ys (f x) byComputing h)
  | [x, ..xs], [y, ..ys], h, FSucc i =>
    Vec.traverseOptionGet f xs ys (And.right (Vec.traverseOptionCons f x xs y ys (f x) byComputing h)) i

-- Lemmas: `append`, `snoc` and `cast`. An append's list is the lists'
-- append, so the list lemmas apply to it; equations whose sides have lengths
-- equal only by a theorem (`appendAssoc`) put a `cast` on one side.

--| An append's list is the two lists appended.
theorem Vec.toListAppend ∀ (u: Vec a n) (v: Vec a m):
    Vec.toList (Vec.append u v) = List.append (Vec.toList u) (Vec.toList v) :=
  match u with
    | [] => byComputing
    | [x, ..xs] => Eq.cong (Cons x) (Vec.toListAppend xs v)

--| `snoc`'s list is the list with `x` at the end.
theorem Vec.toListSnoc ∀ (v: Vec a n) (x: a): Vec.toList (Vec.snoc v x) = List.append (Vec.toList v) [x] :=
  Vec.toListAppend v [x]

--| An append's length is the sum of the lengths.
theorem Vec.lengthAppend ∀ (u: Vec a n) (v: Vec a m): Vec.length (Vec.append u v) = Vec.length u + Vec.length v :=
  byComputing

--| An append's list has the sum of the lengths.
theorem Vec.lengthToListAppend ∀ (u: Vec a n) (v: Vec a m): List.length (Vec.toList [..u, ..v]) = n + m :=
  Vec.lengthToList [..u, ..v]

--| Appending nothing in front changes nothing.
theorem Vec.nilAppend ∀ (v: Vec a n): Vec.append VNil v = v := byComputing

--| Appending nothing at the end changes nothing (the length `n + 0` is `n`
--| by computation, so no cast is needed).
theorem Vec.appendNil ∀ (v: Vec a n): Vec.append v VNil = v := match v with
  | [] => byComputing
  | [x, ..xs] => Eq.cong (VCons x) (Vec.appendNil xs)

--| `append` is associative, up to the cast between the lengths `n + m + k`
--| and `n + (m + k)`.
theorem Vec.appendAssoc ∀ (u: Vec a n) (v: Vec a m) (w: Vec a k):
    ([..[..u, ..v], ..w]: Vec a (n + m + k)) = Vec.cast [..u, ..[..v, ..w]] (Nat.addAssoc n m k).flipped :=
  Vec.toListInjective
    [..Vec.append u v, ..w]
    (Vec.cast [..u, ..v, ..w] (Nat.addAssoc n m k).flipped)
    (calc Vec.toList [..Vec.append u v, ..w]
      _ = List.append (List.append (Vec.toList u) (Vec.toList v)) (Vec.toList w) :=
        rewrite Vec.toListAppend [..u, ..v] w, Vec.toListAppend u v
      _ = List.append (Vec.toList u) (List.append (Vec.toList v) (Vec.toList w)) :=
        List.appendAssoc (Vec.toList u) (Vec.toList v) (Vec.toList w)
      _ = Vec.toList [..u, ..v, ..w] := rewrite Vec.toListAppend u [..v, ..w], Vec.toListAppend v w
      _ = Vec.toList (Vec.cast [..u, ..v, ..w] (Nat.addAssoc n m k).flipped) :=
        Eq.flipped (Vec.toListCast [..u, ..v, ..w] (Nat.addAssoc n m k).flipped))

--| A cast keeps the elements: only the length's form changes.
theorem Vec.toListCast ∀ [n m: Nat] (v: Vec a n) (h: n = m): Vec.toList (Vec.cast v h) = Vec.toList v :=
  J (k e => Vec.toList (Vec.cast v e) = Vec.toList v) byComputing h

--| A cast along an equation of a length with itself is the identity.
theorem Vec.castSelf ∀ (v: Vec a n) (h: n = n): Vec.cast v h = v :=
  Vec.toListInjective (Vec.cast v h) v (Vec.toListCast v h)

--| Below `u`'s length, an append's elements are `u`'s.
theorem Vec.getOrAppendLeft ∀ (u: Vec a n) (v: Vec a m) (i: Nat) (d: a)
    (h: i < n):
    Vec.getOr (Vec.append u v) i d = Vec.getOr u i d :=
  match u, i with
    | [x, ..xs], Zero => byComputing
    | [x, ..xs], Succ i => Vec.getOrAppendLeft xs v i d h

--| From `u`'s length on, an append's elements are `v`'s.
theorem Vec.getOrAppendRight ∀ (u: Vec a n) (v: Vec a m) (i: Nat) (d: a):
    Vec.getOr (Vec.append u v) (n + i) d = Vec.getOr v i d :=
  match u with
    | [] => byComputing
    | [x, ..xs] => Vec.getOrAppendRight xs v i d

--| `snoc`'s last element is `x`.
theorem Vec.getOrSnoc ∀ (v: Vec a n) (x d: a): Vec.getOr (Vec.snoc v x) n d = x := Vec.getOrAppendRight v [x] 0 d

-- Lemmas: `get`.

--| `get` is `List.getOr` on the list, whatever the default.
theorem Vec.getToList ∀ (v: Vec a n) (i: Fin n) (d: a): List.getOr (Vec.toList v) (Fin.toNat i) d = Vec.get v i :=
  match v, i with
    | [x, ..xs], FZero => byComputing
    | [x, ..xs], FSucc i => Vec.getToList xs i d

--| Element `index` of the vector's list is the vector's `get` at that index.
theorem Vec.toListGet ∀ (v: Vec a n) (index: Fin n):
    List.get (Vec.toList v) (Fin.toNat index) = Some (Vec.get v index) :=
  match v, index with
    | [x, ..rest], FZero => byComputing
    | [x, ..rest], FSucc later => Vec.toListGet rest later

--| An index that finds an element of the vector's list is within the length.
theorem Vec.toListGetBound ∀ (v: Vec a n) (index: Nat) (found: a)
    (got: List.get (Vec.toList v) index = Some found):
    index < n :=
  match v, index with
    | [x, ..rest], Zero => arithmetic
    | [x, ..rest], Succ index => arithmetic [Vec.toListGetBound rest index found got]

theorem Vec.getReplicate ∀ (x: a) (n: Nat) (i: Fin n): Vec.get (Vec.replicate n x) i = x := match i with
  | FZero => byComputing
  | FSucc [n := k] i => Vec.getReplicate x k i

theorem Vec.getMap ∀ (v: Vec a n) (i: Fin n) (f: a → b): Vec.get (Vec.map v f) i = f (Vec.get v i) := match v, i with
  | [x, ..xs], FZero => byComputing
  | [x, ..xs], FSucc i => Vec.getMap xs i f

theorem Vec.getZipWith ∀ (u: Vec a n) (v: Vec b n) (i: Fin n) (f: a → b → c):
    Vec.get (Vec.zipWith u v f) i = f (Vec.get u i) (Vec.get v i) :=
  match u, v, i with
    | [x, ..xs], [y, ..ys], FZero => byComputing
    | [x, ..xs], [y, ..ys], FSucc i => Vec.getZipWith xs ys i f

theorem Vec.getZipWith3 ∀ (u: Vec a n) (v: Vec b n) (w: Vec c n) (i: Fin n) (f: a → b → c → d):
    Vec.get (Vec.zipWith3 u v w f) i = f (Vec.get u i) (Vec.get v i) (Vec.get w i) :=
  match u, v, w, i with
    | [x, ..xs], [y, ..ys], [z, ..zs], FZero => byComputing
    | [x, ..xs], [y, ..ys], [z, ..zs], FSucc i => Vec.getZipWith3 xs ys zs i f

theorem Vec.getTabulate ∀ (n: Nat) (f: Fin n → a) (i: Fin n): Vec.get (Vec.tabulate n f) i = f i := match i with
  | FZero => byComputing
  | FSucc [n := k] i => Vec.getTabulate k (j => f (FSucc j)) i

--| `any` is the list's.
theorem Vec.anyToList ∀ (v: Vec a n) (p: a → Bool): Vec.any v p = List.any (Vec.toList v) p := match v with
  | [] => byComputing
  | [x, ..xs] => Eq.cong (t => p x ∨ t) (Vec.anyToList xs p)

--| Vectors that agree at every position are equal.
theorem Vec.ext ∀ (u v: Vec a n) (h: ∀ (i: Fin n) => Vec.get u i = Vec.get v i): u = v := match u, v with
  | [], [] => byComputing
  | [x, ..xs], [y, ..ys] =>
    Eq.trans (Eq.cong (z => VCons z xs) (h FZero)) (Eq.cong (VCons y) (Vec.ext xs ys (i => h (FSucc i))))

-- Lemmas: `getOr`, index i of each operation. The defaults are what the
-- operation makes of the inputs' defaults, so the lemmas hold at every
-- index, past the end too, unless they say `i < n`.

--| In range, `getOr` is `get`, whatever the default.
theorem Vec.getOrGet ∀ (v: Vec a n) (i: Fin n) (d: a): Vec.getOr v (Fin.toNat i) d = Vec.get v i := Vec.getToList v i d

--| Past the end, `getOr` is the default.
theorem Vec.getOrPast ∀ (v: Vec a n) (i: Nat) (d: a) (h: n ≤ i): Vec.getOr v i d = d :=
  List.getOrPast (Vec.toList v) i d (rewrite Vec.lengthToList v then h)

--| Reading something other than the fallback means the index is inside:
--| [`Vec.getOrPast`] the other way round.
theorem Vec.ltOfGetOrNe ∀ (v: Vec a n) (i: Nat) (d: a) (other: Vec.getOr v i d ≠ d): i < n := match inside: i < n with
  | True => inside
  | False => (other (Vec.getOrPast v i d arithmetic)).impossible

--| A map whose function may fail succeeds when it succeeds on every element,
--| with the map of the values it gave: if `f x` gives `k x` for each `x` of
--| `v`, then `v.map f` gives `v.map k`.
--|
--| Proof idea: by induction on the vector; [`Fail.toResultThen`] runs `f`
--| on the first element, then the map over the rest.
theorem Vec.mapFailOk ∀ (f: a → {Fail} b) (k: a → b) (v: Vec a n)
    (each: ∀ (x ∈ v.toList) => Fail.toResult (() => f x) = Ok (k x)):
    Fail.toResult (() => v.map f) = Ok (v.map k) :=
  match v with
    | [] => byComputing
    | [first, ..rest] =>
      rewrite Fail.toResultThen (() => f first) (y => VCons y (rest.map f)),
          each first (Inl byComputing),
          Fail.toResultThen (() => rest.map f) (ys => VCons (k first) ys),
          Vec.mapFailOk f k rest (x member => each x (Inr member))

--| `headOr` is index 0.
theorem Vec.headOrGetOr ∀ (v: Vec a n) (d: a): Vec.headOr v d = Vec.getOr v 0 d := match v with
  | [] | [_, ..(_)] => byComputing

--| Copies of x, read with x as the default, are x everywhere.
theorem Vec.getOrReplicate ∀ (x: a) (n i: Nat): Vec.getOr (Vec.replicate n x) i x = x := match n, i with
  | Zero, i => byComputing
  | Succ k, Zero => byComputing
  | Succ k, Succ i => Vec.getOrReplicate x k i

theorem Vec.getOrMap ∀ (v: Vec a n) (i: Nat) (d: a) (f: a → b): Vec.getOr (Vec.map v f) i (f d) = f (Vec.getOr v i d) :=
  match v, i with
    | [], i => byComputing
    | [x, ..xs], Zero => byComputing
    | [x, ..xs], Succ i => Vec.getOrMap xs i d f

--| `zipWith`, with defaults that `f` maps to the default (`f d1 d2 = d`,
--| often `byComputing`).
theorem Vec.getOrZipWith ∀ (f: a → b → c) (d1: a) (d2: b) (d: c)
    (hd: f d1 d2 = d)
    (u: Vec a n) (v: Vec b n) (i: Nat):
    Vec.getOr (Vec.zipWith u v f) i d = f (Vec.getOr u i d1) (Vec.getOr v i d2) :=
  match u, v, i with
    | [], [], i => hd.flipped
    | [x, ..xs], [y, ..ys], Zero => byComputing
    | [x, ..xs], [y, ..ys], Succ i => Vec.getOrZipWith f d1 d2 d hd xs ys i

--| `zipWith3`, with defaults that `f` maps to the default.
theorem Vec.getOrZipWith3 ∀ (f: a → b → c → r) (d1: a) (d2: b) (d3: c) (d: r)
    (hd: f d1 d2 d3 = d)
    (u: Vec a n) (v: Vec b n) (w: Vec c n) (i: Nat):
    Vec.getOr (Vec.zipWith3 u v w f) i d = f (Vec.getOr u i d1) (Vec.getOr v i d2) (Vec.getOr w i d3) :=
  match u, v, w, i with
    | [], [], [], i => hd.flipped
    | [x, ..xs], [y, ..ys], [z, ..zs], Zero => byComputing
    | [x, ..xs], [y, ..ys], [z, ..zs], Succ i => Vec.getOrZipWith3 f d1 d2 d3 d hd xs ys zs i

--| `tabulate` at an index in range.
theorem Vec.getOrTabulate ∀ (d: a) (n: Nat) (f: Fin n → a) (i: Nat)
    (h: i < n):
    Vec.getOr (Vec.tabulate n f) i d = f (Fin.ofNatLt n i h) :=
  match n, i with
    | Succ k, Zero => byComputing
    | Succ k, Succ i => Vec.getOrTabulate d k (j => f (FSucc j)) i h

--| A sum over the elements is a sum over the indices 0, 1, …, n - 1.
theorem Vec.sumByGetOr ∀ (v: Vec a n) (d: a) (f: a → Nat):
    Vec.sumBy v f = List.sumBy (List.range 0 n) (i => f (Vec.getOr v i d)) :=
  calc Vec.sumBy v f
    _ = List.sumBy (Vec.toList v) f := Vec.sumByToList v f
    _ = List.sumBy (0 ..< List.length (Vec.toList v)) (i => f (Vec.getOr v i d)) := List.sumByGetOr (Vec.toList v) d f
    _ = List.sumBy (0 ..< n) (i => f (Vec.getOr v i d)) := rewrite Vec.lengthToList v

-- Counting lemmas. A count is the list's count, a sum of 1s and 0s, and a
-- count of the indices 0, 1, …, n - 1 whose element satisfies `p`; it is at
-- most n.

theorem Vec.countToList ∀ (v: Vec a n) (p: a → Bool): Vec.count v p = List.count (Vec.toList v) p :=
  Vec.foldLeftToList v 0 (k x => Nat.succIf k (p x))

theorem Vec.countSumBy ∀ (v: Vec a n) (p: a → Bool): Vec.count v p = Vec.sumBy v (x => Bool.toNat (p x)) :=
  rewrite Vec.countToList v p, Vec.sumByToList v (Bool.toNat ∘ p) then List.countSumBy (Vec.toList v) p

theorem Vec.countGetOr ∀ (v: Vec a n) (d: a) (p: a → Bool):
    Vec.count v p = List.count (List.range 0 n) (i => p (Vec.getOr v i d)) :=
  rewrite Vec.countSumBy v p, Vec.sumByGetOr v d (Bool.toNat ∘ p) then
    Eq.flipped (List.countSumBy (0 ..< n) (i => p (Vec.getOr v i d)))

theorem Vec.countLe ∀ (v: Vec a n) (p: a → Bool): Vec.count v p ≤ n := match v with
  | [] => byComputing
  | [x, ..xs] =>
    rewrite Vec.countToList [x, ..xs] p, List.countCons (Vec.toList xs) x p, <- Vec.countToList xs p then
      match p x with
        | True | False => arithmetic [Vec.countLe xs p]

--| Vectors that agree at every index are equal (one default for both).
theorem Vec.extGetOr ∀ (u: Vec a n) (d: a) (v: Vec a n) (h: ∀ (i: Nat) => Vec.getOr u i d = Vec.getOr v i d): u = v :=
  Vec.toListInjective u v
    (List.extGetOr d (Vec.toList u) (Vec.toList v) (rewrite Vec.lengthToList u, Vec.lengthToList v) (i hi => h i))

--| A small vector for the tests below: 1, 2, 3.
def Vec.example: Vec Nat 3 := [1, 2, 3]

theorem Vec.getLtExample: Vec.getLt Vec.example 2 = 3 := byComputing

theorem Vec.getOrExample: Vec.getOr Vec.example 2 0 = 3 := byComputing

test "head and tail" := Vec.head Vec.example == 1 ∧ Vec.head (Vec.tail Vec.example) == 2
test "length" := Vec.length Vec.example == 3
test "replicate" := Vec.toList (Vec.replicate 3 'x') == ['x', 'x', 'x']
test "map" := Vec.toList (Vec.map Vec.example (* 10)) == [10, 20, 30]
test "zipWith" := Vec.toList (Vec.zipWith Vec.example Vec.example (+)) == [2, 4, 6]
test "zipWith3" := Vec.toList (Vec.zipWith3 Vec.example Vec.example Vec.example (x y z => x * y + z)) == [2, 6, 12]
test "sum and sumBy" := Vec.sum Vec.example == 6 ∧ Vec.sumBy Vec.example (x => x * x) == 14
test "fromList" := Vec.toList (Vec.fromList [4, 5]) == [4, 5] ∧ Vec.length (Vec.fromList [4, 5]) == 2
test "ofList" := Option.map (Vec.ofList 2 [4, 5]) Vec.toList == Some [4, 5]
test "ofList refuses another length" := Option.map (Vec.ofList 3 [4, 5]) Vec.toList == None
test "traverseOption" :=
  Option.map (Vec.traverseOption Vec.example (x => if x < 5 then Some (x + 1) else None)) Vec.toList == Some [2, 3, 4]
test "traverseOption fails" :=
  Option.map (Vec.traverseOption Vec.example (x => if x < 3 then Some x else None)) Vec.toList == None
test "any" := Vec.any Vec.example (== 2) ∧ ¬(Vec.any Vec.example (== 4))
test "get" := Vec.get Vec.example (FSucc FZero) == 2 ∧ Vec.getLt Vec.example 0 == 1
test "count" := Vec.count Vec.example (> 1) == 2 ∧ Vec.count Vec.example (> 3) == 0
test "count none" := Vec.count (VNil: Vec Nat 0) (> 1) == 0
test "count all" := Vec.count Vec.example (> 0) == 3
test "getOr" := Vec.getOr Vec.example 1 0 == 2 ∧ Vec.getOr Vec.example 3 0 == 0
test "getOr of map, zipWith and replicate" :=
  Vec.getOr (Vec.map Vec.example (* 10)) 1 0 == 20
    ∧ Vec.getOr (Vec.zipWith Vec.example Vec.example (+)) 2 0 == 6
    ∧ Vec.getOr (Vec.replicate 3 'x') 5 'x' == 'x'
test "tabulate" := Vec.toList (Vec.tabulate 4 (i => Fin.toNat i * 10)) == [0, 10, 20, 30]
test "append" := Vec.toList (Vec.append Vec.example (Vec.replicate 2 0)) == [1, 2, 3, 0, 0]
test "snoc" := Vec.toList (Vec.snoc Vec.example 4) == [1, 2, 3, 4] ∧ Vec.length (Vec.snoc Vec.example 4) == 4
test "cast" := Vec.toList (Vec.cast (Vec.append (VCons 0 VNil) (Vec.tail Vec.example)) (Nat.addComm 1 2)) == [0, 2, 3]
test "tabulate none" := Vec.toList (Vec.tabulate 0 Fin.toNat) == []

theorem Vec.tabulateExample: Vec.toList (Vec.tabulate 3 Fin.toNat) = [0, 1, 2] := byComputing

--| Like a list: `[1, 2, 3]`.
instance Vec.instShow [auto show: Show a]: Show (Vec a n) :=
  Show.fromText (v => Show.list (x => Show.toSource x) (Vec.toList v))
