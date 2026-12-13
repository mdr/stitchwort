--| `Either`, a value of one of two kinds, with neither one meaning failure:
--| `Left` and `Right` are equals. Use `Result` where one side is an error.
--| `import Std (Either)` brings it in; it is not in the prelude. A file that
--| declares its own `Left` or `Right` writes `Either.Left` for this one.
--| `==`, the order (`Left` before `Right`) and `${…}` come with the type, as
--| for any data type.
--| Functions that take a function take one that may perform abilities, which
--| they perform, as `Result.map` does.
-- (docs/proposals/sum-type.md, D3850-D3852)

--| One of two kinds of value: `Left 3` or `Right "x"`.
type Either (a: Type) (b: Type): Type = | Left (value: a) | Right (value: b)

--| `onLeft` of a `Left`'s value, or `onRight` of a `Right`'s:
--| `(Left 3).elim (n => n + 1) (t => t.length)` is `4`.
def Either.elim: (x: Either a b) → (onLeft: a → {e} c) → (onRight: b → {e} c) → {e} c
  | Either.Left v, onLeft, _ => onLeft v
  | Either.Right v, _, onRight => onRight v

--| `f` of a `Left`'s value or `g` of a `Right`'s, the side kept.
def Either.map: (x: Either a b) → (f: a → {e} c) → (g: b → {e} d) → {e} Either c d
  | Either.Left v, f, _ => Either.Left (f v)
  | Either.Right v, _, g => Either.Right (g v)

--| `Either.map` with functions that agree everywhere gives the same result.
-- Here, beside `Either.map`: `rewrite` and `decreasing` look it up by name
-- wherever `Either.map` is loaded (crates/elab/src/congruence.rs).
theorem Either.mapCong ∀ (x: Either a b) (f1 f2: a → c) (g1 g2: b → d)
    (ef: ∀ (v: a) => f1 v = f2 v)
    (eg: ∀ (v: b) => g1 v = g2 v):
    Either.map x f1 g1 = Either.map x f2 g2 :=
  match x with
    | Either.Left v => Eq.cong Either.Left (ef v)
    | Either.Right v => Eq.cong Either.Right (eg v)

--| `f` of a `Left`'s value; a `Right` stays as it is.
def Either.mapLeft: (x: Either a b) → (f: a → {e} c) → {e} Either c b
  | Either.Left v, f => Either.Left (f v)
  | Either.Right v, _ => Either.Right v

--| `Either.mapLeft` with functions that agree everywhere gives the same result.
-- Here, beside `Either.mapLeft`, as `Either.mapCong` is beside `Either.map`.
theorem Either.mapLeftCong ∀ (x: Either a b) (f1 f2: a → c)
    (ef: ∀ (v: a) => f1 v = f2 v):
    Either.mapLeft x f1 = Either.mapLeft x f2 :=
  match x with
    | Either.Left v => Eq.cong Either.Left (ef v)
    | Either.Right _ => byComputing

--| `g` of a `Right`'s value; a `Left` stays as it is.
def Either.mapRight: (x: Either a b) → (g: b → {e} d) → {e} Either a d
  | Either.Left v, _ => Either.Left v
  | Either.Right v, g => Either.Right (g v)

--| `Either.mapRight` with functions that agree everywhere gives the same result.
-- Here, beside `Either.mapRight`, as `Either.mapCong` is beside `Either.map`.
theorem Either.mapRightCong ∀ (x: Either a b) (g1 g2: b → d)
    (eg: ∀ (v: b) => g1 v = g2 v):
    Either.mapRight x g1 = Either.mapRight x g2 :=
  match x with
    | Either.Left _ => byComputing
    | Either.Right v => Eq.cong Either.Right (eg v)

--| The other side: `(Left 3).swap` is `Right 3`.
def Either.swap: (x: Either a b) → Either b a
  | Either.Left v => Either.Right v
  | Either.Right v => Either.Left v

--| Whether it is a `Left`.
def Either.isLeft: (x: Either a b) → Bool
  | Either.Left _ => True
  | Either.Right _ => False

--| Whether it is a `Right`.
def Either.isRight: (x: Either a b) → Bool
  | Either.Left _ => False
  | Either.Right _ => True

--| `Some` of a `Left`'s value, else `None`: `xs.filterMap .left` keeps the lefts.
def Either.left: (x: Either a b) → Option a
  | Either.Left v => Some v
  | Either.Right _ => None

--| `Some` of a `Right`'s value, else `None`.
def Either.right: (x: Either a b) → Option b
  | Either.Left _ => None
  | Either.Right v => Some v

--| A `Left`'s value, or `fallback`.
def Either.leftOr: (x: Either a b) → (fallback: a) → a
  | Either.Left v, _ => v
  | Either.Right _, fallback => fallback

--| A `Right`'s value, or `fallback`.
def Either.rightOr: (x: Either a b) → (fallback: b) → b
  | Either.Left _, fallback => fallback
  | Either.Right v, _ => v

--| `Unit` (true) for a `Left` and `Void` (false) for a `Right`: how `Left x ≠ Right y` is proved.
def Either.IsLeft: (x: Either a b) → Prop
  | Either.Left _ => Unit
  | Either.Right _ => Void

--| `Ok` of a `Left`'s value, `Err` of a `Right`'s.
def Either.toResult: (x: Either a b) → Result a b
  | Either.Left v => Ok v
  | Either.Right v => Err v

--| `Left` of an `Ok`'s value, `Right` of an `Err`'s: the type's two sides in place.
def Result.toEither: (r: Result a e) → Either a e
  | Ok v => Either.Left v
  | Err v => Either.Right v

--| `Left` and `Right` are different.
theorem Either.leftNotRight ∀ (x: a) (y: b): (Either.Left x: Either a b) ≠ Either.Right y
  | p => J (z q => Either.IsLeft z) Trivial p

theorem Either.rightNotLeft ∀ (y: b) (x: a): (Either.Right y: Either a b) ≠ Either.Left x
  | p => Either.leftNotRight x y p.flipped

theorem Either.leftInjective ∀ [x y: a] (h: (Either.Left x: Either a b) = Either.Left y): x = y := Eq.cong (.leftOr x) h

theorem Either.rightInjective ∀ [x y: b] (h: (Either.Right x: Either a b) = Either.Right y): x = y :=
  Eq.cong (.rightOr x) h

theorem Either.swapSwap ∀ (x: Either a b): x.swap.swap = x := match x with
  | Either.Left _ | Either.Right _ => byComputing

theorem Either.mapId ∀ (x: Either a b): x.map (v => v) (v => v) = x := match x with
  | Either.Left _ | Either.Right _ => byComputing

--| Two maps are one map of the composites.
theorem Either.mapMap ∀ (f: a → c) (g: b → d) (h: c → p) (k: d → q) (x: Either a b):
    (x.map f g).map h k = x.map (v => h (f v)) (v => k (g v)) :=
  match x with | Either.Left _ | Either.Right _ => byComputing

theorem Either.mapLeftIsMap ∀ (f: a → c) (x: Either a b): x.mapLeft f = x.map f (v => v) := match x with
  | Either.Left _ | Either.Right _ => byComputing

theorem Either.mapRightIsMap ∀ (g: b → d) (x: Either a b): x.mapRight g = x.map (v => v) g := match x with
  | Either.Left _ | Either.Right _ => byComputing

theorem Either.elimSwap ∀ (f: a → c) (g: b → c) (x: Either a b): x.swap.elim g f = x.elim f g := match x with
  | Either.Left _ | Either.Right _ => byComputing

theorem Either.elimMap ∀ (f: a → c) (g: b → d) (h: c → r) (k: d → r) (x: Either a b):
    (x.map f g).elim h k = x.elim (v => h (f v)) (v => k (g v)) :=
  match x with | Either.Left _ | Either.Right _ => byComputing

theorem Either.isLeftNotIsRight ∀ (x: Either a b): x.isLeft = !x.isRight := match x with
  | Either.Left _ | Either.Right _ => byComputing

theorem Either.toResultToEither ∀ (x: Either a b): x.toResult.toEither = x := match x with
  | Either.Left _ | Either.Right _ => byComputing

theorem Result.toEitherToResult ∀ (r: Result a e): r.toEither.toResult = r := match r with | Ok _ | Err _ => byComputing

--| The elements `f` sends left and those it sends right, each in order, in
--| one pass: `[1, 2, 3, 4].partitionMap (n => if n % 2 == 0 then Left n else Right n)`
--| is `([2, 4], [1, 3])`. `f` may perform abilities. Like `List.partition`, it
--| is `List.filterMap` twice ([`List.partitionMapFilters`]).
def List.partitionMap (xs: List a) (f: a → {e} Either b c): {e} Pair (List b) (List c) :=
  List.partitionMapOnto f xs [] []

--| `List.partitionMap`'s loop: `lefts` and `rights` hold what has been sorted
--| so far, last first.
@[tailrec]
@[noReceiver]
def List.partitionMapOnto (f: a → {e} Either b c):
    (xs: List a) → (lefts: List b) → (rights: List c) → {e} Pair (List b) (List c)
  | [], lefts, rights => MkPair (List.reverseOnto lefts []) (List.reverseOnto rights [])
  | [x, ..xs], lefts, rights =>
    match f x with
      | Either.Left v => List.partitionMapOnto f xs [v, ..lefts] rights
      | Either.Right v => List.partitionMapOnto f xs lefts [v, ..rights]

--| The loop's sides are the two `filterMap`s, each after what it had sorted.
theorem List.partitionMapOntoFilters ∀ (f: a → Either b c) (xs: List a) (lefts: List b) (rights: List c):
    List.partitionMapOnto f xs lefts rights
      = MkPair
        (List.reverseOnto lefts (List.filterMap xs (v => (f v).left)))
        (List.reverseOnto rights (List.filterMap xs (v => (f v).right))) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      match f x with
        | Either.Left v => List.partitionMapOntoFilters f xs [v, ..lefts] rights
        | Either.Right v => List.partitionMapOntoFilters f xs lefts [v, ..rights]

--| `partitionMap` is the two `filterMap`s of the sides.
theorem List.partitionMapFilters ∀ (xs: List a) (f: a → Either b c):
    xs.partitionMap f = MkPair (xs.filterMap (v => (f v).left)) (xs.filterMap (v => (f v).right)) :=
  List.partitionMapOntoFilters f xs [] []

--| The loops agree step by step: `partitionOnto` keeps what `p` keeps on the left.
theorem List.partitionOntoAsMap ∀ (p: a → Bool) (xs kept dropped: List a):
    List.partitionOnto p xs (MkPair kept dropped)
      = List.partitionMapOnto (v => if p v then Either.Left v else Either.Right v) xs kept dropped :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      match p x with
        | True => List.partitionOntoAsMap p xs [x, ..kept] dropped
        | False => List.partitionOntoAsMap p xs kept [x, ..dropped]

--| `partition` is `partitionMap` of a function that sends what `p` keeps left.
theorem List.partitionAsMap ∀ (xs: List a) (p: a → Bool):
    xs.partition p = xs.partitionMap (v => if p v then Either.Left v else Either.Right v) :=
  List.partitionOntoAsMap p xs [] []

--| What the loop sorts and what it started with add up to the list and what
--| it started with.
theorem List.partitionMapOntoLength ∀ (f: a → Either b c) (xs: List a) (lefts: List b) (rights: List c):
    (List.partitionMapOnto f xs lefts rights).fst.length + (List.partitionMapOnto f xs lefts rights).snd.length
      = xs.length + (lefts.length + rights.length) :=
  match xs with
    | [] => arithmetic [List.lengthReverseOnto lefts [], List.lengthReverseOnto rights []]
    | [x, ..xs] =>
      match f x with
        | Either.Left v => arithmetic [List.partitionMapOntoLength f xs [v, ..lefts] rights]
        | Either.Right v => arithmetic [List.partitionMapOntoLength f xs lefts [v, ..rights]]

--| The two sides together have as many elements as the list.
theorem List.partitionMapLength ∀ (xs: List a) (f: a → Either b c):
    (xs.partitionMap f).fst.length + (xs.partitionMap f).snd.length = xs.length :=
  List.partitionMapOntoLength f xs [] []

test "Either.elim" :=
  (Either.Left 3: Either Nat Text).elim (n => n + 1) (t => t.length) == 4
    ∧ (Either.Right "ab": Either Nat Text).elim (n => n + 1) (t => t.length) == 2
test "Either.map, mapLeft, mapRight" :=
  (Either.Left 3: Either Nat Text).map (n => n + 1) (t => t.length) == Either.Left 4
    ∧ (Either.Right "ab": Either Nat Text).mapLeft (n => n + 1) == Either.Right "ab"
    ∧ (Either.Right "ab": Either Nat Text).mapRight (t => t.length) == Either.Right 2
test "Either.swap" := (Either.Left 3: Either Nat Text).swap == Either.Right 3
test "Either predicates and projections" :=
  (Either.Left 3: Either Nat Text).isLeft
    ∧ (Either.Right "x": Either Nat Text).isRight
    ∧ (Either.Left 3: Either Nat Text).left == Some 3
    ∧ (Either.Left 3: Either Nat Text).right == None
    ∧ (Either.Right "x": Either Nat Text).rightOr "y" == "x"
    ∧ (Either.Left 3: Either Nat Text).rightOr "y" == "y"
    ∧ (Either.Left 3: Either Nat Text).leftOr 0 == 3
test "Either.toResult, Result.toEither" :=
  (Either.Left 3: Either Nat Text).toResult == Ok 3
    ∧ (Either.Right "x": Either Nat Text).toResult == Err "x"
    ∧ (Err "x": Result Nat Text).toEither == Either.Right "x"
test "Either: ==, order, text" :=
  (Either.Left 3: Either Nat Text) != Either.Right "x"
    ∧ (Either.Left 3: Either Nat Text) == Either.Left 3
    ∧ (Either.Left 9: Either Nat Text) < Either.Right ""
    ∧ (Either.Left 2: Either Nat Text) < Either.Left 3
    ∧ "${(Either.Left 3: Either Nat Text)}" == "Left 3"
    ∧ "${(Either.Right "x": Either Nat Text)}" == "Right \"x\""
test "List.partitionMap" :=
  [1, 2, 3, 4].partitionMap (n => if n % 2 == 0 then Either.Left n else Either.Right (Nat.toText n))
    == MkPair [2, 4] ["1", "3"]
