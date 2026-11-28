--| Helpers over `Ord`: ordering by a key, `max` and `min`, and the order
--| lemmas `leTrans`, `lessLe` and `lessTrans`.
-- The helpers were in the core (docs/proposals/prelude-slim.md stage 3); no
-- instance needs them.

--| A comparison that's its own opposite is `Equal`.
theorem Ordering.flipSelf ∀ (c: Ordering) (h: c = Ordering.flip c): c = Equal := match c with | Equal => byComputing

--| Orders `a` by a key, given that the key tells values apart. The relations
--| are the key's own, applied to the keys, so `x < y` is `key x < key y` and
--| reduces the way the key's does.
-- (D414)
def Ord.byKey [auto decEq: DecEq a] [auto ord: Ord b] (key: a → b) (inj: ∀ (x y: a) => key x = key y → x = y): Ord a :=
  {
    compare = x y => Ord.compare (key x) (key y),
    lessThan = x y => ord.lessThan (key x) (key y),
    lessEq = x y => ord.lessEq (key x) (key y),
    decLessThan = x y => ord.decLessThan (key x) (key y),
    decLessEq = x y => ord.decLessEq (key x) (key y),
    equal = x y h => inj x y (ord.equal (key x) (key y) h),
    flip = x y => ord.flip (key x) (key y),
    trans = x y z => ord.trans (key x) (key y) (key z),
    lessThanOf = x y h => ord.lessThanOf (key x) (key y) h,
    lessThanTo = x y h => ord.lessThanTo (key x) (key y) h,
    lessEqOf = x y h => ord.lessEqOf (key x) (key y) h,
    lessEqTo = x y h => ord.lessEqTo (key x) (key y) h
  }

--| The opposite order, largest first (Haskell's `Down`, Rust's `Reverse`):
--| `List.sort [ord := Ord.reverse] xs` sorts in descending order.
def Ord.reverse [auto ord: Ord a]: Ord a :=
  Ord.fromCompare
    [decEq := ord.eq]
    (x y => Ord.compare y x)
    (x y h => (ord.equal y x h).flipped)
    (x y => ord.flip y x)
    (x y z h1 h2 => ord.trans z y x h2 h1)

--| The larger of two values by the type's `Ord`, the first if they're equal.
def Ord.max [auto ord: Ord a] (x y: a): a := match Ord.compare x y with
  | Less => y
  | _ => x

--| The smaller of two values by the type's `Ord`, the first if they're equal.
def Ord.min [auto ord: Ord a] (x y: a): a := match Ord.compare x y with
  | Greater => y
  | _ => x

--| Anything compares `Equal` with itself.
theorem Ord.compareSelf ∀ [auto ord: Ord a] (x: a): Ord.compare x x = Equal :=
  Ordering.flipSelf (Ord.compare x x) (ord.flip x x)

--| The smaller of a value and itself is that value.
theorem Ord.minSelf ∀ [auto ord: Ord a] (x: a): Ord.min x x = x := rewrite Ord.compareSelf x

--| Anything is at most itself.
theorem Ord.leRefl ∀ [auto ord: Ord a] (x: a): x <= x :=
  ord.lessEqOf x x (greater => Ordering.equalNotGreater (Eq.trans (Ord.compareSelf x).flipped greater))

--| The smaller of two values is at most each, and is one of them.
theorem Ord.minLeLeft ∀ [auto ord: Ord a] (x y: a): Ord.min x y <= x := match order: Ord.compare x y with
  | Greater =>
    let flipped: Ord.compare y x = Less := rewrite order at ord.flip x y
    ord.lessEqOf y x (greater => Ordering.lessNotGreater (Eq.trans flipped.flipped greater))
  | Less | Equal => Ord.leRefl x

theorem Ord.minLeRight ∀ [auto ord: Ord a] (x y: a): Ord.min x y <= y := match order: Ord.compare x y with
  | Greater => Ord.leRefl y
  | Less => ord.lessEqOf x y (greater => Ordering.lessNotGreater (Eq.trans order.flipped greater))
  | Equal => ord.lessEqOf x y (greater => Ordering.equalNotGreater (Eq.trans order.flipped greater))

theorem Ord.minEither ∀ [auto ord: Ord a] (x y: a): (Ord.min x y = x) ∨ (Ord.min x y = y) :=
  match order: Ord.compare x y with
    | Greater => Inr byComputing
    | Less | Equal => Inl byComputing

--| The larger of a value and itself is that value.
theorem Ord.maxSelf ∀ [auto ord: Ord a] (x: a): Ord.max x x = x := rewrite Ord.compareSelf x

--| The larger of two values is at least each, and is one of them.
theorem Ord.leMaxLeft ∀ [auto ord: Ord a] (x y: a): x <= Ord.max x y := match order: Ord.compare x y with
  | Less => ord.lessEqOf x y (greater => Ordering.lessNotGreater (Eq.trans order.flipped greater))
  | Greater | Equal => Ord.leRefl x

theorem Ord.leMaxRight ∀ [auto ord: Ord a] (x y: a): y <= Ord.max x y := match order: Ord.compare x y with
  | Less => Ord.leRefl y
  | Greater =>
    let flipped: Ord.compare y x = Less := rewrite order at ord.flip x y
    ord.lessEqOf y x (greater => Ordering.lessNotGreater (Eq.trans flipped.flipped greater))
  | Equal => rewrite ord.equal x y order then Ord.leRefl y

theorem Ord.maxEither ∀ [auto ord: Ord a] (x y: a): (Ord.max x y = x) ∨ (Ord.max x y = y) :=
  match order: Ord.compare x y with
    | Less => Inr byComputing
    | Greater | Equal => Inl byComputing

--| Values at most each other are equal.
theorem Ord.leAntisymm ∀ [auto ord: Ord a] (x y: a) (h1: x <= y) (h2: y <= x): x = y :=
  match order: Ord.compare x y with
    | Equal => ord.equal x y order
    | Greater => (ord.lessEqTo x y h1 order).impossible
    | Less =>
      let flipped: Ord.compare y x = Greater := rewrite order at ord.flip x y
      Void.impossible (ord.lessEqTo y x h2 flipped)

--| `c3` isn't `Greater` when `c1` and `c2` aren't, given what `Ord`'s laws
--| say of three comparisons `x y`, `y z` and `x z`: `Less` is transitive,
--| and an `Equal` makes two of them the same.
theorem Ordering.notGreaterTrans ∀ (c1 c2 c3: Ordering)
    (t: c1 = Less → c2 = Less → c3 = Less)
    (e1: c1 = Equal → c3 = c2)
    (e2: c2 = Equal → c3 = c1)
    (n1: c1 ≠ Greater)
    (n2: c2 ≠ Greater):
    c3 ≠ Greater :=
  match c1, c2 with
    | Less, Less => g => Ordering.lessNotGreater (Eq.trans (t byComputing byComputing).flipped g)
    | Less, Equal => g => Ordering.lessNotGreater (Eq.trans (e2 byComputing).flipped g)
    | Less, Greater => g => n2 byComputing
    | Equal, c2 => g => n2 (Eq.trans (e1 byComputing).flipped g)
    | Greater, c2 => g => n1 byComputing

--| `<=` and `<` are transitive, and `<` is `<=`, for any `Ord`.
theorem Ord.leTrans ∀ [auto ord: Ord a] (x y z: a) (h1: x <= y) (h2: y <= z): x <= z :=
  ord.lessEqOf x z
    (Ordering.notGreaterTrans
      (Ord.compare x y)
      (Ord.compare y z)
      (Ord.compare x z)
      (ord.trans x y z)
      (e => Eq.cong (w => Ord.compare w z) (ord.equal x y e))
      (e => Eq.flipped (Eq.cong (w => Ord.compare x w) (ord.equal y z e)))
      (ord.lessEqTo x y h1)
      (ord.lessEqTo y z h2))

theorem Ord.lessLe ∀ [auto ord: Ord a] (x y: a) (h: x < y): x <= y :=
  ord.lessEqOf x y (g => Ordering.lessNotGreater (Eq.trans (ord.lessThanTo x y h).flipped g))

theorem Ord.lessTrans ∀ [auto ord: Ord a] (x y z: a) (h1: x < y) (h2: y < z): x < z :=
  ord.lessThanOf x z (ord.trans x y z (ord.lessThanTo x y h1) (ord.lessThanTo y z h2))

--| `<=` then `<` is `<`.
theorem Ord.leLessTrans ∀ [auto ord: Ord a] (x y z: a) (h1: x <= y) (h2: y < z): x < z :=
  match order: Ord.compare x y with
    | Less => ord.lessThanOf x z (ord.trans x y z order (ord.lessThanTo y z h2))
    | Equal => rewrite ord.equal x y order then h2
    | Greater => (ord.lessEqTo x y h1 order).impossible

--| `<` then `<=` is `<`.
theorem Ord.lessLeTrans ∀ [auto ord: Ord a] (x y z: a) (h1: x < y) (h2: y <= z): x < z :=
  match order: Ord.compare y z with
    | Less => ord.lessThanOf x z (ord.trans x y z (ord.lessThanTo x y h1) order)
    | Equal => rewrite <- ord.equal y z order then h1
    | Greater => (ord.lessEqTo y z h2 order).impossible

--| Pairs are ordered by their first parts, then their second (the order of
--| `Pair.instOrd`).
theorem Pair.lessIff ∀ [auto ordA: Ord a] [auto ordB: Ord b] (x1 x2: a) (y1 y2: b):
    ((x1, y1) < (x2, y2)) ↔ ((x1 < x2) ∨ ((x1 = x2) ∧ (y1 < y2))) :=
  {
    forward = less =>
      match order: Ord.compare x1 x2 with
        | Less => Inl (ordA.lessThanOf x1 x2 order)
        | Equal =>
          let second: Ord.compare y1 y2 = Less := less
          Inr (ordA.equal x1 x2 order, ordB.lessThanOf y1 y2 second)
        | Greater => Void.impossible (Ordering.greaterNotLess less),
    backward = match
      | Inl first =>
        let order: Ord.compare x1 x2 = Less := ordA.lessThanTo x1 x2 first
        rewrite order then byComputing
      | Inr (same, second) =>
        rewrite <- same then
          let order: Ord.compare y1 y2 = Less := ordB.lessThanTo y1 y2 second
          rewrite Ord.compareSelf x1 then order
  }

--| `≤` on pairs: the first parts are less, or equal with the second parts at
--| most.
theorem Pair.leIff ∀ [auto ordA: Ord a] [auto ordB: Ord b] (x1 x2: a) (y1 y2: b):
    ((x1, y1) ≤ (x2, y2)) ↔ ((x1 < x2) ∨ ((x1 = x2) ∧ (y1 ≤ y2))) :=
  {
    forward = le =>
      match order: Ord.compare x1 x2 with
        | Less => Inl (ordA.lessThanOf x1 x2 order)
        | Equal =>
          let second: Ord.compare y1 y2 ≠ Greater := le
          Inr (ordA.equal x1 x2 order, ordB.lessEqOf y1 y2 second)
        | Greater => Void.impossible (le byComputing),
    backward = match
      | Inl first =>
        let order: Ord.compare x1 x2 = Less := ordA.lessThanTo x1 x2 first
        rewrite order then Ordering.lessNotGreater
      | Inr (same, second) =>
        rewrite <- same then
          let order: Ord.compare y1 y2 ≠ Greater := ordB.lessEqTo y1 y2 second
          rewrite Ord.compareSelf x1 then order
  }

test "Pair.lessIff, Pair.leIff" :=
  ((1, 5): (Nat, Nat)) < (2, 0)
    ∧ ((2, 1): (Nat, Nat)) < (2, 3)
    ∧ ¬(((2, 3): (Nat, Nat)) < (2, 3))
    ∧ ((2, 3): (Nat, Nat)) ≤ (2, 3)
    ∧ ¬(((3, 0): (Nat, Nat)) ≤ (2, 9))
