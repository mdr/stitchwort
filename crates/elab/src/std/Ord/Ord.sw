--| Helpers over `Ord`: `max` and `min`, and the order lemmas `leTrans`,
--| `lessLe` and `lessTrans`.
-- The helpers were in the core (docs/proposals/prelude-slim.md stage 3); no
-- instance needs them. `Ord.byKey` is in the core again, for `new` types.

--| A comparison that's its own opposite is `Equal`.
theorem Ordering.flipSelf ∀ (c: Ordering) (h: c = Ordering.flip c): c = Equal := match c with | Equal => byComputing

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

--| On `Nat`, `Ord.max` is `Nat.max`. `arithmetic` reads `Nat.max` (and `Nat.min`)
--| but not `Ord.max`, so a fact about `List.maximum` or `NonEmptyList.maximum`
--| of numbers (a fold with `Ord.max`) is rewritten with this first;
--| [`List.maximumNat`] does it for the whole fold. Proof: by cases on how the
--| numbers compare; each case gives the value `Ord.max` computes to and the
--| matching order lemma (`Nat.maxLeft`, `Nat.maxRight`).
theorem Ord.maxNat ∀ (x y: Nat): Ord.max x y = Nat.max x y := match order: Nat.compare x y with
  | Less => Eq.trans byComputing (Eq.flipped (Nat.maxRight x y (Nat.lessLe x y (Nat.lessOfCompare x y order))))
  | Equal =>
    Eq.trans byComputing (Eq.flipped (Nat.maxLeft x y (Nat.leOfEq y x (Eq.flipped (Nat.compareEqual x y order)))))
  | Greater =>
    let flipped: Nat.compare y x = Less := rewrite order at Nat.compareFlip x y
    Eq.trans byComputing (Eq.flipped (Nat.maxLeft x y (Nat.lessLe y x (Nat.lessOfCompare y x flipped))))

--| On `Nat`, `Ord.min` is `Nat.min`: the lemma that lets `arithmetic` read a
--| fold with `Ord.min` (see [`Ord.maxNat`]).
theorem Ord.minNat ∀ (x y: Nat): Ord.min x y = Nat.min x y := match order: Nat.compare x y with
  | Less => Eq.trans byComputing (Eq.flipped (Nat.minLeft x y (Nat.lessLe x y (Nat.lessOfCompare x y order))))
  | Equal => Eq.trans byComputing (Eq.flipped (Nat.minLeft x y (Nat.leOfEq x y (Nat.compareEqual x y order))))
  | Greater =>
    let flipped: Nat.compare y x = Less := rewrite order at Nat.compareFlip x y
    Eq.trans byComputing (Eq.flipped (Nat.minRight x y (Nat.lessOfCompare y x flipped)))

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

--| Nothing is below itself.
theorem Ord.lessIrrefl ∀ [auto ord: Ord a] (x: a): ¬(x < x) := h =>
  Ordering.lessNotEqual (Eq.trans (ord.lessThanTo x x h).flipped (Ord.compareSelf x))

--| What isn't below `y` is at least `y`: `<=` is total, by the `Ord`'s `flip` law.
theorem Ord.notLessLe ∀ [auto ord: Ord a] (x y: a) (h: ¬(x < y)): y <= x := ord.lessEqOf y x (g =>
  let e: Ordering.flip (Ord.compare x y) = Greater := Eq.trans (ord.flip x y).flipped g
  match order: Ord.compare x y with | Less => h (ord.lessThanOf x y order))

--| Of two values, one is below the other or at least it: `<=` is total.
theorem Ord.lessOrLe ∀ [auto ord: Ord a] (x y: a): (x < y) ∨ (y <= x) := match order: Ord.compare x y with
  | Less => Inl (ord.lessThanOf x y order)
  | Equal => Inr (Ord.notLessLe x y (h => Ordering.lessNotEqual (Eq.trans (ord.lessThanTo x y h).flipped order)))
  | Greater => Inr (Ord.notLessLe x y (h => Ordering.lessNotGreater (Eq.trans (ord.lessThanTo x y h).flipped order)))
