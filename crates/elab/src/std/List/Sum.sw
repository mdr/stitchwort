--| Lemmas about sums of lists (`List.sum`, `List.sumBy`): one element at a
--| time, two lists joined, sums of intervals (Gauss, `Nat.span`, `Nat.sumBetween`),
--| and rewriting under `map`, `filter`, `flatMap` and `Nat.keepIf`. Sums over
--| a range that pick one term are in `List/RangeSums.sw`. Products
--| (`List.product`, `List.productBy`) are here too, as are sums taken apart
--| term by term (`List.sumBySplit`). Sums of permuted lists are in
--| `List/SortLemmas.sw`, with the permutation lemmas they use.

--| Sums from a starting total, one element at a time and of two lists, for
--| any `Add`. At `Nat` they state the facts about `Nat` sums, by computation.
-- (docs/proposals/interfaces.md §7.7)
theorem List.sumFrom ∀ [auto add: Add a] (xs: List a) (z: a): List.foldLeft xs z Add.add = z + List.sum xs :=
  match xs with
    | [] => (Add.addZero z).flipped
    | [x, ..xs] =>
      calc List.foldLeft xs (z + x) Add.add
        _ = (z + x) + List.sum xs := List.sumFrom xs (z + x)
        _ = z + (x + List.sum xs) := add.assoc z x (List.sum xs)
        _ = z + List.foldLeft xs x Add.add := Eq.cong (t => z + t) (List.sumFrom xs x).flipped
        _ = z + List.sum [x, ..xs] := Eq.cong (t => z + List.foldLeft xs t Add.add) (add.zeroAdd x).flipped

theorem List.sumCons ∀ [auto add: Add a] (x: a) (xs: List a): List.sum [x, ..xs] = x + List.sum xs :=
  Eq.trans (Eq.cong (t => List.foldLeft xs t Add.add) (add.zeroAdd x)) (List.sumFrom xs x)

--| The sum of `count` copies of `value` is `count * value`.
theorem List.sumReplicate ∀ (count value: Nat): (List.replicate count value).sum = count * value := match count with
  | Zero => byComputing
  | Succ n => rewrite List.sumCons value (List.replicate n value), List.sumReplicate n value then arithmetic

theorem List.sumAppend ∀ [auto add: Add a] (xs ys: List a): List.sum (List.append xs ys) = List.sum xs + List.sum ys :=
  match xs with
    | [] => Eq.flipped (add.zeroAdd (List.sum ys))
    | [x, ..xs] =>
      calc [x, ..xs ++ ys].sum
        _ = x + (xs ++ ys).sum := List.sumCons x (List.append xs ys)
        _ = x + (xs.sum + ys.sum) := Eq.cong (t => x + t) (List.sumAppend xs ys)
        _ = x + xs.sum + ys.sum := Eq.flipped (add.assoc x (List.sum xs) (List.sum ys))
        _ = [x, ..xs].sum + ys.sum := Eq.cong (t => t + List.sum ys) (List.sumCons x xs).flipped

--| Numbers each at most how many pairs have their index (counting from
--| `s`) sum to at most how many pairs have an index from `s` on: if the
--| `i`th number is at most the count of pairs with first part `s + i`, the
--| sum is at most the count of pairs with first part at least `s`. Proof
--| idea: by induction on the numbers, splitting off index `s` with
--| [`List.countFromSplit`].
theorem List.sumIndexedLe ∀ (ds: List Nat) (s: Nat) (xs: List (Nat, b))
    (each: ∀ (i d: Nat) => ds.get i = Some d → d ≤ xs.count (x => x.fst == s + i)):
    ds.sum ≤ xs.count (x => s ≤ x.fst) :=
  match ds with
    | [] => byComputing
    | [d, ..rest] =>
      let first := each 0 d byComputing
      let later := List.sumIndexedLe rest (s + 1) xs (i e got =>
        let le := each (Succ i) e got
        let same: s + Succ i = s + 1 + i := arithmetic
        rewrite <- same then le)
      let split := List.countFromSplit xs s
      let zero: s + 0 = s := arithmetic
      rewrite List.sumCons d rest then (rewrite zero at first then arithmetic)

theorem List.sumByMulLeft ∀ (xs: List a) (c: Nat) (f: a → Nat): List.sumBy xs (x => c * f x) = c * List.sumBy xs f :=
  match xs with
    | [] => algebra
    | [x, ..xs] =>
      rewrite List.sumByCons xs x (y => c * f y), List.sumByCons xs x f, List.sumByMulLeft xs c f then algebra

theorem List.sumByRangeShift ∀ [auto add: Add c] (f: Nat → c) (n s: Nat):
    List.sumBy (List.rangeFrom n (Succ s)) f = List.sumBy (List.rangeFrom n s) (i => f (Succ i)) :=
  match n with
    | Zero => byComputing
    | Succ n =>
      calc [Succ s, ..List.rangeFrom n (Succ (Succ s))].sumBy f
        _ = f (Succ s) + List.sumBy (List.rangeFrom n (Succ (Succ s))) f :=
          List.sumByCons (List.rangeFrom n (Succ (Succ s))) (Succ s) f
        _ = f (Succ s) + (List.rangeFrom n (Succ s)).sumBy (i => f (Succ i)) :=
          Eq.cong (t => f (Succ s) + t) (List.sumByRangeShift f n (Succ s))
        _ = [s, ..List.rangeFrom n (Succ s)].sumBy (i => f (Succ i)) :=
          Eq.flipped (List.sumByCons (List.rangeFrom n (Succ s)) s (i => f (Succ i)))

--| A sum over `s, s + 1, ..., s + n - 1`, as one over `0, 1, ..., n - 1`.
theorem List.sumByRangeOffset ∀ [auto add: Add c] (f: Nat → c) (s n: Nat):
    List.sumBy (List.rangeFrom n s) f = List.sumBy (List.range 0 n) (i => f (s + i)) :=
  match s with
    | Zero => List.sumByCong (0 ..< n) f (i => f (0 + i)) (i => byComputing)
    | Succ s => Eq.trans (List.sumByRangeShift f n s) (List.sumByRangeOffset (i => f (Succ i)) s n)

theorem List.sumByRangeOffsetExample: List.sumBy (List.rangeFrom 3 10) (i => i)
      = List.sumBy (List.range 0 3) (i => 10 + i) :=
  byComputing

--| Gauss: twice the sum of `x, x + 1, ..., x + d` is `(d + 1) * (x + (x + d))`.
theorem List.gaussSum ∀ (d x: Nat):
    List.sum (List.rangeFrom (Succ d) x) + List.sum (List.rangeFrom (Succ d) x) = Succ d * (x + (x + d)) :=
  match d with
    | Zero => algebra
    | Succ d => rewrite List.sumCons x (List.rangeFrom (Succ d) (Succ x)) then algebra [List.gaussSum d (Succ x)]

--| The sum of `count` consecutive numbers from `start`, closed form:
--| `(List.rangeFrom 4 10).sum` is `4 * 10 + 4 * 3 / 2`, 46. Gauss's rule
--| ([`List.gaussSum`]) with the product `count * (count - 1)` always even.
theorem List.sumRangeFrom ∀ (count start: Nat):
    List.sum (List.rangeFrom count start) = count * start + count * (count - 1) / 2 :=
  match count with
    | Zero => byComputing
    | Succ d =>
      let gauss := List.gaussSum d start
      let expand: d * (start + (start + d)) = 2 * (d * start) + d * d := algebra
      let shape: Succ d * start = start + d * start := algebra
      arithmetic

theorem Nat.spanEmpty ∀ (x y: Nat) (h: y ≤ x): Nat.span x y = 0 :=
  Eq.cong (t => List.sum (List.rangeFrom t x)) (Nat.subEqZero y x h)

theorem Nat.spanStep ∀ (s y: Nat) (h: Succ s ≤ y): Nat.span s y = s + Nat.span (Succ s) y :=
  Eq.trans
    (Eq.cong (t => List.sum (List.rangeFrom t s)) (Nat.subSuccRight s y h))
    (List.sumCons s (List.rangeFrom (y - Succ s) (Succ s)))

--| The closed form is the sum of `lo..hi`.
theorem Nat.gaussSpan ∀ (d lo hi: Nat) (h: lo ≤ hi): d * ((lo + hi) * (hi - lo + 1) / 2) = d * Nat.span lo (Succ hi) :=
  calc d * ((lo + hi) * Succ (hi - lo) / 2)
    _ = d * (([lo, ..List.rangeFrom (hi - lo) (Succ lo)].sum + [lo, ..List.rangeFrom (hi - lo) (Succ lo)].sum) / 2) :=
      (Eq.cong
        (t => d * (t / 2))
        (calc (lo + hi) * (hi - lo + 1)
          _ = (lo + (lo + (hi - lo))) * (hi - lo + 1) :=
            Eq.cong (t => (lo + t) * (hi - lo + 1)) (Nat.addSubCancel lo hi h).flipped
          _ = (lo + (lo + (hi - lo))) * (hi - lo + 1) :=
            Eq.cong (t => (lo + (lo + (hi - lo))) * t) (Nat.addOne (hi - lo))
          _ = lo + (lo + (hi - lo)) + ((hi - lo) * (lo + (lo + (hi - lo)))) :=
            Nat.mulComm (lo + (lo + (hi - lo))) (Succ (hi - lo))
          _ = [lo, ..List.rangeFrom (hi - lo) (Succ lo)].sum + [lo, ..List.rangeFrom (hi - lo) (Succ lo)].sum :=
            Eq.flipped (List.gaussSum (hi - lo) lo)))
    _ = d * [lo, ..List.rangeFrom (hi - lo) (Succ lo)].sum :=
      Eq.cong (t => d * t) (Nat.halfDouble (List.sum (List.rangeFrom (Succ (hi - lo)) lo)))
    _ = d * (List.rangeFrom (Succ hi - lo) lo).sum :=
      Eq.flipped (Eq.cong (t => d * List.sum (List.rangeFrom t lo)) (Nat.subSuccRight lo (Succ hi) h))

--| Gauss's formula is the sum of the numbers from first to last, for any bounds.
theorem Nat.sumBetweenCorrect ∀ (first last: Nat): Nat.sumBetween first last = (List.range first (last + 1)).sum :=
  match h: Nat.leq first last with
    | True =>
      calc Nat.sumBetween first last
        _ = (first + last) * (last - first + 1) / 2 := rewrite Nat.addOneSub last first h
        _ = 1 * ((first + last) * (last - first + 1) / 2) := algebra
        _ = 1 * Nat.span first (Succ last) := Nat.gaussSpan 1 first last h
        _ = Nat.span first (Succ last) := algebra
        _ = (first ..= last).sum := Eq.cong (t => List.sum (List.rangeFrom (t - first) first)) (Nat.addOne last).flipped
    | False =>
      calc Nat.sumBetween first last
        _ = (first + last) * 0 / 2 := rewrite Nat.addOneSubEqZero last first h.read
        _ = 0 := rewrite Nat.mulZero (first + last)
        _ = (first ..= last).sum := rewrite Nat.addOneSubEqZero last first h.read

--| `if b then x else 0` is `keepIf x b`.
theorem Nat.ifKeep ∀ (x: Nat) (b: Bool): (if b then x else 0) = Nat.keepIf x b := match b with
  | True | False => byComputing

theorem List.sumByZero ∀ [auto add: Add c] (xs: List a): List.sumBy xs (x => Add.zero) = (Add.zero: c) := match xs with
  | [] => byComputing
  | [x, ..xs] =>
    calc [x, ..xs].sumBy (x1 => Add.zero)
      _ = Add.zero + xs.sumBy (x1 => Add.zero) := List.sumByCons xs x (x => Add.zero)
      _ = xs.sumBy (x1 => Add.zero) := add.zeroAdd (List.sumBy xs (x => Add.zero))
      _ = Add.zero := List.sumByZero xs

--| A sum whose terms are all zero is zero.
theorem List.sumByEachZero ∀ [auto add: Add c] (xs: List a) (f: a → c)
    (zero: ∀ (x ∈ xs) => f x = Add.zero):
    xs.sumBy f = Add.zero :=
  Eq.trans (List.sumByCongMem xs f (x => Add.zero) zero) (List.sumByZero xs)

theorem Nat.keepIfZero ∀ (b: Bool): Nat.keepIf 0 b = 0 := match b with | True | False => byComputing

theorem Nat.keepIfOne ∀ (b: Bool): Nat.keepIf 1 b = Bool.toNat b := match b with | True | False => byComputing

--| Keeping a sum is keeping each term.
theorem Nat.keepIfSumBy ∀ [g: a → Nat] [xs: List a] (b: Bool):
    Nat.keepIf (List.sumBy xs g) b = List.sumBy xs (x => Nat.keepIf (g x) b) :=
  match b with
    | True => byComputing
    | False => Eq.flipped (List.sumByZero [add := Nat.instAdd] xs)

--| `keepIf` as multiplying by 1 or 0.
theorem Nat.mulToNat ∀ (x: Nat) (a: Bool): x * Bool.toNat a = Nat.keepIf x a := match a with | True | False => algebra

theorem Nat.keepIfKeepIf ∀ (x: Nat) (a b: Bool): Nat.keepIf (Nat.keepIf x a) b = x * Bool.toNat (a ∧ b) :=
  match a, b with | True | False, True | False => algebra

theorem List.sumByAdd ∀ [auto add: Add c] (xs: List a) (f g: a → c):
    List.sumBy xs (x => f x + g x) = List.sumBy xs f + List.sumBy xs g :=
  match xs with
    | [] => (add.zeroAdd Add.zero).flipped
    | [x, ..xs] =>
      calc [x, ..xs].sumBy (y => f y + g y)
        _ = f x + g x + xs.sumBy (y => f y + g y) := List.sumByCons xs x (y => f y + g y)
        _ = f x + g x + (xs.sumBy f + xs.sumBy g) := Eq.cong (t => (f x + g x) + t) (List.sumByAdd xs f g)
        _ = f x + xs.sumBy f + (g x + xs.sumBy g) := Add.addSwap (f x) (g x) (List.sumBy xs f) (List.sumBy xs g)
        _ = [x, ..xs].sumBy f + [x, ..xs].sumBy g :=
          Eq.flipped
            (Eq.trans
              (Eq.cong (t => t + List.sumBy [x, ..xs] g) (List.sumByCons xs x f))
              (Eq.cong (t => (f x + List.sumBy xs f) + t) (List.sumByCons xs x g)))

--| A double sum of two terms is two double sums.
theorem List.sumByNestedAdd ∀ (xs: List a) (ys: List b) (f g: a → b → Nat):
    List.sumBy xs (x => List.sumBy ys (y => f x y + g x y))
      = List.sumBy xs (x => List.sumBy ys (y => f x y)) + List.sumBy xs (x => List.sumBy ys (y => g x y)) :=
  Eq.trans
    (List.sumByCong xs _ _ (x => List.sumByAdd ys (y => f x y) (y => g x y)))
    (List.sumByAdd xs (x => List.sumBy ys (y => f x y)) (x => List.sumBy ys (y => g x y)))

theorem List.sumBySwap ∀ [auto add: Add c] (ys: List b) (xs: List a) (h: a → b → c):
    List.sumBy xs (x => List.sumBy ys (y => h x y)) = List.sumBy ys (y => List.sumBy xs (x => h x y)) :=
  match xs with
    | [] => (List.sumByZero ys).flipped
    | [x, ..xs] =>
      calc [x, ..xs].sumBy (x => ys.sumBy (y => h x y))
        _ = ys.sumBy (y => h x y) + xs.sumBy (x => ys.sumBy (y => h x y)) :=
          List.sumByCons xs x (x => List.sumBy ys (y => h x y))
        _ = ys.sumBy (y => h x y) + ys.sumBy (y => xs.sumBy (x => h x y)) :=
          Eq.cong (t => List.sumBy ys (y => h x y) + t) (List.sumBySwap ys xs h)
        _ = ys.sumBy (x1 => h x x1 + xs.sumBy (x => h x x1)) :=
          Eq.flipped (List.sumByAdd ys (y => h x y) (y => List.sumBy xs (x => h x y)))
        _ = ys.sumBy (y => [x, ..xs].sumBy (x => h x y)) :=
          List.sumByCong ys (y => h x y + List.sumBy xs (x => h x y)) (y => List.sumBy [x, ..xs] (x => h x y)) (y =>
            Eq.flipped (List.sumByCons xs x (x => h x y)))

theorem List.sumByMap ∀ [auto add: Add c] (xs: List a) (g: b → c) (f: a → b):
    List.sumBy (List.map xs f) g = List.sumBy xs (x => g (f x)) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      calc [f x, ..xs.map f].sumBy g
        _ = g (f x) + (xs.map f).sumBy g := List.sumByCons (List.map xs f) (f x) g
        _ = g (f x) + xs.sumBy (g ∘ f) := Eq.cong (t => g (f x) + t) (List.sumByMap xs g f)
        _ = [x, ..xs].sumBy (g ∘ f) := Eq.flipped (List.sumByCons xs x (g ∘ f))

--| The sum of the mapped list is the sum of `f` over it: `sumBy` is `sum`
--| after `map`; its proof steps through the `map`-then-`sum` form it states.
theorem List.sumMap ∀ [auto add: Add b] (xs: List a) (f: a → b): List.sum (List.map xs f) = List.sumBy xs f :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      calc List.sum [f x, ..xs.map f]
        _ = f x + (xs.map f).sum := List.sumCons (f x) (List.map xs f)
        _ = f x + xs.sumBy f := Eq.cong (t => f x + t) (List.sumMap xs f)
        _ = [x, ..xs].sumBy f := Eq.flipped (List.sumByCons xs x f)

--| Summing over a `flatMap` is summing the sums.
theorem List.sumByFlatMap ∀ [auto add: Add c] (xs: List a) (f: b → c) (g: a → List b):
    List.sumBy (List.flatMap xs g) f = List.sumBy xs (x => List.sumBy (g x) f) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      calc (g x ++ xs.flatMap g).sumBy f
        _ = (g x).sumBy f + (xs.flatMap g).sumBy f := List.sumByAppend (g x) (List.flatMap xs g) f
        _ = (g x).sumBy f + xs.sumBy (x => (g x).sumBy f) :=
          Eq.cong (t => List.sumBy (g x) f + t) (List.sumByFlatMap xs f g)
        _ = [x, ..xs].sumBy (x => (g x).sumBy f) := Eq.flipped (List.sumByCons xs x (x => List.sumBy (g x) f))

--| Summing over a `filter` is summing the terms that pass, the rest counting 0.
theorem List.sumByFilter ∀ [auto add: Add c] (xs: List a) (f: a → c) (p: a → Bool):
    List.sumBy (List.filter xs p) f = List.sumBy xs (x => if p x then f x else Add.zero) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      Bool.inspect
        (p x)
        (b => List.sumBy (List.filter [x, ..xs] p) f = List.sumBy [x, ..xs] (x => if p x then f x else Add.zero))
        (h =>
          calc List.sumBy (List.filter [x, ..xs] p) f
            _ = List.sumBy [x, ..List.filter xs p] f := Eq.cong (.sumBy f) (List.filterKeep xs p x h)
            _ = f x + List.sumBy (List.filter xs p) f := List.sumByCons (List.filter xs p) x f
            _ = f x + List.sumBy xs (x => if p x then f x else Add.zero) :=
              Eq.cong (t => f x + t) (List.sumByFilter xs f p)
            _ = (if p x then f x else Add.zero) + List.sumBy xs (x => if p x then f x else Add.zero) := rewrite h
            _ = List.sumBy [x, ..xs] (x => if p x then f x else Add.zero) :=
              Eq.flipped (List.sumByCons xs x (x => if p x then f x else Add.zero)))
        (h =>
          calc List.sumBy (List.filter [x, ..xs] p) f
            _ = List.sumBy (List.filter xs p) f := Eq.cong (.sumBy f) (List.filterSkip xs p x h)
            _ = List.sumBy xs (x => if p x then f x else Add.zero) := List.sumByFilter xs f p
            _ = Add.zero + List.sumBy xs (x => if p x then f x else Add.zero) :=
              Eq.flipped (add.zeroAdd (List.sumBy xs (x => if p x then f x else Add.zero)))
            _ = (if p x then f x else Add.zero) + List.sumBy xs (x => if p x then f x else Add.zero) := rewrite h
            _ = List.sumBy [x, ..xs] (x => if p x then f x else Add.zero) :=
              Eq.flipped (List.sumByCons xs x (x => if p x then f x else Add.zero)))

--| Summing over a two-generator comprehension with a guard on the last generator is summing, over `xs`, the
--| terms of `g x` that pass `p x`, the rest counting 0: [`List.sumByFlatMap`], then [`List.filterMapIf`],
--| [`List.sumByMap`] and [`List.sumByFilter`] under each `x`.
theorem List.sumByFlatMapFilterMapIf ∀ [auto add: Add d] (xs: List a) (g: a → List b) (p: a → b → Bool)
    (f: a → b → c) (h: c → d):
    List.sumBy (List.flatMap xs (x => List.filterMap (g x) (z => if p x z then Some (f x z) else None))) h
      = List.sumBy xs (x => List.sumBy (g x) (z => if p x z then h (f x z) else Add.zero)) :=
  rewrite List.sumByFlatMap xs h (x => List.filterMap (g x) (z => if p x z then Some (f x z) else None)) then
    List.sumByCong xs _ _ (x =>
      rewrite List.filterMapIf (g x) (p x) (f x), List.sumByMap (List.filter (g x) (p x)) h (f x) then
        List.sumByFilter (g x) (z => h (f x z)) (p x))

theorem Nat.addSubLeft ∀ (s m: Nat): (s + m) - s = m := rewrite Nat.addComm s m then Nat.addSub m s

--| Sums and products don't mind the order.
theorem List.sumReverse ∀ (xs: List Nat): List.sum (List.reverse xs) = List.sum xs := List.sumByReverse xs (x => x)

theorem List.productFrom ∀ [auto mul: Mul a] (xs: List a) (z: a): List.foldLeft xs z Mul.mul = z * List.product xs :=
  match xs with
    | [] => (mul.mulOne z).flipped
    | [x, ..xs] =>
      calc List.foldLeft xs (z * x) Mul.mul
        _ = (z * x) * List.product xs := List.productFrom xs (z * x)
        _ = z * (x * List.product xs) := mul.assoc z x (List.product xs)
        _ = z * List.foldLeft xs x Mul.mul := Eq.cong (t => z * t) (List.productFrom xs x).flipped
        _ = z * List.product [x, ..xs] := Eq.cong (t => z * List.foldLeft xs t Mul.mul) (mul.oneMul x).flipped

theorem List.productCons ∀ [auto mul: Mul a] (x: a) (xs: List a): List.product [x, ..xs] = x * List.product xs :=
  Eq.trans (Eq.cong (t => List.foldLeft xs t Mul.mul) (mul.oneMul x)) (List.productFrom xs x)

theorem List.productByFrom ∀ [auto mul: Mul b] (xs: List a) (z: b) (f: a → b):
    List.foldLeft xs z (acc x => acc * f x) = z * List.productBy xs f :=
  match xs with
    | [] => (mul.mulOne z).flipped
    | [x, ..xs] =>
      calc List.foldLeft xs (z * f x) (acc x => acc * f x)
        _ = (z * f x) * List.productBy xs f := List.productByFrom xs (z * f x) f
        _ = z * (f x * List.productBy xs f) := mul.assoc z (f x) (List.productBy xs f)
        _ = z * List.foldLeft xs (f x) (acc x => acc * f x) :=
          Eq.cong (t => z * t) (Eq.flipped (List.productByFrom xs (f x) f))
        _ = z * List.productBy [x, ..xs] f :=
          Eq.cong (t => z * List.foldLeft xs t (acc x => acc * f x)) (Eq.flipped (mul.oneMul (f x)))

theorem List.productByCons ∀ [auto mul: Mul b] (xs: List a) (x: a) (f: a → b):
    List.productBy [x, ..xs] f = f x * List.productBy xs f :=
  Eq.trans (Eq.cong (t => List.foldLeft xs t (acc x => acc * f x)) (mul.oneMul (f x))) (List.productByFrom xs (f x) f)

--| The product over a join is the product of the products.
theorem List.productByAppend ∀ [auto mul: Mul b] (xs ys: List a) (f: a → b):
    List.productBy (List.append xs ys) f = List.productBy xs f * List.productBy ys f :=
  Eq.trans (List.foldLeftAppend xs Mul.one ys (acc x => acc * f x)) (List.productByFrom ys (List.productBy xs f) f)

--| The product of the mapped list is the product of `f` over it: `productBy`
--| is `product` after `map`.
theorem List.productMap ∀ [auto mul: Mul b] (xs: List a) (f: a → b):
    List.product (List.map xs f) = List.productBy xs f :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      calc List.product [f x, ..xs.map f]
        _ = f x * (xs.map f).product := List.productCons (f x) (List.map xs f)
        _ = f x * xs.productBy f := Eq.cong (t => f x * t) (List.productMap xs f)
        _ = [x, ..xs].productBy f := Eq.flipped (List.productByCons xs x f)

theorem List.productReverseOnto ∀ (xs acc: List Nat):
    List.product (List.reverseOnto xs acc) = List.product xs * List.product acc :=
  match xs with
    | [] => algebra
    | [x, ..xs] =>
      rewrite List.productReverseOnto xs [x, ..acc], List.productCons x acc, List.productCons x xs then algebra

theorem List.productReverse ∀ (xs: List Nat): List.product (List.reverse xs) = List.product xs :=
  rewrite List.productReverseOnto xs [] then algebra

--| Taking away a smaller sum term by term.
theorem List.sumBySplit ∀ (xs: List a) (f g: a → Nat)
    (h: ∀ (x: a) => g x ≤ f x):
    List.sumBy xs f = List.sumBy xs g + List.sumBy xs (x => f x - g x) :=
  calc List.sumBy xs f
    _ = List.sumBy xs (x => g x + (f x - g x)) :=
      List.sumByCong xs f (x => g x + (f x - g x)) (x => Eq.flipped (Nat.addSubCancel (g x) (f x) (h x)))
    _ = List.sumBy xs g + List.sumBy xs (x => f x - g x) := List.sumByAdd xs g (x => f x - g x)

theorem List.sumByLe ∀ (xs: List a) (f g: a → Nat) (h: ∀ (x: a) => g x ≤ f x): List.sumBy xs g ≤ List.sumBy xs f :=
  rewrite List.sumBySplit xs f g h then Nat.leAddRight (List.sumBy xs g) (List.sumBy xs (x => f x - g x))

--| A sum whose terms are no larger is no larger, the terms compared for
--| the list's members only ([`List.sumByLe`] compares them for every value).
theorem List.sumByLeMem ∀ (xs: List a) (f g: a → Nat) (most: ∀ (x ∈ xs) => f x ≤ g x): xs.sumBy f ≤ xs.sumBy g :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.sumByCons rest x f, List.sumByCons rest x g then
        arithmetic [most x (Inl byComputing), List.sumByLeMem rest f g (z m => most z (Inr m))]

--| A sum whose terms are no larger, and one of them smaller, is smaller.
theorem List.sumByLtMem ∀ (xs: List a) (f g: a → Nat)
    (most: ∀ (x ∈ xs) => f x ≤ g x) (y: a)
    (member: y ∈ xs)
    (less: f y < g y):
    xs.sumBy f < xs.sumBy g :=
  match xs, member with
    | [], none => none.impossible
    | [x, ..rest], Inl same =>
      rewrite List.sumByCons rest x f, List.sumByCons rest x g, same then
        arithmetic [List.sumByLeMem rest f g (z m => most z (Inr m))]
    | [x, ..rest], Inr later =>
      rewrite List.sumByCons rest x f, List.sumByCons rest x g then
        arithmetic [most x (Inl byComputing), List.sumByLtMem rest f g (z m => most z (Inr m)) y later less]

theorem List.sumBySub ∀ (xs: List a) (f g: a → Nat)
    (h: ∀ (x: a) => g x ≤ f x):
    List.sumBy xs f - List.sumBy xs g = List.sumBy xs (x => f x - g x) :=
  rewrite List.sumBySplit xs f g h then Nat.addSubLeft (List.sumBy xs g) (List.sumBy xs (x => f x - g x))

--| A filter that keeps more keeps at least as large a sum.
theorem List.sumByFilterMono ∀ (keep1 keep2: a → Bool) (value: a → Nat) (xs: List a)
    (included: ∀ (x: a) => keep1 x = True → keep2 x = True):
    List.sumBy (List.filter xs keep1) value ≤ List.sumBy (List.filter xs keep2) value :=
  rewrite List.sumByFilter xs value keep1, List.sumByFilter xs value keep2 then
    List.sumByLe xs (x => if keep2 x then value x else 0) (x => if keep1 x then value x else 0) (x =>
      match kept: keep1 x with
        | True => rewrite included x kept then Nat.leRefl (value x)
        | False => Nat.zeroLe (if keep2 x then value x else 0))

theorem List.sumFilter ∀ (xs: List Nat) (p: Nat → Bool):
    List.sum (List.filter xs p) = List.sumBy xs (x => Nat.keepIf x (p x)) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      Bool.inspect
        (p x)
        (c => List.sum (List.filter [x, ..xs] p) = List.sumBy [x, ..xs] (x => Nat.keepIf x (p x)))
        (h =>
          calc (List.filterStep x (xs.filter p) (p x)).sum
            _ = [x, ..xs.filter p].sum := Eq.cong List.sum (List.filterKeep xs p x h)
            _ = x + List.sum (xs.filter p) := List.sumCons x (List.filter xs p)
            _ = x.keepIf (p x) + (xs.filter p).sum :=
              Eq.cong (t => Nat.keepIf x t + List.sum (List.filter xs p)) h.flipped
            _ = x.keepIf (p x) + xs.sumBy (x => x.keepIf (p x)) :=
              Eq.cong (t => Nat.keepIf x (p x) + t) (List.sumFilter xs p)
            _ = xs.foldLeft (x.keepIf (p x)) (acc x => acc + x.keepIf (p x)) :=
              Eq.flipped (List.sumByCons xs x (x => Nat.keepIf x (p x))))
        (h =>
          calc (List.filterStep x (xs.filter p) (p x)).sum
            _ = (xs.filter p).sum := Eq.cong List.sum (List.filterSkip xs p x h)
            _ = x.keepIf (p x) + (xs.filter p).sum :=
              Eq.cong (t => Nat.keepIf x t + List.sum (List.filter xs p)) h.flipped
            _ = x.keepIf (p x) + xs.sumBy (x => x.keepIf (p x)) :=
              Eq.cong (t => Nat.keepIf x (p x) + t) (List.sumFilter xs p)
            _ = xs.foldLeft (x.keepIf (p x)) (acc x => acc + x.keepIf (p x)) :=
              Eq.flipped (List.sumByCons xs x (x => Nat.keepIf x (p x))))

--| Adding up only some of the elements comes to no more.
theorem List.sumByFilterLe ∀ (xs: List a) (keep: a → Bool) (f: a → Nat): (xs.filter keep).sumBy f ≤ xs.sumBy f :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let rests := List.sumByFilterLe rest keep f
      match keep x with
        | True => rewrite List.sumByCons (rest.filter keep) x f, List.sumByCons rest x f then arithmetic
        | False => rewrite List.sumByCons rest x f then arithmetic

--| The sum over what a filter keeps and the sum over what it drops are the whole sum.
theorem List.sumByFilterSplit ∀ (xs: List a) (keep: a → Bool) (f: a → Nat):
    (xs.filter keep).sumBy f + (xs.filter (x => !(keep x))).sumBy f = xs.sumBy f :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let rests := List.sumByFilterSplit rest keep f
      match keep x with
        | True => rewrite List.sumByCons (rest.filter keep) x f, List.sumByCons rest x f then arithmetic
        | False => rewrite List.sumByCons (rest.filter (x => !(keep x))) x f, List.sumByCons rest x f then arithmetic

--| Changing the elements `which` picks changes the sum by theirs: what they came
--| to before goes, and what they come to after takes its place.
theorem List.sumByMapIf ∀ (xs: List a) (which: a → Bool) (change: a → a) (f: a → Nat):
    (xs.map (x => if which x then change x else x)).sumBy f + (xs.filter which).sumBy f
      = xs.sumBy f + (xs.filter which).sumBy (x => f (change x)) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let rests := List.sumByMapIf rest which change f
      match which x with
        | True =>
          rewrite List.sumByCons (rest.map (x => if which x then change x else x)) (change x) f,
              List.sumByCons (rest.filter which) x f,
              List.sumByCons rest x f,
              List.sumByCons (rest.filter which) x (f ∘ change) then
            arithmetic
        | False =>
          rewrite List.sumByCons (rest.map (x => if which x then change x else x)) x f, List.sumByCons rest x f then
            arithmetic

--| A change that leaves what is added up as it was leaves the sum.
theorem List.sumByMapSame ∀ (xs: List a) (change: a → a) (f: a → Nat)
    (same: ∀ (x ∈ xs) => f (change x) = f x):
    (xs.map change).sumBy f = xs.sumBy f :=
  rewrite List.sumByMap xs f change then List.sumByCongMem xs (f ∘ change) f same

--| [`List.sumByMapSame`] where only the elements `which` picks are changed: the
--| sum over the rows a database's update leaves, when it changes nothing that is
--| added up.
theorem List.sumByMapIfSame ∀ (xs: List a) (which: a → Bool) (change: a → a) (f: a → Nat)
    (same: ∀ (x ∈ xs) => f (change x) = f x):
    (xs.map (x => if which x then change x else x)).sumBy f = xs.sumBy f :=
  List.sumByMapSame xs _ f (x member =>
    match which x with
      | True => same x member
      | False => byComputing)
