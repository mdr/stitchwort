--| Sums over ranges of numbers, `(from ..< until).sumBy f`, with values in any
--| type you can add ([`Add`], a commutative monoid): moving a range
--| ([`List.sumByRangeTranslate`]), splitting `0 ..< 2 * k` into halves
--| ([`List.sumByRangeHalves`]) or into evens and odds
--| ([`List.sumByRangeEvensOdds`]), turning it round by `(j + s) % n`
--| ([`List.sumByRangeRotate`]), and a sum with one term not zero
--| ([`List.sumByRangeSingle`]). At the end, sums over `List.rangeFrom` and
--| `List.range` whose term is `Nat.keepIf (g x) (q x)`: nothing picked
--| ([`List.sumRangeFromNone`]), one number picked ([`List.sumRangeFromOne`],
--| [`List.sumRangePick`]), a zero sum having every term zero, and picking out `y`.
-- Only the `Add` laws are used, so each holds at `Nat`, `Int` and `Mod n`
-- alike, and at any commutative ring (docs/proposals/ring-algebra.md §7).

--| A sum over `s ..< s + n` is the sum over `0 ..< n` of the terms moved up by `s`.
theorem List.sumByRangeTranslate ∀ [auto add: Add c] (f: Nat → c) (s n: Nat):
    (s ..< s + n).sumBy f = (0 ..< n).sumBy (j => f (s + j)) :=
  Eq.trans (Eq.cong (t => List.sumBy (List.rangeFrom t s) f) (arithmetic: s + n - s = n)) (List.sumByRangeOffset f s n)

--| A sum over `0 ..< 2 * k` is the sum over the first half and the sum
--| over the second, moved down by `k`.
theorem List.sumByRangeHalves ∀ [auto add: Add c] (f: Nat → c) (k: Nat):
    (0 ..< 2 * k).sumBy f = (0 ..< k).sumBy f + (0 ..< k).sumBy (j => f (k + j)) :=
  calc (0 ..< 2 * k).sumBy f
    _ = ((0 ..< k) ++ (k ..< k + k)).sumBy f :=
      Eq.cong
        (.sumBy f)
        (Eq.trans
          (Eq.cong (List.range 0) (arithmetic: 2 * k = k + k))
          (List.rangeAppend 0 k (k + k) arithmetic arithmetic).flipped)
    _ = (0 ..< k).sumBy f + (k ..< k + k).sumBy f := List.sumByAppend (0 ..< k) (k ..< k + k) f
    _ = (0 ..< k).sumBy f + (0 ..< k).sumBy (j => f (k + j)) :=
      Eq.cong (t => (0 ..< k).sumBy f + t) (List.sumByRangeTranslate f k k)

--| A sum over `0 ..< 2 * k` is the sum over the even numbers and the sum
--| over the odd ones.
--|
--| Proof idea: by induction on `k`, taking the first two terms, `f 0` and
--| `f 1`, off the front, and applying the induction to `f` moved down by 2.
theorem List.sumByRangeEvensOdds ∀ [auto add: Add c] (f: Nat → c) (k: Nat):
    (0 ..< 2 * k).sumBy f = (0 ..< k).sumBy (j => f (2 * j)) + (0 ..< k).sumBy (j => f (2 * j + 1)) :=
  match k with
    | Zero => (add.zeroAdd Add.zero).flipped
    | Succ k =>
      let evens := (0 ..< k).sumBy (j => f (2 + 2 * j))
      let odds := (0 ..< k).sumBy (j => f (2 + (2 * j + 1)))
      calc (0 ..< 2 * Succ k).sumBy f
        _ = (0 ..< Succ (Succ (2 * k))).sumBy f :=
          Eq.cong (t => (0 ..< t).sumBy f) (arithmetic: 2 * Succ k = Succ (Succ (2 * k)))
        _ = f 0 + (0 ..< Succ (2 * k)).sumBy (j => f (Succ j)) := List.sumByRangeSucc f (Succ (2 * k))
        _ = f 0 + (f 1 + (0 ..< 2 * k).sumBy (j => f (Succ (Succ j)))) :=
          Eq.cong (t => f 0 + t) (List.sumByRangeSucc (j => f (Succ j)) (2 * k))
        _ = f 0 + (f 1 + (0 ..< 2 * k).sumBy (j => f (2 + j))) :=
          Eq.cong
            (t => f 0 + (f 1 + t))
            (List.sumByCong (0 ..< 2 * k) _ _ (j => Eq.cong f (arithmetic: Succ (Succ j) = 2 + j)))
        _ = f 0 + (f 1 + (evens + odds)) := Eq.cong (t => f 0 + (f 1 + t)) (List.sumByRangeEvensOdds (j => f (2 + j)) k)
        _ = (f 0 + f 1) + (evens + odds) := (add.assoc (f 0) (f 1) (evens + odds)).flipped
        _ = (f 0 + evens) + (f 1 + odds) := Add.addSwap (f 0) (f 1) evens odds
        _ = (0 ..< Succ k).sumBy (j => f (2 * j)) + (0 ..< Succ k).sumBy (j => f (2 * j + 1)) :=
          Eq.cong2 Add.add
            (Eq.flipped
              (Eq.trans
                (List.sumByRangeSucc (j => f (2 * j)) k)
                (Eq.cong
                  (t => f 0 + t)
                  (List.sumByCong (0 ..< k) _ _ (j => Eq.cong f (arithmetic: 2 * Succ j = 2 + 2 * j))))))
            (Eq.flipped
              (Eq.trans
                (List.sumByRangeSucc (j => f (2 * j + 1)) k)
                (Eq.cong
                  (t => f 1 + t)
                  (List.sumByCong (0 ..< k) _ _ (j => Eq.cong f (arithmetic: 2 * Succ j + 1 = 2 + (2 * j + 1)))))))

--| [`List.sumByRangeRotate`] for a turn `t` below `n`: the terms from `t` on
--| come first, then those below `t`.
--|
--| Proof idea: split `0 ..< n` at `n - t`. Below it, `(j + t) % n` is
--| `t + j`, which runs over `t ..< n`; from it on, it is `j + t - n`, which
--| runs over `0 ..< t`. The two pieces swap places.
theorem List.sumByRangeRotateBelow ∀ [auto add: Add c] (f: Nat → c) (n t: Nat)
    (below: t < n):
    (0 ..< n).sumBy (j => f ((j + t) % n)) = (0 ..< n).sumBy f :=
  let turned: Nat → c := j => f ((j + t) % n)
  calc (0 ..< n).sumBy turned
    _ = ((0 ..< n - t) ++ (n - t ..< n)).sumBy turned :=
      Eq.cong (.sumBy turned) (List.rangeAppend 0 (n - t) n arithmetic arithmetic).flipped
    _ = (0 ..< n - t).sumBy turned + (n - t ..< n).sumBy turned := List.sumByAppend (0 ..< n - t) (n - t ..< n) turned
    _ = (0 ..< n - t).sumBy (j => f (t + j)) + (n - t ..< n).sumBy turned :=
      Eq.cong
        (t2 => t2 + (n - t ..< n).sumBy turned)
        (List.sumByCongRange turned (j => f (t + j)) 0 (n - t) (j low high =>
          Eq.cong f (Eq.trans (Nat.modSmall (j + t) n arithmetic) (Nat.addComm j t))))
    _ = (t ..< t + (n - t)).sumBy f + (n - t ..< n).sumBy turned :=
      Eq.cong (t2 => t2 + (n - t ..< n).sumBy turned) (List.sumByRangeTranslate f t (n - t)).flipped
    _ = (t ..< n).sumBy f + (n - t ..< n - t + t).sumBy turned :=
      Eq.cong2
        (x y => (t ..< x).sumBy f + (n - t ..< y).sumBy turned)
        (arithmetic: t + (n - t) = n)
        (arithmetic: n = n - t + t)
    _ = (t ..< n).sumBy f + (0 ..< t).sumBy (i => turned (n - t + i)) :=
      Eq.cong (t2 => (t ..< n).sumBy f + t2) (List.sumByRangeTranslate turned (n - t) t)
    _ = (t ..< n).sumBy f + (0 ..< t).sumBy f :=
      Eq.cong
        (t2 => (t ..< n).sumBy f + t2)
        (List.sumByCongRange (i => turned (n - t + i)) f 0 t (i low high =>
          Eq.cong f
            (calc (n - t + i + t) % n
              _ = (n + i) % n := Eq.cong (x => x % n) (arithmetic: n - t + i + t = n + i)
              _ = i % n := Nat.addModSelf n i
              _ = i := Nat.modSmall i n arithmetic)))
    _ = (0 ..< t).sumBy f + (t ..< n).sumBy f := add.comm ((t ..< n).sumBy f) ((0 ..< t).sumBy f)
    _ = ((0 ..< t) ++ (t ..< n)).sumBy f := (List.sumByAppend (0 ..< t) (t ..< n) f).flipped
    _ = (0 ..< n).sumBy f := Eq.cong (.sumBy f) (List.rangeAppend 0 t n arithmetic arithmetic)

--| Turning `0 ..< n` round, taking each `j` to `(j + s) % n`, keeps the sum:
--| the turn only reorders the terms.
theorem List.sumByRangeRotate ∀ [auto add: Add c] (f: Nat → c) (n s: Nat):
    (0 ..< n).sumBy (j => f ((j + s) % n)) = (0 ..< n).sumBy f :=
  match n with
    | Zero => byComputing
    | Succ m =>
      Eq.trans
        (List.sumByCong (0 ..< Succ m) _ _ (j => Eq.cong f (Nat.addModMod j s (Succ m)).flipped))
        (List.sumByRangeRotateBelow f (Succ m) (s % Succ m) (Nat.modLess s (Succ m) (Nat.succNotZero m)))

--| A sum over `from ..< until` whose terms are zero but at `i` is the term at `i`.
theorem List.sumByRangeSingle ∀ [auto add: Add c] (f: Nat → c) (from until i: Nat)
    (low: from ≤ i)
    (high: i < until)
    (others: ∀ (j: Nat) => from ≤ j → j < until → j ≠ i → f j = Add.zero):
    (from ..< until).sumBy f = f i :=
  let before: (from ..< i).sumBy f = Add.zero := List.sumByEachZero (from ..< i) f (j member =>
    let (lo, hi) := List.memRangeBounds j from i member
    others j lo arithmetic arithmetic)
  let after: (i + 1 ..< until).sumBy f = Add.zero := List.sumByEachZero (i + 1 ..< until) f (j member =>
    let (lo, hi) := List.memRangeBounds j (i + 1) until member
    others j arithmetic hi arithmetic)
  calc (from ..< until).sumBy f
    _ = ((from ..< i) ++ [i, ..(i + 1 ..< until)]).sumBy f :=
      Eq.cong
        (.sumBy f)
        (Eq.trans
          (List.rangeAppend from i until low arithmetic).flipped
          (Eq.cong (t => (from ..< i) ++ t) (List.rangeCons i until high)))
    _ = (from ..< i).sumBy f + [i, ..(i + 1 ..< until)].sumBy f :=
      List.sumByAppend (from ..< i) [i, ..(i + 1 ..< until)] f
    _ = Add.zero + (f i + Add.zero) :=
      Eq.cong2 Add.add before (Eq.trans (List.sumByCons (i + 1 ..< until) i f) (Eq.cong (t => f i + t) after))
    _ = f i + Add.zero := add.zeroAdd (f i + Add.zero)
    _ = Add.zero + f i := add.comm (f i) Add.zero
    _ = f i := add.zeroAdd (f i)

--| Summing a list's elements by their indices: the sum over the `ds.length`
--| positions from `s` of the element at that position (counting from `s`,
--| `0` past the end) is the list's sum. Proof idea: by induction on the list,
--| shifting the range up one with `List.sumByCongRangeFrom`.
theorem List.sumByRangeGetOr ∀ (ds: List Nat) (s: Nat):
    (List.rangeFrom ds.length s).sumBy (i => ds.getOr (i - s) 0) = ds.sum :=
  match ds with
    | [] => byComputing
    | [d, ..rest] =>
      let shifted :=
        List.sumByCongRangeFrom
          (i => [d, ..rest].getOr (i - s) 0)
          (i => rest.getOr (i - (s + 1)) 0)
          rest.length
          (s + 1)
          (i low high =>
            let step: i - s = Succ (i - (s + 1)) := arithmetic
            rewrite step)
      let head: s - s = 0 := arithmetic
      rewrite List.sumByCons (List.rangeFrom rest.length (Succ s)) s (i => [d, ..rest].getOr (i - s) 0),
          List.sumCons d rest,
          head,
          shifted,
          List.sumByRangeGetOr rest (s + 1)

test "List.sumByRangeHalves and List.sumByRangeEvensOdds" :=
  let f := (j: Nat) => j * j + 3
  (0 ..< 10).sumBy f == (0 ..< 5).sumBy f + (0 ..< 5).sumBy (j => f (5 + j))
    ∧ (0 ..< 10).sumBy f == (0 ..< 5).sumBy (j => f (2 * j)) + (0 ..< 5).sumBy (j => f (2 * j + 1))

test "List.sumByRangeRotate" :=
  (0 ..< 8).all (s => (0 ..< 7).sumBy (j => ((j + s) % 7) * ((j + s) % 7) + 1) == (0 ..< 7).sumBy (j => j * j + 1))

test "List.sumByRangeSingle" := (2 ..< 9).sumBy (j => if j == 5 then 17 else 0) == 17

--| Sums over a run of numbers that pick nothing, or pick one.
theorem List.sumRangeFromNone ∀ (q: Nat → Bool) (g: Nat → Nat) (c s: Nat)
    (h: ∀ (b: Nat) => s ≤ b → b < s + c → q b = False):
    List.sumBy (List.rangeFrom c s) (b => Nat.keepIf (g b) (q b)) = 0 :=
  match c with
    | Zero => byComputing
    | Succ c =>
      calc (List.rangeFrom c (Succ s)).foldLeft ((g s).keepIf (q s)) (acc x => acc + (g x).keepIf (q x))
        _ = (g s).keepIf (q s) + List.sumBy (List.rangeFrom c (Succ s)) (x => (g x).keepIf (q x)) :=
          List.sumByCons (List.rangeFrom c (Succ s)) s (b => Nat.keepIf (g b) (q b))
        _ = (List.rangeFrom c (Succ s)).foldLeft Add.zero (acc x => acc + (g x).keepIf (q x)) :=
          Eq.cong
            (t => Nat.keepIf (g s) t + List.sumBy (List.rangeFrom c (Succ s)) (b => Nat.keepIf (g b) (q b)))
            (h s (Nat.leRefl s) (Nat.ltAddSuccSelf s c))
        _ = 0 := List.sumRangeFromNone q g c (Succ s) (b hb1 hb2 =>
          h b (Nat.leTrans s (Succ s) b (Nat.leSucc s) hb1) (Nat.ltAddSucc s c b hb2))

--| Past the one number `q` picks, `q` picks nothing.
theorem List.sumRangeFromOneApart ∀ (q: Nat → Bool) (v: Nat)
    (uniq: ∀ (b: Nat) => q b = True → b = v) (s: Nat)
    (hs: q s = True) (b: Nat)
    (hb: Succ s ≤ b):
    q b = False :=
  Bool.inspect
    (q b)
    (u => u = False)
    (t =>
      Void.impossible (Nat.lessIrrefl s (Nat.leCongRight (Succ s) b s (Eq.trans (uniq b t) (uniq s hs).flipped) hb)))
    (f => byComputing)

theorem List.sumRangeFromOne ∀ (q: Nat → Bool) (g: Nat → Nat) (v: Nat)
    (hv: q v = True)
    (uniq: ∀ (b: Nat) => q b = True → b = v) (c s: Nat)
    (h1: s ≤ v)
    (h2: v < s + c):
    List.sumBy (List.rangeFrom c s) (b => Nat.keepIf (g b) (q b)) = g v :=
  match c with
    | Zero => Void.impossible (Nat.lessIrrefl v (Nat.leTrans (Succ v) s v (Nat.ltCongRight v (s + 0) s algebra h2) h1))
    | Succ c =>
      Bool.inspect
        (q s)
        (u => List.sumBy (List.rangeFrom (Succ c) s) (b => Nat.keepIf (g b) (q b)) = g v)
        (hs =>
          calc List.sumBy (List.rangeFrom (Succ c) s) (b => Nat.keepIf (g b) (q b))
            _ = Nat.keepIf (g s) (q s) + List.sumBy (List.rangeFrom c (Succ s)) (b => Nat.keepIf (g b) (q b)) :=
              List.sumByCons (List.rangeFrom c (Succ s)) s (b => Nat.keepIf (g b) (q b))
            _ = g s + List.sumBy (List.rangeFrom c (Succ s)) (b => Nat.keepIf (g b) (q b)) := rewrite hs
            _ = g s + 0 :=
              Eq.cong
                (t => g s + t)
                (List.sumRangeFromNone q g c (Succ s) (b hb1 hb2 => List.sumRangeFromOneApart q v uniq s hs b hb1))
            _ = g s := Nat.addZero (g s)
            _ = g v := Eq.cong g (uniq s hs))
        (hs =>
          calc List.sumBy (List.rangeFrom (Succ c) s) (b => Nat.keepIf (g b) (q b))
            _ = Nat.keepIf (g s) (q s) + List.sumBy (List.rangeFrom c (Succ s)) (b => Nat.keepIf (g b) (q b)) :=
              List.sumByCons (List.rangeFrom c (Succ s)) s (b => Nat.keepIf (g b) (q b))
            _ = List.sumBy (List.rangeFrom c (Succ s)) (b => Nat.keepIf (g b) (q b)) := rewrite hs
            _ = g v :=
              List.sumRangeFromOne q g v hv uniq c
                (Succ s)
                (Nat.leNeSucc s v h1 (e =>
                  Bool.trueNotFalse
                    (calc True
                      _ = q v := hv.flipped
                      _ = q s := Eq.cong q e.flipped
                      _ = False := hs)))
                (Nat.ltSuccAdd s c v h2))

--| A sum over a run of numbers that is 0 has every term 0.
theorem List.sumRangeFromZero ∀ (f: Nat → Nat):
    ∀ (c s: Nat) => List.sumBy (List.rangeFrom c s) f = 0 → ∀ (x: Nat) => s ≤ x → x < s + c → f x = 0
  | Zero, s, h, x, h1, h2 =>
    Void.impossible (Nat.lessIrrefl x (Nat.leTrans (Succ x) s x (Nat.ltCongRight x (s + 0) s algebra h2) h1))
  | Succ c, s, h, x, h1, h2 =>
    let parts :=
      Nat.addEqZero
        (f s)
        (List.sumBy (List.rangeFrom c (Succ s)) f)
        (Eq.trans (Eq.flipped (List.sumByCons (List.rangeFrom c (Succ s)) s f)) h)
    match e: Nat.equal s x with
      | True => rewrite <- e.read then And.left parts
      | False =>
        List.sumRangeFromZero f c
          (Succ s)
          parts.right
          x
          (Nat.leNeSucc s x h1 (Nat.equalFalse s x e))
          (Nat.ltSuccAdd s c x h2)

--| Sums over the ids of a run that pick out `y`.
theorem List.sumRangeFromEq ∀ (y c s: Nat)
    (h1: s ≤ y)
    (h2: y < s + c):
    List.sumBy (List.rangeFrom c s) (x => Nat.keepIf x (y == x)) = y :=
  List.sumRangeFromOne (x => y == x) (x => x) y ((Nat.decEq y y).complete byComputing) (b h => h.read.flipped) c s h1 h2

theorem List.sumRangeFromEqNone ∀ (y c s: Nat)
    (h: ∀ (x: Nat) => s ≤ x → x < s + c → y ≠ x):
    List.sumBy (List.rangeFrom c s) (x => Nat.keepIf x (y == x)) = 0 :=
  List.sumRangeFromNone (x => y == x) (x => x) c s (b h1 h2 => Decidable.toBoolOfNot (Nat.decEq y b) (h b h1 h2))

--| A sum over 0, 1, …, n - 1 that picks out `v`: `g v`, which must be 0
--| when `v` is past the end.
theorem List.sumRangePick ∀ (g: Nat → Nat) (n v: Nat)
    (hz: n ≤ v → g v = 0):
    List.sumBy (List.range 0 n) (x => Nat.keepIf (g x) (Nat.equal v x)) = g v :=
  match e: Nat.leq (Succ v) n with
    | True =>
      List.sumRangeFromOne (x => Nat.equal v x) g v (Nat.equalRefl v) (b h => h.read.flipped) n 0 (Nat.zeroLe v) e
    | False =>
      rewrite hz e.read then
        List.sumRangeFromNone (x => Nat.equal v x) g n 0 (b h1 h2 =>
          Nat.equalOfLess b v (Nat.leTrans (Succ b) n v h2 e.read))

--| Sums over a range that pick nothing, or pick one.
theorem List.sumRangeNone ∀ (q: Nat → Bool) (g: Nat → Nat) (from until: Nat)
    (h: ∀ (x: Nat) => from ≤ x → x < until → q x = False):
    List.sumBy (List.range from until) (x => Nat.keepIf (g x) (q x)) = 0 :=
  List.sumRangeFromNone q g (until - from) from (x low high => h x low (arithmetic))

theorem List.sumRangeOne ∀ (q: Nat → Bool) (g: Nat → Nat) (v: Nat)
    (hv: q v = True)
    (uniq: ∀ (x: Nat) => q x = True → x = v) (from until: Nat)
    (low: from ≤ v)
    (high: v < until):
    List.sumBy (List.range from until) (x => Nat.keepIf (g x) (q x)) = g v :=
  List.sumRangeFromOne q g v hv uniq (until - from) from low (arithmetic)

--| A sum over a range that is 0 has every term 0.
theorem List.sumRangeZero ∀ (f: Nat → Nat) (from until: Nat)
    (h: List.sumBy (List.range from until) f = 0) (x: Nat)
    (low: from ≤ x)
    (high: x < until):
    f x = 0 :=
  List.sumRangeFromZero f (until - from) from h x low (arithmetic)

--| Sums over a range that pick out `y`.
theorem List.sumRangeEq ∀ (y from until: Nat)
    (low: from ≤ y)
    (high: y < until):
    List.sumBy (List.range from until) (x => Nat.keepIf x (y == x)) = y :=
  List.sumRangeFromEq y (until - from) from low (arithmetic)

theorem List.sumRangeEqNone ∀ (y from until: Nat)
    (h: ∀ (x: Nat) => from ≤ x → x < until → y ≠ x):
    List.sumBy (List.range from until) (x => Nat.keepIf x (y == x)) = 0 :=
  List.sumRangeFromEqNone y (until - from) from (x low high => h x low (arithmetic))
