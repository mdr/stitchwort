--| Sums over ranges of numbers, `(from ..< until).sumBy f`, with values in any
--| type you can add ([`Add`], a commutative monoid): moving a range
--| ([`List.sumByRangeTranslate`]), splitting `0 ..< 2 * k` into halves
--| ([`List.sumByRangeHalves`]) or into evens and odds
--| ([`List.sumByRangeEvensOdds`]), turning it round by `(j + s) % n`
--| ([`List.sumByRangeRotate`]), and a sum with one term not zero
--| ([`List.sumByRangeSingle`]).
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
