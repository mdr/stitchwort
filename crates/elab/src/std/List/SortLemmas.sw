--| Lemmas about the sorting functions of List/Sort.sw (sorted, a permutation,
--| the same length, sorting what is already sorted), with the lemmas around
--| them: merging runs, comparing with `Ordering`, removing the first match
--| (`List.removeFirst`) and what that does to sums, products and counts, and
--| `List.takeRight`. The sums, products and Gauss's rule are in
--| List/Sum.sw and List/RangeSums.sw, counting in List/Count.sw, keys in
--| List/Keys.sw, permutations of lists without repeats in
--| List/PermMembers.sw, subsequences, combinations and pairs in
--| List/Combinations.sw, and `take` and `drop` in List/Take.sw, and sliding windows in List/Windows.sw.

--| `p` written n times: n times as long, and one more copy goes on the end.
theorem List.lengthConcatReplicate ∀ (p: List a) (n: Nat):
    List.length (List.concat (List.replicate n p)) = n * List.length p :=
  match n with
    | Zero => byComputing
    | Succ n =>
      Eq.trans
        (List.lengthAppend p (List.concat (List.replicate n p)))
        (Eq.cong (t => List.length p + t) (List.lengthConcatReplicate p n))

theorem List.concatReplicateSnoc ∀ (p: List a) (n: Nat):
    List.concat (List.replicate (Succ n) p) = List.append (List.concat (List.replicate n p)) p :=
  match n with
    | Zero => List.appendNil p
    | Succ n =>
      calc List.append p (List.concat (List.replicate (Succ n) p))
        _ = List.append p (List.append (List.concat (List.replicate n p)) p) :=
          Eq.cong (List.append p) (List.concatReplicateSnoc p n)
        _ = List.append (List.append p (List.concat (List.replicate n p))) p :=
          Eq.flipped (List.appendAssoc p (List.concat (List.replicate n p)) p)

--| The numbers of `List.rangeFrom c s` are in order.
theorem List.sortedRangeFrom ∀ (c s: Nat): List.Sorted Nat.leq (List.rangeFrom c s) := match c with
  | Zero => Trivial
  | Succ Zero => Both Trivial Trivial
  | Succ (Succ c) => Both (Nat.leSucc s) (List.sortedRangeFrom (Succ c) (Succ s))

--| A range is in order.
theorem List.sortedRange ∀ (from until: Nat): List.Sorted Nat.leq (List.range from until) :=
  List.sortedRangeFrom (until - from) from

--| `any` over a run of numbers: a witness out, a witness in.
theorem List.anyRangeElim ∀ (q: Nat → Bool) (goal: Prop):
    ∀ (c s: Nat) => List.any (List.rangeFrom c s) q = True
      → ∀ (cont: ∀ (k: Nat) => s ≤ k → k < s + c → q k = True → goal) => goal
  | Zero, s, h, k => cases
  | Succ c, s, h, k => Bool.inspect (q s) (u => goal) (t => k s (Nat.leRefl s) (Nat.ltAddSuccSelf s c) t) (f =>
    List.anyRangeElim q goal c
      (Succ s)
      (Eq.trans
        (Eq.cong (b => Bool.ifThenElse b (u => True) (u => List.any (List.rangeFrom c (Succ s)) q)) f.flipped)
        h)
      (j h1 h2 hj => k j (Nat.leTrans s (Succ s) j (Nat.leSucc s) h1) (Nat.ltAddSucc s c j h2) hj))

theorem List.anyRangeIntro ∀ (q: Nat → Bool) (c s k: Nat)
    (h1: s ≤ k)
    (h2: k < s + c)
    (hk: q k = True):
    List.any (List.rangeFrom c s) q = True :=
  match c with
    | Zero => Void.impossible (Nat.lessIrrefl k (Nat.leTrans (Succ k) s k (Nat.ltCongRight k (s + 0) s algebra h2) h1))
    | Succ c =>
      Bool.inspect
        (q s)
        (u => List.any (List.rangeFrom (Succ c) s) q = True)
        (t => Eq.cong (b => Bool.ifThenElse b (u => True) (u => List.any (List.rangeFrom c (Succ s)) q)) t)
        (f =>
          Eq.trans
            (Eq.cong (b => Bool.ifThenElse b (u => True) (u => List.any (List.rangeFrom c (Succ s)) q)) f)
            (List.anyRangeIntro q c
              (Succ s)
              k
              (Nat.leNeSucc s k h1 (e =>
                Bool.trueNotFalse
                  (calc True
                    _ = q k := hk.flipped
                    _ = q s := Eq.cong q e.flipped
                    _ = False := f)))
              (Nat.ltSuccAdd s c k h2)
              hk))

--| `all` over a run of numbers: each element passes, and back. With a check
--| that computes to `True`, the first turns a finite computation into a fact
--| about every number of the run.
theorem List.allRangeElim ∀ (q: Nat → Bool):
    ∀ (c s: Nat) => List.all (List.rangeFrom c s) q = True → ∀ (k: Nat) => s ≤ k → k < s + c → q k = True
  | Zero, s, h, k, h1, h2 =>
    Void.impossible (Nat.lessIrrefl k (Nat.leTrans (Succ k) s k (Nat.ltCongRight k (s + 0) s algebra h2) h1))
  | Succ c, s, h, k, h1, h2 =>
    Bool.inspect
      (q s)
      (u => q k = True)
      (t =>
        Bool.inspect (k == s) (u => q k = True) (e => rewrite <- e.read at t) (ne =>
          List.allRangeElim q c
            (Succ s)
            (Eq.trans
              (Eq.cong (b => Bool.ifThenElse b (u => List.all (List.rangeFrom c (Succ s)) q) (u => False)) t.flipped)
              h)
            k
            (Nat.leNeSucc s k h1 (e =>
              Bool.trueNotFalse (Eq.trans (Eq.flipped ((Nat.decEq k s).complete e.flipped)) ne)))
            (Nat.ltSuccAdd s c k h2)))
      (f => cases)

theorem List.allRangeIntro ∀ (q: Nat → Bool) (c s: Nat)
    (h: ∀ (k: Nat) => s ≤ k → k < s + c → q k = True):
    List.all (List.rangeFrom c s) q = True :=
  match c with
    | Zero => byComputing
    | Succ c =>
      Eq.trans
        (Eq.cong
          (b => Bool.ifThenElse b (u => List.all (List.rangeFrom c (Succ s)) q) (u => False))
          (h s (Nat.leRefl s) (Nat.ltAddSuccSelf s c)))
        (List.allRangeIntro q c (Succ s) (k h1 h2 =>
          h k (Nat.leTrans s (Succ s) k (Nat.leSucc s) h1) (Nat.ltAddSucc s c k h2)))

theorem List.allRangeExample: List.all (List.rangeFrom 100 0) (k => k * k ≠ 2) = True := byComputing

theorem Nat.firstFromExample: Nat.firstFrom (k => Nat.leq 11 (k * k)) 9 1 = 4 := byComputing

theorem Nat.firstFromStop ∀ (q: Nat → Bool) (c s: Nat) (h: q s = True): Nat.firstFrom q (Succ c) s = s :=
  Eq.cong (b => Bool.ifThenElse b (u => s) (u => Nat.firstFrom q c (Succ s))) h

theorem Nat.firstFromSkip ∀ (q: Nat → Bool) (c s: Nat)
    (h: q s = False):
    Nat.firstFrom q (Succ c) s = Nat.firstFrom q c (Succ s) :=
  Eq.cong (b => Bool.ifThenElse b (u => s) (u => Nat.firstFrom q c (Succ s))) h

theorem Nat.firstFromAtLeast ∀ (q: Nat → Bool) (c s: Nat): s ≤ Nat.firstFrom q c s := match c with
  | Zero => Nat.leRefl s
  | Succ c =>
    Bool.inspect
      (q s)
      (u => s ≤ Nat.firstFrom q (Succ c) s)
      (t => J (z p => s ≤ z) (Nat.leRefl s) (Nat.firstFromStop q c s t).flipped)
      (f =>
        rewrite <- Nat.firstFromSkip q c s f at Nat.leTrans s
          (Succ s)
          (Nat.firstFrom q c (Succ s))
          (Nat.leSucc s)
          (Nat.firstFromAtLeast q c (Succ s)))

theorem Nat.firstFromBefore ∀ (q: Nat → Bool) (c s j: Nat) (h1: s ≤ j) (h2: j < Nat.firstFrom q c s): q j = False :=
  match c with
    | Zero => Void.impossible (Nat.lessIrrefl j (Nat.leTrans (Succ j) s j h2 h1))
    | Succ c =>
      Bool.inspect
        (q s)
        (u => q j = False)
        (t =>
          Void.impossible
            (Nat.lessIrrefl j
              (Nat.leTrans
                (Succ j)
                s
                j
                (Nat.ltCongRight j (Nat.firstFrom q (Succ c) s) s (Nat.firstFromStop q c s t) h2)
                h1)))
        (f =>
          Bool.inspect (j == s) (u => q j = False) (e => rewrite <- e.read at f) (ne =>
            Nat.firstFromBefore q c
              (Succ s)
              j
              (Nat.leNeSucc s j h1 (e =>
                Bool.trueNotFalse (Eq.trans (Eq.flipped ((Nat.decEq j s).complete e.flipped)) ne)))
              (Nat.ltCongRight j
                (Nat.firstFrom q (Succ c) s)
                (Nat.firstFrom q c (Succ s))
                (Nat.firstFromSkip q c s f)
                h2)))

theorem Nat.firstFromFound ∀ (q: Nat → Bool) (c s k: Nat)
    (h1: s ≤ k)
    (h2: k < s + c)
    (hk: q k = True):
    q (Nat.firstFrom q c s) = True :=
  match c with
    | Zero => Void.impossible (Nat.lessIrrefl k (Nat.leTrans (Succ k) s k (Nat.ltCongRight k (s + 0) s algebra h2) h1))
    | Succ c =>
      Bool.inspect
        (q s)
        (u => q (Nat.firstFrom q (Succ c) s) = True)
        (t => rewrite <- Nat.firstFromStop q c s t at t)
        (f =>
          rewrite <- Nat.firstFromSkip q c s f at Nat.firstFromFound q c
            (Succ s)
            k
            (Nat.leNeSucc s k h1 (e =>
              Bool.trueNotFalse
                (calc True
                  _ = q k := hk.flipped
                  _ = q s := Eq.cong q e.flipped
                  _ = False := f)))
            (Nat.ltSuccAdd s c k h2)
            hk)

theorem Nat.firstFromLe ∀ (q: Nat → Bool) (c s k: Nat) (h1: s ≤ k) (hk: q k = True): Nat.firstFrom q c s ≤ k :=
  match e: Nat.leq (Nat.firstFrom q c s) k with
    | True => byComputing
    | False => Void.impossible (Bool.trueNotFalse (Eq.trans hk.flipped (Nat.firstFromBefore q c s k h1 e.read)))

--| Sums that agree on the elements passing a check `all` says they all pass.
theorem List.sumByCongAll ∀ (p: a → Bool) (f g: a → Nat)
    (h: ∀ (x: a) => p x = True → f x = g x) (xs: List a)
    (ok: List.all xs p = True):
    List.sumBy xs f = List.sumBy xs g :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      calc xs.foldLeft (f x) (acc x => acc + f x)
        _ = f x + List.sumBy xs (x => f x) := List.sumByCons xs x f
        _ = g x + xs.sumBy f := Eq.cong (t => t + List.sumBy xs f) (h x ok.left)
        _ = g x + xs.sumBy g := Eq.cong (t => g x + t) (List.sumByCongAll p f g h xs ok.right)
        _ = xs.foldLeft (g x) (acc x => acc + g x) := (List.sumByCons xs x g).flipped

theorem Ordering.isLessEqIf ∀ (d: Bool): Ordering.isLessEq (if d then Less else Greater) = d := match d with
  | True | False => byComputing

--| `Nat.compare` agrees with `<=`, so `List.sortBy` with it is total.
theorem Nat.compareLeq ∀ (m n: Nat): Ordering.isLessEq (Nat.compare m n) = Nat.leq m n :=
  Bool.inspect
    (Nat.equal m n)
    (c => Ordering.isLessEq (if c then Equal else (if Nat.leq m n then Less else Greater)) = Nat.leq m n)
    (e => Eq.flipped (Nat.leCongRight m m n e.read (Nat.leRefl m)))
    (e => Ordering.isLessEqIf (Nat.leq m n))

theorem Nat.compareTotal ∀ (m n: Nat)
    (h: Ordering.isLessEq (Nat.compare m n) = False):
    Ordering.isLessEq (Nat.compare n m) = True :=
  Eq.trans (Nat.compareLeq n m) (Nat.leqTotal m n (Eq.trans (Nat.compareLeq m n).flipped h))

--| The correctness proofs need only that `le` is total: `tot` below.
theorem List.mergeLeHead ∀ (le: a → a → Bool) (z: a) (xs ys: List a)
    (hx: List.LeHead le z xs)
    (hy: List.LeHead le z ys):
    List.LeHead le z (List.merge le xs ys) :=
  match xs, ys with
    | [], ys => hy
    | [x, ..xs], [] => hx
    | [x, ..xs], [y, ..ys] =>
      Bool.inspect
        (le x y)
        (c => List.LeHead le z (if c then [x, ..List.merge le xs [y, ..ys]] else [y, ..List.merge le [x, ..xs] ys]))
        (e => hx)
        (e => hy)

theorem List.mergeSorted ∀ (le: a → a → Bool)
    (tot: ∀ (x y: a) => le x y = False → le y x = True) (xs ys: List a)
    (sx: List.Sorted le xs)
    (sy: List.Sorted le ys):
    List.Sorted le (List.merge le xs ys) :=
  match xs, ys, sx, sy with
    | [], ys, sx, sy => sy
    | [x, ..xs], [], sx, sy => sx
    | [x, ..xs], [y, ..ys], Both hx sxs, Both hy sys =>
      Bool.inspect
        (le x y)
        (c => List.Sorted le (if c then [x, ..List.merge le xs [y, ..ys]] else [y, ..List.merge le [x, ..xs] ys]))
        (e => Both (List.mergeLeHead le x xs [y, ..ys] hx e) (List.mergeSorted le tot xs [y, ..ys] sxs (Both hy sys)))
        (e =>
          Both
            (List.mergeLeHead le y [x, ..xs] ys (tot x y e) hy)
            (List.mergeSorted le tot [x, ..xs] ys (Both hx sxs) sys))

--| Every run in the counter is sorted.
@[noReceiver]
def List.RunsSorted (le: a → a → Bool): (runs: List (Option (List a))) → Prop
  | [] => Unit
  | [None, ..rest] => List.RunsSorted le rest
  | [Some r, ..rest] => (List.Sorted le r) ∧ (List.RunsSorted le rest)

theorem List.pushRunSorted ∀ (le: a → a → Bool)
    (tot: ∀ (x y: a) => le x y = False → le y x = True)
    (run: List a) (c: List (Option (List a)))
    (s: List.Sorted le run)
    (h1: List.RunsSorted le c):
    List.RunsSorted le (List.pushRun le run c) :=
  match c, h1 with
    | [], h => Both s Trivial
    | [None, ..rest], h => Both s h
    | [Some r, ..rest], Both sr h =>
      List.pushRunSorted le tot (List.merge le r run) rest (List.mergeSorted le tot r run sr s) h

theorem List.buildRunsSorted ∀ (le: a → a → Bool)
    (tot: ∀ (x y: a) => le x y = False → le y x = True)
    (c: List (Option (List a))) (xs: List a)
    (h: List.RunsSorted le c):
    List.RunsSorted le (List.buildRuns le c xs) :=
  match xs with
    | [] => h
    | [x, ..xs] =>
      List.buildRunsSorted le tot (List.pushRun le [x] c) xs (List.pushRunSorted le tot [x] c (Both Trivial Trivial) h)

theorem List.mergeRunsSorted ∀ (le: a → a → Bool)
    (tot: ∀ (x y: a) => le x y = False → le y x = True)
    (acc: List a) (c: List (Option (List a)))
    (s: List.Sorted le acc)
    (h1: List.RunsSorted le c):
    List.Sorted le (List.mergeRuns le acc c) :=
  match c, h1 with
    | [], h => s
    | [None, ..rest], h => List.mergeRunsSorted le tot acc rest s h
    | [Some r, ..rest], Both sr h =>
      List.mergeRunsSorted le tot (List.merge le r acc) rest (List.mergeSorted le tot r acc sr s) h

theorem List.sortWithSorted ∀ (le: a → a → Bool)
    (tot: ∀ (x y: a) => le x y = False → le y x = True) (xs: List a):
    List.Sorted le (List.sortWith xs le) :=
  List.mergeRunsSorted le tot [] (List.buildRuns le [] xs) Trivial (List.buildRunsSorted le tot [] xs Trivial)

theorem List.sortBySorted ∀ (cmp: a → a → Ordering)
    (tot: ∀ (x y: a) => Ordering.isLessEq (cmp x y) = False → Ordering.isLessEq (cmp y x) = True) (xs: List a):
    List.Sorted (x y => Ordering.isLessEq (cmp x y)) (List.sortBy xs cmp) :=
  List.sortWithSorted (x y => Ordering.isLessEq (cmp x y)) tot xs

--| If `o` isn't `Less` or `Equal`, its opposite is.
theorem Ordering.flipNotLessEq ∀ (o: Ordering)
    (h: Ordering.isLessEq o = False):
    Ordering.isLessEq (Ordering.flip o) = True :=
  match o with | Greater => byComputing

--| An `Ord`'s comparison is total, by its `flip` law.
-- (§7.6)
theorem Ord.leTotal ∀ [auto ord: Ord a] (x y: a)
    (h: Ordering.isLessEq (Ord.compare x y) = False):
    Ordering.isLessEq (Ord.compare y x) = True :=
  rewrite ord.flip x y then Ordering.flipNotLessEq (Ord.compare x y) h

theorem List.sortSorted ∀ [auto ord: Ord a] (xs: List a):
    List.Sorted (x y => Ordering.isLessEq (Ord.compare x y)) (List.sort xs) :=
  List.sortBySorted Ord.compare Ord.leTotal xs

--| Sorted downwards: each element is at least the next.
theorem List.sortDescendingSorted ∀ [auto ord: Ord a] (xs: List a):
    List.Sorted (x y => Ordering.isLessEq (Ord.compare y x)) (List.sortDescending xs) :=
  List.sortBySorted (x y => Ord.compare y x) (x y => Ord.leTotal y x) xs

--| `isLessEq` is "not `Greater`".
theorem Ordering.notGreaterOfIsLessEq ∀ (c: Ordering) (h: Ordering.isLessEq c = True): c ≠ Greater := e =>
  Bool.falseNotTrue (rewrite e at h)

theorem Ordering.isLessEqOfNotGreater ∀ (c: Ordering) (n: c ≠ Greater): Ordering.isLessEq c = True := match c with
  | Less | Equal => byComputing
  | Greater => (n byComputing).impossible

--| The test `List.sort` sorts by is transitive, and holds both ways round
--| only for equal values, by the `Ord`'s laws.
theorem Ord.isLessEqTrans ∀ [auto ord: Ord a] (x y z: a)
    (h1: Ordering.isLessEq (Ord.compare x y) = True)
    (h2: Ordering.isLessEq (Ord.compare y z) = True):
    Ordering.isLessEq (Ord.compare x z) = True :=
  Ordering.isLessEqOfNotGreater
    (Ord.compare x z)
    (Ordering.notGreaterTrans
      (Ord.compare x y)
      (Ord.compare y z)
      (Ord.compare x z)
      (ord.trans x y z)
      (e => Eq.cong (w => Ord.compare w z) (ord.equal x y e))
      (e => Eq.flipped (Eq.cong (w => Ord.compare x w) (ord.equal y z e)))
      (Ordering.notGreaterOfIsLessEq (Ord.compare x y) h1)
      (Ordering.notGreaterOfIsLessEq (Ord.compare y z) h2))

theorem Ord.isLessEqAntisymm ∀ [auto ord: Ord a] (x y: a)
    (h1: Ordering.isLessEq (Ord.compare x y) = True)
    (h2: Ordering.isLessEq (Ord.compare y x) = True):
    x = y :=
  match e: Ord.compare x y with
    | Equal => ord.equal x y e
    | Less => Void.impossible (Bool.falseNotTrue (rewrite ord.flip x y, e at h2))

--| Sorted by one test is sorted by another that agrees with it.
theorem List.leHeadCong ∀ (le1 le2: a → a → Bool)
    (h: ∀ (x y: a) => le1 x y = le2 x y)
    (z: a) (xs: List a)
    (p: List.LeHead le1 z xs):
    List.LeHead le2 z xs :=
  match xs with
    | [] => p
    | [y, ..ys] => Eq.trans (h z y).flipped p

theorem List.sortedCong ∀ (le1 le2: a → a → Bool)
    (h: ∀ (x y: a) => le1 x y = le2 x y) (xs: List a)
    (h1: List.Sorted le1 xs):
    List.Sorted le2 xs :=
  match xs, h1 with
    | [], p => p
    | [x, ..xs], Both p q => Both (List.leHeadCong le1 le2 h x xs p) (List.sortedCong le1 le2 h xs q)

--| A sorted list mapped by a function that carries the order over is
--| sorted.
theorem List.sortedMap ∀ (le: a → a → Bool) (after: b → b → Bool) (change: a → b) (xs: List a)
    (carries: ∀ (x y: a) => le x y = True → after (change x) (change y) = True)
    (sorted: List.Sorted le xs):
    List.Sorted after (xs.map change) :=
  match xs with
    | [] => byComputing
    | [x] => Both byComputing byComputing
    | [x, y, ..more] => Both (carries x y sorted.left) (List.sortedMap le after change [y, ..more] carries sorted.right)

--| `Sorted le xs` is `xs.chain le = True`, both ways.
theorem List.sortedOfChain ∀ (le: a → a → Bool) (xs: List a) (chained: List.chain xs le = True): List.Sorted le xs :=
  match xs with
    | [] => Trivial
    | [x] => Both Trivial Trivial
    | [x, next, ..rest] =>
      let Both first more := chained
      Both first (List.sortedOfChain le [next, ..rest] more)

theorem List.chainOfSorted ∀ (le: a → a → Bool) (xs: List a) (h: List.Sorted le xs): List.chain xs le = True :=
  match xs, h with
    | [] | [_], _ => byComputing
    | [x, next, ..rest], Both first sorted => Both first (List.chainOfSorted le [next, ..rest] sorted)

--| For numbers, that's `Nat.leq`.
theorem List.sortSortedNat ∀ (xs: List Nat): List.Sorted Nat.leq (List.sort xs) :=
  List.sortedCong
    (x y => Ordering.isLessEq (Nat.compare x y))
    Nat.leq
    Nat.compareLeq
    (List.sort [ord := Nat.instOrd] xs)
    (List.sortSorted [ord := Nat.instOrd] xs)

--| The front and the back of a sorted list are sorted.
-- (SW-363)
theorem List.sortedPrefix ∀ (le: a → a → Bool) (xs ys: List a)
    (h: List.Sorted le (List.append xs ys)):
    List.Sorted le xs :=
  match xs, h with
    | [], s => Trivial
    | [x], s => Both Trivial Trivial
    | [x, y, ..zs], Both hx s => Both hx (List.sortedPrefix le [y, ..zs] ys s)

theorem List.sortedSuffix ∀ (le: a → a → Bool) (xs ys: List a)
    (h: List.Sorted le (List.append xs ys)):
    List.Sorted le ys :=
  match xs, h with
    | [], s => s
    | [x, ..xs], Both hx s => List.sortedSuffix le xs ys s

--| For a transitive `le`, the first element of a sorted list may come before
--| every later one.
theorem List.sortedHeadLe ∀ (le: a → a → Bool)
    (trans: ∀ (x y z: a) => le x y = True → le y z = True → le x z = True)
    (x z: a) (rest: List a)
    (h: List.Sorted le [x, ..rest])
    (h1: z ∈ rest):
    le x z = True :=
  match rest, h, h1 with
    | [], s, m => m.impossible
    | [y, ..ys], Both hxy s, Inl e => rewrite <- e then hxy
    | [y, ..ys], Both hxy s, Inr m => trans x y z hxy (List.sortedHeadLe le trans y z ys s m)

--| For a reflexive, transitive `le`, the first element of a sorted list may
--| come before every element ([`List.sortedHeadLe`], with the first itself).
theorem List.sortedFirstLe ∀ (le: a → a → Bool)
    (refl: ∀ (x: a) => le x x = True)
    (trans: ∀ (x y z: a) => le x y = True → le y z = True → le x z = True)
    (x e: a) (rest: List a)
    (sorted: List.Sorted le [x, ..rest])
    (member: e ∈ [x, ..rest]):
    le x e = True :=
  match member with
    | Inl same => rewrite <- same then refl x
    | Inr inRest => List.sortedHeadLe le trans x e rest sorted inRest

--| For a reflexive, transitive `le`, every element of a sorted list may come
--| before its last ([`List.last`]).
theorem List.sortedLeLast ∀ (le: a → a → Bool)
    (refl: ∀ (x: a) => le x x = True)
    (trans: ∀ (x y z: a) => le x y = True → le y z = True → le x z = True)
    (x e l: a) (rest: List a)
    (sorted: List.Sorted le [x, ..rest])
    (member: e ∈ [x, ..rest])
    (last: List.last [x, ..rest] = Some l):
    le e l = True :=
  match rest with
    | [] =>
      let same: x = l := Option.someInjective last
      match member with
        | Inl isFirst => rewrite <- isFirst, <- same then refl x
        | Inr nowhere => nowhere.impossible
    | [next, ..more] =>
      let (headLe, sortedRest) := sorted
      match member with
        | Inl isFirst =>
          rewrite <- isFirst then
            trans x next l headLe (List.sortedLeLast le refl trans next next l more sortedRest (Inl byComputing) last)
        | Inr inRest => List.sortedLeLast le refl trans next e l more sortedRest inRest last

--| Summing `piece` over the neighbouring pairs of a sorted list of numbers
--| adds up `f` from its first element to its last, when each piece is `f`
--| summed over its range wherever no element of `whole` lies strictly inside
--| the range. `whole` is every number the pieces must not cut at, which may
--| include some below the first. By induction on the list, joining each
--| pair's range to the rest's.
theorem List.sumByAdjacentRanges ∀ (whole: List Nat) (f: Nat → Nat) (piece: (Nat, Nat) → Nat)
    (pieces: ∀ (left right: Nat) => (∀ (edge ∈ whole) => edge ≤ left ∨ right ≤ edge)
      → piece (left, right) = List.sumBy (List.range left right) f)
    (first last: Nat) (rest: List Nat)
    (sorted: List.Sorted Nat.leq [first, ..rest])
    (outside: ∀ (edge ∈ whole) => edge ≤ first ∨ edge ∈ rest)
    (lastOf: List.last [first, ..rest] = Some last):
    List.sumBy (List.zip [first, ..rest] rest) piece = List.sumBy (List.range first last) f :=
  match rest with
    | [] =>
      let same: first = last := Option.someInjective lastOf
      rewrite <- same, Nat.subSelf first
    | [next, ..more] =>
      let (headLe, sortedRest) := sorted
      let thisPiece: piece (first, next) = List.sumBy (first ..< next) f := pieces first next (edge member =>
        match outside edge member with
          | Inl le => Inl le
          | Inr inRest => Inr (List.sortedFirstLe Nat.leq Nat.leRefl Nat.leTrans next edge more sortedRest inRest))
      let later :=
        List.sumByAdjacentRanges whole f piece pieces next last more sortedRest
          (edge member =>
            match outside edge member with
              | Inl le => Inl (Nat.leTrans edge first next le headLe)
              | Inr (Inl same) => Inl (rewrite <- same then Nat.leRefl next)
              | Inr (Inr inMore) => Inr inMore)
          lastOf
      let reaches: next ≤ last :=
        List.sortedLeLast Nat.leq Nat.leRefl Nat.leTrans next next last more sortedRest (Inl byComputing) lastOf
      calc List.sumBy (List.zip [first, next, ..more] [next, ..more]) piece
        _ = piece (first, next) + List.sumBy (List.zip [next, ..more] more) piece :=
          List.sumByCons (List.zip [next, ..more] more) (first, next) piece
        _ = List.sumBy (first ..< next) f + List.sumBy (next ..< last) f := rewrite thisPiece, later
        _ = List.sumBy (first ..< last) f :=
          rewrite <- List.sumByAppend (first ..< next) (next ..< last) f,
              List.rangeAppend first next last headLe reaches

--| For a transitive `le`, sorted is pairwise.
theorem List.pairwiseOfSorted ∀ (le: a → a → Bool)
    (trans: ∀ (x y z: a) => le x y = True → le y z = True → le x z = True) (xs: List a)
    (h: List.Sorted le xs):
    List.Pairwise (x y => le x y = True) xs :=
  match xs, h with
    | [], s => Trivial
    | [x, ..rest], Both hx s =>
      Both
        (List.allOfMem (y => le x y = True) rest (z m => List.sortedHeadLe le trans x z rest (Both hx s) m))
        (List.pairwiseOfSorted le trans rest s)

--| Merging keeps a property every element of both lists has.
-- Sorting a list whose elements all pass `p` needs `le` total only on the
-- values that pass `p`, not on every value: doubles other than the NaN under
-- `Float.ieeeLe`, say (`examples/accept/sort-on-subset.sw`).
-- Merging and the sort's runs keep every element passing, so every
-- comparison the sort makes is between two of them.
theorem List.mergeAll ∀ (le: a → a → Bool) (p: a → Prop) (xs ys: List a)
    (h: List.All p xs)
    (h1: List.All p ys):
    List.All p (List.merge le xs ys) :=
  match xs, ys, h, h1 with
    | [], ys, ax, ay => ay
    | [x, ..xs], [], ax, ay => ax
    | [x, ..xs], [y, ..ys], Both px ax, Both py ay =>
      Bool.inspect
        (le x y)
        (c => List.All p (if c then [x, ..List.merge le xs [y, ..ys]] else [y, ..List.merge le [x, ..xs] ys]))
        (e => Both px (List.mergeAll le p xs [y, ..ys] ax (Both py ay)))
        (e => Both py (List.mergeAll le p [x, ..xs] ys (Both px ax) ay))

theorem List.mergeSortedOn ∀ (le: a → a → Bool) (p: a → Prop)
    (tot: ∀ (x y: a) => p x → p y → le x y = False → le y x = True) (xs ys: List a)
    (h: List.All p xs)
    (h1: List.All p ys)
    (sx: List.Sorted le xs)
    (sy: List.Sorted le ys):
    List.Sorted le (List.merge le xs ys) :=
  match xs, ys, h, h1, sx, sy with
    | [], ys, ax, ay, sx, sy => sy
    | [x, ..xs], [], ax, ay, sx, sy => sx
    | [x, ..xs], [y, ..ys], Both px ax, Both py ay, Both hx sxs, Both hy sys =>
      Bool.inspect
        (le x y)
        (c => List.Sorted le (if c then [x, ..List.merge le xs [y, ..ys]] else [y, ..List.merge le [x, ..xs] ys]))
        (e =>
          Both
            (List.mergeLeHead le x xs [y, ..ys] hx e)
            (List.mergeSortedOn le p tot xs [y, ..ys] ax (Both py ay) sxs (Both hy sys)))
        (e =>
          Both
            (List.mergeLeHead le y [x, ..xs] ys (tot x y px py e) hy)
            (List.mergeSortedOn le p tot [x, ..xs] ys (Both px ax) ay (Both hx sxs) sys))

--| Every run in the counter passes `p`.
@[noReceiver]
def List.RunsAll (p: a → Prop): (runs: List (Option (List a))) → Prop
  | [] => Unit
  | [None, ..rest] => List.RunsAll p rest
  | [Some r, ..rest] => (List.All p r) ∧ (List.RunsAll p rest)

theorem List.pushRunAll ∀ (le: a → a → Bool) (p: a → Prop) (run: List a) (c: List (Option (List a)))
    (allRun: List.All p run)
    (h: List.RunsAll p c):
    List.RunsAll p (List.pushRun le run c) :=
  match c, h with
    | [], h => Both allRun Trivial
    | [None, ..rest], h => Both allRun h
    | [Some r, ..rest], Both ar h =>
      List.pushRunAll le p (List.merge le r run) rest (List.mergeAll le p r run ar allRun) h

theorem List.buildRunsAll ∀ (le: a → a → Bool) (p: a → Prop) (c: List (Option (List a))) (xs: List a)
    (h1: List.All p xs)
    (h: List.RunsAll p c):
    List.RunsAll p (List.buildRuns le c xs) :=
  match xs, h1 with
    | [], a => h
    | [x, ..xs], Both px a =>
      List.buildRunsAll le p (List.pushRun le [x] c) xs a (List.pushRunAll le p [x] c (Both px Trivial) h)

theorem List.mergeRunsAll ∀ (le: a → a → Bool) (p: a → Prop) (acc: List a) (c: List (Option (List a)))
    (allAcc: List.All p acc)
    (h: List.RunsAll p c):
    List.All p (List.mergeRuns le acc c) :=
  match c, h with
    | [], h => allAcc
    | [None, ..rest], h => List.mergeRunsAll le p acc rest allAcc h
    | [Some r, ..rest], Both ar h =>
      List.mergeRunsAll le p (List.merge le r acc) rest (List.mergeAll le p r acc ar allAcc) h

--| What every element passes, every element of the sorted list passes.
theorem List.allSortWith ∀ (le: a → a → Bool) (p: a → Prop) (xs: List a)
    (a: List.All p xs):
    List.All p (List.sortWith xs le) :=
  List.mergeRunsAll le p [] (List.buildRuns le [] xs) Trivial (List.buildRunsAll le p [] xs a Trivial)

--| What every element passes, every element of the list sorted by a comparison passes.
theorem List.allSortBy ∀ (cmp: a → a → Ordering) (p: a → Prop) (xs: List a)
    (a: List.All p xs):
    List.All p (List.sortBy xs cmp) :=
  List.allSortWith (x y => Ordering.isLessEq (cmp x y)) p xs a

--| What every element passes, every element of the sorted list passes.
theorem List.allSort ∀ [auto ord: Ord a] (p: a → Prop) (xs: List a) (a: List.All p xs): List.All p (List.sort xs) :=
  List.allSortBy Ord.compare p xs a

--| What every element passes, every element of the list sorted downwards passes.
theorem List.allSortDescending ∀ [auto ord: Ord a] (p: a → Prop) (xs: List a)
    (a: List.All p xs):
    List.All p (List.sortDescending xs) :=
  List.allSortBy (x y => Ord.compare y x) p xs a

--| What every element passes, every element of the list sorted by a key passes.
theorem List.allSortOn ∀ [auto ord: Ord k] (key: a → k) (p: a → Prop) (xs: List a)
    (a: List.All p xs):
    List.All p (List.sortOn xs key) :=
  List.allSortBy (x y => Ord.compare (key x) (key y)) p xs a

--| What every element passes, every element of the list sorted downwards by a key passes.
theorem List.allSortOnDescending ∀ [auto ord: Ord k] (key: a → k) (p: a → Prop) (xs: List a)
    (a: List.All p xs):
    List.All p (List.sortOnDescending xs key) :=
  List.allSortBy (x y => Ord.compare (key y) (key x)) p xs a

--| `x` is in one of the counter's runs.
@[noReceiver]
def List.RunsMem (x: a): (runs: List (Option (List a))) → Prop
  | [] => Void
  | [None, ..rest] => List.RunsMem x rest
  | [Some r, ..rest] => (x ∈ r) ∨ (List.RunsMem x rest)

--| An element of either list is in their merge.
theorem List.memMergeIntro ∀ (le: a → a → Bool) (x: a) (xs ys: List a)
    (m: (x ∈ xs) ∨ (x ∈ ys)):
    x ∈ List.merge le xs ys :=
  match xs, ys, m with
    | [], ys, Inl none => none.impossible
    | [], ys, Inr inYs => inYs
    | [z, ..zs], [], Inl inXs => inXs
    | [z, ..zs], [], Inr none => none.impossible
    | [z, ..zs], [y, ..ys], m =>
      Bool.inspect
        (le z y)
        (c => x ∈ (if c then [z, ..List.merge le zs [y, ..ys]] else [y, ..List.merge le [z, ..zs] ys]))
        (e =>
          match m with
            | Inl (Inl same) => Inl same
            | Inl (Inr later) => Inr (List.memMergeIntro le x zs [y, ..ys] (Inl later))
            | Inr inYs => Inr (List.memMergeIntro le x zs [y, ..ys] (Inr inYs)))
        (e =>
          match m with
            | Inr (Inl same) => Inl same
            | Inr (Inr later) => Inr (List.memMergeIntro le x [z, ..zs] ys (Inr later))
            | Inl inXs => Inr (List.memMergeIntro le x [z, ..zs] ys (Inl inXs)))

theorem List.pushRunMem ∀ (le: a → a → Bool) (x: a) (run: List a) (c: List (Option (List a)))
    (m: (x ∈ run) ∨ (List.RunsMem x c)):
    List.RunsMem x (List.pushRun le run c) :=
  match c, m with
    | [], Inl inRun => Inl inRun
    | [], Inr none => none.impossible
    | [None, ..rest], m => m
    | [Some older, ..rest], Inl inRun =>
      List.pushRunMem le x (List.merge le older run) rest (Inl (List.memMergeIntro le x older run (Inr inRun)))
    | [Some older, ..rest], Inr (Inl inOlder) =>
      List.pushRunMem le x (List.merge le older run) rest (Inl (List.memMergeIntro le x older run (Inl inOlder)))
    | [Some older, ..rest], Inr (Inr later) => List.pushRunMem le x (List.merge le older run) rest (Inr later)

theorem List.buildRunsMem ∀ (le: a → a → Bool) (x: a) (c: List (Option (List a))) (xs: List a)
    (m: (x ∈ xs) ∨ (List.RunsMem x c)):
    List.RunsMem x (List.buildRuns le c xs) :=
  match xs, m with
    | [], Inl none => none.impossible
    | [], Inr inRuns => inRuns
    | [y, ..ys], Inl (Inl same) =>
      List.buildRunsMem le x (List.pushRun le [y] c) ys (Inr (List.pushRunMem le x [y] c (Inl (Inl same))))
    | [y, ..ys], Inl (Inr later) => List.buildRunsMem le x (List.pushRun le [y] c) ys (Inl later)
    | [y, ..ys], Inr inRuns =>
      List.buildRunsMem le x (List.pushRun le [y] c) ys (Inr (List.pushRunMem le x [y] c (Inr inRuns)))

theorem List.mergeRunsMem ∀ (le: a → a → Bool) (x: a) (acc: List a) (c: List (Option (List a)))
    (m: (x ∈ acc) ∨ (List.RunsMem x c)):
    x ∈ List.mergeRuns le acc c :=
  match c, m with
    | [], Inl inAcc => inAcc
    | [], Inr none => none.impossible
    | [None, ..rest], m => List.mergeRunsMem le x acc rest m
    | [Some r, ..rest], Inl inAcc =>
      List.mergeRunsMem le x (List.merge le r acc) rest (Inl (List.memMergeIntro le x r acc (Inr inAcc)))
    | [Some r, ..rest], Inr (Inl inRun) =>
      List.mergeRunsMem le x (List.merge le r acc) rest (Inl (List.memMergeIntro le x r acc (Inl inRun)))
    | [Some r, ..rest], Inr (Inr later) => List.mergeRunsMem le x (List.merge le r acc) rest (Inr later)

--| A list and the list sorted have the same elements, whatever `le` is. No
--| `DecEq` is needed, unlike going through [`List.sortWithPerm`] and
--| [`List.memPermElim`]. So what is true of every row of a filtered list is true
--| of every row once it is sorted:
--| `(List.memFilterElim xs p ((List.memSortWith x (xs.filter p) le).forward found)).right`.
theorem List.memSortWith ∀ (x: a) (xs: List a) (le: a → a → Bool): x ∈ List.sortWith xs le ↔ x ∈ xs := {
  forward = m =>
    List.allMem
      (y => y ∈ xs)
      x
      (List.sortWith xs le)
      (List.allSortWith le (y => y ∈ xs) xs (List.allOfMem (y => y ∈ xs) xs (y inXs => inXs)))
      m,
  backward = m => List.mergeRunsMem le x [] (List.buildRuns le [] xs) (Inr (List.buildRunsMem le x [] xs (Inl m)))
}

--| A list and the list sorted by a comparison have the same elements.
theorem List.memSortBy ∀ (x: a) (xs: List a) (cmp: a → a → Ordering): x ∈ List.sortBy xs cmp ↔ x ∈ xs :=
  List.memSortWith x xs (y z => Ordering.isLessEq (cmp y z))

--| A list and the list sorted have the same elements.
theorem List.memSort ∀ [auto ord: Ord a] (x: a) (xs: List a): x ∈ List.sort xs ↔ x ∈ xs :=
  List.memSortBy x xs Ord.compare

--| A list and the list sorted downwards have the same elements.
theorem List.memSortDescending ∀ [auto ord: Ord a] (x: a) (xs: List a): x ∈ List.sortDescending xs ↔ x ∈ xs :=
  List.memSortBy x xs (y z => Ord.compare z y)

--| A list and the list sorted by a key have the same elements: sorting the
--| rows a query found loses none and adds none.
theorem List.memSortOn ∀ [auto ord: Ord k] (x: a) (xs: List a) (key: a → k): x ∈ List.sortOn xs key ↔ x ∈ xs :=
  List.memSortBy x xs (y z => Ord.compare (key y) (key z))

--| A list and the list sorted downwards by a key have the same elements.
theorem List.memSortOnDescending ∀ [auto ord: Ord k] (x: a) (xs: List a) (key: a → k):
    x ∈ List.sortOnDescending xs key ↔ x ∈ xs :=
  List.memSortBy x xs (y z => Ord.compare (key z) (key y))

theorem List.pushRunSortedOn ∀ (le: a → a → Bool) (p: a → Prop)
    (tot: ∀ (x y: a) => p x → p y → le x y = False → le y x = True)
    (run: List a) (c: List (Option (List a)))
    (allRun: List.All p run)
    (ha: List.RunsAll p c)
    (s: List.Sorted le run)
    (h: List.RunsSorted le c):
    List.RunsSorted le (List.pushRun le run c) :=
  match c, ha, h with
    | [], ha, h => Both s Trivial
    | [None, ..rest], ha, h => Both s h
    | [Some r, ..rest], Both ar ha, Both sr h =>
      List.pushRunSortedOn le p tot
        (List.merge le r run)
        rest
        (List.mergeAll le p r run ar allRun)
        ha
        (List.mergeSortedOn le p tot r run ar allRun sr s)
        h

theorem List.buildRunsSortedOn ∀ (le: a → a → Bool) (p: a → Prop)
    (tot: ∀ (x y: a) => p x → p y → le x y = False → le y x = True)
    (c: List (Option (List a))) (xs: List a)
    (h1: List.All p xs)
    (ha: List.RunsAll p c)
    (h: List.RunsSorted le c):
    List.RunsSorted le (List.buildRuns le c xs) :=
  match xs, h1 with
    | [], a => h
    | [x, ..xs], Both px a =>
      List.buildRunsSortedOn le p tot
        (List.pushRun le [x] c)
        xs
        a
        (List.pushRunAll le p [x] c (Both px Trivial) ha)
        (List.pushRunSortedOn le p tot [x] c (Both px Trivial) ha (Both Trivial Trivial) h)

theorem List.mergeRunsSortedOn ∀ (le: a → a → Bool) (p: a → Prop)
    (tot: ∀ (x y: a) => p x → p y → le x y = False → le y x = True)
    (acc: List a) (c: List (Option (List a)))
    (allAcc: List.All p acc)
    (ha: List.RunsAll p c)
    (s: List.Sorted le acc)
    (h: List.RunsSorted le c):
    List.Sorted le (List.mergeRuns le acc c) :=
  match c, ha, h with
    | [], ha, h => s
    | [None, ..rest], ha, h => List.mergeRunsSortedOn le p tot acc rest allAcc ha s h
    | [Some r, ..rest], Both ar ha, Both sr h =>
      List.mergeRunsSortedOn le p tot
        (List.merge le r acc)
        rest
        (List.mergeAll le p r acc ar allAcc)
        ha
        (List.mergeSortedOn le p tot r acc ar allAcc sr s)
        h

--| [`List.sortWithSorted`] for a `le` total only on the values passing `p`.
theorem List.sortWithSortedOn ∀ (le: a → a → Bool) (p: a → Prop)
    (tot: ∀ (x y: a) => p x → p y → le x y = False → le y x = True) (xs: List a)
    (a: List.All p xs):
    List.Sorted le (List.sortWith xs le) :=
  List.mergeRunsSortedOn le p tot []
    (List.buildRuns le [] xs)
    Trivial
    (List.buildRunsAll le p [] xs a Trivial)
    Trivial
    (List.buildRunsSortedOn le p tot [] xs a Trivial Trivial)

--| [`List.sortedHeadLe`] and [`List.pairwiseOfSorted`] for a `le` transitive only
--| on the values passing `p`.
theorem List.sortedHeadLeOn ∀ (le: a → a → Bool) (p: a → Prop)
    (trans: ∀ (x y z: a) => p x → p y → p z → le x y = True → le y z = True → le x z = True)
    (x z: a) (px: p x) (rest: List a)
    (h: List.All p rest)
    (h1: List.Sorted le [x, ..rest])
    (h2: z ∈ rest):
    le x z = True :=
  match rest, h, h1, h2 with
    | [], a, s, m => m.impossible
    | [y, ..ys], Both py a, Both hxy s, Inl e => rewrite <- e then hxy
    | [y, ..ys], Both py a, Both hxy s, Inr m =>
      trans x y z px py (List.allMem p z ys a m) hxy (List.sortedHeadLeOn le p trans y z py ys a s m)

theorem List.pairwiseOfSortedOn ∀ (le: a → a → Bool) (p: a → Prop)
    (trans: ∀ (x y z: a) => p x → p y → p z → le x y = True → le y z = True → le x z = True) (xs: List a)
    (h: List.All p xs)
    (h1: List.Sorted le xs):
    List.Pairwise (x y => le x y = True) xs :=
  match xs, h, h1 with
    | [], a, s => Trivial
    | [x, ..rest], Both px a, Both hx s =>
      Both
        (List.allOfMem (y => le x y = True) rest (z m => List.sortedHeadLeOn le p trans x z px rest a (Both hx s) m))
        (List.pairwiseOfSortedOn le p trans rest a s)

--| `Nat.leq` restricted to even numbers is still total there.
theorem List.sortWithSortedOnExample: List.Sorted Nat.leq (List.sortWith [4, 2, 6] Nat.leq) :=
  List.sortWithSortedOn Nat.leq
    (n => n % 2 = 0)
    (x y px py h => Nat.leqTotal x y h)
    [4, 2, 6]
    (Both byComputing (Both byComputing (Both byComputing Trivial)))

theorem List.pairwiseAppendLeft ∀ (rel: a → a → Prop) (xs ys: List a)
    (h1: List.Pairwise rel (List.append xs ys)):
    List.Pairwise rel xs :=
  match xs, h1 with
    | [], h => Trivial
    | [x, ..xs], Both a h => Both (List.allAppendLeft (y => rel x y) xs ys a) (List.pairwiseAppendLeft rel xs ys h)

--| In a `Pairwise` join, each element of the front is related to each of the back.
theorem List.pairwiseAppendAcross ∀ (rel: a → a → Prop):
    ∀ (xs ys: List a) => List.Pairwise rel (List.append xs ys) → ∀ (x ∈ xs) => ∀ (y ∈ ys) => rel x y
  | [], ys, h, x, mx, y, my => mx.impossible
  | [z, ..zs], ys, Both a h, x, Inl e, y, my =>
    rewrite <- e then List.allMem (w => rel z w) y ys (List.allAppendRight (w => rel z w) zs ys a) my
  | [z, ..zs], ys, Both a h, x, Inr mx, y, my => List.pairwiseAppendAcross rel zs ys h x mx y my

--| What is left of a `Pairwise` join without its front.
theorem List.pairwiseAppendRight ∀ (rel: a → a → Prop) (xs ys: List a)
    (joined: List.Pairwise rel (xs ++ ys)):
    List.Pairwise rel ys :=
  match xs with
    | [] => joined
    | [_, ..rest] => List.pairwiseAppendRight rel rest ys joined.right

--| Two lists in order join into one when everything in the first is related to
--| everything in the second.
theorem List.pairwiseAppendIntro ∀ (rel: a → a → Prop) (xs ys: List a)
    (front: List.Pairwise rel xs)
    (back: List.Pairwise rel ys) (across: ∀ (x ∈ xs) (y ∈ ys) => rel x y):
    List.Pairwise rel (xs ++ ys) :=
  match xs with
    | [] => back
    | [x, ..rest] =>
      Both
        (List.allAppend _ rest ys front.left (List.allOfMem _ ys (y member => across x (Inl byComputing) y member)))
        (List.pairwiseAppendIntro rel rest ys front.right back (z inRest y member => across z (Inr inRest) y member))

--| A join is in order just when both lists are and everything in the first is
--| related to everything in the second.
theorem List.pairwiseAppend ∀ (rel: a → a → Prop) (xs ys: List a):
    List.Pairwise rel (xs ++ ys) ↔ List.Pairwise rel xs ∧ List.Pairwise rel ys ∧ (∀ (x ∈ xs) (y ∈ ys) => rel x y) :=
  {
    forward = joined =>
      (
        List.pairwiseAppendLeft rel xs ys joined,
        List.pairwiseAppendRight rel xs ys joined,
        (x inXs y inYs => List.pairwiseAppendAcross rel xs ys joined x inXs y inYs)
      ),
    backward = parts =>
      let (front, back, across) := parts
      List.pairwiseAppendIntro rel xs ys front back across
  }

--| A list in order for one relation is in order for any that it gives on its
--| own elements.
theorem List.pairwiseImplies ∀ (rel other: a → a → Prop) (xs: List a) (gives: ∀ (x y ∈ xs) => rel x y → other x y)
    (holds: List.Pairwise rel xs):
    List.Pairwise other xs :=
  match xs with
    | [] => ()
    | [x, ..rest] =>
      Both
        (List.allOfMem _ rest (y member =>
          gives x (Inl byComputing) y (Inr member) (List.memOfAll _ rest holds.left y member)))
        (List.pairwiseImplies rel other rest (u inU v inV => gives u (Inr inU) v (Inr inV)) holds.right)

--| Filtering a list in order leaves it in order.
theorem List.pairwiseFilter ∀ (rel: a → a → Prop) (keep: a → Bool) (xs: List a)
    (holds: List.Pairwise rel xs):
    List.Pairwise rel (xs.filter keep) :=
  match xs with
    | [] => ()
    | [x, ..rest] =>
      let more := List.pairwiseFilter rel keep rest holds.right
      match keep x with
        | True =>
          Both
            (List.allOfMem _ _ (y member => List.memOfAll _ rest holds.left y (List.memFilter.forward member).left))
            more
        | False => more

--| What `filterMap` gives is in order just when, of any two elements of the
--| list, what the earlier one gives is related to what the later one gives.
--|
--| By recursion on the list; each side moves between a later result and the
--| element that gave it by `List.memFilterMap`.
theorem List.pairwiseFilterMap ∀ (rel: b → b → Prop) (f: a → Option b) (xs: List a):
    List.Pairwise rel (xs.filterMap f)
      ↔ List.Pairwise (x y => ∀ (u v: b) => f x = Some u → f y = Some v → rel u v) xs :=
  match xs with
    | [] => { forward = _ => (), backward = _ => () }
    | [x, ..rest] =>
      let more := List.pairwiseFilterMap rel f rest
      match here: f x with
        | None => {
          forward = holds =>
            Both
              (List.allOfMem _ rest (_ _ u _ first => Void.impossible (Option.noneNotSome u first)))
              (more.forward holds),
          backward = holds => more.backward holds.right
        }
        | Some made => {
          forward = holds =>
            Both
              (List.allOfMem _ rest (y member u v first second =>
                let same: made = u := Option.someInjective first
                rewrite <- same then
                  List.memOfAll
                    (w => rel made w) _
                    holds.left
                    v
                    ((List.memFilterMap f v rest).backward (y, member, second))))
              (more.forward holds.right),
          backward = holds =>
            Both
              (List.allOfMem (v => rel made v) _ (v member =>
                let (y, inRest, second) := (List.memFilterMap f v rest).forward member
                List.memOfAll _ rest holds.left y inRest made v here second))
              (more.backward holds.right)
        }

--| What `flatMap` gives is in order just when each inner list is, and
--| everything from an earlier element is related to everything from a later one.
--|
--| By recursion on the list, each step being `List.pairwiseAppend`.
theorem List.pairwiseFlatMap ∀ (rel: b → b → Prop) (f: a → List b) (xs: List a):
    List.Pairwise rel (xs.flatMap f)
      ↔ List.All (x => List.Pairwise rel (f x)) xs ∧ List.Pairwise (x y => ∀ (u ∈ f x) (v ∈ f y) => rel u v) xs :=
  match xs with
    | [] => { forward = _ => ((), ()), backward = _ => () }
    | [x, ..rest] =>
      let more := List.pairwiseFlatMap rel f rest
      {
        forward = holds =>
          let (here, later, across) := (List.pairwiseAppend rel (f x) (rest.flatMap f)).forward holds
          let (inner, outer) := more.forward later
          (
            (here, inner),
            (
              List.allOfMem _ rest (y member u inFirst v inLater =>
                across u inFirst v (List.memFlatMap.backward (y, member, inLater))),
              outer
            )
          ),
        backward = parts =>
          let ((here, inner), (first, outer)) := parts
          (List.pairwiseAppend rel (f x) (rest.flatMap f)).backward (
            here,
            more.backward (inner, outer),
            (u inFirst v member =>
              let (y, inRest, inLater) := List.memFlatMap.forward member
              List.memOfAll _ rest first y inRest u inFirst v inLater)
          )
      }

--| Merging, when everything in the first list may come before everything in
--| the second, joins the lists.
theorem List.mergeAppend ∀ (le: a → a → Bool) (xs ys: List a)
    (h: ∀ (x ∈ xs) => ∀ (y ∈ ys) => le x y = True):
    List.merge le xs ys = List.append xs ys :=
  match xs, ys with
    | [], ys => byComputing
    | [x, ..xs], [] => Eq.flipped (List.appendNil [x, ..xs])
    | [x, ..xs], [y, ..ys] =>
      rewrite h x (Inl byComputing) y (Inl byComputing), List.mergeAppend le xs [y, ..ys] (z m => h z (Inr m))

--| The runs of `List.sortWith`'s counter, oldest first, joined.
def List.runsJoined: (runs: List (Option (List a))) → List a
  | [] => []
  | [None, ..rest] => List.runsJoined rest
  | [Some run, ..rest] => List.append (List.runsJoined rest) run

--| When the runs joined are in order, merging two neighbours joins them.
theorem List.pairwiseRunsMerge ∀ (le: a → a → Bool) (front older newer: List a)
    (h: List.Pairwise (x y => le x y = True) (List.append (List.append front older) newer)):
    List.merge le older newer = List.append older newer :=
  List.mergeAppend le older newer (x mx y my =>
    List.pairwiseAppendAcross
      (x y => le x y = True)
      (List.append front older)
      newer
      h
      x
      (List.anyAppendRight (w => w = x) front older mx)
      y
      my)

theorem List.pushRunJoined ∀ (le: a → a → Bool) (run: List a) (c: List (Option (List a)))
    (h: List.Pairwise (x y => le x y = True) (List.append (List.runsJoined c) run)):
    List.runsJoined (List.pushRun le run c) = List.append (List.runsJoined c) run :=
  match c with
    | [] | [None, .._] => byComputing
    | [Some older, ..rest] =>
      calc (List.pushRun le (List.merge le older run) rest).runsJoined
        _ = (List.pushRun le (older ++ run) rest).runsJoined :=
          Eq.cong
            (r => List.runsJoined (List.pushRun le r rest))
            (List.pairwiseRunsMerge le (List.runsJoined rest) older run h)
        _ = rest.runsJoined ++ older ++ run :=
          List.pushRunJoined le
            (List.append older run)
            rest
            (rewrite List.appendAssoc (List.runsJoined rest) older run at h)
        _ = (rest.runsJoined ++ older) ++ run := Eq.flipped (List.appendAssoc (List.runsJoined rest) older run)

theorem List.buildRunsJoined ∀ (le: a → a → Bool) (c: List (Option (List a))) (xs: List a)
    (h: List.Pairwise (x y => le x y = True) (List.append (List.runsJoined c) xs)):
    List.runsJoined (List.buildRuns le c xs) = List.append (List.runsJoined c) xs :=
  match xs with
    | [] => Eq.flipped (List.appendNil (List.runsJoined c))
    | [x, ..xs] =>
      calc (List.buildRuns le (List.pushRun le [x] c) xs).runsJoined
        _ = (List.pushRun le [x] c).runsJoined ++ xs :=
          List.buildRunsJoined le
            (List.pushRun le [x] c)
            xs
            (rewrite <- List.pushRunJoined le
              [x]
              c
              (List.pairwiseAppendLeft
                (x y => le x y = True)
                (List.append (List.runsJoined c) [x])
                xs
                (rewrite <- List.appendAssoc (List.runsJoined c) [x] xs at h)) at (rewrite <- List.appendAssoc
              (List.runsJoined c)
              [x]
              xs at h))
        _ = (c.runsJoined ++ [x]) ++ xs :=
          Eq.cong
            (r => List.append r xs)
            (List.pushRunJoined le
              [x]
              c
              (List.pairwiseAppendLeft
                (x y => le x y = True)
                (List.append (List.runsJoined c) [x])
                xs
                (rewrite <- List.appendAssoc (List.runsJoined c) [x] xs at h)))
        _ = c.runsJoined ++ [x, ..xs] := List.appendAssoc (List.runsJoined c) [x] xs

theorem List.mergeRunsJoined ∀ (le: a → a → Bool) (acc: List a) (c: List (Option (List a)))
    (h: List.Pairwise (x y => le x y = True) (List.append (List.runsJoined c) acc)):
    List.mergeRuns le acc c = List.append (List.runsJoined c) acc :=
  match c with
    | [] => byComputing
    | [None, ..rest] => List.mergeRunsJoined le acc rest h
    | [Some older, ..rest] =>
      calc List.mergeRuns le (List.merge le older acc) rest
        _ = List.mergeRuns le (older ++ acc) rest :=
          Eq.cong (r => List.mergeRuns le r rest) (List.pairwiseRunsMerge le (List.runsJoined rest) older acc h)
        _ = rest.runsJoined ++ older ++ acc :=
          List.mergeRunsJoined le
            (List.append older acc)
            rest
            (rewrite List.appendAssoc (List.runsJoined rest) older acc at h)
        _ = (rest.runsJoined ++ older) ++ acc := Eq.flipped (List.appendAssoc (List.runsJoined rest) older acc)

--| Sorting a list that is already sorted gives it back, for a transitive `le`.
--| No totality is needed: every merge takes the older run whole.
-- (D725)
theorem List.sortWithOfSorted ∀ (le: a → a → Bool)
    (trans: ∀ (x y z: a) => le x y = True → le y z = True → le x z = True) (xs: List a)
    (s: List.Sorted le xs):
    List.sortWith xs le = xs :=
  calc List.mergeRuns le [] (List.buildRuns le [] xs)
    _ = (List.buildRuns le [] xs).runsJoined ++ [] :=
      List.mergeRunsJoined le []
        (List.buildRuns le [] xs)
        (rewrite <- List.appendNil xs,
            <- List.buildRunsJoined le [] xs (List.pairwiseOfSorted le trans xs s) at List.pairwiseOfSorted le trans xs
                s)
    _ = (List.buildRuns le [] xs).runsJoined := List.appendNil (List.runsJoined (List.buildRuns le [] xs))
    _ = xs := List.buildRunsJoined le [] xs (List.pairwiseOfSorted le trans xs s)

theorem List.sortWithOfSortedExample ∀ (xs: List Nat) (s: List.Sorted Nat.leq xs): List.sortWith xs Nat.leq = xs :=
  List.sortWithOfSorted Nat.leq Nat.leTrans xs s

--| Two lists sorted by the same order, with the same elements, are equal,
--| when the order puts no two different elements both ways round.
theorem List.sortedPermEq ∀ [auto eq: DecEq a] (le: a → a → Bool)
    (trans: ∀ (x y z: a) => le x y = True → le y z = True → le x z = True)
    (antisymm: ∀ (x y: a) => le x y = True → le y x = True → x = y) (xs ys: List a)
    (h: List.Sorted le xs)
    (h1: List.Sorted le ys)
    (p: List.Perm xs ys):
    xs = ys :=
  match xs, ys, h, h1 with
    | [], [], sx, sy => byComputing
    | [], [y, ..ys], sx, sy => Void.impossible (Nat.zeroNotSucc (List.length ys) (List.permLength [] [y, ..ys] p))
    | [x, ..xs], [], sx, sy => Void.impossible (Nat.succNotZero (List.length xs) (List.permLength [x, ..xs] [] p))
    | [x, ..xs], [y, ..ys], Both hx sx, Both hy sy =>
      let same: x = y :=
        match List.memPermElim [y, ..ys] [x, ..xs] (List.permSym [x, ..xs] [y, ..ys] p) y (Inl byComputing) with
          | Inl e => e
          | Inr my =>
            match List.memPermElim [x, ..xs] [y, ..ys] p x (Inl byComputing) with
              | Inl e => e.flipped
              | Inr mx =>
                antisymm x y
                  (List.sortedHeadLe le trans x y xs (Both hx sx) my)
                  (List.sortedHeadLe le trans y x ys (Both hy sy) mx)
      let rest: xs = ys := List.sortedPermEq le trans antisymm xs ys sx sy (q =>
        Nat.addCancelLeft
          (Bool.toNat (q x))
          (List.occurrences xs q)
          (List.occurrences ys q)
          (calc Bool.toNat (q x) + List.occurrences xs q
            _ = List.occurrences [x, ..xs] q := (List.occurrencesCons xs x q).flipped
            _ = List.occurrences [y, ..ys] q := p q
            _ = Bool.toNat (q y) + List.occurrences ys q := List.occurrencesCons ys y q
            _ = Bool.toNat (q x) + List.occurrences ys q :=
              Eq.cong (t => Bool.toNat (q t) + List.occurrences ys q) same.flipped))
      rewrite same, rest

--| Two lists without repeats, sorted by the same order, with the same
--| members, are equal, when the order puts no two different elements both
--| ways round. [`List.sortedPermEq`] for lists known only by their members.
theorem List.sortedEqOfMembers ∀ [auto eq: DecEq a] (le: a → a → Bool)
    (trans: ∀ (x y z: a) => le x y = True → le y z = True → le x z = True)
    (antisymm: ∀ (x y: a) => le x y = True → le y x = True → x = y) (xs ys: List a)
    (dx: List.Distinct xs)
    (dy: List.Distinct ys)
    (sx: List.Sorted le xs)
    (sy: List.Sorted le ys)
    (there: xs ⊆ ys)
    (back: ys ⊆ xs):
    xs = ys :=
  List.sortedPermEq le trans antisymm xs ys sx sy (List.permOfSameMembers xs ys dx dy there back)

--| A list sorted by an `Ord` is the sort of any list with the same elements.
theorem List.sortOfSorted ∀ [auto ord: Ord a] (xs ys: List a)
    (sorted: List.Sorted (x y => Ordering.isLessEq (Ord.compare x y)) ys)
    (same: List.Perm ys xs):
    ys = xs.sort :=
  List.sortedPermEq
    (x y => Ordering.isLessEq (Ord.compare x y))
    Ord.isLessEqTrans
    Ord.isLessEqAntisymm
    ys
    xs.sort
    sorted
    (List.sortSorted xs)
    (List.permTrans ys xs xs.sort same (List.permSym xs.sort xs (List.sortPerm xs)))

--| Lists with the same elements sort to the same list.
theorem List.sortEqOfPerm ∀ [auto ord: Ord a] (xs ys: List a) (same: List.Perm xs ys): xs.sort = ys.sort :=
  List.sortOfSorted ys xs.sort (List.sortSorted xs) (List.permTrans xs.sort xs ys (List.sortPerm xs) same)

--| For numbers, sorted by `Nat.leq`.
theorem List.sortOfSortedNat ∀ (xs ys: List Nat)
    (sorted: List.Sorted Nat.leq ys)
    (same: List.Perm ys xs):
    ys = xs.sort :=
  List.sortOfSorted xs ys
    (List.sortedCong Nat.leq
      (x y => Ordering.isLessEq (Nat.compare x y))
      (x y => (Nat.compareLeq x y).flipped)
      ys
      sorted)
    same

--| Without `x` in the list, nothing is taken out.
theorem List.removeFirstAbsent ∀ [auto eq: DecEq a] (xs: List a) (x: a) (n: x ∉ xs): xs.removeFirst x = xs :=
  match xs with
    | [] => byComputing
    | [y, ..ys] =>
      match DecEq.split y x with
        | Inl same => (n (Inl same)).impossible
        | Inr apart => rewrite DecEq.ifNe apart _ _, List.removeFirstAbsent ys x (m => n (Inr m))

--| With `x` in the list, `x` and the rest are the list in another order.
theorem List.occurrencesRemoveFirst [auto eq: DecEq a]:
    ∀ (ys: List a) (x ∈ ys) => ∀ (p: a → Bool) => List.occurrences ys p
      = Bool.toNat (p x) + List.occurrences (ys.removeFirst x) p
  | [], x, m, p => m.impossible
  | [y, ..ys], x, m, p =>
    match DecEq.split y x with
      | Inl same => rewrite List.occurrencesCons ys y p, DecEq.ifEq same _ _, same
      | Inr apart =>
        let later: x ∈ ys := match m with
          | Inl same => (apart same).impossible
          | Inr rest => rest
        rewrite List.occurrencesCons ys y p,
            DecEq.ifNe apart _ _,
            List.occurrencesCons (ys.removeFirst x) y p,
            List.occurrencesRemoveFirst ys x later p then
          Nat.addLeftComm (Bool.toNat (p y)) (Bool.toNat (p x)) _

theorem List.permRemoveFirst ∀ [auto eq: DecEq a] (ys: List a) (x: a)
    (m: x ∈ ys):
    List.Perm [x, ..ys.removeFirst x] ys :=
  p => Eq.trans (List.occurrencesCons (ys.removeFirst x) x p) (Eq.flipped (List.occurrencesRemoveFirst ys x m p))

--| The element at an index, put before the others, is the list in another
--| order: [`List.permRemoveFirst`] by place, for any type.
theorem List.permRemoveAt ∀ (xs: List a) (index: Nat) (x: a)
    (found: xs.get index = Some x):
    List.Perm [x, ..xs.removeAt index] xs :=
  match xs, index with
    | [_, .._], Zero => p => rewrite Option.someInjective found
    | [first, ..rest], Succ later => p =>
      let deeper := List.permRemoveAt rest later x found p
      rewrite List.occurrencesCons rest first p,
          <- deeper,
          List.occurrencesCons [first, ..rest.removeAt later] x p,
          List.occurrencesCons (rest.removeAt later) first p,
          List.occurrencesCons (rest.removeAt later) x p then
        Nat.addLeftComm (Bool.toNat (p x)) (Bool.toNat (p first)) _

theorem List.lengthRemoveFirst ∀ [auto eq: DecEq a] (ys: List a) (x: a)
    (m: x ∈ ys):
    List.length ys = Succ (List.length (ys.removeFirst x)) :=
  Eq.flipped (List.permLength [x, ..ys.removeFirst x] ys (List.permRemoveFirst ys x m))

--| Taking the same element off the front of one list and out of the other
--| leaves a permutation.
theorem List.permRemoveFirstOfCons ∀ [auto eq: DecEq a] (x: a) (xs ys: List a)
    (same: List.Perm [x, ..xs] ys):
    List.Perm xs (ys.removeFirst x) :=
  p =>
    Nat.addCancelLeft
      (Bool.toNat (p x))
      (List.occurrences xs p)
      (List.occurrences (ys.removeFirst x) p)
      (calc Bool.toNat (p x) + List.occurrences xs p
        _ = List.occurrences [x, ..xs] p := (List.occurrencesCons xs x p).flipped
        _ = List.occurrences ys p := same p
        _ = Bool.toNat (p x) + List.occurrences (ys.removeFirst x) p :=
          List.occurrencesRemoveFirst ys x (List.memPermElim [x, ..xs] ys same x (Inl byComputing)) p)

theorem List.sumByRemoveFirst [auto eq: DecEq a] [auto add: Add b]:
    ∀ (ys: List a) (x ∈ ys) => ∀ (f: a → b) => List.sumBy ys f = f x + List.sumBy (ys.removeFirst x) f
  | [], x, m, f => m.impossible
  | [y, ..ys], x, m, f =>
    match DecEq.split y x with
      | Inl same => rewrite DecEq.ifEq same _ _, List.sumByCons ys y f, same
      | Inr apart =>
        let later: x ∈ ys := match m with
          | Inl same => (apart same).impossible
          | Inr rest => rest
        rewrite DecEq.ifNe apart _ _,
            List.sumByCons ys y f,
            List.sumByCons (ys.removeFirst x) y f,
            List.sumByRemoveFirst ys x later f then
          Add.addLeftComm (f y) (f x) _

--| Sums and counts are the same in any order.
theorem List.sumByPerm [auto eq: DecEq a] [auto add: Add b]:
    ∀ (xs ys: List a) => List.Perm xs ys → ∀ (f: a → b) => List.sumBy xs f = List.sumBy ys f
  | [], [], same, f => byComputing
  | [], [y, ..ys], same, f => Void.impossible (Nat.zeroNotSucc (List.length ys) (List.permLength [] [y, ..ys] same))
  | [x, ..xs], ys, same, f =>
    let found: x ∈ ys := List.memPermElim [x, ..xs] ys same x (Inl byComputing)
    rewrite List.sumByCons xs x f,
        List.sumByPerm xs (ys.removeFirst x) (List.permRemoveFirstOfCons x xs ys same) f,
        List.sumByRemoveFirst ys x found f

theorem List.sumPerm ∀ [auto eq: DecEq a] [auto add: Add a] (xs ys: List a)
    (same: List.Perm xs ys):
    List.sum xs = List.sum ys :=
  List.sumByPerm xs ys same (x => x)

--| With `x` in the list, the product is `x` times the product of the rest,
--| when multiplying commutes (`comm`: std's `Mul` doesn't say it does).
theorem List.productRemoveFirst ∀ [auto eq: DecEq a] [auto mul: Mul a]
    (comm: ∀ (x y: a) => x * y = y * x)
    (ys: List a) (x: a)
    (m: x ∈ ys):
    List.product ys = x * List.product (ys.removeFirst x) :=
  match ys, m with
    | [], m => m.impossible
    | [y, ..ys], m =>
      match DecEq.split y x with
        | Inl same => rewrite DecEq.ifEq same _ _, List.productCons y ys, same
        | Inr apart =>
          let later: x ∈ ys := match m with
            | Inl same => (apart same).impossible
            | Inr rest => rest
          let rest := List.product (ys.removeFirst x)
          rewrite DecEq.ifNe apart _ _,
              List.productCons y ys,
              List.productCons y (ys.removeFirst x),
              List.productRemoveFirst comm ys x later then
            calc y * (x * rest)
              _ = (y * x) * rest := Eq.flipped (mul.assoc y x rest)
              _ = (x * y) * rest := Eq.cong (t => t * rest) (comm y x)
              _ = x * (y * rest) := mul.assoc x y rest

--| A product is the same in any order, when multiplying commutes (`comm`:
--| std's `Mul` doesn't say it does; Lean's `List.Perm.prod_eq`).
theorem List.productPerm ∀ [auto eq: DecEq a] [auto mul: Mul a]
    (comm: ∀ (x y: a) => x * y = y * x) (xs ys: List a)
    (same: List.Perm xs ys):
    List.product xs = List.product ys :=
  match xs, ys, same with
    | [], [], same => byComputing
    | [], [y, ..ys], same => Void.impossible (Nat.zeroNotSucc (List.length ys) (List.permLength [] [y, ..ys] same))
    | [x, ..xs], ys, same =>
      let found: x ∈ ys := List.memPermElim [x, ..xs] ys same x (Inl byComputing)
      rewrite List.productCons x xs,
          List.productPerm comm xs (ys.removeFirst x) (List.permRemoveFirstOfCons x xs ys same),
          List.productRemoveFirst comm ys x found

theorem List.countPerm ∀ (xs ys: List a) (same: List.Perm xs ys) (p: a → Bool): List.count xs p = List.count ys p :=
  rewrite List.countOccurrences xs p, List.countOccurrences ys p then same p

--| A `flatMap` of lists that are permutations of each other gives
--| permutations.
theorem List.permFlatMap ∀ [auto eq: DecEq a] (xs ys: List a)
    (same: List.Perm xs ys) (f: a → List b):
    List.Perm (List.flatMap xs f) (List.flatMap ys f) :=
  p =>
    rewrite List.occurrencesFlatMap f p xs, List.occurrencesFlatMap f p ys then
      List.sumByPerm xs ys same (x => List.occurrences (f x) p)

theorem List.findKeyExample: List.find [MkPair "a" 1, MkPair "b" 2, MkPair "b" 3] (x => Pair.fst x == "b")
      = Some (MkPair "b" 2) :=
  byComputing

theorem List.mergeCount ∀ (xs ys: List a) (le: a → a → Bool) (p: a → Bool):
    List.occurrences (List.merge le xs ys) p = List.occurrences xs p + List.occurrences ys p :=
  match xs, ys with
    | [], ys => byComputing
    | [x, ..xs], [] => algebra
    | [x, ..xs], [y, ..ys] =>
      Bool.inspect
        (le x y)
        (c =>
          List.occurrences (if c then [x, ..List.merge le xs [y, ..ys]] else [y, ..List.merge le [x, ..xs] ys]) p
            = List.occurrences [x, ..xs] p + List.occurrences [y, ..ys] p)
        (e =>
          algebra [
            List.mergeCount xs [y, ..ys] le p,
            List.occurrencesCons xs x p,
            List.occurrencesCons (List.merge le xs [y, ..ys]) x p
          ])
        (e =>
          algebra [
            List.mergeCount [x, ..xs] ys le p,
            List.occurrencesCons ys y p,
            List.occurrencesCons (List.merge le [x, ..xs] ys) y p
          ])

--| How many elements of all the runs satisfy `p`.
@[noReceiver]
def List.runsCount (p: a → Bool): (runs: List (Option (List a))) → Nat
  | [] => 0
  | [None, ..rest] => List.runsCount p rest
  | [Some r, ..rest] => List.occurrences r p + List.runsCount p rest

theorem List.pushRunCount ∀ (run: List a) (c: List (Option (List a))) (le: a → a → Bool) (p: a → Bool):
    List.runsCount p (List.pushRun le run c) = List.occurrences run p + List.runsCount p c :=
  match c with
    | [] | [None, .._] => byComputing
    | [Some r, ..rest] => algebra [List.pushRunCount (List.merge le r run) rest le p, List.mergeCount r run le p]

theorem List.buildRunsCount ∀ (c: List (Option (List a))) (xs: List a) (le: a → a → Bool) (p: a → Bool):
    List.runsCount p (List.buildRuns le c xs) = List.runsCount p c + List.occurrences xs p :=
  match xs with
    | [] => algebra
    | [x, ..xs] =>
      algebra [
        List.buildRunsCount (List.pushRun le [x] c) xs le p,
        List.pushRunCount [x] c le p,
        List.occurrencesCons xs x p,
        List.occurrencesCons [] x p,
        List.occurrencesNil p
      ]

theorem List.mergeRunsCount ∀ (acc: List a) (c: List (Option (List a))) (le: a → a → Bool) (p: a → Bool):
    List.occurrences (List.mergeRuns le acc c) p = List.occurrences acc p + List.runsCount p c :=
  match c with
    | [] => algebra
    | [None, ..rest] => List.mergeRunsCount acc rest le p
    | [Some r, ..rest] => algebra [List.mergeRunsCount (List.merge le r acc) rest le p, List.mergeCount r acc le p]

theorem List.sortWithPerm ∀ (xs: List a) (le: a → a → Bool): List.Perm (List.sortWith xs le) xs := p =>
  Eq.trans (List.mergeRunsCount [] (List.buildRuns le [] xs) le p) (List.buildRunsCount [] xs le p)

theorem List.sortByPerm ∀ (xs: List a) (cmp: a → a → Ordering): List.Perm (List.sortBy xs cmp) xs :=
  List.sortWithPerm xs (x y => Ordering.isLessEq (cmp x y))

theorem List.sortPerm ∀ [auto ord: Ord a] (xs: List a): List.Perm (List.sort xs) xs := List.sortByPerm xs Ord.compare

theorem List.sortLength ∀ [auto ord: Ord a] (xs: List a): List.length (List.sort xs) = List.length xs :=
  List.permLength (List.sort xs) xs (List.sortPerm xs)

--| `all` is "no element fails", so a permutation keeps it.
theorem List.allNotAny ∀ (xs: List a) (p: a → Bool): List.all xs p = ¬(List.any xs (x => ¬(p x))) := match xs with
  | [] => byComputing
  | [x, ..xs] =>
    match e: p x with
      | True => List.allNotAny xs p
      | False => byComputing

--| "No x is related to any y" read either way round.
theorem List.allNotAnyComm ∀ (related: a → b → Bool) (xs: List a) (ys: List b):
    List.all xs (x => ¬(List.any ys (y => related x y))) = List.all ys (y => ¬(List.any xs (x => related x y))) :=
  match xs with
    | [] => Eq.flipped (List.allTrue ys (y => True) (y => byComputing))
    | [x, ..xs] =>
      let unfolded :=
        List.allCong ys
          (y => ¬(List.any [x, ..xs] (x2 => related x2 y)))
          (y => ¬(related x y) ∧ ¬(List.any xs (x2 => related x2 y)))
          (y =>
            match r: related x y with
              | True => byComputing
              | False => byComputing)
      rewrite unfolded,
          List.allAnd ys (y => ¬(related x y)) (y => ¬(List.any xs (x2 => related x2 y))),
          <- List.allNotAnyComm related xs ys,
          List.allNotAny ys (y => ¬(related x y)),
          List.anyCong ys (y => ¬(¬(related x y))) (y => related x y) (y => cases)

theorem List.allPerm ∀ (xs ys: List a) (h: List.Perm xs ys) (p: a → Bool): List.all xs p = List.all ys p :=
  rewrite List.allNotAny xs p, List.allNotAny ys p, List.anyPerm xs ys h (x => ¬(p x))

theorem List.sortOnEq ∀ [auto ord: Ord k] (xs: List a) (key: a → k):
    List.sortOn xs key = List.sortBy xs (x y => Ord.compare (key x) (key y)) :=
  byComputing

theorem List.sortOnPerm ∀ [auto ord: Ord k] (xs: List a) (key: a → k): List.Perm (List.sortOn xs key) xs :=
  List.sortByPerm xs (x y => Ord.compare (key x) (key y))

theorem List.sortDescendingPerm ∀ [auto ord: Ord a] (xs: List a): List.Perm (List.sortDescending xs) xs :=
  List.sortByPerm xs (x y => Ord.compare y x)

theorem List.sortOnDescendingPerm ∀ [auto ord: Ord k] (xs: List a) (key: a → k):
    List.Perm (List.sortOnDescending xs key) xs :=
  List.sortByPerm xs (x y => Ord.compare (key y) (key x))

--| Sorted downwards by key: each key is at least the next.
theorem List.sortOnDescendingSorted ∀ [auto ord: Ord k] (xs: List a) (key: a → k):
    List.Sorted (x y => Ordering.isLessEq (Ord.compare (key y) (key x))) (List.sortOnDescending xs key) :=
  List.sortBySorted (x y => Ord.compare (key y) (key x)) (x y => Ord.leTotal (key y) (key x)) xs

--| Sorted by key: each key is at most the next.
theorem List.sortOnSorted ∀ [auto ord: Ord k] (xs: List a) (key: a → k):
    List.Sorted (x y => Ordering.isLessEq (Ord.compare (key x) (key y))) (List.sortOn xs key) :=
  List.sortBySorted (x y => Ord.compare (key x) (key y)) (x y => Ord.leTotal (key x) (key y)) xs

--| The keys of the sorted list are the sorted keys.
theorem List.sortOnMap ∀ [auto ord: Ord k] (xs: List a) (key: a → k):
    List.map (List.sortOn xs key) key = List.sort (List.map xs key) :=
  List.sortByMap xs key Ord.compare (x y => Ord.compare (key x) (key y)) (x y => byComputing)

-- dedupAdjacent -------------------------------------------------------------

--| What `List.dedupAdjacentAfter` keeps was in the list.
theorem List.memDedupAdjacentAfter ∀ [auto eq: DecEq a] (x previous: a) (xs: List a)
    (m: x ∈ List.dedupAdjacentAfter previous xs):
    x ∈ xs :=
  match xs with
    | [y, ..ys] =>
      match e: y == previous with
        | True => Inr (List.memDedupAdjacentAfter x previous ys m)
        | False =>
          match m with
            | Inl q => Inl q
            | Inr rest => Inr (List.memDedupAdjacentAfter x y ys rest)

--| `List.dedupAdjacentAfter` drops only elements equal to the one before.
theorem List.memDedupAdjacentAfterIntro ∀ [auto eq: DecEq a] (x previous: a) (xs: List a)
    (m: x ∈ xs):
    (previous = x) ∨ (x ∈ List.dedupAdjacentAfter previous xs) :=
  match xs with
    | [y, ..ys] =>
      match e: y == previous with
        | True =>
          match m with
            | Inl q => Inl (Eq.trans e.read.flipped q)
            | Inr rest => List.memDedupAdjacentAfterIntro x previous ys rest
        | False =>
          match m with
            | Inl q => Inr (Inl q)
            | Inr rest =>
              match List.memDedupAdjacentAfterIntro x y ys rest with
                | Inl q => Inr (Inl q)
                | Inr later => Inr (Inr later)

--| What `List.dedupAdjacent` keeps was in the list.
theorem List.memDedupAdjacentElim ∀ [auto eq: DecEq a] (x: a) (xs: List a) (m: x ∈ List.dedupAdjacent xs): x ∈ xs :=
  match xs, m with
    | [], m => m
    | [y, ..ys], Inl q => Inl q
    | [y, ..ys], Inr rest => Inr (List.memDedupAdjacentAfter x y ys rest)

--| `List.dedupAdjacent` keeps every value.
theorem List.memDedupAdjacentIntro ∀ [auto eq: DecEq a] (x: a) (xs: List a) (m: x ∈ xs): x ∈ List.dedupAdjacent xs :=
  match xs, m with
    | [], m => m
    | [y, ..ys], Inl q => Inl q
    | [y, ..ys], Inr rest =>
      match List.memDedupAdjacentAfterIntro x y ys rest with
        | Inl q => Inl q
        | Inr later => Inr later

--| `List.dedupAdjacent` keeps a list sorted.
theorem List.sortedDedupAdjacentAfter ∀ [auto eq: DecEq a] (le: a → a → Bool) (previous: a) (xs: List a)
    (s: List.Sorted le [previous, ..xs]):
    List.Sorted le [previous, ..List.dedupAdjacentAfter previous xs] :=
  match xs, s with
    | [], s => s
    | [y, ..ys], Both first rest =>
      match e: y == previous with
        | True => List.sortedDedupAdjacentAfter le previous ys (rewrite e.read at rest)
        | False => Both first (List.sortedDedupAdjacentAfter le y ys rest)

theorem List.sortedDedupAdjacent ∀ [auto eq: DecEq a] (le: a → a → Bool) (xs: List a)
    (s: List.Sorted le xs):
    List.Sorted le (List.dedupAdjacent xs) :=
  match xs with
    | [] => s
    | [y, ..ys] => List.sortedDedupAdjacentAfter le y ys s

--| A sum over the first n + 1 numbers is the first term and the sum over the rest.
theorem List.sumByRangeSucc ∀ [auto add: Add c] (f: Nat → c) (n: Nat):
    List.sumBy (List.range 0 (Succ n)) f = f 0 + List.sumBy (List.range 0 n) (i => f (Succ i)) :=
  rewrite List.sumByCons (List.rangeFrom n 1) 0 f, List.sumByRangeShift f n 0

--| Removing one element keeps the rest: everything left in
--| `ys.removeFirst x` was in `ys`.
theorem List.memRemoveFirstElim ∀ [auto eq: DecEq a] (ys: List a) (x y: a) (member: y ∈ ys.removeFirst x): y ∈ ys :=
  match ys with
    | [first, ..ys] =>
      match DecEq.split first x with
        | Inl same => Inr (rewrite DecEq.ifEq same _ _ at member then member)
        | Inr apart =>
          rewrite DecEq.ifNe apart _ _ at member then
            match member with
              | Inl same => Inl same
              | Inr later => Inr (List.memRemoveFirstElim ys x y later)

--| `removeFirst x` loses only `x`: an element different from `x` that was in
--| the list is still there.
theorem List.memRemoveFirstIntro ∀ [auto eq: DecEq a] (ys: List a) (x y: a)
    (apart: y ≠ x)
    (member: y ∈ ys):
    y ∈ ys.removeFirst x :=
  match ys with
    | [first, ..ys] =>
      match DecEq.split first x with
        | Inl equal =>
          rewrite DecEq.ifEq equal _ _ then
            match member with
              | Inl same => Void.impossible (apart (Eq.trans same.flipped equal))
              | Inr later => later
        | Inr different =>
          rewrite DecEq.ifNe different _ _ then
            match member with
              | Inl same => Inl same
              | Inr later => Inr (List.memRemoveFirstIntro ys x y apart later)

--| Removing `x` leaves every other element as it was:
--| [`List.memRemoveFirstElim`] and [`List.memRemoveFirstIntro`] as one
--| statement, for an element that isn't `x`.
theorem List.memRemoveFirst ∀ [auto eq: DecEq a] [ys: List a] [x y: a] (apart: y ≠ x): y ∈ ys.removeFirst x ↔ y ∈ ys :=
  {
    forward = member => List.memRemoveFirstElim ys x y member,
    backward = member => List.memRemoveFirstIntro ys x y apart member
  }

--| Removing an element from a list without repeats leaves a list without
--| repeats that no longer holds the element.
theorem List.distinctRemoveFirst ∀ [auto eq: DecEq a] (ys: List a) (x: a) (h: ys.Distinct):
    (ys.removeFirst x).Distinct ∧ x ∉ ys.removeFirst x :=
  match ys, h with
    | [], distinct => Both Trivial (member => member)
    | [first, ..ys], (Both fresh distinct) =>
      match DecEq.split first x with
        | Inl equal => rewrite DecEq.ifEq equal _ _ then Both distinct (rewrite <- equal then fresh)
        | Inr apart =>
          rewrite DecEq.ifNe apart _ _ then
            match List.distinctRemoveFirst ys x distinct with
              | Both restDistinct absent =>
                Both (Both (member => fresh (List.memRemoveFirstElim ys x first member)) restDistinct) (match
                  | Inl same => (apart same).impossible
                  | Inr later => absent later)

--| The terms where `f` is not zero that `ys` has are in `rest`, once `x` is taken from both.
theorem List.sumByDistinctNonzeroThere ∀ [auto eq: DecEq a] [auto add: Add c] (f: a → c) (x: a) (rest ys: List a)
    (fresh: ¬(x ∈ rest))
    (there: ∀ (y: a) => f y ≠ Add.zero → y ∈ [x, ..rest] → y ∈ ys):
    (∀ (y: a) => f y ≠ Add.zero → y ∈ rest → y ∈ ys.removeFirst x) :=
  y nonzero member =>
    List.memRemoveFirstIntro ys x y
      (same => fresh (Eq.subst (z => z ∈ rest) same member))
      (there y nonzero (Inr member))

--| The terms where `f` is not zero that `rest` has are in `ys`, once `x` is taken from both.
theorem List.sumByDistinctNonzeroBack ∀ [auto eq: DecEq a] [auto add: Add c] (f: a → c) (x: a) (rest ys: List a)
    (absent: ¬(x ∈ ys.removeFirst x))
    (back: ∀ (y: a) => f y ≠ Add.zero → y ∈ ys → y ∈ [x, ..rest]):
    (∀ (y: a) => f y ≠ Add.zero → y ∈ ys.removeFirst x → y ∈ rest) :=
  y nonzero member =>
    match back y nonzero (List.memRemoveFirstElim ys x y member) with
      | Inl same => Void.impossible (absent (Eq.subst (z => z ∈ ys.removeFirst x) same.flipped member))
      | Inr later => later

--| Two lists without repeats that hold the same elements where `f` is not
--| zero have the same `sumBy f`: elements where `f` is zero add nothing, so
--| the lists may differ in those.
--|
--| Proof idea: by induction on `xs`. A head where `f` is zero is dropped; any
--| other head is in `ys`, and is taken out of both lists
--| ([`List.sumByRemoveFirst`]), which keeps them without repeats.
theorem List.sumByDistinctNonzero ∀ [auto eq: DecEq a] [auto add: Add c] [auto eqValue: DecEq c] (f: a → c)
    (xs ys: List a) (distinctX: xs.Distinct) (distinctY: ys.Distinct)
    (there: ∀ (x: a) => f x ≠ Add.zero → x ∈ xs → x ∈ ys)
    (back: ∀ (x: a) => f x ≠ Add.zero → x ∈ ys → x ∈ xs):
    xs.sumBy f = ys.sumBy f :=
  match xs, distinctX with
    | [], distinctX =>
      Eq.flipped
        (List.sumByEachZero ys f (x member =>
          match zero: f x == Add.zero with
            | True => zero.read
            | False => Void.impossible (back x (DecEq.soundFalse (f x) Add.zero zero) member)))
    | [x, ..rest], (Both fresh distinctRest) =>
      Eq.trans
        (List.sumByCons rest x f)
        (match zero: f x == Add.zero with
          | True =>
            calc f x + rest.sumBy f
              _ = Add.zero + rest.sumBy f := Eq.cong (t => t + rest.sumBy f) zero.read
              _ = rest.sumBy f := add.zeroAdd (rest.sumBy f)
              _ = ys.sumBy f :=
                List.sumByDistinctNonzero f rest ys distinctRest distinctY
                  (y nonzero member => there y nonzero (Inr member))
                  (y nonzero member =>
                    match back y nonzero member with
                      | Inl same => Void.impossible (nonzero (rewrite <- same then zero.read))
                      | Inr later => later)
          | False =>
            let nonzero: f x ≠ Add.zero := DecEq.soundFalse (f x) Add.zero zero
            let found := there x nonzero (Inl byComputing)
            match List.distinctRemoveFirst ys x distinctY with
              | Both restDistinct absent =>
                Eq.trans
                  (Eq.cong
                    (total => f x + total)
                    (List.sumByDistinctNonzero f rest
                      (ys.removeFirst x)
                      distinctRest
                      restDistinct
                      (List.sumByDistinctNonzeroThere f x rest ys fresh there)
                      (List.sumByDistinctNonzeroBack f x rest ys absent back)))
                  (Eq.flipped (List.sumByRemoveFirst ys x found f)))

--| What `takeRight` leaves is what `dropRight` takes away: the two join to the list.
theorem List.appendDropRightTakeRight ∀ (xs: List a) (n: Nat):
    List.append (List.dropRight xs n) (List.takeRight xs n) = xs :=
  List.appendTakeDrop xs (List.length xs - n)

--| Taking the last `0` elements gives nothing.
theorem List.takeRightZero ∀ (xs: List a): List.takeRight xs 0 = [] := List.dropLength xs

--| Taking at least the whole length gives the list back.
theorem List.takeRightAll ∀ (xs: List a) (n: Nat) (h: List.length xs ≤ n): List.takeRight xs n = xs :=
  rewrite Nat.subEqZero (List.length xs) n h

--| The last `n` elements number `n`, or the whole list's length if that is less.
theorem List.lengthTakeRight ∀ (xs: List a) (n: Nat): List.length (List.takeRight xs n) = Nat.min n (List.length xs) :=
  match e: Nat.leq n (List.length xs) with
    | True =>
      let sum := List.lengthDrop xs (List.length xs - n) (Nat.subLe (List.length xs) n)
      arithmetic
    | False =>
      let past: List.length xs ≤ n := Nat.lessLe (List.length xs) n e.read
      Eq.cong List.length (List.takeRightAll xs n past)

--| The last `n` elements are the first `n` of the reversed list, reversed:
--| `xs.takeRight n = (xs.reverse.take n).reverse`.
--| Proof idea: split `xs` at `length - n` and reverse, so the reversed list
--| starts with the reversed tail, which is exactly `n` long (or all of it,
--| when `n` is past the end).
theorem List.takeRightReverse ∀ (xs: List a) (n: Nat):
    List.takeRight xs n = List.reverse (List.take (List.reverse xs) n) :=
  Bool.inspect
    (Nat.leq n (List.length xs))
    (c => List.takeRight xs n = List.reverse (List.take (List.reverse xs) n))
    (e =>
      let cut := List.length xs - n
      let split: List.append (List.take xs cut) (List.drop xs cut) = xs := List.appendTakeDrop xs cut
      let sum := List.lengthDrop xs cut (Nat.subLe (List.length xs) n)
      let size: List.length (List.reverse (List.drop xs cut)) = n :=
        Eq.trans (List.lengthReverse (List.drop xs cut)) arithmetic
      let reversed: List.reverse xs = List.append (List.reverse (List.drop xs cut)) (List.reverse (List.take xs cut)) :=
        Eq.trans (Eq.cong List.reverse split.flipped) (List.reverseAppend (List.take xs cut) (List.drop xs cut))
      let front: List.take (List.reverse xs) n = List.reverse (List.drop xs cut) :=
        Eq.trans
          (Eq.cong (l => List.take l n) reversed)
          (List.takeAppendLength (List.reverse (List.drop xs cut)) (List.reverse (List.take xs cut)) n size)
      Eq.trans (List.reverseReverse (List.drop xs cut)).flipped (Eq.cong List.reverse front.flipped))
    (e =>
      let past: List.length xs ≤ n := Nat.lessLe (List.length xs) n e.read
      let size := List.lengthReverse xs
      let whole: List.take (List.reverse xs) n = List.reverse xs := List.takeAll (List.reverse xs) n arithmetic
      calc List.takeRight xs n
        _ = xs := List.takeRightAll xs n past
        _ = List.reverse (List.reverse xs) := (List.reverseReverse xs).flipped
        _ = List.reverse (List.take (List.reverse xs) n) := Eq.cong List.reverse whole.flipped)
