--| Stepped ranges and strided slices: `List.stepRange`, the numbers `from`,
--| `from + step`, … below `until`, and `List.everyNth`, every `step`-th element
--| of a list from an index (Python's `xs[from::step]`), with their facts.
-- Its own file, as `List.unfold` is: the facts need the division lemmas,
-- which need the toolkit.

--| How many numbers `List.stepRange` gives for a gap of `len` between its ends:
--| the number of steps of `step` that start inside it, `⌈len / step⌉`.
--| Step 0 gives one number, unless the gap is empty.
def List.stepCount (len step: Nat): Nat := match step with
  | Zero => Nat.min 1 len
  | Succ k => Nat.ceilDiv len (Succ k)

--| `count` numbers from `start`, `step` apart: `List.stepRangeFrom 3 1 4` is
--| `[1, 5, 9]`. The shape recursion and induction on [`List.stepRange`] go
--| through, as [`List.rangeFrom`] is for `List.range`.
def List.stepRangeFrom (count start step: Nat): List Nat := match count with
  | Zero => []
  | Succ n => [start, ..List.stepRangeFrom n (start + step) step]

--| The numbers from `from` up to, not including, `until`, `step` apart:
--| `List.stepRange 1 10 3` is `[1, 4, 7]`, and a step that doesn't divide the gap
--| stops at the last number below `until`. Empty when `until ≤ from`. Step 0
--| gives just `[from]` (empty when `until ≤ from`): it is the choice under which
--| [`List.memStepRange`] holds for every step, since `x % 0 = x`. Built directly,
--| O(the count): not a filter over `from ..< until`. Facts: [`List.memStepRange`],
--| [`List.lengthStepRange`] and [`List.stepRangeOne`].
def List.stepRange (from until step: Nat): List Nat := List.stepRangeFrom (List.stepCount (until - from) step) from step

test "List.stepRange" :=
  List.stepRange 1 10 3 == [1, 4, 7] ∧ List.stepRange 0 9 3 == [0, 3, 6] ∧ List.stepRange 0 10 5 == [0, 5]

test "List.stepRange, empty and offset past the end" :=
  List.stepRange 5 5 2 == [] ∧ List.stepRange 5 1 2 == [] ∧ List.stepRange 4 5 7 == [4] ∧ List.stepRange 0 0 1 == []

test "List.stepRange, step 0 and step 1" :=
  List.stepRange 2 9 0 == [2]
    ∧ List.stepRange 9 2 0 == []
    ∧ List.stepRange 3 3 0 == []
    ∧ List.stepRange 2 6 1 == [2, 3, 4, 5]

test "List.stepRangeFrom" := List.stepRangeFrom 3 1 4 == [1, 5, 9] ∧ List.stepRangeFrom 0 1 4 == []

--| `xs.everyNth step (from := r)` with the first `r` elements already dropped:
--| the head, then the head of what is left after `step - 1` more are dropped, and
--| so on. Step 0 stops after the head.
@[noReceiver]
def List.everyNthFrom (step: Nat) (xs: List a): List a
    decreasing List.length xs
:=
  match xs with
    | [] => []
    | [y, ..ys] =>
      match step with
        | Zero => [y]
        | Succ k => [
          y,
          ..List.everyNthFrom step
            (List.drop ys k)
            [decreasing := Nat.leLessSucc (List.length (List.drop ys k)) (List.length ys) (List.lengthDropLe ys k)]
        ]

--| Every `step`-th element, starting at index `from`: Python's `xs[from::step]`.
--| `[0, 1, 2, 3, 4, 5, 6].everyNth 3 (from := 1)` is `[1, 4]`, and `xs.everyNth 2` is
--| the elements at even indexes. Step 0 gives just the element at `from`; an index
--| past the end gives `[]`. O(the length of `xs`): the list is walked once. On the
--| numbers `a ..< b` it is [`List.stepRange`] (`List.everyNthRange`), which builds
--| only the numbers kept.
def List.everyNth (xs: List a) (step: Nat) (from: Nat := 0): List a := List.everyNthFrom step (List.drop xs from)

test "List.everyNth" :=
  [0, 1, 2, 3, 4, 5, 6].everyNth 3 == [0, 3, 6]
    ∧ [0, 1, 2, 3, 4, 5, 6].everyNth 3 (from := 1) == [1, 4]
    ∧ [0, 1, 2, 3, 4, 5].everyNth 2 (from := 1) == [1, 3, 5]

test "List.everyNth, a step that doesn't divide, step 0, offset past the end" :=
  [0, 1, 2, 3, 4].everyNth 4 == [0, 4]
    ∧ [0, 1, 2, 3, 4].everyNth 0 (from := 2) == [2]
    ∧ [0, 1, 2].everyNth 2 (from := 3) == []
    ∧ ([]: List Nat).everyNth 1 == []

--| `List.stepRangeFrom c s p` has `c` numbers.
theorem List.lengthStepRangeFrom ∀ (c s p: Nat): List.length (List.stepRangeFrom c s p) = c := match c with
  | Zero => byComputing
  | Succ n => rewrite List.lengthStepRangeFrom n (s + p) p

--| The number at index `i` of `List.stepRangeFrom c s p`, for `i < c`, is `s + i * p`.
theorem List.getStepRangeFrom ∀ (c s p i: Nat) (h: i < c): List.get (List.stepRangeFrom c s p) i = Some (s + i * p) :=
  match c, i with
    | Succ n, Zero => byComputing
    | Succ n, Succ j => rewrite List.getStepRangeFrom n (s + p) p j arithmetic then Eq.cong Some arithmetic

--| The numbers of `List.stepRangeFrom c s p` are `s + i * p` for the indexes `i < c`.
theorem List.memStepRangeFrom ∀ (x c s p: Nat): x ∈ List.stepRangeFrom c s p ↔ ∃ (i: Nat) => i < c ∧ x = s + i * p :=
  match c with
    | Zero => { forward = .impossible, backward = (i, lt, e) => Void.impossible arithmetic }
    | Succ n => {
      forward = match
        | Inl e => (0, arithmetic, arithmetic)
        | Inr m =>
          let (i, lt, e) := (List.memStepRangeFrom x n (s + p) p).forward m
          (Succ i, arithmetic, arithmetic),
      backward = (i, lt, e) =>
        match i with
          | Zero => Inl arithmetic
          | Succ j => Inr ((List.memStepRangeFrom x n (s + p) p).backward (j, arithmetic, arithmetic))
    }

--| A number is in `List.stepRange a b p` exactly when it is in `a ..< b` and a
--| whole number of steps from `a`. Holds for every step, `p = 0` included, since
--| `x % 0 = x`.
theorem List.memStepRange ∀ (x a b p: Nat): x ∈ List.stepRange a b p ↔ (a ≤ x < b ∧ (x - a) % p = 0) := {
  forward = m =>
    let (i, lt, e) := (List.memStepRangeFrom x (List.stepCount (b - a) p) a p).forward m
    match p with
      | Zero => arithmetic
      | Succ k =>
        let below: i * Succ k < b - a := Nat.ltOfNotLe (b - a) (i * Succ k) (small =>
          let covered := Nat.ceilDivLe (b - a) i (Succ k) small
          Void.impossible arithmetic)
        Both
          (Both arithmetic arithmetic)
          (rewrite (arithmetic: x - a = i * Succ k) then
            Nat.modMulOfModZero i (Succ k) (Succ k) (Nat.modSelf (Succ k))),
  backward = (Both (Both lo hi) r) =>
    (List.memStepRangeFrom x (List.stepCount (b - a) p) a p).backward
      (match p with
        | Zero => (0, arithmetic, arithmetic)
        | Succ k =>
          let t := (x - a) / Succ k
          let exact: x - a = t * Succ k := arithmetic [Nat.divMulLe (x - a) (Succ k)]
          (
            t,
            Nat.ltOfNotLe (Nat.ceilDiv (b - a) (Succ k)) t (big =>
              let covered := Nat.leMulOfCeilDivLe (b - a) t (Succ k) big
              Void.impossible arithmetic),
            arithmetic
          ))
}

--| `x ∈ List.stepRange a b p` gives `a ≤ x < b`; for `arithmetic` and `auto`, which
--| take a hypothesis of that form apart into the two bounds with it, as with
--| [`List.memRangeBounds`]. The other direction needs the step's own condition,
--| so it isn't read back: use [`List.memStepRange`].
theorem List.memStepRangeBounds ∀ (x a b p: Nat) (m: x ∈ List.stepRange a b p): a ≤ x < b :=
  match (List.memStepRange x a b p).forward m with | Both bounds _ => bounds

--| `List.stepRange a b p` has `List.stepCount (b - a) p` numbers.
theorem List.lengthStepRange ∀ (a b p: Nat): List.length (List.stepRange a b p) = List.stepCount (b - a) p :=
  List.lengthStepRangeFrom (List.stepCount (b - a) p) a p

--| For a step that isn't 0, `List.stepRange a b p` has `(b - a + p - 1) / p` numbers:
--| the gap divided by the step, rounded up.
theorem List.lengthStepRangePositive ∀ (a b p: Nat)
    [auto ok: p ≠ 0]:
    List.length (List.stepRange a b p) = (b - a + p - 1) / p :=
  match p with
    | Zero => (ok byComputing).impossible
    | Succ k => List.lengthStepRange a b (Succ k)

--| The number at index `i` of `List.stepRange a b p` is `a + i * p`, while `i` is
--| inside the range.
theorem List.getStepRange ∀ (a b p i: Nat)
    (h: i < List.length (List.stepRange a b p)):
    List.get (List.stepRange a b p) i = Some (a + i * p) :=
  List.getStepRangeFrom (List.stepCount (b - a) p) a p i (rewrite List.lengthStepRange a b p at h)

--| A step of 1 gives the plain range: `List.stepRange a b 1` is `a ..< b`.
theorem List.stepRangeOne ∀ (a b: Nat): List.stepRange a b 1 = List.range a b := calc List.stepRange a b 1
  _ = List.stepRangeFrom (b - a) a 1 :=
    Eq.cong (c => List.stepRangeFrom c a 1) (arithmetic: List.stepCount (b - a) 1 = b - a)
  _ = List.rangeFrom (b - a) a := List.stepRangeFromOne (b - a) a

--| A step of 1 from `s` is the run of consecutive numbers from `s`.
theorem List.stepRangeFromOne ∀ (c s: Nat): List.stepRangeFrom c s 1 = List.rangeFrom c s := match c with
  | Zero => byComputing
  | Succ n => rewrite List.stepRangeFromOne n (s + 1)

--| Step 0 from inside the gap gives just the start.
theorem List.stepRangeZero ∀ (a b: Nat) (h: a < b): List.stepRange a b 0 = [a] :=
  Eq.cong (c => List.stepRangeFrom c a 0) (arithmetic: List.stepCount (b - a) 0 = 1)

--| Step 0 from past the end gives nothing, as every step does.
theorem List.stepRangeZeroEmpty ∀ (a b: Nat) (h: b ≤ a): List.stepRange a b 0 = [] :=
  Eq.cong (c => List.stepRangeFrom c a 0) (arithmetic: List.stepCount (b - a) 0 = 0)

test "List.stepRangeOne" := List.stepRange 3 8 1 == List.range 3 8

--| One step of `List.everyNthFrom`: the head, then the rest from `k` elements on.
theorem List.everyNthFromCons ∀ (k: Nat) (y: a) (ys: List a):
    List.everyNthFrom (Succ k) [y, ..ys] = [y, ..List.everyNthFrom (Succ k) (List.drop ys k)] :=
  rewrite List.everyNthFrom.unfold (Succ k) [y, ..ys]

--| Index `i` of `List.everyNthFrom (Succ k) xs` is index `i * Succ k` of `xs`:
--| the numbers past the end agree too, both being `None`.
theorem List.getEveryNthFrom ∀ (k: Nat) (xs: List a) (i: Nat):
    List.get (List.everyNthFrom (Succ k) xs) i = List.get xs (i * Succ k)
    decreasing List.length xs
:=
  match xs, i with
    | [], i => byComputing
    | [y, ..ys], Zero => byComputing
    | [y, ..ys], Succ j =>
      calc List.get (List.everyNthFrom (Succ k) [y, ..ys]) (Succ j)
        _ = List.get (List.everyNthFrom (Succ k) (List.drop ys k)) j :=
          Eq.cong (t => List.get t (Succ j)) (List.everyNthFromCons k y ys)
        _ = List.get (List.drop ys k) (j * Succ k) :=
          List.getEveryNthFrom k
            (List.drop ys k)
            j
            [decreasing := Nat.leLessSucc (List.length (List.drop ys k)) (List.length ys) (List.lengthDropLe ys k)]
        _ = List.get ys (k + j * Succ k) := List.getDrop ys k (j * Succ k)
        _ = List.get [y, ..ys] (Succ j * Succ k) := byComputing

--| Index `i` of `xs.everyNth p (from := r)` is index `r + i * p` of `xs`, for a
--| step that isn't 0; past the end, both are `None`.
theorem List.everyNthIndex ∀ (xs: List a) (p r i: Nat)
    [auto ok: p ≠ 0]:
    List.get (List.everyNth xs p (from := r)) i = List.get xs (r + i * p) :=
  match p with
    | Zero => (ok byComputing).impossible
    | Succ k =>
      calc List.get (List.everyNth xs (Succ k) (from := r)) i
        _ = List.get (List.drop xs r) (i * Succ k) := List.getEveryNthFrom k (List.drop xs r) i
        _ = List.get xs (r + i * Succ k) := List.getDrop xs r (i * Succ k)

--| With step 0, `List.everyNthFrom` keeps just the head.
theorem List.everyNthFromZero ∀ (xs: List a): List.everyNthFrom 0 xs = (List.get xs 0).toList := match xs with
  | [] => rewrite List.everyNthFrom.unfold 0 []
  | [y, ..ys] => rewrite List.everyNthFrom.unfold 0 [y, ..ys]

--| With step 0, `xs.everyNth 0 (from := r)` is the element at index `r`, if there is one.
theorem List.everyNthZero ∀ (xs: List a) (r: Nat): List.everyNth xs 0 (from := r) = (List.get xs r).toList :=
  calc List.everyNth xs 0 (from := r)
    _ = List.everyNthFrom 0 (List.drop xs r) := byComputing
    _ = (List.get (List.drop xs r) 0).toList := List.everyNthFromZero (List.drop xs r)
    _ = (List.get xs r).toList := Eq.cong Option.toList (List.getDrop xs r 0)

--| One more number past the first `Succ k` of the gap costs one more step.
theorem List.stepCountSucc ∀ (m k: Nat): List.stepCount (Succ m) (Succ k) = Succ (List.stepCount (m - k) (Succ k)) :=
  let first: Nat.ceilDiv (Succ m) (Succ k) = Succ (m / Succ k) := calc Nat.ceilDiv (Succ m) (Succ k)
    _ = (Succ k + m) / Succ k := Eq.cong (t => t / Succ k) arithmetic
    _ = Succ (m / Succ k) := Nat.addDivSelf (Succ k) m
  let second: Nat.ceilDiv (m - k) (Succ k) = m / Succ k := match e: Nat.leq k m with
    | True => Eq.cong (t => t / Succ k) arithmetic
    | False =>
      calc Nat.ceilDiv (m - k) (Succ k)
        _ = k / Succ k := Eq.cong (t => t / Succ k) arithmetic
        _ = 0 := Nat.divSmall k (Succ k) arithmetic
        _ = m / Succ k := (Nat.divSmall m (Succ k) arithmetic).flipped
  rewrite first, second

--| Dropping `k` from the run `List.rangeFrom m t` leaves the run `m - k` long, `k` later.
theorem List.dropRangeFrom ∀ (m t k: Nat): List.drop (List.rangeFrom m t) k = List.rangeFrom (m - k) (t + k) :=
  match m, k with
    | m, Zero => byComputing
    | Zero, Succ k => Eq.cong (c => List.rangeFrom c (t + Succ k)) (arithmetic: 0 = 0 - Succ k)
    | Succ m, Succ k =>
      calc List.drop (List.rangeFrom (Succ m) t) (Succ k)
        _ = List.drop (List.rangeFrom m (Succ t)) k := byComputing
        _ = List.rangeFrom (m - k) (Succ t + k) := List.dropRangeFrom m (Succ t) k
        _ = List.rangeFrom (Succ m - Succ k) (t + Succ k) := Eq.cong (t => List.rangeFrom (m - k) t) arithmetic

--| Keeping every `p`-th number of the run `List.rangeFrom n s` is a stepped run
--| of `List.stepCount n p` numbers.
theorem List.everyNthFromRangeFrom ∀ (p n s: Nat):
    List.everyNthFrom p (List.rangeFrom n s) = List.stepRangeFrom (List.stepCount n p) s p
    decreasing n
:=
  match p, n with
    | Zero, Zero => byComputing
    | Zero, Succ n => rewrite List.everyNthFrom.unfold 0 (List.rangeFrom (Succ n) s)
    | Succ k, Zero =>
      Eq.cong
        (c => List.stepRangeFrom c s (Succ k))
        (Eq.flipped
          (calc List.stepCount 0 (Succ k)
            _ = k / Succ k := Eq.cong (t => t / Succ k) arithmetic
            _ = 0 := Nat.divSmall k (Succ k) arithmetic))
    | Succ k, Succ m =>
      calc List.everyNthFrom (Succ k) (List.rangeFrom (Succ m) s)
        _ = [s, ..List.everyNthFrom (Succ k) (List.drop (List.rangeFrom m (Succ s)) k)] :=
          List.everyNthFromCons k s (List.rangeFrom m (Succ s))
        _ = [s, ..List.everyNthFrom (Succ k) (List.rangeFrom (m - k) (Succ s + k))] :=
          rewrite List.dropRangeFrom m (Succ s) k
        _ = [s, ..List.stepRangeFrom (List.stepCount (m - k) (Succ k)) (Succ s + k) (Succ k)] :=
          rewrite List.everyNthFromRangeFrom (Succ k) (m - k) (Succ s + k)
        _ = List.stepRangeFrom (Succ (List.stepCount (m - k) (Succ k))) s (Succ k) :=
          Eq.cong (t => [s, ..List.stepRangeFrom (List.stepCount (m - k) (Succ k)) t (Succ k)]) arithmetic
        _ = List.stepRangeFrom (List.stepCount (Succ m) (Succ k)) s (Succ k) := rewrite List.stepCountSucc m k

--| Keeping every `p`-th number of `a ..< b` is `List.stepRange a b p`; the right side
--| builds only the numbers it keeps.
theorem List.everyNthRange ∀ (a b p: Nat): List.everyNth (List.range a b) p = List.stepRange a b p :=
  calc List.everyNth (a ..< b) p
    _ = List.everyNthFrom p (List.rangeFrom (b - a) a) := byComputing
    _ = List.stepRange a b p := List.everyNthFromRangeFrom p (b - a) a

test "List.everyNthRange" :=
  List.everyNth (List.range 2 11) 4 == List.stepRange 2 11 4
    ∧ List.everyNth (List.range 2 11) 0 == List.stepRange 2 11 0

--| A stepped range with a step other than 0 rises.
theorem List.stepRangeFromRises ∀ (count start step: Nat)
    (positive: step ≠ 0):
    List.Pairwise (a b => a < b) (List.stepRangeFrom count start step) :=
  match count with
    | Zero => ()
    | Succ n =>
      Both
        (List.allOfMem _ _ (x member =>
          let (i, _, same) := (List.memStepRangeFrom x n (start + step) step).forward member
          arithmetic))
        (List.stepRangeFromRises n (start + step) step positive)

--| The numbers of a stepped range come in rising order, each once, whatever the
--| step: with step 0 there is at most one of them.
theorem List.stepRangeRises ∀ (from until step: Nat): List.Pairwise (a b => a < b) (List.stepRange from until step) :=
  if none: step = 0 then
    rewrite none then
      if some: from < until then rewrite List.stepRangeZero from until some then ((), ())
      else rewrite List.stepRangeZeroEmpty from until arithmetic then ()
  else List.stepRangeFromRises _ from step none
