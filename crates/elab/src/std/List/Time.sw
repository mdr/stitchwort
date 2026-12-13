--| How many calls `List.map`, `List.filter`, `List.foldLeft` and
--| `List.count` make (docs/syntax.md, "Time functions"), in a pure use: each
--| is linear in the list's length plus what its function costs, given as a
--| cost function (`fTime`, what one call of `f` costs on its arguments).
--| `List.pairs` is quadratic.
-- A file of its own, so that programs that never name a time function
-- don't make these.

--| `List.map` calls `f` once per element, and itself once per element and
--| once for `[]`.
theorem List.mapTimeIs ∀ (xs: List a) (f: a → b) (fTime: a → Nat):
    List.map.time xs f fTime = xs.sumBy fTime + xs.length + 1 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => arithmetic [List.mapTimeIs rest f fTime, List.sumByCons rest x fTime]

--| `List.append` walks its left list: one call per element, and one for
--| `[]`.
theorem List.appendTimeIs ∀ (xs ys: List a): List.append.time xs ys = xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [List.appendTimeIs rest ys]

--| `List.length` makes one call per element, and one for `[]`.
theorem List.lengthTimeIs ∀ (xs: List a): List.length.time xs = xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [List.lengthTimeIs rest]

test "List.lengthTimeIs" :=
  List.length.time ([]: List Nat) == 1 ∧ List.length.time [7] == 2 ∧ List.length.time [4, 5, 6] == 4

--| `List.rangeFrom` makes one call per number, and one for the end.
theorem List.rangeFromTimeIs ∀ (count start: Nat): List.rangeFrom.time count start = count + 1 := match count with
  | Zero => byComputing
  | Succ rest => arithmetic [List.rangeFromTimeIs rest (Succ start)]

test "List.rangeFromTimeIs" :=
  List.rangeFrom.time 0 3 == 1 ∧ List.rangeFrom.time 1 3 == 2 ∧ List.rangeFrom.time 5 0 == 6

--| `List.range`, which `from ..< until` and (as `List.range from (last + 1)`)
--| `from ..= last` stand for, makes two calls (itself and the subtraction)
--| and then [`List.rangeFrom`]'s: one per number and one for the end.
theorem List.rangeTimeIs ∀ (from until: Nat): List.range.time from until = until - from + 3 :=
  let exact: List.range.time from until = List.rangeFrom.time (until - from) from + 2 := arithmetic
  arithmetic [List.rangeFromTimeIs (until - from) from]

test "List.rangeTimeIs" := List.range.time 5 1 == 3 ∧ List.range.time 0 1 == 4 ∧ List.range.time 2 7 == 8

--| `List.filterStep`, which keeps an element or not, is one call.
theorem List.filterStepTimeIs ∀ (x: a) (rest: List a) (keep: Bool): List.filterStep.time x rest keep = 1 :=
  match keep with
    | True => byComputing
    | False => byComputing

--| `List.filter` calls `p` once per element, and itself and its step
--| (keep the element or not) once per element, and itself once for `[]`.
theorem List.filterTimeIs ∀ (xs: List a) (p: a → Bool) (pTime: a → Nat):
    List.filter.time xs p pTime = xs.sumBy pTime + 2 * xs.length + 1 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      arithmetic [
        List.filterTimeIs rest p pTime,
        List.sumByCons rest x pTime,
        List.filterStepTimeIs x (rest.filter p) (p x)
      ]

--| `List.foldLeft` with a function that costs at most `k` a call: `k + 1`
--| calls per element, and one for `[]`.
theorem List.foldLeftTimeAtMost ∀ (xs: List a) (initial: b) (f: b → a → b) (fTime: b → a → Nat) (k: Nat)
    (most: ∀ (acc: b) (x: a) => fTime acc x ≤ k):
    List.foldLeft.time xs initial f fTime ≤ (k + 1) * xs.length + 1 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let ih := List.foldLeftTimeAtMost rest (f initial x) f fTime k most
      let spread: (k + 1) * (rest.length + 1) = (k + 1) * rest.length + k + 1 := algebra
      arithmetic [most initial x]

--| `List.foldLeft` whose steps are paid for from a potential: a step costs `fTime`, and `p` of the accumulator before
--| and `q` of it after may differ by what `k` allows (`k` a call and `p` more before than after, `q` the other way).
--| So a fold whose cost depends on the accumulator, as a binary counter's carries do, is `(k + 1) * xs.length + 1`
--| plus the potentials' change.
theorem List.foldLeftTimeAmortised ∀ (xs: List a) (initial: b) (f: b → a → b) (fTime: b → a → Nat)
    (p q: b → Nat) (k: Nat)
    (step: ∀ (acc: b) (x: a) => fTime acc x + p acc + q (f acc x) ≤ p (f acc x) + q acc + k):
    List.foldLeft.time xs initial f fTime + p initial + q (List.foldLeft xs initial f)
      ≤ p (List.foldLeft xs initial f) + q initial + (k + 1) * xs.length + 1 :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      let ih := List.foldLeftTimeAmortised rest (f initial x) f fTime p q k step
      let spread: (k + 1) * (rest.length + 1) = (k + 1) * rest.length + k + 1 := algebra
      arithmetic [step initial x]

--| `List.foldLeft` with a function that costs exactly `k` a call.
theorem List.foldLeftTimeConstant ∀ (xs: List a) (initial: b) (f: b → a → b) (k: Nat):
    List.foldLeft.time xs initial f (acc x => k) = (k + 1) * xs.length + 1 :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      let ih := List.foldLeftTimeConstant rest (f initial x) f k
      let spread: (k + 1) * (rest.length + 1) = (k + 1) * rest.length + k + 1 := algebra
      arithmetic

--| `List.map` with a function that costs exactly `k` a call.
theorem List.mapTimeConstant ∀ (xs: List a) (f: a → b) (k: Nat):
    List.map.time xs f (x => k) = (k + 1) * xs.length + 1 :=
  let exact := List.mapTimeIs xs f (x => k)
  let spread: (k + 1) * xs.length = xs.length * k + xs.length := algebra
  arithmetic [List.sumByConstant xs k]

--| `List.map` is linear in the list's length plus what its function costs
--| in all, whatever that cost is.
theorem List.mapTimeBound: List.map.time ∈ Cost.O (xs.sumBy fTime + n) where n := xs.length :=
  Cost.ofLe _ _ 1 1 (args => arithmetic [List.mapTimeIs args.fst args.snd.fst args.snd.snd])

--| `List.sumBy` of `Nat`s is a `List.foldLeft` whose step calls `f` and `+`
--| (`addTime`, the cost of one `+`), and one call of its own, plus one for
--| the start `Add.zero` and itself.
theorem List.sumByTimeIs ∀ (xs: List a) (f fTime: a → Nat) (addTime: Nat → Nat → Nat):
    List.sumBy.time xs f fTime addTime
      = List.foldLeft.time xs 0 (acc x => acc + f x) (acc x => fTime x + addTime acc (f x) + 1) + 2 :=
  byComputing

--| `List.sumBy` of `Nat`s with an `f` costing at most `k` a call and a `+`
--| costing at most `j`: `k + j + 2` calls per element, and three more.
theorem List.sumByTimeAtMost ∀ (xs: List a) (f fTime: a → Nat) (addTime: Nat → Nat → Nat) (k j: Nat)
    (most: ∀ (x: a) => fTime x ≤ k)
    (mostAdd: ∀ (acc y: Nat) => addTime acc y ≤ j):
    List.sumBy.time xs f fTime addTime ≤ (k + j + 2) * xs.length + 3 :=
  let step: ∀ (acc: Nat) (x: a) => fTime x + addTime acc (f x) + 1 ≤ k + j + 1 := acc x =>
    arithmetic [most x, mostAdd acc (f x)]
  let fold :=
    List.foldLeftTimeAtMost xs 0 (acc x => acc + f x) (acc x => fTime x + addTime acc (f x) + 1) (k + j + 1) step
  arithmetic [List.sumByTimeIs xs f fTime addTime]

--| Folding a computation with a cost that stops at an operation (`Fail`'s
--| `stop`, which no handler resumes) costs at most what the finished case
--| costs.
theorem Effect.foldCompStopAtMost ∀ [op: Type] [res: op → Type] [a: Type] (done: a → Nat) (bound: Nat)
    (comp: Effect.Comp op res a)
    (most: ∀ (x: a) => done x ≤ bound):
    Effect.foldComp done (o rest => 0) comp ≤ bound :=
  match comp with
    | Effect.Comp.Done x => most x
    | Effect.Comp.Call o rest => arithmetic

--| Folding with a larger cost for the finished case gives a larger cost,
--| when an operation stops the computation.
theorem Effect.foldCompStopMono ∀ [op: Type] [res: op → Type] [a: Type] (small large: a → Nat)
    (comp: Effect.Comp op res a)
    (le: ∀ (x: a) => small x ≤ large x):
    Effect.foldComp small (o rest => 0) comp ≤ Effect.foldComp large (o rest => 0) comp :=
  match comp with
    | Effect.Comp.Done x => le x
    | Effect.Comp.Call o rest => arithmetic

--| Folding a sequence, when an operation stops it, folds its first part
--| with the fold of what follows as the finished case.
theorem Effect.foldCompStopBind ∀ [op: Type] [res: op → Type] [a b: Type] (done: b → Nat)
    (comp: Effect.Comp op res a)
    (next: a → Effect.Comp op res b):
    Effect.foldComp done (o rest => 0) (Effect.bind comp next)
      = Effect.foldComp (x => Effect.foldComp done (o rest => 0) (next x)) (o rest => 0) comp :=
  match comp with
    | Effect.Comp.Done x => byComputing
    | Effect.Comp.Call o rest => byComputing

--| Folding a computation with a cost that stops at an operation, when the
--| finished case costs at most a growing `bound` of the result's size: at
--| most `bound` of any `n` the folded size is at most.
theorem Effect.foldCompStopAtMostBy ∀ [op: Type] [res: op → Type] [a: Type] (done size: a → Nat)
    (bound: Nat → Nat) (n: Nat)
    (comp: Effect.Comp op res a)
    (grows: ∀ (i j: Nat) => i ≤ j → bound i ≤ bound j)
    (most: ∀ (x: a) => done x ≤ bound (size x))
    (sized: Effect.foldComp size (o rest => 0) comp ≤ n):
    Effect.foldComp done (o rest => 0) comp ≤ bound n :=
  match comp with
    | Effect.Comp.Done x => Nat.leTrans (done x) (bound (size x)) (bound n) (most x) (grows (size x) n sized)
    | Effect.Comp.Call o rest => arithmetic

--| A sum of `Nat`s that are each at most `k` is at most `k` for each element.
theorem List.sumByTimesAtMost ∀ (xs: List a) (f: a → Nat) (k: Nat)
    (most: ∀ (x: a) => f x ≤ k):
    xs.sumBy f ≤ xs.length * k :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let spread: (rest.length + 1) * k = rest.length * k + k := algebra
      arithmetic [List.sumByTimesAtMost rest f k most, List.sumByCons rest x f, most x]

--| A sum of `Nat`s that are each at most `k` times a size and `j` more is
--| at most `k` times the sizes' sum and `j` for each element.
theorem List.sumByLinearAtMost ∀ (xs: List a) (f size: a → Nat) (k j: Nat)
    (most: ∀ (x: a) => f x ≤ k * size x + j):
    xs.sumBy f ≤ k * xs.sumBy size + j * xs.length :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let ih := List.sumByLinearAtMost rest f size k j most
      calc [x, ..rest].sumBy f
        _ = f x + rest.sumBy f := List.sumByCons rest x f
        _ ≤ k * size x + j + (k * rest.sumBy size + j * rest.length) := arithmetic [most x]
        _ = k * (size x + rest.sumBy size) + j * (rest.length + 1) := algebra
        _ = k * [x, ..rest].sumBy size + j * [x, ..rest].length := rewrite List.sumByCons rest x size

--| `List.map` in a use that can only fail calls `f` on each element up to the
--| first failure, so it makes at most what the pure `List.map` does
--| (`List.mapTimeIs`): `f`'s calls on every element, and one call per element
--| and for `[]`.
theorem List.mapFailTimeLe ∀ [op: Type] [res: op → Type] (xs: List a)
    (f: a → Effect.Comp op res b) (fTime: a → Nat):
    List.map.failTime [e := Effect.Effects.Ops op res] xs f fTime ≤ xs.sumBy fTime + xs.length + 1 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let ih := List.mapFailTimeLe rest f fTime
      let stop :=
        Effect.foldCompStopAtMost
          (y => List.map.failTime [e := Effect.Effects.Ops op res] rest f fTime)
          (rest.sumBy fTime + rest.length + 1)
          (f x)
          (y => ih)
      calc List.map.failTime [e := Effect.Effects.Ops op res] [x, ..rest] f fTime
        _ = fTime x
            + Effect.foldComp (y => List.map.failTime [e := Effect.Effects.Ops op res] rest f fTime) (o r => 0) (f x)
            + 1 := byComputing
        _ ≤ [x, ..rest].sumBy fTime + [x, ..rest].length + 1 := arithmetic [List.sumByCons rest x fTime]

--| `List.map` in a use that can only fail, with a function that costs at most
--| `k` a call: `k + 1` calls per element, and one for `[]`.
theorem List.mapFailTimeAtMost ∀ [op: Type] [res: op → Type] (xs: List a)
    (f: a → Effect.Comp op res b)
    (fTime: a → Nat) (k: Nat)
    (most: ∀ (x: a) => fTime x ≤ k):
    List.map.failTime [e := Effect.Effects.Ops op res] xs f fTime ≤ (k + 1) * xs.length + 1 :=
  let sum := List.sumByTimesAtMost xs fTime k most
  let spread: (k + 1) * xs.length = xs.length * k + xs.length := algebra
  arithmetic [List.mapFailTimeLe xs f fTime, Nat.mulComm k xs.length]

--| `List.map` in a use that can only fail gives, if it finishes, a list as
--| long as `xs`: the fold of its result's length (plus `k`), which is 0 when
--| it fails, is at most `xs.length + k`.
--|
--| Proof idea: induction on `xs`, with `k` growing by one; the first
--| element's computation and then the rest's are each folded through
--| `bind` ([`Effect.foldCompStopBind`]), and a stop folds to 0.
theorem List.lengthMapFail ∀ [op: Type] [res: op → Type] (xs: List a)
    (f: a → Effect.Comp op res b) (k: Nat):
    Effect.foldComp (ys => ys.length + k) (o rest => 0) (List.map [e := Effect.Effects.Ops op res] xs f)
      ≤ xs.length + k :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      let after := (y: b) =>
        Effect.bind (List.map [e := Effect.Effects.Ops op res] rest f) (ys =>
          (Effect.Comp.Done [y, ..ys]: Effect.Comp op res (List b)))
      let tail: ∀ (y: b) => Effect.foldComp (.length + k) (o rest => 0) (after y) ≤ rest.length + 1 + k := y =>
        let moved := Effect.foldCompStopBind (.length + k) (List.map [e := Effect.Effects.Ops op res] rest f) (ys =>
          (Effect.Comp.Done [y, ..ys]: Effect.Comp op res (List b)))
        let wider :=
          Effect.foldCompStopMono
            (ys => [y, ..ys].length + k)
            (.length + (k + 1))
            (List.map [e := Effect.Effects.Ops op res] rest f)
            (ys => arithmetic)
        arithmetic [List.lengthMapFail rest f (k + 1)]
      calc Effect.foldComp (.length + k) (o rest => 0) (List.map [e := Effect.Effects.Ops op res] [x, ..rest] f)
        _ = Effect.foldComp (.length + k) (o rest => 0) (Effect.bind (f x) after) := byComputing
        _ = Effect.foldComp (y => Effect.foldComp (.length + k) (o rest => 0) (after y)) (o rest => 0) (f x) :=
          Effect.foldCompStopBind (.length + k) (f x) after
        _ ≤ [x, ..rest].length + k :=
          arithmetic [
            Effect.foldCompStopAtMost
              (y => Effect.foldComp (.length + k) (o rest => 0) (after y))
              (rest.length + 1 + k)
              (f x)
              tail
          ]

--| `List.pairs` makes exactly `(n + 1) * (n + 1)` calls for `n` elements:
--| for each element, a `map` and an `append` over those after it.
theorem List.pairsTimeIs ∀ (xs: List a): List.pairs.time xs = (xs.length + 1) * (xs.length + 1) := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    let n := rest.length
    let mapped := List.mapTimeConstant rest (y => (x, y)) 0
    let joined := List.appendTimeIs (rest.map (y => (x, y))) rest.pairs
    let same := List.lengthMap rest (y => (x, y))
    let square: (n + 1 + 1) * (n + 1 + 1) = (n + 1) * (n + 1) + 2 * n + 3 := algebra
    arithmetic [List.pairsTimeIs rest]

--| `List.pairs` is quadratic in the list's length ([`List.pairsTimeIs`]).
theorem List.pairsTimeBound: List.pairs.time ∈ Cost.O (n * n) where n := xs.length := Cost.ofLe _ _ 3 1 (xs =>
  let n := xs.length
  let square: (n + 1) * (n + 1) = n * n + 2 * n + 1 := algebra
  arithmetic [List.pairsTimeIs xs, Cost.leSquare n])

--| `Nat.succIf`, the step of [`List.count`], takes at most 3 calls.
theorem Nat.succIfTimeAtMost ∀ (n: Nat) (cond: Bool): Nat.succIf.time n cond ≤ 3 := cases cond

--| `List.count` with a test that costs at most `k` takes at most `k + 4`
--| calls per element and 2 more: it is a fold whose step is the test and
--| `Nat.succIf` ([`List.foldLeftTimeAtMost`], [`Nat.succIfTimeAtMost`]).
theorem List.countTimeAtMost ∀ (xs: List a) (p: a → Bool) (pTime: a → Nat) (k: Nat)
    (most: ∀ (x: a) => pTime x ≤ k):
    List.count.time xs p pTime ≤ (k + 4) * xs.length + 2 :=
  let fold :=
    List.foldLeftTimeAtMost xs 0 (n x => Nat.succIf n (p x)) (n x => pTime x + Nat.succIf.time n (p x)) (k + 3) (n x =>
      arithmetic [most x, Nat.succIfTimeAtMost n (p x)])
  arithmetic

--| `List.find` calls `p` on each element up to and including the first one
--| that satisfies it (all of them if none does): the elements before it
--| (`takeWhile` not `p`) each cost `p`'s calls and one call of `find`, and
--| then the found element costs `p`'s calls on it and one call, or the end
--| `[]` costs one call.
--|
--| Proof idea: induction on `xs`; a satisfying first element stops the
--| search, a failing one adds its cost to the rest's.
theorem List.findTimeIs ∀ (xs: List a) (p: a → Bool) (pTime: a → Nat):
    List.find.time xs p pTime
      = (xs.takeWhile (x => ¬(p x))).sumBy pTime
        + (xs.takeWhile (x => ¬(p x))).length
        + (match List.find xs p with
          | None => 1
          | Some y => pTime y + 1) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let ih := List.findTimeIs rest p pTime
      match p x with
        | True => byComputing
        | False => arithmetic [List.sumByCons (rest.takeWhile (x => ¬(p x))) x pTime]

--| `List.find` with a test that costs at most `k` a call: `k + 1` calls per
--| element, and one for `[]`, whatever the list holds.
theorem List.findTimeAtMost ∀ (xs: List a) (p: a → Bool) (pTime: a → Nat) (k: Nat)
    (most: ∀ (x: a) => pTime x ≤ k):
    List.find.time xs p pTime ≤ (k + 1) * xs.length + 1 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let ih := List.findTimeAtMost rest p pTime k most
      let spread: (k + 1) * (rest.length + 1) = (k + 1) * rest.length + k + 1 := algebra
      match p x with
        | True => arithmetic [most x]
        | False => arithmetic [most x]

--| [`List.findTimeAtMost`] for a test whose cost is bounded only on the
--| list's members: `k + 1` calls per element, and one for `[]`.
--|
--| Proof idea: induction on `xs`, passing the bound on to the rest's members.
theorem List.findTimeAtMostOn ∀ (xs: List a) (p: a → Bool) (pTime: a → Nat) (k: Nat)
    (most: ∀ (x ∈ xs) => pTime x ≤ k):
    List.find.time xs p pTime ≤ (k + 1) * xs.length + 1 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let ih := List.findTimeAtMostOn rest p pTime k (y member => most y (Inr member))
      let first := most x (Inl byComputing)
      let spread: (k + 1) * (rest.length + 1) = (k + 1) * rest.length + k + 1 := algebra
      match p x with
        | True => arithmetic
        | False => arithmetic

--| `List.find` with a test that costs `k` a call, the form for a test of fixed
--| cost (`pTime := x => k`): at most `k + 1` calls per element, and one more.
theorem List.findTimeConstant ∀ (xs: List a) (p: a → Bool) (k: Nat):
    List.find.time xs p (x => k) ≤ (k + 1) * xs.length + 1 :=
  List.findTimeAtMost xs p (x => k) k (x => arithmetic)
