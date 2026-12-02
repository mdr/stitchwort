--| How many calls `List.map`, `List.filter` and `List.foldLeft` make
--| (docs/syntax.md, "Time functions"), in a pure use: each is linear in the
--| list's length plus what its function costs, given as a cost function
--| (`fTime`, what one call of `f` costs on its arguments).
-- A file of its own, so that programs that never name a time function
-- don't make these.

--| `List.map` calls `f` once per element, and itself once per element and
--| once for `[]`.
theorem List.mapTimeIs ∀ (xs: List a) (f: a → b) (fTime: a → Nat):
    List.map.time xs f fTime = xs.sumBy fTime + xs.length + 1 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => arithmetic [List.mapTimeIs rest f fTime, List.sumByCons rest x fTime]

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
      arithmetic [ih, most initial x, spread]

--| `List.foldLeft` with a function that costs exactly `k` a call.
theorem List.foldLeftTimeConstant ∀ (xs: List a) (initial: b) (f: b → a → b) (k: Nat):
    List.foldLeft.time xs initial f (acc x => k) = (k + 1) * xs.length + 1 :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      let ih := List.foldLeftTimeConstant rest (f initial x) f k
      let spread: (k + 1) * (rest.length + 1) = (k + 1) * rest.length + k + 1 := algebra
      arithmetic [ih, spread]

--| `List.map` with a function that costs exactly `k` a call.
theorem List.mapTimeConstant ∀ (xs: List a) (f: a → b) (k: Nat):
    List.map.time xs f (x => k) = (k + 1) * xs.length + 1 :=
  let exact := List.mapTimeIs xs f (x => k)
  let spread: (k + 1) * xs.length = xs.length * k + xs.length := algebra
  arithmetic [exact, List.sumByConstant xs k, spread]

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
  arithmetic [List.sumByTimeIs xs f fTime addTime, fold]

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

--| A sum of `Nat`s that are each at most `k` is at most `k` for each element.
theorem List.sumByTimesAtMost ∀ (xs: List a) (f: a → Nat) (k: Nat)
    (most: ∀ (x: a) => f x ≤ k):
    xs.sumBy f ≤ xs.length * k :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let spread: (rest.length + 1) * k = rest.length * k + k := algebra
      arithmetic [List.sumByTimesAtMost rest f k most, List.sumByCons rest x f, most x, spread]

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
        _ ≤ [x, ..rest].sumBy fTime + [x, ..rest].length + 1 := arithmetic [stop, List.sumByCons rest x fTime]

--| `List.map` in a use that can only fail, with a function that costs at most
--| `k` a call: `k + 1` calls per element, and one for `[]`.
theorem List.mapFailTimeAtMost ∀ [op: Type] [res: op → Type] (xs: List a)
    (f: a → Effect.Comp op res b)
    (fTime: a → Nat) (k: Nat)
    (most: ∀ (x: a) => fTime x ≤ k):
    List.map.failTime [e := Effect.Effects.Ops op res] xs f fTime ≤ (k + 1) * xs.length + 1 :=
  let sum := List.sumByTimesAtMost xs fTime k most
  let spread: (k + 1) * xs.length = xs.length * k + xs.length := algebra
  arithmetic [List.mapFailTimeLe xs f fTime, sum, spread, Nat.mulComm k xs.length]
