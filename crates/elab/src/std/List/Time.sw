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
