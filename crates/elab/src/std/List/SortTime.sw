--| How many calls `List.sortWith`'s merge sort makes (docs/syntax.md, "Time
--| functions"), for a comparison `le` that costs at most `k` a call:
--| `List.merge` is linear ([`List.mergeTimeAtMost`]) and sorting is
--| O(n log n) ([`List.sortWithTimeAtMost`], [`List.sortWithTimeBound`]).
-- A file of its own, so that programs that never name a time function
-- don't make these.

--| Merging keeps every element of both lists.
theorem List.lengthMerge ∀ (le: a → a → Bool) (xs ys: List a): (List.merge le xs ys).length = xs.length + ys.length :=
  match xs, ys with
    | [], ys => byComputing
    | [x, ..xs], [] => arithmetic
    | [x, ..xs], [y, ..ys] =>
      match le x y with
        | True => arithmetic [List.lengthMerge le xs [y, ..ys]]
        | False => arithmetic [List.lengthMerge le [x, ..xs] ys]

--| `List.merge` takes one step, with one comparison, per element it
--| places, and one more at the end.
theorem List.mergeTimeAtMost ∀ (le: a → a → Bool) (xs ys: List a) (leTime: a → a → Nat) (k: Nat)
    (most: ∀ (x y: a) => leTime x y ≤ k):
    List.merge.time le xs ys leTime ≤ (k + 1) * (xs.length + ys.length) + 1 :=
  match xs, ys with
    | [], ys => arithmetic
    | [x, ..xs], [] => arithmetic
    | [x, ..xs], [y, ..ys] =>
      let spread: (k + 1) * (xs.length + 1 + (ys.length + 1)) = (k + 1) * (xs.length + ys.length + 1) + k + 1 := algebra
      let spread2: (k + 1) * (xs.length + ys.length + 1) = (k + 1) * (xs.length + ys.length) + k + 1 := algebra
      match le x y with
        | True => arithmetic [List.mergeTimeAtMost le xs [y, ..ys] leTime k most, most x y, spread, spread2]
        | False => arithmetic [List.mergeTimeAtMost le [x, ..xs] ys leTime k most, most x y, spread, spread2]

-- The merge sort's slots (`List.pushRun`) as a binary counter: the slot at
-- level `i` is empty or holds a run of `2 ^ i` elements, and the last slot
-- holds one. Each merge moves its elements up a level, so the merges'
-- work is the elements' levels summed (`List.runsWeight`), at most
-- `n * n.log2` once all `n` are in.

--| How many elements the merge sort's slots hold.
@[noReceiver]
def List.runsSize: (runs: List (Option (List a))) → Nat
  | [] => 0
  | [None, ..rest] => List.runsSize rest
  | [Some run, ..rest] => run.length + List.runsSize rest

--| How many of the merge sort's slots hold a run.
@[noReceiver]
def List.runsHeld: (runs: List (Option (List a))) → Nat
  | [] => 0
  | [None, ..rest] => List.runsHeld rest
  | [Some run, ..rest] => List.runsHeld rest + 1

--| The merge sort's slots' elements, each counted once per level of the
--| slot it is in, the first slot being at `level`.
@[noReceiver]
def List.runsWeight (level: Nat): (runs: List (Option (List a))) → Nat
  | [] => 0
  | [None, ..rest] => List.runsWeight (level + 1) rest
  | [Some run, ..rest] => level * run.length + List.runsWeight (level + 1) rest

--| The merge sort's slots, the first at `level`, are a binary counter's:
--| the slot at level `i` holds a run of `2 ^ i` elements or nothing, and
--| the last slot holds a run.
@[noReceiver]
def List.RunsShaped (level: Nat): (runs: List (Option (List a))) → Prop
  | [] => Unit
  | [None, ..rest] => (rest ≠ []) ∧ (List.RunsShaped (level + 1) rest)
  | [Some run, ..rest] => (run.length = Nat.pow 2 level) ∧ (List.RunsShaped (level + 1) rest)

theorem List.pushRunNotNil ∀ (le: a → a → Bool) (run: List a) (runs: List (Option (List a))):
    List.pushRun le run runs ≠ [] :=
  match runs with
    | [] => List.consNotNil (Some run) []
    | [None, ..rest] => List.consNotNil (Some run) rest
    | [Some older, ..rest] => List.consNotNil None (List.pushRun le (List.merge le older run) rest)

theorem List.pushRunShaped ∀ (le: a → a → Bool) (level: Nat) (run: List a) (runs: List (Option (List a)))
    (sized: run.length = Nat.pow 2 level)
    (shaped: List.RunsShaped level runs):
    List.RunsShaped level (List.pushRun le run runs) :=
  match runs, shaped with
    | [], _ => (sized, Trivial)
    | [None, ..rest], (_, restShaped) => (sized, restShaped)
    | [Some older, ..rest], (olderSized, restShaped) =>
      let merged: (List.merge le older run).length = Nat.pow 2 (level + 1) :=
        arithmetic [List.lengthMerge le older run, Nat.powSucc 2 level]
      (
        List.pushRunNotNil le (List.merge le older run) rest,
        List.pushRunShaped le (level + 1) (List.merge le older run) rest merged restShaped
      )

theorem List.buildRunsShaped ∀ (le: a → a → Bool) (runs: List (Option (List a))) (xs: List a)
    (shaped: List.RunsShaped 0 runs):
    List.RunsShaped 0 (List.buildRuns le runs xs) :=
  match xs with
    | [] => shaped
    | [x, ..xs] =>
      List.buildRunsShaped le (List.pushRun le [x] runs) xs (List.pushRunShaped le 0 [x] runs byComputing shaped)

theorem List.runsSizePushRun ∀ (le: a → a → Bool) (run: List a) (runs: List (Option (List a))):
    List.runsSize (List.pushRun le run runs) = run.length + List.runsSize runs :=
  match runs with
    | [] | [None, .._] => byComputing
    | [Some older, ..rest] =>
      arithmetic [List.runsSizePushRun le (List.merge le older run) rest, List.lengthMerge le older run]

theorem List.runsSizeBuildRuns ∀ (le: a → a → Bool) (runs: List (Option (List a))) (xs: List a):
    List.runsSize (List.buildRuns le runs xs) = List.runsSize runs + xs.length :=
  match xs with
    | [] => arithmetic
    | [x, ..xs] =>
      arithmetic [List.runsSizeBuildRuns le (List.pushRun le [x] runs) xs, List.runsSizePushRun le [x] runs]

--| A binary counter's slots weigh at most their size times the logarithm
--| of any bound on it: a slot at level `i` that holds a run holds `2 ^ i`
--| elements, so `i` is at most that logarithm.
theorem List.runsWeightAtMost ∀ (level bound: Nat) (runs: List (Option (List a)))
    (shaped: List.RunsShaped level runs)
    (within: List.runsSize runs ≤ bound):
    List.runsWeight level runs ≤ List.runsSize runs * Nat.log2 bound :=
  match runs, shaped with
    | [], _ => arithmetic
    | [None, ..rest], (_, restShaped) => List.runsWeightAtMost (level + 1) bound rest restShaped within
    | [Some run, ..rest], (sized, restShaped) =>
      let ih := List.runsWeightAtMost (level + 1) bound rest restShaped (arithmetic)
      let low := Nat.leLog2OfPowLe level bound (arithmetic)
      let here := Nat.leMulRight level (Nat.log2 bound) run.length low
      let spread: (run.length + List.runsSize rest) * Nat.log2 bound
        = run.length * Nat.log2 bound + List.runsSize rest * Nat.log2 bound :=
        algebra
      let swap: Nat.log2 bound * run.length = run.length * Nat.log2 bound := Nat.mulComm _ _
      arithmetic [ih, here, spread, swap]

--| A binary counter's slots hold at least `2 ^ i` elements, where `i` is
--| the last slot's level.
theorem List.runsSizeAtLeast ∀ (level: Nat) (slot: Option (List a)) (rest: List (Option (List a)))
    (shaped: List.RunsShaped level [slot, ..rest]):
    Nat.pow 2 (level + rest.length) ≤ List.runsSize [slot, ..rest] :=
  match slot, rest, shaped with
    | None, [], (notNil, _) => Void.impossible (notNil byComputing)
    | None, [next, ..more], (_, restShaped) =>
      let ih := List.runsSizeAtLeast (level + 1) next more restShaped
      let same: Nat.pow 2 (level + 1 + more.length) = Nat.pow 2 (level + [next, ..more].length) :=
        Eq.cong (Nat.pow 2) (arithmetic)
      arithmetic [ih, same]
    | Some run, [], (sized, _) => arithmetic
    | Some run, [next, ..more], (sized, restShaped) =>
      let ih := List.runsSizeAtLeast (level + 1) next more restShaped
      let same: Nat.pow 2 (level + 1 + more.length) = Nat.pow 2 (level + [next, ..more].length) :=
        Eq.cong (Nat.pow 2) (arithmetic)
      arithmetic [ih, same]

--| A binary counter's slots holding `n` elements are at most `n.log2 + 1`
--| and at most `n`.
theorem List.runsLengthAtMost ∀ (runs: List (Option (List a)))
    (shaped: List.RunsShaped 0 runs):
    runs.length ≤ Nat.log2 (List.runsSize runs) + 1 ∧ runs.length ≤ List.runsSize runs :=
  match runs with
    | [] => (arithmetic, arithmetic)
    | [slot, ..rest] =>
      let least := List.runsSizeAtLeast 0 slot rest shaped
      let low := Nat.leLog2OfPowLe rest.length (List.runsSize [slot, ..rest]) (arithmetic [least])
      (arithmetic [low], arithmetic [least, Nat.ltPowTwo rest.length])

--| Adding a run at `level` to the slots: each merge moves the elements it
--| merges up a level, so `k + 1` times the rise in weight pays for the
--| merges' comparisons and steps, and twice the drop in the number of runs
--| pays for the rest.
theorem List.pushRunTimeAtMost ∀ (le: a → a → Bool) (level: Nat) (run: List a) (runs: List (Option (List a)))
    (leTime: a → a → Nat) (k: Nat)
    (most: ∀ (x y: a) => leTime x y ≤ k):
    List.pushRun.time le run runs leTime
      + (k + 1) * (List.runsWeight level runs + level * run.length)
      + 2 * List.runsHeld (List.pushRun le run runs)
      ≤ (k + 1) * List.runsWeight level (List.pushRun le run runs) + 2 * List.runsHeld runs + 3 :=
  match runs with
    | [] => arithmetic
    | [None, ..rest] =>
      let spread: (k + 1) * (List.runsWeight (level + 1) rest + level * run.length)
        = (k + 1) * (level * run.length + List.runsWeight (level + 1) rest) :=
        algebra
      arithmetic [spread]
    | [Some older, ..rest] =>
      let merged := List.merge le older run
      let ih := List.pushRunTimeAtMost le (level + 1) merged rest leTime k most
      let mergeTime := List.mergeTimeAtMost le older run leTime k most
      let spread: (k + 1) * (List.runsWeight (level + 1) rest + (level + 1) * (older.length + run.length))
        = (k + 1) * (level * older.length + List.runsWeight (level + 1) rest + level * run.length)
          + (k + 1) * (older.length + run.length) :=
        algebra
      arithmetic [rewrite List.lengthMerge le older run at ih then ih, mergeTime, spread]

--| Building the slots: per element, one call of `List.buildRuns` and what
--| `List.pushRun` costs.
theorem List.buildRunsTimeAtMost ∀ (le: a → a → Bool) (runs: List (Option (List a))) (xs: List a)
    (leTime: a → a → Nat) (k: Nat)
    (most: ∀ (x y: a) => leTime x y ≤ k):
    List.buildRuns.time le runs xs leTime
      + (k + 1) * List.runsWeight 0 runs
      + 2 * List.runsHeld (List.buildRuns le runs xs)
      ≤ (k + 1) * List.runsWeight 0 (List.buildRuns le runs xs) + 2 * List.runsHeld runs + 4 * xs.length + 1 :=
  match xs with
    | [] => arithmetic
    | [x, ..xs] =>
      let ih := List.buildRunsTimeAtMost le (List.pushRun le [x] runs) xs leTime k most
      let step := List.pushRunTimeAtMost le 0 [x] runs leTime k most
      let atBottom: (k + 1) * (List.runsWeight 0 runs + 0 * [x].length) = (k + 1) * List.runsWeight 0 runs := algebra
      arithmetic [ih, step, atBottom]

--| Merging the slots' runs into `acc`: each slot costs a step, and a run
--| a merge of at most every element.
theorem List.mergeRunsTimeAtMost ∀ (le: a → a → Bool) (acc: List a) (runs: List (Option (List a)))
    (leTime: a → a → Nat) (k: Nat)
    (most: ∀ (x y: a) => leTime x y ≤ k):
    List.mergeRuns.time le acc runs leTime ≤ ((k + 1) * (acc.length + List.runsSize runs) + 2) * runs.length + 1 :=
  match runs with
    | [] => arithmetic
    | [None, ..rest] =>
      let ih := List.mergeRunsTimeAtMost le acc rest leTime k most
      let spread: ((k + 1) * (acc.length + List.runsSize rest) + 2) * (rest.length + 1)
        = ((k + 1) * (acc.length + List.runsSize rest) + 2) * rest.length
          + (k + 1) * (acc.length + List.runsSize rest)
          + 2 :=
        algebra
      arithmetic [ih, spread]
    | [Some older, ..rest] =>
      let ih := List.mergeRunsTimeAtMost le (List.merge le older acc) rest leTime k most
      let mergeTime := List.mergeTimeAtMost le older acc leTime k most
      let spread: ((k + 1) * (acc.length + (older.length + List.runsSize rest)) + 2) * (rest.length + 1)
        = ((k + 1) * (older.length + acc.length + List.runsSize rest) + 2) * rest.length
          + (k + 1) * (older.length + acc.length)
          + (k + 1) * List.runsSize rest
          + 2 :=
        algebra
      arithmetic [rewrite List.lengthMerge le older acc at ih then ih, mergeTime, spread]

--| `List.sortWith` builds the slots, then merges them.
theorem List.sortWithTimeIs ∀ (xs: List a) (le: a → a → Bool) (leTime: a → a → Nat):
    List.sortWith.time xs le leTime
      = List.buildRuns.time le [] xs leTime + List.mergeRuns.time le [] (List.buildRuns le [] xs) leTime + 1 :=
  byComputing

--| `List.sortWith` with a comparison that costs at most `k` a call makes at
--| most `8 * (k + 1) * n * (n.log2 + 1) + 3` calls on a list of `n`
--| elements. Proof idea: building the slots costs `k + 1` per unit of the
--| final slots' weight ([`List.pushRunTimeAtMost`]), which is at most `n *
--| n.log2` since the slots are a binary counter's ([`List.runsWeightAtMost`]);
--| merging them at the end costs at most `(k + 1) * n + 2` per slot, and
--| there are at most `n.log2 + 1` slots ([`List.runsLengthAtMost`]).
theorem List.sortWithTimeAtMost ∀ (xs: List a) (le: a → a → Bool) (leTime: a → a → Nat) (k: Nat)
    (most: ∀ (x y: a) => leTime x y ≤ k):
    List.sortWith.time xs le leTime ≤ 8 * (k + 1) * xs.length * (xs.length.log2 + 1) + 3 :=
  let n := xs.length
  let runs := List.buildRuns le [] xs
  let shaped := List.buildRunsShaped le [] xs Trivial
  let size: List.runsSize runs = n := arithmetic [List.runsSizeBuildRuns le [] xs]
  let build := List.buildRunsTimeAtMost le [] xs leTime k most
  let emptyWeight: k * 0 = 0 := algebra
  let weighed := List.runsWeightAtMost 0 n runs shaped (arithmetic [size])
  let weight: List.runsWeight 0 runs ≤ n * Nat.log2 n := rewrite size at weighed then weighed
  let merged := List.mergeRunsTimeAtMost le [] runs leTime k most
  let merging: List.mergeRuns.time le [] runs leTime ≤ ((k + 1) * n + 2) * runs.length + 1 :=
    rewrite size at merged then merged
  let (fewLog, fewSize) := List.runsLengthAtMost runs shaped
  let fewLog2: runs.length ≤ Nat.log2 n + 1 := rewrite size at fewLog then fewLog
  let fewSize2: runs.length ≤ n := arithmetic [fewSize, size]
  let weightCost := Cost.mulLe (k + 1) (List.runsWeight 0 runs) (n * Nat.log2 n) weight
  let mergeSplit: ((k + 1) * n + 2) * runs.length = (k + 1) * n * runs.length + 2 * runs.length := algebra
  let mergeLog := Cost.mulLe ((k + 1) * n) runs.length (Nat.log2 n + 1) fewLog2
  let whole: (k + 1) * (n * Nat.log2 n) + (k + 1) * n = (k + 1) * n * (Nat.log2 n + 1) := algebra
  let factor: (k + 1) * (Nat.log2 n + 1) = k * (Nat.log2 n + 1) + Nat.log2 n + 1 := algebra
  let atLeastOne := Nat.leMulPos n ((k + 1) * (Nat.log2 n + 1)) (arithmetic [factor])
  let regroup: n * ((k + 1) * (Nat.log2 n + 1)) = (k + 1) * n * (Nat.log2 n + 1) := algebra
  let target: 8 * (k + 1) * n * (Nat.log2 n + 1) = 8 * ((k + 1) * n * (Nat.log2 n + 1)) := algebra
  arithmetic [
    List.sortWithTimeIs xs le leTime,
    build,
    emptyWeight,
    weightCost,
    merging,
    mergeSplit,
    mergeLog,
    whole,
    atLeastOne,
    regroup,
    target,
    fewSize2
  ]

--| `List.sortWith` is O(n log n) with a comparison of constant cost.
theorem List.sortWithTimeBound ∀ (k: Nat):
    List.sortWith.time ∈ Cost.O (n * (n.log2 + 1)) where n := xs.length, leTime := x y => k :=
  Cost.ofLe _ _ (8 * (k + 1)) 3 (args =>
    let bound := List.sortWithTimeAtMost args.fst args.snd (x y => k) k (x y => Nat.leRefl k)
    let regroup: 8 * (k + 1) * args.fst.length * (args.fst.length.log2 + 1)
      = 8 * (k + 1) * (args.fst.length * (args.fst.length.log2 + 1)) :=
      algebra
    arithmetic [bound, regroup])

--| Comparing two numbers takes at most 3 calls: its own, the test for
--| equal, and the test for less.
theorem Nat.compareTimeAtMost ∀ (m n: Nat): Nat.compare.time m n ≤ 3 := match m.equal n with
  | True => byComputing
  | False =>
    match m <= n with
      | True => byComputing
      | False => byComputing

--| `Ordering.isLessEq` is one call.
theorem Ordering.isLessEqTimeIs ∀ (order: Ordering): Ordering.isLessEq.time order = 1 := cases order

--| `List.sortBy` is `List.sortWith` by "the comparison's result is at most
--| `LessEq`", which is one call more per comparison, and one call more.
theorem List.sortByTimeIs ∀ (xs: List a) (cmp: a → a → Ordering) (cmpTime: a → a → Nat):
    List.sortBy.time xs cmp cmpTime
      = List.sortWith.time xs (x y => Ordering.isLessEq (cmp x y)) (x y =>
        cmpTime x y + Ordering.isLessEq.time (cmp x y))
        + 1 :=
  byComputing

--| `List.sortBy` with a comparison that costs at most `k` a call makes at
--| most `8 * (k + 2) * n * (n.log2 + 1) + 4` calls on a list of `n` elements:
--| [`List.sortWithTimeAtMost`] with each comparison one call dearer.
theorem List.sortByTimeAtMost ∀ (xs: List a) (cmp: a → a → Ordering) (cmpTime: a → a → Nat) (k: Nat)
    (most: ∀ (x y: a) => cmpTime x y ≤ k):
    List.sortBy.time xs cmp cmpTime ≤ 8 * (k + 2) * xs.length * (xs.length.log2 + 1) + 4 :=
  let sorted :=
    List.sortWithTimeAtMost xs
      (x y => Ordering.isLessEq (cmp x y))
      (x y => cmpTime x y + Ordering.isLessEq.time (cmp x y))
      (k + 1)
      (x y => arithmetic [most x y, Ordering.isLessEqTimeIs (cmp x y)])
  arithmetic [List.sortByTimeIs xs cmp cmpTime, sorted]

--| `List.sortOn` sorts by a comparison of the keys, which costs the two
--| keys' and the key `Ord`'s comparison's, and one call more.
theorem List.sortOnTimeIs ∀ [auto ord: Ord k] (xs: List a) (key: a → k) (keyTime: a → Nat) (compareTime: k → k → Nat):
    List.sortOn.time xs key keyTime compareTime
      = List.sortBy.time xs (x y => Ord.compare (key x) (key y)) (x y =>
        keyTime x + keyTime y + (1 + compareTime (key x) (key y)))
        + 1 :=
  byComputing

--| `List.sortOn` with a key costing at most `j` a call and a key comparison
--| costing at most `c` makes at most `8 * (2 * j + c + 3) * n * (n.log2 + 1) + 5`
--| calls on a list of `n` elements.
theorem List.sortOnTimeAtMost ∀ [auto ord: Ord k] (xs: List a) (key: a → k) (keyTime: a → Nat)
    (compareTime: k → k → Nat) (j c: Nat)
    (mostKey: ∀ (x: a) => keyTime x ≤ j)
    (mostCompare: ∀ (x y: k) => compareTime x y ≤ c):
    List.sortOn.time xs key keyTime compareTime ≤ 8 * (2 * j + c + 3) * xs.length * (xs.length.log2 + 1) + 5 :=
  let sorted :=
    List.sortByTimeAtMost xs
      (x y => Ord.compare (key x) (key y))
      (x y => keyTime x + keyTime y + (1 + compareTime (key x) (key y)))
      (2 * j + c + 1)
      (x y => arithmetic [mostKey x, mostKey y, mostCompare (key x) (key y)])
  arithmetic [List.sortOnTimeIs xs key keyTime compareTime, sorted]

--| `List.sortOnDescending` is `List.sortOn` with the two keys' roles swapped:
--| the same cost, and one call more.
theorem List.sortOnDescendingTimeIs ∀ [auto ord: Ord k] (xs: List a) (key: a → k)
    (keyTime: a → Nat) (compareTime: k → k → Nat):
    List.sortOnDescending.time xs key keyTime compareTime
      = List.sortBy.time xs (x y => Ord.compare (key y) (key x)) (x y =>
        keyTime y + keyTime x + (1 + compareTime (key y) (key x)))
        + 1 :=
  byComputing

--| `List.sortOnDescending` with a key costing at most `j` a call and a key
--| comparison costing at most `c` makes at most `8 * (2 * j + c + 3) * n *
--| (n.log2 + 1) + 5` calls on a list of `n` elements, as `List.sortOn` does.
theorem List.sortOnDescendingTimeAtMost ∀ [auto ord: Ord k] (xs: List a) (key: a → k) (keyTime: a → Nat)
    (compareTime: k → k → Nat) (j c: Nat)
    (mostKey: ∀ (x: a) => keyTime x ≤ j)
    (mostCompare: ∀ (x y: k) => compareTime x y ≤ c):
    List.sortOnDescending.time xs key keyTime compareTime
      ≤ 8 * (2 * j + c + 3) * xs.length * (xs.length.log2 + 1) + 5 :=
  let sorted :=
    List.sortByTimeAtMost xs
      (x y => Ord.compare (key y) (key x))
      (x y => keyTime y + keyTime x + (1 + compareTime (key y) (key x)))
      (2 * j + c + 1)
      (x y => arithmetic [mostKey x, mostKey y, mostCompare (key y) (key x)])
  arithmetic [List.sortOnDescendingTimeIs xs key keyTime compareTime, sorted]

--| `xs.sortOn key` is O(n log n) for `n` items, a key costing `j` a call and
--| a key comparison costing `c`: `List.sortOn.time ∈ O (n * (n.log2 + 1))
--| where n := xs.length, keyTime := x => j, compareTime := a b => c`,
--| written out, since that form doesn't take an `auto` parameter.
theorem List.sortOnTimeBound ∀ [auto ord: Ord k] (j c: Nat):
    Cost.O ((args: (List a, a → k)) => args.fst.length * (Nat.log2 args.fst.length + 1)) ((args: (List a, a → k)) =>
      List.sortOn.time args.fst args.snd (x => j) (a b => c)) :=
  Cost.ofLe _ _ (8 * (2 * j + c + 3)) 5 (args =>
    let (xs, key) := args
    let bound := List.sortOnTimeAtMost xs key (x => j) (a b => c) j c (x => Nat.leRefl j) (a b => Nat.leRefl c)
    let regroup: 8 * (2 * j + c + 3) * xs.length * (xs.length.log2 + 1)
      = 8 * (2 * j + c + 3) * (xs.length * (xs.length.log2 + 1)) :=
      algebra
    arithmetic [bound, regroup])

--| `xs.sortOnDescending key` is O(n log n) for `n` items, a key costing `j`
--| a call and a key comparison costing `c`, as `List.sortOn` is:
--| `List.sortOnDescending.time ∈ O (n * (n.log2 + 1)) where n :=
--| xs.length, keyTime := x => j, compareTime := a b => c`, written out.
theorem List.sortOnDescendingTimeBound ∀ [auto ord: Ord k] (j c: Nat):
    Cost.O ((args: (List a, a → k)) => args.fst.length * (Nat.log2 args.fst.length + 1)) ((args: (List a, a → k)) =>
      List.sortOnDescending.time args.fst args.snd (x => j) (a b => c)) :=
  Cost.ofLe _ _ (8 * (2 * j + c + 3)) 5 (args =>
    let (xs, key) := args
    let bound :=
      List.sortOnDescendingTimeAtMost xs key (x => j) (a b => c) j c (x => Nat.leRefl j) (a b => Nat.leRefl c)
    let regroup: 8 * (2 * j + c + 3) * xs.length * (xs.length.log2 + 1)
      = 8 * (2 * j + c + 3) * (xs.length * (xs.length.log2 + 1)) :=
      algebra
    arithmetic [bound, regroup])
