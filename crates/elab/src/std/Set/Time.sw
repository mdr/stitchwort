--| How many calls `Set`'s lookups and builders make (docs/syntax.md, "Time
--| functions"), for a set of `n` keys: `contains` and `insert` are O(log n),
--| and `fromList` of `n` items is O(n log n). They are derived through
--| `Map`'s declared times (std/Map/Map.sw, "Time"), with a comparison that
--| costs at most `bound` a call.
-- A file of its own, so that programs that never name a time function
-- don't check these.

import Std.Cost (O)

--| Looking a key up in a set of `n` keys, with a comparison that costs at
--| most `bound`: O(log n).
theorem Set.containsTimeAtMost ∀ [auto ord: Ord k] (set: Set k) (key: k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (kk: k) => compareTime key kk ≤ bound):
    Set.contains.time set key compareTime ≤ (3 * Nat.log2 (set.size + 1) + 3) * (bound + 2) + 7 :=
  arithmetic [Map.containsTimeAtMost set.items key compareTime bound cheap]

--| Inserting a key into a set of `n` keys, with a comparison that costs at
--| most `bound`: O(log n).
theorem Set.insertTimeAtMost ∀ [auto ord: Ord k] (set: Set k) (key: k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (kk: k) => compareTime key kk ≤ bound):
    Set.insert.time set key compareTime ≤ (3 * Nat.log2 (set.size + 1) + 3) * (bound + 35) + 7 :=
  arithmetic [Map.insertTimeAtMost set.items key () compareTime bound cheap]

--| Inserting a key that may be there into a set of `n` keys with `insertNew`, with a comparison that costs at most
--| `bound`: O(log n), in one walk.
theorem Set.insertNewTimeAtMost ∀ [auto ord: Ord k] (set: Set k) (key: k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (kk: k) => compareTime key kk ≤ bound):
    Set.insertNew.time set key compareTime ≤ (3 * Nat.log2 (set.size + 1) + 3) * (bound + 35) + 45 :=
  let mapped: Option.map.time (Map.insertNew set.items key ()) (items => { items = items }) (items => 0) ≤ 10 :=
    match Map.insertNew set.items key () with
      | None => arithmetic
      | Some _ => arithmetic
  arithmetic [Map.insertNewTimeAtMost set.items key () compareTime bound cheap]

--| Inserting each of `xs` never takes a key away.
theorem Set.sizeFoldInsertAbove ∀ [auto ord: Ord k] (xs: List k) (set: Set k):
    set.size ≤ (List.foldLeft xs set (s x => s.insert x)).size :=
  match xs with
    | [] => Nat.leRefl set.size
    | [x, ..rest] =>
      Nat.leTrans set.size
        (set.insert x).size
        (List.foldLeft rest (set.insert x) (s x => s.insert x)).size
        (Set.sizeInsertAbove set x)
        (Set.sizeFoldInsertAbove rest (set.insert x))

--| Inserting each of `xs` into a set, with a comparison that costs at most
--| `bound`: each insertion is O(log n) for the `n` keys at the end.
--|
--| Proof idea: induction on `xs`; the set only grows, so each insertion's
--| bound is at most the one for the final set, by `Nat.log2Mono`.
theorem Set.foldInsertTimeAtMost ∀ [auto ord: Ord k] (xs: List k) (set: Set k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (a b: k) => compareTime a b ≤ bound):
    List.foldLeft.time xs set (s x => s.insert x) (s x => Set.insert.time s x compareTime)
      ≤ ((3 * Nat.log2 ((List.foldLeft xs set (s x => s.insert x)).size + 1) + 3) * (bound + 35) + 8) * xs.length + 1 :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      let final := (List.foldLeft rest (set.insert x) (s x => s.insert x)).size
      let perItem := (3 * Nat.log2 (final + 1) + 3) * (bound + 35)
      let ih := Set.foldInsertTimeAtMost rest (set.insert x) compareTime bound cheap
      let here := Set.insertTimeAtMost set x compareTime bound (cheap x)
      let grows :=
        Nat.leTrans set.size
          (set.insert x).size
          final
          (Set.sizeInsertAbove set x)
          (Set.sizeFoldInsertAbove rest (set.insert x))
      let succLe: ∀ (m n: Nat) => m ≤ n → m + 1 ≤ n + 1 := m n h => arithmetic
      let levelsLe: ∀ (m n: Nat) => m ≤ n → 3 * m + 3 ≤ 3 * n + 3 := m n h => arithmetic
      let logs := Nat.log2Mono (set.size + 1) (final + 1) (succLe set.size final grows)
      let wider :=
        Nat.leMulRight
          (3 * Nat.log2 (set.size + 1) + 3)
          (3 * Nat.log2 (final + 1) + 3)
          (bound + 35)
          (levelsLe (Nat.log2 (set.size + 1)) (Nat.log2 (final + 1)) logs)
      let fits: ∀ (t a b: Nat) => t ≤ a + 7 → a ≤ b → t + 1 ≤ b + 8 := t a b h1 h2 => arithmetic
      let total: ∀ (h r s n: Nat) => h + 1 ≤ s → r ≤ s * n + 1 → 1 + (h + r) ≤ s * (n + 1) + 1 := h r s n hh hr =>
        let spread: s * (n + 1) = s * n + s := algebra
        arithmetic
      total
        (Set.insert.time set x compareTime)
        (List.foldLeft.time rest (set.insert x) (s x => s.insert x) (s x => Set.insert.time s x compareTime))
        (perItem + 8)
        rest.length
        (fits (Set.insert.time set x compareTime) ((3 * Nat.log2 (set.size + 1) + 3) * (bound + 35)) perItem here wider)
        ih

--| `xs.toSet` of `n` items, `d` of them distinct, with a comparison that
--| costs at most `bound`: O(n log d).
theorem Set.fromListTimeAtMost ∀ [auto ord: Ord k] (xs: List k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (a b: k) => compareTime a b ≤ bound):
    Set.fromList.time xs compareTime ≤ ((3 * Nat.log2 (xs.toSet.size + 1) + 3) * (bound + 35) + 8) * xs.length + 6 :=
  let start: ∀ (e f s: Nat) => e ≤ 4 → f ≤ s + 1 → 1 + (e + f) ≤ s + 6 := e f s he hf => arithmetic
  start (Set.empty.time [k := k]) _ _ (arithmetic) (Set.foldInsertTimeAtMost xs Set.empty compareTime bound cheap)

--| `xs.toSet` of `n` items, with a comparison that costs at most `bound`,
--| in the list's length alone: O(n log n).
theorem Set.fromListTimeAtMostLength ∀ [auto ord: Ord k] (xs: List k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (a b: k) => compareTime a b ≤ bound):
    Set.fromList.time xs compareTime ≤ ((3 * Nat.log2 (xs.length + 1) + 3) * (bound + 35) + 8) * xs.length + 6 :=
  let d := xs.toSet.size
  let n := xs.length
  let succLe: ∀ (m n: Nat) => m ≤ n → m + 1 ≤ n + 1 := m n h => arithmetic
  let logs := Nat.log2Mono (d + 1) (n + 1) (succLe d n (Set.sizeFromList xs))
  let levelsLe: ∀ (m n: Nat) => m ≤ n → 3 * m + 3 ≤ 3 * n + 3 := m n h => arithmetic
  let wider :=
    Nat.leMulRight
      (3 * Nat.log2 (d + 1) + 3)
      (3 * Nat.log2 (n + 1) + 3)
      (bound + 35)
      (levelsLe (Nat.log2 (d + 1)) (Nat.log2 (n + 1)) logs)
  let scaled: ∀ (t a b: Nat) => t ≤ (a + 8) * n + 6 → a ≤ b → t ≤ (b + 8) * n + 6 := t a b h1 h2 =>
    let all := Nat.leMulRight (a + 8) (b + 8) n (arithmetic)
    arithmetic
  scaled
    (Set.fromList.time xs compareTime)
    ((3 * Nat.log2 (d + 1) + 3) * (bound + 35))
    ((3 * Nat.log2 (n + 1) + 3) * (bound + 35))
    (Set.fromListTimeAtMost xs compareTime bound cheap)
    wider

--| `set.contains key` is O(log n) for a set of `n` keys and a comparison of
--| constant cost `c`: `Set.contains.time ∈ O (log2 n) where n := set.size,
--| compareTime := a b => c`.
theorem Set.containsTimeBound ∀ [auto ord: Ord k] (c: Nat):
    Cost.O ((args: (Set k, k)) => Nat.log2 args.fst.size) ((args: (Set k, k)) =>
      Set.contains.time args.fst args.snd (a b => c)) :=
  Cost.ofLe _ _ (3 * (c + 2)) (6 * (c + 2) + 7) (args =>
    let (set, key) := args
    let log := Nat.log2 set.size
    let wider :=
      Nat.leMulRight (3 * Nat.log2 (set.size + 1) + 3) (3 * log + 6) (c + 2) (arithmetic [Nat.log2Succ set.size])
    let spread: (3 * log + 6) * (c + 2) = 3 * (c + 2) * log + (6 * (c + 2)) := algebra
    arithmetic [Set.containsTimeAtMost set key (a b => c) c (kk => Nat.leRefl c)])

--| `set.insert key` is O(log n) for a set of `n` keys and a comparison of
--| constant cost `c`: `Set.insert.time ∈ O (log2 n) where n := set.size,
--| compareTime := a b => c`.
theorem Set.insertTimeBound ∀ [auto ord: Ord k] (c: Nat):
    Cost.O ((args: (Set k, k)) => Nat.log2 args.fst.size) ((args: (Set k, k)) =>
      Set.insert.time args.fst args.snd (a b => c)) :=
  Cost.ofLe _ _ (3 * (c + 35)) (6 * (c + 35) + 7) (args =>
    let (set, key) := args
    let log := Nat.log2 set.size
    let wider :=
      Nat.leMulRight (3 * Nat.log2 (set.size + 1) + 3) (3 * log + 6) (c + 35) (arithmetic [Nat.log2Succ set.size])
    let spread: (3 * log + 6) * (c + 35) = 3 * (c + 35) * log + (6 * (c + 35)) := algebra
    arithmetic [Set.insertTimeAtMost set key (a b => c) c (kk => Nat.leRefl c)])

--| `xs.toSet` is O(n log n) for `n` items, with any `Ord` on the keys whose
--| comparison costs at most `c` a call. For a key type's own comparison,
--| give its cost and the lemma that bounds it: `Set.fromListTimeBound 3
--| Nat.compare.time Nat.compareTimeAtMost`. The proof spreads
--| `Set.fromListTimeAtMostLength`'s count over `n * (log2 n + 1)` and drops
--| the `+ 1` with `Cost.logLinearOfSucc`.
theorem Set.fromListTimeBound ∀ (c: Nat):
    Set.fromList.time ∈ O (n * Nat.log2 n) where n := xs.length, compare costs ≤ c :=
  compareTime cheap =>
    let each := 6 * (c + 35) + 8
    Cost.logLinearOfSucc _ _
      (Cost.ofLe _ _ each 6 (xs =>
        let n := xs.length
        let log := Nat.log2 n
        let wider := Nat.leMulRight (3 * Nat.log2 (n + 1) + 3) (3 * log + 6) (c + 35) (arithmetic [Nat.log2Succ n])
        let spread: (3 * log + 6) * (c + 35) + 8 ≤ each * (log + 1) :=
          let e: each * (log + 1) = 6 * (c + 35) * log + 6 * (c + 35) + 8 * log + 8 := algebra
          let f: (3 * log + 6) * (c + 35) = 3 * (c + 35) * log + 6 * (c + 35) := algebra
          let g := Cost.mulLe (c + 35) (3 * log) (6 * log) (arithmetic)
          let g3: (c + 35) * (3 * log) = 3 * (c + 35) * log := algebra
          let g6: (c + 35) * (6 * log) = 6 * (c + 35) * log := algebra
          arithmetic
        let all := Nat.leMulRight ((3 * Nat.log2 (n + 1) + 3) * (c + 35) + 8) (each * (log + 1)) n (arithmetic)
        let regroup: each * (log + 1) * n = each * (n * (log + 1)) := algebra
        arithmetic [Set.fromListTimeAtMostLength xs compareTime c cheap]))
