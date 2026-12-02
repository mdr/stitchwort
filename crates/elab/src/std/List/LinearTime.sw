--| How long `List.any` and `List.zipWithNext` take (docs/syntax.md, "Time
--| functions"): each is linear in the list's length, `any` plus what its test
--| costs. A file of its own, so that programs that never name a time
--| function don't make these.

--| `List.any` calls `p` on each element up to the first that passes, so it
--| costs at most what `p` costs on all of them and one call per element, and
--| one for `[]`.
theorem List.anyTimeLe ∀ (xs: List a) (p: a → Bool) (pTime: a → Nat):
    List.any.time xs p pTime ≤ xs.sumBy pTime + xs.length + 1 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let ih := List.anyTimeLe rest p pTime
      match found: p x with
        | True => arithmetic [List.sumByCons rest x pTime, Nat.leAddRight (pTime x) (rest.sumBy pTime)]
        | False => arithmetic [ih, List.sumByCons rest x pTime]

--| `List.any` with a test that costs at most `k` a call: `k + 1` calls per
--| element, and one for `[]`.
theorem List.anyTimeAtMost ∀ (xs: List a) (p: a → Bool) (pTime: a → Nat) (k: Nat)
    (most: ∀ (x: a) => pTime x ≤ k):
    List.any.time xs p pTime ≤ (k + 1) * xs.length + 1 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let ih := List.anyTimeAtMost rest p pTime k most
      let spread: (k + 1) * (rest.length + 1) = (k + 1) * rest.length + k + 1 := algebra
      match found: p x with
        | True => arithmetic [most x, spread]
        | False => arithmetic [ih, most x, spread]

--| `List.any` is linear in the list's length plus what its test costs in all.
theorem List.anyTimeBound: List.any.time ∈ Cost.O (xs.sumBy pTime + n) where n := xs.length :=
  Cost.ofLe _ _ 1 1 (args => arithmetic [List.anyTimeLe args.fst args.snd.fst args.snd.snd])

--| `List.zipWithNext` is one call per element, and one for the end.
theorem List.zipWithNextTimeLe ∀ (xs: List a): List.zipWithNext.time xs ≤ xs.length + 1 := match xs with
  | [] => byComputing
  | [x] => byComputing
  | [x, y, ..rest] => arithmetic [List.zipWithNextTimeLe [y, ..rest]]

--| `List.zipWithNext` is linear in the list's length.
theorem List.zipWithNextTimeBound: List.zipWithNext.time ∈ Cost.O n where n := xs.length :=
  Cost.ofLe _ _ 1 1 (xs => arithmetic [List.zipWithNextTimeLe xs])
