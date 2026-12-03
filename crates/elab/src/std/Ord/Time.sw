--| How many calls a comparison makes (docs/syntax.md, "Time functions"):
--| `Int`'s, a pair's (`Pair.instOrd`) and a list's (`List.instOrd`), given
--| what comparing their parts costs. These are the bounds on a key's
--| comparison that the `Map`, `Set` and `Bag` time lemmas take as `cheap`.
-- A file of its own, so that programs that never name a time function
-- don't check these.

--| `Ordering.andThen` is one call.
theorem Ordering.andThenTimeIs ∀ (first second: Ordering): Ordering.andThen.time first second = 1 := cases first

--| Comparing two integers takes at most 4 calls: its own, and comparing
--| two numbers ([`Nat.compareTimeAtMost`]).
theorem Int.compareTimeAtMost ∀ (x y: Int): Int.compare.time x y ≤ 4 := match x, y with
  | OfNat m, OfNat n => arithmetic [Nat.compareTimeAtMost m n]
  | OfNat m, NegSucc n => byComputing
  | NegSucc m, OfNat n => byComputing
  | NegSucc m, NegSucc n => arithmetic [Nat.compareTimeAtMost n m]

--| Comparing two pairs compares both their parts (the second also when
--| the first decides), and makes two calls more: its own and
--| `Ordering.andThen`'s.
theorem Pair.compareWithTimeIs ∀ (ca: a → a → Ordering) (cb: b → b → Ordering) (p q: Pair a b)
    (caTime: a → a → Nat) (cbTime: b → b → Nat):
    Pair.compareWith.time ca cb p q caTime cbTime = caTime p.fst q.fst + cbTime p.snd q.snd + 2 :=
  arithmetic [Ordering.andThenTimeIs (ca p.fst q.fst) (cb p.snd q.snd)]

--| Comparing two pairs, with comparisons of the parts that cost at most
--| `boundA` and `boundB`, costs at most `boundA + boundB + 2`. The pairs
--| come last, so that leaving them out gives the bound for every pair of
--| keys, and leaving out only `q` the `cheap` that
--| [`Set.containsTimeAtMost`] takes for the key `p`.
theorem Pair.compareWithTimeAtMost ∀ (ca: a → a → Ordering) (cb: b → b → Ordering) (caTime: a → a → Nat)
    (cbTime: b → b → Nat) (boundA boundB: Nat)
    (cheapA: ∀ (x y: a) => caTime x y ≤ boundA)
    (cheapB: ∀ (x y: b) => cbTime x y ≤ boundB) (p q: Pair a b):
    Pair.compareWith.time ca cb p q caTime cbTime ≤ boundA + boundB + 2 :=
  arithmetic [Pair.compareWithTimeIs ca cb p q caTime cbTime, cheapA p.fst q.fst, cheapB p.snd q.snd]

--| Comparing two pairs of integers takes at most 10 calls.
theorem Pair.compareIntsTimeAtMost ∀ (p q: (Int, Int)):
    Pair.compareWith.time Int.compare Int.compare p q Int.compare.time Int.compare.time ≤ 10 :=
  Pair.compareWithTimeAtMost Int.compare Int.compare Int.compare.time Int.compare.time 4 4 Int.compareTimeAtMost
      Int.compareTimeAtMost p q

--| Comparing two pairs of numbers takes at most 8 calls.
theorem Pair.compareNatsTimeAtMost ∀ (p q: (Nat, Nat)):
    Pair.compareWith.time Nat.compare Nat.compare p q Nat.compare.time Nat.compare.time ≤ 8 :=
  Pair.compareWithTimeAtMost Nat.compare Nat.compare Nat.compare.time Nat.compare.time 3 3 Nat.compareTimeAtMost
      Nat.compareTimeAtMost p q

--| Comparing two lists, with a comparison of elements that costs at most
--| `bound`: it compares elements up to the end of the shorter list (past
--| the first difference too), each with two calls more (its own and
--| `Ordering.andThen`'s), and makes one call at the end.
theorem List.compareLexTimeAtMost ∀ (cmp: a → a → Ordering) (cmpTime: a → a → Nat) (bound: Nat)
    (cheap: ∀ (x y: a) => cmpTime x y ≤ bound) (xs ys: List a):
    List.compareLex.time cmp xs ys cmpTime ≤ Nat.min xs.length ys.length * (bound + 2) + 1 :=
  match xs, ys with
    | [], [] => byComputing
    | [], [y, ..ys] => byComputing
    | [x, ..xs], [] => byComputing
    | [x, ..xs], [y, ..ys] =>
      let shorter := Nat.min xs.length ys.length
      let spread: (shorter + 1) * (bound + 2) = shorter * (bound + 2) + (bound + 2) := algebra
      rewrite Nat.minSucc xs.length ys.length then
        arithmetic [
          List.compareLexTimeAtMost cmp cmpTime bound cheap xs ys,
          Ordering.andThenTimeIs (cmp x y) (List.compareLex cmp xs ys),
          cheap x y,
          spread
        ]

--| Comparing two lists costs at most `(shorter + 1) * (bound + 2)`, for
--| the shorter list's length: [`List.compareLexTimeAtMost`] as a product.
theorem List.compareLexTimeAtMostProduct ∀ (cmp: a → a → Ordering) (cmpTime: a → a → Nat) (bound: Nat)
    (cheap: ∀ (x y: a) => cmpTime x y ≤ bound) (xs ys: List a):
    List.compareLex.time cmp xs ys cmpTime ≤ (Nat.min xs.length ys.length + 1) * (bound + 2) :=
  let shorter := Nat.min xs.length ys.length
  let spread: (shorter + 1) * (bound + 2) = shorter * (bound + 2) + (bound + 2) := algebra
  arithmetic [List.compareLexTimeAtMost cmp cmpTime bound cheap xs ys, spread]
