--| `Nat.choose`: the binomial coefficient, how many `k`-element choices there
--| are from `n` things. `Nat.choose 5 2` is 10.
-- A file of its own, so programs that don't count combinations don't check it.

--| The binomial coefficient `C(n, k)`, the number of ways to choose `k` of `n`
--| things, in any order. Defined recursively by Pascal's rule: choosing none
--| is one way, choosing from nothing is none, and a choice either takes the
--| first thing (`Nat.choose n k`) or leaves it (`Nat.choose n (Succ k)`).
def Nat.choose: (n: Nat) → (k: Nat) → Nat
  | _, Zero => 1
  | Zero, Succ _ => 0
  | Succ n, Succ k => Nat.choose n k + Nat.choose n (Succ k)

--| Choosing none of `n` things is one way.
theorem Nat.chooseZero ∀ (n: Nat): Nat.choose n 0 = 1 := byComputing

--| Choosing more things than there are gives no choice.
theorem Nat.chooseAbove ∀ (n k: Nat) (h: n < k): Nat.choose n k = 0 := match n, k with
  | Zero, Succ _ => byComputing
  | Succ n, Succ k =>
    let below: n < k := h
    let belowSucc: n < Succ k := Nat.leLessSucc n k (Nat.lessLe n k below)
    rewrite Nat.chooseAbove n k below, Nat.chooseAbove n (Succ k) belowSucc

--| Choosing all `n` things is one way.
theorem Nat.chooseSelf ∀ (n: Nat): Nat.choose n n = 1 := match n with
  | Zero => byComputing
  | Succ n => rewrite Nat.chooseAbove n (Succ n) (Nat.leRefl n), Nat.chooseSelf n

--| Choosing one of `n` things leaves `n` choices.
theorem Nat.chooseOne ∀ (n: Nat): Nat.choose n 1 = n := match n with
  | Zero => byComputing
  | Succ n => rewrite Nat.chooseOne n

test "choose 5 2" := Nat.choose 5 2 == 10

test "choose counts combinations" := List.length (List.combinations [1, 2, 3, 4] 2) == Nat.choose 4 2
