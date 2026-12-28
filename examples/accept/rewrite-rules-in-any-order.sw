-- SW-5243: a rule of `rewrite` doesn't lose the calls that a later rule is
-- about. `a % width` is defined by `a / width`, so replacing `a / width`
-- everywhere would open the remainder, and `columns` would find nothing.

import Std (Nat)

theorem rowsFirst ∀ (a b width: Nat)
    (rows: a / width = b / width)
    (columns: a % width = b % width):
    a / width * width + a % width = b / width * width + b % width :=
  rewrite rows, columns

theorem columnsFirst ∀ (a b width: Nat)
    (rows: a / width = b / width)
    (columns: a % width = b % width):
    a / width * width + a % width = b / width * width + b % width :=
  rewrite columns, rows

-- `Succ n / 1` computes to `Succ (n / 1)`, which the first rule would replace.
theorem oneInTheOther ∀ (n: Nat): n / 1 + Succ n / 1 = n + Succ n := rewrite Nat.divOne n, Nat.divOne (Succ n)

-- The same for a function of the program's own.
def twice (n: Nat): Nat := n + n

def four (n: Nat): Nat := twice n * 2

theorem ownFunction ∀ (a b: Nat) (p: twice a = b) (q: four a = b + 1): twice a + four a = b + (b + 1) := rewrite p, q

@[allow "rewrite-join"]
theorem chained ∀ (a b: Nat) (p: twice a = b) (q: four a = b + 1): twice a + four a = b + (b + 1) :=
  rewrite p then rewrite q

theorem rulesWithArguments ∀ (a b: Nat)
    (p: ∀ (n: Nat) => twice n = b)
    (q: ∀ (n: Nat) => four n = b + 1):
    twice a + four a = b + (b + 1) :=
  rewrite p _, q _

theorem inHypothesis ∀ (a b: Nat) (p: twice a = b) (q: four a = b + 1) (h: twice a + four a = 7): b + (b + 1) = 7 :=
  rewrite p, q at h

-- A copy hidden in a call is still replaced where that proves the goal.
theorem hiddenCopy ∀ (a b: Nat) (p: twice a = b): twice a + four a = b + b * 2 := rewrite p
