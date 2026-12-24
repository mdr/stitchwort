-- `byFacts` proves a lemma's premises in any order: one that says too
-- little of the value it is about (`free new.book`, where the fact is of
-- the book `b`) waits for one that settles it (SW-8265).

type Loan = { book: Nat, reader: Nat }

theorem waits ∀ (free: Nat → Bool) (saved: Loan → Prop) (fine: Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → fine)
    (out: free b = True) (done: saved { book = b, reader = r }):
    fine :=
  byFacts

theorem twoWait ∀ (free: Nat → Bool) (known: Nat → Prop) (saved: Loan → Prop) (fine: Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → known new.reader → saved new → fine)
    (out: free b = True)
    (member: known r) (done: saved { book = b, reader = r }):
    fine :=
  byFacts

-- Two loans were saved, and only the further one's book was free.
theorem eachInTurn ∀ (free: Nat → Bool) (saved: Loan → Prop) (fine: Prop)
    (b c r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → fine)
    (out: free b = True)
    (done: saved { book = b, reader = r }) (other: saved { book = c, reader = r }):
    fine :=
  byFacts
