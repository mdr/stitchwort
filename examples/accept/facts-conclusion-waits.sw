-- `byFacts` applies a rule whose conclusion mentions only a field of its
-- unknown, `fine new.book`, once a premise settles the unknown (SW-8292).

type Loan = { book: Nat, reader: Nat }

theorem field ∀ (saved: Loan → Prop) (fine: Nat → Prop) (b r: Nat)
    (rule: ∀ (new: Loan) => saved new → fine new.book) (done: saved { book = b, reader = r }):
    fine b :=
  byFacts

-- Each loan saved is tried, until one has the goal's book.
theorem eachInTurn ∀ (saved: Loan → Prop) (fine: Nat → Prop) (b c r: Nat)
    (rule: ∀ (new: Loan) => saved new → fine new.book)
    (done: saved { book = b, reader = r }) (other: saved { book = c, reader = r }):
    fine b :=
  byFacts

-- The first premise says too little of the loan too.
theorem bothWait ∀ (free: Nat → Bool) (saved: Loan → Prop) (fine: Nat → Prop)
    (b r: Nat) (rule: ∀ (new: Loan) => free new.reader = True → saved new → fine new.book)
    (out: free r = True) (done: saved { book = b, reader = r }):
    fine b :=
  byFacts

-- A call says as little as a field.
theorem call ∀ (saved: List Nat → Prop) (fine: Nat → Prop) (a b: Nat)
    (rule: ∀ (items: List Nat) => saved items → fine items.length) (done: saved [a, b]):
    fine 2 :=
  byFacts
