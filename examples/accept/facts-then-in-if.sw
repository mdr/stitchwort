-- `byFacts then t` never looks for a premise that waits: `t`'s own error
-- has the plain `if` checked again as a `match` with the test's fact, and
-- the theorems below hold of that `match` (SW-8265).

type Loan = { book: Nat, reader: Nat }

type Marked (low high: Nat) = { n: Nat, ok: low < high }

def pick (c free: Nat → Bool) (saved: Loan → Prop) (low high b r x: Nat)
    (rule: ∀ (new: Loan) => free new.book = True → saved new → low < high)
    (yes: c x = True → low < high)
    (no: c x = False → low < high)
    (out: free b = True) (done: saved { book = b, reader = r }):
    Marked low high :=
  if c x then { n = 1, ok = byFacts then arithmetic } else { n = 2, ok = byFacts then arithmetic }

def twin (c: Nat → Bool) (low high x: Nat)
    (yes: c x = True → low < high)
    (no: c x = False → low < high):
    Marked low high :=
  if c x then { n = 1, ok = byFacts then arithmetic } else { n = 2, ok = byFacts then arithmetic }

theorem picked ∀ (c free: Nat → Bool) (saved: Loan → Prop) (low high b r x: Nat)
    (rule: ∀ (new: Loan) => free new.book = True → saved new → low < high)
    (yes: c x = True → low < high)
    (no: c x = False → low < high)
    (out: free b = True) (done: saved { book = b, reader = r })
    (h: c x = True):
    pick c free saved low high b r x rule yes no out done = { n = 1, ok = yes h } :=
  rewrite repeatedly [pick, h]

theorem sameAsTwin ∀ (c free: Nat → Bool) (saved: Loan → Prop) (low high b r x: Nat)
    (rule: ∀ (new: Loan) => free new.book = True → saved new → low < high)
    (yes: c x = True → low < high)
    (no: c x = False → low < high)
    (out: free b = True) (done: saved { book = b, reader = r }):
    pick c free saved low high b r x rule yes no out done = twin c low high x yes no :=
  rewrite repeatedly [pick] then byComputing
