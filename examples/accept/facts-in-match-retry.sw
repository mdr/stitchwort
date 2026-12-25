-- `first` wants the equation of the unnamed `match`, so the arms are checked
-- again with it when `byFacts` fails, and it closes there by `arithmetic`.
-- The definition checks that way, so the premise that waits is never looked
-- for: the term is the one it has without `rule` (SW-8265, SW-8340).

type Loan = { book: Nat, reader: Nat }

type Marked (n: Nat) = { k: Nat, first: n ≤ 6 ∨ 6 < n, ok: n ≤ 6 }

theorem same ∀ (n: Nat): (n <= 5) = (n <= 5) := byComputing

def noted (n: Nat) (free: Nat → Bool) (saved: Loan → Prop) (b r: Nat)
    (rule: ∀ (new: Loan) => free new.book = True → saved new → n ≤ 6)
    (out: free b = True) (done: saved { book = b, reader = r }):
    Option (Marked n) :=
  match n <= 5 with
    | True => Some { k = 1, first = cases then (same n), ok = byFacts }
    | False => None
