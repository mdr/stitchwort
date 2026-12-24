-- Looking for a fact that a known constructor makes false (docs/syntax.md,
-- "cases") has limits of its own, and running out of them only means that
-- nothing was found: a fact as costly as this one to compute doesn't stop a
-- proof that closes without it (SW-8050).
def slow: Nat → Bool → Bool
  | 0, b => b
  | Succ k, b => slow k (slow k b)

def spend (limit: Option Nat): Bool := match limit with
  | None => True
  | Some most => slow most True

def countTo: Nat → Nat → Nat
  | 0, total => total
  | Succ k, total => countTo k (total + 1)

def fits (limit: Option Nat): Bool := match limit with
  | None => True
  | Some most => countTo most 0 == most

-- The fact alone: `h … = True` says what constructor `h …` is.
theorem oneFact ∀ (h: Bool → Bool) (n: Nat) (fact: h (slow 60 True) = True) (given: n = 5): n = 5 := cases

-- Costly only with the known value put in: a hypothesis closes the case.
theorem byHypothesis ∀ (g: Nat → Option Nat) (n: Nat)
    (known: g n = Some 60)
    (fact: spend (g n) = True)
    (given: n = 5):
    n = 5 :=
  cases

-- And here nothing closes it before the splits.
theorem bySplits ∀ (g: Nat → Option Nat) (a b: Bool)
    (known: g 1 = Some 60)
    (fact: spend (g 1) = True):
    (a && b) = (b && a) :=
  cases

theorem byNamedSplits ∀ (g: Nat → Option Nat) (a b: Bool)
    (known: g 1 = Some 60)
    (fact: spend (g 1) = True):
    (a && b) = (b && a) :=
  cases a, b

-- Out of steps rather than depth.
theorem aLimit ∀ (setting: Text → Option Nat) (a b: Bool)
    (known: setting "limit" = Some 5000000)
    (fact: fits (setting "limit") = True):
    (a && b) = (b && a) :=
  cases
