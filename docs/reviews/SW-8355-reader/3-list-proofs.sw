-- Finding 3. A proof whose own condition is a membership in a list knew the
-- test; now it knows the proposition, and `cases` and `byFacts` don't get
-- from it to the test. Each passes before the change and is refused after it.
import Std (Bool, List, Nat, NonEmptyList)

def score (n: Nat) (s: List Nat): Nat := if n ∈ s then 1 else 2

def scoreTest (n: Nat) (s: List Nat): Nat := if s.contains n then 1 else 2

theorem scoredIn ∀ (n: Nat) (s: List Nat) (h: score n s = 1): n ∈ s := if n ∈ s then byFacts else cases

theorem scoredInSome ∀ (n: Nat) (s: NonEmptyList Nat) (h: (if n ∈ s then 1 else 2) = 1): n ∈ s :=
  if n ∈ s then byFacts else cases

theorem scoreSmall ∀ (n: Nat) (s: List Nat): scoreTest n s ≤ 2 :=
  if n ∈ s then (rewrite (byFacts: s.contains n = True)) else cases

theorem useTrue ∀ (n: Nat) (s: List Nat) (use: s.contains n = True → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∈ s then use (byFacts) else no

theorem useFalse ∀ (n: Nat) (s: List Nat) (use: s.contains n = False → 1 = 2) (no: 1 = 2): 1 = 2 :=
  if n ∉ s then use (byFacts) else no
