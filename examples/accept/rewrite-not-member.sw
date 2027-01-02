-- `¬P`, where `P` is a test, is the rule that the test is `False`, as `P` is
-- the rule that it is `True` (SW-9446).
import Std (Set, Text)

def pick (s: Set Text) (x: Text): Text := if x ∈ s then x else "none"

theorem inside ∀ (s: Set Text) (x: Text) (there: x ∈ s): pick s x = x := rewrite there

theorem outside ∀ (s: Set Text) (x: Text) (absent: x ∉ s): pick s x = "none" := rewrite absent

def small (n: Nat): Nat := if n < 10 then 1 else 2

theorem large ∀ (n: Nat) (above: ¬(n < 10)): small n = 2 := rewrite above

theorem eachLarge ∀ (f: Nat → Nat) (above: ∀ (k: Nat) (big: k ≥ 5) => ¬(f k < 10)): small (f 7) = 2 := rewrite above

theorem notTrue ∀ (b: Bool) (no: ¬(b = True)): (if b then 1 else 2) = 2 := rewrite no

theorem notFalse ∀ (b: Bool) (no: ¬(b = False)): (if b then 1 else 2) = 1 := rewrite no

theorem inFact ∀ (s: Set Text) (x: Text) (absent: x ∉ s) (h: pick s x = "a"): "none" = "a" := rewrite absent at h then h

theorem repeated ∀ (s: Set Text) (x: Text) (absent: x ∉ s): pick s x = "none" := rewrite repeatedly [absent]
