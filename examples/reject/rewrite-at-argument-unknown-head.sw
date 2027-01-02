-- `at` is a variable here, and the rule's argument, but it is read as the
-- keyword, which leaves the rule no argument: its left side is then an unknown
-- alone (SW-9416). Written `(Nat.addZero at)`, it is read as meant.
-- expect-error: E-REWRITE-RULE
import Std (Nat)

theorem addZero ∀ (at more: Nat): at + more + 0 = at + more := rewrite Nat.addZero at more
