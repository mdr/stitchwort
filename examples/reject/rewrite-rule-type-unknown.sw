-- expect-error: E-REWRITE-RULE
-- The rule is `_`, so nothing fixes its type yet: the error says that and
-- suggests giving its type, not that `_` isn't an equation.
import Std (Nat)

theorem bad ∀ (n: Nat): n = n := rewrite _
