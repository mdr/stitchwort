-- expect-error: E-TYPE-MISMATCH
-- expect-warning: W-MATCH-NOT-FOUND
-- An unnamed `match` whose arms fail says that it refined nothing where the
-- goal is a call that doesn't compute too (SW-8419).
import Std (Nat)

type Rule (a: Type) = { holds: a → Prop }

theorem failing ∀ (rule: Rule Nat) (n: Nat): rule.holds 3 := match n + n with
  | 0 => byComputing
  | Succ m => byComputing
