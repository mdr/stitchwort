-- expect-warning: W-MATCH-NOT-FOUND
-- The goal is a call that doesn't compute (`rule.holds`, by a rule that is a
-- variable), which says nothing of being a proposition: the kernel's sort for
-- it does. A named `match` that finds nothing there and whose arms don't use
-- the equation warns, as at any other proposition (SW-8419).
import Std (Nat)

type Rule (a: Type) = { holds: (a → a) → Prop }

theorem named ∀ (rule: Rule Nat) (h: rule.holds Succ) (n: Nat): rule.holds Succ := match e: n + n with
  | 0 => h
  | Succ m => h

-- Unnamed, with arms that check: a case split for the arms' own sake.
theorem unnamed ∀ (rule: Rule Nat) (h: rule.holds Succ) (n: Nat): rule.holds Succ := match n + n with
  | 0 => h
  | Succ m => h

-- A value of a type that is a variable isn't a proof, so nothing is said.
def value [a: Type] (x: a) (n: Nat): a := match e: n + n with
  | 0 => x
  | Succ _ => x
