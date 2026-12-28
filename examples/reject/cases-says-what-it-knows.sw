-- expect-error: E-CASES
-- A `cases` says "nothing proves" a part of the goal only where that is certain
-- (SW-8906). `rule` may be any property, so only a fact about it proves `rule m`.
-- Whether there is one can hang on what `cases` doesn't look for.
import Std (Bool, Nat)

-- Certain: `m` may be any other number.
theorem another ∀ (rule: Nat → Prop) (n m: Nat) (kept: rule n): rule m := cases

-- `n` and `m` are the same, by `Nat.leAntisym`.
theorem bothWays ∀ (rule: Nat → Prop) (n m: Nat) (kept: rule n) (up: n ≤ m) (down: m ≤ n): rule m := cases

def double (n: Nat): Nat := match n with
  | 0 => 0
  | Succ k => Succ (Succ (double k))

def odd (n: Nat): Bool := match n with
  | 0 => False
  | Succ k => !odd k

-- `double n` is never odd, which takes a proof by induction: this case can't
-- happen, and the splits alone don't show it.
theorem neverOdd ∀ (rule: Nat → Prop) (n k m: Nat) (kept: rule k): if odd (double n) then rule m else rule k := cases
