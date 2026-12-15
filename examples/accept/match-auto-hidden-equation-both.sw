-- effectful-let-facts.md (c3): an `[auto]` argument that needs both an
-- outer and an inner unnamed `match`'s equations. The inner `match`'s
-- equation alone doesn't prove it; once the outer one is checked again
-- with its own, the inner one is too, and the argument is proved, as with
-- both `match`es named.
import Std (Fail, List)

def bothLong (x y: Nat) [auto long: 2 ≤ x + y]: Nat := x + y

def needBoth (xs ys: List Nat): {Fail} Nat := match xs.length with
  | 0 => Fail.fail "no first"
  | Succ _ =>
    match ys.length with
      | 0 => Fail.fail "no second"
      | Succ _ => bothLong xs.length ys.length

-- `auto` uses `arithmetic` over the facts in scope only in a module that
-- uses `arithmetic`.
theorem atMostItself ∀ (n: Nat): n ≤ n := arithmetic
