-- expect-error: E-AUTO-STUCK
-- effectful-let-facts.md (c3): an `[auto]` argument about both an outer
-- and an inner `match`'s scrutinee that their equations don't prove is the
-- error it was without them, once each `match` has tried its equation.
import Std (Fail, List, Option)

def sameHeads (xs ys: List Nat) [auto same: xs.head = ys.head]: Nat := 0

def viaBoth (xs ys: List Nat): {Fail} Nat := match xs.head with
  | None => Fail.fail "no first"
  | Some _ =>
    match ys.head with
      | None => Fail.fail "no second"
      | Some _ => sameHeads xs ys
