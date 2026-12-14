-- An unnamed fact is in scope for `auto` and `arithmetic`, so a goal lists
-- it as `_: P`: an unnamed `if`'s condition, `_: ¬P` below it, and the
-- fact about a `let`'s result from its call's spec
-- (docs/proposals/effectful-let-facts.md, D4089).
import Std (Fail, List, Nat, Option)

theorem zeroOrPositive ∀ (n: Nat): n = 0 ∨ n > 0 := if n = 0 then ? else Inr ?

def firstPlusOne (xs: List Nat): {Fail} Nat :=
  let first := xs.head.orFail "empty"
  let isHead: xs.head = Some first := ?
  first + 1
