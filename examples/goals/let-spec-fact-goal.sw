-- After a `let` of a call with a spec, the fact about its result is in
-- scope unnamed, for `auto` and `arithmetic`; goals don't list it, as they
-- don't list an unnamed `if`'s (docs/proposals/effectful-let-facts.md).
import Std (Fail, List, Option)

def firstPlusOne (xs: List Nat): {Fail} Nat :=
  let first := xs.head.orFail "empty"
  let isHead: xs.head = Some first := ?
  first + 1
