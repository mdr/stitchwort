-- expect-error: E-AUTO-STUCK
-- effectful-let-facts.md (c3): below `let Some first := xs.head else …`
-- an `[auto]` argument has the equation `xs.head = Some first`, and
-- nothing more. A premise about `xs.head` that the equation doesn't give
-- is still an error, the same one as without the equation.
import Std (Fail, List, Option)

def after (xs: List Nat) (x: Nat) [auto isAfter: xs.head = Some (x + 1)]: Nat := x

def viaLetElse (xs: List Nat): {Fail} Nat :=
  let Some first := xs.head else Fail.fail "empty"
  after xs first
