-- expect-error: E-CASES
-- `cases` goes into a helper with abilities and stops at the `match` its
-- `let … else` became, which waits for a number. The helper's row is closed,
-- so the note offers a split on what the call did, `match reify (() =>
-- caller headers)` (SW-7728), in place of the advice to make that `match` a
-- local `def`.
import Std (List, Nat, Option, Result, Text, Throw)

type Refusal = | NoToken | UnknownToken

def caller (headers: List (Nat, Nat)): {Throw Refusal} Text :=
  let Some (Succ _) := headers.lookup 1 else Throw.throw NoToken
  Throw.throw UnknownToken

def whoIs (headers: List (Nat, Nat)): Result Text Refusal := Throw.toResult (() => caller headers)

theorem onlyNoToken ∀ (headers: List (Nat, Nat)) (refusal: Refusal)
    (turnedAway: whoIs headers = Err refusal):
    refusal = NoToken :=
  cases
