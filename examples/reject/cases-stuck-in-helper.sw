-- expect-error: E-CASES
-- `cases` goes into a helper with abilities and stops at the `match` its
-- `let … else` became. The helper's row is closed, so the note offers a
-- split on what the call did, `match reify (() => caller headers)`
-- (SW-7728), in place of the advice to make that `match` a local `def`.
import Std (List, Option, Result, Text, Throw)

type Refusal = | NoToken | UnknownToken

def caller (headers: List (Nat, Text)): {Throw Refusal} Text :=
  let Some ("Bearer " ++ token) := headers.lookup 1 else Throw.throw NoToken
  if token == "s3cret" then "ada" else Throw.throw NoToken

def whoIs (headers: List (Nat, Text)): Result Text Refusal := Throw.toResult (() => caller headers)

theorem onlyNoToken ∀ (headers: List (Nat, Text)) (refusal: Refusal)
    (turnedAway: whoIs headers = Err refusal):
    refusal = NoToken :=
  cases
