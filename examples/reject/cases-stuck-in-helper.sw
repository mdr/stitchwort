-- expect-error: E-CASES-BUDGET
-- `cases` goes into a helper with abilities and stops at the `match` its
-- `let … else` became. The helper's row is closed, so the note offers a
-- split on what the call did, `match reify (() => caller headers)`, which
-- needs no lemma about the helper and no change to it (SW-7728), in place
-- of the advice to make that `match` a local `def`; the proof that works
-- is the theorem below it.
import Std (List, Option, Result, Text, Throw)

type Refusal = | NoToken | UnknownToken

def caller (headers: List (Text, Text)): {Throw Refusal} Text :=
  let Some ("Bearer " ++ token) := headers.lookup "authorization" else Throw.throw NoToken
  if token == "s3cret" then "ada" else Throw.throw UnknownToken

def greeting (headers: List (Text, Text)): Result Text Refusal := Throw.toResult (() => "hello ${caller headers}")

theorem refusedAsCallerRefuses ∀ (headers: List (Text, Text)) (refusal: Refusal)
    (refused: Throw.toResult (() => caller headers) = Err refusal):
    greeting headers = Err refusal :=
  cases

theorem refusedAsCallerRefusesBySplit ∀ (headers: List (Text, Text)) (refusal: Refusal)
    (refused: Throw.toResult (() => caller headers) = Err refusal):
    greeting headers = Err refusal :=
  match reify (() => caller headers) with
    | return name => cases
    | Throw.raise thrown, _ => cases
