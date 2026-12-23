-- expect-error: E-CASES-BUDGET
-- `cases` meets a call of a helper with abilities under a handler and takes
-- the computation apart as data, one operation after another. The note
-- offers a split on what the call did, `match reify (() => caller …)`,
-- which needs no lemma about the helper and no change to it (SW-7728); the
-- proof that works is the theorem below it.
import Std (Option, Result, Text, Throw)

type Refusal = | NoToken | UnknownToken

def caller (header: Option Text): {Throw Refusal} Text :=
  let Some ("Bearer " ++ token) := header else Throw.throw NoToken
  if token == "s3cret" then "ada" else Throw.throw UnknownToken

def greeting (header: Option Text): Result Text Refusal := Throw.toResult (() => "hello ${caller header}")

theorem refusedAsCallerRefuses ∀ (header: Option Text) (refusal: Refusal)
    (refused: Throw.toResult (() => caller header) = Err refusal):
    greeting header = Err refusal :=
  cases

theorem refusedAsCallerRefusesBySplit ∀ (header: Option Text) (refusal: Refusal)
    (refused: Throw.toResult (() => caller header) = Err refusal):
    greeting header = Err refusal :=
  match reify (() => caller header) with
    | return name => cases
    | Throw.raise thrown, _ => cases
