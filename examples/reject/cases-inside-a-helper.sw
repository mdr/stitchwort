-- expect-error: E-CASES
-- `caller` throws `UnknownToken` too, for a token it doesn't know. The last
-- try goes into the call and stops at the case where it does.
import Std (Option, Result, Text, Throw)
type Refusal = | NoToken | UnknownToken

def caller (header: Option Text): {Throw Refusal} Text :=
  let Some ("Bearer " ++ token) := header else Throw.throw NoToken
  if token == "s3cret" then "ada" else Throw.throw UnknownToken

def whoIs (header: Option Text): Result Text Refusal := Throw.toResult (() => caller header)

theorem onlyNoToken ∀ (header: Option Text) (refusal: Refusal)
    (turnedAway: whoIs header = Err refusal):
    refusal = NoToken :=
  cases
