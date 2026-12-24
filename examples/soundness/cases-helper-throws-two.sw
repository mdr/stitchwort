-- expect-error: E-CASES

import Std (Option, Result, Text, Throw)

type Refusal = | NoToken | UnknownToken

def caller (header: Option Text): {Throw Refusal} Text :=
  let Some ("Bearer " ++ token) := header else Throw.throw NoToken
  if token == "s3cret" then "ada" else Throw.throw UnknownToken

def whoIs (header: Option Text): Result Text Refusal := Throw.toResult (() => caller header)

-- `cases` goes into `caller` to see what it throws. It throws `NoToken` for
-- a missing header and `UnknownToken` for a wrong token, so "it only ever
-- refuses with `NoToken`" is false (`Some "Bearer x"`), and going into the
-- helper must find the second throw too.
theorem onlyNoToken ∀ (header: Option Text) (refusal: Refusal)
    (turnedAway: whoIs header = Err refusal):
    refusal = NoToken :=
  cases
