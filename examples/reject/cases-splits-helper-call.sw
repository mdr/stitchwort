-- expect-error: E-CASES
-- What `caller` throws is decided inside it, past its text pattern. `cases`
-- takes the call apart as data instead, into `Done` and `Call`, and is left
-- with a thrown value it knows nothing about. The note says what it did and
-- offers `match reify` on the call (SW-7728), which splits the same way in
-- the user's words; this theorem needs the inside of `caller` (SW-7731).
import Std (Option, Result, Text, Throw)

type Refusal = | NoToken | UnknownToken

def caller (header: Option Text): {Throw Refusal} Text :=
  let Some ("Bearer " ++ token) := header else Throw.throw NoToken
  if token == "s3cret" then "ada" else Throw.throw NoToken

def whoIs (header: Option Text): Result Text Refusal := Throw.toResult (() => caller header)

theorem onlyNoToken ∀ (header: Option Text) (refusal: Refusal)
    (turnedAway: whoIs header = Err refusal):
    refusal = NoToken :=
  cases
