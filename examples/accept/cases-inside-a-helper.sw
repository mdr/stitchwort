-- What a helper throws is decided by what it tests inside. `cases` first
-- takes the call apart from outside, as data, where what was thrown is any
-- `Refusal`; when that proves nothing, its last try goes into the call
-- first, past the text pattern one character at a time.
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

def item (path: Text): {Throw Refusal} Text := match path with
  | "/loans/" ++ id => id
  | _ => Throw.throw UnknownToken

def answer (path: Text): Result Text Refusal := Throw.toResult (() => "loan ${item path}")

theorem onlyUnknownToken ∀ (path: Text) (refusal: Refusal)
    (refused: answer path = Err refusal):
    refusal = UnknownToken :=
  cases
