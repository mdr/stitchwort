-- expect-error: E-CASES
-- `caller` always throws `NoToken`, but only induction on `tries` shows it.
-- `cases` can't split a number, so it takes the call apart as data instead,
-- into `Done` and `Call`, and is left with a thrown value it knows nothing
-- about. The note says what it did and offers `match reify` on the call
-- (SW-7728), which splits the same way in the user's words.
import Std (Nat, Result, Text, Throw)

type Refusal = | NoToken | UnknownToken

def caller (tries: Nat): {Throw Refusal} Text := match tries with
  | Zero => Throw.throw NoToken
  | Succ fewer => caller fewer

def whoIs (tries: Nat): Result Text Refusal := Throw.toResult (() => caller tries)

theorem onlyNoToken ∀ (tries: Nat) (refusal: Refusal) (turnedAway: whoIs tries = Err refusal): refusal = NoToken :=
  cases
