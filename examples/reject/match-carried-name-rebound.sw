-- expect-error: E-MATCH-MOTIVE
-- A hypothesis is carried along by a `match` only where no other pattern
-- of the alternative binds its name: here `Ok uncounted` would take the
-- name from the hypothesis, so the `match` is refused as written (SW-7730).
import Std (Option, Result, State, Text, Throw)

type Refusal = | NoToken | UnknownToken (token: Text)

def caller (token: Option Text): {Throw Refusal} Text :=
  let Some given := token else Throw.throw NoToken
  if given == "s3cret" then "ada" else Throw.throw (UnknownToken given)

def visit (count: Nat) (token: Option Text): (Nat, Result Text Refusal) := State.run count (() =>
  Throw.toResult (() =>
    let name := caller token
    State.modify (n => n + 1)
    "hello ${name}"))

theorem uncountedVisitsWereRefused ∀ (count: Nat) (token: Option Text)
    (uncounted: (visit count token).fst = count):
    (visit count token).snd.isErr = True :=
  rewrite Throw.isItsResult (() => caller token) at uncounted then
    rewrite Throw.isItsResult (() => caller token) then
      match Throw.toResult (() => caller token), uncounted with
        | Err error, _ => byComputing
        | Ok uncounted, uncounted => arithmetic
