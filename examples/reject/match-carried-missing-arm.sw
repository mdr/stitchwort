-- expect-error: E-NONEXHAUSTIVE
-- A `match` that carries a rewritten hypothesis along is checked without
-- that column (SW-7730). A missing arm is reported as one, with a note that
-- the alternative to add has the carried column too.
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
      match Throw.toResult (() => caller token), uncounted with | Err error, _ => byComputing
