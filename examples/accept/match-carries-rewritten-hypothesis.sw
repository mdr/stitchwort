-- A hypothesis rebound by `rewrite … at h then` is a `let`, so as a
-- scrutinee it is an expression, and its type mentions the scrutinee
-- beside it. Carried along with `_` or its own name it tests nothing, and
-- the `match` on the other scrutinee already refines it in each
-- alternative, so the `match` is checked without that column (SW-7730;
-- before, `E-MATCH-MOTIVE`).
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
        | Ok user, uncounted => arithmetic
