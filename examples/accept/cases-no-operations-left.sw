-- A computation taken apart as data ends, once each ability of its row is
-- accounted for, in an operation of the row with no abilities,
-- `Effect.NoOp`, which has no values. `cases` closes such a case at once,
-- as it does one with an `Empty` or a `Void` in scope (SW-7740). Before, it
-- went on splitting what the impossible operation was "answered" with: to
-- `E-CASES-BUDGET` in `refusedAsCallerRefuses`, and in
-- `refusedVisitsDontCount` to a split whose type the kernel refused
-- (`E-TYPE-MISMATCH`).
import Std (List, Option, Result, State, Text, Throw)

type Refusal = | NoToken | UnknownToken

def caller (headers: List (Nat, Text)): {Throw Refusal} Text :=
  let Some ("B " ++ token) := headers.lookup 1 else Throw.throw NoToken
  token

def visit (count: Nat) (headers: List (Nat, Text)): (Nat, Result Text Refusal) := State.run count (() =>
  Throw.toResult (() =>
    let name := caller headers
    State.modify (n => n + 1)
    "hello ${name}"))

theorem refusedVisitsDontCount ∀ (count: Nat) (headers: List (Nat, Text)) (refusal: Refusal)
    (refused: (visit count headers).snd = Err refusal):
    (visit count headers).fst = count :=
  cases

def callerOf (header: Option Text): {Throw Refusal} Text :=
  let Some ("Bearer " ++ token) := header else Throw.throw NoToken
  if token == "s3cret" then "ada" else Throw.throw UnknownToken

def greetingOf (header: Option Text): Result Text Refusal := Throw.toResult (() => "hello ${callerOf header}")

theorem refusedAsCallerRefuses ∀ (header: Option Text) (refusal: Refusal)
    (refused: Throw.toResult (() => callerOf header) = Err refusal):
    greetingOf header = Err refusal :=
  cases
