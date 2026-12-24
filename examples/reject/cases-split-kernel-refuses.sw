-- expect-error: E-CASES
-- `lookup` compares the keys, and its proofs of what it decided are typed by
-- the key as it is. `cases` splits the key all the same, and the kernel
-- refuses that split's type once the proof is done (SW-7868). The message
-- names the value and what to write; the second theorem is written so.
import Std (List, Option, Result, State, Text, Throw)

type Refusal = | NoToken | UnknownToken

def caller (headers: List (Text, Text)): {Throw Refusal} Text :=
  let Some ("Bearer " ++ token) := headers.lookup "authorization" else Throw.throw NoToken
  if token == "s3cret" then "ada" else Throw.throw UnknownToken

def visit (count: Nat) (headers: List (Text, Text)): (Nat, Result Text Refusal) := State.run count (() =>
  Throw.toResult (() =>
    let name := caller headers
    State.modify (n => n + 1)
    "hello ${name}"))

theorem refusedVisitsDontCount ∀ (count: Nat) (headers: List (Text, Text)) (refusal: Refusal)
    (refused: (visit count headers).snd = Err refusal):
    (visit count headers).fst = count :=
  cases

theorem refusedVisitsDontCountBySplit ∀ (count: Nat) (headers: List (Text, Text)) (refusal: Refusal)
    (refused: (visit count headers).snd = Err refusal):
    (visit count headers).fst = count :=
  match reify (() => caller headers) with
    | return name => cases
    | Throw.raise thrown, _ => byComputing
