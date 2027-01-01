-- expect-error: E-CASES
-- As `cases-stuck-in-helper.sw`, for a function whose type has a name: the
-- split the note offers gives the call every argument (SW-9348).
import Std (List, Nat, Option, Result, Text, Throw)

type Refusal = | NoToken | UnknownToken

def Lookup (a: Type): Type := (headers: List (Nat, Nat)) → {Throw Refusal} a

def caller (key: Nat): Lookup Text := headers =>
  let Some (Succ _) := headers.lookup key else Throw.throw NoToken
  Throw.throw UnknownToken

def whoIs (headers: List (Nat, Nat)): Result Text Refusal := Throw.toResult (() => caller 1 headers)

theorem onlyNoToken ∀ (headers: List (Nat, Nat)) (refusal: Refusal)
    (turnedAway: whoIs headers = Err refusal):
    refusal = NoToken :=
  cases
