-- expect-warning: L-MATCH-LAMBDA
-- The clause-lambda lints read names as the checker resolves them. Here
-- `Some`, `None`, `True` and `False` are this file's own constructors, not
-- `Option`'s and `Bool`'s, so neither lambda is a `match some |` or a
-- `matches |`: each is only a lambda over a `match`, `match |`.
import Std (List, Nat)

type Maybe = | Some (value: Nat) | None

type Verdict = | True | False

def values (xs: List Nat): List Maybe := xs.map (x =>
  match x with
    | 0 => Some 0
    | _ => None)

def verdicts (xs: List Nat): List Verdict := xs.map (x =>
  match x with
    | 0 => True
    | _ => False)
