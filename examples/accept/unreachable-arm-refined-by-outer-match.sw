-- expect-warning: W-UNREACHABLE
-- The `[]` arm can be deleted: in the `Ok values` arm `h` is
-- `(Ok values).flatMap check = Ok ys`, which is `Err "empty" = Ok ys` once
-- `values` is `[]`, although `h` is bound before `values` (SW-5040).

import Std (List, Nat, Result, Text)

def check (xs: List Nat): Result (List Nat) Text := match xs with
  | [] => Err "empty"
  | [x, ..rest] => Ok [x, ..rest]

theorem written ∀ (r: Result (List Nat) Text) (ys: List Nat) (h: r.flatMap check = Ok ys): r = Ok ys := match r with
  | Ok values =>
    match values with
      | [] => (Result.errNotOk h).impossible
      | [first, ..rest] => rewrite (Result.okInjective h).flipped
