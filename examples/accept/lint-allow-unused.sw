-- expect-warning: L-ALLOW-UNUSED
-- `@[allow "name"]` on a declaration silences that lint there. One that
-- silences nothing is a hint, `allow-unused`, so a stale allow gets
-- removed; the allow on `costs` is used, and gives none.
import Std (List, Nat)

type Op = | Add | Multiply

@[allow "match-lambda"]
def costs (operators: List Op): List Nat := operators.map (op =>
  match op with
    | Add => 1
    | Multiply => 2)

@[allow "match-some"]
def next (n: Nat): Nat := n + 1
