-- After `Succ (Succ _)`, the `m` of `Succ m` is `Zero`. In the last arm of
-- the inner `match`, which the `let` makes a function of its own, so is the
-- first part of `p`, by a match nearer the call. The `Zero` that is passed on
-- is a part of `n` all the same (SW-9263). Pairs with
-- reject/termination-part-of-two-matches.sw.
import Std (List, Nat)

def onNumber (n k: Nat) (p: (Nat, Nat)): Nat := match n with
  | 0 => 0
  | Succ (Succ m) => 0
  | Succ m =>
    let z := 0
    match k, p with
      | 1, (Succ _, _) => 0
      | _, _ => onNumber m 0 p

def onList (xs: List Nat) (k: Nat) (p: (List Nat, Nat)): Nat := match xs with
  | [] => 0
  | [_, _, .._] => 1
  | [_, ..rest] =>
    let z := 0
    match k, p with
      | 1, ([_, .._], _) => 0
      | _, _ => onList rest 0 p

-- The part is a constructor around such a one: `Succ Zero`.
def onTwo (n k: Nat) (p: (Nat, Nat)): Nat := match n with
  | 0 => 0
  | Succ 0 => 0
  | Succ (Succ (Succ m)) => 0
  | Succ m =>
    let z := 0
    match k, p with
      | 1, (Succ _, _) => 0
      | _, _ => onTwo m 0 p

test "onNumber" := onNumber 1 1 (0, 5) = 0
test "onTwo" := onTwo 2 1 (0, 5) = 0
