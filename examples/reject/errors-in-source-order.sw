-- expect-error: E-UNKNOWN-NAME
-- A declaration's errors are printed in source order, not in the order the
-- elaborator reached them: a `match` checks its arms by its decision
-- tree, so `u7` is reached before `u6`, and the inner `match`'s `u3`
-- before its `u2`.
import Std (Eq, List, Nat)

theorem arms ∀ (m: Nat) (n: Nat): m = m :=
  match m, n with
    | 0, 0 => u4
    | 0, k => u5
    | j, 0 => u6
    | j, k => u7

theorem nested ∀ (xs: List Nat): xs = xs :=
  match xs with
    | [] => u1
    | [x, ..rest] =>
      match rest with
        | [] => u2
        | [y, ..more] => u3
