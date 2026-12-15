-- `cases then t`: where `t` fails in a case and the case closes another way,
-- the attempt is undone, and so are its warnings: `t`'s `match` that finds
-- nothing to rewrite in the goal warns only in a case that keeps `t`.
import Std (Bool, List, Nat)

def withFalse (a: Nat) [auto h: a = a + 1]: Nat := a

def pick (b: Bool): Nat := match b with
  | True => 1
  | False => 0

theorem pickLe ∀ (b: Bool) (xs: List Nat) (n: Nat): pick b ≤ 1 + n :=
  cases then (match (match xs.head with
    | None => 0
    | Some a => withFalse a) with
    | _ => arithmetic)
