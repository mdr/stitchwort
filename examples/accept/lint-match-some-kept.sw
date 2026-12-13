-- A `match` with `None` arms that `match some` can't drop stays as written:
-- a `None` arm above a `Some` arm that takes some of its values would, with
-- the arm gone, send those values to the `Some` arm.
import Std (Nat, Option)

def positive (n: Nat): Option Nat := match n with
  | Zero => None
  | _ => Some n

def pred (n: Nat): Option Nat := match n with
  | 1 => None
  | Succ m => Some m
  | Zero => None

-- The same for a definition's own arms: the `None` arm for `1` is above a
-- `Some` arm for `Succ m` that takes `1` too.
def predecessor: (n: Nat) → Option Nat
  | 1 => None
  | Succ m => Some m
  | Zero => None
