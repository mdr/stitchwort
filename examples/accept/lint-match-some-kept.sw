-- expect-warning: W-REDUNDANT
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

-- A trailing `_ => None` that earlier arms already cover is `W-REDUNDANT`:
-- the clause form adds back an implicit `None` arm no value reaches
-- (`W-MATCH-TOTAL`), so the lint leaves the definition alone.

def withP (d: Nat): Nat → Option Nat
  | 0 => Some d
  | Succ m => Some m
  | _ => None

-- A definition's whole body that is `Some`s and `None`s is left alone too,
-- though `x |> match some | …` would say it: that rewrite drops the
-- definition's equations (`firstGuard.eq.true`, …), which proofs rewrite with.
type Event = | BeginsShift (guard: Nat) | FallsAsleep | WakesUp

type Record = { time: Nat, event: Event }

def Record.fellAsleep (record: Record): Option Nat := match record.event with
  | FallsAsleep => Some record.time
  | _ => None

def firstGuard (event: Event): Option Nat := match event with
  | BeginsShift guard => Some guard
  | _ => None

-- The same for own arms with a `None` arm that isn't the last.
type Scan = | Corrupted (illegal: Nat) | Incomplete | Fine

def Scan.corruption: (scan: Scan) → Option Nat
  | Incomplete => None
  | Corrupted illegal => Some illegal
  | _ => None
