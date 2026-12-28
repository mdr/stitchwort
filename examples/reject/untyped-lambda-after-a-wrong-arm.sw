-- expect-error: E-UNKNOWN-FIELD
-- The first arm of this `match` gives it its type, and with it the type of `k`
-- in the others. It is the wrong one here, and only that is reported: with it
-- right, the others need nothing written (SW-8913).
import Std (Nat, Text)

def after (n: Nat): Nat :=
  let step := match n with
    | 0 => (x: Nat) => x.nope
    | 1 => k => k + 1
    | _ => k => k * 2;
  step 3

-- Nothing is wrong here: the arms between them say what `k` is (SW-7688).
def unknown (n: Nat): Nat :=
  let step := match n with
    | 0 => k => k.max 2
    | _ => k => k * 2;
  step 3

-- A first arm that isn't a function says nothing of `k`, and only it is wrong.
def another (n: Nat): Nat :=
  let step := match n with
    | 0 => n.nope
    | _ => k => k * 2;
  step 3
