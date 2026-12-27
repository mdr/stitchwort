-- expect-error: E-TYPE-MISMATCH
-- Whether a call of `if … then f else f` performs anything isn't known before
-- it is checked, so it is checked in more than one way, and each is undone. All
-- the wrong arms in its argument are reported at once, each once (SW-8823).
import Std (Nat, Text)

def choose (c: Bool) (f: Nat → Nat) (n: Nat): Nat :=
  (if c then f else f) (match n with
    | 0 => n + "a"
    | 1 => 7
    | 2 => n.nope
    | _ => "b")
