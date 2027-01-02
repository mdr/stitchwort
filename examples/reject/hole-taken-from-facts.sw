-- The `_`s are taken from the facts after them, `a` and `b`, though what is
-- expected is about `a.skip x` and `b.skip y` (SW-9416).
-- expect-error: E-TYPE-MISMATCH
import Std (List, Nat)

type Scored = { kept: Nat, items: List Nat }

def Scored.skip (rest: Scored) (x: Nat): Scored := { rest | items = [x, ..rest.items] }

def Scored.better (first second: Scored): Scored := if second.kept ≤ first.kept then first else second

theorem betterOf ∀ (p: Scored → Prop) (first second: Scored) (one: p first) (two: p second):
    p (first.better second) :=
  match second.kept <= first.kept with
    | True => one
    | False => two

theorem leftOut ∀ (x y: Nat) (a b: Scored) (one: a.kept = 0) (two: b.kept = 0):
    ((a.skip x).better (b.skip y)).kept = 0 :=
  betterOf (s => s.kept = 0) _ _ one two
