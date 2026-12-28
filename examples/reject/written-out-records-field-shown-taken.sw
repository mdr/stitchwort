-- expect-error: E-REFL
-- What a side computes to is shown with the fields of written-out records taken:
-- `match f p.x with …`, which is what to `match` on, and not
-- `f { from = p, to = p }.from.x`. (SW-8915)
import Std (Bool, Nat)

type Point = { x: Nat, y: Nat }

type Line = { from: Point, to: Point }

def dot (p: Point): Line := { from = p, to = p }

def on (b: Bool): Bool := b.not

def run (b: Bool) (k: Line -> Bool) (p: Point): Nat := match b.not with
  | True =>
    match k (dot p) with
      | True => 5
      | False => 6
  | False => 5

theorem stuck ∀ (b: Bool) (p: Point) (f: Nat -> Bool): run b (l => f l.from.x) p = 5 := match on b with
  | True => byComputing
  | False => byComputing
