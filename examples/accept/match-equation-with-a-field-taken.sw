-- expect-warning: W-UNREACHABLE
-- metrics: retry last_check: rescued
-- One test is found in the goal by taking the field of a written-out record,
-- the other only in the hypothesis: once the first is known, the goal asks the
-- second as `f (dot p).from.y`, which its equation is found for in the same
-- way. (SW-8921)
import Std (Bool, Nat, Eq)
type Point = { x: Nat, y: Nat }

type Line = { from: Point, to: Point }

type Pair = { line: Line, same: line.from = line.to }

def dot (p: Point): Line := { from = p, to = p }

def asked (f: Nat -> Bool) (p: Point): Bool := f p.x

def other (f: Nat -> Bool) (p: Point): Bool := f p.y

def on (b: Bool): Bool := b.not

def run (b: Bool) (k: Line -> Bool) (p: Point): Nat := match b.not with
  | True =>
    match k (dot p) with
      | True => 5
      | False => 6
  | False => 5

def run2 (b: Bool) (k j: Line -> Bool) (p: Point): Nat := match b.not with
  | True =>
    match k (dot p) with
      | True =>
        match j (dot p) with
          | True => 5
          | False => 5
      | False => 5
  | False => 5

theorem oneEach ∀ (b: Bool) (p: Point) (f: Nat -> Bool)
    (h: other f p = True):
    run2 b (l => f l.from.x) (l => f l.from.y) p = 5 :=
  match on b with
    | True =>
      match asked f p, other f p with
        | True, True => byComputing
        | False, True => byComputing
        | _, False => arithmetic
    | False => byComputing
