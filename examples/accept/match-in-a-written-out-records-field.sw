-- expect-warning: W-UNREACHABLE
-- A goal or a hypothesis that an earlier `match` computed can hold
-- `f { from = p, to = p }.from.x`, where the scrutinee computes to `f p.x`: the
-- `match` finds it there too, also with several scrutinees and in a hypothesis
-- it refines. An arm that needs the goal unchanged (`rewritesAfter`) still has
-- it so. (SW-8915)
import Std (Bool, Nat)

type Point = { x: Nat, y: Nat }

type Line = { from: Point, to: Point }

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

theorem named ∀ (b: Bool) (p: Point) (f: Nat -> Bool) (h: asked f p = True): run b (l => f l.from.x) p = 5 :=
  match on b with
    | True =>
      match same: asked f p with
        | True => byComputing
        | False => arithmetic
    | False => byComputing

theorem inHypothesis ∀ (b: Bool) (p: Point) (f: Nat -> Bool)
    (h: run b (l => f l.from.x) p = 5):
    (if on b then asked f p else True) = True :=
  match on b with
    | True =>
      match asked f p with
        | True => byComputing
        | False => arithmetic
    | False => byComputing

theorem two ∀ (b: Bool) (p: Point) (f: Nat -> Bool): run2 b (l => f l.from.x) (l => f l.from.y) p = 5 := match on b with
  | True =>
    match asked f p, other f p with
      | True, True => byComputing
      | True, False => byComputing
      | False, True => byComputing
      | False, False => byComputing
  | False => byComputing

theorem rewritesBefore ∀ (b: Bool) (p: Point) (f: Nat -> Bool) (h: asked f p = True): run b (l => f l.from.x) p = 5 :=
  match on b with
    | True =>
      match asked f p with
        | True => rewrite h
        | False => arithmetic
    | False => byComputing

theorem rewritesAfter ∀ (b: Bool) (p: Point) (f: Nat -> Bool) (h: asked f p = True): run b (l => f l.from.x) p = 5 :=
  match on b with
    | True =>
      match same: asked f p with
        | True => rewrite same
        | False => arithmetic
    | False => byComputing
