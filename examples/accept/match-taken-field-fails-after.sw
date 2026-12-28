-- expect-warning: W-UNREACHABLE
-- metrics: retry no_fields_taken: rescued
-- A `match` that finds its scrutinee only once a written-out record's field is
-- taken gives what comes after it other types: `fact` in `after` would be `Yes =
-- Yes`, and `use` refuses it. The theorem is then checked again without that
-- search, all the rest as it was. In `nested` the outer `match` needs another
-- late search and the inner one must do without this one. (SW-8915)
import Std (Bool, Nat)

type Point = { x: Nat, y: Nat }

type Line = { from: Point, to: Point }

type Answer = | Yes

def dot (p: Point): Line := { from = p, to = p }

def asked (f: Nat -> Answer) (p: Point): Answer := f p.x

def on (b: Bool): Bool := b.not

def holds (b: Bool) (k: Line -> Answer) (p: Point): Prop := match b.not with
  | True => k (dot p) = Yes
  | False => True = True

theorem use ∀ (f: Nat -> Answer) (p: Point) (h: f p.x = Yes): asked f p = Yes := h

theorem after ∀ (b: Bool) (p: Point) (f: Nat -> Answer)
    (hb: on b = True) (h: holds b (l => f l.from.x) p):
    asked f p = Yes :=
  let known := match on b with
    | True => h
    | False => arithmetic
  let fact := match asked f p with | Yes => known
  use f p fact

def tested (f: Nat -> Bool) (p: Point): Bool := f p.x

def other (f: Nat -> Bool) (p: Point): Bool := f p.y

def run2 (b: Bool) (k j: Line -> Bool) (p: Point): Nat := match b.not with
  | True =>
    match k (dot p) with
      | True =>
        match j (dot p) with
          | True => 5
          | False => 5
      | False => 5
  | False => 5

theorem nested ∀ (b: Bool) (p: Point) (f: Nat -> Bool)
    (h: tested f p = True):
    run2 b (l => f l.from.y) (l => f l.from.x) p = 5 :=
  match on b with
    | True =>
      match other f p with
        | True =>
          match same: tested f p with
            | True => rewrite same
            | False => arithmetic
        | False => byComputing
    | False => byComputing
