-- A case that a hypothesis rules out is left out where the hypothesis or the
-- `match` reads a field of a record written out, as with a variable
-- (SW-5246). A hypothesis `edge ≤ x` doesn't rule out `x < edge` by itself,
-- with either: that takes `arithmetic`.
type Point = { x: Nat, y: Nat }

def side (edge: Nat) (point: Point): Nat := match point.x < edge with
  | True => 1
  | False => 2

theorem variable ∀ (corner point: Point) (left: (point.x < corner.x) = False): side corner.x point = 2 :=
  match point.x < corner.x with | False => byComputing

theorem inHypothesis ∀ (origin point: Point) (half: Nat)
    (left: (point.x < { x = origin.x + half, y = origin.y }.x) = False):
    side (origin.x + half) point = 2 :=
  match point.x < origin.x + half with | False => byComputing

theorem inMatch ∀ (origin point: Point) (half: Nat)
    (left: (point.x < origin.x + half) = False):
    side (origin.x + half) point = 2 :=
  match point.x < { x = origin.x + half, y = origin.y }.x with | False => byComputing

theorem throughLet ∀ (origin point: Point) (half: Nat)
    (left: (point.x < origin.x + half) = False):
    side (origin.x + half) point = 2 :=
  let corner: Point := { x = origin.x + half, y = origin.y }
  match point.x < corner.x with | False => byComputing
