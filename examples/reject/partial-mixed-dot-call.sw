-- expect-error: E-PARTIAL-MIXED
-- Two dot calls that really make a cycle of a total definition and a partial
-- one. Neither link is sure before types are known, and the checked bodies
-- show both (SW-3775).
type Box = { count: Nat }

def Box.looper (box: Box): Nat → {Partial} Nat := match [box] with
  | [] => (n => n)
  | [same, .._] => same.run

def Box.run (box: Box) (n: Nat): {Partial} Nat := match [box] with
  | [] => n
  | [same, .._] => same.looper n
