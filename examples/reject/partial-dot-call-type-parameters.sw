-- expect-error: E-PARTIAL-NONUNIFORM
-- Two partial definitions that really call each other, by dot calls, must
-- have the same type parameters (SW-8980).
type Box = { count: Nat }

def Box.walk [a: Type] (box: Box) (x: a): {Partial} a := match [box] with
  | [] => x
  | [same, .._] => if same.run == 0 then x else same.walk x

def Box.run (box: Box): {Partial} Nat := match [box] with
  | [] => 0
  | [same, .._] => same.walk 3
