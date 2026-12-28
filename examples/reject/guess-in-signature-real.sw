-- expect-error: E-MUTUAL-SIGNATURE
-- `same.sized` really is `Box.sized`, whose type mentions `Box.size`: a dot
-- call makes the cycle, as its checked body shows (SW-8980).
type Box = { count: Nat }
type Sized (n: Nat) = { label: Text }

def Box.size (box: Box): Nat := match [box] with
  | [] => 0
  | [same, .._] => same.sized.label.length

def Box.sized (box: Box): Sized (Box.size box) := { label = "box" }
