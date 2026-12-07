-- expect-error: E-TYPE-MISMATCH
-- An instance whose signature has an error is never registered, so the
-- `-` that needed it fails; the note says the instance has errors.
type Point = { x: Nat, y: Nat }

instance Point.instSub: Sub Point Nope := { sub = (a, b) => a }

def diff (a b: Point): Point := a - b
