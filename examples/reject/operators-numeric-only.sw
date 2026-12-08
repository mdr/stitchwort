-- expect-error: E-TYPE-MISMATCH
-- `%` is only for `Nat`, `Int` and `Float`: there's no interface for it, so an
-- expression with one is on numbers whatever else it has.
type Point = { x: Int, y: Int }

def wrap (p q: Point): Point := (p + q) % p
