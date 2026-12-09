-- expect-error: E-REFL
-- The file's own `not` below wins over the default one, so `isOdd`, above
-- it and unchanged, calls it: the theorem is false, and its error says the
-- default `not` is hidden (SW-6388, D3671).
def isOdd (n: Nat): Bool := not (n % 2 == 0)

theorem threeIsOdd: isOdd 3 = True := byComputing

def not (b: Bool): Bool := b
