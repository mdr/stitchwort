-- expect-error: E-UNKNOWN-NAME
-- `f` takes a number, so `m` isn't a type: it may be a misspelt `n`, and must
-- be named (SW-5390).
def same (f: Nat → Type) [n: Nat] (x: f n): f m := x
