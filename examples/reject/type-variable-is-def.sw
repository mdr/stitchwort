-- expect-error: E-NOT-A-TYPE
-- `x: a` means the number `a`, which isn't a type.

def a: Nat := 3

def same (x: a): a := x
