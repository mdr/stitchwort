-- expect-error: E-NOT-A-TYPE
-- A method whose signature is wrong (`Green` is a constructor, not a type),
-- used through a constructor receiver before the type it needs is
-- declared: the use `A.f` is a failed dependency, not an internal error.
type Key = | A | B

def Key.f (key: Key): Green := 1

test "uses it" := A.f

type Color = | Red | Green
