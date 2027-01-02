-- The mark of a program's own `Path` has an error, and an instance is missing
-- for the library's `Std.Path`, another type with the same name: that error
-- isn't a result of the mark's, and its message doesn't say so (SW-5489).
-- expect-error: E-MARK-FIELD
import Std (Json, Nat)

@[json]
type Path = | Early | Late (f: Nat → Nat)

def ask [auto codec: Json.Codec a] (value: a): Nat := 1

def other (path: Std.Path): Nat := ask path
