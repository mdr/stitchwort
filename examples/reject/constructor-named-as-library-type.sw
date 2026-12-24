-- expect-error: E-MUTUAL-CONSTRUCTOR
-- A constructor named as a library type takes the name in its file: the
-- message says how to write the type.
type Shape = | Text (text: Text) | Dot
