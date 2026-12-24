-- expect-error: E-MARK-FIELD
-- A library type with no JSON form can't be marked by a program: the note
-- says to hold it in a type of the program's own.
import Std (Float)

@[json]
type Forecast = { celsius: Float }
