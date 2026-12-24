-- expect-error: E-UNKNOWN-NAME
-- The instance a mark generates repeats the type's parameters: their error
-- is reported once, for the type.
import Std (Json)

@[json]
type Box (a: Typ) = { it: a }
