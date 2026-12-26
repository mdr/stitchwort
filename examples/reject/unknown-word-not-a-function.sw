-- expect-error: E-UNKNOWN-NAME
-- Where a value is wanted that isn't a function, a library function of the
-- same name can't be meant, so it isn't offered: `Std.Json.missing` takes a
-- field's name (SW-8663). Called, or given to a function, it still is.
import Std (List)

def alone: Nat := missing

def called: Nat := missing "age"

def handed: List Nat := ["age"].map missing
