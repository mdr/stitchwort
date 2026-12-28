-- expect-error: E-MARK-FIELD
-- A `new` type is written as its value, and a proof has none to write.
import Std (Json)

@[json]
type Small = new (2 < 3)
