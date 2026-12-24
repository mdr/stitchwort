-- expect-error: E-MARK-FIELD
-- `new` types that hold each other with no record or union between them: the
-- form would be inside itself with no name to refer to it by.

import Std (Json, List, Option)

@[json]
type Rows = new List Cell

@[json]
type Cell = new Option Rows
