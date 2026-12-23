-- expect-error: E-MARK-FIELD
-- A marked type may hold itself directly and in `List` and `Option`; inside
-- anything else the mark can't follow it.
import Std (List, Text)

@[json]
type Folder = { name: Text, inside: List (Text, Folder) }
