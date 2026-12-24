-- expect-error: E-MARK-FIELD
-- Types that hold each other inside something the mark can't follow, here a
-- pair and the file's own `List`, which is not the library's.

import Std (Json, Text)

@[json]
type Folder = { name: Text, files: (Text, File) }

@[json]
type File = { archive: List Folder }

@[json]
type List (a: Type) = | Empty | More (first: a)
