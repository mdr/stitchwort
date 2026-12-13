-- expect-error: E-IMPORT-UNKNOWN
-- `List.map` inside the import's brackets names an extension, a function
-- one namespace adds to a type (`import P (Grid.probe)`), and `Std` adds
-- none to `List`: `map` is a function of the namespace `Std.List`, which
-- is imported with the namespace in the path. The note gives that form
-- (SW-4274, SW-6758).

import Std (List.map)
