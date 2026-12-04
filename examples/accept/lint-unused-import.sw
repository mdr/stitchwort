-- expect-warning: L-UNUSED-IMPORT
-- A name an `import` lists that nothing in the file looks up is unused: the
-- lint `unused-import` (a hint) names it, and its fix takes it out of the
-- list, or the whole `import` when it was the only name. Removing an import
-- nothing reads changes no term, so the fix keeps every hash.
import Std (Bool, List, Nat, Set, Text)
import Std (Map)
import Std.List (sum as total, length)

-- Fires on `Set`: `.toSet` and `.size` are found from the types of `xs` and
-- `xs.toSet`, not through an import.
def distinct (xs: List Nat): Nat := xs.toSet.size

-- The same through pipe sections.
def distinctPiped (xs: List Nat): Nat := xs |> .toSet |> .size

-- `Text` is the type of a text literal, but nothing writes it: it fires.
def greeting: Nat := "hello".length

-- `length` is used; `total`, its neighbour, fires; and `Map`, the only name
-- of its `import`, fires.
def count (xs: List Nat): Nat := length xs

-- `Bool` fires: `==` gives one, but the name is never written.
def isOne (n: Nat): Nat := if n == 1 then 1 else 0
