# L-UNUSED-IMPORT: A name an import lists that nothing in the file uses

A hint: an `import` lists a name that no name in the file reaches, written on its own, as a qualifier (`Set.empty`), as a type in a signature, or through one of its constructors or operations. Dot calls (`xs.toSet`), pipe sections (`|> .size`) and instances are found from types and need no import, so a name used only that way is unused. `lint --fix=unused-import` takes the name out of the list, and the whole `import` when it was the only one; the fix keeps every hash. `import N (..)`, a constructor imported on its own, and a project namespace's `import` whose names are all unused (it is what makes the file depend on that namespace) are left alone, as is a file with an error or an open goal.

```sw broken
import Std (List, Text)

def xs: List Nat := [1]
```

```sw fixed
import Std (List)

def xs: List Nat := [1]
```
