# L-IMPORT-SHADOW: A declaration hides a name an `import (..)` brings

A warning: a declaration of the module has the same name as one that an `import N (..)` of the same file brings from a project namespace. The module's own names come first, so within the file the short name means the declaration, not the imported one, which needs its full name (`Lib.helper`). Write the full name where you mean the import, rename the declaration, or import only the names you use. The program is still accepted, since the hiding may be on purpose, and there is no fix, since which of the two to rename is the author's choice. An item listed by name, `import N (x)`, beside such a declaration is the error `E-IMPORT-CLASH`. Nothing is said for the library's `import Std.Map (..)`: your own `size` beside it is ordinary, and `m.size` and `Map.size` still reach the library's.

It needs two namespaces, so there is no one-file example. In a project with these two files, `Use` gets the warning at `helper`:

```text
namespace Lib

def helper (n: Nat): Nat := n + 1
```

```text
namespace Use

import Lib (..)

def helper (n: Nat): Nat := n + 2
```

Rename the second `helper`, or write `Lib.helper` where the imported one is meant.
