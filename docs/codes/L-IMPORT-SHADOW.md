# L-IMPORT-SHADOW: A declaration hides a name an `import (..)` brings

A warning: a declaration of the module has the same name as one that an `import N (..)` of the same file brings. The module's own names come first, so within the file the short name means the declaration and the imported one is out of reach. Write the imported one in full (`List.map`), rename the declaration, or import only the names you use. The program is still accepted, since the hiding may be on purpose, and there is no fix, since which of the two to rename is the author's choice. (An item listed by name, `import N (x)`, beside such a declaration is the error `E-IMPORT-CLASH`.)

```sw broken
import Std (Nat)
import Std.List (..)

def map (n: Nat): Nat := n + 1
```

```sw fixed
import Std (Nat)
import Std.List (..)

def increment (n: Nat): Nat := n + 1
```
