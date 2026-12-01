# E-IMPORT-CLASH: An import hidden by a declaration of the same name

This file, or another file of its namespace, declares the name that the import brings in, and a file's own names come first, so the import would be hidden entirely. Remove the import, or write the imported name in full where you mean it.

```sw broken
import List (length)

def length: Nat := 0
```

```sw fixed
def length: Nat := 0
```
