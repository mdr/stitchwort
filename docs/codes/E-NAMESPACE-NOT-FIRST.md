# E-NAMESPACE-NOT-FIRST: The `namespace` line isn't first

A file's `namespace` line must come before its imports and declarations. Move it to the top of the file.

```sw broken
import List (length)
namespace Demo

def x: Nat := length [1]
```

```sw fixed
namespace Demo
import List (length)

def x: Nat := length [1]
```
