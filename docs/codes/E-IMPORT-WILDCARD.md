# E-IMPORT-WILDCARD: A `(..)` import of something that can't be imported whole

`import N (..)` imports every name of the namespace `N`, so it can't name `Std` itself (whose names are visible already), the file's own namespace, a name that is inside a namespace but isn't a namespace of its own, or a name that is only the start of namespace names. Import one of the namespaces it starts, or the names you need.

```sw broken
import Std (..)
```

```sw fixed
import Std (Nat)

def one: Nat := 1
```
