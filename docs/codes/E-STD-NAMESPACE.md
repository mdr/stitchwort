# E-STD-NAMESPACE: A library namespace a program can't add to

The library's namespaces (`Nat`, `List`, `Effect`, `Std` itself) are the library's: a program imports from them, but a declaration it writes can't join one, since that would change what the namespace means wherever it is imported. Name the declaration in a namespace of your own.

```sw broken
import Std (Effect)

def Effect.size : Nat := 0
```

```sw fixed
def Mine.size : Nat := 0
```
