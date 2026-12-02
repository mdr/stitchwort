# E-NO-NAMESPACE: There's no namespace to look the name up in

Dot notation looks a name up in the namespace of the value's type, so the type must be a named type that is known there. This error means either that a file in a project doesn't start with a `namespace` line, or that the value before the dot is something with no namespace: a value of a type variable, a type, or a type family stuck on an unknown it can't unfold. (A function's namespace is `Function`, so `f.uncurry` works.) Add the namespace line, give the value a named type, or write the function's full name instead of the dot call.

```sw broken
def count (x: a): Nat := x.length
```

```sw fixed
def count (x: List a): Nat := x.length
```
