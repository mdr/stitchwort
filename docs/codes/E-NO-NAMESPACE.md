# E-NO-NAMESPACE: There's no namespace to look the name up in

Dot notation looks a name up in the namespace of the value's type, so the type must be a named type that is known there. This error means either that a file in a project doesn't start with a `namespace` line, or that the value before the dot is something with no namespace: a function, or a type family stuck on an unknown it can't unfold. Add the namespace line, or write the function's full name instead of the dot call.

```sw broken
def twice (f: Nat → Nat): Nat := f.size
```

```sw fixed
def twice (f: Nat → Nat): Nat := f 1
```
