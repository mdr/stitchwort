# E-ATTRIBUTE-UNKNOWN: An attribute the compiler doesn't know

The attributes are a closed set, so one that isn't among them is an error rather than being ignored, and a misspelling can't silently do nothing. The note lists the attributes, and suggests the nearest when the name is close to one.

```sw broken
type Shape =
  | @[js.rename "CIRCLE"] Circle (radius: Nat)
```

```sw fixed
type Shape =
  | Circle (radius: Nat)
```
