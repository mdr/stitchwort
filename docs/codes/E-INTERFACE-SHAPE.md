# E-INTERFACE-SHAPE: An interface that isn't one type parameter

An interface has exactly one parameter, a type in `Type`, like `interface Pretty (a: Type)`. A superclass field must also be its interface applied to that parameter. Interfaces over several parameters, or over type constructors, aren't supported.

```sw broken
interface Convert (a: Type) (b: Type) =
  { convert: a → b }
```

```sw fixed
interface Convert (a: Type) =
  { convert: a → Nat }
```
