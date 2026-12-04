# E-INTERFACE-SHAPE: An interface whose parameters aren't types

An interface's parameters are types in `Type`, like `interface Pretty (a: Type)`. Its instances are found by the first parameter; any later ones are types the instance determines, as in `interface ToList (c: Type) (item: Type)`. A superclass field must be its interface applied to the parameter, and only an interface with one parameter can have superclasses. Interfaces over type constructors aren't supported.

```sw broken
interface Sized (a: Type) (n: Nat) =
  { size: a → Nat }
```

```sw fixed
interface Sized (a: Type) =
  { size: a → Nat }
```
