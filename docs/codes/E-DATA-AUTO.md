# E-DATA-AUTO: A type's `auto` parameter isn't an interface

A data type's `auto` parameter is filled in by instance search wherever the type is written, so it can only ask for an interface, as in `[auto ord: Ord k]`. Write it as an ordinary parameter, `(x: T)`, if every use gives it.

```sw broken
type Checked (n: Nat) [auto ok: n = n] =
  { value: Nat }
```

```sw fixed
type Checked (n: Nat) =
  { value: Nat }
```
