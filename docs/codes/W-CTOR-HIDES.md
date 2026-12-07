# W-CTOR-HIDES: A constructor that hides one of the same name

A file declares a constructor named like one it imports, or the prelude's, and also writes the hidden one, as `Option.None`. A constructor name means one thing in a file (D3615), so from the declaration on the short name means the new constructor. Rename the new one, or keep the type in a file that doesn't need the other.

```sw broken
type Cell = | Wall | None

def get (o: Option Nat): Nat := match o with
  | Some n => n
  | Option.None => 0
```

```sw fixed
type Cell = | Wall | Empty

def get (o: Option Nat): Nat := match o with
  | Some n => n
  | None => 0
```
