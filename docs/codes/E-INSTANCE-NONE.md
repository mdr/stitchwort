# E-INSTANCE-NONE: No usable instance for this type

There is no instance the compiler can use for that interface and type: none was declared, or the one declared has errors or isn't finished yet, and the note says which. Declare an instance in a module that owns the interface or the type, or pass a dictionary by name.

```sw broken
interface Pretty (a: Type) =
  { pretty: a → Text }

def shown: Text := Pretty.pretty 1
```

```sw fixed
interface Pretty (a: Type) =
  { pretty: a → Text }

instance Pretty.instNat: Pretty Nat :=
  { pretty = n => "n" }

def shown: Text := Pretty.pretty 1
```
