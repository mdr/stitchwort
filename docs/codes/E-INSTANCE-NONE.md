# E-INSTANCE-NONE: No usable instance for this type

There is no instance the compiler can use for that interface and type: none was declared, or the one declared has errors or isn't finished yet, and the note says which. Declare an instance in a module that owns the interface or the type, or pass a dictionary by name.

For `==`, `<` and `"${…}"` on a type of your own, the instance is derived when the type is declared, and the note says which field stopped it: a data field whose type has no instance, a function, or a field whose type depends on an earlier one. A proof field never does: it is left out of the comparison whatever it proves, so `type Weight = { grams: Nat, ok: 1 ≤ grams ∧ grams ≤ 30000 }` has `==`. The one exception is a proof field whose type mentions an earlier proof field.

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
