# E-INSTANCE-UNKNOWN-TYPE: Can't tell which type's instance to use

The type the instance is for isn't known yet: `[]` doesn't say what its elements are, and `Nil == Nil` doesn't say what the list holds. Resolution doesn't guess, so it waits and then reports this. Annotate the value, as in `([]: List Nat)` or `(Set.empty: Set Nat)`; if the unknown is a parameter's type, annotate the parameter, as in `(xs: List Nat)`.

```sw broken
interface Pretty (a: Type) =
  { pretty: a → Text }

instance Pretty.instNat: Pretty Nat :=
  { pretty = n => "n" }

instance Pretty.instList [auto p: Pretty a]: Pretty (List a) :=
  { pretty = xs => "list" }

def shown: Text := Pretty.pretty []
```

```sw fixed
interface Pretty (a: Type) =
  { pretty: a → Text }

instance Pretty.instNat: Pretty Nat :=
  { pretty = n => "n" }

instance Pretty.instList [auto p: Pretty a]: Pretty (List a) :=
  { pretty = xs => "list" }

def shown: Text := Pretty.pretty ([]: List Nat)
```
