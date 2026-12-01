# E-INSTANCE-PARAMETER: An instance parameter its head doesn't fix

An instance is found by its type alone, so every parameter it has must be fixed by its head, and nothing could choose a `prefix`. A function that builds a dictionary from other arguments is a plain `def` of the interface's type, passed by name.

```sw broken
interface Pretty (a: Type) =
  { pretty: a → Text }

type Item =
  | MkItem

instance Item.instPretty (prefix: Text): Pretty Item :=
  { pretty = i => prefix ++ "item" }
```

```sw fixed
interface Pretty (a: Type) =
  { pretty: a → Text }

type Item =
  | MkItem

def withPrefix (prefix: Text): Pretty Item :=
  { pretty = i => prefix ++ "item" }
```
