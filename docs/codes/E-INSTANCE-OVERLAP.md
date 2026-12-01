# E-INSTANCE-OVERLAP: A second instance for one interface and type

There is at most one instance of an interface for each type name, and a second one is refused where it is declared, whatever its parameters. Another choice for the same type is a named alternative (a `def` of the interface's type), passed by name.

```sw broken
interface Pretty (a: Type) =
  { pretty: a → Text }

type Item =
  | MkItem

instance Item.instPretty: Pretty Item :=
  { pretty = i => "item" }

instance Item.instLoud: Pretty Item :=
  { pretty = i => "ITEM" }
```

```sw fixed
interface Pretty (a: Type) =
  { pretty: a → Text }

type Item =
  | MkItem

instance Item.instPretty: Pretty Item :=
  { pretty = i => "item" }

def loud: Pretty Item :=
  { pretty = i => "ITEM" }
```
