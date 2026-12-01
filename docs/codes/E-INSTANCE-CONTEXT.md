# E-INSTANCE-CONTEXT: An instance asks for something that isn't about its head's variables

What an instance asks for, its `[auto …]` parameters, must be about the variables of its head and on a smaller type, so that finding instances always ends. This instance asks for the very goal it is defining. Ask instead for the instances of its head's type variables.

```sw broken
interface Pretty (a: Type) =
  { pretty: a → Text }

instance Pretty.instList [auto p: Pretty (List a)]: Pretty (List a) :=
  { pretty = xs => Pretty.pretty xs }
```

```sw fixed
interface Pretty (a: Type) =
  { pretty: a → Text }

instance Pretty.instList [auto p: Pretty a]: Pretty (List a) :=
  { pretty = xs => "list" }
```
