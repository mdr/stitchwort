# E-INSTANCE-AMBIGUOUS: Two different dictionaries for one instance goal

Several dictionaries of the wanted interface and type are in scope, and nothing says they are the same, so the compiler won't choose between them. Pass the one you mean by name, as in `Pretty.pretty [pretty := first] x`.

```sw broken
interface Pretty (a: Type) =
  { pretty: a → Text }

def both [auto first: Pretty a] [auto second: Pretty a] (x: a): Text :=
  Pretty.pretty x
```

```sw fixed
interface Pretty (a: Type) =
  { pretty: a → Text }

def both [auto first: Pretty a] [auto second: Pretty a] (x: a): Text :=
  Pretty.pretty [pretty := first] x
```
