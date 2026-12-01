# E-INSTANCE-STUCK: Instance search waiting on something unknown

A dictionary in scope would fit only once an unknown is known: here `p: Pretty (List a)` gives `Pretty (List ?)`, and whether that is the element type of `[]` depends on what `[]`'s elements are, which nothing says. Resolution never guesses by solving the unknown to make the dictionary fit; it waits, then reports what it waited for. Annotate the argument or pass the dictionary by name.

```sw broken
interface Pretty (a: Type) =
  { pretty: a → Text }

def shown [auto p: Pretty (List a)] (x: a): Text := Pretty.pretty []
```

```sw fixed
interface Pretty (a: Type) =
  { pretty: a → Text }

def shown [auto p: Pretty (List a)] (x: a): Text := Pretty.pretty ([]: List a)
```
