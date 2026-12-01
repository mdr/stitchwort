# E-TEXT-PATTERN: A text pattern that isn't one fixed text

A pattern matches a text at face value, so a pattern can't interpolate (`"${x}"`): the error spans the literal, or the part that isn't a text literal before `++`. To match a text that starts a certain way, write the start and a pattern for the rest (`"--" ++ rest`); to match one that ends a certain way, bind the text and test it in a guard (`| t if t.endsWith ".sw" => …`), because a suffix or a middle part would need a search.

```sw broken
def flag (t: Text): Nat := match t with
  | "${x}" => 0
  | _ => 1
```

```sw fixed
def flag (t: Text): Nat := match t with
  | "--" ++ _ => 0
  | _ => 1
```
