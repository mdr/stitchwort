# E-ATTRIBUTE: An attribute that can't be used here

The attribute is written where it doesn't apply: on a declaration of a kind it isn't for, with an argument it doesn't take or without one it needs (`json.as` takes the name of a value, without quotes, and the others that have an argument a string), twice, or on a partial definition. The note says where it belongs and what it does; `tailrec` is left off a definition with `{Partial}` in its type, whose machine already loops tail calls.

```sw broken
@[js.tag "type"]
interface Sized (a: Type) = { size: a → Nat }
```

```sw fixed
interface Sized (a: Type) = { size: a → Nat }
```
