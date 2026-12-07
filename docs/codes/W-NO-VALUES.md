# W-NO-VALUES: A type that can never be built

Every constructor of a type has a field of the type itself, so building one needs one already, and no value exists. The type is still accepted. Give a constructor without that field, an end case as `Nil` is for a list, or, for an endless stream, a function from the position, `Nat -> a`.

```sw broken
type Co (a: Type) = { head: a, tail: Co a }
```

```sw fixed
type Co (a: Type) = { head: a, tail: Option (Co a) }
```
