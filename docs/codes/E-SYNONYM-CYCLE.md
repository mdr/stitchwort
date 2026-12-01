# E-SYNONYM-CYCLE: Type synonyms that define each other

A synonym (`type A = …` with no constructors) is another name for a type, so one that mentions itself never reaches a type. Declare data with constructors instead.

```sw broken
type A = List A
```

```sw fixed
type A = | Leaf | Node (rest: List A)
```
