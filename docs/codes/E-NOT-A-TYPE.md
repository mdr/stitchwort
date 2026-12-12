# E-NOT-A-TYPE: Expected a type

A position that needs a type (after a `:`) holds something else, such as a number, or a constructor. A name can mean a constructor when you meant a type of the same name: an imported constructor (it comes with `import N (T)`) comes before what an `import M (..)` brings, so it hides `M`'s type without a sign. The error then says which two names are meant and where each comes from. Write the type in full (`M.Deduced`), or narrow an import so only one brings the name.

```sw broken
def x: 5 := 1
```

```sw fixed
def x: Nat := 1
```
