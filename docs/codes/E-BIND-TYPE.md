# E-BIND-TYPE: `<-` on a value that isn't an `Option` or a `Result`

`let x <- e` takes the value out of an `Option` or a `Result`, and this value has another type (a list's elements are a comprehension's), or a type not known yet here. Use `[for x in xs => …]` for a list, `let x := e` to name the value itself, or annotate `e` as in `let x <- (e: Option Nat)`.

```sw broken
def firstDoubled (xs: List Nat): Option Nat :=
  let x <- xs
  Some (x * 2)
```

```sw fixed
def doubled (o: Option Nat): Option Nat :=
  let x <- o
  Some (x * 2)
```
