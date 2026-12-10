# E-BIND-TYPE: `<-` on a value of a type it doesn't read

`let x <- e` takes the value out of an `Option`, a `Result` or a value of another type with a `Monad` instance, and this value has a type with no instance, is a list (a list's elements are a comprehension's), or has a type not known yet here. Use `[for x in xs => …]` for a list, give your own type a `Monad` instance (`Monad.fromFlatMap` builds one), `let x := e` to name the value itself, or annotate `e` as in `let x <- (e: Option Nat)`.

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
