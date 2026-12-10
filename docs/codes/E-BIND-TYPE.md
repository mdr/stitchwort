# E-BIND-TYPE: `<-` on a value of a type it doesn't read

`let x <- e` takes the value out of an `Option`, a `Result`, a `List` or a value of another type with a `Monad` instance, and this value has a type with no instance, or a type not known yet here. Give your own type a `Monad` instance (`Monad.fromFlatMap` builds one), write `let x := e` to name the value itself, or annotate `e` as in `let x <- (e: Option Nat)`.

```sw broken
type Pair = { left: Nat, right: Nat }

def total (p: Pair): Option Nat :=
  let x <- p
  Some (x.left + x.right)
```

```sw fixed
type Pair = { left: Nat, right: Nat }

def total (p: Pair): Option Nat :=
  let x := p
  Some (x.left + x.right)
```
