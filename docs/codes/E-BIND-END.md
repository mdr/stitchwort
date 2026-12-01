# E-BIND-END: A block with `<-` ends in the other wrapper

A block that reads a value with `let x <- e` gives the same wrapper as `e`, so one that reads a `Result` ends in `Ok` and one that reads an `Option` ends in `Some`; ending in the other is refused. Make the value the other wrapper first, with `.toResult "why"` or `.toOption`, and write the last line with the library's own constructor, in full as `Std.Option.Some` where the file has another `Some`.

```sw broken
def next (r: Result Nat Text): Result Nat Text :=
  let x <- r
  Some (x + 1)
```

```sw fixed
def next (r: Result Nat Text): Result Nat Text :=
  let x <- r
  Ok (x + 1)
```
