# W-NO-EFFECT: A statement line that performs nothing

Every line of a block but the last, and the first part of a sequence `a; b`, is run for its effects and its value is dropped. One that performs no effects does nothing: a function named but not called, a call missing an argument, a sum, or a `map` written as if it changed the list. Call the function, or remove the line; a `()` line and a `handle` never warn.

A call whose function is worked out by an expression, such as `(if quiet then Box.hello else Box.note) box`, runs as a call of a named function does when what it returns is a computation. Where that computation can't run, because it performs an ability the enclosing function doesn't have (the line above in a function without `IO`), the line only makes the computation and drops it, and the note says "its value is a computation that is never run". Add the ability to the function's type, or remove the line.

Such a call isn't run either where a value of any type will do: as an item of a list or a tuple, in `Some (…)`, or given to a function such as `def ignore (value: a): () := ()`. There the computation itself is the value. So the line `ignore [(if quiet then Box.hello else Box.note) box]` does nothing, nor does `let _ := [(if quiet then Box.hello else Box.note) box]`: a second label says which computation is never run. Write it on a line of its own.

```sw broken
import Std (Nat, Parse)
import Std.Parse (char, natDigits)

def shortNumber(): {Parse Char} Nat := natDigits 1 3

def forgotten(): {Parse Char} Nat :=
  char ','
  shortNumber
  shortNumber()
```

```sw fixed
import Std (Nat, Parse)
import Std.Parse (char, natDigits)

def shortNumber(): {Parse Char} Nat := natDigits 1 3

def forgotten(): {Parse Char} Nat :=
  char ','
  shortNumber()
  shortNumber()
```
