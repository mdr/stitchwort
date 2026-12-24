# W-NO-EFFECT: A statement line that performs nothing

Every line of a block but the last, and the first part of a sequence `a; b`, is run for its effects and its value is dropped. One that performs no effects does nothing: a function named but not called, a call missing an argument, a sum, or a `map` written as if it changed the list. Call the function, or remove the line; a `()` line and a `handle` never warn.

A line can also make a computation without running it, when the function it calls is worked out by an expression: in `(if quiet then Box.hello else Box.note) box` the call isn't taken for one that performs, so the line only builds what the chosen function would do and drops it. The note then says "its value is a computation that is never run". Put the call in the branches (`if quiet then box.hello else box.note`), or name the function first with `let`.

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
