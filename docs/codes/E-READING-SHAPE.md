# E-READING-SHAPE: A `@[reading]` theorem whose test has the wrong shape

A reading's statement is `test = True ↔ P` (or `= False ↔ P`), where the test is the file's own function applied to the theorem's parameters, each exactly once, with nothing else applied. Then any call of that function with any arguments fits the reading, and `small 5` can't be the only test it covers. The message says what breaks the shape (a constant argument, an argument built with `+ 1`, a test that takes fewer parameters than it is passed) and how to write it.

```sw broken
import Std (Bool, Nat, Iff)

def small (n: Nat): Bool := n < 10

@[reading]
theorem smallFive: small 5 ↔ 5 < 10 := { forward = h => h, backward = h => h }
```

```sw fixed
import Std (Bool, Nat, Iff)

def small (n: Nat): Bool := n < 10

@[reading]
theorem smallReads (n: Nat): small n ↔ n < 10 := { forward = h => h, backward = h => h }
```
