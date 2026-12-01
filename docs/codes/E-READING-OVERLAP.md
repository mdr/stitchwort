# E-READING-OVERLAP: A second reading for the same test

Each test function reads as one proposition for `= True` (and one more for `= False`), so that a pattern, an error message and a hover can always say which proposition a `Bool` test stands for. A second `@[reading]` theorem whose test is the same function at the same polarity is refused, and the message names the theorem already filed. Keep one reading, or give the second test its own function.

```sw broken
import Std (Bool, Nat, Iff)

def small (n: Nat): Bool := n < 10

@[reading]
theorem smallReads (n: Nat): small n ↔ n < 10 := { forward = h => h, backward = h => h }

@[reading]
theorem smallReadsAgain (n: Nat): small n ↔ n ≤ 9 := { forward = h => h, backward = h => h }
```

```sw fixed
import Std (Bool, Nat, Iff)

def small (n: Nat): Bool := n < 10

@[reading]
theorem smallReads (n: Nat): small n ↔ n < 10 := { forward = h => h, backward = h => h }
```
