# W-RANGE-IN-BRACKETS: A list literal whose only item is a range

A range is already a list, so `[0 ..< 3]` is a list holding one list, which is almost never meant. Drop the brackets for the numbers, or keep them around the range, `[(0 ..< 3)]`, if a list holding a list is what you want.

```sw broken
import Std (List, Nat)

def nested: List (List Nat) := [0 ..< 3]
```

```sw fixed
import Std (List, Nat)

def nested: List (List Nat) := [(0 ..< 3)]
```
