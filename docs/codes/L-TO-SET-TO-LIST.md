# L-TO-SET-TO-LIST: A list turned into a set and straight back

A hint: `numbers.toSet.toList` (and `numbers |> .toSet |> .toList`, or `(numbers.toSet).toList`) sorts the list and removes its duplicates. If the order doesn't matter, or first-occurrence order is wanted, `List.unique` keeps each element once in the order it appears. No fix is offered: the two orders differ, so it is the author's call.

```sw broken
import Std (List, Nat)

def distinct (numbers: List Nat): List Nat := numbers.toSet.toList
```

```sw fixed
import Std (List, Nat)

def distinct (numbers: List Nat): List Nat := numbers.unique
```
