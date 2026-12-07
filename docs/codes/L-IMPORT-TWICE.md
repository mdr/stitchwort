# L-IMPORT-TWICE: A name imported twice

A warning: two `import` lines list the same name, so one of them is redundant. Remove the duplicate. There is no fix, since which import list to keep, and whether to merge the lines, is the author's choice.

```sw broken
import Std (List, List)

def xs: List Nat := [1]
```

```sw fixed
import Std (List)

def xs: List Nat := [1]
```
