# E-IMPORT-UNKNOWN: An import of something that isn't there

The namespace doesn't exist, or it has no name of that one, and the note suggests the nearest name it does have. Check the spelling, and write a library namespace that isn't a default name as `import Std.Parse (…)`.

```sw broken
import List (sortt)

def x: Nat := 0
```

```sw fixed
import List (sort)

def x: Nat := 0
```
