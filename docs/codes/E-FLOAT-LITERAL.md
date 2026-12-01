# E-FLOAT-LITERAL: A literal that isn't a `Float`

A `Float` is a double, and a literal is refused when it rounds to an infinity, when it isn't zero but rounds to zero, or when a whole numeral isn't exactly a double. Write `Float.infinity` when an infinity is meant, or one of the nearest doubles the message names.

```sw broken
import Std (Float)

def huge: Float := 1e400
```

```sw fixed
import Std (Float)

def huge: Float := Float.infinity
```
