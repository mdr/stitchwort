# E-PARSE: Syntax error

The parser couldn't read the source: a bracket is never closed, a token is in the wrong place, or a declaration stops early. The message says what it expected and where it gave up; the error is usually at or just before that point.

```sw broken
def x: Nat := (1 + 2
```

```sw fixed
def x: Nat := (1 + 2)
```
