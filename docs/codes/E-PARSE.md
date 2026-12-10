# E-PARSE: Syntax error

The parser couldn't read the source: a bracket is never closed, a token is in the wrong place, or a declaration stops early. The message says what it expected and where it gave up; the error is usually at or just before that point.

```sw broken
def x: Nat := (1 + 2
```

```sw fixed
def x: Nat := (1 + 2)
```

Keywords can't be names either: a definition whose last name part is a keyword, such as `def Shape.match`, is refused, since `s.match` reads `match` as the keyword. A record field named `match` is refused the same way, while `T.matches` stays legal.
