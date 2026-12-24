# E-PARSE: Syntax error

The parser couldn't read the source: a bracket is never closed, a token is in the wrong place, or a declaration stops early. The message says what it expected and where it gave up; the error is usually at or just before that point.

```sw broken
def x: Nat := (1 + 2
```

```sw fixed
def x: Nat := (1 + 2)
```

Keywords can't be names either: a definition whose last name part is a keyword, such as `def Shape.match`, is refused, since `s.match` reads `match` as the keyword. A record field named `match` is refused the same way, while `T.matches` stays legal.

An `if` needs its `else` everywhere but on a line of a block with more lines after it, where `if c then e` does `e` when `c` holds and then carries on (or, when `e` can't return, leaves the block; docs/syntax.md, "`if` lines"). So an `if` with no `else` as a block's last line, inside brackets, or as an argument is "expected `else`", with a note saying so:

```sw broken
def last (b: Bool): Nat :=
  let x := 1
  if b then x
```

```sw fixed
def last (b: Bool): Nat :=
  let x := 1
  if b then x else 0
```

A row of abilities can't be a type's argument (`Routes {State Nat}`): abilities belong to a function's arrow, `A → {…} B`, so write the function that performs them and give it that type.
