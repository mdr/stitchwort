# E-TERMINATION: Recursion that can't be shown to terminate

A recursive call isn't on a structurally smaller argument and no `decreasing` measure was given, so the definition might loop forever, which the logic can't allow. Match on the argument so the call is on a part of it, or add a measure.

```sw broken
def halvings (n: Nat): Nat := if n ≤ 1 then 0 else 1 + halvings (n / 2)
```

```sw fixed
def halvings (n: Nat): Nat decreasing n := if n ≤ 1 then 0 else 1 + halvings (n / 2)
```

When the call is in an arm that writes a name twice (`| [a, a, ..rest] => dedupe [a, ..rest]`) and its argument mentions that name, the error adds a note: in the body the name is the first occurrence, which isn't seen as a part of the matched value. Give the later occurrence its own name, compare them in a guard, and recurse on that one:

```sw
def dedupe (xs: List Nat): List Nat := match xs with
  | [a, a, ..rest] => dedupe [a, ..rest]
  | [a, ..rest] => [a, ..dedupe rest]
  | [] => []
```

```sw
def dedupe (xs: List Nat): List Nat := match xs with
  | [a, b, ..rest] if a = b => dedupe [b, ..rest]
  | [a, ..rest] => [a, ..dedupe rest]
  | [] => []
```
