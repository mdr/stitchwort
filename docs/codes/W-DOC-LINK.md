# W-DOC-LINK: A doc link that names nothing

A warning: a link written in backticks inside square brackets in a `--|` comment names nothing, or more than one thing.

```sw broken
--| Doubles, see [`nothing`].
def double (n: Nat): Nat := n * 2
```

```sw fixed
--| Doubles, see [`double`].
def double (n: Nat): Nat := n * 2
```

In a standard-library file (or the core) it stays a warning: the library still loads for every program, and `stitchwort check --std FILE` reports it so the library's author can fix it.
