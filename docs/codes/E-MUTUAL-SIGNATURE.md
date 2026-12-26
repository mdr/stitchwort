# E-MUTUAL-SIGNATURE: A type mentions something it is checked together with

In a group of declarations checked together, a header or type mentions another member of the group. Declare the dependency first.

It can happen by accident: a lowercase name in a type is a type variable only if nothing in the module has that name. Below, `List a` means the theorem `a`, whose proof uses `sameLength`. Give one of them another name, or bind the variable explicitly, with `[a: Type]` before the parameters.

```sw broken
theorem sameLength (xs: List a): xs.length = xs.length := byComputing

theorem a (xs: List b): xs.length = xs.length := sameLength xs
```

```sw fixed
theorem sameLength (xs: List a): xs.length = xs.length := byComputing

theorem sameAgain (xs: List b): xs.length = xs.length := sameLength xs
```
