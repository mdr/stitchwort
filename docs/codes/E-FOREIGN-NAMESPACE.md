# E-FOREIGN-NAMESPACE: A declaration written in another namespace's name

Everything in a file goes in the namespace on its first line, so a declaration can't use a namespace's name as a prefix, `def P.foo` inside `namespace P`, and only functions and theorems can be added to another namespace's type. Write the declaration without the prefix.

```sw broken
namespace P

def P.foo: Nat := 1
```

```sw fixed
namespace P

def foo: Nat := 1
```
