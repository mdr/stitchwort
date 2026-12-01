# E-NAMESPACE-RESERVED: A namespace that starts with the library's name

A program's namespace can't be `Main`, the name a file without a namespace line has, and can't start with the name of one of the standard library's namespaces: `List.…` always means the library's. Choose another name.

```sw broken
namespace List

def x: Nat := 1
```

```sw fixed
namespace Demo

def x: Nat := 1
```
