# E-DUPLICATE: Name defined twice

Two declarations in one namespace have the same name, or a name the language defines itself is defined again. Rename one of them.

```sw broken
def x: Nat := 1

def x: Nat := 2
```

```sw fixed
def x: Nat := 1

def y: Nat := 2
```
