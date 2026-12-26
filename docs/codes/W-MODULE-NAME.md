# W-MODULE-NAME: A name in a signature that is the module's own declaration

A name in a type that would have been an implicit type variable is instead the declaration of that name in the same module, so `List a` names the module's `a` rather than a fresh variable. Give one of them another name, or bind the variable explicitly, with `[a: Type]` before the parameters.

```sw broken
def size : List a -> Nat
  | Nil => 0
  | Cons _ xs => Succ (size xs)

def a : Type := Nat
```

```sw fixed
def size : List t -> Nat
  | Nil => 0
  | Cons _ xs => Succ (size xs)

def a : Type := Nat
```
