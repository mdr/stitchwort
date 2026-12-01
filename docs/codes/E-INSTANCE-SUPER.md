# E-INSTANCE-SUPER: A global instance's superclass isn't the instance found

A field whose type is an interface is a superclass, and a global instance's superclass must be the instance the compiler finds for that parent, so every way of reaching the parent agrees. This one gives another. Leave the field out so it is filled in from the instance, or write that instance.

```sw broken
interface Base (a: Type) =
  { op: a → a }

interface Child (a: Type) =
  { base: Base a, name: a → Text }

instance Base.instBool: Base Bool :=
  { op = b => b }

def always: Base Bool := { op = b => True }

instance Child.instBool: Child Bool :=
  { base = always, name = b => "bool" }
```

```sw fixed
interface Base (a: Type) =
  { op: a → a }

interface Child (a: Type) =
  { base: Base a, name: a → Text }

instance Base.instBool: Base Bool :=
  { op = b => b }

instance Child.instBool: Child Bool :=
  { name = b => "bool" }
```
