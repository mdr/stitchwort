# E-INSTANCE-REDUNDANT: An instance asks for a dictionary it already has

A dictionary of a superclass is already inside the dictionary of the interface that contains it, so asking for both would give two dictionaries that need not agree. Use the one inside the other; the error names the parameter to remove.

```sw broken
interface Base (a: Type) =
  { op: a → a }

interface Child (a: Type) =
  { base: Base a, name: a → Text }

def twice [auto b: Base a] [auto c: Child a] (x: a): a := Base.op (Base.op x)
```

```sw fixed
interface Base (a: Type) =
  { op: a → a }

interface Child (a: Type) =
  { base: Base a, name: a → Text }

def twice [auto c: Child a] (x: a): a := Base.op (Base.op x)
```
