# E-AMBIGUOUS: A name that could mean more than one thing

Several things of that name are in scope and none is preferred: a constructor that two of the file's types declare, an imported name that belongs to more than one type, a named argument that two parameters share, or a dot function that two `(..)` imports both add. Write the one you mean in full (`Shape.Square`), import the type instead of the constructor, pass the parameters by position, or write the dot call's function in full.

```sw broken
type Shape: Type =
  | Square (side: Nat)

type Tile: Type =
  | Square (colour: Nat)

def unit: Shape := Square 1
```

```sw fixed
type Shape: Type =
  | Square (side: Nat)

type Tile: Type =
  | Square (colour: Nat)

def unit: Shape := Shape.Square 1
```
