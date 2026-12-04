# E-AMBIGUOUS: A name that could mean more than one thing

Several things of that name are in scope and none is preferred: a constructor that two of the file's types declare, an imported name that belongs to more than one type, a named argument that two parameters share, a dot function that two `(..)` imports both add, or a dot function that two type aliases the file imports both have, where the value's type mentions neither but is both (`barcodes.concat.width` with `Barcode` and `Label` each a `List Stripe` with a `width`). Write the one you mean in full (`Shape.Square`, `Barcode.width barcodes.concat`), import the type instead of the constructor, pass the parameters by position, or write the dot call's function in full.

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
