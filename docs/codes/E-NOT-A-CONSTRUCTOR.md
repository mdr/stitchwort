# E-NOT-A-CONSTRUCTOR: A pattern or expression that isn't a constructor

Something that is not a constructor is used where one is needed, for example a record type's name in front of a record literal.

```sw broken
type Item = { name: Text, price: Nat }

def tea: Item := Item { name = "tea", price = 3 }
```

```sw fixed
type Item = { name: Text, price: Nat }

def tea: Item := ({ name = "tea", price = 3 }: Item)
```
