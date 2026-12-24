# E-NOT-A-FIELD: A section that isn't a field, where a field is expected

Where a `FieldOf r a` is expected, a getter section such as `.owner` is the field `owner` of the record `r` itself: its name, with how to read it and how to replace it. This is refused when the name isn't a field of `r` (the fields are listed), when it is a function called with a dot rather than something the record stores, when the section has arguments, when the field holds a proof, or when `r` isn't a record (a `new` type's `.value` included). A misspelt name gets a "did you mean". Name a field the record declares, as `.owner` or, for a field of a field, `.weight.grams`.

```sw broken
import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

def owner: FieldOf Parcel Text := .ownr
```

```sw fixed
import Std (FieldOf)

type Parcel = { owner: Text, sender: Text }

def owner: FieldOf Parcel Text := .owner
```
