# E-NOT-A-FIELD: A section that isn't a field, where a field is expected

Where a `FieldOf r a` is expected, a getter section such as `.owner` is the field `owner` of the record `r` itself: its name, with how to read it and how to replace it. This is refused when the name isn't a field of `r` (the fields are listed), when it is a function called with a dot rather than something the record stores, when the section has arguments, when the field holds a proof, or when `r` isn't a record (a `new` type's `.value` included). A misspelt name gets a "did you mean". Name a field the record declares, as `.owner` or, for a field of a field, `.weight.grams`.

The record can also be missing because an argument before the field is only part-made: a table's shape with a column left out is still a function (`(done: Bool) → Job`), so nothing can be a field of it. The error is then at that argument and lists what it still waits for ("`shape` still waits for `done: Bool`"): give it those values, as with `|> .with (.done)`.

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
