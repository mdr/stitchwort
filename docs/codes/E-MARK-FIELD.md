# E-MARK-FIELD: A field of a marked type that doesn't convert

Only marked types convert. In a type marked `@[json]`, every field that holds data needs a type with a `Json.Codec`: the library's (`Text`, `Bool`, `SafeNat`, `SafeInt`, `List`, `Option`, `Map` with keys that have a `Json.Key`, `Json`), another marked type, or one with an instance written by hand. The error is at the field and names the type that has none. A plain `Nat` or `Int` is refused because it can be any size, and most JSON readers keep a number as a float, exact only up to 2^53: use `SafeNat` or `SafeInt`, or say how the field is written with `@[json.text]` (as `"123"`) or `@[json.digits]` (as a number with every digit) before the field's name, which goes for each number inside its type too (`@[json.digits] counts: List Nat`). A map's keys need a `Json.Key`, which text and the number types have; for a key type of your own the error shows the instance to write. The same code is given for `@[json.as VALUE]` when the value isn't a `Json.Codec`, or is one for a type that the field's type isn't and doesn't hold (the error names both types), or when another attribute says how the field is written too, for `@[json.either]` on a field with no whole number in its type, for `json.text` and `json.digits` both on one field, for either on a field whose type has no plain `Nat` or `Int` to write, for a constructor marked `@[json.other]` whose field isn't a `Text` (it holds the word or tag that was read), for one of the mark's attributes on a proof field, for a proof field whose fact can't be decided when a value is read, for a field whose default is worked out from another field (a default is part of the type's JSON form, the same for every value), for a data field whose type depends on another field (`slot: Fin size.value`; write `slot: SafeNat, fits: slot.value < size.value` instead, whose proof field is checked when a value is read), for a field that holds the marked type itself, or one that holds it in turn, inside anything but `List` and `Option` (in place of a pair, hold a marked record of your own, whose field may hold the type in turn), and for a `new` type that holds itself through `new` types only (`type Rose = new List Rose`: its form would be inside itself, with no name to refer to it by).

```sw broken
import Std (Nat, Text)

@[json]
type Parcel = { postcode: Text, grams: Nat }
```

```sw fixed
import Std (SafeNat, Text)

@[json]
type Parcel = { postcode: Text, grams: SafeNat }
```
