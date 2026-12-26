# L-MARK-UNUSED: A mark for numbers on a field it doesn't reach

A hint: `@[json.digits]`, `@[json.text]` or `@[json.either]` on a field that holds the marked type itself, directly or in a `List` or an `Option`, or that holds another marked type which holds it in turn. These marks say how the numbers of a field are written, but such a field is written by the type it holds, whose own fields say how their numbers are written, so the mark changes nothing. Remove it: each number inside has a form already, from the mark or the type of the field that holds it. There is no quick fix, and no `@[allow]`, which a type doesn't take.

Every other field with one of these marks is written as it says, or, with no `Nat` or `Int` to write, is an error ([E-MARK-FIELD](E-MARK-FIELD.md)).

```sw broken
import Std (List, Nat)

@[json]
type Folder = { @[json.digits] size: Nat, @[json.digits] inside: List Folder }
```

```sw fixed
import Std (List, Nat)

@[json]
type Folder = { @[json.digits] size: Nat, inside: List Folder }
```
