# L-INSERT-NEW: A set insertion guarded by a lookup

A hint: `if s.contains k then a else … s.insert k …`, where the `else` arm inserts the same key and uses `s` only there, looks the key up and then inserts it. `match s.insertNew k with | None => a | Some s => …` walks the tree once instead of twice (`Set.insertNew` is one descent that inserts as it goes back up). `Set.insertNewEq` proves it equal to the lookup and insert, and `Set.insertNewNone` and `Set.insertNewSome` follow from it, so `lint --fix=insert-new` writes the match and its result is worth checking.  It stays quiet where the rewrite would be circular or not defined yet: in the definition of `Set.insertNew` itself, in a declaration it is built on, and in the library files and the core loaded before it (the hint names a library definition, which there is not available to write; SW-6839).

```sw broken
import Std (Nat, Set)

def add (seen: Set Nat) (key: Nat): Set Nat :=
  if seen.contains key then seen else seen.insert key
```

```sw fixed
import Std (Nat, Set)

def add (seen: Set Nat) (key: Nat): Set Nat := match seen.insertNew key with
  | None => seen
  | Some next => next
```
