# L-GET-OR: A `Map` lookup with a fallback

A hint: `m.get key |> .getOrElse fallback`, `(m.get key).getOrElse fallback` and `Option.getOrElse (Map.get m key) fallback`, on a `Map`, make an `Option` only to open it again. `m.getOr key fallback` is the same lookup in one call: `Map.getOr` is defined as the first form, so the two are convertible and `lint --fix` writes the short form without being asked.  It stays quiet where the rewrite would be circular or not defined yet: in the definition of `.getOr` itself, in a declaration it is built on, and in the library files and the core loaded before it (the hint names a library definition, which there is not available to write; SW-6839).

Only a `Map`'s `get` is covered. A `List`, `Array`, `Vec`, `Text` or `NonEmptyList` `getOr` is defined through `List.getOr` or a `match`, not through `get`, so replacing a `get … getOrElse` there would be a different term. Nor is an option that is named and used again.

The hint stays silent in a theorem and in a `Prop`-valued definition: they state the form for proofs to unfold. Allow it with `@[allow "get-or"]` in a definition that keeps the form on purpose.

```sw broken
import Std (Map, Nat)

def count (m: Map Nat Nat) (key: Nat): Nat := m.get key |> .getOrElse 0
```

```sw fixed
import Std (Map, Nat)

def count (m: Map Nat Nat) (key: Nat): Nat := m.getOr key 0
```
