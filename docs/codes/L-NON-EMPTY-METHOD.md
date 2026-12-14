# L-NON-EMPTY-METHOD: A NonEmptyList turned into a list for a method it has

A hint: `xs.toList.find p`, on a `NonEmptyList`, goes to a `List` for a method the `NonEmptyList` has itself. `xs.find p` is the same call, and so are the piped `xs.toList |> .find p` and the prefix `List.find xs.toList p`: each such method (`find`, `findMap`, `filter`, `filterMap`, `count`, `any`, `all`, `contains`, `take`, `drop`, `partition`, `takeWhile`, `dropWhile`, `get`, `foldLeft`, `sumBy`, `init`, `scanLeft`, `toSet`, `concat`, `startsWith`, `chunksOf`, `windows` and the others in the table of `docs/syntax.md`) has a lemma named for it, `NonEmptyList.findToList` and so on, saying it is the `List` function on `xs.toList`, and the `NonEmptyList` one is the one the rest of the library's lemmas talk about. `lint --fix=non-empty-method` drops the `.toList` (writing `xs.find p` for the prefix form, and `(.find p)` for the section `(.toList.find p)`). The statement of a method's own `…ToList` lemma is left alone.

It fires only where both names are the library's and the methods mean the same: not `maximum` or `last` (the `NonEmptyList` ones return the value, the `List` ones an `Option`), nor `map`, `sort`, `reverse`, `append`, `zipWith` or `dedupAdjacent` (the `NonEmptyList` ones return a `NonEmptyList`). In a proof, state the lemma with the `NonEmptyList` method and use its `…ToList` lemma to reach the `List` one, rather than allowing the hint. Allow it with `@[allow "non-empty-method"]` in a definition that keeps the list on purpose.

```sw broken
import Std (Nat, NonEmptyList, Option)

def firstBig (xs: NonEmptyList Nat): Option Nat := xs.toList.find (x => x > 3)
```

```sw fixed
import Std (Nat, NonEmptyList, Option)

def firstBig (xs: NonEmptyList Nat): Option Nat := xs.find (x => x > 3)
```
