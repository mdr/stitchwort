# L-THEN-UNUSED: A `cases then t` whose `t` no case needed

A hint: `cases then t` tries `t` only in a case that computing, a contradiction and the hypotheses leave open, and here they close every case. So `t` does nothing, and it was never checked: a misspelt name in it goes unnoticed. Write `cases` alone. `lint --fix=then-unused` does it, and the proof is the same term.

A `cases` in another's `t` is checked once for each case of the outer one. It is reported only where none of those times needed its `t`. A `t` that was tried and closed no case isn't reported.

```sw broken
import Std (Bool)

theorem notNot ∀ (b: Bool): not (not b) = b := cases b then nonexistentLemma b
```

```sw fixed
import Std (Bool)

theorem notNot ∀ (b: Bool): not (not b) = b := cases b
```
