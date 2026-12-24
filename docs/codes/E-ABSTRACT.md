# E-ABSTRACT: An abstract type's insides, used outside its home

An `abstract type` hides its representation outside its home: the namespace that declares it and the namespaces beneath it (for a type in the standard library, the type's own namespace). Outside the home, a value of the type can't be built from its fields, have a field read or updated, or be taken apart by `match`, a pattern or `cases`, and a `T.ext` that states its fields (the one generated for a record) can't be used; it is made, read and changed with the functions its home defines. Those functions are sealed outside the home: `unfolding` can't name them and their generated equations (`f.unfold`, `f.eq1`) can't be used, so a proof about a variable uses the home's lemmas. `byComputing` still computes them on values with no variables in them, such as `(count [True, False]).yeses = 1`.

A declaration of the home whose statement shows the representation is hidden with it: a lemma stated with a field or a constructor (`Tally.yesesIs: tally.yeses = tally.yes`), a value, a synonym, a constructor or a record's field whose type mentions one. Naming it outside the home is this error, in a proof as in a program, because the checker works out implicit arguments and `_` by copying from the types it meets: from such a statement it would copy a constructor or a field the author couldn't write. State the lemmas and values meant for others with the type's functions (`Tally.empty.yeses = 0`).

The fix is to use the type's functions and lemmas. If none does what's needed, the library is missing one: add it in the home, stated with the type's functions only, so callers don't depend on the representation.

Two namespaces are needed to show this, so the example isn't checked here; `examples/projects/reject/abstract-type-*` has one project for each case.

```text
-- counts.sw
namespace Counts
abstract type Tally = { yes: Nat, no: Nat }
def Tally.empty: Tally := { yes = 0, no = 0 }
def Tally.yeses (tally: Tally): Nat := tally.yes

-- voting.sw
namespace Voting
import Counts (Tally)
def yesOf (tally: Tally): Nat := tally.yes    -- E-ABSTRACT: use tally.yeses
```
