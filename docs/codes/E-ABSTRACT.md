# E-ABSTRACT: An abstract type's insides, used outside its home

An `abstract type` hides its representation outside its home: the namespace that declares it and the namespaces beneath it (for a type in the standard library, the type's own namespace). Outside the home, a value of the type can't be built from its fields, have a field read or updated, or be taken apart by `match`, a pattern or `cases`, and a `T.ext` that states its fields (the one generated for a record) can't be used; it is made, read and changed with the functions its home defines. Those functions are sealed outside the home: `unfolding` can't name them and their generated equations (`f.unfold`, `f.eq1`) can't be used, so a proof about a variable uses the home's lemmas. `byComputing` still computes them on values with no variables in them, such as `(count [True, False]).yeses = 1`.

The fix is to use the type's functions and lemmas. If none does what's needed, the library is missing one: add it in the home, stated with the type's functions only, so callers don't depend on the representation.

The same holds for a value the checker works out itself (SW-8038). When an implicit argument or a `_` is worked out from a type that shows a constructor of the abstract type, such as a lemma of the home stated with it, nothing written builds the value, but the program would get one all the same: "`Pass` is abstract: one can't be worked out from its representation outside `Home`", with the function and the argument it was worked out for. It is refused only where a program computes it. In a statement, a proof, a proof passed as an argument or a proposition nothing runs, so there the checker may work out what it likes; and a value the home's own function, instance or field default gives is behind the home's name, so it is always fine. The fix is to give the argument a value made with the type's functions, `[pass := …]`.

```text
-- home.sw
namespace Home
abstract type Pass = | Token
def Pass.use (pass: Pass) (n: Nat): Nat := n
theorem Pass.shown: Pass.use Token 0 = Pass.use Token 0 := byComputing

-- out.sw
namespace Out
import Home (Pass)
def grab [pass: Pass] (same: Pass.use pass 0 = Pass.use pass 0): Pass := pass
def viaUnifier: Pass := grab Pass.shown       -- E-ABSTRACT: `pass` is worked out to be `Token`
```

Two namespaces are needed to show this, so the examples aren't checked here; `examples/projects/reject/abstract-type-*` has one project for each case, and `examples/projects/reject/forged-pass-through-unknown` and `examples/projects/accept/abstract-worked-out-where-nothing-runs` are the worked-out value refused and allowed.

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
