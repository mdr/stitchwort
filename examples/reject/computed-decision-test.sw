-- expect-error: E-REFL
-- What a side computes to holds the test of a decision whose equation is no
-- longer said, `(List.decEq … xs ys).holds`: the note writes it as `xs == ys`,
-- and is left out where the label says that already.
namespace Probe

type Library = { loans: List Nat, best: Option (Pair Nat Text) }

theorem sameLists ∀ (xs ys: List Nat): (xs == ys) = True := byComputing

theorem sameLibraries ∀ (a b: Library): (a.loans == b.loans && a.best == b.best) = (b.loans == a.loans) := byComputing

theorem sameFirst ∀ (m: Nat) (xs: List Nat): ([Succ m, ..xs] == [Succ m, ..xs]) = True := byComputing
