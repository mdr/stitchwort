-- Things of the program's own called `byComputing` don't get in the way of
-- the `byComputing` the compiler writes in the code it generates: a type's
-- derived laws, and the step that closes a `rewrite`.
namespace ByComputingName

-- A type parameter of that name, and a field: the derived `==`, ordering
-- and `ext` lemma are still made.
type Wrap (byComputing: Type) = { inner: byComputing, count: Nat }

type Small = { byComputing: Nat, size: Nat, small: size < 4 }

def grow (s: Small): Small := { s | byComputing = 2 }

type Shape (byComputing: Type) = | Dot | Box (byComputing: byComputing)

-- A local of that name where a `rewrite` closes its goal by computing.
def moved (byComputing n m: Nat) (same: n = m): n + 0 = m := rewrite same

test "the derived instances are there" :=
  ({ inner = 1, count = 2 }: Wrap Nat) == { inner = 1, count = 2 }
    ∧ (Box 1: Shape Nat) != Dot
    ∧ (grow { byComputing = 0, size = 1, small = Std.byDecision }).byComputing == 2
