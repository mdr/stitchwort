-- An `auto` argument of a type that is neither a proposition nor an
-- interface is given by name, or found among the variables in scope: a
-- parameter, or a `let` (reject/auto-value-not-in-scope.sw).
type Monoid (a: Type) = {
  empty: a,
  join: a → a → a,
  left: ∀ (x: a) => join empty x = x
}

def sum: Monoid Nat := { empty = 0, join = (x y => x + y), left = (x => Std.Nat.zeroAdd x) }

def twice [a: Type] [auto m: Monoid a] (x: a): a := m.join x x

def byName: Nat := twice [m := sum] 3

def byLet: Nat :=
  let m := sum
  twice 3

def byParameter (m: Monoid Nat) (x: Nat): Nat := twice x

test "each finds it" := byName == 6 && byLet == 6 && byParameter sum 3 == 6
