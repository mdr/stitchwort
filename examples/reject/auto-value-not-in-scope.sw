-- expect-error: E-AUTO-NONE
-- An `auto` argument of a record of operations and their laws, which is
-- neither a proposition nor an interface, is a variable in scope: there is
-- nothing to decide, and no instance of it to write
-- (accept/auto-value-by-name-or-let.sw does what the note says).
type Monoid (a: Type) = {
  empty: a,
  join: a → a → a,
  left: ∀ (x: a) => join empty x = x
}

def twice [a: Type] [auto m: Monoid a] (x: a): a := m.join x x

def six: Nat := twice 3
