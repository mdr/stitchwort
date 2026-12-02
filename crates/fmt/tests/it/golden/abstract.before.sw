-- `abstract` is a modifier on a type declaration, like `opaque` on a
-- `def` (docs/proposals/abstract-types.md).
abstract   type Tally = {yes: Nat,   no: Nat}

abstract  type Shape =
    | Dot
    | Line (size: Nat)

--| A doc comment stays above the modifier.
abstract type Meters = new Nat

def abstract (n: Nat): Nat := n
