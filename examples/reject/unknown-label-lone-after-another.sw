-- expect-error: E-INSTANCE-UNKNOWN-TYPE
-- Two unknowns of `unit` come before the one `foo` needs. Outside a type
-- mismatch, where several are compared, the one that is left prints as the
-- plain `_a`, not `_a₃`.

interface Pretty (a: Type) =
  { pretty: a → Text }

def unit [a: Type] (n: Nat): Nat := n

def foo [auto p: Pretty a] (x: Nat): Text := "x"

def shown: Text :=
  let u := (unit 1, unit 2)
  foo 3
