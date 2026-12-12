-- expect-error: E-INSTANCE-UNKNOWN-TYPE
-- Nothing says what the list's elements are, so there's no `Pretty` for
-- `xs`'s type: the parameter needs annotating, `(xs: List Nat)`.

interface Pretty (a: Type) =
  { pretty: a → Text }

instance Pretty.instNat: Pretty Nat :=
  { pretty = n => "n" }

instance Pretty.instList [auto p: Pretty a]: Pretty (List a) :=
  { pretty = xs => "list" }

def shown: Text := (let each := (xs: List _) => Pretty.pretty xs; each [])
