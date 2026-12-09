-- expect-error: E-INSTANCE-SUPER
-- A parent declared on its own is the type's instance, so an instance that
-- contains another one is refused, as before; only a parent with no
-- instance of its own is supplied (docs/proposals/iso-transport.md §3.3).
-- The accepted neighbour, `Step` in examples/accept/supplied-parents.sw,
-- agrees with its declared `Add`.

interface Base (a: Type) = { op: a → a }

interface Child (a: Type) = { base: Base a, name: a → Text }

type Item = | MkItem | MkOther

instance Item.instBase: Base Item := { op = i => i }

instance Item.instChild: Child Item := { base = { op = i => MkOther }, name = i => "item" }
