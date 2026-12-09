-- expect-error: E-INSTANCE-OVERLAP
-- Two instances that would each supply the same parent are refused, naming
-- both, never chosen by order (docs/proposals/iso-transport.md §3.3):
-- declare `Base Item` once and both agree with it, as `Step`'s `Add` in
-- examples/accept/supplied-parents.sw.

interface Base (a: Type) = { op: a → a }

interface Child (a: Type) = { base: Base a, name: a → Text }

interface Other (a: Type) = { base: Base a, size: a → Nat }

type Item = | MkItem

instance Item.instChild: Child Item := { base = { op = i => i }, name = i => "item" }

instance Item.instOther: Other Item := { base = { op = i => i }, size = i => 1 }
