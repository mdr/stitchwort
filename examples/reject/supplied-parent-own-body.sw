-- expect-error: E-INSTANCE-NONE
-- An instance supplies its parents only once it is checked, so its own
-- body can't leave one out to have it filled in: there is no `Base Item`
-- to fill it with (docs/proposals/iso-transport.md §3.3). Giving `base`
-- in the literal, as `Tally` does in examples/accept/supplied-parents.sw,
-- supplies it.

interface Base (a: Type) = { op: a → a }

interface Child (a: Type) = { base: Base a, name: a → Text }

type Item = | MkItem

instance Item.instChild: Child Item := { name = i => "item" }
