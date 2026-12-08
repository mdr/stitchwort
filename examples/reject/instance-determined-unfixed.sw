-- expect-error: E-INSTANCE-PARAMETER
-- A later parameter may be fixed by what the instance asks for
-- (docs/proposals/multi-parameter-interfaces.md R3), but nothing here
-- fixes `other`: `inner` gives `item`, not `other`, so no instance search
-- could choose it.

interface Items (c: Type) (item: Type) = { items: c → List item }

type Wrap (c: Type) = { inner: c }

instance Items.instWrap [auto inner: Items c item]: Items (Wrap c) other := { items = w => [] }
