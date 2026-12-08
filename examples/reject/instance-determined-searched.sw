-- expect-error: E-INSTANCE-CONTEXT
-- A parameter an instance's prerequisite fixes is never searched for
-- (docs/proposals/multi-parameter-interfaces.md §5.5): nothing says `item`
-- is smaller than `Wrap c`, so a search on it might never end.

interface Items (c: Type) (item: Type) = { items: c → List item }

interface Pretty (a: Type) = { pretty: a → Text }

type Wrap (c: Type) = { inner: c }

instance Items.instWrap [auto inner: Items c item] [auto pretty: Pretty item]: Items (Wrap c) item :=
  { items = w => Items.items w.inner }
