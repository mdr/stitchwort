-- expect-error: E-INTERFACE-SHAPE
-- A superclass of an interface with several parameters is about the first,
-- which instances are found by (docs/proposals/multi-parameter-interfaces.md
-- R1). One about a later parameter is asked for as an `auto` parameter of
-- the interface instead, which the note shows.

interface Pretty (a: Type) = { pretty: a → Text }

interface Items (c: Type) (item: Type) = {
  pretty: Pretty item,
  items: c → List item
}
