-- expect-error: E-INTERFACE-SHAPE
-- An interface with several parameters can't have a superclass
-- (docs/proposals/type-former-interfaces.md): a superclass path is
-- followed on the first argument alone. Ask for the other interface as an
-- `auto` parameter where it's needed instead.

interface Pretty (a: Type) = { pretty: a → Text }

interface Items (c: Type) (item: Type) = {
  pretty: Pretty c,
  items: c → List item
}
