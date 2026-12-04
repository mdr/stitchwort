-- expect-error: E-INTERFACE-SHAPE
-- An interface's parameters are types (docs/proposals/interfaces.md
-- §5.1, D174; docs/proposals/type-former-interfaces.md): instances are
-- found by the first, and later ones are types the instance determines.
-- A parameter that is a number isn't supported.

interface Sized (a: Type) (n: Nat) = { size: a → Nat }
