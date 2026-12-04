-- expect-error: E-INSTANCE-HEAD
-- An instance of an interface with several parameters is still found by
-- its first argument's type name, which must be applied to distinct
-- variables (docs/proposals/type-former-interfaces.md): `List Nat` is
-- more specific than that. The later arguments may be any types built
-- from those variables, as in examples/accept/interfaces-determined.sw.

interface Items (c: Type) (item: Type) = { items: c → List item }

instance Items.instNats: Items (List Nat) Nat := { items = xs => xs }
