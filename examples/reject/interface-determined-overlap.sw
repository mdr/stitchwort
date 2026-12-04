-- expect-error: E-INSTANCE-OVERLAP
-- The first argument determines the rest
-- (docs/proposals/type-former-interfaces.md): there's at most one instance
-- of an interface for each type name in its first argument, so `List a`
-- can't list its items both as `a` and as pairs.

interface Items (c: Type) (item: Type) = { items: c → List item }

instance Items.instList: Items (List a) a := { items = xs => xs }

instance Items.instNumbered: Items (List a) (Nat, a) := { items = xs => [] }
