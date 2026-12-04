-- expect-error: E-TYPE-MISMATCH
-- The instance found for the first argument determines the rest
-- (docs/proposals/type-former-interfaces.md): `Stock` lists its items as
-- pairs, so it isn't a container of `Nat`, and `total` can't add them up.

interface Items (c: Type) (item: Type) = { items: c → List item }

type Stock = { shelves: List (Text, Nat) }

instance Stock.instItems: Items Stock (Text, Nat) := { items = s => s.shelves }

def total [auto d: Items c Nat] (xs: c): Nat := (Items.items xs).sum

def stock: Stock := { shelves = [("rope", 2)] }

def stocked: Nat := total stock
