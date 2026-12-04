-- An interface's later parameters are determined by its first
-- (docs/proposals/type-former-interfaces.md, option (d1)): an instance is
-- found by the first argument's type name, as for any interface, and gives
-- the others. So a container has one item type, and a call's item type can
-- be known only through the instance found.

interface Items (c: Type) (item: Type) = { items: c → List item }

instance Items.instList: Items (List a) a := { items = xs => xs }

instance Items.instOption: Items (Option a) a := {
  items = match
    | Some x => [x]
    | None => []
}

type Stock = { shelves: List (Text, Nat) }

-- A later argument may be any type built from the head's variables: here,
-- a pair.
instance Stock.instItems: Items Stock (Text, Nat) := { items = s => s.shelves }

-- `item` is fixed by the local dictionary alone: nothing else in the body
-- says what `Items.items xs` holds.
def count [auto d: Items c item] (xs: c): Nat := (Items.items xs).length

def total [auto d: Items c Nat] (xs: c): Nat := (Items.items xs).sum

def firstItem [auto d: Items c item] (xs: c): Option item := (Items.items xs).head

def stock: Stock := { shelves = [("rope", 2), ("lamp", 1)] }

test "list" := count [4, 5, 6] == 3
test "option" := total (Some 4) == 4
test "stock" := count stock == 2

-- The type of `firstItem stock` is `Option item` until the instance for
-- `Stock` says `item` is `(Text, Nat)`; only then does `.snd` resolve.
test "item through the instance" := (firstItem stock).map (.snd) == Some 2
