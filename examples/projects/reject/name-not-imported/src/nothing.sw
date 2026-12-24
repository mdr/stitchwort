-- Imports nothing.
namespace Shop.Nothing

-- The library has an `Item` too.
def spare: Item := { id = 2 }

-- A constructor comes with its type.
def isOwing: Bool := Owing == Owing

-- Two namespaces declare it.
def rows: List Row := []

-- And a name with a dot.
def shown: Nat := Rows.shown

-- Shop.Prices uses this namespace, so it can't be imported here.
def dear: Price := 100

def limit: Nat := 1000

-- Several in one declaration: each has its hint.
def isPaid (item: Item) (status: Status): Bool := status == Paid && item.id < Rows.shown
