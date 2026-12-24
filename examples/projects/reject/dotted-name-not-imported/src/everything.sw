-- `(..)` brings `Item`, but no name with a dot.
namespace Shop.Everything

import Shop.Tables (..)

def spare: Item := { id = 2 }

def count: Nat := Items.table.length
