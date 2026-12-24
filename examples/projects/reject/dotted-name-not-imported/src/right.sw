-- The line the errors suggest.
namespace Shop.Right

import Shop.Tables (Items)

def count: Nat := Items.table.length + Items.first.id
