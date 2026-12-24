namespace Shop.Tables

type Item = { id: Nat }

def Items.first: Item := { id = 1 }

def Items.table: List Item := [Items.first]
