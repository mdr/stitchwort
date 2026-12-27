-- The number that an add makes is new (`Sql.Table.addNewNumber`): no row had it. So
-- nothing refers to it yet, and a shelf that is just added is empty.
import Std (Eq, List, Nat, Result, Sql, Text)

@[sql]
type Shelf = { id: Nat, name: Text }
@[sql]
type Stock = { id: Nat, shelf: Nat, pieces: Nat }
type House = { shelves: List Shelf, stock: List Stock }

def House.stockShelf: Sql.Link House Stock Shelf := Sql.link .stock .shelf (to := .shelves) (key := .id)

def Shelves.table: Sql.Table House Shelf :=
  Sql.table .shelves (key := .id) |> .withMade .id |> .withUnique .name |> .referredToBy House.stockShelf
def Stocks.table: Sql.Table House Stock := Sql.table .stock (key := .id) |> .withMade .id |> .refersBy House.stockShelf

def newShelf (name: Text): Sql.Add House := Shelves.table.add (id => { id, name })

theorem shelfIsNew ∀ (house after: House) (name: Text) (id: Nat) (done: (newShelf name).Allows house (Ok (id, after))):
    ∀ (shelf ∈ house.shelves) => shelf.id ≠ id :=
  Shelves.table.addNewNumber .id done

--| Every row of stock is on a shelf there was, so none is on the new one.
theorem shelfIsEmpty ∀ (house after: House) (name: Text) (id: Nat)
    (before: Stocks.table.Linked house) (done: (newShelf name).Allows house (Ok (id, after))):
    ∀ (row ∈ house.stock) => row.shelf ≠ id :=
  row there same =>
    let (shelf, listed, its) := Stocks.table.pointsAt House.stockShelf .shelf .id before there
    shelfIsNew house after name id done shelf listed (Eq.trans its same)
