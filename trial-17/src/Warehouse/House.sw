--| The warehouse's tables, and what is asked of them and written to them.
namespace Warehouse.House

import Std (Bool, Duration, Instant, Int, List, Nat, Option, Spelling, Sql, Text, byDecision)
import Warehouse.Schema (Schema)

--| `least`: under so many pieces on all shelves, the supplier is told.
@[sql]
type Product = { id: Nat, name: Text, least: Nat }

--| `most`: how many pieces it holds at most, of all products together.
@[sql]
type Shelf = { id: Nat, name: Text, most: Nat }

--| How many pieces of a product are on a shelf.
@[sql]
type Stock = { id: Nat, shelf: Nat, product: Nat, pieces: Nat }

--| Goods that came in.
@[sql]
type Receipt = { id: Nat, product: Nat, pieces: Nat }

--| Goods that went out, for an order.
@[sql]
type Dispatch = { id: Nat, order: Text, product: Nat, pieces: Nat }

--| Pieces on a shelf set aside for an order, at the moment `made`.
@[sql]
type Reservation = {
  id: Nat,
  order: Text,
  shelf: Nat,
  product: Nat,
  pieces: Nat,
  made: Instant
}

--| What became of telling the supplier. `Unsure` is for a person to look into:
--| we have stopped asking, and don't know whether they have the order.
type Standing = | Waiting | Told | Refused | Unsure

def Standing.spelling: Spelling Standing :=
  Spelling.of (match
    | Waiting => "waiting"
    | Told => "told"
    | Refused => "refused"
    | Unsure => "unsure")

instance Standing.stored: Sql.Stored Standing := Standing.spelling.stored

--| A time during which a product is under its lowest amount, from `since` until
--| it is `over`, and the one order for it: so many `pieces`.
@[sql]
type Shortage = {
  id: Nat,
  product: Nat,
  pieces: Nat,
  since: Instant,
  standing: Standing,
  over: Bool
}

type House = {
  products: List Product,
  shelves: List Shelf,
  stock: List Stock,
  receipts: List Receipt,
  dispatches: List Dispatch,
  reservations: List Reservation,
  shortages: List Shortage
}

def House.stockProduct: Sql.Link House Stock Product := Sql.link .stock .product (to := .products) (key := .id)
def House.stockShelf: Sql.Link House Stock Shelf := Sql.link .stock .shelf (to := .shelves) (key := .id)
def House.receiptProduct: Sql.Link House Receipt Product := Sql.link .receipts .product (to := .products) (key := .id)
def House.dispatchProduct: Sql.Link House Dispatch Product :=
  Sql.link .dispatches .product (to := .products) (key := .id)

def House.reservedProduct: Sql.Link House Reservation Product :=
  Sql.link .reservations .product (to := .products) (key := .id)
def House.reservedShelf: Sql.Link House Reservation Shelf := Sql.link .reservations .shelf (to := .shelves) (key := .id)

def House.shortProduct: Sql.Link House Shortage Product := Sql.link .shortages .product (to := .products) (key := .id)

def Products.table: Sql.Table House Product :=
  Sql.table .products (key := .id)
    |> .withMade .id
    |> .withUnique .name
    |> .referredToBy House.stockProduct
    |> .referredToBy House.receiptProduct
    |> .referredToBy House.dispatchProduct
    |> .referredToBy House.reservedProduct
    |> .referredToBy House.shortProduct

def Shelves.table: Sql.Table House Shelf :=
  Sql.table .shelves (key := .id)
    |> .withMade .id
    |> .withUnique .name
    |> .referredToBy House.stockShelf
    |> .referredToBy House.reservedShelf

def Stocks.table: Sql.Table House Stock :=
  Sql.table .stock (key := .id)
    |> .withMade .id
    |> .withUniqueAll (.shelf, .product)
    |> .refersBy House.stockProduct
    |> .refersBy House.stockShelf

def Receipts.table: Sql.Table House Receipt :=
  Sql.table .receipts (key := .id) |> .withMade .id |> .refersBy House.receiptProduct

def Dispatches.table: Sql.Table House Dispatch :=
  Sql.table .dispatches (key := .id) |> .withMade .id |> .refersBy House.dispatchProduct

def Reservations.table: Sql.Table House Reservation :=
  Sql.table .reservations (key := .id)
    |> .withMade .id
    |> .withUniqueAll (.order, .shelf) (more := [Sql.field .product])
    |> .refersBy House.reservedProduct
    |> .refersBy House.reservedShelf

def Shortages.table: Sql.Table House Shortage :=
  Sql.table .shortages (key := .id) |> .withMade .id |> .refersBy House.shortProduct

def Tables.all: List Sql.Described := [
  Products.table.described,
  Shelves.table.described,
  Stocks.table.described,
  Receipts.table.described,
  Dispatches.table.described,
  Reservations.table.described,
  Shortages.table.described
]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision

--| What a shelf has of a product.
def stockOf (shelf product: Nat): Sql.Query House Stock :=
  Stocks.table.all |> .whereIs .shelf shelf |> .whereIs .product product

def shelfById (id: Nat): Sql.Query House Shelf := Shelves.table.all |> .whereIs .id id

--| How many pieces a shelf holds, of all products.
def heldOn (shelf: Nat): Sql.One House Int :=
  Stocks.table.all |> .whereIs .shelf shelf |> .total (Sql.the .pieces).sumOrZero

--| A shelf with how many pieces it holds.
type Load = { shelf: Shelf, held: Int }

def loads: Sql.WithTotals House Shelf Load Load :=
  Sql.WithTotals.of (shelf held => { shelf, held })
    |> .each .shelf Shelves.table.all
    |> .with .held Stocks.table.all House.stockShelf.fromTarget (Sql.the .pieces).sumOrZero

--| The shelves that hold more than their limit. There should be none.
def overfull: Sql.Query House Load :=
  loads.query |> .whereThat ((Sql.the .held).minus (Sql.the .shelf.most) |> .passes (Sql.moreThan 0))

--| Everything on a shelf.
def onShelf (shelf: Nat): Sql.Ordered House Stock Stock :=
  Stocks.table.all |> .whereIs .shelf shelf |> .orderBy .product

--| A product with its amount over all shelves.
type Amount = { product: Product, pieces: Int }

def amounts: Sql.WithTotals House Product Amount Amount :=
  Sql.WithTotals.of (product pieces => { product, pieces })
    |> .each .product Products.table.all
    |> .with .pieces Stocks.table.all House.stockProduct.fromTarget (Sql.the .pieces).sumOrZero

def report: Sql.Ordered House Amount Amount := amounts.query.ordered (Sql.ascending .product.id)

--| The products under their lowest amount.
def short: Sql.Query House Amount :=
  amounts.query |> .whereThat ((Sql.the .pieces).minus (Sql.the .product.least) |> .passes (Sql.lessThan 0))

def productById (id: Nat): Sql.Query House Product := Products.table.all |> .whereIs .id id

--| How many pieces of a product there are on all shelves.
def amountOf (product: Nat): Sql.One House Int :=
  Stocks.table.all |> .whereIs .product product |> .total (Sql.the .pieces).sumOrZero

--| The shortages of a product that aren't over. There is one at most.
def openOf (product: Nat): Sql.Query House Shortage :=
  Shortages.table.all |> .whereIs .product product |> .whereIs .over False

--| The shortages that the supplier is still to be told of.
def untold: Sql.Ordered House Shortage Shortage :=
  Shortages.table.all |> .whereIs .over False |> .whereIs .standing Waiting |> .orderBy .id

def shortageById (id: Nat): Sql.Query House Shortage := Shortages.table.all |> .whereIs .id id

def begin (product pieces: Nat) (since: Instant): Sql.Add House :=
  Shortages.table.add (id => { id, product, pieces, since, standing = Waiting, over = False })

--| Ends the shortage of a product.
def end (product: Nat): Sql.Write House := Shortages.table.set [Sql.to .over True] .product (Sql.is product)

--| Ends the shortage of a product if the supplier is still to be told of it.
def withdraw (product: Nat): Sql.Write House :=
  Shortages.table.setThat [Sql.to .over True] (((Sql.is product).on .product).and ((Sql.is Waiting).on .standing))

--| Writes down what became of telling the supplier. News that comes late changes nothing.
def settle (shortage: Nat) (standing: Standing): Sql.Write House :=
  Shortages.table.setThat [Sql.to .standing standing] (((Sql.is shortage).on .id).and ((Sql.is Waiting).on .standing))

def setLeast (product least: Nat): Sql.Write House := Products.table.set [Sql.to .least least] .id (Sql.is product)

def newProduct (name: Text) (least: Nat): Sql.Add House := Products.table.add (id => { id, name, least })
def newShelf (name: Text) (most: Nat): Sql.Add House := Shelves.table.add (id => { id, name, most })

--| How many pieces of a product are reserved on a shelf, for all orders, by
--| every reservation there is: one that has run out counts until it is given up.
def reservedOn (shelf product: Nat): Sql.One House Int :=
  Reservations.table.all |> .whereIs .shelf shelf |> .whereIs .product product |> .total (Sql.the .pieces).sumOrZero

def reservationOf (order: Text) (shelf product: Nat): Sql.Query House Reservation :=
  Reservations.table.all |> .whereIs .order order |> .whereIs .shelf shelf |> .whereIs .product product

--| Gives up the reservations that are a day old.
def release (now: Instant): Sql.Write House :=
  Reservations.table.delete .made (Sql.atMost (now.minus (Duration.ofHours 24)))

def reserve (order: Text) (shelf product pieces: Nat) (made: Instant): Sql.Add House :=
  Reservations.table.add (id => { id, order, shelf, product, pieces, made })

def resize (reservation pieces: Nat): Sql.Write House :=
  Reservations.table.set [Sql.to .pieces pieces] .id (Sql.is reservation)

def recordReceipt (product pieces: Nat): Sql.Add House := Receipts.table.add (id => { id, product, pieces })

def recordDispatch (order: Text) (product pieces: Nat): Sql.Add House :=
  Dispatches.table.add (id => { id, order, product, pieces })

def recount (row pieces: Nat): Sql.Write House := Stocks.table.set [Sql.to .pieces pieces] .id (Sql.is row)

def newStock (shelf product pieces: Nat): Sql.Add House := Stocks.table.add (id => { id, shelf, product, pieces })
