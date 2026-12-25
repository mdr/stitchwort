-- What the tables' declarations promise, as one rule (`Sql.Table.Enforced`),
-- kept by every kind of write: one line for each table (`Sql.Table.Keeps`),
-- then a word for each write. The last part is what is read off the rule: the
-- row a reference points at, one of a column that may be null, and what a
-- table's own rule says of a row.
import Std (List, Nat, Option, Result, Sql, Text, auto)

@[sql]
type Driver = { id: Nat, name: Text }

@[sql]
type Order = { id: Nat, customer: Text, driver: Option Nat }

@[sql]
type Line = { id: Nat, order: Nat, item: Text, count: Nat }

type Shop = { drivers: List Driver, orders: List Order, lines: List Line }

def Shop.driverOf: Sql.Link Shop Order Driver := Sql.link .orders .driver (to := .drivers) (key := .id)

def Shop.orderOf: Sql.Link Shop Line Order := Sql.link .lines .order (to := .orders) (key := .id)

def Drivers.table: Sql.Table Shop Driver := Sql.table .drivers (key := .id) |> .referredToBy Shop.driverOf

def Orders.table: Sql.Table Shop Order :=
  Sql.table .orders (key := .id) |> .withMade .id |> .refersBy Shop.driverOf |> .referredToBy Shop.orderOf

def Lines.table: Sql.Table Shop Line :=
  Sql.table .lines (key := .id) |> .withMade .id |> .refersBy Shop.orderOf |> .withCheck "some" (line => line.count ≠ 0)

--| The keys are distinct, no line is of nothing, and what an order or a line
--| refers to is there.
def Shop.Sound (shop: Shop): Prop :=
  Drivers.table.Enforced shop ∧ Orders.table.Enforced shop ∧ Lines.table.Enforced shop

theorem driversKeep: Drivers.table.Keeps Shop.Sound := _ _ _ _ => auto
theorem ordersKeep: Orders.table.Keeps Shop.Sound := _ _ _ _ => auto
theorem linesKeep: Lines.table.Keeps Shop.Sound := _ _ _ _ => auto

theorem added ∀ (shop after: Shop) (customer: Text) (id: Nat) (before: shop.Sound)
    (done: (Orders.table.add (id => { id, customer, driver = None })).Allows shop (Ok (id, after))):
    after.Sound :=
  ordersKeep.add before done

def newLine (order: Nat) (item: Text): Sql.Add Shop := Lines.table.add (id => { id, order, item, count = 1 })

theorem allAdded ∀ (shop after: Shop) (order: Nat) (items: List Text) (keys: List Nat) (before: shop.Sound)
    (done: Sql.Add.AllowsAll (items.map (newLine order)) shop (Ok (keys, after))):
    after.Sound :=
  linesKeep.addEach before done

theorem inserted ∀ (shop after: Shop) (driver: Driver) (before: shop.Sound)
    (done: (Drivers.table.insert driver).apply shop = Ok after):
    after.Sound :=
  driversKeep.insert driver before done

theorem changed ∀ (shop after: Shop) (order: Order) (before: shop.Sound)
    (done: (Orders.table.change order).apply shop = Ok after):
    after.Sound :=
  ordersKeep.change order before done

def given (order driver: Nat): Sql.Write Shop := Orders.table.set [Sql.to .driver (Some driver)] .id (Sql.is order)

theorem givenSound ∀ (shop after: Shop) (order driver: Nat) (before: shop.Sound)
    (done: (given order driver).apply shop = Ok after):
    after.Sound :=
  ordersKeep.set _ .id (Sql.is order) before done

--| An order with its lines, two writes in one.
theorem dropped ∀ (shop after: Shop) (id: Nat) (before: shop.Sound)
    (done: (Lines.table.delete .order (Sql.is id) |> .then (Orders.table.delete .id (Sql.is id))).apply shop
      = Ok after):
    after.Sound :=
  let (_, first, second) :=
    Sql.Write.thenSaved (Lines.table.delete .order (Sql.is id)) (Orders.table.delete .id (Sql.is id)) shop after done
  ordersKeep.delete .id (Sql.is id) (linesKeep.delete .order (Sql.is id) before first) second

theorem existingChanged ∀ (shop after: Shop) (order: Order) (before: shop.Sound)
    (done: (Orders.table.changeExisting order).apply shop = Ok after):
    after.Sound :=
  ordersKeep.changeExisting order before done

theorem existingSet ∀ (shop after: Shop) (id: Nat) (name: Text) (before: shop.Sound)
    (done: (Orders.table.setExisting [Sql.to .customer name] .id (Sql.is id)).apply shop = Ok after):
    after.Sound :=
  ordersKeep.setExisting [Sql.to .customer name] .id (Sql.is id) before done

theorem existingDeleted ∀ (shop after: Shop) (id: Nat) (before: shop.Sound)
    (done: (Orders.table.deleteExisting .id (Sql.is id)).apply shop = Ok after):
    after.Sound :=
  ordersKeep.deleteExisting .id (Sql.is id) before done

theorem itsOrder ∀ (shop: Shop) (line: Line) (sound: shop.Sound)
    (there: line ∈ shop.lines):
    ∃ (order ∈ shop.orders) => order.id = line.order :=
  Lines.table.pointsAt Shop.orderOf .order .id sound.right.right.linked there

theorem itsDriver ∀ (shop: Shop) (order: Order) (number: Nat) (sound: shop.Sound)
    (there: order ∈ shop.orders)
    (has: order.driver = Some number):
    ∃ (driver ∈ shop.drivers) => driver.id = number :=
  Orders.table.pointsAtSome Shop.driverOf .driver .id sound.right.left.linked there has

theorem notOfNothing ∀ (shop: Shop) (line: Line) (sound: shop.Sound) (there: line ∈ shop.lines): line.count ≠ 0 :=
  let holds: (line.count ≠ 0: Bool) = True := Lines.table.rowKeeps "some" sound.right.right.checked there
  holds.read

theorem oneOrder ∀ (shop: Shop) (a b: Order) (sound: shop.Sound)
    (inA: a ∈ shop.orders)
    (inB: b ∈ shop.orders)
    (same: a.id = b.id):
    a = b :=
  Orders.table.sameRow .id sound.right.left.keyed inA inB same byComputing byComputing
