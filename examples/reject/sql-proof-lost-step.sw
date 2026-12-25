-- expect-error: E-TYPE-MISMATCH
-- A handler as long as a real one, and three proofs that have come apart from
-- it, each at one `match`: on a test the handler hasn't got, on its second
-- read answered as the first is, and on the add of another row. The error in
-- the arm says what each `match` is on that the goal hasn't got, and what the
-- goal has there. `placedKeeps` is the proof as it should be.
import Std (Fail, List, Nat, Option, Sql, Text, Throw)

@[sql]
type Customer = { id: Nat, name: Text, most: Nat }

@[sql]
type Item = { id: Nat, name: Text }

@[sql]
type Order = { id: Nat, customer: Nat }

@[sql]
type Line = { id: Nat, order: Nat, item: Nat }

type Shop = {
  customers: List Customer,
  items: List Item,
  orders: List Order,
  lines: List Line
}

def Customers.table: Sql.Table Shop Customer := Sql.table .customers (key := .id)
def Items.table: Sql.Table Shop Item := Sql.table .items (key := .id)
def Orders.table: Sql.Table Shop Order := Sql.table .orders (key := .id) |> .withMade .id
def Lines.table: Sql.Table Shop Line := Sql.table .lines (key := .id) |> .withMade .id

def customerById (id: Nat): Sql.Query Shop Customer := Customers.table.all |> .whereIs .id id

def newOrder (customer: Nat): Sql.Add Shop := Orders.table.add (id => { id, customer })
def newLine (order: Nat) (item: Item): Sql.Add Shop := Lines.table.add (id => { id, order, item = item.id })

--| The item of each name, if there is one for every name.
def chosen (items: List Item): (names: List Text) → Option (List Item)
  | [] => Some []
  | [name, ..rest] =>
    match items.find (.name == name) with
      | None => None
      | Some item => (chosen items rest).map (others => [item, ..others])

--| Saves an order with a line for each name, all or none.
def placed (customer: Nat) (names: List Text): {Sql Shop, Fail, Throw Text} Nat := Sql.transaction (() =>
  let Some buyer := (customerById customer).first.fetch else Throw.throw "no such customer"
  let Some items := chosen Items.table.all.fetch names else Throw.throw "no such item"
  match (newOrder buyer.id).save with
    | Err _ => Throw.throw "the order could not be saved"
    | Ok order =>
      items.forEach (item =>
        match (newLine order item).save with
          | Err _ => Throw.throw "a line could not be saved"
          | Ok _ => ())
      order)

--| Whatever an order and its lines are, saving them keeps the rule.
def Kept (rule: Shop → Prop): Prop :=
  ∀ (shop middle after: Shop) (customer order: Nat) (items: List Item) (keys: List Nat) => rule shop
    → (newOrder customer).Allows shop (Ok (order, middle))
    → Sql.Add.AllowsAll (items.map (newLine order)) middle (Ok (keys, after))
    → rule after

theorem placedKeeps ∀ (rule: Shop → Prop)
    (saves: Kept rule)
    (shop: Shop) (way: Sql.Way) (customer: Nat) (names: List Text) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => placed customer names)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match (customerById customer).first.means way shop with
          | None => before
          | Some buyer =>
            match chosen (Items.table.all.reading.means way.asked shop) names with
              | None => before
              | Some items =>
                match ran: (newOrder buyer.id).onModel way.asked.asked shop with
                  | Err _ => before
                  | Ok (order, middle) =>
                    let saved := Sql.Add.onModelSaved (newOrder buyer.id) _ shop middle order ran
                    Sql.Within.forEachAdds
                      (newLine order) _
                      (item now way rest goesOn =>
                        match added: (newLine order item).onModel way now with
                          | Err _ => before
                          | Ok (id, next) => goesOn id next (Sql.Add.onModelSaved _ way now next id added))
                      items
                      middle _
                      (_ => order)
                      (keys after later allowed =>
                        saves shop middle after buyer.id order items keys before saved allowed)

--| It splits on a test of how many lines there are, which the handler hasn't got.
theorem lostTest ∀ (rule: Shop → Prop)
    (saves: Kept rule)
    (shop: Shop) (way: Sql.Way) (customer: Nat) (names: List Text) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => placed customer names)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match (customerById customer).first.means way shop with
          | None => before
          | Some buyer =>
            match few: names.length > buyer.most with
              | True => before
              | False =>
                match chosen (Items.table.all.reading.means way.asked shop) names with
                  | None => before
                  | Some items =>
                    match ran: (newOrder buyer.id).onModel way.asked.asked shop with
                      | Err _ => before
                      | Ok (order, middle) =>
                        let saved := Sql.Add.onModelSaved (newOrder buyer.id) _ shop middle order ran
                        Sql.Within.forEachAdds
                          (newLine order) _
                          (item now way rest goesOn =>
                            match added: (newLine order item).onModel way now with
                              | Err _ => before
                              | Ok (id, next) => goesOn id next (Sql.Add.onModelSaved _ way now next id added))
                          items
                          middle _
                          (_ => order)
                          (keys after later allowed =>
                            saves shop middle after buyer.id order items keys before saved allowed)

--| It has the second read answered `way`, as the first is.
theorem firstAgain ∀ (rule: Shop → Prop)
    (saves: Kept rule)
    (shop: Shop) (way: Sql.Way) (customer: Nat) (names: List Text) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => placed customer names)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match (customerById customer).first.means way shop with
          | None => before
          | Some buyer =>
            match chosen (Items.table.all.reading.means way shop) names with
              | None => before
              | Some items =>
                match ran: (newOrder buyer.id).onModel way.asked.asked shop with
                  | Err _ => before
                  | Ok (order, middle) =>
                    let saved := Sql.Add.onModelSaved (newOrder buyer.id) _ shop middle order ran
                    Sql.Within.forEachAdds
                      (newLine order) _
                      (item now way rest goesOn =>
                        match added: (newLine order item).onModel way now with
                          | Err _ => before
                          | Ok (id, next) => goesOn id next (Sql.Add.onModelSaved _ way now next id added))
                      items
                      middle _
                      (_ => order)
                      (keys after later allowed =>
                        saves shop middle after buyer.id order items keys before saved allowed)

--| It has lines of the customer's number, where the handler saves the order's.
theorem otherRow ∀ (rule: Shop → Prop)
    (saves: Kept rule)
    (shop: Shop) (way: Sql.Way) (customer: Nat) (names: List Text) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => placed customer names)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match (customerById customer).first.means way shop with
          | None => before
          | Some buyer =>
            match chosen (Items.table.all.reading.means way.asked shop) names with
              | None => before
              | Some items =>
                match ran: (newOrder buyer.id).onModel way.asked.asked shop with
                  | Err _ => before
                  | Ok (order, middle) =>
                    let saved := Sql.Add.onModelSaved (newOrder buyer.id) _ shop middle order ran
                    Sql.Within.forEachAdds
                      (newLine order) _
                      (item now way rest goesOn =>
                        match added: (newLine buyer.id item).onModel way now with
                          | Err _ => before
                          | Ok (id, next) => goesOn id next (Sql.Add.onModelSaved _ way now next id added))
                      items
                      middle _
                      (_ => order)
                      (keys after later allowed =>
                        saves shop middle after buyer.id order items keys before saved allowed)
