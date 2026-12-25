-- A handler that adds an order and a line for each thing asked for, in one
-- transaction, and two rules about both tables: every line belongs to an
-- order, and the new order has the lines asked for and no other. The loop is
-- one law, `Sql.Within.forEachAdds`, and what the adds did to the table is
-- another, `Sql.Table.addEachSaved`. sql-keeps-numbers.sw does it an add at a
-- time.
import Std (DecEq, Eq, Fail, List, Nat, Result, Sql, Text, Throw, Void)
import Std.Sql.Way (Kept, Reversed)

@[sql]
type Order = { id: Nat, customer: Text }

@[sql]
type Line = { id: Nat, order: Nat, item: Text, count: Nat }

type Shop = { orders: List Order, lines: List Line }

def Shop.orderOf: Sql.Link Shop Line Order := Sql.link .lines .order (to := .orders) (key := .id)

def Orders.table: Sql.Table Shop Order := Sql.table .orders (key := .id) |> .withMade .id

def Lines.table: Sql.Table Shop Line := Sql.table .lines (key := .id) |> .withMade .id |> .refersBy Shop.orderOf

--| A line of a request.
type Asked = { item: Text, count: Nat }

def newOrder (customer: Text): Sql.Add Shop := Orders.table.add (id => { id, customer })

--| The row for a thing asked for, once the order and the line have numbers.
def lineOf (order: Nat) (asked: Asked) (id: Nat): Line := { id, order, item = asked.item, count = asked.count }

def newLine (order: Nat) (asked: Asked): Sql.Add Shop := Lines.table.add (lineOf order asked)

--| Saves the order and its lines, all or none, and answers its number.
def placed (customer: Text) (asked: List Asked): {Sql Shop, Fail, Throw Text} Nat := Sql.transaction (() =>
  match (newOrder customer).save with
    | Err _ => Throw.throw "the order could not be saved"
    | Ok order =>
      asked.forEach (one =>
        match (newLine order one).save with
          | Err _ => Throw.throw "a line could not be saved"
          | Ok _ => ())
      order)

--| Every line belongs to an order.
def Shop.Linked (shop: Shop): Prop := ∀ (line ∈ shop.lines) => ∃ (order ∈ shop.orders) => order.id = line.order

def Line.asked (line: Line): Asked := { item = line.item, count = line.count }

--| What an order's lines ask for, the last first.
def Shop.askedOf (shop: Shop) (order: Nat): List Asked := (shop.lines.filter (.order == order)).map .asked

--| If the handler answered a number, that order's lines are those asked for.
def Placed (asked: List Asked) (shop: Shop): (came: Result (Result Nat Text) Text) → Prop
  | Ok (Ok order) => shop.askedOf order = asked.reverse
  | _ => Unit

--| New lines of an order are in front of what it had.
theorem askedAfter ∀ (order: Nat) (asked: List Asked) (keys: List Nat) (lines: List Line)
    (many: keys.length = asked.length):
    (((asked.zipWith keys (lineOf order)).reverseOnto lines).filter (.order == order)).map .asked
      = asked.reverseOnto ((lines.filter (.order == order)).map .asked) :=
  match asked, keys with
    | [], _ => byComputing
    | [one, ..rest], [id, ..later] =>
      rewrite askedAfter order rest later [lineOf order one id, ..lines] (Nat.succInjective many), DecEq.refl order

--| An order that has just been given its number has no lines: every line
--| belongs to an order there was before, and none of those has the number.
theorem noneYet ∀ (shop middle: Shop) (customer: Text) (order: Nat)
    (before: shop.Linked) (saved: (newOrder customer).Allows shop (Ok (order, middle))):
    shop.askedOf order = [] :=
  let none: shop.lines.filter (.order == order) = [] := List.filterNone _ _ (line member =>
    match same: line.order == order with
      | False => byComputing
      | True =>
        let (its, there, isIts) := before line member
        let isNew := (Orders.table.makes .id).insertNew (id => { id, customer }) shop middle order saved its there
        Void.impossible (isNew (Eq.trans isIts (DecEq.sound same))))
  rewrite none

--| What it says that all of an order's lines were saved.
theorem linesSaved ∀ (middle after: Shop) (order: Nat) (asked: List Asked) (keys: List Nat)
    (allowed: Sql.Add.AllowsAll (asked.map (newLine order)) middle (Ok (keys, after))):
    Sql.Table.AddedEach Shop Line Asked Lines.table (Sql.column .id) (lineOf order) asked middle after keys :=
  Lines.table.addEachSaved
    (Sql.column .id)
    (lineOf order)
    byComputing
    (line id => byComputing)
    (shop old new => byComputing)
    (shop => byComputing)
    asked
    middle
    after
    keys
    allowed

--| Every line still belongs to an order: an old line to the one it had, and
--| a new line to the new order.
theorem placedLinked ∀ (shop middle after: Shop) (customer: Text) (order: Nat) (asked: List Asked) (keys: List Nat)
    (before: shop.Linked) (saved: (newOrder customer).Allows shop (Ok (order, middle)))
    (allowed: Sql.Add.AllowsAll (asked.map (newLine order)) middle (Ok (keys, after))):
    after.Linked :=
  rewrite (linesSaved middle after order asked keys allowed).left,
      (newOrder customer).savedIs shop order middle saved then
    Sql.Table.addedEvery
      (line => ∃ (its ∈ [{ id = order, customer }, ..shop.orders]) => its.id = line.order)
      (lineOf order)
      asked
      keys
      shop.lines
      (line member =>
        let (its, there, isIts) := before line member
        (its, Inr there, isIts))
      (one member id => (_, Inl byComputing, byComputing))

--| The new order has the lines asked for, and no other.
theorem placedLines ∀ (shop middle after: Shop) (customer: Text) (order: Nat) (asked: List Asked) (keys: List Nat)
    (before: shop.Linked) (saved: (newOrder customer).Allows shop (Ok (order, middle)))
    (allowed: Sql.Add.AllowsAll (asked.map (newLine order)) middle (Ok (keys, after))):
    after.askedOf order = asked.reverse :=
  let added := linesSaved middle after order asked keys allowed
  rewrite added.left,
      (newOrder customer).savedIs shop order middle saved,
      askedAfter order asked keys shop.lines added.many,
      noneYet shop middle customer order before saved

--| Placing an order keeps the rule and the promise, whatever is asked for
--| and with other requests using the database too.
theorem placedKeeps ∀ (shop: Shop) (way: Sql.Way) (customer: Text) (asked: List Asked) (before: shop.Linked):
    Sql.keepsAnswering Shop.Linked (Placed asked) shop way (Sql.outcome (() => placed customer asked)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match ran: (newOrder customer).onModel way shop with
          | Err _ => (before, Trivial)
          | Ok (order, middle) =>
            let saved := Sql.Add.onModelSaved (newOrder customer) way shop middle order ran
            Sql.Within.forEachAdds
              (newLine order) _
              (one now way rest goesOn =>
                match added: (newLine order one).onModel way now with
                  | Err _ => (before, Trivial)
                  | Ok (id, next) => goesOn id next (Sql.Add.onModelSaved _ way now next id added))
              asked
              middle
              way.next
              (_ => order)
              (keys after later allowed =>
                (
                  placedLinked shop middle after customer order asked keys before saved allowed,
                  placedLines shop middle after customer order asked keys before saved allowed
                ))

--| Adds lines to an order there is already, all or none, and answers their
--| numbers.
def added (order: Nat) (asked: List Asked): {Sql Shop, Fail, Throw Text} List Nat :=
  Sql.transaction (() => asked.map (newLine order) |> .map (.saveOr (_ => "a line could not be saved")))

--| No line is of nothing.
def Shop.Filled (shop: Shop): Prop := ∀ (line ∈ shop.lines) => line.count ≠ 0

--| The same for a handler that is a list of adds and no more: it is one
--| piece, by what the model answers them.
theorem addedKeeps ∀ (shop: Shop) (way: Sql.Way) (order: Nat) (asked: List Asked) (before: shop.Filled)
    (some: ∀ (one ∈ asked) => one.count ≠ 0):
    Sql.keeps Shop.Filled shop way (Sql.outcome (() => added order asked)) :=
  rewrite Sql.Add.savedEach (asked.map (newLine order)) (_ => "a line could not be saved") way shop then
    match ran: Sql.Add.allOnModel (asked.map (newLine order)) way shop with
      | Err _ => before
      | Ok (keys, after) =>
        let done := linesSaved shop after order asked keys (Sql.Add.allOnModelSaved _ way shop after keys ran)
        rewrite done.left then
          Sql.Table.addedEvery (line => line.count ≠ 0) (lineOf order) asked keys shop.lines before (one member id =>
            some one member)

def shop: Shop := { orders = [{ id = 4, customer = "Ada" }], lines = [{ id = 7, order = 4, item = "tea", count = 1 }] }

--| More than a database's number can hold.
def tooMany: Nat := 9223372036854775808

def asking (counts: List Nat): List Asked := counts.map (count => { item = "cup", count })

test "an order is placed with its lines, the numbers being the database's" :=
  let way: Sql.Way := { reversed = False, numbers = [9, 20, 30] }
  let (after, came) := Sql.onModel shop way (Sql.outcome (() => placed "Bo" (asking [2, 3])))
  came == Ok (Ok 9) ∧ after.lines.map (line => (line.id, line.order, line.count)) == [(30, 9, 3), (20, 9, 2), (7, 4, 1)]

test "a line that is refused takes the order and the earlier lines with it" :=
  Sql.onModel shop Kept (Sql.outcome (() => placed "Bo" (asking [2, tooMany, 3])))
    == (shop, Ok (Err "a line could not be saved"))
    ∧ Sql.onModel shop Reversed (Sql.outcome (() => added 4 (asking [2, tooMany])))
      == (shop, Ok (Err "a line could not be saved"))
    ∧ (Sql.onModel shop Kept (Sql.outcome (() => added 4 (asking [2, 3])))).snd == Ok (Ok [8, 16])
