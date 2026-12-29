-- expect-warning: W-MATCH-UNCONFIRMED
-- A loop of adds to a table of nine columns, one of them of an enum. The
-- `match` on a turn's add is written inside a lambda of `forEachAdded`, so it
-- waits until the law says what the turn is, and its goal is too large to
-- compute whole then. What `goesOn` wants shows the add as it is written, so
-- the `match` must read that too. It was refused (E-TYPE-MISMATCH). So was
-- `ran` for what `goesOn` wants, where only `byComputing` would do.
-- (docs/guide, chapter 15; SW-8551, SW-8622)
import Std (Fail, List, Nat, Result, Spelling, Sql, Text, Throw)

type Rate = | Standard | Reduced | Zero

def Rate.spelling: Spelling Rate :=
  Spelling.of (match
    | Standard => "standard"
    | Reduced => "reduced"
    | Zero => "zero")

instance Rate.stored: Sql.Stored Rate := Rate.spelling.stored

@[sql]
type Order = { id: Nat, customer: Text }

@[sql]
type Line = {
  id: Nat,
  order: Nat,
  position: Nat,
  item: Text,
  count: Nat,
  price: Nat,
  rate: Rate,
  net: Nat,
  vat: Nat
}

type Shop = { orders: List Order, lines: List Line }

def Shop.orderOf: Sql.Link Shop Line Order := Sql.link .lines .order (to := .orders) (key := .id)

def Lines.table: Sql.Table Shop Line :=
  Sql.table .lines (key := .id) |> .withMade .id |> .withUniqueAll (.order, .position) |> .refersBy Shop.orderOf

type Asked = { item: Text, count: Nat, price: Nat, rate: Rate }

def lineOf (order: Nat) (one: Asked) (id: Nat): Line :=
  let net := (2 * (one.count * one.price) + 1000) / (2 * 1000)
  {
    id,
    order,
    position = 1,
    item = one.item,
    count = one.count,
    price = one.price,
    rate = one.rate,
    net,
    vat = (2 * (net * 20) + 100) / (2 * 100)
  }

def newLine (order: Nat) (one: Asked): Sql.Add Shop := Lines.table.add (lineOf order one)

def lineAdded (order: Nat) (one: Asked): {Sql Shop, Fail, Throw Text} () := match (newLine order one).save with
  | Err _ => Throw.throw "a line could not be saved"
  | Ok _ => ()

def linesAdded (order: Nat) (asked: List Asked): {Sql Shop, Fail, Throw Text} Nat :=
  asked.forEach (lineAdded order)
  order

theorem turnKeeps ∀ (rule: Shop → Prop) (closed: Sql.Closed) (start now: Shop) (way: Sql.Way) (order: Nat) (one: Asked)
    (rest: () → {Sql Shop, Fail, Throw Text} Nat) (before: rule start)
    (goesOn: ∀ (key: Nat) (after: Shop) => (newLine order one).onModel way now = Ok (key, after)
      → Sql.Within rule (left _ => rule left) closed start after way.next rest):
    Sql.Within rule (left _ => rule left) closed start now way (() => rest (lineAdded order one)) :=
  match ran: (newLine order one).onModel way now with
    | Err _ => before
    | Ok (key, after) => goesOn key after byComputing

theorem linesKeep ∀ (rule: Shop → Prop) (closed: Sql.Closed) (shop: Shop) (way: Sql.Way) (order: Nat)
    (asked: List Asked) (kept: ∀ (shop: Shop) => rule shop):
    Sql.Within rule (left _ => rule left) closed shop shop way (() => linesAdded order asked) :=
  Lines.table.forEachAdded .id
    (lineOf order) _
    (one now way rest goesOn =>
      match ran: (newLine order one).onModel way now with
        | Err _ => kept shop
        | Ok (key, after) => goesOn key after ran)
    asked
    shop
    way
    (_ => order)
    (_ after _ _ _ => kept after)
