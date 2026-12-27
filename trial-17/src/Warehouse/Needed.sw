--| What is proved of the supplier's being told: only of a product that is short.
namespace Warehouse.Needed

import Std (Bool, Clock, Fail, Http, Instant, Int, List, Nat, Option, Sql, Text, Throw, Void, auto, byComputing)
import Std.Http (ApiError, Origin, Request, Response)
import Warehouse.House (..)
import Warehouse.House (Products, Receipts, Shelves, Shortages, Stocks)
import Warehouse.Orders (..)
import Warehouse.Rules (..)
import Warehouse.Service (..)

--| (f) Every shortage that the supplier is still to be told of is one now.
def Needed (house: House): Prop :=
  ∀ (row ∈ house.shortages) => row.over = False → row.standing = Waiting → Short house row.product

--| The new rule needs the old ones: that the books balance says how much there is.
type Sparing (house: House): Prop = { sound: Sound house, needed: Needed house }

theorem amountIs ∀ (house: House) (product: Nat): (amountOf product).value house = (house.onHand product).toInt :=
  Stocks.table.all.sumWhereIs .product product .pieces house

theorem shortStill ∀ (house after: House) (product: Nat) (short: Short house product)
    (products: after.products = house.products)
    (amount: after.onHand product ≤ house.onHand product):
    Short after product :=
  let (kind, there, its, less) := short
  (kind, (rewrite products then there), its, arithmetic)

--| With the same products and shortages, and no more of anything, what was short still is.
theorem neededStill ∀ (house after: House) (before: Needed house) (same: NoMore house after): Needed after :=
  row listed open waits =>
    shortStill house after row.product
      (before row (rewrite <- same.quiet.shortages then listed) open waits)
      same.quiet.products
      (same.amount row.product)

--| A new lowest amount leaves a product short, if it isn't met for that one.
theorem lowestShort ∀ (house after: House) (product least any: Nat) (short: Short house any)
    (unmet: any = product → house.onHand product < least)
    (done: (setLeast product least).apply house = Ok after):
    Short after any :=
  let (kind, there, its, less) := short
  let stock: after.stock = house.stock := rewrite (setLeast product least).savedIs house after done
  let hand: after.onHand any = house.onHand any := rewrite stock
  let moved: (if ((Sql.is product).on .id).holds kind then { kind | least } else kind) ∈ after.products :=
    rewrite (setLeast product least).savedIs house after done then
      List.memMap house.products kind there (row =>
        if ((Sql.is product).on .id).holds row then Sql.Change.all [Sql.to .least least] row else row)
  match same: kind.id == product with
    | True =>
      let is: any = product := arithmetic
      let under := unmet is
      ({ kind | least }, moved, its, (rewrite hand, is then under))
    | False =>
      (kind, moved, its, (rewrite hand then less))

theorem lowestQuiet ∀ (house after: House) (product least: Nat)
    (done: (setLeast product least).apply house = Ok after):
    after.shortages = house.shortages ∧ after.stock = house.stock :=
  rewrite (setLeast product least).savedIs house after done then (byComputing, byComputing)

theorem withdrawNoMore ∀ (house after: House) (product: Nat)
    (done: (withdraw product).apply house = Ok after):
    after.products = house.products ∧ (∀ (any: Nat) => after.onHand any = house.onHand any) :=
  rewrite (withdraw product).savedIs house after done then (byComputing, _ => byComputing)

--| After a withdrawal, a shortage that still waits is another product's, and was there.
theorem withdrawLeft ∀ (house after: House) (product: Nat) (row: Shortage)
    (done: (withdraw product).apply house = Ok after)
    (listed: row ∈ after.shortages)
    (open: row.over = False)
    (waits: row.standing = Waiting):
    row ∈ house.shortages ∧ row.product ≠ product :=
  rewrite (withdraw product).savedIs house after done at listed then
    match List.memMapIf _ _ _ row listed with
      | (old, _, Inl (_, same)) => Void.impossible (Bool.falseNotTrue (rewrite <- open, same))
      | (old, there, Inr (not, same)) =>
        (
          (rewrite same then there),
          its =>
            Void.impossible
              (Bool.falseNotTrue
                (rewrite <- not, Sql.Condition.andHolds, <- same, Sql.isFinds .product row its, Sql.isFinds .standing row
                  waits))
        )

--| Whoever sets a lowest amount: the supplier is told of nothing that there is enough of.
theorem lowestKeeps ∀ (house: House) (way: Sql.Way) (product least: Nat) (before: Sparing house):
    Sql.keeps (house => Sparing house) house way (Sql.outcome (() => leastSet product least)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (productById product).first.means way house with
      | None => before
      | Some kind =>
        match set: (setLeast product least).apply house with
          | Err _ => before
          | Ok changed =>
            let sound := setLeastSound product least house changed before.sound set
            let (shortages, stock) := lowestQuiet house changed product least set
            let hand: changed.onHand product = house.onHand product := rewrite stock
            let amount := amountIs changed product
            match under: (amountOf product).value changed < least.toInt with
              | True =>
                {
                  sound,
                  needed = row listed open waits =>
                    lowestShort house changed product least row.product
                      (before.needed row (rewrite <- shortages then listed) open waits)
                      (_ => arithmetic)
                      set
                }
              | False =>
                match gone: (withdraw product).apply changed with
                  | Err _ => before
                  | Ok after =>
                    let (products, same) := withdrawNoMore changed after product gone
                    {
                      sound = withdrawSound product changed after sound gone,
                      needed = row listed open waits =>
                        let (there, other) := withdrawLeft changed after product row gone listed open waits
                        shortStill changed after row.product
                          (lowestShort house changed product least row.product
                            (before.needed row (rewrite <- shortages then there) open waits)
                            (its => Void.impossible (other its))
                            set)
                          products
                          (arithmetic [same row.product])
                    }

--| Goods are put on a shelf. `mine`: what waits of this product is short with them too.
theorem putNeeded ∀ (now after: House) (product pieces: Nat)
    (before: Needed now)
    (owing: Owing product pieces now)
    (sound: Sound after)
    (came: after.receipts = now.receipts)
    (out: after.dispatches = now.dispatches)
    (quiet: Quiet now after)
    (mine: ∀ (row ∈ now.shortages) => row.over = False → row.standing = Waiting → row.product = product
      → ∃ (kind ∈ now.products) => kind.id = product ∧ now.onHand product + pieces < kind.least):
    Needed after :=
  row listed open waits =>
    let there: row ∈ now.shortages := rewrite <- quiet.shortages then listed
    let sameCame: after.cameIn row.product = now.cameIn row.product := rewrite came
    let sameOut: after.wentOut row.product = now.wentOut row.product := rewrite out
    let was := owing.balance row.product
    let is := sound.balance row.product
    match same: product == row.product with
      | True =>
        let its: row.product = product := arithmetic
        let (kind, known, isIt, less) := mine row there open waits its
        (kind, (rewrite quiet.products then known), (rewrite its then isIt), (rewrite its at was, is, sameCame, sameOut then
          rewrite its then arithmetic))
      | False => shortStill now after row.product (before row there open waits) quiet.products arithmetic

theorem endLeft ∀ (house after: House) (product: Nat) (row: Shortage)
    (done: (end product).apply house = Ok after)
    (listed: row ∈ after.shortages)
    (open: row.over = False):
    row ∈ house.shortages ∧ row.product ≠ product :=
  rewrite (end product).savedIs house after done at listed then
    match List.memMapIf _ _ _ row listed with
      | (old, _, Inl (_, same)) => Void.impossible (Bool.falseNotTrue (rewrite <- open, same))
      | (old, there, Inr (not, same)) =>
        ((rewrite same then there), its =>
          Void.impossible (Bool.falseNotTrue (rewrite <- not, <- same, Sql.isFinds .product row its)))

theorem endSame ∀ (house after: House) (product: Nat)
    (done: (end product).apply house = Ok after):
    after.products = house.products ∧ (∀ (any: Nat) => after.onHand any = house.onHand any) :=
  rewrite (end product).savedIs house after done then (byComputing, _ => byComputing)

theorem receiptNoMore ∀ (house after: House) (goods pieces id: Nat)
    (done: (recordReceipt goods pieces).Allows house (Ok (id, after))):
    NoMore house after :=
  let is := (recordReceipt goods pieces).savedIs house id after done
  noMoreSame house after { products = (rewrite is), shortages = (rewrite is) } (rewrite is)

--| Goods that come in end the shortage that they end, and no other.
theorem receivedNeeded ∀ (house: House) (way: Sql.Way) (product shelf pieces: Nat) (before: Sparing house):
    Sql.keeps (house => Sparing house) house way (Sql.outcome (() => received product shelf pieces)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match ran: (recordReceipt product pieces).onModel way house with
      | Err _ => before
      | Ok (id, noted) =>
        let done := Sql.Add.onModelSaved _ way house noted id ran
        let owing := receiptOwes house noted product pieces id before.sound done
        let needed := neededStill house noted before.needed (receiptNoMore house noted product pieces id done)
        let inside := (now: House) (way: Sql.Way) (owing: Owing product pieces now) (needed: Needed now)
            (mine: ∀ (row ∈ now.shortages) => row.over = False → row.standing = Waiting → row.product = product
              → ∃ (kind ∈ now.products) => kind.id = product ∧ now.onHand product + pieces < kind.least) =>
          putInside [rule := house => Sparing house] closed house now way shelf product pieces before owing
            (after sound came out _ quiet =>
              { sound, needed = putNeeded now after product pieces needed owing sound came out quiet mine })
        match found: (productById product).first.means way.next noted with
          | None =>
            inside noted way.next.asked owing needed (row there open waits its =>
              let (kind, known, isIt, _) := needed row there open waits
              Void.impossible ((productById product).noneFound ((productById product).firstNone way.next noted found) known (
                Sql.isFinds .id kind (rewrite <- its then isIt),
                ()
              )))
          | Some kind =>
            let (known, isIt) := Products.table.all.firstWhereIs .id product way.next noted kind found
            let amount := amountIs noted product
            match under: (amountOf product).value noted + pieces.toInt < kind.least.toInt with
              | True =>
                inside noted way.next.asked.asked owing needed (row _ _ _ _ => (kind, known, isIt, arithmetic))
              | False =>
                match done: (end product).apply noted with
                  | Err _ => before
                  | Ok ended =>
                    let (products, same) := endSame noted ended product done
                    inside ended way.next.asked.asked (endOwes noted ended product product pieces owing done)
                      (row listed open waits =>
                        let (there, _) := endLeft noted ended product row done listed open
                        shortStill noted ended row.product (needed row there open waits)
                          products
                          (arithmetic [same row.product]))
                      (row listed open _ its =>
                        let (_, other) := endLeft noted ended product row done listed open
                        Void.impossible (other its))

theorem productNeeded ∀ (house: House) (way: Sql.Way) (name: Text) (least: Nat) (before: Sparing house):
    Sql.keeps (house => Sparing house) house way (Sql.outcome (() => productAdded name least)) := ?

theorem shelfNeeded ∀ (house: House) (way: Sql.Way) (name: Text) (most: Nat) (before: Sparing house):
    Sql.keeps (house => Sparing house) house way (Sql.outcome (() => shelfAdded name most)) :=
  match ran: (newShelf name most).onModel way house with
    | Err (Sql.Clash.Taken _) => before
    | Err _ => before
    | Ok (id, after) =>
      let done := Sql.Add.onModelSaved _ way house after id ran
      let is := (newShelf name most).savedIs house id after done
      {
        sound = shelfSound house after name most id before.sound done,
        needed = neededStill house after before.needed
          (noMoreSame house after { products = (rewrite is), shortages = (rewrite is) } (rewrite is))
      }

--| (f) for each request: none leaves a shortage waiting that isn't one.
theorem everyRequestNeeded ∀ (house: House) (way: Sql.Way) (now: Instant) (request: Request) (before: Sparing house):
    Sql.keeps (house => Sparing house) house way (Sql.outcomeAt now (() => respond request)) :=
  let still := (after: House) (sound: Sound after) (less: NoMore house after) =>
    ({ sound, needed = neededStill house after before.needed less }: Sparing after)
  everyRequest house way now request before {
    leasts = product least => lowestKeeps house way product least before,
    products = name least => productNeeded house way name least before,
    shelves = name most => shelfNeeded house way name most before,
    receipts = product shelf pieces => receivedNeeded house way product shelf pieces before,
    moves = product from to pieces =>
      movedSteady house way now product from to pieces _ before.sound before (after sound came out _ quiet =>
        still after sound {
          quiet,
          amount = any =>
            let was := before.sound.balance any
            let is := sound.balance any
            let sameCame: after.cameIn any = house.cameIn any := rewrite came
            let sameOut: after.wentOut any = house.wentOut any := rewrite out
            arithmetic
        }),
    dispatches = order product shelf pieces =>
      sentSteady house way now order product shelf pieces _ before.sound before (after sound _ less =>
        still after sound less),
    reservations = order product shelf pieces =>
      reservedSteady house way now order product shelf pieces _ before.sound before (after sound _ less =>
        still after sound less)
  }
