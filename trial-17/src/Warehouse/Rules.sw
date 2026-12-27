--| What is proved of the service, about every request in any order.
--|
--| A shelf's amount is a `Nat`, which can't be less than nothing; but taking 5
--| from 3 would leave 0, and two pieces out of nowhere. So the rule is that the
--| books balance: what is on the shelves and what was sent is what came in.
namespace Warehouse.Rules

import Std (
  Bool,
  Clock,
  Duration,
  Fail,
  Http,
  Instant,
  List,
  Nat,
  Option,
  Result,
  SafeNat,
  Sql,
  Text,
  Throw,
  Void,
  auto,
  byComputing,
  byDecision
)
import Std.Http (ApiError, Request, Response, Route)
import Warehouse.House (..)
import Warehouse.House (Dispatches, Products, Receipts, Reservations, Shelves, Shortages, Stocks)
import Warehouse.Service (..)

def stockCounts (product: Nat) (row: Stock): Nat := if row.product == product then row.pieces else 0
def receiptCounts (product: Nat) (row: Receipt): Nat := if row.product == product then row.pieces else 0
def dispatchCounts (product: Nat) (row: Dispatch): Nat := if row.product == product then row.pieces else 0

--| How much of a product there is on all shelves, came in, and went out.
def House.onHand (house: House) (product: Nat): Nat := house.stock.sumBy (stockCounts product)
def House.cameIn (house: House) (product: Nat): Nat := house.receipts.sumBy (receiptCounts product)
def House.wentOut (house: House) (product: Nat): Nat := house.dispatches.sumBy (dispatchCounts product)

def shelfCounts (shelf: Nat) (row: Stock): Nat := if row.shelf == shelf then row.pieces else 0

--| How many pieces a shelf holds, of all products.
def House.holds (house: House) (shelf: Nat): Nat := house.stock.sumBy (shelfCounts shelf)

def pairCounts (shelf product: Nat) (row: Stock): Nat :=
  if row.shelf == shelf && row.product == product then row.pieces else 0
def reservedCounts (shelf product: Nat) (row: Reservation): Nat :=
  if row.shelf == shelf && row.product == product then row.pieces else 0

theorem pairHere ∀ (row: Stock): pairCounts row.shelf row.product row = row.pieces := cases

--| How many pieces of a product are on a shelf, and how many of them are reserved.
def House.lies (house: House) (shelf product: Nat): Nat := house.stock.sumBy (pairCounts shelf product)
def House.reservedAt (house: House) (shelf product: Nat): Nat := house.reservations.sumBy (reservedCounts shelf product)

--| Whatever is reserved on a shelf is there. Every reservation counts until it
--| is given up, so there is no clock in this.
type Covered (house: House): Prop = {
  there: ∀ (shelf product: Nat) => house.reservedAt shelf product ≤ house.lies shelf product,
  rows: Reservations.table.Keyed house
}

--| No shelf holds more than its limit.
type Roomy (house: House): Prop = {
  room: ∀ (shelf ∈ house.shelves) => house.holds shelf.id ≤ shelf.most,
  shelves: Shelves.table.Keyed house
}

--| The books balance for every product, no shelf holds more than its limit,
--| and the stock's table is as declared.
type Sound (house: House): Prop = {
  balance: ∀ (product: Nat) => house.onHand product + house.wentOut product = house.cameIn product,
  rows: Stocks.table.Enforced house,
  roomy: Roomy house,
  covered: Covered house
}

theorem emptySound: Sound
      ({
        products = [],
        shelves = [],
        stock = [],
        receipts = [],
        dispatches = [],
        reservations = [],
        shortages = []
      }: House) :=
  {
    balance = product => byComputing,
    rows = byDecision,
    roomy = { room = shelf none => Void.impossible none, shelves = byComputing },
    covered = { there = shelf product => byComputing, rows = byComputing }
  }

--| Half way through a request: `pieces` of `goods` are in nobody's books yet.
type Owing (goods pieces: Nat) (house: House): Prop = {
  balance: ∀ (product: Nat) => house.onHand product + house.wentOut product + (if goods == product then pieces else 0)
    = house.cameIn product,
  rows: Stocks.table.Enforced house,
  roomy: Roomy house,
  covered: Covered house
}

--| The products and the shortages are as they were.
type Quiet (house after: House): Prop = {
  products: after.products = house.products,
  shortages: after.shortages = house.shortages
}

--| And there is no more of any product than there was.
type NoMore (house after: House): Prop = {
  quiet: Quiet house after,
  amount: ∀ (product: Nat) => after.onHand product ≤ house.onHand product
}

theorem quietThen ∀ (house between after: House)
    (one: Quiet house between)
    (two: Quiet between after):
    Quiet house after :=
  { products = (rewrite two.products then one.products), shortages = (rewrite two.shortages then one.shortages) }

theorem noMoreThen ∀ (house between after: House)
    (one: NoMore house between)
    (two: NoMore between after):
    NoMore house after :=
  {
    quiet = quietThen house between after one.quiet two.quiet,
    amount = product => arithmetic [one.amount product, two.amount product]
  }

--| With the same stock there is as much of everything.
theorem noMoreSame ∀ (house after: House)
    (quiet: Quiet house after)
    (stock: after.stock = house.stock):
    NoMore house after :=
  {
    quiet,
    amount = product =>
      let same: after.onHand product = house.onHand product := rewrite stock
      arithmetic
  }

--| What `main` asks before it serves: with no shelf overfull, and the keys that
--| PostgreSQL keeps, the limits hold of the rows that are there.
theorem roomyAtStart ∀ (house: House) (shelves: Shelves.table.Keyed house)
    (none: overfull.any.value house = False):
    Roomy house :=
  {
    room = shelf member =>
      let load := loads.value house shelf
      let beside: load.held = (house.holds shelf.id).toInt :=
        rewrite Stocks.table.all.totalBeside .shelf (Sql.the .pieces).sumOrZero house .id shelf then
          Stocks.table.all.sumWhereIs .shelf shelf.id .pieces house
      let made: load ∈ loads.query.rows house := (loads.found house load).backward (shelf, member, byComputing)
      match over: house.holds shelf.id ≤ shelf.most with
        | True => byComputing
        | False =>
          Void.impossible
            (overfull.notAny none made (rewrite Sql.passesMoreThan _ 0 load then arithmetic [beside, over], ())),
    shelves
  }

theorem reservationsKeyed: Reservations.table.Keeps Reservations.table.Keyed := _ _ _ _ => auto

theorem stocksKeep: Stocks.table.Keeps Stocks.table.Enforced := _ _ _ _ => auto
theorem shelvesKeep: Shelves.table.Keeps Stocks.table.Enforced := _ _ _ _ => auto
theorem productsKeep: Products.table.Keeps Stocks.table.Enforced := _ _ _ _ => auto
theorem receiptsKeep: Receipts.table.Keeps Stocks.table.Enforced := _ _ _ _ => auto
theorem reservationsKeep: Reservations.table.Keeps Stocks.table.Enforced := _ _ _ _ => auto
theorem dispatchesKeep: Dispatches.table.Keeps Stocks.table.Enforced := _ _ _ _ => auto

--| The row that `stockOf` finds is there, and is the product's and the shelf's.
theorem stockFound ∀ (house: House) (way: Sql.Way) (shelf product: Nat) (row: Stock)
    (found: (stockOf shelf product).first.means way house = Some row):
    row ∈ house.stock ∧ row.product = product ∧ row.shelf = shelf :=
  let (inShelf, isIt) :=
    (Stocks.table.all |> .whereIs .shelf shelf).whereSound
      ((Sql.is product).on .product)
      house
      row
      (Sql.Query.firstFrom (stockOf shelf product) way house row found)
  let (there, onIt) := Stocks.table.all.whereSound ((Sql.is shelf).on .shelf) house row inShelf
  (there, Sql.isSound .product product row isIt, Sql.isSound .shelf shelf row onIt)

theorem recountLeaves ∀ (house after: House) (row pieces: Nat)
    (done: (recount row pieces).apply house = Ok after):
    after.receipts = house.receipts ∧ after.dispatches = house.dispatches ∧ after.reservations = house.reservations :=
  rewrite (recount row pieces).savedIs house after done then (byComputing, byComputing, byComputing)

--| What a new count does to the amount of each product.
theorem recountSum ∀ (house after: House) (row: Stock) (pieces product: Nat) (rows: Stocks.table.Keyed house)
    (there: row ∈ house.stock)
    (done: (recount row.id pieces).apply house = Ok after):
    after.onHand product + (if row.product == product then row.pieces else 0)
      = house.onHand product + (if row.product == product then pieces else 0) :=
  Stocks.table.setSum .id (stockCounts product) rows there byComputing byComputing done

theorem recountQuiet ∀ (house after: House) (row pieces: Nat)
    (done: (recount row pieces).apply house = Ok after):
    Quiet house after :=
  rewrite (recount row pieces).savedIs house after done then { products = byComputing, shortages = byComputing }

--| Fewer pieces in a row are no more of any product.
theorem recountNoMore ∀ (house after: House) (row: Stock) (pieces: Nat) (rows: Stocks.table.Keyed house)
    (there: row ∈ house.stock)
    (less: pieces ≤ row.pieces)
    (done: (recount row.id pieces).apply house = Ok after):
    NoMore house after :=
  {
    quiet = recountQuiet house after row.id pieces done,
    amount = product =>
      let sum := recountSum house after row pieces product rows there done
      match same: row.product == product with
        | True => arithmetic
        | False => arithmetic
  }

theorem keyedSame ∀ (house after: House) (rows: Reservations.table.Keyed house)
    (same: after.reservations = house.reservations):
    Reservations.table.Keyed after :=
  rewrite same then rows

theorem recountHolds ∀ (house after: House) (row: Stock) (pieces shelf: Nat) (rows: Stocks.table.Keyed house)
    (there: row ∈ house.stock)
    (done: (recount row.id pieces).apply house = Ok after):
    after.holds shelf + (if row.shelf == shelf then row.pieces else 0)
      = house.holds shelf + (if row.shelf == shelf then pieces else 0) :=
  Stocks.table.setSum .id (shelfCounts shelf) rows there byComputing byComputing done

theorem recountLies ∀ (house after: House) (row: Stock) (pieces shelf product: Nat) (rows: Stocks.table.Keyed house)
    (there: row ∈ house.stock)
    (done: (recount row.id pieces).apply house = Ok after):
    after.lies shelf product + (if row.shelf == shelf && row.product == product then row.pieces else 0)
      = house.lies shelf product + (if row.shelf == shelf && row.product == product then pieces else 0) :=
  Stocks.table.setSum .id (pairCounts shelf product) rows there byComputing byComputing done

--| A new count keeps the limits if the difference fits on the row's shelf.
theorem recountRoomy ∀ (house after: House) (row: Stock) (pieces: Nat) (rows: Stocks.table.Enforced house)
    (before: Roomy house)
    (there: row ∈ house.stock)
    (fits: ∀ (shelf ∈ house.shelves) => row.shelf = shelf.id → house.holds shelf.id + pieces ≤ shelf.most + row.pieces)
    (done: (recount row.id pieces).apply house = Ok after):
    Roomy after :=
  let shelves: after.shelves = house.shelves := rewrite (recount row.id pieces).savedIs house after done
  {
    room = shelf listed =>
      let member: shelf ∈ house.shelves := rewrite <- shelves then listed
      let sum := recountHolds house after row pieces shelf.id rows.keyed there done
      let was := before.room shelf member
      match same: row.shelf == shelf.id with
        | True => arithmetic [fits shelf member arithmetic]
        | False => arithmetic,
    shelves = rewrite shelves then before.shelves
  }

--| Pieces more would fit on the shelf of this number.
def RoomFor (shelf pieces: Nat) (house: House): Prop :=
  ∀ (each ∈ house.shelves) => shelf = each.id → house.holds each.id + pieces ≤ each.most

--| What the service's test of a shelf's room says.
theorem roomFound ∀ (house: House) (way: Sql.Way) (shelf pieces: Nat) (place: Shelf)
    (before: Roomy house)
    (found: (shelfById shelf).first.means way house = Some place)
    (free: ((heldOn shelf).value house + pieces.toInt > place.most.toInt) = False):
    RoomFor shelf pieces house :=
  each member its =>
    let (there, isIt) := Shelves.table.all.firstWhereIs .id shelf way house place found
    let one: place = each :=
      Shelves.table.sameRow .id before.shelves there member (rewrite isIt then its) byComputing byComputing
    let sum: (heldOn shelf).value house = (house.holds shelf).toInt :=
      Stocks.table.all.sumWhereIs .shelf shelf .pieces house
    rewrite <- its, <- one then arithmetic

theorem takeOwes ∀ (house after: House) (row: Stock) (pieces: Nat)
    (before: Sound house)
    (there: row ∈ house.stock)
    (free: house.reservedAt row.shelf row.product + pieces ≤ row.pieces)
    (done: (recount row.id (row.pieces - pieces)).apply house = Ok after):
    Owing row.product pieces after :=
  let (receipts, dispatches, _) := recountLeaves house after row.id _ done
  {
    balance = product =>
      let sum := recountSum house after row _ product before.rows.keyed there done
      let was := before.balance product
      let out: after.wentOut product = house.wentOut product := rewrite dispatches
      let came: after.cameIn product = house.cameIn product := rewrite receipts
      match same: row.product == product with
        | True => arithmetic
        | False => arithmetic,
    rows = stocksKeep.set before.rows done,
    roomy = recountRoomy house after row _ before.rows before.roomy there
      (shelf member _ => arithmetic [before.roomy.room shelf member])
      done,
    covered = {
      there = shelf product =>
        let lies := recountLies house after row _ shelf product before.rows.keyed there done
        let reservations: after.reservedAt shelf product = house.reservedAt shelf product :=
          rewrite (recount row.id _).savedIs house after done
        let was := before.covered.there shelf product
        match here: row.shelf == shelf && row.product == product with
          | True =>
            let onIt: row.shelf = shelf := arithmetic
            let isIt: row.product = product := arithmetic
            let its: pairCounts shelf product row = row.pieces := rewrite <- onIt, <- isIt then pairHere row
            rewrite onIt, isIt at free then
              arithmetic [List.memLeSumBy (pairCounts shelf product) house.stock row there]
          | False => arithmetic,
      rows = keyedSame house after before.covered.rows (rewrite (recount row.id _).savedIs house after done)
    }
  }

theorem recountPuts ∀ (house after: House) (row: Stock) (pieces: Nat)
    (before: Owing row.product pieces house)
    (there: row ∈ house.stock)
    (free: RoomFor row.shelf pieces house)
    (done: (recount row.id (row.pieces + pieces)).apply house = Ok after):
    Sound after :=
  let (receipts, dispatches, _) := recountLeaves house after row.id _ done
  {
    balance = product =>
      let sum := recountSum house after row _ product before.rows.keyed there done
      let was := before.balance product
      let out: after.wentOut product = house.wentOut product := rewrite dispatches
      let came: after.cameIn product = house.cameIn product := rewrite receipts
      match same: row.product == product with
        | True => arithmetic
        | False => arithmetic,
    rows = stocksKeep.set before.rows done,
    roomy = recountRoomy house after row _ before.rows before.roomy there
      (shelf member its => arithmetic [free shelf member its])
      done,
    covered = {
      there = shelf product =>
        let lies := recountLies house after row _ shelf product before.rows.keyed there done
        let reservations: after.reservedAt shelf product = house.reservedAt shelf product :=
          rewrite (recount row.id _).savedIs house after done
        let was := before.covered.there shelf product
        match here: row.shelf == shelf && row.product == product with
          | True => arithmetic
          | False => arithmetic,
      rows = keyedSame house after before.covered.rows (rewrite (recount row.id _).savedIs house after done)
    }
  }

theorem newStockLeaves ∀ (house after: House)
    (shelf product pieces id: Nat) (done: (newStock shelf product pieces).Allows house (Ok (id, after))):
    after.receipts = house.receipts ∧ after.dispatches = house.dispatches ∧ after.reservations = house.reservations :=
  rewrite (newStock shelf product pieces).savedIs house id after done then (byComputing, byComputing, byComputing)

theorem newStockQuiet ∀ (house after: House)
    (shelf product pieces id: Nat) (done: (newStock shelf product pieces).Allows house (Ok (id, after))):
    Quiet house after :=
  rewrite (newStock shelf product pieces).savedIs house id after done then
    { products = byComputing, shortages = byComputing }

theorem newStockPuts ∀ (house after: House) (on goods pieces id: Nat)
    (before: Owing goods pieces house)
    (free: RoomFor on pieces house) (done: (newStock on goods pieces).Allows house (Ok (id, after))):
    Sound after :=
  let (receipts, dispatches, _) := newStockLeaves house after on goods pieces id done
  let shelves: after.shelves = house.shelves := rewrite (newStock on goods pieces).savedIs house id after done
  {
    balance = product =>
      let sum: after.onHand product = (if goods == product then pieces else 0) + house.onHand product :=
        Stocks.table.addSum (stockCounts product) done
      let was := before.balance product
      let out: after.wentOut product = house.wentOut product := rewrite dispatches
      let came: after.cameIn product = house.cameIn product := rewrite receipts
      arithmetic,
    rows = stocksKeep.add before.rows done,
    roomy = {
      room = each listed =>
        let member: each ∈ house.shelves := rewrite <- shelves then listed
        let sum: after.holds each.id = (if on == each.id then pieces else 0) + house.holds each.id :=
          Stocks.table.addSum (shelfCounts each.id) done
        match same: on == each.id with
          | True => arithmetic [free each member arithmetic]
          | False => arithmetic [before.roomy.room each member],
      shelves = rewrite shelves then before.roomy.shelves
    },
    covered = {
      there = shelf product =>
        let lies: after.lies shelf product
          = pairCounts shelf product { id, shelf = on, product = goods, pieces } + house.lies shelf product :=
          Stocks.table.addSum (pairCounts shelf product) done
        let reservations: after.reservedAt shelf product = house.reservedAt shelf product :=
          rewrite (newStock on goods pieces).savedIs house id after done
        arithmetic [before.covered.there shelf product],
      rows = keyedSame house after before.covered.rows (rewrite (newStock on goods pieces).savedIs house id after done)
    }
  }

theorem roomySame ∀ (house after: House)
    (before: Roomy house)
    (stock: after.stock = house.stock)
    (shelves: after.shelves = house.shelves):
    Roomy after :=
  {
    room = shelf listed =>
      let holds: after.holds shelf.id = house.holds shelf.id := rewrite stock
      rewrite holds then before.room shelf (rewrite <- shelves then listed),
    shelves = rewrite shelves then before.shelves
  }

theorem receiptOwes ∀ (house after: House) (goods pieces id: Nat)
    (before: Sound house) (done: (recordReceipt goods pieces).Allows house (Ok (id, after))):
    Owing goods pieces after :=
  let same: after.stock = house.stock ∧ after.dispatches = house.dispatches :=
    rewrite (recordReceipt goods pieces).savedIs house id after done then (byComputing, byComputing)
  {
    balance = product =>
      let came: after.cameIn product = (if goods == product then pieces else 0) + house.cameIn product :=
        Receipts.table.addSum (receiptCounts product) done
      let was := before.balance product
      let out: after.wentOut product = house.wentOut product := rewrite same.right
      let hand: after.onHand product = house.onHand product := rewrite same.left
      arithmetic,
    rows = receiptsKeep.add before.rows done,
    roomy = roomySame house after before.roomy same.left
      (rewrite (recordReceipt goods pieces).savedIs house id after done),
    covered = {
      there = shelf product =>
        let reservations: after.reservedAt shelf product = house.reservedAt shelf product :=
          rewrite (recordReceipt goods pieces).savedIs house id after done
        let lies: after.lies shelf product = house.lies shelf product := rewrite same.left
        arithmetic [before.covered.there shelf product],
      rows = keyedSame house after before.covered.rows
        (rewrite (recordReceipt goods pieces).savedIs house id after done)
    }
  }

theorem shortagesKeep: Shortages.table.Keeps Stocks.table.Enforced := _ _ _ _ => auto

--| The end of a shortage changes nothing that the books are about.
theorem endOwes ∀ (house after: House) (short goods pieces: Nat)
    (before: Owing goods pieces house)
    (done: (end short).apply house = Ok after):
    Owing goods pieces after :=
  let rows := shortagesKeep.set before.rows done
  rewrite (end short).savedIs house after done at rows then
    rewrite (end short).savedIs house after done then
      {
        balance = before.balance,
        rows,
        roomy = { room = before.roomy.room, shelves = before.roomy.shelves },
        covered = { there = before.covered.there, rows = before.covered.rows }
      }

theorem dispatchSettles ∀ (house after: House) (order: Text) (goods pieces id: Nat)
    (before: Owing goods pieces house) (done: (recordDispatch order goods pieces).Allows house (Ok (id, after))):
    Sound after :=
  let same: after.stock = house.stock ∧ after.receipts = house.receipts :=
    rewrite (recordDispatch order goods pieces).savedIs house id after done then (byComputing, byComputing)
  {
    balance = product =>
      let out: after.wentOut product = (if goods == product then pieces else 0) + house.wentOut product :=
        Dispatches.table.addSum (dispatchCounts product) done
      let was := before.balance product
      let came: after.cameIn product = house.cameIn product := rewrite same.right
      let hand: after.onHand product = house.onHand product := rewrite same.left
      arithmetic,
    rows = dispatchesKeep.add before.rows done,
    roomy = roomySame house after before.roomy same.left
      (rewrite (recordDispatch order goods pieces).savedIs house id after done),
    covered = {
      there = shelf product =>
        let reservations: after.reservedAt shelf product = house.reservedAt shelf product :=
          rewrite (recordDispatch order goods pieces).savedIs house id after done
        let lies: after.lies shelf product = house.lies shelf product := rewrite same.left
        arithmetic [before.covered.there shelf product],
      rows = keyedSame house after before.covered.rows
        (rewrite (recordDispatch order goods pieces).savedIs house id after done)
    }
  }

theorem dispatchNoMore ∀ (house after: House) (order: Text)
    (goods pieces id: Nat) (done: (recordDispatch order goods pieces).Allows house (Ok (id, after))):
    NoMore house after :=
  let is := (recordDispatch order goods pieces).savedIs house id after done
  noMoreSame house after { products = (rewrite is), shortages = (rewrite is) } (rewrite is)

--| What `spare` reads as reserved is the sum that the rule speaks of.
theorem reservedIs ∀ (house: House) (shelf product: Nat):
    (reservedOn shelf product).value house = (house.reservedAt shelf product).toInt :=
  let same: (house.reservations.sumBy (row =>
    if ((Sql.is shelf).on .shelf).holds row then if row.product == product then row.pieces else 0 else 0))
    = house.reservedAt shelf product :=
    List.sumByCong _ _ _ (row => rewrite Sql.isHoldsNat .shelf shelf row then cases)
  rewrite (Reservations.table.all |> .whereIs .shelf shelf).sumWhereIs .product product .pieces house,
      List.sumByFilter house.reservations,
      same

--| Giving up reservations changes nothing else, and leaves those less than a day old.
theorem releaseLeaves ∀ (house after: House) (now: Instant)
    (done: (release now).apply house = Ok after):
    after.receipts = house.receipts
      ∧ after.dispatches = house.dispatches
      ∧ after.stock = house.stock
      ∧ after.shelves = house.shelves
      ∧ after.products = house.products :=
  rewrite (release now).savedIs house after done then (byComputing, byComputing, byComputing, byComputing, byComputing)

theorem releaseNoMore ∀ (house after: House) (now: Instant)
    (done: (release now).apply house = Ok after):
    NoMore house after :=
  let is := (release now).savedIs house after done
  noMoreSame house after { products = (rewrite is), shortages = (rewrite is) } (rewrite is)

theorem reservationsSound ∀ (house after: House)
    (before: Sound house)
    (receipts: after.receipts = house.receipts)
    (dispatches: after.dispatches = house.dispatches)
    (stock: after.stock = house.stock)
    (shelves: after.shelves = house.shelves) (rows: Stocks.table.Enforced after)
    (covered: Covered after):
    Sound after :=
  {
    balance = product =>
      let hand: after.onHand product = house.onHand product := rewrite stock
      let out: after.wentOut product = house.wentOut product := rewrite dispatches
      let came: after.cameIn product = house.cameIn product := rewrite receipts
      arithmetic [before.balance product],
    rows,
    roomy = roomySame house after before.roomy stock shelves,
    covered
  }

theorem releaseSound ∀ (house after: House) (now: Instant)
    (before: Sound house)
    (done: (release now).apply house = Ok after):
    Sound after :=
  let (receipts, dispatches, stock, shelves, _) := releaseLeaves house after now done
  reservationsSound house after before receipts dispatches stock shelves (reservationsKeep.delete before.rows done) {
    there = shelf product =>
      let lies: after.lies shelf product = house.lies shelf product := rewrite stock
      let fewer: after.reservedAt shelf product ≤ house.reservedAt shelf product :=
        Reservations.table.deleteSumLe
          [of := .made]
          [check := Sql.atMost (now.minus (Duration.ofHours 24))]
          (reservedCounts shelf product)
          done
      arithmetic [before.covered.there shelf product],
    rows = reservationsKeyed.delete before.covered.rows done
  }

theorem resizeLeaves ∀ (house after: House) (row pieces: Nat)
    (done: (resize row pieces).apply house = Ok after):
    after.receipts = house.receipts
      ∧ after.dispatches = house.dispatches
      ∧ after.stock = house.stock
      ∧ after.shelves = house.shelves :=
  rewrite (resize row pieces).savedIs house after done then (byComputing, byComputing, byComputing, byComputing)

theorem resizeNoMore ∀ (house after: House) (row pieces: Nat)
    (done: (resize row pieces).apply house = Ok after):
    NoMore house after :=
  let is := (resize row pieces).savedIs house after done
  noMoreSame house after { products = (rewrite is), shortages = (rewrite is) } (rewrite is)

theorem resizeSound ∀ (house after: House) (mine: Reservation) (pieces: Nat)
    (before: Sound house)
    (there: mine ∈ house.reservations)
    (less: pieces ≤ mine.pieces)
    (done: (resize mine.id pieces).apply house = Ok after):
    Sound after :=
  let (receipts, dispatches, stock, shelves) := resizeLeaves house after mine.id pieces done
  reservationsSound house after before receipts dispatches stock shelves (reservationsKeep.set before.rows done) {
    there = shelf product =>
      let sum: after.reservedAt shelf product
        + (if mine.shelf == shelf && mine.product == product then mine.pieces else 0)
        = house.reservedAt shelf product + (if mine.shelf == shelf && mine.product == product then pieces else 0) :=
        Reservations.table.setSum .id
          (reservedCounts shelf product)
          before.covered.rows
          there
          byComputing
          byComputing
          done
      let lies: after.lies shelf product = house.lies shelf product := rewrite stock
      let was := before.covered.there shelf product
      match here: mine.shelf == shelf && mine.product == product with
        | True => arithmetic
        | False => arithmetic,
    rows = Sql.Table.setKeyed done
  }

--| What `spare` found: the row is there, and so many of its pieces are free.
theorem spareFound ∀ (house: House) (way: Sql.Way) (shelf product pieces: Nat) (row: Stock)
    (found: (stockOf shelf product).first.means way house = Some row)
    (free: ((reservedOn shelf product).value house + pieces.toInt > row.pieces.toInt) = False):
    row ∈ house.stock
      ∧ row.product = product
      ∧ row.shelf = shelf
      ∧ house.reservedAt row.shelf row.product + pieces ≤ row.pieces :=
  let (there, isIt, onIt) := stockFound house way shelf product row found
  let sum := reservedIs house shelf product
  (there, isIt, onIt, rewrite isIt, onIt then arithmetic)

theorem reserveSound ∀ (house after: House) (order: Text) (row: Stock) (pieces id: Nat) (made: Instant)
    (before: Sound house)
    (there: row ∈ house.stock)
    (free: house.reservedAt row.shelf row.product + pieces ≤ row.pieces)
    (done: (reserve order row.shelf row.product pieces made).Allows house (Ok (id, after))):
    Sound after :=
  let is := (reserve order row.shelf row.product pieces made).savedIs house id after done
  let stock: after.stock = house.stock := rewrite is
  reservationsSound house after before
    (rewrite is)
    (rewrite is)
    stock
    (rewrite is)
    (reservationsKeep.add before.rows done)
    {
      there = shelf product =>
        let sum: after.reservedAt shelf product
          = (if row.shelf == shelf && row.product == product then pieces else 0) + house.reservedAt shelf product :=
          Reservations.table.addSum (reservedCounts shelf product) done
        let lies: after.lies shelf product = house.lies shelf product := rewrite stock
        let was := before.covered.there shelf product
        match here: row.shelf == shelf && row.product == product with
          | True =>
            let onIt: row.shelf = shelf := arithmetic
            let isIt: row.product = product := arithmetic
            let its: pairCounts shelf product row = row.pieces := rewrite <- onIt, <- isIt then pairHere row
            rewrite onIt, isIt at free then
              arithmetic [List.memLeSumBy (pairCounts shelf product) house.stock row there]
          | False => arithmetic,
      rows = Sql.Table.addKeyed done
    }

theorem reserveNoMore ∀ (house after: House) (order: Text) (shelf product pieces id: Nat)
    (made: Instant) (done: (reserve order shelf product pieces made).Allows house (Ok (id, after))):
    NoMore house after :=
  let is := (reserve order shelf product pieces made).savedIs house id after done
  noMoreSame house after { products = (rewrite is), shortages = (rewrite is) } (rewrite is)

--| The reservation that `reservationOf` finds is there.
theorem reservationFound ∀ (house: House) (way: Sql.Way) (order: Text) (shelf product: Nat) (mine: Reservation)
    (found: (reservationOf order shelf product).first.means way house = Some mine):
    mine ∈ house.reservations ∧ mine.order = order :=
  let among := Sql.Query.firstFrom (reservationOf order shelf product) way house mine found
  let (inShelf, _) := List.memFilter _ _ among
  let (inOrder, _) := List.memFilter _ _ inShelf
  let (there, isIts) := List.memFilter _ _ inOrder
  (there, Sql.isSound .order order mine isIts)

--| Putting owed goods on a shelf settles the books, and touches neither the
--| receipts nor the dispatches. `rule` is any rule that follows from that.
theorem putInside ∀ [rule: House → Prop] (closed: Sql.Closed) (start now: House) (way: Sql.Way)
    (shelf product pieces: Nat) (before: rule start)
    (owing: Owing product pieces now)
    (settled: ∀ (after: House) => Sound after
      → after.receipts = now.receipts
      → after.dispatches = now.dispatches
      → after.reservations = now.reservations
      → Quiet now after
      → rule after):
    Sql.Within rule (left _ => rule left) closed start now way (() => put shelf product pieces) :=
  match place: (shelfById shelf).first.means way now with
    | None => before
    | Some one =>
      match full: (heldOn shelf).value now + pieces.toInt > one.most.toInt with
        | True => before
        | False =>
          let free := roomFound now way shelf pieces one owing.roomy place full
          match found: (stockOf shelf product).first.means way.asked.asked now with
            | None =>
              match ran: (newStock shelf product pieces).onModel way.asked.asked.asked now with
                | Err _ => before
                | Ok (id, after) =>
                  let done := Sql.Add.onModelSaved _ _ now after id ran
                  let (receipts, dispatches, reservations) := newStockLeaves now after shelf product pieces id done
                  settled after
                    (newStockPuts now after shelf product pieces id owing free done)
                    receipts
                    dispatches
                    reservations
                    (newStockQuiet now after shelf product pieces id done)
            | Some row =>
              match done: (recount row.id (row.pieces + pieces)).apply now with
                | Err _ => before
                | Ok after =>
                  let (there, isIt, onIt) := stockFound now way.asked.asked shelf product row found
                  let (receipts, dispatches, reservations) := recountLeaves now after row.id _ done
                  settled after
                    (recountPuts now after row pieces (rewrite isIt then owing) there (rewrite onIt then free) done)
                    receipts
                    dispatches
                    reservations
                    (recountQuiet now after row.id _ done)

theorem receivedKeeps ∀ (house: House) (way: Sql.Way) (product shelf pieces: Nat)
    (before: Sound house):
    Sql.keeps (house => Sound house) house way (Sql.outcome (() => received product shelf pieces)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match ran: (recordReceipt product pieces).onModel way house with
      | Err _ => before
      | Ok (id, after) =>
        let owing := receiptOwes house after product pieces id before (Sql.Add.onModelSaved _ way house after id ran)
        let inside := (now: House) (way: Sql.Way) (owing: Owing product pieces now) =>
          putInside closed house now way shelf product pieces before owing (_ sound _ _ _ _ => sound)
        match (productById product).first.means way.next after with
          | None => inside after way.next.asked owing
          | Some kind =>
            match (amountOf product).value after + pieces.toInt < kind.least.toInt with
              | True => inside after way.next.asked.asked owing
              | False =>
                match done: (end product).apply after with
                  | Err _ => before
                  | Ok ended =>
                    inside ended way.next.asked.asked (endOwes after ended product product pieces owing done)

--| Whether a reservation still runs at this moment.
def Reservation.runs (held: Reservation) (now: Instant): Prop :=
  (now.minus (Duration.ofHours 24)).sinceEpoch < held.made.sinceEpoch

--| `after` still has each reservation that runs and isn't of `order`.
def Stay (now: Instant) (order: Option Text) (house after: House): Prop :=
  ∀ (held ∈ house.reservations) => held.runs now → Some held.order ≠ order → held ∈ after.reservations

theorem releaseStays ∀ (house after: House) (now: Instant) (order: Option Text)
    (done: (release now).apply house = Ok after):
    Stay now order house after :=
  held there runs _ =>
    let late: (now.minus (Duration.ofHours 24)).sinceEpoch < held.made.sinceEpoch := runs
    rewrite (release now).savedIs house after done then
      List.memFilterIntro _ _ there
        (rewrite Sql.atMostHoldsInstant .made (now.minus (Duration.ofHours 24)) held then arithmetic [late])

theorem resizeStays ∀ (house after: House) (mine: Reservation) (pieces: Nat)
    (now: Instant) (rows: Reservations.table.Keyed house)
    (there: mine ∈ house.reservations)
    (done: (resize mine.id pieces).apply house = Ok after):
    Stay now (Some mine.order) house after :=
  held listed _ other =>
    match same: held.id == mine.id with
      | True =>
        let one: held = mine := Reservations.table.sameRow .id rows listed there arithmetic byComputing byComputing
        Void.impossible (other (rewrite one))
      | False =>
        let not: ((Sql.is mine.id).on .id).holds held = False := rewrite Sql.isHoldsNat .id mine.id held then same
        let here := List.memMap house.reservations held listed (row =>
          if ((Sql.is mine.id).on .id).holds row then Sql.Change.all [Sql.to .pieces pieces] row else row)
        rewrite (resize mine.id pieces).savedIs house after done then rewrite not at here then here

--| `take` and what a handler does after it: `goesOn` is that, for any house in
--| which the pieces taken are owed, with nothing recorded and all reservations left.
theorem takeThen ∀ [rule: House → Prop] (closed: Sql.Closed) (start now: House) (way: Sql.Way)
    (shelf product pieces: Nat) (rest: () → {Sql House, Fail, Throw ApiError} Response) (before: rule start)
    (sound: Sound now)
    (goesOn: ∀ (taken: House) => Owing product pieces taken
      → taken.receipts = now.receipts
      → taken.dispatches = now.dispatches
      → taken.reservations = now.reservations
      → NoMore now taken
      → Sql.Within rule (left _ => rule left) closed start taken way.asked.asked rest):
    Sql.Within rule (left _ => rule left) closed start now way (() =>
      take shelf product pieces
      rest ()) :=
  match found: (stockOf shelf product).first.means way now with
    | None => before
    | Some row =>
      match free: (reservedOn shelf product).value now + pieces.toInt > row.pieces.toInt with
        | True => before
        | False =>
          match done: (recount row.id (row.pieces - pieces)).apply now with
            | Err _ => before
            | Ok taken =>
              let (there, isIt, _, spare) := spareFound now way shelf product pieces row found free
              let (receipts, dispatches, reservations) := recountLeaves now taken row.id _ done
              goesOn taken
                (rewrite <- isIt then takeOwes now taken row pieces sound there spare done)
                receipts
                dispatches
                reservations
                (recountNoMore now taken row _ sound.rows.keyed there arithmetic done)

--| A move keeps the books, and records nothing as come in or gone out.
theorem movedSteady ∀ (house: House) (way: Sql.Way) (now: Instant) (product from to pieces: Nat) (rule: House → Prop)
    (before: Sound house)
    (kept: rule house)
    (settled: ∀ (after: House) => Sound after
      → after.receipts = house.receipts
      → after.dispatches = house.dispatches
      → Stay now None house after
      → Quiet house after
      → rule after):
    Sql.keeps rule house way (Sql.outcome (() => movedAt now product from to pieces)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match gone: (release now).apply house with
      | Err _ => kept
      | Ok left =>
        let (receipts, dispatches, _) := releaseLeaves house left now gone
        takeThen closed house left way from product pieces
          (() => put to product pieces)
          kept
          (releaseSound house left now before gone)
          (taken owing came out left1 less =>
            putInside closed house taken way.asked.asked to product pieces kept owing
              (after sound cameToo outToo left2 quiet =>
                settled after sound
                  (rewrite cameToo, came then receipts)
                  (rewrite outToo, out then dispatches)
                  (held there runs other =>
                    rewrite left2, left1 then releaseStays house left now None gone held there runs other)
                  (quietThen house taken after
                    (quietThen house left taken (releaseNoMore house left now gone).quiet less.quiet)
                    quiet)))

--| Sending for an order keeps the books, and every other order's reservations.
theorem sentSteady ∀ (house: House) (way: Sql.Way) (now: Instant) (order: Text)
    (product shelf pieces: Nat) (rule: House → Prop)
    (before: Sound house)
    (kept: rule house)
    (settled: ∀ (after: House) => Sound after → Stay now (Some order) house after → NoMore house after → rule after):
    Sql.keeps rule house way (Sql.outcome (() => sentAt now order product shelf pieces)) :=
  let (closed, same) := Sql.Closed.aroundIs
  let record: () → {Sql House, Fail, Throw ApiError} Response := () =>
    match (recordDispatch order product pieces).save with
      | Ok _ => Http.noContent
      | Err _ => notSaved ()
  let recorded: ∀ (used: House) => Sound used
    → Stay now (Some order) house used
    → NoMore house used
    → Sql.Within rule (left _ => rule left) closed house used way.asked (() =>
      take shelf product pieces
      record ()) :=
    used sound stay less =>
      takeThen closed house used way.asked shelf product pieces record kept sound (taken owing _ _ same taking =>
        match ran: (recordDispatch order product pieces).onModel way.asked.asked.asked taken with
          | Err _ => kept
          | Ok (id, after) =>
            let done := Sql.Add.onModelSaved _ _ taken after id ran
            let left: after.reservations = taken.reservations :=
              rewrite (recordDispatch order product pieces).savedIs taken id after done
            settled after
              (dispatchSettles taken after order product pieces id owing done)
              (held there runs other => rewrite left, same then stay held there runs other)
              (noMoreThen house taken after
                (noMoreThen house used taken less taking)
                (dispatchNoMore taken after order product pieces id done)))
  rewrite same then
    match gone: (release now).apply house with
      | Err _ => kept
      | Ok left =>
        let sound := releaseSound house left now before gone
        let stay := releaseStays house left now (Some order) gone
        let gave := releaseNoMore house left now gone
        match own: (reservationOf order shelf product).first.means way left with
          | None => recorded left sound stay gave
          | Some mine =>
            match done: (resize mine.id (mine.pieces - pieces)).apply left with
              | Err _ => kept
              | Ok used =>
                let (there, isIts) := reservationFound left way order shelf product mine own
                recorded used
                  (resizeSound left used mine (mine.pieces - pieces) sound there arithmetic done)
                  (held listed runs other =>
                    resizeStays left used mine _ now sound.covered.rows there done held
                      (stay held listed runs other)
                      runs
                      (rewrite isIts then other))
                  (noMoreThen house left used gave (resizeNoMore left used mine.id _ done))

--| Reserving takes nobody's reservation away.
theorem reservedSteady ∀ (house: House) (way: Sql.Way) (now: Instant) (order: Text)
    (product shelf pieces: Nat) (rule: House → Prop)
    (before: Sound house)
    (kept: rule house)
    (settled: ∀ (after: House) => Sound after → Stay now None house after → NoMore house after → rule after):
    Sql.keeps rule house way (Sql.outcome (() => reservedFrom now order product shelf pieces)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match gone: (release now).apply house with
      | Err _ => kept
      | Ok left =>
        match found: (stockOf shelf product).first.means way left with
          | None => kept
          | Some row =>
            match free: (reservedOn shelf product).value left + pieces.toInt > row.pieces.toInt with
              | True => kept
              | False =>
                match ran: (reserve order shelf product pieces now).onModel way.asked.asked left with
                  | Err (Sql.Clash.Taken _) => kept
                  | Err _ => kept
                  | Ok (id, after) =>
                    let (there, isIt, onIt, spare) := spareFound left way shelf product pieces row found free
                    let done := Sql.Add.onModelSaved _ _ left after id ran
                    settled after
                      (reserveSound left after order row pieces id now
                        (releaseSound house left now before gone)
                        there
                        spare
                        (rewrite isIt, onIt then done))
                      (held listed runs other =>
                        rewrite (reserve order shelf product pieces now).savedIs left id after done then
                          Inr (releaseStays house left now None gone held listed runs other))
                      (noMoreThen house left after
                        (releaseNoMore house left now gone)
                        (reserveNoMore left after order shelf product pieces id now done))

theorem sentKeeps ∀ (house: House) (way: Sql.Way) (now: Instant) (order: Text) (product shelf pieces: Nat)
    (before: Sound house):
    Sql.keeps (house => Sound house) house way (Sql.outcome (() => sentAt now order product shelf pieces)) :=
  sentSteady house way now order product shelf pieces (house => Sound house) before before (_ sound _ _ => sound)

theorem reservedKeeps ∀ (house: House) (way: Sql.Way) (now: Instant) (order: Text) (product shelf pieces: Nat)
    (before: Sound house):
    Sql.keeps (house => Sound house) house way (Sql.outcome (() => reservedFrom now order product shelf pieces)) :=
  reservedSteady house way now order product shelf pieces (house => Sound house) before before (_ sound _ _ => sound)

--| (d) A reservation less than a day old is untouched by a move, by goods sent
--| for another order and by another reservation. That what it is for is still on
--| the shelf is `Sound`'s `covered`.
theorem movedLeaves ∀ (house: House) (way: Sql.Way) (now: Instant) (product from to pieces: Nat) (held: Reservation)
    (before: Sound house) (runs: held.runs now)
    (there: held ∈ house.reservations):
    Sql.keeps (house => held ∈ house.reservations) house way (Sql.outcome (() => movedAt now product from to pieces)) :=
  movedSteady house way now product from to pieces _ before there (_ _ _ _ stay _ =>
    stay held there runs (Option.someNotNone _))

theorem sentLeaves ∀ (house: House) (way: Sql.Way) (now: Instant) (order: Text)
    (product shelf pieces: Nat) (held: Reservation)
    (before: Sound house) (runs: held.runs now)
    (other: held.order ≠ order)
    (there: held ∈ house.reservations):
    Sql.keeps
      (house => held ∈ house.reservations)
      house
      way
      (Sql.outcome (() => sentAt now order product shelf pieces)) :=
  sentSteady house way now order product shelf pieces _ before there (_ _ stay _ =>
    stay held there runs (same => other (Option.someInjective same)))

theorem reservedLeaves ∀ (house: House) (way: Sql.Way) (now: Instant) (order: Text)
    (product shelf pieces: Nat) (held: Reservation)
    (before: Sound house) (runs: held.runs now)
    (there: held ∈ house.reservations):
    Sql.keeps
      (house => held ∈ house.reservations)
      house
      way
      (Sql.outcome (() => reservedFrom now order product shelf pieces)) :=
  reservedSteady house way now order product shelf pieces _ before there (_ _ stay _ =>
    stay held there runs (Option.someNotNone _))

theorem movedKeeps ∀ (house: House) (way: Sql.Way) (now: Instant) (product from to pieces: Nat)
    (before: Sound house):
    Sql.keeps (house => Sound house) house way (Sql.outcome (() => movedAt now product from to pieces)) :=
  movedSteady house way now product from to pieces (house => Sound house) before before (_ sound _ _ _ _ => sound)

--| (b) Moving goods never changes how much of any product there is in all.
theorem movedKeepsAmount ∀ (house: House) (way: Sql.Way) (now: Instant) (product from to pieces any amount: Nat)
    (before: Sound house)
    (there: house.onHand any = amount):
    Sql.keeps (house => house.onHand any = amount) house way (Sql.outcome (() => movedAt now product from to pieces)) :=
  movedSteady house way now product from to pieces _ before there (after sound came out _ _ =>
    let was := before.balance any
    let now := sound.balance any
    let sameCame: after.cameIn any = house.cameIn any := rewrite came
    let sameOut: after.wentOut any = house.wentOut any := rewrite out
    arithmetic)

theorem productSound ∀ (house after: House) (name: Text) (least id: Nat)
    (before: Sound house) (done: (newProduct name least).Allows house (Ok (id, after))):
    Sound after :=
  let rows := productsKeep.add before.rows done
  rewrite (newProduct name least).savedIs house id after done at rows then
    rewrite (newProduct name least).savedIs house id after done then
      {
        balance = before.balance,
        rows,
        roomy = { room = before.roomy.room, shelves = before.roomy.shelves },
        covered = { there = before.covered.there, rows = before.covered.rows }
      }

theorem productKeeps ∀ (house: House) (way: Sql.Way) (name: Text) (least: Nat)
    (before: Sound house):
    Sql.keeps (house => Sound house) house way (Sql.outcome (() => productAdded name least)) :=
  match ran: (newProduct name least).onModel way house with
    | Err (Sql.Clash.Taken _) => before
    | Err _ => before
    | Ok (id, after) => productSound house after name least id before (Sql.Add.onModelSaved _ way house after id ran)

theorem setLeastSound ∀ (product least: Nat): (setLeast product least).Keeps (house => Sound house) :=
  house after before done =>
    let rows := productsKeep.set before.rows done
    rewrite (setLeast product least).savedIs house after done at rows then
      rewrite (setLeast product least).savedIs house after done then
        {
          balance = before.balance,
          rows,
          roomy = { room = before.roomy.room, shelves = before.roomy.shelves },
          covered = { there = before.covered.there, rows = before.covered.rows }
        }

theorem withdrawSound ∀ (product: Nat): (withdraw product).Keeps (house => Sound house) := house after before done =>
  let rows := shortagesKeep.setThat before.rows done
  rewrite (withdraw product).savedIs house after done at rows then
    rewrite (withdraw product).savedIs house after done then
      {
        balance = before.balance,
        rows,
        roomy = { room = before.roomy.room, shelves = before.roomy.shelves },
        covered = { there = before.covered.there, rows = before.covered.rows }
      }

--| For any rule that both writes keep.
theorem leastKeeps ∀ [rule: House → Prop] (product least: Nat)
    (sets: (setLeast product least).Keeps rule) (withdraws: (withdraw product).Keeps rule):
    Sql.Steps rule (() => leastSet product least) :=
  Sql.Steps.transaction (now way _ =>
    match (productById product).first.means way now with
      | None => .impossible
      | Some _ => now kept =>
        sets.step kept
          (saved := now way _ =>
            match (amountOf product).value now < least.toInt with
              | True => byComputing
              | False => now kept => withdraws.step kept (saved := byComputing) (refused := _ => .impossible))
          (refused := _ => .impossible))

--| A shelf that is added is empty: all the stock is on shelves there were.
theorem shelfSound ∀ (house after: House) (name: Text) (most id: Nat)
    (before: Sound house) (done: (newShelf name most).Allows house (Ok (id, after))):
    Sound after :=
  let rows := shelvesKeep.add before.rows done
  let shelves: Shelves.table.Keyed after := Sql.Table.addKeyed done
  let is := (newShelf name most).savedIs house id after done
  let empty: house.holds id = 0 := match known: house.shelves.any (.id == id) with
    | True => Void.impossible (Bool.falseNotTrue done.left)
    | False => List.sumByZeroIntro _ _ (row there =>
      let (shelf, listed, its) := Stocks.table.pointsAt House.stockShelf .shelf .id before.rows.linked there
      let other := (List.anyReadsFalse _ _).forward known shelf listed
      match same: row.shelf == id with
        | True => Void.impossible (Bool.falseNotTrue (rewrite <- other then arithmetic))
        | False => byComputing)
  rewrite is at rows then
    rewrite is at shelves then
      rewrite is then
        {
          balance = before.balance,
          rows,
          roomy = {
            room = shelf listed =>
              match listed with
                | Inl isNew => rewrite <- isNew then arithmetic [empty]
                | Inr old => before.roomy.room shelf old,
            shelves
          },
          covered = { there = before.covered.there, rows = before.covered.rows }
        }

theorem shelfKeeps ∀ (house: House) (way: Sql.Way) (name: Text) (most: Nat)
    (before: Sound house):
    Sql.keeps (house => Sound house) house way (Sql.outcome (() => shelfAdded name most)) :=
  match ran: (newShelf name most).onModel way house with
    | Err (Sql.Clash.Taken _) => before
    | Err _ => before
    | Ok (id, after) => shelfSound house after name most id before (Sql.Add.onModelSaved _ way house after id ran)

--| That each handler that writes keeps a rule.
type HandlersKeep (rule: House → Prop) (house: House) (way: Sql.Way) (now: Instant): Prop = {
  leasts: ∀ (product least: Nat) => Sql.keeps rule house way (Sql.outcome (() => leastSet product least)),
  products: ∀ (name: Text) (least: Nat) => Sql.keeps rule house way (Sql.outcome (() => productAdded name least)),
  shelves: ∀ (name: Text) (most: Nat) => Sql.keeps rule house way (Sql.outcome (() => shelfAdded name most)),
  receipts: ∀ (product shelf pieces: Nat) => Sql.keeps rule house way
    (Sql.outcome (() => received product shelf pieces)),
  moves: ∀ (product from to pieces: Nat) => Sql.keeps rule house way
    (Sql.outcome (() => movedAt now product from to pieces)),
  dispatches: ∀ (order: Text) (product shelf pieces: Nat) => Sql.keeps rule house way
    (Sql.outcome (() => sentAt now order product shelf pieces)),
  reservations: ∀ (order: Text) (product shelf pieces: Nat) => Sql.keeps rule house way
    (Sql.outcome (() => reservedFrom now order product shelf pieces))
}

--| Whatever is asked of the service, it keeps any rule that its writing handlers keep.
theorem everyRequest ∀ [rule: House → Prop] (house: House) (way: Sql.Way) (now: Instant)
    (request: Request) (before: rule house)
    (keep: HandlersKeep rule house way now):
    Sql.keeps rule house way (Sql.outcomeAt now (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule house way (Sql.outcomeAt now (() => answer ())))
    (error => before)
    (
      Route.handles (new => Sql.keepsWithClock (keep.products new.name new.least.toNat)),
      Route.handles (new => Sql.keepsWithClock (keep.shelves new.name new.most.toNat)),
      Route.handles (goods =>
        Sql.keepsWithClock (keep.receipts goods.product.toNat goods.shelf.toNat goods.pieces.toNat)),
      Route.handles (goods =>
        Sql.keepsWithClock (keep.moves goods.product.toNat goods.from.toNat goods.to.toNat goods.pieces.toNat)),
      Route.handles (goods =>
        Sql.keepsWithClock (keep.dispatches goods.order goods.product.toNat goods.shelf.toNat goods.pieces.toNat)),
      Route.handles (goods =>
        Sql.keepsWithClock (keep.reservations goods.order goods.product.toNat goods.shelf.toNat goods.pieces.toNat)),
      Route.handles ((product, new) => Sql.keepsWithClock (keep.leasts product new.least.toNat)),
      Route.handles (after => (reportedReads after).withClock.keeps before),
      Route.handles (shelf => before),
      ()
    )

theorem reportedReads ∀ (after: Option Text): Sql.OnlyReads (() => reported after) := rule => cases

theorem everyRequestKeeps ∀ (house: House) (way: Sql.Way) (now: Instant) (request: Request)
    (before: Sound house):
    Sql.keeps (house => Sound house) house way (Sql.outcomeAt now (() => respond request)) :=
  everyRequest house way now request before {
    leasts = product least =>
      Sql.Steps.keeps
        [rule := house => Sound house]
        [service := () => leastSet product least]
        (leastKeeps product least (setLeastSound product least) (withdrawSound product))
        before,
    products = name least => productKeeps house way name least before,
    shelves = name most => shelfKeeps house way name most before,
    receipts = product shelf pieces => receivedKeeps house way product shelf pieces before,
    moves = product from to pieces => movedKeeps house way now product from to pieces before,
    dispatches = order product shelf pieces => sentKeeps house way now order product shelf pieces before,
    reservations = order product shelf pieces => reservedKeeps house way now order product shelf pieces before
  }

--| (a) However many requests come, in any order and at once, the books balance:
--| no shelf gave more than it had, and no piece was lost or made.
theorem everyMixtureKeeps ∀ (house: House) (turns: List (Sql.Turn (Instant, Request)))
    (before: Sound house):
    Sound (Sql.mixed ((now, request) => Sql.outcomeAt now (() => respond request)) house turns).now :=
  Sql.everyMixtureKeeps
    (house => Sound house) _
    house
    turns
    ((now, request) way house => everyRequestKeeps house way now request)
    before
