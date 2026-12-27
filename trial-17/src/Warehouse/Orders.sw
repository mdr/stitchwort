--| What is proved of the shortages: whatever the service and any number of
--| workers do, in any order, a product has one open shortage at most, and so
--| one order at the supplier's.
namespace Warehouse.Orders

import Std (
  Bool,
  Clock,
  Empty,
  Fail,
  Http,
  Instant,
  List,
  Nat,
  Option,
  Result,
  Sql,
  Text,
  Throw,
  Void,
  auto,
  byComputing
)
import Std.Http (ApiError, Client, Origin, Problem, Request, Response, Status)
import Std.Http.Problem (Refused)
import Warehouse.House (..)
import Warehouse.House (Dispatches, Products, Receipts, Reservations, Shelves, Shortages, Stocks)
import Warehouse.Rules (Sound, leastKeeps, everyRequest, everyRequestKeeps, shortagesKeep)
import Warehouse.Service (..)
import Warehouse.Worker (..)

def openCounts (product: Nat) (row: Shortage): Nat := if row.product == product && !row.over then 1 else 0

--| How many shortages of a product aren't over.
def House.open (house: House) (product: Nat): Nat := house.shortages.sumBy (openCounts product)

--| No product has two open shortages.
def Once (house: House): Prop := ∀ (product: Nat) => house.open product ≤ 1

theorem productsKeep: Products.table.Keeps Once := _ _ before _ => before
theorem shelvesKeep: Shelves.table.Keeps Once := _ _ before _ => before
theorem stocksKeep: Stocks.table.Keeps Once := _ _ before _ => before
theorem receiptsKeep: Receipts.table.Keeps Once := _ _ before _ => before
theorem dispatchesKeep: Dispatches.table.Keeps Once := _ _ before _ => before
theorem reservationsKeep: Reservations.table.Keeps Once := _ _ before _ => before

theorem sumBySet ∀ (rows: List Shortage) (chosen: Shortage → Bool) (change: Shortage → Shortage) (product: Nat)
    (less: ∀ (row: Shortage) => openCounts product (change row) ≤ openCounts product row):
    (rows.map (row => if chosen row then change row else row)).sumBy (openCounts product)
      ≤ rows.sumBy (openCounts product) :=
  rewrite List.sumByMap then
    List.sumByLe rows (openCounts product) _ (row =>
      match chosen row with
        | True => less row
        | False => arithmetic)

theorem endKeeps ∀ (product: Nat): (end product).Keeps Once := house after before done each =>
  rewrite (end product).savedIs house after done then
    arithmetic [
      before each,
      sumBySet house.shortages ((Sql.is product).on .product).holds (row => { row | over = True }) each (row => cases)
    ]

theorem settleKeeps ∀ (shortage: Nat) (standing: Standing): (settle shortage standing).Keeps Once :=
  house after before done each =>
    rewrite (settle shortage standing).savedIs house after done then
      arithmetic [
        before each,
        sumBySet house.shortages
          (((Sql.is shortage).on .id).and ((Sql.is Waiting).on .standing)).holds
          (row => { row | standing })
          each
          (row => arithmetic)
      ]

theorem withdrawKeeps ∀ (product: Nat): (withdraw product).Keeps Once := house after before done each =>
  rewrite (withdraw product).savedIs house after done then
    arithmetic [
      before each,
      sumBySet house.shortages
        (((Sql.is product).on .product).and ((Sql.is Waiting).on .standing)).holds
        (row => { row | over = True })
        each
        (row => cases)
    ]

theorem recountKeeps ∀ (row pieces: Nat): (recount row pieces).Keeps Once := _ _ before done =>
  stocksKeep.set before done
theorem releaseKeeps ∀ (now: Instant): (release now).Keeps Once := _ _ before done =>
  reservationsKeep.delete before done
theorem resizeKeeps ∀ (row pieces: Nat): (resize row pieces).Keeps Once := _ _ before done =>
  reservationsKeep.set before done
theorem newStockKeeps ∀ (shelf product pieces: Nat): (newStock shelf product pieces).Keeps Once := _ _ _ before done =>
  stocksKeep.add before done
theorem reserveKeeps ∀ (order: Text) (shelf product pieces: Nat) (made: Instant):
    (reserve order shelf product pieces made).Keeps Once :=
  _ _ _ before done => reservationsKeep.add before done
theorem receiptKeeps ∀ (product pieces: Nat): (recordReceipt product pieces).Keeps Once := _ _ _ before done =>
  receiptsKeep.add before done
theorem dispatchKeeps ∀ (order: Text) (product pieces: Nat): (recordDispatch order product pieces).Keeps Once :=
  _ _ _ before done => dispatchesKeep.add before done
theorem newProductKeeps ∀ (name: Text) (least: Nat): (newProduct name least).Keeps Once := _ _ _ before done =>
  productsKeep.add before done
theorem newShelfKeeps ∀ (name: Text) (most: Nat): (newShelf name most).Keeps Once := _ _ _ before done =>
  shelvesKeep.add before done

theorem putSteps ∀ (shelf product pieces: Nat): Sql.Steps Once (() => put shelf product pieces) := now way _ =>
  match (shelfById shelf).first.means way now with
    | None => .impossible
    | Some place => now way _ =>
      match (heldOn shelf).value now + pieces.toInt > place.most.toInt with
        | True => .impossible
        | False => now way _ =>
          match (stockOf shelf product).first.means way now with
            | None => now way kept =>
              (newStockKeeps shelf product pieces).step kept (saved := _ => byComputing) (refused := _ => .impossible)
            | Some row => now kept =>
              (recountKeeps row.id _).step kept (saved := byComputing) (refused := _ => .impossible)

theorem releasedSteps ∀ (time: Instant): Sql.Steps Once (() => released time) := now kept =>
  (releaseKeeps time).step kept (saved := byComputing) (refused := _ => .impossible)

theorem spareSteps ∀ (shelf product pieces: Nat): Sql.Steps Once (() => spare shelf product pieces) := cases

theorem takeSteps ∀ (shelf product pieces: Nat): Sql.Steps Once (() => take shelf product pieces) :=
  Sql.Steps.bind (spareSteps shelf product pieces) (row now kept =>
    (recountKeeps row.id _).step kept (saved := byComputing) (refused := _ => .impossible))

theorem useUpSteps ∀ (order: Text) (shelf product pieces: Nat):
    Sql.Steps Once (() => useUp order shelf product pieces) :=
  now way _ =>
    match (reservationOf order shelf product).first.means way now with
      | None => byComputing
      | Some mine => now kept => (resizeKeeps mine.id _).step kept (saved := byComputing) (refused := _ => .impossible)

theorem endedSteps ∀ (product pieces: Nat): Sql.Steps Once (() => ended product pieces) := now way _ =>
  match (productById product).first.means way now with
    | None => byComputing
    | Some kind => now way _ =>
      match (amountOf product).value now + pieces.toInt < kind.least.toInt with
        | True => byComputing
        | False => now kept => (endKeeps product).step kept (saved := byComputing) (refused := _ => .impossible)

theorem receivedSteps ∀ (product shelf pieces: Nat): Sql.Steps Once (() => received product shelf pieces) :=
  Sql.Steps.transaction (now way kept =>
    (receiptKeeps product pieces).step kept
      (saved := _ => Sql.Steps.bind (endedSteps product pieces) (_ => putSteps shelf product pieces))
      (refused := _ => .impossible))

theorem movedSteps ∀ (time: Instant) (product from to pieces: Nat):
    Sql.Steps Once (() => movedAt time product from to pieces) :=
  Sql.Steps.transaction
    (Sql.Steps.bind (releasedSteps time) (_ =>
      Sql.Steps.bind (takeSteps from product pieces) (_ => putSteps to product pieces)))

theorem sentSteps ∀ (time: Instant) (order: Text) (product shelf pieces: Nat):
    Sql.Steps Once (() => sentAt time order product shelf pieces) :=
  Sql.Steps.transaction
    (Sql.Steps.bind (releasedSteps time) (_ =>
      Sql.Steps.bind (useUpSteps order shelf product pieces) (_ =>
        Sql.Steps.bind (takeSteps shelf product pieces) (_ now way kept =>
          (dispatchKeeps order product pieces).step kept (saved := _ => byComputing) (refused := _ => .impossible)))))

theorem reservedSteps ∀ (time: Instant) (order: Text) (product shelf pieces: Nat):
    Sql.Steps Once (() => reservedFrom time order product shelf pieces) :=
  Sql.Steps.transaction
    (Sql.Steps.bind (releasedSteps time) (_ =>
      Sql.Steps.bind (spareSteps shelf product pieces) (_ now way kept =>
        (reserveKeeps order shelf product pieces time).step kept
          (saved := _ => byComputing)
          (refused := match
            | Sql.Clash.Taken _ => .impossible
            | _ => .impossible))))

theorem productSteps ∀ (name: Text) (least: Nat): Sql.Steps Once (() => productAdded name least) := now way kept =>
  (newProductKeeps name least).step kept
    (saved := _ => byComputing)
    (refused := match
      | Sql.Clash.Taken _ => .impossible
      | _ => .impossible)

theorem shelfSteps ∀ (name: Text) (most: Nat): Sql.Steps Once (() => shelfAdded name most) := now way kept =>
  (newShelfKeeps name most).step kept
    (saved := _ => byComputing)
    (refused := match
      | Sql.Clash.Taken _ => .impossible
      | _ => .impossible)

theorem setLeastOnce ∀ (product least: Nat): (setLeast product least).Keeps Once := _ _ before done =>
  productsKeep.set before done

theorem everyRequestOnce ∀ (house: House) (way: Sql.Way) (now: Instant) (request: Request)
    (before: Once house):
    Sql.keeps Once house way (Sql.outcomeAt now (() => respond request)) :=
  everyRequest house way now request before {
    leasts = product least =>
      Sql.Steps.keeps
        [rule := Once]
        [service := () => leastSet product least]
        (leastKeeps product least (setLeastOnce product least) (withdrawKeeps product))
        before,
    products = name least =>
      Sql.Steps.keeps [rule := Once] [service := () => productAdded name least] (productSteps name least) before,
    shelves = name most =>
      Sql.Steps.keeps [rule := Once] [service := () => shelfAdded name most] (shelfSteps name most) before,
    receipts = product shelf pieces => (receivedSteps product shelf pieces).keeps before,
    moves = product from to pieces => (movedSteps now product from to pieces).keeps before,
    dispatches = order product shelf pieces => (sentSteps now order product shelf pieces).keeps before,
    reservations = order product shelf pieces => (reservedSteps now order product shelf pieces).keeps before
  }

--| There is less of this product on the shelves than its lowest amount.
def Short (house: House) (product: Nat): Prop :=
  ∃ (kind ∈ house.products) => kind.id = product ∧ house.onHand product < kind.least

--| A shortage that begins is the only open one, as the transaction found none.
theorem beginOnce ∀ (house after: House) (product pieces id: Nat) (since: Instant)
    (before: Once house)
    (_: Short house product)
    (none: (openOf product).any.value house = False) (done: (begin product pieces since).Allows house (Ok (id, after))):
    Once after :=
  each =>
    let sum: after.open each
      = openCounts each { id, product, pieces, since, standing = Waiting, over = False } + house.open each :=
      Shortages.table.addSum (openCounts each) done
    let was := before each
    match same: product == each with
      | False => arithmetic
      | True =>
        let empty: house.open each = 0 := List.sumByZeroIntro _ _ (row there =>
          match mine: row.product == product && !row.over with
            | False => rewrite <- (arithmetic: product = each), mine
            | True =>
              let open: row.over = False := match over: row.over with
                | True => arithmetic
                | False => byComputing
              Void.impossible
                ((openOf product).notAny none there (
                  Sql.isFinds .product row (arithmetic: row.product = product),
                  Sql.isFinds .over row open,
                  ()
                )))
        arithmetic

--| `begins`: what it is to show of a rule that a shortage which begins keeps it.
def KeptByBeginning (rule: House → Prop): Prop :=
  ∀ (house after: House) (product pieces id: Nat) (since: Instant) => rule house
    → Short house product
    → (openOf product).any.value house = False
    → (begin product pieces since).Allows house (Ok (id, after))
    → rule after

def KeptBySettling (rule: House → Prop): Prop :=
  ∀ (shortage: Nat) (standing: Standing) => (settle shortage standing).Keeps rule

theorem noticedKeeps ∀ [rule: House → Prop]
    (begins: KeptByBeginning rule)
    (house: House) (way: Sql.Way) (product: Nat) (now: Instant) (before: rule house):
    Sql.keeps rule house way (Sql.outcome [r := Empty] (() => noticed product now)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (productById product).first.means way house with
      | None => before
      | Some kind =>
        match enough: (amountOf product).value house ≥ kind.least.toInt with
          | True => before
          | False =>
            match none: (openOf product).any.value house with
              | True => before
              | False =>
                let (there, its) := Products.table.all.firstWhereIs .id product way house kind found
                let amount: (amountOf product).value house = (house.onHand product).toInt :=
                  Stocks.table.all.sumWhereIs .product product .pieces house
                let pieces := kind.least + (kind.least.toInt - (amountOf product).value house).toNat
                match ran: (begin product pieces now).onModel way.asked.asked.asked house with
                  | Err _ => before
                  | Ok (id, after) =>
                    begins house after product _ id now before (kind, there, its, arithmetic) none (Sql.Add.onModelSaved _ _ house after id ran)

theorem heardSteps ∀ [rule: House → Prop]
    (settles: KeptBySettling rule)
    (id: Nat) (answer: Result Ordered Problem):
    Sql.WorkerSteps rule (() => heard id answer) :=
  answers made =>
    match answer with
      | Ok _ => now kept => (settles id Told).step kept (saved := byComputing) (refused := _ => .impossible)
      | Err (Refused response _) =>
        match response.status == Status.of 422 with
          | True => now kept =>
            (settles id Standing.Refused).step kept (saved := byComputing) (refused := _ => .impossible)
          | False => byComputing
      | Err _ => byComputing

theorem tellSteps ∀ [rule: House → Prop]
    (settles: KeptBySettling rule)
    (api: Origin) (id: Nat):
    Sql.WorkerSteps rule (() => tell api id) :=
  answers made now way kept =>
    match (shortageById id).first.means way now with
      | None => byComputing
      | Some row =>
        match row.over || row.standing != Waiting with
          | True => byComputing
          | False => time =>
            match time.since row.since > patience with
              | True => now kept => (settles id Unsure).step kept (saved := byComputing) (refused := _ => .impossible)
              | False =>
                Sql.WorkerSteps.call
                  [call := () => orderedFrom api row]
                  [next := heard id]
                  (heardSteps settles id)
                  answers
                  made

theorem beginSound: KeptByBeginning (house => Sound house) := house after product pieces id since before _ _ done =>
  let rows := shortagesKeep.add before.rows done
  rewrite (begin product pieces since).savedIs house id after done at rows then
    rewrite (begin product pieces since).savedIs house id after done then
      {
        balance = before.balance,
        rows,
        roomy = { room = before.roomy.room, shelves = before.roomy.shelves },
        covered = { there = before.covered.there, rows = before.covered.rows }
      }

theorem settleSound: KeptBySettling (house => Sound house) := shortage standing house after before done =>
  let rows := shortagesKeep.setThat before.rows done
  rewrite (settle shortage standing).savedIs house after done at rows then
    rewrite (settle shortage standing).savedIs house after done then
      {
        balance = before.balance,
        rows,
        roomy = { room = before.roomy.room, shelves = before.roomy.shelves },
        covered = { there = before.covered.there, rows = before.covered.rows }
      }

--| Something that is done to the warehouse: the service answers a request, or
--| a worker does one of its two jobs.
type Doing =
  | Serving (now: Instant) (request: Request)
  | Noticing (now: Instant) (product: Nat)
  | Telling (now: Instant) (answers: Client.Answers) (shortage: Nat)

def play (api: Origin) (what: Doing) (): {Sql House} () := match what with
  | Serving now request =>
    let _ := Sql.outcomeAt now (() => respond request) ()
    ()
  | Noticing now product =>
    let _ := Sql.outcome [r := Empty] (() => noticed product now) ()
    ()
  | Telling now answers shortage =>
    let _ := Sql.workerOutcome now answers (() => tell api shortage) ()
    ()

--| Any rule that every request keeps, and the worker's two writes, is kept
--| however many of these there are and however their pieces fall.
theorem wholeKeeps ∀ [rule: House → Prop]
    (requests: ∀ (house: House) (way: Sql.Way) (now: Instant) (request: Request) => rule house
      → Sql.keeps rule house way (Sql.outcomeAt now (() => respond request)))
    (begins: KeptByBeginning rule)
    (settles: KeptBySettling rule)
    (api: Origin) (house: House) (turns: List (Sql.Turn Doing)) (before: rule house):
    rule (Sql.mixed (play api) house turns).now :=
  Sql.everyMixtureKeeps rule
    (play api)
    house
    turns
    (what way house kept =>
      match what with
        | Serving now request => Sql.keepsMap (_ => ()) (requests house way now request kept)
        | Noticing now product => Sql.keepsMap (_ => ()) (noticedKeeps begins house way product now kept)
        | Telling now answers shortage => Sql.keepsMap (_ => ()) ((tellSteps settles api shortage).keeps kept))
    before

--| (a) to (d) hold with the workers beside the service.
theorem wholeSound ∀ (api: Origin) (house: House) (turns: List (Sql.Turn Doing))
    (before: Sound house):
    Sound (Sql.mixed (play api) house turns).now :=
  wholeKeeps [rule := house => Sound house] everyRequestKeeps beginSound settleSound api house turns before

--| (e) No product ever has two open shortages, and so two orders for one.
theorem wholeOnce ∀ (api: Origin) (house: House) (turns: List (Sql.Turn Doing))
    (before: Once house):
    Once (Sql.mixed (play api) house turns).now :=
  wholeKeeps everyRequestOnce beginOnce settleKeeps api house turns before
