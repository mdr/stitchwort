-- Chapter 14: a constraint on two columns together, and one theorem for every
-- table. Chapter 15: a handler with two reads and a write between them, step by
-- step, in a service where another handler reads the clock.
import Std (Clock, Date, Duration, Fail, Http, Instant, List, Nat, Option, Result, Sql, Throw, byDecision)
import Std.Http (ApiError, Response, Status)
import Std.Sql.Clash (Taken)
import Std.Sql.Kind (InstantKind, IntegerKind)
import Std.Sql.Way (Kept, Reversed)

--| A storeroom, open until `closes`.
@[sql]
type Room = { id: Nat, closes: Instant }

--| How many pieces of an item a room has.
@[sql]
type Stock = { id: Nat, item: Nat, room: Nat, pieces: Nat }

--| Pieces that were brought.
@[sql]
type Delivery = { id: Nat, item: Nat, pieces: Nat }

type Firm = { rooms: List Room, stock: List Stock, deliveries: List Delivery }

def Rooms.table: Sql.Table Firm Room := Sql.table .rooms (key := .id) |> .withMade .id

-- begin unique-all
--| An item is in a room once: `unique (item, room)`.
def Stocks.table: Sql.Table Firm Stock :=
  Sql.table .stock (key := .id) |> .withMade .id |> .withUniqueAll (.item, .room)
-- end unique-all

def Deliveries.table: Sql.Table Firm Delivery := Sql.table .deliveries (key := .id) |> .withMade .id

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "deliveries",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "item", kind = IntegerKind, nullable = False },
        { name = "pieces", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = []
    },
    {
      name = "rooms",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "closes", kind = InstantKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = []
    },
    {
      name = "stock",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "item", kind = IntegerKind, nullable = False },
        { name = "room", kind = IntegerKind, nullable = False },
        { name = "pieces", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [["item", "room"]],
      references = []
    }
  ]
}

def Tables.all: List Sql.Described := [Rooms.table.described, Stocks.table.described, Deliveries.table.described]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision

--| An item in a room is one row, however the two were found.
theorem oneRow ∀ (firm: Firm) (a b: Stock) (keyed: Stocks.table.Keyed firm)
    (inA: a ∈ firm.stock)
    (inB: b ∈ firm.stock)
    (item: a.item = b.item)
    (room: a.room = b.room):
    a = b :=
  Stocks.table.sameRowAll (.item, .room) keyed inA inB item room (Inl byComputing) byComputing

-- begin delivered
def roomById (id: Nat): Sql.Query Firm Room := Rooms.table.all |> .whereIs .id id
def stockOf (item room: Nat): Sql.Query Firm Stock := Stocks.table.all |> .whereIs .item item |> .whereIs .room room

def record (item pieces: Nat): Sql.Add Firm := Deliveries.table.add (id => { id, item, pieces })
def recount (row pieces: Nat): Sql.Write Firm := Stocks.table.set [Sql.to .pieces pieces] .id (Sql.is row)
def newStock (item room pieces: Nat): Sql.Add Firm := Stocks.table.add (id => { id, item, room, pieces })

--| 204 for a write that was saved, and 409 for one that was refused.
def answered: Result a Sql.Clash → {Throw ApiError} Response
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.conflict "not_put" "the pieces could not be put there"

--| Records a delivery, and adds its pieces to what the room has of the item.
def delivered (item room pieces: Nat): {Sql Firm, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    let Some _ := (roomById room).first.fetch else Http.refuse Status.notFound "no_such_room" "no room has that number"
    match (record item pieces).save with
      | Err _ => Http.refuse Status.conflict "not_recorded" "the delivery could not be recorded"
      | Ok _ =>
        match (stockOf item room).first.fetch with
          | None => answered (newStock item room pieces).save
          | Some row => answered (recount row.id (row.pieces + pieces)).save)
-- end delivered

--| Opens a room for the next eight hours.
def opened (): {Clock, Sql Firm, Fail, Throw ApiError} Response :=
  let closes := (Clock.now ()).plus (Duration.ofMinutes 480)
  match (Rooms.table.add (id => { id, closes })).save with
    | Ok _ => Http.noContent
    | Err _ => Http.refuse Status.conflict "not_opened" "the room could not be opened"

def noon: Instant := Instant.at (Date.of 2026 12 25) 12 0 0

def firm: Firm := {
  rooms = [{ id = 1, closes = noon }, { id = 2, closes = noon }],
  stock = [{ id = 1, item = 7, room = 1, pieces = 5 }],
  deliveries = [{ id = 1, item = 7, pieces = 5 }]
}

test "a delivery is added to the row there is, or makes one" := [Kept, Reversed].all (way =>
  let (after, _) := Sql.onModel firm way (() =>
    let _ := Sql.outcome (() => delivered (item := 7) (room := 1) (pieces := 3)) ()
    let _ := Sql.outcome (() => delivered (item := 7) (room := 2) (pieces := 4)) ()
    Sql.outcome (() => delivered (item := 7) (room := 9) (pieces := 4)) ())
  (after.stock.map (row => (row.room, row.pieces))).sort == [(1, 8), (2, 4)] ∧ after.deliveries.length == 3)

test "an item is in a room once, and may be in two rooms" :=
  let adding := (room: Nat) => (newStock (item := 7) (room := room) (pieces := 2)).run 0 firm
  (adding 1).map .fst == Err (Taken "stock") ∧ (adding 2).isOk

-- begin tallied
--| The pieces in the rooms are the pieces that were brought.
type Tallied (firm: Firm): Prop = {
  tally: firm.stock.sumBy .pieces = firm.deliveries.sumBy .pieces,
  rows: Stocks.table.Keyed firm
}
-- end tallied

theorem emptyTallied: Tallied ({ rooms = [], stock = [], deliveries = [] }: Firm) :=
  { tally = byComputing, rows = byComputing }

--| What recording a delivery did: the stock is as it was.
theorem recordIs ∀ (firm noted: Firm) (item pieces id: Nat) (done: (record item pieces).Allows firm (Ok (id, noted))):
    noted.stock = firm.stock ∧ noted.deliveries.sumBy .pieces = pieces + firm.deliveries.sumBy .pieces :=
  ((rewrite (record item pieces).savedIs firm id noted done), Deliveries.table.addSum .pieces done)

--| The delivery is recorded, and its pieces are on the row there was.
theorem recountTallied ∀ (firm noted after: Firm) (way: Sql.Way) (item room pieces id: Nat) (row: Stock)
    (before: Tallied firm) (recorded: (record item pieces).Allows firm (Ok (id, noted)))
    (found: (stockOf item room).first.means way noted = Some row)
    (done: (recount row.id (row.pieces + pieces)).apply noted = Ok after):
    Tallied after :=
  let (stock, brought) := recordIs firm noted item pieces id recorded
  let (inItem, _) :=
    (Stocks.table.all |> .whereIs .item item).whereSound
      ((Sql.is room).on .room)
      noted
      row
      (Sql.Query.firstFrom (stockOf item room) way noted row found)
  let (there, _) := Stocks.table.all.whereSound ((Sql.is item).on .item) noted row inItem
  let rows: Stocks.table.Keyed noted := rewrite stock then before.rows
  let sum := Stocks.table.setSum .id .pieces rows there byComputing byComputing done
  let same: after.deliveries = noted.deliveries :=
    rewrite (recount row.id (row.pieces + pieces)).savedIs noted after done
  {
    tally = rewrite stock at sum then rewrite same then arithmetic [before.tally],
    rows = Sql.Table.setKeyed .id (Sql.is row.id) done
  }

--| The delivery is recorded, and its pieces are a new row.
theorem newStockTallied ∀ (firm noted after: Firm) (item room pieces id key: Nat)
    (before: Tallied firm)
    (recorded: (record item pieces).Allows firm (Ok (id, noted)))
    (done: (newStock item room pieces).Allows noted (Ok (key, after))):
    Tallied after :=
  let (stock, brought) := recordIs firm noted item pieces id recorded
  let sum := Stocks.table.addSum .pieces done
  let same: after.deliveries = noted.deliveries := rewrite (newStock item room pieces).savedIs noted key after done
  { tally = rewrite stock at sum then rewrite same then arithmetic [before.tally], rows = Sql.Table.addKeyed done }

-- begin delivered-keeps
theorem deliveredKeeps ∀ (firm: Firm) (way: Sql.Way) (item room pieces: Nat)
    (before: Tallied firm):
    Sql.keeps (firm => Tallied firm) firm way (Sql.outcome (() => delivered item room pieces)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match (roomById room).first.means way firm with
          | None => before
          | Some _ =>
            match ran: (record item pieces).onModel way.asked firm with
              | Err _ => before
              | Ok (id, noted) =>
                let recorded := Sql.Add.onModelSaved (record item pieces) way.asked firm noted id ran
                match found: (stockOf item room).first.means way.asked.next noted with
                  | None =>
                    match made: (newStock item room pieces).onModel way.asked.next.asked noted with
                      | Err _ => before
                      | Ok (key, after) =>
                        newStockTallied firm noted after item room pieces id key before recorded
                          (Sql.Add.onModelSaved _ _ noted after key made)
                  | Some row =>
                    match saved: (recount row.id (row.pieces + pieces)).apply noted with
                      | Err _ => before
                      | Ok after =>
                        recountTallied firm noted after _ item room pieces id row before recorded found saved
-- end delivered-keeps

-- begin with-clock
theorem openedKeeps ∀ (firm: Firm) (way: Sql.Way) (now: Instant)
    (before: Tallied firm):
    Sql.keeps (firm => Tallied firm) firm way (Sql.outcomeAt now opened) :=
  let closes := now.plus (Duration.ofMinutes 480)
  match ran: (Rooms.table.add (id => { id, closes })).onModel way firm with
    | Err _ => before
    | Ok (id, after) =>
      rewrite (Rooms.table.add (id => { id, closes })).savedIs firm id after
            (Sql.Add.onModelSaved _ _ firm after id ran) then
        { tally = before.tally, rows = before.rows }

type Ask = | Open | Deliver (item: Nat) (room: Nat) (pieces: Nat)

def answer: Ask → {Clock, Sql Firm, Fail, Throw ApiError} Response
  | Open => opened ()
  | Deliver item room pieces => delivered item room pieces

theorem everyAskKeeps ∀ (firm: Firm) (way: Sql.Way) (now: Instant) (ask: Ask)
    (before: Tallied firm):
    Sql.keeps (firm => Tallied firm) firm way (Sql.outcomeAt now (() => answer ask)) :=
  match ask with
    | Open => openedKeeps firm way now before
    | Deliver item room pieces => Sql.keepsWithClock (deliveredKeeps firm way item room pieces before)
-- end with-clock
