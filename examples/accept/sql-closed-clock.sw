-- A handler that reads the clock and then runs a transaction of a few helpers:
-- `rewrite same` finds the transaction once the clock has answered.
import Std (Clock, Duration, Fail, Http, Instant, Int, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Response, Status)

@[sql]
type Shelf = { id: Nat, most: Nat }
@[sql]
type Stock = { id: Nat, shelf: Nat, product: Nat, pieces: Nat }
@[sql]
type Reservation = {
  id: Nat,
  shelf: Nat,
  product: Nat,
  pieces: Nat,
  made: Instant
}
type House = {
  shelves: List Shelf,
  stock: List Stock,
  reservations: List Reservation
}

def House.stockShelf: Sql.Link House Stock Shelf := Sql.link .stock .shelf (to := .shelves) (key := .id)
def Shelves.table: Sql.Table House Shelf := Sql.table .shelves (key := .id) |> .referredToBy House.stockShelf
def Stocks.table: Sql.Table House Stock :=
  Sql.table .stock (key := .id) |> .withMade .id |> .withUniqueAll (.shelf, .product) |> .refersBy House.stockShelf
def Reservations.table: Sql.Table House Reservation := Sql.table .reservations (key := .id) |> .withMade .id

def shelfById (id: Nat): Sql.Query House Shelf := Shelves.table.all |> .whereIs .id id
def stockOf (shelf product: Nat): Sql.Query House Stock :=
  Stocks.table.all |> .whereIs .shelf shelf |> .whereIs .product product
def heldOn (shelf: Nat): Sql.One House Int :=
  Stocks.table.all |> .whereIs .shelf shelf |> .total (Sql.the .pieces).sumOrZero
def reservedOn (shelf product: Nat): Sql.One House Int :=
  Reservations.table.all |> .whereIs .shelf shelf |> .whereIs .product product |> .total (Sql.the .pieces).sumOrZero
def recount (row pieces: Nat): Sql.Write House := Stocks.table.set [Sql.to .pieces pieces] .id (Sql.is row)
def release (now: Instant): Sql.Write House :=
  Reservations.table.delete .made (Sql.atMost (now.minus (Duration.ofHours 24)))

def notSaved (): {Throw ApiError} a := Http.refuse Status.conflict "not_saved" "it could not be saved"

def released (now: Instant): {Sql House, Fail, Throw ApiError} () := match (release now).save with
  | Ok _ => ()
  | Err _ => notSaved ()

@[allow "split-transaction"] -- a part of a transaction
--| Takes pieces off a reservation, if there is one.
def useUp (shelf product pieces: Nat): {Sql House, Fail, Throw ApiError} () :=
  match (Reservations.table.all |> .whereIs .shelf shelf |> .whereIs .product product).first.fetch with
    | None => ()
    | Some mine =>
      match (Reservations.table.set [Sql.to .pieces (mine.pieces - pieces)] .id (Sql.is mine.id)).save with
        | Ok _ => ()
        | Err _ => notSaved ()

@[allow "split-transaction"] -- a part of a transaction
def take (shelf product pieces: Nat): {Sql House, Fail, Throw ApiError} () :=
  match (stockOf shelf product).first.fetch with
    | None => notSaved ()
    | Some row =>
      if (reservedOn shelf product).fetch + pieces.toInt > row.pieces.toInt then notSaved ()
      match (recount row.id (row.pieces - pieces)).save with
        | Ok _ => ()
        | Err _ => notSaved ()

@[allow "split-transaction"] -- a part of a transaction
def put (shelf product pieces: Nat): {Sql House, Fail, Throw ApiError} Response :=
  let Some place := (shelfById shelf).first.fetch else notSaved ()
  if (heldOn shelf).fetch + pieces.toInt > place.most.toInt then notSaved ()
  match (stockOf shelf product).first.fetch with
    | None =>
      match (Stocks.table.add (id => { id, shelf, product, pieces })).save with
        | Ok _ => Http.noContent
        | Err _ => notSaved ()
    | Some row =>
      match (recount row.id (row.pieces + pieces)).save with
        | Ok _ => Http.noContent
        | Err _ => notSaved ()

def swapped (one other from to pieces: Nat): {Clock, Sql House, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transaction (busy := Http.busy) (() =>
    released now
    useUp from one pieces
    take from one pieces
    let _ := put to one pieces
    take to other pieces
    put from other pieces)

@[allow "split-transaction"] -- it is one
--| `swapped` with its transaction opened.
def swappedWith (closed: Sql.Closed) (one other from to pieces: Nat):
    {Clock, Sql House, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transactionWith closed (busy := Http.busy) (() =>
    released now
    useUp from one pieces
    take from one pieces
    let _ := put to one pieces
    take to other pieces
    put from other pieces)

theorem swappedKeeps ∀ (rule: House → Prop) (house: House) (way: Sql.Way) (now: Instant) (one other from to pieces: Nat)
    (kept: ∀ (closed: Sql.Closed) => Sql.keeps rule house way
      (Sql.outcomeAt now (() => swappedWith closed one other from to pieces))):
    Sql.keeps rule house way (Sql.outcomeAt now (() => swapped one other from to pieces)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then kept closed
