--| The warehouse's service: its handlers, its routes and `main`.
namespace Warehouse.Service

import Std (
  Bool,
  Clock,
  Entropy,
  Env,
  Fail,
  Http,
  IO,
  Instant,
  Int,
  Json,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Result,
  SafeNat,
  Sql,
  Text,
  Throw
)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post, Put)
import Std.Sql.Clash (Taken)
import Warehouse.House (..)
import Warehouse.House (Tables)
import Warehouse.Schema (Schema)

@[json]
type NewProduct = { name: Text, least: SafeNat }

@[json]
type NewLeast = { least: SafeNat }

@[json]
type NewShelf = { name: Text, most: SafeNat }

@[json]
type Receiving = { product: SafeNat, shelf: SafeNat, pieces: SafeNat }

@[json]
type Moving = { product: SafeNat, from: SafeNat, to: SafeNat, pieces: SafeNat }

@[json]
type Sending = {
  order: Text,
  product: SafeNat,
  shelf: SafeNat,
  pieces: SafeNat
}

@[json]
type Held = { @[json.digits] product: Nat, @[json.digits] pieces: Nat }

@[json]
type Line = {
  @[json.digits] product: Nat,
  name: Text,
  @[json.digits] pieces: Int
}

@[json]
type Page = { products: List Line, next: Option Text }

def added: Result Nat Sql.Clash → {Throw ApiError} Response
  | Ok id => Http.created [codec := Json.digits] id
  | Err (Taken _) => Http.refuse Status.conflict "name_taken" "there is one of that name"
  | Err _ => Http.refuse Status.conflict "not_added" "it could not be added"

def productAdded (name: Text) (least: Nat): {Sql House, Fail, Throw ApiError} Response :=
  added (newProduct name least).save
def shelfAdded (name: Text) (most: Nat): {Sql House, Fail, Throw ApiError} Response := added (newShelf name most).save

def notSaved (): {Throw ApiError} a :=
  Http.refuse Status.conflict "not_saved" "there is no such product or shelf, or the amount is too large"

--| Puts pieces on a shelf, if it has room for them.
def put (shelf product pieces: Nat): {Sql House, Fail, Throw ApiError} Response :=
  let Some place := (shelfById shelf).first.fetch
    else Http.refuse Status.notFound "no_such_shelf" "no shelf has that number"
  if (heldOn shelf).fetch + pieces.toInt > place.most.toInt then
    Http.refuse Status.conflict "shelf_full" "the shelf hasn't room for that many"
  match (stockOf shelf product).first.fetch with
    | None =>
      match (newStock shelf product pieces).save with
        | Ok _ => Http.noContent
        | Err _ => notSaved ()
    | Some row =>
      match (recount row.id (row.pieces + pieces)).save with
        | Ok _ => Http.noContent
        | Err _ => notSaved ()

--| Gives up the reservations that have run out, before anything is asked of
--| what is free. The rest of a request goes by the reservations that are there,
--| and not by the clock.
def released (now: Instant): {Sql House, Fail, Throw ApiError} () := match (release now).save with
  | Ok _ => ()
  | Err _ => notSaved ()

--| The row of a product on a shelf, if so many of its pieces are reserved for nobody.
def spare (shelf product pieces: Nat): {Sql House, Fail, Throw ApiError} Stock :=
  match (stockOf shelf product).first.fetch with
    | None => Http.refuse Status.conflict "too_few" "the shelf hasn't that many"
    | Some row =>
      if (reservedOn shelf product).fetch + pieces.toInt > row.pieces.toInt then
        Http.refuse Status.conflict "too_few" "the shelf hasn't that many that are free"
      row

--| Takes an order's pieces off its reservation, if it has one: what is sent for
--| it was reserved for it.
def useUp (order: Text) (shelf product pieces: Nat): {Sql House, Fail, Throw ApiError} () :=
  match (reservationOf order shelf product).first.fetch with
    | None => ()
    | Some mine =>
      match (resize mine.id (mine.pieces - pieces)).save with
        | Ok _ => ()
        | Err _ => notSaved ()

--| Takes pieces that are free off a shelf.
def take (shelf product pieces: Nat): {Sql House, Fail, Throw ApiError} () :=
  let row := spare shelf product pieces
  match (recount row.id (row.pieces - pieces)).save with
    | Ok _ => ()
    | Err _ => notSaved ()

--| Ends the shortage of a product if there is enough of it with these pieces.
--| Goods that come in are one way for a shortage to end; the other is a lower
--| lowest amount (`leastSet`).
def ended (product pieces: Nat): {Sql House, Fail, Throw ApiError} () := match (productById product).first.fetch with
  | None => ()
  | Some kind =>
    if (amountOf product).fetch + pieces.toInt < kind.least.toInt then ()
    else
      match (end product).save with
        | Ok _ => ()
        | Err _ => notSaved ()

def received (product shelf pieces: Nat): {Sql House, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    match (recordReceipt product pieces).save with
      | Ok _ =>
        ended product pieces
        put shelf product pieces
      | Err _ => notSaved ())

--| The move, at the time that the request read.
def movedAt (now: Instant) (product from to pieces: Nat): {Sql House, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    released now
    take from product pieces
    put to product pieces)

def moved (product from to pieces: Nat): {Clock, Sql House, Fail, Throw ApiError} Response :=
  movedAt (Clock.now ()) product from to pieces

def sentAt (now: Instant) (order: Text) (product shelf pieces: Nat): {Sql House, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    released now
    useUp order shelf product pieces
    take shelf product pieces
    match (recordDispatch order product pieces).save with
      | Ok _ => Http.noContent
      | Err _ => notSaved ())

def sent (order: Text) (product shelf pieces: Nat): {Clock, Sql House, Fail, Throw ApiError} Response :=
  sentAt (Clock.now ()) order product shelf pieces

--| Sets pieces that are free aside for an order, for a day.
def reservedFrom (now: Instant) (order: Text) (product shelf pieces: Nat): {Sql House, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    released now
    let _ := spare shelf product pieces
    match (reserve order shelf product pieces now).save with
      | Ok _ => Http.noContent
      | Err (Taken _) => Http.refuse Status.conflict "reserved_already" "the order has a reservation of that there"
      | Err _ => notSaved ())

def reserved (order: Text) (product shelf pieces: Nat): {Clock, Sql House, Fail, Throw ApiError} Response :=
  reservedFrom (Clock.now ()) order product shelf pieces

--| Sets a product's lowest amount. If there is enough of it now, the supplier
--| needn't be told; one that has been told delivers, and that shortage goes on
--| until the goods come.
def leastSet (product least: Nat): {Sql House, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    let Some _ := (productById product).first.fetch
      else Http.refuse Status.notFound "no_such_product" "no product has that number"
    match (setLeast product least).save with
      | Err _ => notSaved ()
      | Ok _ =>
        if (amountOf product).fetch < least.toInt then Http.noContent
        else
          match (withdraw product).save with
            | Ok _ => Http.noContent
            | Err _ => notSaved ())

def Paths.least: Path (Nat, NewLeast) := Path.from "products" |> .hole (Hole.nat "id") |> .at "least" |> .body NewLeast

def Paths.stock: Path (Option Text) := Path.from "stock" |> .query (Hole.text "after")
def Paths.shelf: Path Nat := Path.from "shelves" |> .hole (Hole.nat "id")

def pageSize: Nat := 20

def reported (after: Option Text): {Sql House, Fail, Throw ApiError} Response :=
  let Some rest := report.afterGiven after
    else Http.refuse Status.badRequest "bad_after" "after: not a place in this list"
  let found := (rest.limit (pageSize + 1)).fetch
  let page := found.take pageSize
  let next := match page.last with
    | Some last if found.length > pageSize => Some (Paths.stock.link (Some (report.cursor last)))
    | _ => None
  Http.ok
    ({
      products = page.map (line => { product = line.product.id, name = line.product.name, pieces = line.pieces }),
      next
    }: Page)

def shown (shelf: Nat): {Sql House, Fail} Response :=
  Http.ok ((onShelf shelf).fetch.map (row => ({ product = row.product, pieces = row.pieces }: Held)))

def respond (request: Request): {Clock, Throw ApiError, Fail, Sql House} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "products" |> .body NewProduct) (new => productAdded new.name new.least.toNat),
      Route.on Post (Path.from "shelves" |> .body NewShelf) (new => shelfAdded new.name new.most.toNat),
      Route.on Post (Path.from "receipts" |> .body Receiving) (goods =>
        received goods.product.toNat goods.shelf.toNat goods.pieces.toNat),
      Route.on Post (Path.from "moves" |> .body Moving) (goods =>
        moved goods.product.toNat goods.from.toNat goods.to.toNat goods.pieces.toNat),
      Route.on Post (Path.from "dispatches" |> .body Sending) (goods =>
        sent goods.order goods.product.toNat goods.shelf.toNat goods.pieces.toNat),
      Route.on Post (Path.from "reservations" |> .body Sending) (goods =>
        reserved goods.order goods.product.toNat goods.shelf.toNat goods.pieces.toNat),
      Route.on Put Paths.least ((product, new) => leastSet product new.least.toNat),
      Route.on Get Paths.stock reported,
      Route.on Get Paths.shelf shown
    ]
    request

type Settings = { database: Postgres.Settings, port: Nat }

def Settings.read (): {Env, Fail} Settings :=
  let written := Env.getOr "WAREHOUSE_PORT" "8080"
  {
    database = Postgres.Settings.fromEnv "WAREHOUSE_DB",
    port = (written.toNat.filter (n => n ≤ 65535)).orFail
      "WAREHOUSE_PORT: expected a number up to 65535, got '${written}'"
  }

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

@[allow "split-transaction"] -- every write keeps the limits, whatever was found
def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let settings := Settings.read ()
        Sql.overPostgres settings.database Schema.current (tables := Tables.all) (notes := noted) (() =>
          if overfull.any.fetch then Fail.fail "a shelf holds more than its limit: put that right first"
          Http.serveWith (port := settings.port) (request => respond request))))))
