--| The program beside the service that tells the supplier of shortages.
namespace Warehouse.Worker

import Std (
  Bool,
  Clock,
  Duration,
  Entropy,
  Env,
  Fail,
  IO,
  Instant,
  Json,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Result,
  Sql,
  Text,
  Throw
)
import Std.Http (Client, Origin, Path, Problem, Response, Status)
import Std.Http.Method (Post)
import Std.Http.Problem (Refused)
import Warehouse.House (..)
import Warehouse.House (Tables)
import Warehouse.Schema (Schema)
import Warehouse.Service (noted)

@[json]
type NewOrder = {
  @[json.digits] product: Nat,
  @[json.digits] pieces: Nat,
  reference: Text
}

--| The supplier's answer. We need nothing of it but that it reads as an order.
@[json]
type Ordered = { id: Text, reference: Text }

--| Tells the supplier. However often they are told of a shortage, it is one
--| order: the key is made from the shortage's number.
def orderedFrom (api: Origin) (row: Shortage): {Client} Result Ordered Problem :=
  Client.call Post api
    (Path.from "orders" |> .body NewOrder)
    { product = row.product, pieces = row.pieces, reference = "${row.id}" }
    Ordered
    (within := Duration.ofSeconds 3)
    (headers := [("idempotency-key", "warehouse-shortage-${row.id}")])

--| Begins a shortage, if the product is short and none is open. The order is for
--| twice the lowest amount in all.
def noticed (product: Nat) (now: Instant): {Sql House, Fail} () := Throw.never (() =>
  Sql.transaction (() =>
    match (productById product).first.fetch with
      | None => ()
      | Some kind =>
        let amount := (amountOf product).fetch
        if amount ≥ kind.least.toInt then ()
        else if (openOf product).any.fetch then ()
        else
          match (begin product (kind.least + (kind.least.toInt - amount).toNat) now).save with
            | Ok _ => ()
            | Err clash => Fail.fail "product ${product}: the shortage wasn't saved: ${clash}"))

def written (write: Sql.Write House): {Sql House, Fail} () := match write.save with
  | Ok _ => ()
  | Err clash => Fail.fail "the database refused a write: ${clash}"

--| Writes down what the supplier answered. `Some` is a line for the log.
def heard (id: Nat) (answer: Result Ordered Problem): {Sql House, Fail} Option Text := match answer with
  | Ok _ =>
    written (settle id Told)
    None
  | Err (Refused response _) if response.status == Status.of 422 =>
    written (settle id Standing.Refused)
    Some "shortage ${id}: the supplier doesn't take the order"
  | Err problem => Some "shortage ${id}: ${problem.describe}"

--| How long we go on asking. The supplier must remember our keys for longer.
def patience: Duration := Duration.ofHours 12

--| Tells the supplier of one shortage, if they are still to be told.
@[allow "split-transaction"] -- a call can't be in a transaction, and `settle` looks again whether it still waits
def tell (api: Origin) (id: Nat): {Client, Clock, Sql House, Fail} Option Text :=
  let Some row := (shortageById id).first.fetch else None
  if row.over || row.standing != Waiting then None
  else if (Clock.now ()).since row.since > patience then
    written (settle id Unsure)
    Some "shortage ${id}: given up, look for warehouse-shortage-${id} at the supplier's"
  else heard id (orderedFrom api row)

--| Runs one job, and logs it if it fails: the next is done all the same.
def logged (what: Text) (job: () → {Client, Clock, Sql House, Fail} Option Text): {Client, Clock, Sql House, IO} () :=
  match Fail.toResult job with
    | Ok None => ()
    | Ok (Some line) => IO.printError line
    | Err why => IO.printError "${what}: ${why}"

--| Every short product is noticed, and every shortage told that isn't yet.
@[allow "split-transaction"] -- `noticed` and `tell` look again
def round (api: Origin): {Client, Clock, Sql House, Fail, IO} () :=
  short.fetch.forEach (line =>
    logged "product ${line.product.id}" (() =>
      noticed line.product.id (Clock.now ())
      None))
  untold.fetch.forEach (row => logged "shortage ${row.id}" (() => tell api row.id))

def rounds (api: Origin): {Client, Clock, Sql House, IO, Partial} () :=
  match Fail.toResult (() => round api) with
    | Ok _ => ()
    | Err why => IO.printError "this round: ${why}"
  Clock.pause (Duration.ofSeconds 1)
  rounds api

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let database := Postgres.Settings.fromEnv "WAREHOUSE_DB"
        let api := Origin.fromEnv "SUPPLIER_URL"
        Sql.overPostgres database Schema.current (tables := Tables.all) (notes := noted) (() =>
          Client.overNet (() => rounds api))))))
