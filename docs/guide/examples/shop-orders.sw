-- Chapter 12: a service that asks another service for a price and saves an order in its database.
import Std (
  Bool,
  Clock,
  Duration,
  Entropy,
  Env,
  Fail,
  Http,
  IO,
  Json,
  List,
  Nat,
  Net,
  Postgres,
  Result,
  SafeNat,
  Sql,
  Text,
  Throw,
  byDecision
)
import Std.Http (ApiError, Client, Origin, Path, Problem, Request, Response, Route, Status)
import Std.Http.Method (Post)
import Std.Http.Problem (BadCall, Misread, NoAnswer, NotSent, Refused)
import Std.Sql.Kind (IntegerKind, TextKind)
import Std.Sql.Way (Kept)

@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { @[json.digits] pence: Nat }

--| An order, with what its delivery costs. The database numbers them.
@[sql]
type Order = { id: Nat, postcode: Text, pence: Nat }

type Shop = { orders: List Order }

def Orders.table: Sql.Table Shop Order := Sql.table .orders (key := .id) |> .withMade .id

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "orders",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "postcode", kind = TextKind, nullable = False },
        { name = "pence", kind = IntegerKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = []
    }
  ]
}

theorem ordersFit: Orders.table.faults Schema.current = [] := byDecision

--| Whether asking the parcel service again later may help, as in shop.sw.
def isOutage (problem: Problem): Bool := match problem with
  | NotSent _ _ => True
  | NoAnswer _ _ => True
  | Refused response _ => 500 ≤ response.status.code ∨ response.status == Status.tooManyRequests
  | Misread misread => misread.status.any (status => 500 ≤ status.code)
  | BadCall _ _ => False

--| A 503 for an outage, and a 500 for a mistake that asking again won't mend.
def failed (problem: Problem): {Throw ApiError, Fail} a :=
  if isOutage problem then
    Throw.throw {
      status = Status.serviceUnavailable,
      code = "no_price",
      message = "we can't take orders just now",
      details = Json.JNull,
      reason = Some problem.describe
    }
  problem.fail

-- begin order
--| Asks for the price first, and then saves the order: the number it got.
def order (parcels: Origin) (ask: Ask): {Client, Sql Shop, Throw ApiError, Fail} Nat :=
  match Client.call Post parcels (Path.from "quotes" |> .body Ask) ask Quote (within := Duration.ofSeconds 2) with
    | Err problem => failed problem
    | Ok quote =>
      match (Orders.table.add (id => { id, postcode = ask.postcode, pence = quote.pence })).save with
        | Ok id => id
        | Err _ => Http.refuse Status.conflict "not_saved" "the order was not saved"
-- end order

def respond (parcels: Origin) (request: Request): {Client, Sql Shop, Throw ApiError, Fail} Response :=
  Http.Routes.respond
    [Route.on Post (Path.from "orders" |> .body Ask) (ask => Http.created [codec := Json.digits] (order parcels ask))]
    request

-- begin main
def main(): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let parcels := Origin.fromEnv "PARCELS_URL"
        let database := Postgres.Settings.fromEnv "SHOP_DB"
        Sql.overPostgres database Schema.current (tables := [Orders.table.described]) (() =>
          Client.overNet (() => Http.serveWith (respond parcels)))))))
-- end main

-- begin test
test "an order is saved with the price the parcel service gave, and with none it isn't saved" :=
  let request := Http.Test.post "/orders" ({ postcode = "EH1", grams = 500 }: Ask)
  let ordered := (prog: () → {Client, Sql Shop} Response) =>
    (answer: Response) => Sql.onModel { orders = [] } Kept (() => Client.answeredBy (_ => answer) prog)
  let served := () => Http.answer (respond (Origin.of "http://parcels.internal")) request
  let (saved, _) := ordered served (Http.ok ({ pence = 270 }: Quote))
  let (unsaved, answer) := ordered served (Response.empty Status.serviceUnavailable)
  saved.orders.map (.pence) == [270] ∧ unsaved.orders == [] ∧ answer.status == Status.serviceUnavailable
-- end test
