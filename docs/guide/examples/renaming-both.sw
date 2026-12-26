-- Chapter 14: a column gets another name while the service runs. This is the
-- second of the four releases: it writes the old column and the new one, and
-- reads the new. The first is the same but for `Customer.called`, which reads
-- `.name`, and its schema, which is of the first two migrations.
import Std (Bool, Clock, Entropy, Env, Fail, Http, IO, Json, List, Nat, Net, Postgres, Sql, Text, Throw, byDecision)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Std.Sql.Clash (NoSuchRow)
import Std.Sql.Kind (TextKind, IntegerKind)
import Std.Sql.Way (Kept)

def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "customers",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "name", kind = TextKind, nullable = False, filled = True },
        { name = "legal", kind = TextKind, nullable = False, filled = True }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    }
  ],
  migrations = [
    {
      number = 1,
      file = "0001_customers.sql",
      hash = "5281c089445648fdefdd9c4ec2ebc98fa10eb9b9df6c64b52249352a22ec145d"
    },
    { number = 2, file = "0002_legal.sql", hash = "c6b387ef9df2ca429de17faeb7f3f11ee075ade2f6fe897def262491d6278611" },
    { number = 3, file = "0003_filled.sql", hash = "8ea6bfaf91d57c010036ce113517c24fd2379d46ca217f08db56c38206e4baf1" }
  ]
}

-- begin customers
@[sql]
type Customer = { id: Nat, name: Text, legal: Text }

type Shop = { customers: List Customer }

def Customers.table: Sql.Table Shop Customer := Sql.table .customers (key := .id) |> .withMade .id
-- end customers

-- begin tables
def Tables.all: List Sql.Described := [Customers.table.described]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision
-- end tables

-- begin columns
--| What the customer is called.
def Customer.called (customer: Customer): Text := customer.legal

def add (called: Text): Sql.Add Shop := Customers.table.add (id => { id, name = called, legal = called })

def rename (id: Nat) (called: Text): Sql.Write Shop :=
  Customers.table.setExisting [Sql.to .name called, Sql.to .legal called] .id (Sql.is id)
-- end columns

def listed (): {Sql Shop, Fail} Response :=
  Http.ok ((Customers.table.all |> .orderBy .id).fetch.map (customer => "${customer.id}: ${customer.called}"))

def added (called: Text): {Sql Shop, Fail, Throw ApiError} Response := match (add called).save with
  | Ok id => Http.created [codec := Json.digits] id
  | Err _ => Http.refuse Status.conflict "not_added" "the customer could not be added"

def renamed (id: Nat) (called: Text): {Sql Shop, Fail, Throw ApiError} Response := match (rename id called).save with
  | Ok _ => Http.noContent
  | Err (NoSuchRow _) => Http.refuse Status.notFound "no_such_customer" "no customer has that number"
  | Err _ => Http.refuse Status.conflict "not_renamed" "the customer could not be renamed"

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [
      Route.fixed Get (Path.from "customers") listed,
      Route.on Post (Path.from "customers" |> .body Text) added,
      Route.on Post (Path.from "customers" |> .hole (Hole.nat "id") |> .body Text) ((id, called) => renamed id called)
    ]
    request

-- begin test
test "a customer who is added and renamed" :=
  let asked :=
    [Http.Test.post "/customers" "ada", Http.Test.post "/customers/1" "Ada Ltd", Http.Test.post "/customers/2" "kit"]
  let (shop, codes) :=
    Sql.onModel { customers = [] } Kept (() => asked.map (request => (Http.answer respond request).status.code))
  codes == [201, 204, 404] ∧ shop.customers == [{ id = 1, name = "Ada Ltd", legal = "Ada Ltd" }]
-- end test

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let port := ((Env.getOr "SHOP_PORT" "8080").toNat).getOr 8080
        Sql.overPostgres
          (Postgres.Settings.fromEnv "SHOP_DB")
          Schema.current
          (tables := Tables.all)
          (notes := noted)
          (() => Http.serveWith (port := port) (request => respond request))))))
