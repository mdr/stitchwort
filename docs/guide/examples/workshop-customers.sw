-- Chapter 14: a PATCH, which changes some of a row's fields, if the row is
-- still the version that the caller read.
import Std (Fail, Http, Json, List, Nat, Option, Result, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Patch)
import Std.Sql.Way (Kept)

-- begin types
@[sql]
type Customer = { id: Nat, name: Text, email: Option Text, version: Nat }

--| What to change. `version` is that of the customer the caller read.
@[json]
type CustomerPatch = {
  version: SafeNat,
  name: Json.Replace Text,
  email: Json.Patch Text
}
-- end types

type Shop = { customers: List Customer }

def Customers.table: Sql.Table Shop Customer := Sql.table .customers (key := .id)

-- begin handler
def Customer.patched (customer: Customer) (patch: CustomerPatch): Customer := {
  id = customer.id,
  name = patch.name.on customer.name,
  email = patch.email.on customer.email,
  version = customer.version + 1
}

--| Answers the new version: 404 for no such customer, and 409 if somebody
--| changed the customer after the caller read it.
def changed (id: Nat) (patch: CustomerPatch): {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    match (Customers.table.all |> .whereIs .id id).first.fetch with
      | None => Http.refuse Status.notFound "no_such_customer" "no customer has that number"
      | Some customer =>
        if patch.version.toNat != customer.version then
          Http.refuse Status.conflict "changed_since" "somebody changed the customer after that version"
        let new := customer.patched patch
        match (Customers.table.change new).save with
          | Ok _ => Http.ok [codec := Json.digits] new.version
          | Err _ => Http.refuse Status.conflict "not_saved" "the customer could not be saved")
-- end handler

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [
      Route.on Patch (Path.from "customers" |> .hole (Hole.nat "id") |> .body CustomerPatch) ((id, patch) =>
        changed id patch)
    ]
    request

-- begin tests
def shop: Shop := { customers = [{ id = 1, name = "ada", email = Some "ada@example.org", version = 3 }] }

--| Customer 1 after the request, and the answer.
def after (body: Text): (List Customer, Nat, Text) :=
  let (shop, answer) := Sql.onModel shop Kept (() =>
    let response := Http.answer respond { Http.Test.postText "/customers/1" body | method = Patch }
    (response.status.code, response.body.toText.getOr ""))
  (shop.customers, answer)

test "only what the body names is changed" :=
  after "{\"version\":3,\"name\":\"Ada\"}"
    == ([{ id = 1, name = "Ada", email = Some "ada@example.org", version = 4 }], 200, "4")

test "null clears the e-mail address" :=
  after "{\"version\":3,\"email\":null}" == ([{ id = 1, name = "ada", email = None, version = 4 }], 200, "4")

test "a name can't be cleared, and an old version changes nothing" :=
  after "{\"version\":3,\"name\":null}"
    == (
      shop.customers,
      400,
      "{\"code\":\"bad_body\",\"message\":\"name: null isn't a value here: leave the key out to change nothing\"}"
    )
    ∧ (after "{\"version\":2,\"name\":\"Ada\"}").snd.fst == 409
-- end tests
