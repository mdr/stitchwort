-- expect-error: E-ABILITY
-- A call to another service inside a database transaction: the transaction
-- would stay open for as long as the other side takes, and couldn't take the
-- call back. A transaction's body performs `Sql`, `Fail` and `Throw` and
-- nothing else, so this isn't a program: make the call first.
import Std (Fail, Http, List, Nat, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Client, Hole, Origin, Path, Response, Status)
import Std.Http.Method (Get)

@[sql]
type Quote = { id: Nat, postcode: Text, zone: Nat }

type Book = { quotes: List Quote }

def Quotes.table: Sql.Table Book Quote := Sql.table .quotes (key := .id)

def Addresses.zone: Path Text := Path.from "zones" |> .hole (Hole.text "postcode")

def rezoned (id: Nat): {Client, Sql Book, Fail, Throw ApiError} Response := Sql.transaction (() =>
  match (Quotes.table.all |> .whereIs .id id).first.fetch with
    | None => Http.refuse Status.notFound "no_such_quote" "no quote has that number"
    | Some quote =>
      let zone := Client.callOrFail Get (Origin.of "http://addresses:8080") Addresses.zone quote.postcode SafeNat
      let _ := (Quotes.table.set [Sql.to .zone zone.toNat] .id (Sql.is id)).save
      Http.ok "rezoned")
