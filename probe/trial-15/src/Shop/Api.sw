namespace Shop.Api

-- The shop's calls, for the service that answers them and the programs that make them.
import Std (Bool, Date, Json, List, Nat, Option, Result, Spelling, Sql, Text)
import Std.Http (Endpoint, Hole, Path, Status)
import Std.Http.Method (Get, Patch, Post)

--| Whether the bike is still out. Nothing makes a `Returned` hire `Open` again.
type Standing = | Open | Returned

def Standing.spelling: Spelling Standing :=
  Spelling.of (match
    | Open => "open"
    | Returned => "returned")

instance Standing.json: Json.Codec Standing := Standing.spelling.json

--| For the service's table: an instance has to stand beside its type.
instance Standing.stored: Sql.Stored Standing := Standing.spelling.stored

--| A bike from the morning of `from` to the evening of `to`: both days are hired.
@[json]
type NewHire = {
  @[json.digits] bike: Nat,
  customer: Text,
  phone: Text,
  from: Date,
  to: Date
}

@[json]
type Hire = {
  @[json.digits] id: Nat,
  @[json.digits] bike: Nat,
  customer: Text,
  phone: Text,
  from: Date,
  to: Date,
  standing: Standing
}

--| Why a hire can't be made or changed as asked: `clash` or `returned`.
@[json]
type Refusal = { code: Text, message: Text }

@[json]
type Weather = { high: Text }

--| `weather` is the first day's, and left out if nobody can say just now.
@[json]
type FreeBike = {
  @[json.digits] bike: Nat,
  name: Text,
  weather: Option Weather
}

--| New dates, or `returned: true`, with which any dates are ignored. What is left out stays as it is.
@[json]
type Change = {
  from: Json.Replace Date,
  to: Json.Replace Date,
  returned: Json.Replace Bool
}

@[json]
type Page = { hires: List Hire, next: Option Text }

--| Both days must be given; the service says so if one isn't.
type Days = { from: Option Date, to: Option Date }

def Paths.bikes: Path Days :=
  Path.of (from to => { from, to })
    |> .at "bikes"
    |> .query .from (Hole.date "from")
    |> .query .to (Hole.date "to")
    |> .path

def Api.hire: Endpoint NewHire (Result Hire Refusal) :=
  Endpoint.on Post (Path.from "hires" |> .body NewHire) Hire (status := Status.created)
    |> .refusing Status.conflict Refusal

def Api.free: Endpoint Days (List FreeBike) := Endpoint.on Get Paths.bikes (List FreeBike)

def Api.change: Endpoint (Nat, Change) (Result Hire Refusal) :=
  Endpoint.on Patch (Path.from "hires" |> .hole (Hole.nat "id") |> .body Change) Hire
    |> .refusing Status.conflict Refusal

def Api.hires: Endpoint (Option Text) Page := Endpoint.on Get (Path.from "hires" |> .query (Hole.text "after")) Page
