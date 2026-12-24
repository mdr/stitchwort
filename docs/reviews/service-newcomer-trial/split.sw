-- A bill splitter: POST /splits shares a bill, GET /tips/{percent}?on=PENCE works out a tip.
import Std (Fail, Http, IO, Nat, Option, SafeNat, Text, Throw)
import Std.Http (ApiError, Hole, Path, Route, Status)
import Std.Http.Method (Get, Post)

@[json]
type Bill = { pence: SafeNat, people: SafeNat, tipPercent: Option SafeNat }

@[json]
type Share = {
  @[json.digits] each: Nat,
  @[json.digits] tip: Nat,
  @[json.digits] left: Nat
}

@[json]
type Tip = { @[json.digits] percent: Nat, @[json.digits] pence: Nat }

def tipOn (pence percent: Nat): Nat := pence * percent / 100

def split (bill: Bill) (roundTo: Option Nat): {Throw ApiError} Share :=
  let people := bill.people.toNat
  if people == 0 then Http.refuse Status.unprocessable "nobody" "a bill is split between at least one person"
  let percent := bill.tipPercent.map (.toNat) |> .getOrElse 0
  if percent > 100 then Http.refuse Status.unprocessable "tip_too_large" "a tip is at most 100 percent"
  let tip := tipOn bill.pence.toNat percent
  let total := bill.pence.toNat + tip
  let step := roundTo.getOrElse 1
  if step == 0 then Http.refuse Status.unprocessable "bad_round" "round to at least 1 penny"
  let each := total / people / step * step
  { each, tip, left = total - each * people }

def tip (percent: Nat) (on: Option Nat): {Throw ApiError} Tip :=
  let Some pence := on else Http.refuse Status.badRequest "no_amount" "say what the tip is on: ?on=1250"
  { percent, pence = tipOn pence percent }

def Paths.splits: Path (Option Nat, Bill) := Path.from "splits" |> .query (Hole.nat "round") |> .body Bill

def Paths.tip: Path (Nat, Option Nat) := Path.from "tips" |> .hole (Hole.nat "percent") |> .query (Hole.nat "on")

def routes: Http.Routes e := [
  Route.on Post Paths.splits ((roundTo, bill) => Http.ok (split bill roundTo)),
  Route.on Get Paths.tip ((percent, on) => Http.ok (tip percent on)),
  Route.fixed Get (Path.from "health") (() => Http.ok "ok")
]

def main(): {IO, Fail, Partial} () := Http.serve (port := 8431) routes

test "three people, ten percent" :=
  routes.answer (Http.Test.post "/splits" ({ pence = 3000, people = 3, tipPercent = Some 10 }: Bill))
    == Http.ok ({ each = 1100, tip = 300, left = 0 }: Share)

test "rounded down to 50p" :=
  routes.answer (Http.Test.post "/splits?round=50" ({ pence = 1000, people = 3, tipPercent = None }: Bill))
    == Http.ok ({ each = 300, tip = 0, left = 100 }: Share)

test "a tip" := routes.answer (Http.Test.get "/tips/15?on=2000") == Http.ok ({ percent = 15, pence = 300 }: Tip)

test "refusals" :=
  [
    Http.Test.post "/splits" ({ pence = 3000, people = 0, tipPercent = None }: Bill),
    Http.Test.post "/splits?round=0" ({ pence = 3000, people = 2, tipPercent = None }: Bill),
    Http.Test.post "/splits?round=lots" ({ pence = 3000, people = 2, tipPercent = None }: Bill),
    Http.Test.postText "/splits" "{\"pence\": 10}",
    Http.Test.get "/tips/15",
    Http.Test.get "/tips/lots?on=3",
    Http.Test.get "/splits"
  ].map
    (request => (routes.answer request).status.code)
    == [422, 422, 400, 400, 400, 404, 405]
