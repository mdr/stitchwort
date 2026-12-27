-- Chapter 16: somebody else's list, saved a page at a time, and a test of a client against a service that itself calls
-- out.
import Std (Fail, Http, List, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Client, Endpoint, Hole, Origin, Path, Problem, Request, Response, Route, Status, Unanswered)
import Std.Http.Method (Get, Post)
import Std.Http.Problem (Misread)
import Std.Sql.Way (Kept)

-- begin page
@[json, sql]
type Shipment = { code: Text, status: Text }

def Carrier.shipments: Path (Option Text) := Path.from "shipments" |> .query (Hole.text "cursor")

--| Where their links point. We reach them through a proxy, at another address.
def Carrier.named: Origin := Origin.of "https://panel.carrier.example/api"

--| The cursor in a link of theirs, and nothing else of it: the link's own host is never called.
def Carrier.cursorIn (link: Text): Option Text :=
  let (_, query, _) <- Carrier.named.follow link
  query.lookup "cursor"

--| A page of the list, and the cursor of the next.
def Carrier.page (proxy: Origin) (cursor: Option Text): {Client} Result (List Shipment, Option Text) Problem :=
  let response <- Client.callWhole Get proxy Carrier.shipments cursor
  let shipments <- Client.reads "GET shipments" response (List Shipment)
  let broken := (why: Text) =>
    Misread { asked = "GET shipments", status = Some response.status, why, shown = "the link header" }
  match response.nextLink with
    | Ok None => Ok (shipments, None)
    | Ok (Some link) =>
      match Carrier.cursorIn link with
        | Some next => Ok (shipments, Some next)
        | None => Err (broken "a next page with no cursor of theirs")
    | Err why => Err (broken why)
-- end page

-- begin copy
type Shop = { shipments: List Shipment }

def Shipments.table: Sql.Table Shop Shipment := Sql.table .shipments (key := .code)

--| Saves a shipment, new or not; or says why it can't be kept.
def kept (shipment: Shipment): {Sql Shop, Fail} Option Text := match (Shipments.table.insertOrChange shipment).save with
  | Ok _ => None
  | Err clash => Some "${shipment.code}: ${clash}"

--| Copies the whole list, each page saved before the next is asked for. What it gives is what couldn't be kept.
def copied (proxy: Origin): {Client, Sql Shop, Fail} Result (List Text) (Http.Unfinished Text) :=
  Client.pages
    (most := 100)
    (cursor =>
      match Carrier.page proxy cursor with
        | Ok (shipments, next) => Ok (shipments.filterMap kept, next)
        | Err problem => Err problem)
    (.fst)
    (.snd)
-- end copy

-- begin service
--| The service's one call: copy the list now.
def Desk.copy: Endpoint () (List Text) := Endpoint.on Post (Path.from "copy").path (List Text)

def respond (proxy: Origin) (request: Request): {Client, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.serving Desk.copy (() =>
        match copied proxy with
          | Ok lost => lost
          | Err _ => Http.refuse Status.serviceUnavailable "not_copied" "the carrier's list broke off")
    ]
    request
-- end service

-- begin tests
def proxy: Origin := Origin.of "http://127.0.0.1:9000"

--| The carrier: two pages, the first with the link as its manual shows it. `down` is a carrier that fails at the second.
def carrier (down: Bool): Client.Answers := count _ =>
  let page := (code: Text) => Http.okText "application/json" "[{\"code\":\"${code}\",\"status\":\"announced\"}]"
  match count with
    | 0 => Ok ((page "A1").withHeader "link" "<https://panel.carrier.example/api/shipments?cursor=p2>; rel=\"next\"")
    | _ => if down then Err (Unanswered.NoAnswer "5 s") else Ok (page "B2")

--| The desk's own call, answered by our service, with the shop as it is afterwards.
def atDesk (answers: Client.Answers): (Shop, Result (List Text) Problem) := Sql.onModel { shipments = [] } Kept (() =>
  Client.answeredBy (request => Client.given answers (() => Http.answer (respond proxy) request)) (() =>
    Desk.copy.call (Origin.of "http://shop.internal") ()))

test "both pages are saved, and the desk is told that nothing was lost" :=
  let (shop, told) := atDesk (carrier (down := False))
  (shop.shipments.map (.code)).sort == ["A1", "B2"] ∧ told.toOption == Some []

test "the page before the one that failed is saved" :=
  let (shop, told) := atDesk (carrier (down := True))
  shop.shipments.map (.code) == ["A1"] ∧ told.isErr
-- end tests
