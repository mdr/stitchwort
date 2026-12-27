namespace Shop.Service

-- What the shop answers. Customers hire and look; staff see the hires and change them.
import Std (Bool, Clock, Fail, Http, Instant, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Client, Origin, Request, Response, Route, Status)
import Std.Json.Replace (Value)
import Std.Sql.Clash (CheckFails, Missing)
import Shop.Api (Api, Change, Days, FreeBike, Hire, NewHire, Page, Refusal, Standing, Weather)
import Shop.Store (Bike, Clerk, Hired, Shop)
import Shop.Store (..)
import Shop.Weather (high)

def Hired.shown (hired: Hired): Hire := {
  id = hired.id,
  bike = hired.bike,
  customer = hired.customer,
  phone = hired.phone,
  from = hired.starts,
  to = hired.ends,
  standing = hired.standing
}

def clash: Refusal := { code = "clash", message = "that bike is hired on some of those days" }

def closed: Refusal := { code = "returned", message = "that bike is back, and its hire is over" }

--| What to answer when a hire can't be saved: whatever it is, it is the caller's.
def refused (why: Sql.Clash): {Throw ApiError} a := match why with
  | CheckFails _ _ => Http.refuse Status.unprocessable "bad_days" "a hire ends on the day it starts or later"
  | Missing _ _ _ => Http.refuse Status.notFound "no_such_bike" "no bike has that number"
  | _ => Http.refuse Status.unprocessable "not_saved" "the hire could not be saved"

--| `+` and 8 to 15 digits, as the message provider wants it (E.164).
def isPhone (phone: Text): Bool :=
  phone.startsWith "+" ∧ 9 ≤ phone.length ∧ phone.length ≤ 16 ∧ (phone.drop 1).toList.all (.toDigit.isSome)

--| Hires the bike if nothing is in the way: the look and the insert are one transaction.
def hiredIfFree (new: NewHire): {Sql Shop, Fail, Throw ApiError} Result Hire Refusal :=
  Sql.transaction (busy := Http.busy) (() =>
    if (inTheWay new.bike new.from new.to).any.fetch then Err clash
    else
      match (hire new.bike new.customer new.phone new.from new.to).save with
        | Err why => refused why
        | Ok id =>
          Ok {
            id,
            bike = new.bike,
            customer = new.customer,
            phone = new.phone,
            from = new.from,
            to = new.to,
            standing = Open
          })

--| Hires a bike at the time `now`, from that day on.
def hiredAt (new: NewHire) (now: Instant): {Sql Shop, Fail, Throw ApiError} Result Hire Refusal :=
  if new.from < now.date then Http.refuse Status.unprocessable "too_late" "that day is over"
  if !(isPhone new.phone) then Http.refuse Status.unprocessable "bad_phone" "a phone number is written +447700900123"
  hiredIfFree new

def withWeather (bikes: List Bike) (high: Option Text): List FreeBike :=
  bikes.map (bike => { bike = bike.id, name = bike.name, weather = high.map (degrees => { high = degrees }) })

--| The bikes that are free on all those days, each with the first day's weather if the weather service has it.
def free (weather: Origin) (days: Days): {Client, Sql Shop, Fail, Throw ApiError} List FreeBike :=
  match days.from, days.to with
    | Some from, Some to =>
      match (freeOn from to).fetch with
        | [] => []
        | bikes => withWeather bikes (high weather from)
    | _, _ => Http.refuse Status.unprocessable "no_days" "say which days, as from=2027-01-04&to=2027-01-06"

--| Runs `handler` for somebody who works here, in the transaction that looked them up; a 401 for anybody else.
def forStaff (request: Request) (handler: Clerk → {Sql Shop, Fail, Throw ApiError} a):
    {Sql Shop, Fail, Throw ApiError} a :=
  Sql.transaction (busy := Http.busy) (() =>
    let clerk := request.bearer.flatMap (token => (clerkBy token).first.fetch)
    handler (clerk.orThrow request.notSignedIn))

--| Moves a hire or takes the bike back. A hire that is over takes no new days; taking it back again changes nothing.
def changed (id: Nat) (change: Change) (clerk: Clerk): {Sql Shop, Fail, Throw ApiError} Result Hire Refusal :=
  let Some hired := (hireById id).first.fetch else Http.refuse Status.notFound "no_such_hire" "no hire has that number"
  if change.returned == Value True then
    match (giveBack id).save with
      | Ok _ => Ok { hired.shown | standing = Returned }
      | Err why => refused why
  else if hired.standing == Returned then Err closed
  else
    let starts := change.from.on hired.starts
    let ends := change.to.on hired.ends
    if (inTheWayOf id hired.bike starts ends).any.fetch then Err clash
    else
      match (move id starts ends).save with
        | Ok _ => Ok { hired.shown | from = starts, to = ends }
        | Err why => refused why

def pageSize: Nat := 20

def listed (after: Option Text) (clerk: Clerk): {Sql Shop, Fail, Throw ApiError} Page :=
  let Some rest := newest.afterGiven after
    else Http.refuse Status.unprocessable "bad_after" "after: not a place in this list"
  let found := (rest.limit (pageSize + 1)).fetch
  let page := found.take pageSize
  let next := match page.last with
    | Some last if found.length > pageSize => Some (newest.cursor last)
    | _ => None
  { hires = page.map .shown, next }

def respond (weather: Origin) (request: Request): {Client, Clock, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.serving Api.hire (new => hiredAt new (Clock.now ())),
      Route.serving Api.free (days => free weather days),
      Route.serving Api.change ((id, change) => forStaff request (changed id change)),
      Route.serving Api.hires (after => forStaff request (listed after))
    ]
    request
