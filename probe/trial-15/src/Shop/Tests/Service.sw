namespace Shop.Tests.Service

import Std (Clock, Crypto, Date, Duration, Fail, Http, Instant, List, Nat, Result, Sql, Text)
import Std.Http (Client, Origin, Request, Response, Status, Unanswered)
import Std.Http.Method (Patch, Post)
import Std.Json.Replace (LeftOut)
import Std.Sql.Way (Kept, Reversed)
import Shop.Api (Api, Standing)
import Shop.Store (Hired, Progress, Reminder, Shop)
import Shop.Service (respond)
import Shop.Weather (shown)
import Shop.Reminders (round)

--| A morning, 3 January 2027 at 9.
def now: Instant := Instant.at (Date.of 2027 1 3) 9 0 0

def day (count: Nat): Date := Date.of 2027 1 1 |> .addDays (count.toInt - 1)

def out (id bike starts ends: Nat): Hired :=
  { id, bike, customer = "ada", phone = "+447700900123", starts = day starts, ends = day ends, standing = Open }

def shop: Shop := {
  staff = [{ id = 1, name = "kit", tokenHash = Crypto.sha256Hex "kits-token" }],
  bikes = [{ id = 1, name = "tandem" }, { id = 2, name = "red tourer" }],
  hires = [out 1 1 4 6, { out 2 2 4 6 | standing = Returned }],
  reminders = []
}

def weather: Origin := Origin.of "http://weather.internal"

def sunny: Client.Answers := _ _ => Ok (Http.okText "application/json" shown)

def slow: Client.Answers := _ _ => Err (Unanswered.NoAnswer "nothing in 1.5 s")

def served (answers: Client.Answers) (way: Sql.Way) (requests: List Request): (Shop, List (Nat, Text)) :=
  Sql.onModel shop way (() =>
    Clock.fixed now (() =>
      Client.given answers (() =>
        requests.map (request =>
          let response := Http.answer (respond weather) request
          (response.status.code, response.body.toText.getOr "")))))

def statuses (requests: List Request): List Nat := (served slow Kept requests).snd.map .fst

def signed (request: Request): {Fail} Request := Http.Test.withHeader request "authorization" "Bearer kits-token"

def asking (bike from to: Nat): {Fail} Request :=
  Http.Test.to Post Api.hire.path { bike, customer = "bob", phone = "+447700900456", from = day from, to = day to }

def patching (id: Nat) (body: Text): {Fail} Request := signed { Http.Test.to Patch Api.change.path (
  id,
  { from = LeftOut, to = LeftOut, returned = LeftOut }
) |
  body = body.utf8
}

test "days that touch clash, the days beside them don't, and a returned hire is in nobody's way" :=
  statuses [asking 1 6 8, asking 1 3 4, asking 1 7 8, asking 1 3 3, asking 2 4 6] == [409, 409, 201, 201, 201]

test "days the wrong way round, a day that is over, a bike that isn't there, an odd phone" :=
  let odd :=
    Http.Test.postText "/hires"
        "{\"bike\":2,\"customer\":\"bob\",\"phone\":\"07700\",\"from\":\"2027-01-04\",\"to\":\"2027-01-04\"}"
  statuses [asking 1 9 8, asking 1 2 8, asking 9 7 8, odd] == [422, 422, 404, 422]

test "the free bikes, with weather and without" :=
  let ask := [Http.Test.get "/bikes?from=2027-01-04&to=2027-01-04"]
  (served sunny Kept ask).snd == [(200, "[{\"bike\":2,\"name\":\"red tourer\",\"weather\":{\"high\":\"6.5°C\"}}]")]
    ∧ (served slow Reversed ask).snd == [(200, "[{\"bike\":2,\"name\":\"red tourer\"}]")]
    ∧ statuses [Http.Test.get "/bikes?from=2027-01-04"] == [422]

test "a hire is moved, but not onto another; its own days are no clash" :=
  let (after, answers) :=
    served slow Kept [asking 1 8 9, patching 1 "{\"to\":\"2027-01-08\"}", patching 1 "{\"to\":\"2027-01-07\"}"]
  answers.map .fst == [201, 409, 200] ∧ (after.hires.filter (.id == 1)).map .ends == [day 7]

test "a returned hire stays returned" :=
  let (after, answers) := served slow Kept [
    patching 1 "{\"returned\":true}",
    patching 1 "{\"returned\":true}",
    patching 1 "{\"returned\":false}",
    patching 1 "{\"to\":\"2027-01-07\"}",
    asking 1 4 6
  ]
  answers.map .fst == [200, 200, 409, 409, 201]
    ∧ (after.hires.filter (.id == 1)).map (hire => (hire.standing, hire.ends)) == [(Returned, day 6)]

test "only staff see the hires and change them" :=
  let ask := Http.Test.get "/hires"
  statuses [ask, signed ask, { patching 1 "{\"returned\":true}" | headers = Http.Headers.empty }] == [401, 200, 401]

test "two customers want one bike at once: one has it, in every order" :=
  let serve := (request: Request) =>
    () => Clock.fixed now (() => Client.given slow (() => (Http.answer (respond weather) request).status.code))
  (Sql.everyOrder serve shop [asking 1 7 9, asking 1 8 10]).all (after =>
    (after.answered.map .answer).sort == [201, 409])

--| The provider's answer as its page has it, cut short.
def accepted: Text :=
  "{\"id\":\"sms_01krdgeqcxet5s7t44vh8rt9mg\",\"direction\":\"outbound\",\"status\":\"accepted\",\"to\":\"+14155550100\"}"

def taking: Client.Answers := _ _ => Ok (Response.ofText (Status.of 202) "application/json" accepted)

def refusing: Client.Answers := _ _ =>
  Ok
    (Response.ofText Status.unprocessable "application/json"
        "{\"error\":{\"type\":\"validation_error\",\"code\":\"E01001\",\"name\":\"ValidationError\",\"message\":\"Request validation failed.\",\"doc_url\":\"https://bird.com/docs/api/errors/E01001\",\"request_id\":\"req_1\"}}")

--| The reminders after a round at each of these times, with these answers, and the lines for the log.
def after (rounds: List (Instant, Client.Answers)): (List Reminder, List (Result (List Text) Text)) :=
  let api := Origin.of "http://sms.internal"
  let (left, lines) := Sql.onModel shop Kept (() =>
    rounds.map ((time, answers) =>
      Clock.fixed time (() => Fail.toResult (() => Client.given answers (() => round api)))))
  (left.reminders, lines)

def dayBefore: Instant := Instant.at (day 5) 9 0 0

def lost: Client.Answers := _ _ => Err (Unanswered.NotSent "connection refused")

test "nothing two days before; the day before one message, and never a second" :=
  (after [(Instant.at (day 4) 9 0 0, taking)]).fst == []
    ∧ (after [(dayBefore, taking), (dayBefore, taking)]).fst.map (.standing) == [Accepted]

test "no answer: asked again, and after two hours no more" :=
  let later := (hours: Nat) => dayBefore.plus (Duration.ofHours hours)
  (after [(dayBefore, slow), (later 1, taking)]).fst.map .standing == [Accepted]
    ∧ (after [(dayBefore, slow), (later 3, taking)]).fst.map .standing == [Unsure]
    ∧ (after [(dayBefore, lost), (later 3, taking)]).fst.map .standing == [Accepted]

test "they refuse the message" := after [(dayBefore, refusing)] |> .fst.map .standing == [Refused]
