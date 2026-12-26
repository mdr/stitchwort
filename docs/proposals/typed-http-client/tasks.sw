-- The five tasks of docs/proposals/typed-http-client.md (SW-8593), with
-- batch 72's library. `Client`, `Problem` and `call` stand in for what std
-- would hold (about 30 lines); everything else is today's library.
import Std (Fail, Http, IO, Json, List, Nat, Option, Result, SafeNat, Text, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)

-- What std would hold

ability Client where
  send: Request → {Client} Result Response Text

type Problem =
  | Unaddressed
  | Failed (why: Text)
  | Refused (response: Response)
  | Misread (why: Text)

def call (method: Http.Method) (path: Path a) (holes: a) (b: Type) [auto codec: Json.Codec b]:
    {Client} Result b Problem :=
  match Http.Request.to method path holes with
    | None => Err Unaddressed
    | Some request =>
      match Client.send request with
        | Err why => Err (Failed why)
        | Ok response =>
          if 200 ≤ response.status.code ∧ response.status.code < 300 then
            (response.json b).mapError (why => Misread "${Http.Path.link path holes}: ${why}")
          else Err (Refused response)

def Client.answeredBy (respond: Request → {e} Response) (prog: () → {Client | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Client.send request, resume => resume (Ok (respond request))

-- Task 1: GET one thing; a renamed field, a nested record, an optional field.

@[json]
type Owner = { login: Text }

@[json]
type Repo = {
  @[json.name "full_name"] fullName: Text,
  owner: Owner,
  description: Option Text,
  @[json.name "stargazers_count"] stars: SafeNat
}

def Tracker.repo: Path (Text, Option Text) :=
  Path.from "repos" |> .hole (Hole.text "name") |> .query (Hole.text "fields")

def repo (name: Text): {Client} Result Repo Problem := call Get Tracker.repo (name, Some "brief") Repo

-- Task 2: POST a record; one type on 201, another on 422.

@[json]
type Draft = { title: Text, labels: List Text }

@[json]
type Issue = { number: SafeNat, title: Text }

@[json]
type Invalid = { message: Text, errors: List Text }

type Opened = | Created (issue: Issue) | Rejected (why: Invalid)

def Tracker.open: Path (Text, Draft) := Path.from "repos" |> .hole (Hole.text "name") |> .at "issues" |> .body Draft

def openIssue (name: Text) (draft: Draft): {Client} Result Opened Problem :=
  match call Post Tracker.open (name, draft) Issue with
    | Ok issue => Ok (Created issue)
    | Err (Refused response) =>
      if response.status == Status.unprocessable then
        match response.json Invalid with
          | Ok why => Ok (Rejected why)
          | Err why => Err (Misread why)
      else Err (Refused response)
    | Err problem => Err problem

-- Task 3's paging: a cursor, followed for at most `most` pages.

@[json]
type IssuePage = {
  items: List Issue,
  @[json.name "next_cursor"] next: Option Text
}

def Tracker.issues: Path (Text, Option Text) :=
  Path.from "repos" |> .hole (Hole.text "name") |> .at "issues" |> .query (Hole.text "cursor")

def issuesFrom (name: Text): (cursor: Option Text) → (most: Nat) → {Client} Result (List Issue) Problem
  | _, 0 => Err (Misread "more pages than allowed")
  | cursor, Succ most =>
    match call Get Tracker.issues (name, cursor) IssuePage with
      | Err problem => Err problem
      | Ok page =>
        match page.next with
          | None => Ok page.items
          | Some next => (issuesFrom name (Some next) most).map (rest => page.items ++ rest)

-- Task 4: a token on every call, and a new one when the old has run out.

ability Tokens where
  current: () → {Tokens} Text
  renew: () → {Tokens} Text

def signed (request: Request) (token: Text): Request := match Http.Header.parse "authorization" "Bearer ${token}" with
  | Some header => { request | headers = request.headers.with header }
  | None => request

def Client.signedIn (prog: () → {Client | e} a): {Client, Tokens | e} a :=
  handle prog() with
    | return result => result
    | Client.send request, resume =>
      let first := Client.send (signed request (Tokens.current ()))
      let expired := match first with
        | Ok response => response.status.code == 401
        | Err _ => False
      if expired then resume (Client.send (signed request (Tokens.renew ()))) else resume first

-- Task 5: tests with no network. The API isn't ours, so its fake is a
-- list of routes on the same paths the calls use.

def Tracker.fake: Http.Routes e := [
  Route.on Get Tracker.repo (asked =>
    Http.ok ({ fullName = asked.fst, owner = { login = "ada" }, description = None, stars = 3 }: Repo)),
  Route.on Post Tracker.open (asked =>
    if asked.snd.title == "" then
      Http.respond Status.unprocessable ({ message = "Validation Failed", errors = ["title"] }: Invalid)
    else Http.created ({ number = 7, title = asked.snd.title }: Issue)),
  Route.on Get Tracker.issues (asked =>
    match asked.snd with
      | None => Http.ok ({ items = [{ number = 1, title = "a" }], next = Some "p2" }: IssuePage)
      | Some _ => Http.ok ({ items = [{ number = 2, title = "b" }], next = None }: IssuePage))
]

--| Answers 401 unless the request carries the token "new".
def Tracker.guarded (request: Request): Response :=
  if request.headers.get "authorization" == Some "Bearer new" then Tracker.fake.answer request
  else Http.Response.ofJson (Status.of 401) Json.JNull

def Tokens.stale (prog: () → {Tokens | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Tokens.current (), resume => resume "old"
    | Tokens.renew (), resume => resume "new"

test "task 1: a repo, as our type" :=
  (Client.answeredBy Tracker.fake.answer (() => repo "wort")).map (.owner.login) |> .toOption == Some "ada"

test "task 2: 201 and 422 are two types" :=
  let opened := (title: Text) =>
    match Client.answeredBy Tracker.fake.answer (() => openIssue "wort" { title, labels = [] }) with
      | Ok (Created issue) => "created ${issue.number.toNat}"
      | Ok (Rejected why) => "rejected: ${why.message}"
      | Err _ => "problem"
  opened "It rains" == "created 7" ∧ opened "" == "rejected: Validation Failed"

test "task 3: every page, in order" :=
  (Client.answeredBy Tracker.fake.answer (() => issuesFrom "wort" None (most := 10))).map (.map (.title)) |> .toOption
    == Some ["a", "b"]

test "task 4: an expired token is renewed and the call made again" :=
  (Tokens.stale (() => Client.answeredBy Tracker.guarded (() => Client.signedIn (() => repo "wort")))).map
    (.stars.toNat)
    |> .toOption
    == Some 3

def wrongAnswer: Text :=
  let wrong := (_: Request) =>
    Http.okText "application/json" "{\"full_name\":\"wort\",\"owner\":\"ada\",\"stargazers_count\":3}"
  match Client.answeredBy wrong (() => repo "wort") with
    | Err (Misread why) => why
    | _ => "?"

test "a wrong answer says where" := wrongAnswer == "/repos/wort?fields=brief: owner: expected an object, found \"ada\""

def main(): {IO} () := IO.print wrongAnswer
