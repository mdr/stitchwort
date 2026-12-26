-- Chapter 12: calling somebody else's JSON API, a made-up issue tracker, and testing it with no network.
import Std (Http, List, Option, Result, SafeNat, Secret, Text)
import Std.Http (Client, Hole, Origin, Path, Problem, Request, Response, Route, Status, Unanswered, Unfinished)
import Std.Http.Method (Get, Post)
import Std.Http.Problem (Misread)

-- begin repo
def tracker: Origin := Origin.of "https://api.tracker.example/v2"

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

def repo (name: Text): {Client} Result Repo Problem := Client.call Get tracker Tracker.repo (name, Some "brief") Repo
-- end repo

-- begin open
@[json]
type Draft = { title: Text, labels: List Text }

@[json]
type Issue = { number: SafeNat, title: Text }

@[json]
type Invalid = { message: Text, errors: List Text }

type Opened = | Created (issue: Issue) | Rejected (why: Invalid)

def Tracker.open: Path (Text, Draft) := Path.from "repos" |> .hole (Hole.text "name") |> .at "issues" |> .body Draft

def openIssue (name: Text) (draft: Draft): {Client} Result Opened Problem :=
  match Client.call Post tracker Tracker.open (name, draft) Issue with
    | Ok issue => Ok (Created issue)
    | Err problem => (problem.refusedWith Status.unprocessable Invalid).map Rejected
-- end open

-- begin pages
@[json]
type IssuePage = {
  items: List Issue,
  @[json.name "next_cursor"] next: Option Text
}

def Tracker.issues: Path (Text, Option Text) :=
  Path.from "repos" |> .hole (Hole.text "name") |> .at "issues" |> .query (Hole.text "cursor")

def issues (name: Text): {Client} Result (List Issue) (Unfinished Issue) :=
  Client.pages (most := 10) (cursor => Client.call Get tracker Tracker.issues (name, cursor) IssuePage) (.items) (.next)
-- end pages

-- begin headers
--| Runs `prog` with what the tracker's manual asks of every call: the version of its API, and who is calling.
def Tracker.calling (prog: () → {Client | e} a): {Client | e} a :=
  Client.withHeaders tracker [("x-api-version", "2026-10-01"), ("user-agent", "wort-desk (ops@wort.example)")] prog

--| Opens an issue once, however often it is asked with the same key.
def openOnce (name: Text) (draft: Draft) (key: Text): {Client} Result Issue Problem :=
  Client.call Post tracker Tracker.open (name, draft) Issue (headers := [("idempotency-key", key)])
-- end headers

-- begin fake
--| The tracker as the tests have it: a few routes, on the paths the calls use.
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

-- end fake

-- begin tests
--| Answers 401 unless the request carries the token `new`.
def Tracker.guarded (request: Request): Response :=
  if request.bearer == Some "new" then Tracker.fake.answer request else Http.Response.empty Status.unauthorized

test "a repo, as our type" :=
  (Client.answeredBy Tracker.fake.answer (() => repo "wort")).map (.owner.login) |> .toOption == Some "ada"

test "201 and 422 are two types" :=
  let opened := (title: Text) =>
    match Client.answeredBy Tracker.fake.answer (() => openIssue "wort" { title, labels = [] }) with
      | Ok (Created issue) => "created ${issue.number.toNat}"
      | Ok (Rejected why) => "rejected: ${why.message}"
      | Err problem => problem.describe
  opened "It rains" == "created 7" ∧ opened "" == "rejected: Validation Failed"

test "every page, in order" :=
  (Client.answeredBy Tracker.fake.answer (() => issues "wort")).map (.map (.title)) |> .toOption == Some ["a", "b"]

test "an old token is renewed and the call made again" :=
  let signed := () =>
    Client.signedIn tracker (Secret.of "old") (renew := () => Some (Secret.of "new")) (() => repo "wort")
  (Client.answeredBy Tracker.guarded signed).map (.stars.toNat) |> .toOption == Some 3

test "every call has the version, and the one that opens an issue its key" :=
  let picky := (request: Request) =>
    if ["x-api-version", "idempotency-key"].all (name => (request.headers.get name).isSome) then
      Tracker.fake.answer request
    else Http.Response.empty Status.badRequest
  let opened := () => Tracker.calling (() => openOnce "wort" { title = "It rains", labels = [] } "k-1")
  (Client.answeredBy picky opened).map (.number.toNat) |> .toOption == Some 7

test "a key in a header of its own" :=
  let keyed := (request: Request) =>
    if request.headers.get "x-api-key" == Some "k3y" then Tracker.fake.answer request
    else Http.Response.empty Status.unauthorized
  let asked := () => Client.signedIn tracker (Secret.of "k3y") (header := "x-api-key") (() => repo "wort")
  (Client.answeredBy keyed asked).isOk

test "a wrong answer says where" :=
  let wrong := (_: Request) =>
    Http.okText "application/json" "{\"full_name\":\"wort\",\"owner\":\"ada\",\"stargazers_count\":3}"
  match Client.answeredBy wrong (() => repo "wort") with
    | Err (Misread misread) => misread.why == "owner: expected an object, found \"ada\""
    | _ => False

test "an answer as the tracker's own documentation shows it" :=
  let shown :=
    "{\"message\": \"Validation Failed\", \"errors\": [\"title\"], \"documentation_url\": \"https://docs.tracker.example\"}"
  let recorded := (_: Request) => Response.ofText Status.unprocessable "application/json" shown
  match Client.answeredBy recorded (() => openIssue "wort" { title = "", labels = [] }) with
    | Ok (Rejected why) => why.errors == ["title"]
    | _ => False

test "the tracker is down, and what a log is told of it" :=
  match Client.failing (Unanswered.NotSent "connection refused") (() => repo "wort") with
    | Err problem =>
      problem.describe == "GET https://api.tracker.example/v2/repos/wort?fields=***: not sent: connection refused"
    | Ok _ => False
-- end tests
