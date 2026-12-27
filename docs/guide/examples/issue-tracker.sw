-- Chapter 12: calling somebody else's JSON API, a made-up issue tracker, and testing it with no network.
import Std (Clock, Duration, Http, Instant, Json, List, Nat, Option, Rat, Result, SafeNat, Secret, Text, id)
import Std.Http (
  Client,
  Hole,
  Origin,
  Path,
  Problem,
  RateLimit,
  Request,
  Response,
  Route,
  Status,
  Unanswered,
  Unfinished
)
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

-- begin linked
@[json]
type Comment = { id: SafeNat, body: Text }

def Tracker.comments: Path Text := Path.from "repos" |> .hole (Hole.text "name") |> .at "comments"

--| Every comment, from pages that are bare lists.
def comments (name: Text): {Client} Result (List Comment) (Unfinished Comment) :=
  Client.linkedPages (most := 10) tracker Tracker.comments name (List Comment) id

--| The same, in eight seconds for all the pages together.
def commentsSoon (name: Text): {Client, Clock} Result (List Comment) (Unfinished Comment) :=
  Client.allWithin (Duration.ofSeconds 8) (() => comments name)
-- end linked

-- begin headers
--| Runs `prog` with what the tracker's manual asks of every call: the version of its API, and who is calling.
def Tracker.calling (prog: () → {Client | e} a): {Client | e} a :=
  Client.withHeaders tracker [("x-api-version", "2026-10-01"), ("user-agent", "wort-desk (ops@wort.example)")] prog

--| Opens an issue once, however often it is asked with the same key.
def openOnce (name: Text) (draft: Draft) (key: Text): {Client} Result Issue Problem :=
  Client.call Post tracker Tracker.open (name, draft) Issue (headers := [("idempotency-key", key)])
-- end headers

-- begin form
@[json]
type Watcher = { id: SafeNat }

def Tracker.watch: Path (Text, List (Text, Text)) :=
  Path.from "repos" |> .hole (Hole.text "name") |> .at "watchers" |> .form

--| Has the tracker write to `email` about a repo, for one of our teams.
def watch (name email team: Text): {Client} Result Watcher Problem :=
  Client.call Post tracker Tracker.watch (name, [("email", email), ("metadata[team]", team)]) Watcher
-- end form

-- begin limit
--| The tracker's limit, from its manual: a `retry-after`, or else no calls left until a second of 1970's count.
def Tracker.limit: RateLimit :=
  RateLimit.retryAfter.or (RateLimit.resetAt (left := "x-ratelimit-remaining") (reset := "x-ratelimit-reset"))

--| Every comment, waiting where the tracker says to.
def commentsPatiently (name: Text): {Client, Clock} Result (List Comment) (Unfinished Comment) :=
  Client.waiting tracker Tracker.limit (() => comments name)
-- end limit

-- begin tried
--| Every comment that reads, and those that don't.
def commentsTried (name: Text): {Client} Result (Json.Sifted Comment) (Unfinished (Json.Tried Comment)) :=
  (Client.linkedPages (most := 10) tracker Tracker.comments name (List (Json.Tried Comment)) id).map Json.sift
-- end tried

-- begin by-hand
--| What an issue is worth to whoever closes it. The tracker writes pounds, as text: `"24.50"`.
type Bounty = { pence: Nat }

instance Bounty.json: Json.Codec Bounty :=
  Json.Codec.via (bounty => (bounty.pence.toRat / 100).toDecimalText 2) (text =>
    match (Rat.ofText text).map (pounds => pounds * 100) with
      | Some pence if pence.isInteger ∧ 0 ≤ pence => Ok { pence = pence.num.natAbs }
      | _ => Err "expected an amount such as \"24.50\"")

@[json]
type Reward = { issue: SafeNat, bounty: Bounty }

test "an amount in pounds, as pence" :=
  let reward: Reward := { issue = 7, bounty = { pence = 2450 } }
  Json.encodeText reward == "{\"issue\":7,\"bounty\":\"24.50\"}"
    ∧ (Json.decodeText "{\"issue\":7,\"bounty\":\"24.5\"}").toOption == Some reward
    ∧ (Json.decodeText "{\"issue\":7,\"bounty\":\"lots\"}": Result Reward Json.Error).toOption == None
-- end by-hand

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
  if request.bearer.any (.same (Secret.of "new")) then Tracker.fake.answer request
  else Http.Response.empty Status.unauthorized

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

test "pages that name the next in a header" :=
  let paged := (request: Request) =>
    if request.query == [] then
      (Http.okText "application/json" "[{\"id\":1,\"body\":\"a\"}]").withHeader "link"
          "<https://api.tracker.example/v2/repos/wort/comments?page=2>; rel=\"next\""
    else Http.okText "application/json" "[{\"id\":2,\"body\":\"b\"}]"
  let read := Clock.fixed (Instant.ofSeconds 0) (() => Client.answeredBy paged (() => commentsSoon "wort"))
  read.map (.map (.body)) |> .toOption == Some ["a", "b"]

test "an old token is renewed and the call made again" :=
  let old: Http.Token := { secret = Secret.of "old" }
  let signed := () =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Client.signedInBy tracker (() => Ok { secret = Secret.of "new" }) (first := Some old) (() => repo "wort"))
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
    | Err (Misread misread) =>
      misread.describe.endsWith "owner: expected an object, found \"***\""
        ∧ misread.inFull.contains "owner: expected an object, found \"ada\"; it starts "
    | _ => False
-- end tests

-- begin manual
--| A repo as the tracker's manual shows it, copied and not written from our types.
def Tracker.shown: Text :=
  "{\"full_name\": \"wort\", \"owner\": {\"login\": \"ada\", \"id\": 9}, \"description\": \"a plant\", \"stargazers_count\": 3, \"forks_count\": 0}"

test "what we read of the manual's repo, and the keys we leave" :=
  let recorded := (_: Request) => Http.okText "application/json" Tracker.shown
  (Client.answeredBy recorded (() => repo "wort")).map (.description) |> .toOption == Some (Some "a plant")
    ∧ Json.unread Repo Tracker.shown == Ok ["owner.id", "forks_count"]

test "a refusal as the manual shows it" :=
  let shown :=
    "{\"message\": \"Validation Failed\", \"errors\": [\"title\"], \"documentation_url\": \"https://docs.tracker.example\"}"
  let recorded := (_: Request) => Response.ofText Status.unprocessable "application/json" shown
  match Client.answeredBy recorded (() => openIssue "wort" { title = "", labels = [] }) with
    | Ok (Rejected why) => why.errors == ["title"]
    | _ => False
-- end manual

-- begin limited
test "a page refused for the limit is waited for, and the pages go on from there" :=
  let none := (Response.empty Status.forbidden).withHeader "x-ratelimit-remaining" "0"
  let answers: Client.Answers := count _ =>
    match count with
      | 0 =>
        Ok
          ((Http.okText "application/json" "[{\"id\":1,\"body\":\"a\"}]").withHeader "link"
              "</v2/repos/wort/comments?page=2>; rel=next")
      | 1 => Ok (none.withHeader "x-ratelimit-reset" "1030")
      | _ => Ok (Http.okText "application/json" "[{\"id\":2,\"body\":\"b\"}]")
  let (read, waited) := Clock.fixed (Instant.ofSeconds 1000) (() =>
    let read := Client.given answers (() => commentsPatiently "wort")
    (read, Clock.elapsed ()))
  read.map (.map (.body)) |> .toOption == Some ["a", "b"] ∧ waited == Duration.ofSeconds 30
-- end limited

test "one comment with no body doesn't lose the others" :=
  let page := (_: Request) =>
    Http.okText "application/json" "[{\"id\":1,\"body\":\"a\"},{\"id\":2},{\"id\":3,\"body\":\"c\"}]"
  match Client.answeredBy page (() => commentsTried "wort") with
    | Ok { good, bad } => good.map (.body) == ["a", "c"] ∧ bad.map (.describe) == ["[1]: missing field \"body\""]
    | Err _ => False

test "a form, with the names as the tracker has them" :=
  let taken := (request: Request) =>
    if request.body.toText == Some "email=ada%40wort.example&metadata%5Bteam%5D=back+office" then
      Http.created ({ id = 5 }: Watcher)
    else Response.empty Status.badRequest
  (Client.answeredBy taken (() => watch "wort" "ada@wort.example" "back office")).isOk

-- begin down
test "the tracker is down, and what a log is told of it" :=
  match Client.failing (Unanswered.NotSent "connection refused") (() => repo "wort") with
    | Err problem =>
      problem.describe == "GET https://api.tracker.example/v2/repos/wort?fields=***: not sent: connection refused"
    | Ok _ => False
-- end down
