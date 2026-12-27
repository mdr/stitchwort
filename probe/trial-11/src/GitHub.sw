namespace GitHub

import Std (Clock, Duration, Http, Instant, Int, Json, List, Nat, Option, Result, SafeNat, Text, id)
import Std.Http (Client, Hole, Origin, Path, Problem, Request, Response, Status, Unfinished)
import Std.Http.Method (Get, Post)
import Common (alongside)

@[json]
type User = { login: Text }

@[json, json.names "snake_case"]
type State = | Open | Closed | @[json.other] OtherState (word: Text)

@[json, json.names "snake_case"]
type Why =
  | Completed
  | Reopened
  | NotPlanned
  | Duplicate
  | @[json.other] OtherWhy (word: Text)

--| A label comes as its name alone, or as an object with the name in it.
type Label = new Text

@[json]
type LabelObject = { name: Text }

instance Label.json: Json.Codec Label := Json.Codec.via (label => Json.JText label.value) (json =>
  match json with
    | Json.JText name => Ok (Label name)
    | _ => (Json.decode json: Result LabelObject Json.Error).map (found => Label found.name) |> .mapError (.message))

@[json]
type PullLink = { url: Text }

@[json, json.names "snake_case"]
type Issue = {
  number: SafeNat,
  title: Text,
  state: State,
  @[json.name "state_reason"] why: Option Why,
  @[json.name "user"] author: Option User,
  labels: List Label,
  @[json.name "created_at"] opened: Instant,
  @[json.name "pull_request"] pull: Option PullLink
}

--| The list of issues has the pull requests in it too, and only they have the key `pull_request`.
def Issue.isPull (issue: Issue): Bool := issue.pull.isSome

type Repo = { owner: Text, name: Text }

def repoPath: Path (Text, Text) := Path.from "repos" |> .hole (Hole.text "owner") |> .hole (Hole.text "repo")

def openIssues (api: Origin) (repo: Repo): {Client} Result (List Issue) (Unfinished Issue) :=
  Client.linkedPages
    (most := 10)
    api
    (repoPath |> .at "issues" |> .query (Hole.text "state") |> .query (Hole.nat "per_page"))
    (((repo.owner, repo.name), Some "open"), Some 100)
    (List Issue)
    id

@[json]
type Draft = { title: Text, body: Text, labels: List Text }

@[json]
type FieldError = {
  resource: Option Text,
  field: Option Text,
  code: Text,
  message: Option Text
}

@[json]
type Invalid = { message: Text, errors: List FieldError := [] }

type Opened = | Created (issue: Issue) | Rejected (why: Invalid)

def openIssue (api: Origin) (repo: Repo) (draft: Draft): {Client} Result Opened Problem :=
  match Client.call Post api (repoPath |> .at "issues" |> .body Draft) ((repo.owner, repo.name), draft) Issue with
    | Ok issue => Ok (Created issue)
    | Err problem => (problem.refusedWith Status.unprocessable Invalid).map Rejected

--| GitHub's rate limit is a 403 or a 429. It says how long to wait in `retry-after`, or else when the limit ends, in
--| seconds since 1970, once `x-ratelimit-remaining` is 0.
def limitedFor (response: Response) (now: Instant): Option Duration :=
  let limited := response.status.code == 403 ∨ response.status.code == 429
  if ¬limited then None
  else
    match (Refused response "").retryAfter now with
      | Some wait => Some wait
      | None =>
        if response.headers.get "x-ratelimit-remaining" == Some "0" then
          (response.headers.get "x-ratelimit-reset").flatMap .toNat
            |> .map (seconds => (Instant.ofSeconds (seconds.toInt)).since now)
        else if response.status.code == 429 then Some (Duration.ofSeconds 60)
        else None

def calling (api: Origin) (prog: () → {Client | e} a): {Client | e} a :=
  Client.withHeaders api
    [("accept", "application/vnd.github+json"), ("x-github-api-version", "2022-11-28"), ("user-agent", "watch-desk")]
    prog
