-- A GitHub issue (assembled from the fields that docs.github.com/en/rest/issues/issues
-- lists) through today's `@[json]` (SW-8610): snake_case keys,
-- words of a fixed list that may grow, `null` and nested objects. Run:
-- stitchwort run docs/proposals/json-mapping/github.sw
namespace Probe

import Std (Instant, IO, Json, List, Option, Result, SafeNat, Spelling, Text)
import Std.Json (JText)

type Reason = | Completed | Reopened | NotPlanned | Duplicate

def Reason.spelling: Spelling Reason :=
  Spelling.of (match
    | Completed => "completed"
    | Reopened => "reopened"
    | NotPlanned => "not_planned"
    | Duplicate => "duplicate")

-- WANTED: `| @[json.other] Other (word: Text)` in a marked type, in place of
-- this type and its codec.
type ReasonOr = | Known (reason: Reason) | Other (word: Text)

instance ReasonOr.json: Json.Codec ReasonOr :=
  Json.Codec.via
    (match
      | Known reason => Reason.spelling.word reason
      | Other word => word)
    (word => Ok ((Reason.spelling.read word).map Known |> .getOrElse (Other word)))

@[json]
type User = { login: Text, id: SafeNat }

@[json]
type Label = { name: Text, color: Text, description: Option Text }

-- WANTED: `@[json.names "snake_case"]` on the type in place of the five names.
@[json]
type Issue = {
  number: SafeNat,
  title: Text,
  body: Option Text,
  state: Text,
  @[json.name "state_reason"] stateReason: Option ReasonOr,
  user: Option User,
  labels: List Label,
  @[json.name "created_at"] createdAt: Instant,
  @[json.name "closed_at"] closedAt: Option Instant,
  @[json.name "author_association"] authorAssociation: Text,
  @[json.name "active_lock_reason"] activeLockReason: Option Text
}

def show (text: Text): {IO} () := match (Json.decodeText text: Result Issue Json.Error) with
  | Ok issue => IO.print "ok: ${Json.encodeText issue}"
  | Err error => IO.print error.message

def issue (reason closed: Text): Text :=
  "{\"id\":1,\"node_id\":\"MDU6SXNzdWUx\",\"url\":\"https://api.github.com/repos/octocat/Hello-World/issues/1347\",\"number\":1347,\"state\":\"open\",\"title\":\"Found a bug\",\"body\":\"I'm having a problem with this.\",\"user\":{\"login\":\"octocat\",\"id\":1,\"type\":\"User\",\"site_admin\":false},\"labels\":[{\"id\":208045946,\"name\":\"bug\",\"description\":\"Something isn't working\",\"color\":\"f29513\",\"default\":true}],\"locked\":true,\"active_lock_reason\":\"too heated\",\"comments\":0,\"closed_at\":${closed},\"created_at\":\"2011-04-22T13:33:48Z\",\"updated_at\":\"2011-04-22T13:33:48Z\",\"author_association\":\"COLLABORATOR\",\"state_reason\":${reason}}"

def main(): {IO} () :=
  show (issue "\"completed\"" "null")
  show (issue "\"transferred\"" "\"2011-04-22T13:33:48Z\"")
  show (issue "null" "1303479228")
