namespace Jira

import Std (Clock, Date, Duration, Rat, Http, Instant, Json, List, Map, Nat, Option, Result, SafeNat, Text)
import Std.Http (Client, Hole, Origin, Path, Problem, Request, Response, Status, Unfinished)
import Std.Http.Method (Get, Post)
import Common (orNull)

--| An issue's number. It is text in an issue, `"10000"`, and a number where a search asks for issues by it.
type TicketId = new Nat

instance TicketId.json: Json.Codec TicketId :=
  Json.Codec.via [inner := Json.eitherText] (.value) (number => Ok (TicketId number))

--| A paragraph, a list, a run of text: Jira's rich text is a tree of these.
@[json, json.tag "type", json.names "camelCase"]
type Node =
  | Paragraph (content: List Node)
  | BulletList (content: List Node)
  | ListItem (content: List Node)
  | @[json.name "text"] Run (text: Text)
  | HardBreak
  | @[json.other] OtherNode (kind: Text)

@[json, json.tag "type"]
type Document =
  | @[json.name "doc"] Doc { version: SafeNat := 1, content: List Node }

--| An estimate, a number with decimals: `0.5`, or `3.0` for three.
type Points = new Rat

instance Points.json: Json.Codec Points :=
  Json.Codec.via (points => (Json.parse points.value.toText).toOption.getOr Json.JNull) (match
    | Json.JNumber number =>
      match Rat.ofText number.toText with
        | Some value => Ok (Points value)
        | None => Err "expected a decimal number, found ${number.plain}"
    | other => Err "expected a number, found ${other.brief}")

def maybePoints: Json.Codec (Option Points) := orNull

def Node.plain (node: Node): Text
    decreasing Node.size node
:=
  match node with
    | Paragraph content => Text.join (content.attach.map (part => Node.plain part.value)) ' ' ++ "\n"
    | BulletList content => Text.join (content.attach.map (part => Node.plain part.value)) ' '
    | ListItem content => "- " ++ Text.join (content.attach.map (part => Node.plain part.value)) ' '
    | Run text => text
    | HardBreak => "\n"
    | OtherNode kind => "[${kind}]"

def Document.plain (document: Document): Text := Text.join (document.content.map (node => node.plain)) ' '

def Document.of (paragraph: Text): Document := Doc { content = [Paragraph [Run paragraph]] }

@[json]
type Named = { name: Text }

@[json, json.names "camelCase"]
type About = {
  summary: Text,
  status: Named,
  priority: Option Named,
  @[json.as jiraTime] created: Instant,
  @[json.name "duedate"] due: Json.Patch Date,
  description: Option Document,
  @[json.name "customfield_10016", json.as maybePoints] points: Option Points := None
}

--| Jira writes `2023-06-24T19:24:50.000+0000`, with no colon in the offset.
def jiraTime: Json.Codec Instant :=
  Json.Codec.formatted "date-time" "a moment such as \"2023-06-24T19:24:50.000+0000\"" (.text) (text =>
    match (Instant.read text) with
      | Some at => Some at
      | None => Instant.read "${text.take (text.length - 2)}:${text.drop (text.length - 2)}")

@[json]
type Ticket = { id: TicketId, key: Text, @[json.name "fields"] about: About }

@[json, json.names "camelCase"]
type SearchPage = { issues: List Ticket, nextPageToken: Option Text }

--| `justMade` are tickets we have just written, which the search might otherwise not have yet.
def searchPath: Path (((Option Text, Option Text), List Nat), Option Text) :=
  Path.from "rest"
    |> .at "api"
    |> .at "3"
    |> .at "search"
    |> .at "jql"
    |> .query (Hole.text "jql")
    |> .query (Hole.text "fields")
    |> .queryAll (Hole.nat "reconcileIssues")
    |> .query (Hole.text "nextPageToken")

def searched: Text := "summary,status,priority,created,duedate,description,customfield_10016"

def search (api: Origin) (jql: Text) (justMade: List TicketId): {Client} Result (List Ticket) (Unfinished Ticket) :=
  Client.pages
    (most := 10)
    (cursor => Client.call Get api searchPath (((Some jql, Some searched), justMade.map (.value)), cursor) SearchPage)
    (.issues)
    (.nextPageToken)

@[json]
type ProjectKey = { key: Text }

@[json]
type NewFields = {
  project: ProjectKey,
  @[json.name "issuetype"] kind: Named,
  summary: Text,
  description: Document,
  labels: List Text
}

@[json]
type NewTicket = { fields: NewFields }

@[json]
type MadeTicket = { id: TicketId, key: Text }

--| Jira's refusal: sentences, and a sentence for each field at fault by the field's name.
@[json, json.names "camelCase"]
type Faults = {
  errorMessages: List Text := [],
  errors: Map Text Text := Map.empty
}

type Raised = | Made (made: MadeTicket) | Rejected (why: Faults)

def raise (api: Origin) (project summary text: Text): {Client} Result Raised Problem :=
  let new: NewTicket := {
    fields = {
      project = { key = project },
      kind = { name = "Task" },
      summary,
      description = Document.of text,
      labels = ["watch-desk"]
    }
  }
  match Client.call Post api
    (Path.from "rest" |> .at "api" |> .at "3" |> .at "issue" |> .body NewTicket)
    new
    MadeTicket with
    | Ok made => Ok (Made made)
    | Err problem => (problem.refusedWith Status.badRequest Faults).map Rejected
