namespace WatchTests

import Std (Clock, Date, Http, Instant, Json, List, Map, Nat, Option, Result, Text)
import Std.Http (Client, Origin, Problem, Request, Response, Status, Unanswered, Unfinished)
import Common (Limit, politely)
import Stripe (ChargeId, Event, EventId, News, Refunded, Outcome)
import GitHub (Invalid, Issue, Label, Repo)
import Jira (Node, SearchPage, Ticket, TicketId)
import Watch (Desk)

def api: Origin := Origin.of "http://api.example"
def repo: Repo := { owner = "o", name = "r" }

def json (text: Text): Response := Http.okText "application/json" text
def tooMany: Response := Response.ofText (Status.of 429) "application/json" "{}"

--| The event of Stripe's manual, https://docs.stripe.com/api/events/object, cut to the keys around its object.
def shownEvent: Text := """
  {
    "id": "evt_1NG8Du2eZvKYlo2CUI79vXWy",
    "object": "event",
    "api_version": "2019-02-19",
    "created": 1686089970,
    "data": { "object": { "id": "seti_1NG8Du2eZvKYlo2C9XMqbR0x", "object": "setup_intent", "metadata": {} } },
    "livemode": false,
    "pending_webhooks": 0,
    "request": { "id": null, "idempotency_key": null },
    "type": "setup_intent.created"
  }
  """

--| The charge of https://docs.stripe.com/api/charges/object, in an event, and without most of its nulls.
def shownCharge: Text := """
  {"id": "evt_2", "created": 1679090539, "type": "charge.failed", "data": {"object": {
    "id": "ch_3MmlLrLkdIwHu7ix0snN0B15", "object": "charge",
    "amount": 1099, "amount_captured": 1099, "amount_refunded": 0, "currency": "usd", "customer": null,
    "failure_code": null, "fraud_details": {}, "metadata": {},
    "outcome": { "network_status": "approved_by_network", "reason": null, "type": "authorized" },
    "status": "succeeded"}}}
  """

test "a kind of event we don't know keeps its id and time" :=
  (Json.decodeText shownEvent: Result Event Json.Error).mapError (.message)
    == Ok {
      id = EventId "evt_1NG8Du2eZvKYlo2CUI79vXWy",
      at = Instant.ofSeconds 1686089970,
      news = Unknown "setup_intent.created"
    }

test "the manual's charge" := match (Json.decodeText shownCharge: Result Event Json.Error) with
  | Ok { news = ChargeFailed charge, .. } =>
    charge.money.show == "10.99 USD" ∧ charge.status == Succeeded ∧ charge.customer.isNone
  | _ => False

--| It should list five keys. `Event`'s codec is by hand, so `Json.unread` sees free-form JSON and says that all is read.
test "the check for keys we don't read is blind here" := Json.unread Event shownCharge == Ok []

--| Stripe's list, two pages, the second refused once for the rate limit.
test "a rate limit in the middle of the pages is waited for" :=
  let page := (more: Bool) (id: Text) =>
    json
      "{\"object\":\"list\",\"has_more\":${if more then "true" else "false"},\"data\":[{\"id\":\"${id}\",\"created\":1,\"type\":\"x\",\"data\":{\"object\":{}}}]}"
  let answers: Client.Answers := count call =>
    match count with
      | 0 => Ok (page True "evt_1")
      | 1 => Ok (tooMany.withHeader "retry-after" "7")
      | _ =>
        if call.request.query.contains ("starting_after", "evt_1") then Ok (page False "evt_2")
        else Err (Unanswered.NotSent "wrong cursor")
  let (read, waited) := Clock.fixed (Instant.ofSeconds 0) (() =>
    let read := Client.given answers (() => politely Limit.usual (() => Stripe.eventsNewestFirst api))
    (read, Clock.elapsed ()))
  read.map (.map (.id.value)) |> .toOption == Some ["evt_1", "evt_2"] ∧ waited.toSeconds == 7

test "the refund is a form, with its key" :=
  let respond := (request: Request) =>
    if request.body.toText == Some "charge=ch_1&reason=duplicate&metadata%5Bcase%5D=a%26b"
      ∧ request.headers.get "content-type" == Some "application/x-www-form-urlencoded"
      ∧ request.headers.get "idempotency-key" == Some "k" then
      json "{\"id\":\"re_1\",\"amount\":1099,\"status\":\"succeeded\",\"reason\":null}"
    else Response.empty Status.badRequest
  match Client.answeredBy respond (() => Stripe.refund api (ChargeId "ch_1") "a&b" "k") with
    | Ok (Done refund) => refund.amount == 1099
    | _ => False

test "GitHub's labels are text or objects, and a pull request is known by its key" :=
  let issues := json """
    [{"number": 1, "title": "t", "state": "open", "state_reason": null, "user": null, "created_at": "2011-04-22T13:33:48Z",
      "labels": ["bug", {"id": 208045946, "name": "wontfix", "color": "f29513"}]},
     {"number": 2, "title": "u", "state": "closed", "state_reason": "something_new", "user": {"login": "octocat"},
      "created_at": "2011-04-22T13:33:48Z", "labels": [], "pull_request": {"url": "https://api.github.com/x/2"}}]
    """
  match Client.answeredBy (_ => issues) (() => GitHub.openIssues api repo) with
    | Ok [first, second] => first.labels == [Label "bug", Label "wontfix"] ∧ ¬first.isPull ∧ second.isPull
    | _ => False

test "GitHub's limit ends at a second of 1970's count" :=
  let answer :=
    (Response.ofText (Status.of 403) "application/json" "{}").withHeader "x-ratelimit-remaining" "0"
      |> .withHeader "x-ratelimit-reset" "100"
  (GitHub.limitedFor answer (Instant.ofSeconds 90)).map (.toSeconds) == Some 10

--| From Jira's OpenAPI document and its guide to rich text, put together.
def shownTickets: Text := """
  {"issues": [{"expand": "", "id": "10068", "key": "FOO-1", "self": "https://your-domain.atlassian.net/rest/api/3/issue/10068",
    "fields": {"summary": "Main order flow broken", "status": {"iconUrl": "x", "name": "Open"}, "priority": null,
      "created": "2023-06-24T19:24:50.000+0000", "duedate": null, "customfield_10016": 0.5,
      "description": {"type": "doc", "version": 1, "content": [
        {"type": "paragraph", "content": [{"type": "text", "text": "Hello "}, {"type": "text", "text": "world", "marks": [{"type": "strong"}]}]},
        {"type": "panel", "content": [{"type": "paragraph", "content": [{"type": "text", "text": "lost"}]}]}]}}}],
   "nextPageToken": "CAEaAggD"}
  """

test "a ticket as the manual shows one" := match (Json.decodeText shownTickets: Result SearchPage Json.Error) with
  | Ok { issues = [ticket], nextPageToken = Some _ } =>
    ticket.id == TicketId 10068
      ∧ ticket.about.due == Json.Patch.Null
      ∧ ticket.about.created == Instant.at (Date.of 2023 6 24) 19 24 50
      ∧ ticket.about.description.map (.plain) == Some "Hello  world\n [panel]"
  | _ => False

test "what we leave of it" :=
  Json.unread SearchPage shownTickets
    == Ok ["issues[].expand", "issues[].self", "issues[].fields.status.iconUrl",
      "issues[].fields.description.content[].content[].marks", "issues[].fields.description.content[].content"]

test "a search names what we have just made by number" :=
  let respond := (request: Request) =>
    if request.query.contains ("reconcileIssues", "10000") then json "{\"issues\":[]}"
    else Response.empty Status.badRequest
  (Client.answeredBy respond (() => Jira.search api "project = X" [TicketId 10000])).isOk

test "all three down" :=
  let desk: Desk := { stripe = api, github = api, jira = api, repo, jql = "" }
  let text :=
    Clock.fixed (Instant.ofSeconds 0) (() => Client.failing (Unanswered.NotSent "down") (() => Watch.report desk))
  (text.lines.filter (.contains "not sent: down")).length == 3
