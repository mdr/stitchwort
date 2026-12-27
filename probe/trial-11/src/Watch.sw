namespace Watch

import Std (Clock, Env, Fail, Http, IO, Instant, Json, List, Map, Nat, Net, Option, Result, Secret, Text)
import Std.Http (Client, Origin, Problem, Unfinished)
import Common (Limit, Money, politely)
import Stripe (Charge, ChargeId, Dispute, Event, News, Outcome, Reason, Refunded)
import GitHub (Issue, Label, Opened, Repo)
import Jira (Raised, Ticket)

--| The three APIs, and what we look at in each.
type Desk = {
  stripe: Origin,
  github: Origin,
  jira: Origin,
  repo: Repo,
  jql: Text
}

--| A part of the report: its lines, and what stopped the reading, if something did.
type Section = { title: Text, lines: List Text, trouble: Option Text }

--| What was read, all of it or not, and the trouble.
def readSoFar (read: Result (List a) (Unfinished a)): (List a, Option Text) := match read with
  | Ok items => (items, None)
  | Err (Broken items problem) => (items, Some "the rest is missing: ${problem.describe}")
  | Err (TooMany items) => (items, Some "there are more than these")

def News.line (news: News): Option Text := match news with
  | ChargeFailed charge =>
    Some
      "charge ${charge.id} of ${charge.money.show} failed (${charge.failureCode.getOr "no code"}), order ${(charge.metadata.get "order_id").getOr "?"}"
  | ChargeRefunded charge => Some "charge ${charge.id} refunded, ${charge.amountRefunded} of ${charge.amount}"
  | DisputeOpened dispute =>
    Some
      "dispute ${dispute.id} on ${dispute.charge}, ${({ minor = dispute.amount, currency = dispute.currency }: Money).show}: ${dispute.reason}"
  | Unknown kind => Some "an event we have no line for: ${kind}"

def stripeSection (desk: Desk): {Client} Section :=
  let (events, trouble) := readSoFar (Stripe.eventsNewestFirst desk.stripe)
  {
    title = "Stripe",
    lines = events.filterMap (event => event.news.line.map (line => "${event.at}  ${line}")),
    trouble
  }

def Issue.line (issue: Issue): Text :=
  let labels := Text.joinWith (issue.labels.map (.value)) ", "
  "#${issue.number} ${issue.title} [${labels}] by ${(issue.author.map (.login)).getOr "a deleted user"}"

def githubSection (desk: Desk): {Client} Section :=
  let (issues, trouble) := readSoFar (GitHub.openIssues desk.github desk.repo)
  let (pulls, real) := (issues.filter (.isPull), issues.filter (issue => ¬issue.isPull))
  { title = "GitHub", lines = real.map (.line) ++ ["and ${pulls.length} pull requests"], trouble }

--| A date left out isn't on the ticket's screen at all; `null` is a date nobody has set.
def Ticket.dueLine (ticket: Ticket) (now: Instant): Text := match ticket.about.due with
  | Json.Patch.LeftOut => "takes no due date"
  | Json.Patch.Null => "no due date yet"
  | Json.Patch.Value day => if day < now.date then "OVERDUE since ${day}" else "due ${day}"

def Ticket.line (ticket: Ticket) (now: Instant): Text :=
  let points := (ticket.about.points.map (points => ", ${points} points")).getOr ""
  let priority := (ticket.about.priority.map (.name)).getOr "no priority"
  "${ticket.key} ${ticket.about.summary} (${ticket.about.status.name}, ${priority}${points}), ${ticket.dueLine now}"

def jiraSection (desk: Desk): {Client, Clock} Section :=
  let now := Clock.now ()
  let (tickets, trouble) := readSoFar (Jira.search desk.jira desk.jql [])
  { title = "Jira", lines = tickets.map (ticket => ticket.line now), trouble }

def Section.text (part: Section): Text :=
  let trouble := part.trouble.toList.map (why => "  ! ${why}")
  Text.joinWith ([part.title, ..part.lines.map (line => "  ${line}")] ++ trouble) "\n"

def report (desk: Desk): {Client, Clock} Text :=
  let parts := [
    politely Limit.usual (() => stripeSection desk),
    politely (Limit GitHub.limitedFor) (() => githubSection desk),
    politely Limit.usual (() => jiraSection desk)
  ]
  Text.joinWith (parts.map (.text)) "\n"

--| Refunds a charge, and leaves a GitHub issue and a Jira ticket that say so.
def undo (desk: Desk) (charge: ChargeId) (case: Text): {Client, Clock} List Text :=
  let refunded := politely Limit.usual (() =>
    match Stripe.refund desk.stripe charge case "watch-${charge}" with
      | Ok (Done refund) => "refunded ${refund.amount} as ${refund.id}: ${refund.status}"
      | Ok (Declined why) => "Stripe said no (${why.code.getOr why.kind}): ${why.message.getOr ""}"
      | Err problem => problem.describe)
  let opened := politely (Limit GitHub.limitedFor) (() =>
    match GitHub.openIssue desk.github desk.repo {
      title = "Refund of ${charge}",
      body = refunded,
      labels = ["refund"]
    } with
      | Ok (Created issue) => "opened #${issue.number}"
      | Ok (Opened.Rejected why) => "GitHub said no: ${why.message} (${Text.joinWith (why.errors.map (.code)) ", "})"
      | Err problem => problem.describe)
  let raised := politely Limit.usual (() =>
    match Jira.raise desk.jira "OPS" "Refund of ${charge}" refunded with
      | Ok (Made ticket) => "raised ${ticket.key}"
      | Ok (Raised.Rejected why) => "Jira said no: ${Text.joinWith (why.errorMessages ++ why.errors.values) "; "}"
      | Err problem => problem.describe)
  [refunded, opened, raised]

def secret (name: Text): {Env, Fail} Secret := (Secret.fromEnv name).orFail "${name}: not set"

--| `prog` with each API's key on its own calls, and the headers GitHub wants.
def signedIn (desk: Desk) (prog: () → {Client, Env, Fail | e} a): {Client, Env, Fail | e} a :=
  let (stripeKey, token, user, password) :=
    (secret "STRIPE_KEY", secret "GITHUB_TOKEN", secret "JIRA_USER", secret "JIRA_TOKEN")
  Client.signedInBasic desk.stripe stripeKey (() =>
    Client.signedIn desk.github token (() =>
      GitHub.calling desk.github (() => Client.signedInBasic desk.jira user (password := password) prog)))

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let desk := {
        stripe = Origin.fromEnv "STRIPE_URL",
        github = Origin.fromEnv "GITHUB_URL",
        jira = Origin.fromEnv "JIRA_URL",
        repo = { owner = "octocat", name = "Hello-World" },
        jql = "project = OPS AND statusCategory != Done"
      }
      Client.overNet (() =>
        signedIn desk (() =>
          match IO.args () with
            | [] => IO.print (report desk)
            | ["undo", charge, case] => (undo desk (ChargeId charge) case).forEach IO.print
            | _ => Fail.fail "say nothing, for the report, or `undo CHARGE CASE`")))))
