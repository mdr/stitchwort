-- Two answers of services that aren't ours, read with no conversion code:
-- a GitHub issue (docs.github.com/en/rest/issues/issues) and Stripe's list of
-- payment intents (docs.stripe.com/api/payment_intents), each cut to some of
-- its fields. Their names are in snake_case, and their lists of words may
-- grow (docs/proposals/json-mapping.md).

import Std (Instant, Json, List, Map, Option, Result, SafeNat, Text)

@[json, json.names "snake_case"]
type Reason =
  | Completed
  | Reopened
  | NotPlanned
  | Duplicate
  | @[json.other] Other (word: Text)

@[json, json.names "SCREAMING_SNAKE_CASE"]
type Association =
  | Collaborator
  | Contributor
  | FirstTimer
  | FirstTimeContributor
  | Mannequin
  | Member
  | None_
  | Owner
  | @[json.other] Unknown (word: Text)

@[json]
type User = { login: Text, id: SafeNat }

@[json]
type Label = { name: Text, color: Text, description: Option Text }

@[json, json.names "snake_case"]
type Issue = {
  number: SafeNat,
  title: Text,
  body: Option Text,
  stateReason: Option Reason,
  user: Option User,
  labels: List Label,
  createdAt: Instant,
  closedAt: Option Instant,
  authorAssociation: Association,
  activeLockReason: Option Text
}

def issue (reason association: Text): Text :=
  "{\"id\":1,\"node_id\":\"MDU6SXNzdWUx\",\"number\":1347,\"state\":\"open\",\"title\":\"Found a bug\",\"body\":null,\"user\":{\"login\":\"octocat\",\"id\":1,\"type\":\"User\",\"site_admin\":false},\"labels\":[{\"id\":208045946,\"name\":\"bug\",\"description\":\"Something isn't working\",\"color\":\"f29513\",\"default\":true}],\"active_lock_reason\":\"too heated\",\"comments\":0,\"closed_at\":null,\"created_at\":\"2011-04-22T13:33:48Z\",\"author_association\":\"${association}\",\"state_reason\":\"${reason}\"}"

def Issue.read (text: Text): Result Issue Text := (Json.decodeText text).mapError (.message)

test "GitHub's words are ours, and one it adds later is kept" :=
  (Issue.read (issue "not_planned" "FIRST_TIME_CONTRIBUTOR")).map (issue =>
    (issue.stateReason, issue.authorAssociation))
    == Ok (Some NotPlanned, FirstTimeContributor)
    ∧ (Issue.read (issue "transferred" "NONE")).map (issue => (issue.stateReason, issue.authorAssociation))
      == Ok (Some (Other "transferred"), None_)

test "written in GitHub's names again" :=
  (Issue.read (issue "transferred" "BOT")).map Json.encodeText
    == Ok
        "{\"number\":1347,\"title\":\"Found a bug\",\"state_reason\":\"transferred\",\"user\":{\"login\":\"octocat\",\"id\":1},\"labels\":[{\"name\":\"bug\",\"color\":\"f29513\",\"description\":\"Something isn't working\"}],\"created_at\":\"2011-04-22T13:33:48Z\",\"author_association\":\"BOT\",\"active_lock_reason\":\"too heated\"}"

-- Stripe.
@[json, json.names "snake_case"]
type Status =
  | RequiresPaymentMethod
  | RequiresConfirmation
  | RequiresAction
  | Processing
  | RequiresCapture
  | Canceled
  | Succeeded
  | @[json.other] NewStatus (word: Text)

@[json, json.names "snake_case"]
type Intent = {
  id: Text,
  amount: SafeNat,
  currency: Text,
  customer: Option Text,
  status: Status,
  metadata: Map Text Text,
  paymentMethodTypes: List Text
}

@[json, json.names "snake_case"]
type Page (item: Type) = { data: List item, hasMore: Bool }

def intents (status: Text): Text :=
  "{\"object\":\"list\",\"has_more\":false,\"data\":[{\"id\":\"pi_3Mtw\",\"object\":\"payment_intent\",\"amount\":2000,\"currency\":\"usd\",\"customer\":null,\"livemode\":false,\"metadata\":{\"order_id\":\"6735\"},\"payment_method_types\":[\"card\",\"link\"],\"status\":\"${status}\"}]}"

def statuses (text: Text): Result (List Status) Text :=
  (Json.decodeText text: Result (Page Intent) Json.Error).map (.data.map (.status)) |> .mapError (.message)

test "a status Stripe adds later doesn't fail the page" :=
  statuses (intents "requires_payment_method") == Ok [RequiresPaymentMethod]
    ∧ statuses (intents "requires_review") == Ok [NewStatus "requires_review"]

test "what isn't text is still refused" :=
  statuses "{\"has_more\":false,\"data\":[{\"status\":3}]}" == Err "data[0].status: expected text, found 3"
