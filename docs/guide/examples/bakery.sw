-- Chapter 16: a bakery whose customers pay through somebody else's API. The
-- service saves an order and answers; a worker beside it asks for the money;
-- and the API's own message, a webhook, may come before either knows.
import Std (
  Bool,
  Clock,
  Crypto,
  Duration,
  Entropy,
  Eq,
  Env,
  Fail,
  Http,
  IO,
  Instant,
  Json,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Result,
  Secret,
  Spelling,
  Sql,
  Text,
  Throw,
  byDecision
)
import Std.Http (ApiError, Client, Hole, Origin, Path, Problem, Request, Response, Route, Status, Unanswered)
import Std.Http.Method (Get, Post)
import Std.Sql.Kind (InstantKind, IntegerKind, TextKind)
import Std.Sql.Way (Kept)

-- begin records
--| How paying for an order stands. `Unsure` is for a person to look into: we
--| have stopped asking, and don't know whether the money was taken.
type Standing = | Waiting | Paid | Declined | Unsure

def Standing.spelling: Spelling Standing :=
  Spelling.of (match
    | Waiting => "waiting"
    | Paid => "paid"
    | Declined => "declined"
    | Unsure => "unsure")

instance Standing.stored: Sql.Stored Standing := Standing.spelling.stored
instance Standing.json: Json.Codec Standing := Standing.spelling.json

--| `card` is what the payment API's own form gave the customer's browser, not
--| a card's number. `payment` is the API's name for the payment, once we know it.
@[sql]
type Order = {
  id: Nat,
  cake: Text,
  card: Text,
  pence: Nat,
  placed: Instant,
  standing: Standing,
  payment: Option Text
}

type Bakery = { orders: List Order }

def Orders.table: Sql.Table Bakery Order := Sql.table .orders (key := .id) |> .withMade .id
-- end records

-- begin schema
-- Written by `workshop-migrate.sw -- schema` from bakery/migrations.
def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "orders",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "cake", kind = TextKind, nullable = False },
        { name = "card", kind = TextKind, nullable = False },
        { name = "pence", kind = IntegerKind, nullable = False },
        { name = "placed", kind = InstantKind, nullable = False },
        { name = "standing", kind = TextKind, nullable = False },
        { name = "payment", kind = TextKind, nullable = True }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = ["CHECK ((standing = ANY (ARRAY['waiting'::text, 'paid'::text, 'declined'::text, 'unsure'::text])))"]
    }
  ],
  migrations = [
    { number = 1, file = "0001_bakery.sql", hash = "1053e064e10acaf3d947c9200b94abaf45a0decea57b0fa116edc55d6ff8cf7c" }
  ]
}

def Tables.all: List Sql.Described := [Orders.table.described]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision
-- end schema

-- begin api
--| What became of a payment. The API may add words to these.
@[json, json.names "snake_case"]
type Outcome =
  | Succeeded
  | Failed
  | Processing
  | @[json.other] Other (word: Text)

@[json]
type Payment = {
  id: Text,
  status: Outcome,
  reference: Text,
  @[json.as Json.seconds] created: Instant
}

@[json]
type NewPayment = { @[json.digits] amount: Nat, card: Text, reference: Text }

--| Asks for the money for an order. However often it is asked, it is one payment: the key is the same each time.
def ask (api: Origin) (order: Order): {Client} Result Payment Problem :=
  Client.call Post api
    (Path.from "payments" |> .body NewPayment)
    { amount = order.pence, card = order.card, reference = "${order.id}" }
    Payment
    (within := Duration.ofSeconds 3)
    (headers := [("idempotency-key", "bakery-order-${order.id}")])
-- end api

-- begin wrong
--| WRONG: takes the money first, and saves the order if an answer comes.
def paidFirst (api: Origin) (new: NewOrder): {Client, Clock, Sql Bakery, Fail, Throw ApiError} Response :=
  let first := { amount = price, card = new.card, reference = new.cake }
  match Client.call Post api (Path.from "payments" |> .body NewPayment) first Payment with
    | Err problem => problem.fail
    | Ok payment =>
      let now := Clock.now ()
      let order := (id: Nat) =>
        {
          id,
          cake = new.cake,
          card = new.card,
          pence = price,
          placed = now,
          standing = Paid,
          payment = Some payment.id
        }
      match (Orders.table.add order).save with
        | Ok id => Http.created [codec := Json.digits] id
        | Err _ => Http.refuse Status.conflict "not_saved" "the order could not be saved"
-- end wrong

-- begin settle
--| Writes down what became of an order's payment. News that comes late changes nothing once it is paid.
def settle (order: Nat) (standing: Standing) (payment: Option Text): Sql.Write Bakery :=
  Orders.table.setThat
    [Sql.to .standing standing, Sql.to .payment payment]
    (((Sql.is order).on .id).and ((Sql.is Paid).not.on .standing))

--| Saves it. A refusal would be a mistake of ours, since no constraint is in the way.
def written (write: Sql.Write Bakery): {Sql Bakery, Fail} () := match write.save with
  | Ok _ => ()
  | Err clash => Fail.fail "the database refused a write: ${clash}"

--| Whatever the API says of a payment comes through here, whether we asked or it told us.
def hear (payment: Payment): {Sql Bakery, Fail} () :=
  let Some order := payment.reference.toNat else ()
  match payment.status with
    | Succeeded => written (settle order Paid (Some payment.id))
    | Failed => written (settle order Declined (Some payment.id))
    | Processing => ()
    | Other _ => ()
-- end settle

-- begin worker
def orderBy (id: Nat): Sql.Query Bakery Order := Orders.table.all |> .whereIs .id id

--| Writes down what the API answered. `Some` is a line for the log: the order still waits, and is asked for again.
def answered (id: Nat) (answer: Result Payment Problem): {Sql Bakery, Fail} Option Text := match answer with
  | Ok payment =>
    hear payment
    None
  | Err (Refused response _) if response.status == Status.of 402 =>
    written (settle id Declined None)
    None
  | Err problem => Some "order ${id}: ${problem.describe}"

--| How long we go on asking. The API must remember our keys for longer than this.
def patience: Duration := Duration.ofHours 12

--| Asks for the money for one order, if it still waits and isn't too old.
@[allow "split-transaction"] -- a call can't be in a transaction, and `settle` looks again whether the order is paid
def collect (api: Origin) (id: Nat): {Client, Clock, Sql Bakery, Fail} Option Text :=
  let Some order := (orderBy id).first.fetch else None
  if order.standing != Waiting then None
  else if (Clock.now ()).since order.placed > patience then
    written (settle id Unsure None)
    Some "order ${id}: given up, look for bakery-order-${id} at the payment API"
  else answered id (ask api order)

--| Every order that waits, asked for once, the oldest first.
@[allow "split-transaction"] -- `collect` reads the order again
def round (api: Origin): {Client, Clock, Sql Bakery, Fail} List Text :=
  let waiting := (Orders.table.all |> .whereIs .standing Waiting |> .orderBy .id).fetch
  waiting.filterMap (order => collect api order.id)

--| Round after round. One that fails is logged, and the next tries again.
def rounds (api: Origin): {Client, Clock, Sql Bakery, IO, Partial} () :=
  match Fail.toResult (() => round api) with
    | Ok lines => lines.forEach IO.printError
    | Err why => IO.printError "this round: ${why}"
  Clock.pause (Duration.ofSeconds 2)
  rounds api
-- end worker

-- begin service
--| Every cake costs this, in pence.
def price: Nat := 2400

@[json]
type NewOrder = { cake: Text, card: Text }

--| Saves the order, and answers. Nobody has been asked for money yet.
def placed (new: NewOrder): {Clock, Sql Bakery, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  let order := (id: Nat) =>
    { id, cake = new.cake, card = new.card, pence = price, placed = now, standing = Waiting, payment = None }
  match (Orders.table.add order).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err _ => Http.refuse Status.conflict "not_saved" "the order could not be saved"

def Paths.order: Path Nat := Path.from "orders" |> .hole (Hole.nat "id")

def shown (id: Nat): {Sql Bakery, Fail, Throw ApiError} Response := match (orderBy id).first.fetch with
  | Some order => Http.ok order.standing
  | None => Http.refuse Status.notFound "no_such_order" "no order has that number"
-- end service

-- begin webhook
--| Whether the API signed these bytes: it sends their HMAC, under a key that only it and we have.
def signedBy (key: Secret) (request: Request): Bool :=
  let expected := Crypto.hex (Crypto.hmacSha256 key.reveal.utf8 request.body)
  (request.headers.get "pay-signature").any (given => Crypto.sameBytes given.utf8 expected.utf8)

--| Of what the API tells us we need the payment. Keys that a type doesn't have are skipped.
@[json]
type Event = { payment: Payment }

def told (key: Secret) (request: Request): {Sql Bakery, Fail, Throw ApiError} Response :=
  if !(signedBy key request) then Http.refuse Status.unauthorized "bad_signature" "this isn't signed by the payment API"
  hear (request.json Event).payment
  Http.noContent
-- end webhook

-- begin respond
def respond (key: Secret) (request: Request): {Clock, Sql Bakery, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "orders" |> .body NewOrder) placed,
      Route.on Get Paths.order shown,
      Route.fixed Post (Path.from "payment-events") (() => told key request)
    ]
    request
-- end respond

-- begin main
def secret (name: Text): {Env, Fail} Secret := (Secret.fromEnv name).orFail "${name}: not set"

--| Runs `prog` on the real clock, environment and database, with calls over the network.
def onHost (prog: () → {Client, Env, Clock, Sql Bakery, IO, Fail, Partial} ()): {IO, Fail, Partial} () :=
  Net.real (() =>
    Entropy.system (() =>
      Clock.real (() =>
        Env.real (() =>
          let database := Postgres.Settings.fromEnv "BAKERY_DB"
          Sql.overPostgres database Schema.current (tables := Tables.all) (() => Client.overNet prog)))))

def work (): {IO, Fail, Partial} () := onHost (() =>
  let api := Origin.fromEnv "PAY_URL"
  Client.signedIn api (secret "PAY_KEY") (() => rounds api))

def serve (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let database := Postgres.Settings.fromEnv "BAKERY_DB"
        let port := (Env.getOr "PORT" "8080").toNat.orFail "PORT: expected a number"
        let key := secret "HOOK_KEY"
        Sql.overPostgres database Schema.current (tables := Tables.all) (() =>
          Http.serveWith (port := port) (respond key))))))

--| Two programs over one database: `-- serve` and `-- work`.
def main (): {IO, Fail, Partial} () := match IO.args () with
  | ["serve"] => serve ()
  | ["work"] => work ()
  | _ => Fail.fail "say `serve` or `work`"
-- end main

-- begin test-parts
def noon: Instant := Instant.ofSeconds 1798286400

def api: Origin := Origin.of "http://payments.internal"

def hookKey: Secret := Secret.of "hook-key"

--| One order, placed at noon, that waits for its money.
def waiting: Bakery := {
  orders = [
    { id = 1, cake = "lemon", card = "card_ada", pence = 2400, placed = noon, standing = Waiting, payment = None }
  ]
}

--| A payment, copied from the API's manual and not written by our own type.
def shownPayment (status: Text): Text :=
  "{\"id\":\"pay_7\",\"status\":\"${status}\",\"reference\":\"1\",\"created\":1798286401,\"card_last4\":\"4242\"}"

def paying (status: Text): Client.Answers := _ _ => Ok (Http.okText "application/json" (shownPayment status))

def silent: Client.Answers := _ _ => Err (Unanswered.NoAnswer "nothing in 3 s")

--| A message to our webhook, signed with `key`.
def signed (key: Secret) (body: Text): {Fail} Request :=
  let signature := Crypto.hex (Crypto.hmacSha256 key.reveal.utf8 body.utf8)
  Http.Test.withHeader (Http.Test.postText "/payment-events" body) "pay-signature" signature

--| The API's message about the payment.
def message (key: Secret) (status: Text): {Fail} Request :=
  signed key "{\"id\":\"evt_1\",\"type\":\"payment.updated\",\"payment\":${shownPayment status}}"

--| What can happen to an order: the worker asks for it, or a request comes.
type Happening = | Asking (answers: Client.Answers) | Coming (request: Request)

--| Plays one of them, and says whether it went well.
def happen (what: Happening) (): {Sql Bakery} Bool := match what with
  | Asking answers => (Clock.fixed noon (() => Fail.toResult (() => Client.given answers (() => collect api 1)))).isOk
  | Coming request => (Clock.fixed noon (() => Http.answer (respond hookKey) request)).status.code < 500

--| How the order can stand after all of these, in whatever order they and their pieces fall.
def endings (all: List Happening): List (List Standing) :=
  Sql.everyOrder happen waiting all |> .map (.now.orders.map .standing) |> .uniqueDecEq
-- end test-parts

-- begin test-orders
test "the answer and the webhook, in every order: paid" :=
  endings [Asking (paying "succeeded"), Coming (message hookKey "succeeded")] == [[Paid]]

test "no answer comes, and the webhook tells us, twice: paid" :=
  let told := Coming (message hookKey "succeeded")
  endings [Asking silent, told, told] == [[Paid]]

test "one message says failed and one succeeded, in either order: paid" :=
  endings [Coming (message hookKey "failed"), Coming (message hookKey "succeeded")] == [[Paid]]

test "a message with a word we don't know changes nothing" :=
  endings [Asking (paying "succeeded"), Coming (message hookKey "a_new_word")] == [[Paid]]

test "two workers ask at once" := endings [Asking (paying "succeeded"), Asking (paying "succeeded")] == [[Paid]]
-- end test-orders

-- begin tests
def after (what: Happening): Bakery := (Sql.onModel waiting Kept (happen what)).fst

test "no answer: the order waits, to be asked for again" := after (Asking silent) == waiting

test "402 is an answer: the card is declined" :=
  (after (Asking (_ _ => Ok (Response.empty (Status.of 402))))).orders.map .standing == [Declined]

test "a message that somebody else signed changes nothing" :=
  after (Coming (message (Secret.of "a guess") "succeeded")) == waiting

test "after twelve hours we stop asking, and make no call" :=
  let late := noon.plus patience |> .plus (Duration.ofSeconds 1)
  let given := () => Clock.fixed late (() => Fail.toResult (() => Client.given silent (() => collect api 1)))
  let (bakery, line) := Sql.onModel waiting Kept given
  bakery.orders.map .standing == [Unsure]
    ∧ line == Ok (Some "order 1: given up, look for bakery-order-1 at the payment API")

test "the money first: no answer comes, and we have no order" :=
  let (bakery, _) := Sql.onModel { orders = [] } Kept (() =>
    Clock.fixed noon (() =>
      Fail.toResult (() =>
        Throw.toResult (() => Client.given silent (() => paidFirst api { cake = "lemon", card = "card_ada" })))))
  bakery.orders == []

test "what the API sends that we don't read" := Json.unread Payment (shownPayment "succeeded") == Ok ["card_last4"]
-- end tests

-- begin rule
--| Order `id` is paid, by this payment.
@[noReceiver]
def Bakery.PaidBy (id: Nat) (payment: Text) (bakery: Bakery): Prop :=
  ∃ (o ∈ bakery.orders) => o.id = id ∧ o.standing = Paid ∧ o.payment = Some payment

--| `settle` keeps the rule, whichever order the news is about and whatever it says.
def KeptBySettle (rule: Bakery → Prop): Prop :=
  ∀ (bakery after: Bakery) (order: Nat) (standing: Standing) (payment: Option Text) => rule bakery
    → (settle order standing payment).apply bakery = Ok after
    → rule after

--| No news changes a paid order: `settle` leaves it alone.
theorem settleKeepsPaid ∀ (id: Nat) (paid: Text): KeptBySettle (Bakery.PaidBy id paid) :=
  bakery after order standing payment before done =>
    match before with
      | (o, there, isIt, isPaid, by) =>
        rewrite (settle order standing payment).savedIs bakery after done then
          let chosen := ((Sql.is order).on (.id)).and ((Sql.is Paid).not.on (.standing))
          let change := (r: Order) =>
            if chosen.holds r then Sql.Change.all [Sql.to .standing standing, Sql.to .payment payment] r else r
          let same: change o = o := match o.id == order with
            | True => rewrite isPaid
            | False => byComputing
          (o, rewrite <- same then List.memMap _ o there change, isIt, isPaid, by)
-- end rule

-- begin worker-keeps
--| What the worker does with an answer keeps the rule, whatever the answer is.
theorem answeredSteps ∀ [rule: Bakery → Prop]
    (settles: KeptBySettle rule)
    (order: Nat) (answer: Result Payment Problem):
    Sql.WorkerSteps rule (() => answered order answer) :=
  match answer with
    | Ok payment =>
      match payment.reference.toNat with
        | None => _ _ => byComputing
        | Some about =>
          match payment.status with
            | Succeeded => _ _ now kept =>
              match saved: (settle about Paid (Some payment.id)).apply now with
                | Ok after => (settles now after about Paid (Some payment.id) kept saved, byComputing)
                | Err _ => _ => byComputing
            | Failed => _ _ now kept =>
              match saved: (settle about Declined (Some payment.id)).apply now with
                | Ok after => (settles now after about Declined (Some payment.id) kept saved, byComputing)
                | Err _ => _ => byComputing
            | Processing => _ _ => byComputing
            | Other _ => _ _ => byComputing
    | Err (Refused response _) =>
      match response.status == Status.of 402 with
        | True => _ _ now kept =>
          match saved: (settle order Declined None).apply now with
            | Ok after => (settles now after order Declined None kept saved, byComputing)
            | Err _ => _ => byComputing
        | False => _ _ => byComputing
    | Err _ => _ _ => byComputing

theorem collectSteps ∀ [rule: Bakery → Prop]
    (settles: KeptBySettle rule)
    (api: Origin) (order: Nat):
    Sql.WorkerSteps rule (() => collect api order) :=
  answers made now way kept =>
    match (orderBy order).first.means way now with
      | None => byComputing
      | Some row =>
        match row.standing != Waiting with
          | True => byComputing
          | False => time =>
            match time.since row.placed > patience with
              | True => now kept =>
                match saved: (settle order Unsure None).apply now with
                  | Ok after => (settles now after order Unsure None kept saved, byComputing)
                  | Err _ => _ => byComputing
              | False =>
                Sql.WorkerSteps.call
                  [call := () => ask api row]
                  [next := answered order]
                  (answeredSteps settles order)
                  answers
                  made

--| A whole round: every order that waits is asked for, and each call answered in its own way.
theorem roundSteps ∀ [rule: Bakery → Prop]
    (settles: KeptBySettle rule) (api: Origin):
    Sql.WorkerSteps rule (() => round api) :=
  answers made now way kept => Sql.WorkerSteps.filterMap (order => collectSteps settles api order.id) answers made

--| Whatever the API answers, or fails to, a round leaves a paid order paid, beside others that do too.
theorem roundKeepsPaid ∀ (api: Origin) (id: Nat) (paid: Text) (bakery: Bakery) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (before: Bakery.PaidBy id paid bakery):
    Sql.keeps (Bakery.PaidBy id paid) bakery way (Sql.workerOutcome now answers (() => round api)) :=
  (roundSteps (settleKeepsPaid id paid) api).keeps before
-- end worker-keeps

-- begin service-keeps
--| The add that `placed` makes, named for the proofs.
def adding (new: NewOrder) (now: Instant): Sql.Add Bakery := Orders.table.add (id =>
  { id, cake = new.cake, card = new.card, pence = price, placed = now, standing = Waiting, payment = None })

--| A new order keeps the rule, whichever number the database gives it.
def KeptByAdding (rule: Bakery → Prop): Prop :=
  ∀ (bakery after: Bakery) (new: NewOrder) (now: Instant) (id: Nat) => rule bakery
    → (adding new now).Allows bakery (Ok (id, after))
    → rule after

theorem addingKeepsPaid ∀ (id: Nat) (paid: Text): KeptByAdding (Bakery.PaidBy id paid) :=
  bakery after new now made before done =>
    match before with
      | (o, there, isIt, isPaid, by) =>
        rewrite (adding new now).savedIs bakery made after done then (o, Inr there, isIt, isPaid, by)

--| What `told` does once it has looked at the signature.
def heard (request: Request) (): {Sql Bakery, Fail, Throw ApiError} Response :=
  hear (request.json Event).payment
  Http.noContent

theorem heardKeeps ∀ [rule: Bakery → Prop]
    (settles: KeptBySettle rule)
    (request: Request) (bakery: Bakery) (way: Sql.Way) (now: Instant) (before: rule bakery):
    Sql.keeps rule bakery way (Sql.outcomeAt now (() => heard request ())) :=
  match request.body.toText with
    | None => before
    | Some text =>
      match Json.decodeText [a := Event] text with
        | Err _ => before
        | Ok event =>
          match event.payment.reference.toNat with
            | None => before
            | Some about =>
              match event.payment.status with
                | Succeeded =>
                  match saved: (settle about Paid (Some event.payment.id)).apply bakery with
                    | Ok after => settles bakery after about Paid (Some event.payment.id) before saved
                    | Err _ => before
                | Failed =>
                  match saved: (settle about Declined (Some event.payment.id)).apply bakery with
                    | Ok after => settles bakery after about Declined (Some event.payment.id) before saved
                    | Err _ => before
                | Processing => before
                | Other _ => before

--| Refuses, or goes on, as `told` begins. With it the proof needn't look into how a signature is made.
def guarded (refused: Bool) (error: ApiError) (rest: () → {Sql Bakery, Fail, Throw ApiError} Response) ():
    {Sql Bakery, Fail, Throw ApiError} Response :=
  if refused then Throw.throw error
  rest ()

theorem guardedKeeps ∀ [rule: Bakery → Prop] (refused: Bool) (error: ApiError)
    (rest: () → {Sql Bakery, Fail, Throw ApiError} Response) (bakery: Bakery) (way: Sql.Way) (now: Instant)
    (before: rule bakery) (goesOn: Sql.keeps rule bakery way (Sql.outcomeAt now (() => rest ()))):
    Sql.keeps rule bakery way (Sql.outcomeAt now (() => guarded refused error rest ())) :=
  match refused with
    | True => before
    | False => goesOn

--| The webhook keeps the rule, whoever signed the message and whatever it says.
theorem toldKeeps ∀ [rule: Bakery → Prop]
    (settles: KeptBySettle rule)
    (key: Secret) (request: Request) (bakery: Bakery) (way: Sql.Way) (now: Instant) (before: rule bakery):
    Sql.keeps rule bakery way (Sql.outcomeAt now (() => told key request)) :=
  guardedKeeps
    (!(signedBy key request)) _
    (heard request)
    bakery
    way
    now
    before
    (heardKeeps settles request bakery way now before)

--| Whatever is asked, the service keeps a rule that its two writes keep.
theorem everyRequest ∀ [rule: Bakery → Prop]
    (settles: KeptBySettle rule)
    (adds: KeptByAdding rule)
    (key: Secret) (request: Request) (bakery: Bakery) (way: Sql.Way) (now: Instant) (before: rule bakery):
    Sql.keeps rule bakery way (Sql.outcomeAt now (() => respond key request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule bakery way (Sql.outcomeAt now (() => answer ())))
    (error => before)
    (
      Route.handles (new =>
        match ran: (adding new now).onModel way bakery with
          | Ok (id, after) => adds bakery after new now id before (Sql.Add.onModelSaved _ way bakery after id ran)
          | Err _ => before),
      Route.handles (id =>
        match (orderBy id).first.means way bakery with
          | Some _ => before
          | None => before),
      Route.fixedHandles (toldKeeps settles key request bakery way now before),
      ()
    )

theorem everyRequestKeepsPaid ∀ (id: Nat) (paid: Text) (key: Secret) (request: Request) (bakery: Bakery)
    (way: Sql.Way) (now: Instant)
    (before: Bakery.PaidBy id paid bakery):
    Sql.keeps (Bakery.PaidBy id paid) bakery way (Sql.outcomeAt now (() => respond key request)) :=
  everyRequest (settleKeepsPaid id paid) (addingKeepsPaid id paid) key request bakery way now before
-- end service-keeps

-- begin second-rule
--| An order with this number is there, for this cake at this price.
@[noReceiver]
def Bakery.Ordered (id: Nat) (cake: Text) (pence: Nat) (bakery: Bakery): Prop :=
  ∃ (o ∈ bakery.orders) => o.id = id ∧ o.cake = cake ∧ o.pence = pence

theorem settleKeepsOrdered ∀ (id: Nat) (cake: Text) (pence: Nat): KeptBySettle (Bakery.Ordered id cake pence) :=
  bakery after order standing payment before done =>
    match before with
      | (o, there, isIt, sameCake, samePence) =>
        rewrite (settle order standing payment).savedIs bakery after done then
          let chosen := ((Sql.is order).on (.id)).and ((Sql.is Paid).not.on (.standing))
          let change := (r: Order) =>
            if chosen.holds r then Sql.Change.all [Sql.to .standing standing, Sql.to .payment payment] r else r
          let same: (change o).id = o.id ∧ (change o).cake = o.cake ∧ (change o).pence = o.pence :=
            match chosen.holds o with
              | True => (byComputing, byComputing, byComputing)
              | False => (byComputing, byComputing, byComputing)
          (
            change o,
            List.memMap _ o there change,
            Eq.trans same.left isIt,
            Eq.trans same.right.left sameCake,
            Eq.trans same.right.right samePence
          )

theorem addingKeepsOrdered ∀ (id: Nat) (cake: Text) (pence: Nat): KeptByAdding (Bakery.Ordered id cake pence) :=
  bakery after new now made before done =>
    match before with
      | (o, there, same) => rewrite (adding new now).savedIs bakery made after done then (o, Inr there, same)
-- end second-rule

-- begin whole
--| Something the bakery does: the service answers a request, or the worker goes round once.
type Doing =
  | Serving (now: Instant) (request: Request)
  | Working (now: Instant) (answers: Client.Answers)

def play (key: Secret) (api: Origin) (what: Doing) (): {Sql Bakery} () := match what with
  | Serving now request =>
    let _ := Sql.outcomeAt now (() => respond key request) ()
    ()
  | Working now answers =>
    let _ := Sql.workerOutcome now answers (() => round api) ()
    ()

--| However many of these there are, and however the things they do to the database fall between one another,
--| the bakery keeps a rule that its two writes keep.
theorem wholeKeeps ∀ [rule: Bakery → Prop]
    (settles: KeptBySettle rule)
    (adds: KeptByAdding rule)
    (key: Secret) (api: Origin) (bakery: Bakery) (turns: List (Sql.Turn Doing)) (before: rule bakery):
    rule (Sql.mixed (play key api) bakery turns).now :=
  Sql.everyMixtureKeeps rule
    (play key api)
    bakery
    turns
    (what way now kept =>
      match what with
        | Serving time request => Sql.keepsMap (_ => ()) (everyRequest settles adds key request now way time kept)
        | Working time answers => Sql.keepsMap (_ => ()) ((roundSteps settles api).keeps kept))
    before

theorem staysPaid ∀ (id: Nat) (paid: Text) (key: Secret) (api: Origin) (bakery: Bakery) (turns: List (Sql.Turn Doing))
    (before: Bakery.PaidBy id paid bakery):
    Bakery.PaidBy id paid (Sql.mixed (play key api) bakery turns).now :=
  wholeKeeps (settleKeepsPaid id paid) (addingKeepsPaid id paid) key api bakery turns before

theorem staysOrdered ∀ (id: Nat) (cake: Text) (pence: Nat) (key: Secret) (api: Origin)
    (bakery: Bakery) (turns: List (Sql.Turn Doing))
    (before: Bakery.Ordered id cake pence bakery):
    Bakery.Ordered id cake pence (Sql.mixed (play key api) bakery turns).now :=
  wholeKeeps (settleKeepsOrdered id cake pence) (addingKeepsOrdered id cake pence) key api bakery turns before
-- end whole
