# 16. Somebody else's API

A bakery sells cakes and takes the money through a payment company's API. Now there are two memories, our database and theirs, and no transaction covers both. A call can fail after the money was taken. This chapter puts the calls of [chapter 12](12-write-a-service.md#calling-an-http-api) and the database of [chapter 14](14-a-service-with-a-database.md) together so that nobody is charged twice and no order is lost.

The program is one file, [examples/bakery.sw](examples/bakery.sw), but for [The last place](#the-last-place), which has [its own](examples/pottery.sw), and [Copying their list](#copying-their-list-a-page-at-a-time), which has [another](examples/carrier-list.sw). Only two sections, [A paid order stays paid](#a-paid-order-stays-paid) and [Never overfull](#never-overfull), need [chapter 15](15-a-rule-about-every-request.md). The payment company is made up; what is said of real ones has a link.

## Not the call first

This is how people get charged twice:

<!-- snippet: bakery.sw#wrong -->
```stitchwort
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
```

The call can time out after the money was taken. The program can be stopped, or lose its database, between the answer and the save. In each case the money is gone and the bakery has no order. The customer sees an error and tries again, and pays again.

A test shows the first of them. `Client.given` answers a program's calls from a function; here every call fails:

<!-- snippet: bakery.sw@silent -->
```stitchwort
def silent: Client.Answers := _ _ => Err (Unanswered.NoAnswer "nothing in 3 s")
```

After `paidFirst` has run on that, the bakery's list of orders is empty, whatever the API did.

## Save, then call

Three steps:

1. **Save what you are about to do**, and commit.
2. **Call**, with a key made from what was saved.
3. **Save the answer**, in a second transaction.

So an order has a `standing`, and starts as `Waiting`:

<!-- snippet: bakery.sw#records -->
```stitchwort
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
```

The service does the first step only:

<!-- snippet: bakery.sw@price,NewOrder,placed -->
```stitchwort
def price: Nat := 2400

type NewOrder = { cake: Text, card: Text }

def placed (new: NewOrder): {Clock, Sql Bakery, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  let order := (id: Nat) =>
    { id, cake = new.cake, card = new.card, pence = price, placed = now, standing = Waiting, payment = None }
  match (Orders.table.add order).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err _ => Http.refuse Status.conflict "not_saved" "the order could not be saved"
```

The price is saved with the order. If cakes cost more tomorrow, an order that still waits is asked for at the price its customer saw, and a call that is made again is the same call.

This is the second step:

<!-- snippet: bakery.sw#api -->
```stitchwort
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
```

**The idempotency key is what makes it safe to ask twice.** The API remembers the key with the payment it made. When a call comes with a key it knows, it answers with that payment and takes no more money. So the key must be the same each time we ask about one order, and it is, because it is made from the saved number. A random key works too, if it is saved in step 1. A key made up at the moment of the call does nothing. If two of your databases share one account at the API, say a test and a live one, put something in the key that tells them apart.

What APIs promise about keys differs, so read the manual. Stripe, for one, [says](https://docs.stripe.com/api/idempotent_requests) of its API v1 that:

- it may forget a key once it is 24 hours old, and then the same key makes a new payment;
- the same key with other parameters is an error;
- the first answer is repeated even if it was a 500, so asking again doesn't get past that.

An API with no such keys needs another way to ask "did you do this already?", such as a search by our `reference`, before each call.

## One place that writes the answer down

<!-- snippet: bakery.sw#settle -->
```stitchwort
--| Writes down what became of an order's payment. News that comes late changes nothing once it is paid.
def settle (order: Nat) (standing: Standing) (payment: Option Text): Sql.Write Bakery :=
  Orders.table.setThat
    [Sql.to .standing standing, Sql.to .payment payment]
    (((Sql.is order).on .id).and ((Sql.is Paid).not.on .standing))

--| Saves it. A refusal would be a mistake of ours: no constraint is in the way, and `Payment.clash` has looked at
--| what isn't ours.
def written (write: Sql.Write Bakery): {Sql Bakery, Fail} () := match write.save with
  | Ok _ => ()
  | Err clash => Fail.fail "the database refused a write: ${clash}"

--| Why the database can't hold what the API says of a payment, if it can't: its id may be any text.
def Payment.clash (payment: Payment): Option Sql.Clash :=
  payment.reference.toNat.flatMap (order => (settle order Paid (Some payment.id)).refused)

--| Whatever the API says of a payment comes through here, whether we asked or it told us.
def hear (payment: Payment): {Sql Bakery, Fail} () :=
  let Some order := payment.reference.toNat else ()
  match payment.status with
    | Succeeded => written (settle order Paid (Some payment.id))
    | Failed => written (settle order Declined (Some payment.id))
    | Processing => ()
    | Other _ => ()
```

The answer to our call comes through `hear`, and so will the API's own messages. `settle` looks and writes in one statement: it changes the order only if it isn't paid yet. So it doesn't matter how often the news comes, or which news comes first. Without that condition an old "failed" that arrives late would undo a payment.

**What they send may be more than the database can hold.** `written` ends the program at a refused write, which is right for what is ours: that would be a mistake in the program. But `payment.id` is theirs, and could have the character U+0000 in it, which PostgreSQL doesn't store; a number of theirs could be too big for a `bigint`. With `written` alone, one such answer would end every round at that order, and the orders after it would never be asked for. A write knows such a clash before anything is sent, so `Payment.clash` asks it, with `.refused`. Whoever has the payment then logs it and passes it over, as `answered` does below.

Do the same wherever you copy rows of somebody else's into a table: `match write.refused with`, `Some clash` is a line for the log, and `None` is saved. `refused` finds what no database could hold. A clash with the rows that are there, such as a second row with the same key, is found only when the write is saved: where their data can bring that about too, `match` on `write.save` itself, as `placed` does.

Money that was taken wins over everything else here. An order we had given up on, or thought declined, becomes `Paid` when we hear that it was.

## The worker

Who calls? Not the route: [below](#why-the-route-doesnt-call) is why. A second program does, over the same database.

One thing to settle before you write yours: **a worker that you want to prove something about returns its lines for the log**, as `collect` and `round` do here, and `rounds` prints them. The laws for workers ([below](#the-workers-round)) are for a program that performs `Client`, `Clock`, `Sql` and `Fail` and nothing else. One that performs `Emit` or `IO` as well, to log as it goes, runs just as well, and has no law for its loops. The price is that a round which fails loses its lines.

<!-- snippet: bakery.sw#worker -->
```stitchwort
def orderBy (id: Nat): Sql.Query Bakery Order := Orders.table.all |> .whereIs .id id

--| Writes down what the API answered. `Some` is a line for the log: the order still waits, and is asked for again.
def answered (id: Nat) (answer: Result Payment Problem): {Sql Bakery, Fail} Option Text := match answer with
  | Ok payment =>
    match payment.clash with
      | Some clash => Some "order ${id}: an answer that can't be saved, look at the payment API: ${clash}"
      | None =>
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
```

`collect` reads the order, calls, and writes. No transaction is open during the call, and none could be: a transaction's body may only use the database. The compiler points at a read and a write with a gap between them, and the `@[allow …]` line gives the reason why this gap is safe.

What each answer means:

| The answer | The order |
|---|---|
| a payment that succeeded or failed | settled |
| a payment still `Processing`, or a word we don't know | waits, and is asked for again |
| 402, the card was refused | `Declined`: asking again won't help |
| no answer, a 500, an answer that doesn't read | waits: we can't know, so we ask again with the same key |
| a payment that the database can't hold | waits, with a line in the log each time, and is `Unsure` in the end |

Two workers at once do no harm. Both may ask for the same order, with the same key.

**When it gives up.** After `patience` the order becomes `Unsure`, and a line in the log asks a person to look it up at the API. It isn't `Declined`: the money may have been taken. Twelve hours is less than the API keeps its keys, and that is the rule for this number. Without it, an outage longer than the API's memory ends with a second payment.

This worker asks for every waiting order every two seconds. For more than a bakery's orders, save when each was last asked for, and wait longer each time.

Both programs are in the one file:

<!-- snippet: bakery.sw#main -->
```stitchwort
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
```

`onHost` is chapter 14's `main` with `Client.overNet` inside. `Client.signedIn` puts our API key on each call. An API that wants a sign-in first, for a token that runs out, has [`Client.signedInBy`](12-write-a-service.md#signing-in-for-a-token) there instead.

```sh
$ stitchwort run bakery.sw -- serve
$ stitchwort run bakery.sw -- work
```

The table is in `bakery/migrations`, and the two commands for it are chapter 14's ([The first migration, and the schema](14-a-service-with-a-database.md#the-first-migration-and-the-schema)).

### Stopped at the worst moment

We ran both against PostgreSQL and a pretend payment API that takes the money at once and answers 2.5 seconds later. One order was placed. When the API had taken the money and not yet answered, we killed the worker with `kill -9`.

The order was still `waiting`. Started again, the worker asked again. This is the API's log:

```
19:27:12 CHARGED bakery-order-1 2400
19:27:20 same key, same payment bakery-order-1 2400
```

Then the order was `paid`, with the API's first payment. With the API stopped, a second order was still taken, and the worker wrote a line every two seconds, `order 2: POST http://127.0.0.1:55667/payments: not sent: connection refused`, until the API was back.

## The webhook

Most payment APIs also call you, when a payment changes. The call is a request like any other, at an address that anybody can guess. So it is signed:

<!-- snippet: bakery.sw#webhook -->
```stitchwort
--| Whether the API signed these bytes: it sends their HMAC, under a key that only it and we have.
def signedBy (key: Secret) (request: Request): Bool :=
  let expected := Crypto.hex (Crypto.hmacSha256 key.reveal.utf8 request.body)
  (request.headers.get "pay-signature").any (given => Crypto.sameBytes given.utf8 expected.utf8)

--| Of what the API tells us we need the payment. Keys that a type doesn't have are skipped.
@[json]
type Event = { payment: Payment }

def told (key: Secret) (request: Request): {Sql Bakery, Fail, Throw ApiError} Response :=
  if !(signedBy key request) then Http.refuse Status.unauthorized "bad_signature" "this isn't signed by the payment API"
  let payment := (request.json Event).payment
  match payment.clash with
    | Some clash => Fail.fail "a message about a payment that can't be saved: ${clash}"
    | None =>
      hear payment
      Http.noContent
```

- **Check the bytes as they came.** `request.body` is what was signed. The same JSON read and written again may have other spaces, and another signature.
- **Compare with `Crypto.sameBytes`**, not `==`. `==` stops at the first difference, and its time tells a forger how much of a guess was right.
- **Look at the signature first**, before reading the JSON. A wrong one is a 401.
- **Answer 2xx once it is saved.** Any other answer, and the API sends it again. If our database is down, `hear` fails, the answer is a 500, and that is right. So is a 500 for a payment that the database can't hold: it isn't saved, and the reason is in our log.

Each API has its own form of signature. Stripe's header holds a time too, `t=…,v1=…`. The time and the body are signed together, so that an old message can't be sent again later, and Stripe's libraries refuse one more than five minutes old ([Stripe](https://docs.stripe.com/webhooks)).

The same page says that a message may come more than once, and that messages may come in another order than things happened. It can also come before the answer to our own call. None of this needs any code here, because all of it goes through `settle`.

A webhook alone isn't enough: it can fail to come, as when our service is down for longer than the API keeps trying. The worker asks anyway.

The routes:

<!-- snippet: bakery.sw#respond -->
```stitchwort
def respond (key: Secret) (request: Request): {Clock, Sql Bakery, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "orders" |> .body NewOrder) placed,
      Route.on Get Paths.order shown,
      Route.fixed Post (Path.from "payment-events") (() => told key request)
    ]
    request
```

## Why the route doesn't call

A service answers one request at a time today. While a handler waits for another API, every other caller waits too. With a limit of 3 seconds on the call, a slow payment API makes the whole bakery slow, the customers who only look at an order included.

It can be worse. Some APIs call your webhook *before* they answer your call. A route that calls such an API waits for the answer, the API waits for our webhook, and the webhook waits for the route. Nothing moves until our time limit ends the call.

So the route saves and answers at once, and the worker, a program of its own, does the waiting. The customer's page asks `GET /orders/{id}` until the word changes. In the run above the pretend API sent its message twice before it answered, and the service took both while the worker waited.

A call that only asks for something, with a short limit, is fine in a route: chapter 12's shop does that.

## Every order, with no network

The answer and the webhook can come in any order, and so can the pieces of two programs. A test can try them all. `Sql.everyOrder` plays the pieces of several requests in every order they can fall in ([chapter 14](14-a-service-with-a-database.md#two-requests-at-once)), and the worker is only one more of them, with its calls answered by `Client.given`:

<!-- snippet: bakery.sw#test-parts -->
```stitchwort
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
```

`shownPayment` is copied from the API's manual, as [chapter 12](12-write-a-service.md#testing-the-calls) advises: an answer made from our own types would agree with our mistakes.

<!-- snippet: bakery.sw#test-orders -->
```stitchwort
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
```

Take the condition out of `settle`, and the third of these fails: one of the two orders ends `Declined`, with the money taken. The rest are about one thing at a time:

<!-- snippet: bakery.sw#tests -->
```stitchwort
def after (what: Happening): Bakery := (Sql.onModel waiting Kept (happen what)).fst

test "no answer: the order waits, to be asked for again" := after (Asking silent) == waiting

test "an answer that can't be saved is logged, and the next order still gets its own" :=
  let order := (id: Nat) =>
    { id, cake = "lemon", card = "card_ada", pence = 2400, placed = noon, standing = Waiting, payment = None }
  let odd := (shownPayment "succeeded").replace "pay_7" "pay\\u0000"
  let next := (shownPayment "succeeded").replace "\"reference\":\"1\"" "\"reference\":\"2\""
  let answers: Client.Answers := made _ => Ok (Http.okText "application/json" (if made == 0 then odd else next))
  let (bakery, lines) := Sql.onModel { orders = [order 1, order 2] } Kept (() =>
    Clock.fixed noon (() => Fail.toResult (() => Client.given answers (() => round api))))
  bakery.orders.map .standing == [Waiting, Paid]
    ∧ lines
      == Ok
        ["order 1: an answer that can't be saved, look at the payment API: CantHold \"orders\" \"payment\": a text with the character U+0000, which no database's text can hold"]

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
```

## A paid order stays paid

The tests try the answers we thought of, on one order. The theorems are about all answers, and any number of orders, requests and rounds. The rule is about one order and one payment:

<!-- snippet: bakery.sw#rule -->
```stitchwort
--| Order `id` is paid, by this payment.
@[noReceiver]
def Bakery.PaidBy (id: Nat) (payment: Text) (bakery: Bakery): Prop :=
  ∃ (o ∈ bakery.orders) => o.id = id ∧ o.standing = Paid ∧ o.payment = Some payment

--| `settle` keeps the rule, whichever order the news is about and whatever it says.
def KeptBySettle (rule: Bakery → Prop): Prop :=
  ∀ (order: Nat) (standing: Standing) (payment: Option Text) => (settle order standing payment).Keeps rule

--| No news changes a paid order: `settle` leaves it alone.
theorem settleKeepsPaid ∀ (id: Nat) (paid: Text): KeptBySettle (Bakery.PaidBy id paid) :=
  order standing payment bakery after before done =>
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
```

`write.Keeps rule` says that `write` keeps `rule`: if the rule held in the bakery that the write was saved in, it holds after. So `KeptBySettle rule` says that `settle` keeps `rule`, for any order and any news. `settleKeepsPaid` proves it of our rule, as [chapter 15](15-a-rule-about-every-request.md#the-writes) does for a write. The proof needs the condition in `settle`: `change o = o` is where it says that a paid order is left alone.

All that follows is about any `rule` that `settle` keeps. The worker and the service are then gone through once, whatever the rule.

### The worker's round

The worker has a call between its read and its write. `Sql.WorkerSteps rule work` says that each write of `work` keeps the rule, whatever each call is answered or fails with. First for one order, then for the whole round:

<!-- snippet: bakery.sw@collectSteps,roundSteps,roundKeepsPaid -->
```stitchwort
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
                (settles order Unsure None).step kept (saved := byComputing) (refused := _ => .impossible)
              | False =>
                Sql.WorkerSteps.call
                  [call := () => ask api row]
                  [next := answered order]
                  (answeredSteps settles order)
                  answers
                  made

theorem roundSteps ∀ [rule: Bakery → Prop]
    (settles: KeptBySettle rule) (api: Origin):
    Sql.WorkerSteps rule (() => round api) :=
  answers made now way kept => Sql.WorkerSteps.filterMap (order => collectSteps settles api order.id) answers made

theorem roundKeepsPaid ∀ (api: Origin) (id: Nat) (paid: Text) (bakery: Bakery) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (before: Bakery.PaidBy id paid bakery):
    Sql.keeps (Bakery.PaidBy id paid) bakery way (Sql.workerOutcome now answers (() => round api)) :=
  (roundSteps (settleKeepsPaid id paid) api).keeps before
```

In `collectSteps`, `answers` is any function from a call to an answer or a failure. Up to the call the proof goes on as in chapter 15, a case for each thing `collect` decides. At the call, `Sql.WorkerSteps.call` takes a function: for any `answer`, the rest keeps the rule. `call` is the part that only calls, `next` is the part after it. That is why `answered` is a function of its own in the program: `next` needs a name.

**What a step gives the proof** depends on the step:

| The program's step | In the proof |
|---|---|
| a read (any `fetch`), or an add | `now way kept =>` |
| any other write | `now kept =>` |
| `Clock.now ()` | `time =>` |

`now` is the state the step finds, and `kept` that the rule holds there. `way` is what the database may choose, the order of the rows or an add's new number, and another write leaves it no choice. With a name too many the error is "this is a function, but the expected type is `(match …`".

At a write, the fact about it does the work. `(settles order Unsure None).step` says that the write keeps the rule, and asks for the rest of the program: `saved` is what follows a write that was saved, and `refused` what follows a clash. Nothing here uses the database after its write. So `saved` is `byComputing`; and after a clash `written` fails, which ends the program, for which the proof is `_ => .impossible`.

`answeredSteps`, in the file, takes the answer the same way. Where the API answered with a payment, it names the two things that `hear` decides by, the order's number and the payment's status, and `cases about, status then …` gives the same line to each case that writes.

`round` reads the orders that wait, and goes over them. `Sql.WorkerSteps.filterMap` is the law for such a loop: if what is done with any one order keeps the rule, the loop does. There is one for `map` and for `forEach` too, and `Sql.WorkerSteps.bind` joins two parts that each have a proof. Give a loop a lambda, `orders.forEach (order => note order)`. Where `note` only uses the database, `orders.forEach note` runs the same, but the whole loop then has `note`'s abilities and not the worker's, and the law doesn't fit it.

`roundKeepsPaid` says it with chapter 15's `Sql.keeps`: others may write between any two steps of the round, if what they write keeps the rule too.

For a request's handler, which may refuse, the same laws are `Sql.StepsCalling`'s. A function that calls has to list exactly the abilities that the law does: `{Client, Clock, Sql db, Fail}` for a worker, and `Throw` too for a handler. One that reads no clock and calls once needn't name the `Clock`: `Sql.StepsCalling.callThenSql` and `Sql.WorkerSteps.callThenSql` are for `{Client, Sql db, Fail}`, and [the last place](#the-last-place) uses it. With `Emit` in the list as well, the statement is refused with `E-ABILITY`; that is why this worker [returns its lines](#the-worker).

A part that calls nobody keeps the type it has. Prove it with the law for its own abilities, and carry the proof into the handler:

| The part performs | Prove it with | Carry it with |
|---|---|---|
| `{Clock, Sql db, Fail, Throw r}` | `Sql.StepsWithClock` | `Sql.StepsCalling.noCalls` |
| `{Sql db, Fail, Throw r}` | `Sql.Steps` | `Sql.StepsCalling.noCallsOrClock` |
| `{Clock, Sql db, Fail}` | `Sql.StepsWithClock` | `Sql.StepsCalling.noCallsOrThrow` |
| `{Sql db, Fail}` | `Sql.Steps` | `Sql.StepsCalling.onlySql` |

In a worker the last is `Sql.WorkerSteps.onlySql`, and `Sql.WorkerSteps.noCalls` is for a part that reads the clock too. Take one of them, not two in a row. Here `saved` only saves, and `looked` calls the carrier first ([http-endpoint-rule.sw](../../examples/accept/http-endpoint-rule.sw)):

<!-- snippet: ../../../examples/accept/http-endpoint-rule.sw@saved,savedSteps,lookedSteps -->
```stitchwort
def saved (id: Nat) (found: Place): {Sql Shop, Fail} () := match (moving id found.place).save with
  | Ok _ => ()
  | Err clash => Fail.fail "the place wasn't saved: ${clash}"

theorem savedSteps ∀ [r: Type] [rule: Shop → Prop] (id: Nat) (found: Place) (moves: (moving id found.place).Keeps rule):
    Sql.Steps [r := r] rule (() => saved id found) :=
  now kept => moves.step kept (saved := byComputing) (refused := _ => .impossible)

theorem lookedSteps ∀ [rule: Shop → Prop] (carrier: Origin)
    (id: Nat) (moves: ∀ (place: Text) => (moving id place).Keeps rule):
    Sql.StepsCalling rule (() => looked carrier id) :=
  Sql.StepsCalling.call [call := () => Carrier.place.call carrier id] [next := heard id] (match
    | Err _ => _ _ => .impossible
    | Ok found =>
      Sql.StepsCalling.bind
        [first := () => saved id found]
        [next := _ => found]
        (Sql.StepsCalling.onlySql (savedSteps id found (moves found.place)))
        (_ _ _ => byComputing))
```

### The service

The others are the service. It writes with `settle`, in the webhook, and it adds orders. So its theorem asks for one fact more, that a new order keeps the rule:

<!-- snippet: bakery.sw@KeptByAdding,placedSteps,toldSteps,everyRequest -->
```stitchwort
def KeptByAdding (rule: Bakery → Prop): Prop := ∀ (new: NewOrder) (now: Instant) => (adding new now).Keeps rule

theorem placedSteps ∀ [rule: Bakery → Prop]
    (adds: KeptByAdding rule) (new: NewOrder):
    Sql.StepsWithClock rule (() => placed new) :=
  time now way kept => (adds new time).step kept (saved := _ => byComputing) (refused := _ => .impossible)

theorem toldSteps ∀ [rule: Bakery → Prop]
    (settles: KeptBySettle rule)
    (key: Secret) (request: Request):
    Sql.Steps rule (() => told key request) :=
  Sql.Steps.ifElse
    (whenTrue := .impossible)
    (whenFalse := cases then (now kept =>
      (settles _ _ _).step kept (saved := byComputing) (refused := _ => .impossible)))

theorem everyRequest ∀ [rule: Bakery → Prop]
    (settles: KeptBySettle rule)
    (adds: KeptByAdding rule)
    (key: Secret) (request: Request) (bakery: Bakery) (way: Sql.Way) (now: Instant) (before: rule bakery):
    Sql.keeps rule bakery way (Sql.outcomeAt now (() => respond key request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule bakery way (Sql.outcomeAt now (() => answer ())))
    (error => before)
    (
      Route.handles (new => (placedSteps adds new).keeps before),
      Route.handles (id => cases),
      Route.fixedHandles (Sql.keepsWithClock ((toldSteps settles key request).keeps before)),
      ()
    )
```

`adding` is the add that `placed` makes, under a name. `everyRequest` is chapter 15's [whole service](15-a-rule-about-every-request.md#the-service), with one proof for each route. `placedSteps` and `toldSteps` say of a handler that each of its steps keeps the rule, and `.keeps before` makes chapter 15's `Sql.keeps` of that. `toldSteps` is a `Sql.Steps`, since `told` doesn't read the clock, and `Sql.keepsWithClock` carries it into a service that does.

`told` begins with a test that may refuse. `Sql.Steps.ifElse` takes a proof for each branch, and never looks into the test itself, so how a signature is made stays out of the proof. The refusal ends the program, again `.impossible`. In the other branch `cases` goes through what `told` reads and decides, down to each write, where `settles` has the answer. If one of those writes didn't keep the rule, such a `cases` can look for a quarter of a minute before it says so. Then stop it, and go by `match` as chapter 15 does until you see which write it is.

`key` is any key and `request` any request, so `toldSteps` covers a message with a good signature, a forged one, and one signed by somebody who stole the key. None of them changes a paid order.

### Both together

The worker's theorem supposes that the service keeps the rule, and the service's that the worker does. Both are proved from the same facts about our two writes, so they fit, and `Sql.everyMixtureKeeps` ([chapter 15](15-a-rule-about-every-request.md#many-requests-at-once)) takes the two as one. What it needs is a type for everything that the bakery does:

<!-- snippet: bakery.sw#whole -->
```stitchwort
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
```

The answers of the two are of different types, and the rule isn't about them, so `play` throws them away and `Sql.keepsMap` says that this changes nothing. `turns` is any list: any number of requests and rounds, begun at any time, their steps in any order, and any of them stopped halfway, as by our `kill -9`. Two workers at once are among them.

`staysOrdered` is a second rule: once an order is in the table it stays there, for the same cake at the same price. It cost two short proofs, `settleKeepsOrdered` and `addingKeepsOrdered`, and no second walk through the program.

### What it doesn't say

- **That nobody is charged twice.** That rests on the API's promise about its keys, which no proof of ours can reach, and on our key being the same each time, which you can see in `ask`.
- **That an order is ever paid.** The theorems say what doesn't happen. With an API that never answers, every order waits, and is `Unsure` in the end.
- **That `Paid` is true.** Somebody who has the webhook's key can tell us that an unpaid order is paid. The theorems are about an order once we have it as paid.
- **Anything of `rounds` itself**, which has no end, and which `Partial` marks. The theorem has any number of rounds, one after another or at once, and a round that fails is one that stopped. That `rounds` does nothing else to the database you can see in its few lines.
- **How the time passes.** In `play` the clock stands still for the length of a request or a round, though each has a time of its own. `roundSteps` is about any clock.
- **That PostgreSQL does as the model says**: that is trusted, as in [chapter 15](15-a-rule-about-every-request.md#what-is-trusted).
- **Another program on the same tables.** One that writes there, such as a script to mend an order by hand, needs a proof of its own.

## The last place

Some things run out, and whoever gets the last one has to know at once where to pay for it. A pottery sells places on a course, one for each wheel. For each it holds the place, asks the payment API for a payment, and writes down the address where the guest pays ([examples/pottery.sw](examples/pottery.sw)):

<!-- snippet: pottery.sw#handler -->
```stitchwort
@[json]
type NewPlace = { guest: Text }

@[json]
type ToPay = { @[json.digits] place: Nat, pay: Text }

--| Holds a place, if there is one: the count and the insert are one transaction.
def held (guest: Text): {Sql Course, Fail, Throw ApiError} Nat := Sql.transaction (busy := Http.busy) (() =>
  if taken.fetch ≥ wheels then Http.refuse Status.conflict "full" "no place is free"
  match (holding guest).save with
    | Ok id => id
    | Err _ => Http.refuse Status.conflict "not_held" "the place could not be held")

--| Writes down where the guest pays, and answers it.
def linked (id: Nat) (answer: Result Payment Problem): {Sql Course, Fail, Throw ApiError} Response := match answer with
  | Err _ => Http.refuse Status.serviceUnavailable "no_payment" "your place ${id} is held, but can't be paid for yet"
  | Ok payment =>
    match (paidAt id payment.address).save with
      | Ok _ => Http.ok { place = id, pay = payment.address }
      | Err clash => Fail.fail "place ${id}: the address wasn't saved: ${clash}"

--| Asks for the payment of a place, and writes down where.
def asked (api: Origin) (id: Nat): {Client, Sql Course, Fail, Throw ApiError} Response := linked id (ask api id)

--| Holds a place, asks for the payment, and writes down where to pay.
@[allow "split-transaction"] -- a call can't be in a transaction, and the second write takes no place
def booked (api: Origin) (new: NewPlace): {Client, Sql Course, Fail, Throw ApiError} Response :=
  asked api (held new.guest)
```

The route calls here, because the answer has the address in it, and so every other caller waits for up to 3 seconds ([Why the route doesn't call](#why-the-route-doesnt-call)). The order of the three is that of [Save, then call](#save-then-call): if no answer comes, the place is held, and the payment can be asked for again with the same key.

`booked` has its two parts as functions, `held` and `asked`, for the proof. The hint `split-transaction` sees that it writes after a transaction that read, and asks whether that is right. It is: the second write takes no place, and the reason is next to the `@[allow …]`.

The tests give the API's answer in memory. The last one has two guests ask for one place, and tries every order:

<!-- snippet: pottery.sw#tests -->
```stitchwort
def noon: Instant := Instant.ofSeconds 1798286400

def api: Origin := Origin.of "http://payments.internal"

def booking (guest: Text): Request := Http.Test.postText "/places" "{\"guest\":\"${guest}\"}"

--| The API's answer, copied from its manual.
def paying: Client.Answers := _ _ =>
  Ok (Http.okText "application/json" "{\"id\":\"pay_7\",\"address\":\"https://pay.example/7\"}")

def silent: Client.Answers := _ _ => Err (Unanswered.NoAnswer "nothing in 3 s")

--| One place of the two is taken.
def nearlyFull: Course := { places = [{ id = 1, guest = "Ada", pay = Some "https://pay.example/1" }] }

def full: Course := { places = [{ id = 2, guest = "Bob", pay = None }, ..nearlyFull.places] }

--| The course after the request, and the answer's status.
def after (course: Course) (answers: Client.Answers) (request: Request): (Course, Nat) :=
  let (left, answer) := Sql.onModel course Sql.Way.Kept (() =>
    Clock.fixed noon (() => Client.given answers (() => Http.answer (respond api) request)))
  (left, answer.status.code)

test "the last place is held, and has its address" :=
  let (course, status) := after nearlyFull paying (booking "Bob")
  status == 200 ∧ course.places.map .pay == [Some "https://pay.example/7", Some "https://pay.example/1"]

test "no answer from the API: the place stays held, with no address yet" :=
  let (course, status) := after nearlyFull silent (booking "Bob")
  status == 503 ∧ course.places.map .guest == ["Bob", "Ada"]

test "a full course is refused" := after full paying (booking "Cy") == (full, 409)

test "two guests want the last place at once: one has it, in every order" :=
  let serve := (guest: Text) => Sql.outcomeCalling noon paying (() => booked api { guest })
  Sql.everyOrder serve nearlyFull ["Bob", "Cy"] |> .all (.now.places.length == 2)
```

`Sql.outcomeCalling noon paying (() => …)` is what comes of a handler at a time and with these answers: `Sql.outcomeAt` for one that calls.

### Never overfull

The rule is about a count, and each write has its theorem:

<!-- snippet: pottery.sw#rule -->
```stitchwort
--| No more places are held than there are wheels.
def Course.Fits (course: Course): Prop := course.places.length ≤ wheels

--| One more place fits where the count was below the wheels.
theorem holdingFits ∀ (course after: Course) (guest: Text) (id: Nat)
    (free: (taken.value course ≥ wheels) = False) (done: (holding guest).Allows course (Ok (id, after))):
    after.Fits :=
  rewrite (holding guest).savedIs course id after done then arithmetic

--| An address changes nothing about how many places are held, whatever state it is saved in.
theorem paidAtFits ∀ (id: Nat) (address: Text): (paidAt id address).Keeps Course.Fits := course after before done =>
  rewrite (paidAt id address).savedIs course after done then arithmetic [List.lengthMap course.places _]
```

The two theorems aren't of the same kind, and that decides the proof. `paidAtFits` says that writing an address keeps the rule *from any state* that does. `holdingFits` needs `free`: one more place fits only where the count was made. In a full course it doesn't. So `held` can't be followed with `Sql.Steps`, or with `Sql.StepsCalling`, which ask of each write by itself that it keep the rule. What makes it right is the transaction: between the count and the insert nobody comes.

So the handler is proved in two parts. The transaction is proved as a whole, from the course it began in, like the handlers of [chapter 15](15-a-rule-about-every-request.md#the-handlers):

<!-- snippet: pottery.sw#held-gives -->
```stitchwort
--| Holding a place keeps the rule, from the course that was counted.
theorem heldGives ∀ (course: Course) (way: Sql.Way) (guest: Text) (before: course.Fits):
    Sql.keepsGiving Course.Fits (_ => Unit) course way (Sql.outcome (() => held guest)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match free: taken.value course ≥ wheels with
      | True => before
      | False =>
        match ran: (holding guest).onModel way.asked course with
          | Err _ => before
          | Ok (id, after) =>
            (holdingFits course after guest id free (Sql.Add.onModelSaved _ _ course after id ran), ())
```

`Sql.keepsGiving` is `Sql.keeps` for a first part. It takes one thing more, what is true of the answer that the part gives to the rest. Where the transaction refuses, the proof is that the rule holds. Where it gives an answer, the proof is a pair: that, and the promise about the answer. Here there is nothing to promise, so it is `_ => Unit` and `()`.

What comes after is followed step by step, from any course and whatever the API answers, as [the worker's round](#the-workers-round) was. `asked` calls once and then only uses the database, so what is left to prove of `linked` is a `Sql.Steps`, as in chapter 15, for each thing the call can come to:

<!-- snippet: pottery.sw#asked-steps -->
```stitchwort
--| What comes after it keeps the rule, from any course that does.
theorem askedSteps ∀ (api: Origin) (id: Nat): Sql.StepsCalling Course.Fits (() => asked api id) :=
  Sql.StepsCalling.callThenSql [call := () => ask api id] [next := linked id] (match
    | Err _ => .impossible
    | Ok payment => now kept =>
      (paidAtFits id payment.address).step kept (saved := byComputing) (refused := _ => .impossible))
```

`Sql.keepsThenCalling` joins the two. The one that ends in `NoClock` is for a handler like ours, whose type names no `Clock`:

<!-- snippet: pottery.sw#booked-keeps -->
```stitchwort
theorem bookedKeeps ∀ (api: Origin) (new: NewPlace) (course: Course) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (before: course.Fits):
    Sql.keeps Course.Fits course way (Sql.outcomeCalling now answers (() => booked api new)) :=
  Sql.keepsThenCallingNoClock [next := asked api] (heldGives course way new.guest before) (id _ => askedSteps api id)
```

`next` is the function that takes the transaction's answer. The last argument is the proof of it, for any answer `id`, and with what was promised of it, which is `_` here.

**When the rest needs to know something.** Suppose the rule were also that nobody writes to another guest's place. Then the steps of `asked` need to know whose place it is. Let `held` give the place and not only its number, and promise it: `Sql.keepsGiving rule (place => place.guest = guest) …`. The pair's second half proves it, where the transaction gives its answer, and the last argument of `Sql.keepsThenCalling` is given it: `(place theirs => …)`. Promise something of the answer and not of the database: by the time the API has answered, others may have changed that. [sql-keeps-then-calls.sw](../../examples/accept/sql-keeps-then-calls.sw) has such a rule.

Then every request, with a line for each route:

<!-- snippet: pottery.sw#every-request -->
```stitchwort
theorem shownReads ∀ (id: Nat): Sql.OnlyReads (() => shown id) := rule => cases

--| No request leaves the course overfull, whatever the API answers.
theorem neverOverfull ∀ (api: Origin) (request: Request) (course: Course) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (before: course.Fits):
    Sql.keeps Course.Fits course way (Sql.outcomeCalling now answers (() => respond api request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps Course.Fits course way (Sql.outcomeCallingNoClock now answers answer))
    (error => before)
    (
      Route.handles (new => bookedKeeps api new course way now answers before),
      Route.handles (id => Sql.keepsWithCallsNoClock ((shownReads id).keeps before)),
      ()
    )
```

`shown` calls nobody, and `Sql.keepsWithCallsNoClock` carries its proof into a service that does, as `Sql.keepsWithClock` does for the clock. No handler here reads the clock, so the routes are gone through with `Sql.outcomeCallingNoClock`. Once one does, `respond` names the `Clock`, and these are `Sql.outcomeCalling now answers (() => answer ())` and `Sql.keepsWithCalls`. `neverOverfull` says that others may write between the transaction and the address, if they keep the rule too; [many requests at once](15-a-rule-about-every-request.md#many-requests-at-once) are one line from it.

**For a handler of another shape:**

| The handler | The law |
|---|---|
| decides in a transaction, calls, writes | `Sql.keepsThenCalling`, or `Sql.keepsThenCallingNoClock` if its type names no `Clock` |
| goes on after the transaction and calls nobody | `Sql.keepsThenSteps`, or `Sql.keepsThenStepsAt` if it reads the clock |
| is a worker | `Sql.keepsThenWorking`, or `Sql.keepsThenWorkingNoClock` |
| asks the time first, `let now := Clock.now ()`, and gives it to the transaction | the same law, given the proof of the transaction at the time `now` |
| ends with its transaction, in a service where another handler calls | nothing to join: `Sql.keepsWithCalls kept`, or `Sql.keepsAtWithCalls (Sql.keepsWithClock kept)` if it asks the time first |
| gives a value that its route writes, with `Route.serving` | its own law, and in the route's line `Sql.keepsMapAnswerCalling` round it, or `Sql.keepsMapAnswerCallingNoClock` if no handler of the service reads the clock |
| has writes that each keep the rule from any state, the transaction's too | `Sql.StepsCalling` for all of it, with `Sql.StepsCalling.bind` |

`kept` is what was proved of the transaction, `Sql.keeps … (Sql.outcome (() => held guest now))`.

**From the statement to the law.** Find what your theorem is about in the first column. The other columns are what you have:

| The theorem is about | More follows the transaction | A route writes the answer | A proof about `Sql.outcome` | A proof about `Sql.outcomeAt now` |
|---|---|---|---|---|
| `Sql.outcome` | `Sql.keepsThenSteps` | `Sql.keepsMapAnswer` | as it is | |
| `Sql.outcomeAt now` | `Sql.keepsThenStepsAt` | `Sql.keepsMapAnswerAt` | `Sql.keepsWithClock` | as it is |
| `Sql.outcomeCalling now answers` | `Sql.keepsThenCalling` | `Sql.keepsMapAnswerCalling` | `Sql.keepsWithCalls` | `Sql.keepsAtWithCalls` |
| `Sql.workerOutcome now answers` | `Sql.keepsThenWorking` | | | |

The four laws of the last two rows that aren't about `Sql.outcomeAt` have a second one, with a name that ends in `NoClock`. It is for a program that calls and whose own type names no `Clock`, or for a service of such handlers, gone through with `Sql.outcomeCallingNoClock`.

**A worker that goes over a list** has one such job for each item, and each begins with a transaction that decides. Prove the job, and let the round call it for one item after another, outside what is proved ([sql-worker-jobs.sw](../../examples/accept/sql-worker-jobs.sw)):

<!-- snippet: ../../../examples/accept/sql-worker-jobs.sw@offer,round,offerKeeps,neverOverfull -->
```stitchwort
def offer (api: Origin) (guest: Nat): {Client, Clock, Sql Course, Fail} () :=
  let now := Clock.now ()
  tell api (claimed guest now)

def round (api: Origin): {Client, Clock, Sql Course, Fail, IO} () := Waiting.table.all.fetch.forEach (waiting =>
  match Fail.toResult (() => offer api waiting.guest) with
    | Ok _ => ()
    | Err why => IO.printError "guest ${waiting.guest}: ${why}")

theorem offerKeeps ∀ (api: Origin) (guest: Nat) (course: Course) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (before: course.Fits):
    Sql.keeps Course.Fits course way (Sql.workerOutcome now answers (() => offer api guest)) :=
  Sql.keepsThenWorking [next := tell api] (claimedGives course way guest now before) (place _ => tellSteps api place)

theorem neverOverfull ∀ (api: Origin) (course: Course) (turns: List (Sql.Turn Job)) (before: course.Fits):
    let work := (job: Job) => Sql.workerOutcome job.now job.answers (() => offer api job.guest)
    (Sql.mixed work course turns).now.Fits :=
  Sql.everyMixtureKeeps Course.Fits _ course turns
    (job way now kept => offerKeeps api job.guest now way job.now job.answers kept)
    before
```

`turns` is any list of jobs and of the pieces they are done in. So the theorem holds for a round of any length, and for two workers that go over the list at once. The program is better for it too: a job that fails is logged, and the next guest is still asked. The laws for a loop, such as `Sql.WorkerSteps.forEach`, don't fit here. They ask that each write keep the rule from any state, and the write that takes a place doesn't.

What the theorem doesn't say: that a held place is ever paid for. A guest who never pays keeps it, until something gives it up, as [chapter 14](14-a-service-with-a-database.md#something-that-runs-out)'s theatre does with a time.

## What a real API needs

- **Times as a number of seconds**: `@[json.as Json.seconds]` on the field, as `created` has here ([syntax.md](../syntax.md), "Marks: `@[json]`").
- **Words that they may add to**: `@[json.other] Other (word: Text)`, as in `Outcome` ([chapter 6](06-namespaces-and-library.md)). Without it, the day they add a word, every answer with it fails to read. One line more makes the type a column of yours ([chapter 14](14-a-service-with-a-database.md#a-column-of-a-few-words)), so you needn't store a bare `Text`.
- **A number with decimals**, such as a price, a temperature or a coordinate: a type of yours round `Json.Number`, [below](#a-number-with-decimals).
- **`snake_case` names**: `@[json, json.names "snake_case"]` before the type ([chapter 6](06-namespaces-and-library.md)).
- **`retry-after`** on a 429 or a 503 says how long to wait. `problem.retryAfter (Clock.now ())` gives it, whether they send seconds or a date. Put a limit to it, since the number is theirs ([chapter 12](12-write-a-service.md#calling-an-http-api)). A program that may stand still meanwhile puts `Client.waiting` round its calls ([chapter 12](12-write-a-service.md#waiting-for-a-rate-limit)).
- **A form for a body**, as many payment APIs want: `.form` on the path, in place of `.body T` ([chapter 12](12-write-a-service.md#calling-an-http-api)).
- **A list with one item that doesn't read**: `List (Json.Tried T)` keeps the others ([chapter 12](12-write-a-service.md#calling-an-http-api)).
- **A copy of their list in a table of yours**: [below](#copying-their-list-a-page-at-a-time). `table.insertOrChange row` for each item, new or not ([chapter 14](14-a-service-with-a-database.md#writes-and-why-one-is-refused)). Don't save it with `written`, which fails. The values are theirs, and one the database can't hold, such as a number past `bigint`, would end every sync at that item. Ask `write.refused` first, or `match` on the answer, then log the item and go on.
- **Headers of a good answer**, such as a request's number for their support: `Client.callWhole` gives the response too ([chapter 12](12-write-a-service.md#calling-an-http-api)).

### A number with decimals

A `Float` can't be a field of a marked type (`E-MARK-FIELD`), as `24.1` has no exact `Float`. `Json.Number` keeps the digits as they came. Put it in a type of your own, with a codec of three lines ([examples/forecast.sw](examples/forecast.sw)):

<!-- snippet: forecast.sw#decimal -->
```stitchwort
--| Degrees Celsius with the digits that the service sent, such as 24.1.
type Degrees = { sent: Json.Number }

instance Degrees.json: Json.Codec Degrees :=
  Json.Codec.via (degrees => Json.JNumber degrees.sent) (match
    | Json.JNumber sent => Ok { sent }
    | _ => Err "expected a number of degrees")

@[json]
type Forecast = { day: Date, high: Option Degrees }

--| For a person to read.
def Degrees.shown (degrees: Degrees): Text := "${degrees.sent.plain}°C"

--| For arithmetic, exact. `None` for a number such as `1e400`, which nobody's weather is.
def Degrees.exact (degrees: Degrees): Option Rat := Rat.ofText degrees.sent.plain

--| Freezing or colder.
def Degrees.freezes (degrees: Degrees): Bool := degrees.exact.any (exact => exact ≤ 0)
```

`plain` writes the number without an exponent, and `Rat` calculates with it exactly. The `Option` in `exact` is for a number that somebody sends with a huge exponent: `plain` leaves it as `1e400`, which `Rat.ofText` doesn't read, so that nobody makes your program write out 400 zeros.

<!-- snippet: forecast.sw#decimal-tests -->
```stitchwort
def read (text: Text): Option Forecast := (Json.decodeText text).toOption

test "a temperature is read, shown and written back with the digits it came with" :=
  let sent := "{\"day\":\"2027-01-04\",\"high\":-0.5}"
  let forecast := read sent
  forecast.flatMap .high |> .map .shown == Some "-0.5°C"
    ∧ forecast.flatMap .high |> .map .freezes == Some True
    ∧ forecast.map Json.encodeText == Some sent

test "one without decimals, and none at all" :=
  read "{\"day\":\"2027-01-04\",\"high\":7}" |> .flatMap .high |> .map .shown == Some "7°C"
    ∧ read "{\"day\":\"2027-01-04\",\"high\":null}" |> .map (.high.isNone) == Some True
```

For an amount of money, turn it into whole pence at once, as [chapter 12](12-write-a-service.md#calling-an-http-api) does with one that is sent as text.

## Copying their list, a page at a time

A long list comes in pages, and a copy of it should keep each page as it comes: if the tenth fails, nine are saved. `Client.linkedPages` ([chapter 12](12-write-a-service.md#calling-an-http-api)) gives all the pages at once, and stops at a link to an address that isn't under the one you call. Both are in the way here, where we reach the carrier through a proxy and its links name its own host. So take the cursor out of the link, and use it in a call of your own:

<!-- snippet: carrier-list.sw#page -->
```stitchwort
@[json, sql]
type Shipment = { code: Text, status: Text }

def Carrier.shipments: Path (Option Text) := Path.from "shipments" |> .query (Hole.text "cursor")

--| Where their links point. We reach them through a proxy, at another address.
def Carrier.named: Origin := Origin.of "https://panel.carrier.example/api"

--| The cursor in a link of theirs, and nothing else of it: the link's own host is never called.
def Carrier.cursorIn (link: Text): Option Text :=
  let (_, query, _) <- Carrier.named.follow link
  query.lookup "cursor"

--| A page of the list, and the cursor of the next.
def Carrier.page (proxy: Origin) (cursor: Option Text): {Client} Result (List Shipment, Option Text) Problem :=
  let response <- Client.callWhole Get proxy Carrier.shipments cursor
  let shipments <- Client.reads "GET shipments" response (List Shipment)
  let broken := (why: Text) =>
    Misread { asked = "GET shipments", status = Some response.status, why, shown = "the link header" }
  match response.nextLink with
    | Ok None => Ok (shipments, None)
    | Ok (Some link) =>
      match Carrier.cursorIn link with
        | Some next => Ok (shipments, Some next)
        | None => Err (broken "a next page with no cursor of theirs")
    | Err why => Err (broken why)
```

`origin.follow link` reads an address under `origin`, and gives `None` for any other. The program still calls only the proxy, whatever the link says.

`Client.pages` asks for the pages in turn, and what it is given to ask with may do more than ask. Here it saves the page too, and passes on what couldn't be saved in place of the page's items:

<!-- snippet: carrier-list.sw#copy -->
```stitchwort
type Shop = { shipments: List Shipment }

def Shipments.table: Sql.Table Shop Shipment := Sql.table .shipments (key := .code)

--| Saves a shipment, new or not; or says why it can't be kept.
def kept (shipment: Shipment): {Sql Shop, Fail} Option Text := match (Shipments.table.insertOrChange shipment).save with
  | Ok _ => None
  | Err clash => Some "${shipment.code}: ${clash}"

--| Copies the whole list, each page saved before the next is asked for. What it gives is what couldn't be kept.
def copied (proxy: Origin): {Client, Sql Shop, Fail} Result (List Text) (Http.Unfinished Text) :=
  Client.pages
    (most := 100)
    (cursor =>
      match Carrier.page proxy cursor with
        | Ok (shipments, next) => Ok (shipments.filterMap kept, next)
        | Err problem => Err problem)
    (.fst)
    (.snd)
```

No transaction goes round it, since a call can't be in one. If it breaks off, run it again: a shipment that is there already is written over with the same values.

### A client of a service that calls out

The desk has a program that calls ours, and ours calls the carrier. A test of the desk's program needs both, but a program can have only one `Client` at a time. So answer our own calls inside the answer to the desk's:

<!-- snippet: carrier-list.sw#service -->
```stitchwort
--| The service's one call: copy the list now.
def Desk.copy: Endpoint () (List Text) := Endpoint.on Post (Path.from "copy").path (List Text)

def respond (proxy: Origin) (request: Request): {Client, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.serving Desk.copy (() =>
        match copied proxy with
          | Ok lost => lost
          | Err _ => Http.refuse Status.serviceUnavailable "not_copied" "the carrier's list broke off")
    ]
    request
```

<!-- snippet: carrier-list.sw#tests -->
```stitchwort
def proxy: Origin := Origin.of "http://127.0.0.1:9000"

--| The carrier: two pages, the first with the link as its manual shows it. `down` is a carrier that fails at the second.
def carrier (down: Bool): Client.Answers := count _ =>
  let page := (code: Text) => Http.okText "application/json" "[{\"code\":\"${code}\",\"status\":\"announced\"}]"
  match count with
    | 0 => Ok ((page "A1").withHeader "link" "<https://panel.carrier.example/api/shipments?cursor=p2>; rel=\"next\"")
    | _ => if down then Err (Unanswered.NoAnswer "5 s") else Ok (page "B2")

--| The desk's own call, answered by our service, with the shop as it is afterwards.
def atDesk (answers: Client.Answers): (Shop, Result (List Text) Problem) := Sql.onModel { shipments = [] } Kept (() =>
  Client.answeredBy (request => Client.given answers (() => Http.answer (respond proxy) request)) (() =>
    Desk.copy.call (Origin.of "http://shop.internal") ()))

test "both pages are saved, and the desk is told that nothing was lost" :=
  let (shop, told) := atDesk (carrier (down := False))
  (shop.shipments.map (.code)).sort == ["A1", "B2"] ∧ told.toOption == Some []

test "the page before the one that failed is saved" :=
  let (shop, told) := atDesk (carrier (down := True))
  shop.shipments.map (.code) == ["A1"] ∧ told.isErr
```

Outermost is `Client.answeredBy`, for the desk's call. Its function runs our service on the request, with `Client.given` round it for the calls that the service makes. `Client.given` begins again at the first answer with each request of the desk's.

## What isn't there

- **The customer's own second try.** Who presses the button twice places two orders, and pays for both. Let the page send a number of its own with the order, and give the table a `unique` constraint on it ([chapter 14](14-a-service-with-a-database.md#a-column-that-may-be-null-and-a-unique-one)).
- **`https`.** Calls go to `http` addresses only so far, so a real payment API has to be reached through a proxy beside the program that adds TLS. Keep the two on one machine: what goes between them can be read.
- **Refunds.** They are the same three steps, with a table of their own.
