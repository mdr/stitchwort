import Http.Method (Get, Head, Post, Put, Options)

--| `Http.RateLimit`: waiting where an API says that it has been asked too
--| often, and sending the call again. Nothing waits unless the program puts
--| [`Http.Client.waiting`] round its calls and says by which rule:
--|
--|     Client.waiting tracker (RateLimit.retryAfter.or (RateLimit.after (Duration.ofSeconds 2))) (() =>
--|       Client.linkedPages (most := 20) tracker Tracker.issues name (List Issue) id (within := Duration.ofMinutes 2))
--|
--| It is a handler round [`Http.Client.send`], so it sees every call made
--| inside, one for a page in the middle of a list too: the pages go on from
--| where they were.
-- (docs/proposals/http-client.md §6.2; SW-8694)

--| How long an API's refusal asks to be left alone, given the time now, or
--| `None` for an answer that says nothing of a limit, which is then the
--| call's answer. [`Http.RateLimit.retryAfter`], [`Http.RateLimit.resetAt`]
--| and [`Http.RateLimit.after`] are rules, [`Http.RateLimit.or`] joins two,
--| and one of your own is a function:
--| `{ wait = response now => if … then Some … else None }`.
type Http.RateLimit = { wait: Http.Response → Instant → Option Duration }

--| Whether a status is one that APIs refuse a call with for a rate limit:
--| 429, too many requests (RFC 6585 §4), or 403, which GitHub gives too.
def Http.RateLimit.refuses (status: Http.Status): Bool :=
  status == Http.Status.tooManyRequests ∨ status == Http.Status.forbidden

--| A 429 or a 403 with a `retry-after`, a number of seconds or a date
--| ([`Http.Response.retryAfter`]).
def Http.RateLimit.retryAfter: Http.RateLimit :=
  { wait = response now => if Http.RateLimit.refuses response.status then response.retryAfter now else None }

--| A 429 or a 403 whose header `left` says that no calls are left, `0`, and
--| whose header `reset` when there will be more, in seconds since 1970. A
--| moment that has gone by is no wait at all. GitHub's rule is
--| `RateLimit.retryAfter.or (RateLimit.resetAt (left := "x-ratelimit-remaining") (reset := "x-ratelimit-reset"))`.
-- https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api, "Exceeding the rate limit",
-- read 26 December 2026: `retry-after` first, then the reset time where `x-ratelimit-remaining` is 0.
def Http.RateLimit.resetAt (left reset: Text): Http.RateLimit := {
  wait = response now =>
    if Http.RateLimit.refuses response.status ∧ response.headers.get left == Some "0" then
      (response.headers.get reset).flatMap .toNat |> .map (seconds => (Instant.ofSeconds seconds.toInt).since now)
    else None
}

--| Any 429, and this long, whatever it says: for an API that doesn't say how
--| long, or after another rule, for the answers that don't.
def Http.RateLimit.after (wait: Duration): Http.RateLimit :=
  { wait = response _ => if response.status == Http.Status.tooManyRequests then Some wait else None }

--| What the first rule says, or the second where the first says nothing.
def Http.RateLimit.or (first second: Http.RateLimit): Http.RateLimit :=
  { wait = response now => (first.wait response now).orElse (second.wait response now) }

--| Whether doing what the method asks twice is the same as doing it once:
--| `GET`, `HEAD`, `OPTIONS`, `PUT` and `DELETE` (RFC 9110 §9.2.2). A method
--| the library has no name for isn't known to be.
def Http.Method.isIdempotent: (method: Http.Method) → Bool := matches | Get | Head | Options | Put | Http.Method.Delete

--| Whether the call may be sent again after this answer, whatever a rule
--| says: after a 4xx, which refuses the call and does nothing, and after a
--| 5xx only if the method is one that may be done twice
--| ([`Http.Method.isIdempotent`]), since the other side may have got half-way.
--| Never after a success or a redirect.
def Http.Call.mayRepeat (call: Http.Call) (response: Http.Response): Bool :=
  let code := response.status.code
  400 ≤ code ∧ (code < 500 ∨ call.request.method.isIdempotent)

--| Sends the call, and again after each answer that `limit` has a wait for,
--| `most` times more at most, while [`Clock.elapsed`] is under `deadline`, in
--| microseconds.
def Http.Client.sendWaiting (limit: Http.RateLimit) (longest: Duration) (deadline: Nat) (call: Http.Call):
    (most: Nat) → {Http.Client, Clock} Result Http.Response Http.Unanswered
  | 0 => Http.Client.send call
  | Succ more =>
    let answer := Http.Client.send call
    let asked := match answer with
      | Ok response if call.mayRepeat response => limit.wait response (Clock.now ())
      | _ => None
    match asked with
      | None => answer
      | Some wait =>
        let left := () => deadline - (Clock.elapsed ()).toMicros
        if longest < wait ∨ left() ≤ wait.toMicros then answer
        else
          Clock.pause wait
          let within := Duration.ofMicros (left())
          -- The pause may have been longer than asked.
          if within.toMicros == 0 then answer else Http.Client.sendWaiting limit longest deadline { call | within } more

--| Runs `prog`, and where an answer from `to` is a refusal that `limit` has
--| a wait for, waits that long and sends the call again, with all that was
--| on it. A call to another origin is passed on as it is.
--|
--| - `(most := 3)`: how often one call is sent again, 3 unless it is given.
--| - `(longest := Duration.ofMinutes 1)`: the longest single wait, a minute
--|   unless it is given.
--| - **The call's own `within` holds for all of it**, the waits too, so give a
--|   call that may wait more than the usual 5 seconds:
--|   `(within := Duration.ofMinutes 2)`. For pages it is each page's.
--|
--| A wait that is longer than either is not begun, and the refusal is the
--| answer, at once: `problem.retryAfter` says how long it asked for. So it is
--| after the last try.
--|
--| For one limit on many calls put [`Http.Client.allWithin`] inside,
--| `Client.waiting tracker limit (() => Client.allWithin total (() => …))`:
--| then a wait that wouldn't fit is not begun. The other way round the limit
--| holds as well, but a wait may use up what is left of it.
--|
--| **What is sent again** is a call that was refused, a 4xx, and so not acted
--| on. After a 5xx the other side may have acted, and the rule is asked only
--| for a method that may be done twice ([`Http.Call.mayRepeat`]). After no
--| answer at all, nothing is sent again.
def Http.Client.waiting (to: Http.Origin) (limit: Http.RateLimit) (most: Nat := 3)
    (longest: Duration := Duration.ofMinutes 1) (prog: () → {Http.Client, Clock | e} a):
    {Http.Client, Clock | e} a :=
  handle prog() with
    | return result => result
    | Http.Client.send call, resume =>
      if call.to != to then resume (Http.Client.send call)
      else
        let deadline := (Clock.elapsed ()).toMicros + call.within.toMicros
        resume (Http.Client.sendWaiting limit longest deadline call most)

--| A `POST` is never sent again after an answer that isn't a 4xx, whatever
--| the rule.
theorem Http.Call.postOnce ∀ (call: Http.Call) (response: Http.Response)
    (post: call.request.method = Post)
    (other: response.status.code < 400 ∨ 500 ≤ response.status.code):
    call.mayRepeat response = False :=
  rewrite post then cases then arithmetic

--| What `prog` made of `answers`, one for each sending in turn and the last
--| one ever after; and of each sending, the milliseconds gone before it,
--| its address and its time limit in milliseconds.
def Http.Tests.RateLimit.told (answers: List Http.Response) (prog: () → {Http.Client, Clock} a):
    (List (Nat, Text, Nat), a) :=
  Emit.toList (() =>
    Clock.fixed (Instant.ofSeconds 1000) (() =>
      let run: List Http.Response → {Clock, Emit (Nat, Text, Nat)} a :=
        handle prog() with
          | return result => _ => result
          | Http.Client.send call, resume => left =>
            Emit.emit (
              (Clock.elapsed ()).toMillis,
              Http.Link.text { segments = call.request.path, query = call.request.query },
              call.within.toMillis
            )
            match left with
              | [] => resume (Ok (Http.Response.empty Http.Status.notFound)) []
              | [last] => resume (Ok last) [last]
              | [answer, ..rest] => resume (Ok answer) rest
      run answers))

def Http.Tests.RateLimit.limited (status: Http.Status) (headers: List (Text, Text)): Http.Response :=
  { Http.Response.empty status |
    headers = { entries = headers.filterMap ((name, value) => Http.Header.parse name value) }
  }

def Http.Tests.RateLimit.github: Http.RateLimit :=
  Http.RateLimit.retryAfter.or (Http.RateLimit.resetAt (left := "x-ratelimit-remaining") (reset := "x-ratelimit-reset"))

--| A call with a minute for all of it, under a rule.
def Http.Tests.RateLimit.asked (limit: Http.RateLimit) (method: Http.Method) (): {Http.Client, Clock} Text :=
  let api := Http.Tests.Client.api
  let call := () => Http.Client.callWhole method api (Http.Path.from "a").path () (within := Duration.ofMinutes 1)
  match Http.Client.waiting api limit call with
    | Ok response => "${response.status}"
    | Err problem => problem.describe

test "Http.Client.waiting: waits as long as the refusal says, and what is left of the call's time is the next one's" :=
  let refused := Http.Tests.RateLimit.limited Http.Status.tooManyRequests [("retry-after", "7")]
  Http.Tests.RateLimit.told
    [refused, refused, Http.noContent]
    (Http.Tests.RateLimit.asked Http.RateLimit.retryAfter Post)
    == ([(0, "/a", 60000), (7000, "/a", 53000), (14000, "/a", 46000)], "204")

test "Http.Client.waiting: gives up after three waits, and before a wait that is too long or past the call's time" :=
  let ran := (seconds: Text) =>
    let (sent, said) :=
      Http.Tests.RateLimit.told
        [Http.Tests.RateLimit.limited Http.Status.tooManyRequests [("retry-after", seconds)]]
        (Http.Tests.RateLimit.asked Http.RateLimit.retryAfter Get)
    (sent.map (.fst), said)
  let refused := "GET https://api.example.com/v2/a: refused, 429"
  [ran "1", ran "0", ran "25", ran "60", ran "61", ran "99999999999999999999"]
    == [
      ([0, 1000, 2000, 3000], refused),
      ([0, 0, 0, 0], refused),
      ([0, 25000, 50000], refused),
      ([0], refused),
      ([0], refused),
      ([0], refused)
    ]

test "Http.RateLimit: each rule, on a 429, GitHub's 403, a 403 of another kind and one that is no limit" :=
  let now := Instant.ofSeconds 1000
  let says := (limit: Http.RateLimit) (status: Http.Status) (headers: List (Text, Text)) =>
    (limit.wait (Http.Tests.RateLimit.limited status headers) now).map (.toSeconds)
  let github := says Http.Tests.RateLimit.github
  let reset := (left at: Text) => [("x-ratelimit-remaining", left), ("x-ratelimit-reset", at)]
  let usual := says (Http.RateLimit.retryAfter.or (Http.RateLimit.after (Duration.ofSeconds 2)))
  [
    github Http.Status.forbidden (reset "0" "1030"),
    github Http.Status.tooManyRequests [("retry-after", "5"), ..reset "0" "1030"],
    github Http.Status.forbidden (reset "0" "900"),
    github Http.Status.forbidden (reset "12" "1030"),
    github Http.Status.forbidden (reset "0" "soon"),
    github Http.Status.forbidden [],
    github Http.Status.ok (reset "0" "1030"),
    usual Http.Status.tooManyRequests [("retry-after", "5")],
    usual Http.Status.tooManyRequests [],
    usual Http.Status.forbidden []
  ]
    == [Some 30, Some 5, Some 0, None, None, None, None, Some 5, Some 2, None]

test "Http.Client.waiting: after a 5xx only a method that may be done twice is sent again, whatever the rule says" :=
  let always: Http.RateLimit := { wait = _ _ => Some (Duration.ofSeconds 1) }
  let sendings := (method: Http.Method) (status: Http.Status) =>
    (Http.Tests.RateLimit.told [Http.Response.empty status] (Http.Tests.RateLimit.asked always method)).fst.length
  [Get, Put, Http.Method.Delete, Post, Http.Method.Patch, Http.Method.Other "LOCK"].map (method =>
    [Http.Status.ok, Http.Status.tooManyRequests, Http.Status.serviceUnavailable].map (sendings method))
    == [[1, 4, 4], [1, 4, 4], [1, 4, 4], [1, 4, 1], [1, 4, 1], [1, 4, 1]]

test "Http.Client.waiting: no answer is not sent again, and neither is a call to another origin" :=
  let limited := Http.Tests.RateLimit.limited Http.Status.tooManyRequests [("retry-after", "1")]
  let elsewhere := () =>
    Http.Client.waiting (Http.Origin.of "https://other.example") Http.RateLimit.retryAfter (() =>
      Http.Client.callWhole Get Http.Tests.Client.api (Http.Path.from "a").path () |> .isOk)
  let silent := Clock.fixed (Instant.ofSeconds 0) (() =>
    let said :=
      Http.Client.failing
        (Http.Unanswered.NoAnswer "silence")
        (Http.Tests.RateLimit.asked Http.RateLimit.retryAfter Get)
    (said, (Clock.elapsed ()).toMillis))
  (Http.Tests.RateLimit.told [limited, Http.noContent] elsewhere).fst.length == 1
    ∧ silent == ("GET https://api.example.com/v2/a: no answer: silence", 0)

--| Two pages, linked, the second refused once.
def Http.Tests.RateLimit.pages: List Http.Response := [
  { Http.ok ["a", "b"] | headers = { entries = [Http.Header.of "link" "</v2/items?page=2>; rel=next"] } },
  Http.Tests.RateLimit.limited Http.Status.tooManyRequests [("retry-after", "7")],
  Http.ok ["c"]
]

def Http.Tests.RateLimit.items (): {Http.Client} Text :=
  let read :=
    Http.Client.linkedPages
      (most := 5)
      Http.Tests.Client.api
      (Http.Path.from "items").path
      ()
      (List Text)
      id
      (within := Duration.ofSeconds 20)
  match read with
    | Ok items => items.joinWith ", "
    | Err unfinished => unfinished.describe

test "Http.Client.waiting: a page refused in the middle is asked for again, and none before it" :=
  Http.Tests.RateLimit.told Http.Tests.RateLimit.pages (() =>
    Http.Client.waiting Http.Tests.Client.api Http.RateLimit.retryAfter Http.Tests.RateLimit.items)
    == ([(0, "/items", 20000), (0, "/items?page=2", 20000), (7000, "/items?page=2", 13000)], "a, b, c")

test "Http.Client.waiting: never past a limit for all the pages, whichever of the two is inside" :=
  let total := Duration.ofSeconds 5
  let ran := (prog: () → {Http.Client, Clock} Text) =>
    let timed := () =>
      let said := prog()
      (said, (Clock.elapsed ()).toMillis)
    let (sent, said) := Http.Tests.RateLimit.told Http.Tests.RateLimit.pages timed
    (sent.map (.fst), said)
  let api := Http.Tests.Client.api
  let limit := Http.RateLimit.retryAfter
  [
    ran (() => Http.Client.waiting api limit (() => Http.Client.allWithin total Http.Tests.RateLimit.items)),
    ran (() => Http.Client.allWithin total (() => Http.Client.waiting api limit Http.Tests.RateLimit.items))
  ]
    == [
      ([0, 0], ("GET https://api.example.com/v2/items?page=***: refused, 429 (after 2 items)", 0)),
      (
        [0, 0],
        (
          "GET https://api.example.com/v2/items?page=***: not sent: the 5000 ms for all the calls together had gone (after 2 items)",
          5000
        )
      )
    ]

test "Http.Client.waiting: over the network, a form refused once and then taken, each on a connection of its own" :=
  let api := Http.Origin.of "http://a.example/v1"
  let says := (text: Text) => [Net.Step.Says text.utf8]
  let refund := () =>
    Http.Client.waiting api Http.RateLimit.retryAfter (() =>
      Http.Client.call Post api
        (Http.Path.from "refunds" |> .form)
        [("charge", "ch 1")]
        Text
        (within := Duration.ofSeconds 9))
  let ((answer, peers), waited) := Clock.fixed (Instant.ofSeconds 0) (() =>
    let ran :=
      Net.scriptedTimed Net.Faults.none
        [
          says "HTTP/1.1 429 Too Many Requests\r\nretry-after: 3\r\ncontent-length: 0\r\n\r\n",
          says "HTTP/1.1 200 OK\r\ncontent-length: 4\r\n\r\n\"re\""
        ]
        (() => Http.Client.overNet refund)
    (ran, (Clock.elapsed ()).toSeconds))
  (answer.toOption, waited) == (Some "re", 3)
    ∧ peers.map (peer =>
      (peer.heard.startsWith "POST /v1/refunds HTTP/1.1\r\n"
        ∧ peer.heard.contains "content-type: application/x-www-form-urlencoded\r\n"
        ∧ peer.heard.endsWith "\r\n\r\ncharge=ch+1"))
      == [True, True]
