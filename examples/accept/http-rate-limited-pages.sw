-- `Http.Client.waiting` in the middle of a list in pages, with one item in
-- it that doesn't read, over a scripted network: the refused page is asked
-- for again once GitHub's reset time has come, the good items are kept, and
-- the bad one is named by its place in the whole list. Then a form is sent.
-- (docs/guide, chapter 12, "Waiting for a rate limit"; SW-8694)
import Std (Clock, Duration, Http, Instant, Json, List, Net, SafeNat, Text, id)
import Std.Http (Client, Origin, Path, RateLimit)
import Std.Http.Method (Post)

@[json]
type Issue = { number: SafeNat, title: Text }

def api: Origin := Origin.of "http://api.example"

def limit: RateLimit :=
  RateLimit.retryAfter.or (RateLimit.resetAt (left := "x-ratelimit-remaining") (reset := "x-ratelimit-reset"))

def report (): {Client, Clock} List Text := Client.waiting api limit (() =>
  let read :=
    Client.linkedPages
      (most := 5)
      api
      (Path.from "issues").path
      ()
      (List (Json.Tried Issue))
      id
      (within := Duration.ofMinutes 1)
  match read with
    | Ok items =>
      let { good, bad } := Json.sift items
      good.map (.title) ++ bad.map (.describe)
    | Err unfinished => [unfinished.describe])

test "waits thirty seconds for the second page, and keeps what reads" :=
  let says := (head body: Text) =>
    [Net.Step.Says "HTTP/1.1 ${head}\r\ncontent-length: ${body.length}\r\n\r\n${body}".utf8]
  let peers := [
    says "200 OK\r\nlink: </issues?page=2>; rel=next" "[{\"number\":1,\"title\":\"a\"},{\"number\":2}]",
    says "403 Forbidden\r\nx-ratelimit-remaining: 0\r\nx-ratelimit-reset: 1030" "",
    says "200 OK" "[{\"number\":3,\"title\":\"c\"}]"
  ]
  let ((lines, callers), waited) := Clock.fixed (Instant.ofSeconds 1000) (() =>
    let ran := Net.scriptedTimed Net.Faults.none peers (() => Client.overNet report)
    (ran, Clock.elapsed ()))
  lines == ["a", "c", "[1]: missing field \"title\""]
    ∧ waited == Duration.ofSeconds 30
    ∧ callers.map (caller => (caller.heard.split '\r').head)
      == ["GET /issues HTTP/1.1", "GET /issues?page=2 HTTP/1.1", "GET /issues?page=2 HTTP/1.1"]

test "a form's fields, one name with brackets and one twice" :=
  let form := Path.from "refunds" |> .form
  let respond := (request: Http.Request) => Http.okText "application/json" (Json.encodeText request.body.toTextLossy)
  let sent := () =>
    Client.call Post api form [("metadata[case]", "a&b"), ("expand[]", "charge"), ("expand[]", "x y")] Text
  (Client.answeredBy respond sent).toOption == Some "metadata%5Bcase%5D=a%26b&expand%5B%5D=charge&expand%5B%5D=x+y"
