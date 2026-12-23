-- Chapter 8: a service without a network.
import Std (Bytes, Fail, Http, Json, List, Nat, Option, Result, SafeNat, Text, Throw)
import Std.Http (ApiError, Request, Response, Status)
import Std.Http.Method (Get, Post)
import Std.Http.Reading (Refused)

-- begin service
def total (numbers: List SafeNat): {Fail} SafeNat :=
  (SafeNat.ofNat (numbers.map (.toNat) |> .sum)).orFail "the total is too large to send"

def routes (request: Request): {Throw ApiError, Fail} Response := match (request.method, request.path) with
  | (Post, ["totals"]) => Http.ok (total (request.json (List SafeNat)))
  | (Get, ["greetings", name]) =>
    if name.length > 20 then Http.refuse Status.unprocessable "name_too_long" "a name has at most 20 letters"
    Http.ok "hello, ${name}"
  | _ => Http.refuse Status.notFound "no_such_route" "nothing here"
-- end service

-- begin service-tests
test "a total" := (Http.answer routes (Http.Test.post "/totals" ([1, 2, 3]: List SafeNat))).json SafeNat == Ok 6
test "a greeting" := Http.answer routes (Http.Test.get "/greetings/ada") == Http.ok "hello, ada"
test "each ending has its status" :=
  [
    Http.Test.get "/greetings/ada",
    Http.Test.get "/greetings/a-name-of-far-too-many-letters",
    Http.Test.get "/nowhere",
    Http.Test.postText "/totals" "[1, 2,",
    Http.Test.post "/totals" ([9007199254740991, 1]: List SafeNat)
  ].map
    (request => (Http.answer routes request).status.code)
    == [200, 422, 404, 400, 500]
test "a refusal's body" :=
  (Http.answer routes (Http.Test.get "/nowhere")).body.toText
    == Some "{\"code\":\"no_such_route\",\"message\":\"nothing here\",\"details\":{}}"
test "a failure's reason is beside the answer, not in it" :=
  let outcome := Http.outcome routes (Http.Test.post "/totals" ([9007199254740991, 1]: List SafeNat))
  (outcome.failure, outcome.response == Http.Response.failed) == (Some "the total is too large to send", True)
-- end service-tests

-- begin service-bytes
test "the same service, through its bytes" :=
  (Http.Test.overBytes (Http.answer routes) "GET /greetings/ada HTTP/1.1\r\nHost: example.com\r\n\r\n".utf8).toText
    == Some "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 12\r\n\r\n\"hello, ada\""
test "a request with two lengths is refused" :=
  match (Http.read
      "POST /totals HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\nContent-Length: 7\r\n\r\n[1,2]".utf8).fst with
    | Refused refusal => refusal.status.code == 400
    | _ => False
-- end service-bytes
