import Http.Method (Get, Head, Post, Put, Patch, Options)

--| `Http`: the values of a service that takes requests and gives responses,
--| with no network in them. A service is a function from a request to a
--| response that may refuse by throwing an [`Http.ApiError`]:
--|
--|   import Std (Http, Throw)
--|   import Std.Http.Method (Get, Post)
--|
--|   -- … the program's own `Ask`, `Quote`, `quote` and `zoneRate`
--|
--|   def routes (request: Http.Request): {Throw Http.ApiError} Http.Response :=
--|     match (request.method, request.path) with
--|       | (Post, ["quotes"]) => Http.ok (quote (request.json Ask))
--|       | (Get, ["zones", id]) => Http.ok (zoneRate id)
--|       | _ => Http.refuse Http.Status.notFound "no_such_route" "nothing here"
--|
--|   test "a quote" :=
--|     Http.answer routes (Http.Test.post "/quotes" ({ postcode = "IV27 4AA", grams = 1000 }: Ask))
--|       == Http.ok ({ pence = 320 }: Quote)
--|
--| [`Http.answer`] is what a server runs for each request, and what a test
--| calls: the thrown refusal becomes its response, and a failure nobody
--| meant (`Fail`) becomes a 500 that doesn't say why.
--|
--| Every name here is under `Http.`; an `import Std.Http (Request, Response)`
--| shortens the ones a file uses, and `import Std.Http.Method (Get, Post)`
--| brings the methods for a `match`.
--|
--| What isn't here: reading a request from bytes or writing a response to
--| them, and sockets. A route table of any kind is a function of the type
--| above; [`Http.Routes`] is the library's, a list of routes.
-- (docs/proposals/http.md §4, docs/proposals/first-service.md)

--| A request's method. `Other` holds a method this type doesn't name, as it
--| was sent.
type Http.Method =
  | Get
  | Head
  | Post
  | Put
  | Patch
  | Delete
  | Options
  | Other (token: Text)

--| The method as it is written in a request: `GET`.
def Http.Method.name: (method: Http.Method) → Text
  | Get => "GET"
  | Head => "HEAD"
  | Post => "POST"
  | Put => "PUT"
  | Patch => "PATCH"
  | Http.Method.Delete => "DELETE"
  | Options => "OPTIONS"
  | Http.Method.Other token => token

--| The status of a finished response: 200 to 599. The 1xx statuses are a
--| server's own business and aren't values of this type. `==` compares the
--| codes.
type Http.Status = { code: Nat, final: 200 ≤ code ∧ code ≤ 599 }

--| The status with this code: `Http.Status.of 418`. A literal is checked
--| when compiled; [`Http.Status.parse`] is for a number made at run time.
def Http.Status.of (code: Nat) [auto final: 200 ≤ code ∧ code ≤ 599]: Http.Status := { code, final }

--| The status with this code, if it is from 200 to 599.
def Http.Status.parse (code: Nat): Option Http.Status :=
  if final: 200 ≤ code ∧ code ≤ 599 then Some { code, final } else None

--| Two statuses with the same code are equal.
theorem Http.Status.ext ∀ (a b: Http.Status) (same: a.code = b.code): a = b := match a, b with
  | { code = x, final = p }, { code = y, final = q } =>
    let step :=
      J
        (y' e' => ∀ (q': 200 ≤ y' ∧ y' ≤ 599) => ({ code = x, final = p }: Http.Status) = { code = y', final = q' })
        (q' =>
          J
            (r e'' => ({ code = x, final = p }: Http.Status) = { code = x, final = r })
            byComputing
            (Prop.irrel (200 ≤ x ∧ x ≤ 599) p q'))
        same
    step q

--| The code: `"${status}"` is `404`.
instance Http.Status.instShow: Show Http.Status := Show.fromText (status => Nat.toText status.code)

--| 200.
def Http.Status.ok: Http.Status := Http.Status.of 200

--| 201.
def Http.Status.created: Http.Status := Http.Status.of 201

--| 202: taken on, and not done yet.
def Http.Status.accepted: Http.Status := Http.Status.of 202

--| 204.
def Http.Status.noContent: Http.Status := Http.Status.of 204

--| 400.
def Http.Status.badRequest: Http.Status := Http.Status.of 400

--| 401.
def Http.Status.unauthorized: Http.Status := Http.Status.of 401

--| 402. HTTP leaves its meaning open (RFC 9110 §15.5.3); payment APIs
--| answer it for a payment that was declined.
def Http.Status.paymentRequired: Http.Status := Http.Status.of 402

--| 403.
def Http.Status.forbidden: Http.Status := Http.Status.of 403

--| 404.
def Http.Status.notFound: Http.Status := Http.Status.of 404

--| 405.
def Http.Status.methodNotAllowed: Http.Status := Http.Status.of 405

--| 409.
def Http.Status.conflict: Http.Status := Http.Status.of 409

--| 410: it was here, and won't be again.
def Http.Status.gone: Http.Status := Http.Status.of 410

--| 422.
def Http.Status.unprocessable: Http.Status := Http.Status.of 422

--| 429.
def Http.Status.tooManyRequests: Http.Status := Http.Status.of 429

--| 500.
def Http.Status.internalError: Http.Status := Http.Status.of 500

--| 501.
def Http.Status.notImplemented: Http.Status := Http.Status.of 501

--| 502: a server this one asked gave an answer it couldn't use.
def Http.Status.badGateway: Http.Status := Http.Status.of 502

--| 503: the service can't answer now, as when something it calls is down.
def Http.Status.serviceUnavailable: Http.Status := Http.Status.of 503

--| 504: a server this one asked didn't answer in time.
def Http.Status.gatewayTimeout: Http.Status := Http.Status.of 504

--| Whether an answer with this status says that asking again later may go
--| better: 408, 429 and each 5xx but 501 and 505, by which a server says that
--| it can't do this at all. [`Http.Problem.isOutage`] is for all that can go
--| wrong with a call.
def Http.Status.isOutage (status: Http.Status): Bool :=
  status.code == 408 ∨ status.code == 429 ∨ (500 ≤ status.code ∧ status.code ≠ 501 ∧ status.code ≠ 505)

--| Whether the character with this code may be in a header's name: a
--| lower-case letter, a digit or one of ``!#$%&'*+-.^_`|~`` (RFC 9110
--| §5.6.2's token characters, without the capitals).
def Http.Header.tokenChar (code: Nat): Bool :=
  (97 ≤ code ∧ code ≤ 122)
    ∨ (48 ≤ code ∧ code ≤ 57)
    ∨ code == 33
    ∨ (35 ≤ code ∧ code ≤ 39)
    ∨ code == 42
    ∨ code == 43
    ∨ code == 45
    ∨ code == 46
    ∨ (94 ≤ code ∧ code ≤ 96)
    ∨ code == 124
    ∨ code == 126

--| Whether `name` and `value` can be a header: the name is a token with
--| no capital (RFC 9110 §5.1: one or more letters, digits and
--| ``!#$%&'*+-.^_`|~``), and the value has no control character but a
--| tab. So neither holds a line end, and a
--| header can't start a second header or a body.
def Http.Header.fine (name value: Text): Bool :=
  name != ""
    ∧ name.all (char => Http.Header.tokenChar char.toNat)
    ∧ value.all (char => (32 ≤ char.toNat ∧ char.toNat ≠ 127) ∨ char == '\t')

--| One header: a lower-case name and a value, with the proof that neither
--| can break out of its line ([`Http.Header.fine`]). One that is `secret`
--| prints its value as `***`: [`Http.Request.withKey`] makes them, for a key
--| under a name that only the program knows to be a key's. `==` compares the
--| names, the values and whether they are secret.
type Http.Header = {
  name: Text,
  value: Text,
  clean: Http.Header.fine name value = True,
  secret: Bool := False
}

--| The header, from literals: `Http.Header.of "content-type" "text/plain"`.
--| Text that isn't fine doesn't compile; for text made at run time,
--| [`Http.Header.parse`].
def Http.Header.of (name value: Text) [auto clean: Http.Header.fine name value = True]: Http.Header :=
  { name, value, clean }

--| The header with this name, lower-cased, and this value, or `None` if
--| either could break out of its line: where text from a request, or any
--| text made at run time, is checked before it can be a header.
def Http.Header.parse (name value: Text): Option Http.Header :=
  if clean: Http.Header.fine name.toAsciiLower value = True then Some { name = name.toAsciiLower, value, clean }
  else None

--| Two headers with the same name and value are equal, where both are secret
--| or neither is.
theorem Http.Header.ext ∀ (a b: Http.Header)
    (sameName: a.name = b.name)
    (sameValue: a.value = b.value)
    (sameSecret: a.secret = b.secret):
    a = b :=
  match a, b with
    | { name = n, value = v, clean = p, secret = s }, { name = n2, value = v2, clean = q, secret = s2 } =>
      let step :=
        J
          (n' e' =>
            ∀ (v': Text) (ev: v = v') (q': Http.Header.fine n' v' = True) => ({
              name = n,
              value = v,
              clean = p,
              secret = s
            }: Http.Header)
              = { name = n', value = v', clean = q', secret = s })
          (v' ev q' =>
            let inner :=
              J
                (v'' e'' =>
                  ∀ (q'': Http.Header.fine n v'' = True) => ({
                    name = n,
                    value = v,
                    clean = p,
                    secret = s
                  }: Http.Header)
                    = { name = n, value = v'', clean = q'', secret = s })
                (q'' =>
                  J
                    (r e''' =>
                      ({ name = n, value = v, clean = p, secret = s }: Http.Header)
                        = { name = n, value = v, clean = r, secret = s })
                    byComputing
                    (Prop.irrel (Http.Header.fine n v = True) p q''))
                ev
            inner q')
          sameName
      Eq.trans
        (step v2 sameValue q)
        (Eq.cong (secret => ({ name = n2, value = v2, clean = q, secret }: Http.Header)) sameSecret)

--| Whether a header of this name carries what signs a caller in, in any
--| case: `authorization`, `proxy-authorization`, `cookie`, `set-cookie`, and
--| the names that many APIs give a key of their own, `x-api-key`, `api-key`
--| and `x-auth-token`. Such a header's value prints as `***`.
def Http.Header.signsIn (name: Text): Bool :=
  name.toAsciiLower ∈ ["authorization", "proxy-authorization", "cookie", "set-cookie", "x-api-key", "api-key",
    "x-auth-token"]

--| As it is written, `content-type: text/plain`, except that a header that
--| is `secret` or signs a caller in ([`Http.Header.signsIn`]) prints as `authorization:
--| ***`. So a printed request or response, in a log line or a failed test,
--| never shows a token. `==` still compares the real values, and a test that
--| needs one reads it with `headers.get`.
instance Http.Header.instShow: Show Http.Header := Show.fromText (header =>
  if header.secret ∨ Http.Header.signsIn header.name then "${header.name}: ***" else "${header.name}: ${header.value}")

--| A request's or a response's headers, in order, repeats kept.
type Http.Headers = { entries: List Http.Header }

--| No headers.
def Http.Headers.empty: Http.Headers := { entries = [] }

--| The first value under `name`, whatever case `name` is written in.
def Http.Headers.get (headers: Http.Headers) (name: Text): Option Text :=
  headers.entries.find (.name == name.toAsciiLower) |> .map (.value)

--| Every value under `name`, in order.
def Http.Headers.getAll (headers: Http.Headers) (name: Text): List Text :=
  headers.entries.filter (.name == name.toAsciiLower) |> .map (.value)

--| The headers with `header` after them.
def Http.Headers.with (headers: Http.Headers) (header: Http.Header): Http.Headers :=
  { entries = headers.entries ++ [header] }

--| A request, read: the method, the path's segments, the query's names and
--| values in order, the headers and the whole body.
type Http.Request = {
  method: Http.Method,
  path: List Text,
  query: List (Text, Text),
  headers: Http.Headers,
  body: Bytes
}

--| The request with one more header: `request.withHeader "x-user" "ada"`. One
--| that it has already is then there twice, and a server may refuse that:
--| [`Http.Request.withHeaders`] puts one in its place.
@[
  auto.help "for a value made while the program runs: in a test, `Http.Test.withHeader request name value`, which fails if the two can't be a header; elsewhere `request.withHeaders [(name, value)]`, which gives a `Result`"
]
def Http.Request.withHeader (request: Http.Request) (name value: Text)
    [auto clean: Http.Header.fine name value = True]:
    Http.Request :=
  { request | headers = request.headers.with (Http.Header.of name value) }

--| A response. Build one with [`Http.ok`] and its neighbours and
--| `withHeader`, not as a record: the body won't always be whole bytes.
type Http.Response = { status: Http.Status, headers: Http.Headers, body: Bytes }

--| Whether a response's own code may not set the header `name`: the three
--| that say where a message ends, which whoever writes the response's
--| bytes sets from the body it has.
def Http.Header.framing (name: Text): Bool :=
  name == "content-length" ∨ name == "transfer-encoding" ∨ name == "connection"

--| The response with one more header:
--| `response.withHeader "cache-control" "no-store"`. Text that could break
--| out of its line, or a header that says where the message ends, doesn't
--| compile.
@[
  auto.help "for a value made while the program runs: `Http.Header.parse name value` gives the header, or `None` if the two can't be one, and `{ response | headers = response.headers.with header }` adds it"
]
def Http.Response.withHeader (response: Http.Response) (name value: Text)
    [auto clean: Http.Header.fine name value = True]
    [auto settable: Http.Header.framing name = False]:
    Http.Response :=
  { response | headers = response.headers.with (Http.Header.of name value) }

--| The months as HTTP writes them.
def Http.Date.months: List Text := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]

--| A moment as HTTP writes one, to the second, in GMT (RFC 9110 §5.6.7):
--| `Sun, 06 Nov 1994 08:49:37 GMT`.
def Http.Date.text (instant: Instant): Text :=
  let (year, month, day) := instant.date.civil
  let weekday := "${instant.date.weekday}".take 3
  let name := (Http.Date.months.get (month - 1)).getOr ""
  let two := (n: Nat) => (Nat.toText n).padLeft 2 '0'
  "${weekday}, ${two day} ${name} ${year.toText.padLeft 4 '0'} ${two instant.hour}:${two instant.minute}:${two instant.second} GMT"

--| The number in a text of exactly this many digits.
def Http.Date.digits (count: Nat) (text: Text): Option Nat := if text.length == count then text.toNat else None

--| The moment with these parts, each as it was written but the year. A leap
--| second, `23:59:60`, is the second before it.
def Http.Date.at (year: Nat) (month day time: Text): Option Instant := match time.splitList ':' with
  | [hour, minute, second] =>
    let monthNumber <- Http.Date.months.withIndex.findMap ((before, name) =>
      if name == month then Some (before + 1) else None)
    let dayNumber <- Http.Date.digits 2 day
    let hours <- Http.Date.digits 2 hour
    let minutes <- Http.Date.digits 2 minute
    let seconds <- Http.Date.digits 2 second
    let date <- Date.ofCivil year.toInt monthNumber dayNumber
    Instant.ofParts date hours minutes (if seconds == 60 then 59 else seconds) 0
  | _ => None

--| The moment that a header names, in any of the three forms a reader must
--| take (RFC 9110 §5.6.7): the one that [`Http.Date.text`] writes, and two
--| old ones, `Sunday, 06-Nov-94 08:49:37 GMT` and `Sun Nov  6 08:49:37 1994`.
--| `now` is for the first of the old ones, which has two digits of the year:
--| it is the latest such year that is at most 50 years after `now`. The name
--| of the day isn't compared with the date.
def Http.Date.read (text: Text) (now: Instant): Option Instant := match text.splitList ' ' with
  | [_, day, month, year, time, "GMT"] =>
    (Http.Date.digits 4 year).flatMap (number => Http.Date.at number month day time)
  | [_, date, time, "GMT"] =>
    match date.splitList '-' with
      | [day, month, year] =>
        let short <- Http.Date.digits 2 year
        let latest := now.date.year.toNat + 50
        Http.Date.at (latest - (latest + 100 - short) % 100) month day time
      | _ => None
  | [_, month, "", day, time, year] =>
    (Http.Date.digits 4 year).flatMap (number => Http.Date.at number month "0${day}" time)
  | [_, month, day, time, year] => (Http.Date.digits 4 year).flatMap (number => Http.Date.at number month day time)
  | _ => None

--| The response with a `date` header saying `now`, unless it has one
--| already: what a server adds as it sends (RFC 9110 §6.6.1).
def Http.Response.dated (response: Http.Response) (now: Instant): Http.Response :=
  match (response.headers.get "date", Http.Header.parse "date" (Http.Date.text now)) with
    | (None, Some header) => { response | headers = response.headers.with header }
    | _ => response

--| A response with this status and no body.
def Http.Response.empty (status: Http.Status): Http.Response :=
  { status, headers = Http.Headers.empty, body = Bytes.empty }

--| A response with this status and `json` as its body, marked
--| `application/json`.
def Http.Response.ofJson (status: Http.Status) (json: Json): Http.Response :=
  { status, headers = { entries = [Http.Header.of "content-type" "application/json"] }, body = json.toText.utf8 }

--| `value` as JSON, with this status: `Http.respond (Http.Status.of 202) job`.
def Http.respond [auto codec: Json.Codec a] (status: Http.Status) (value: a): Http.Response :=
  Http.Response.ofJson status (Json.encode value)

--| 200, with `value` as JSON.
def Http.ok [auto codec: Json.Codec a] (value: a): Http.Response := Http.respond Http.Status.ok value

--| 201, with `value` as JSON.
def Http.created [auto codec: Json.Codec a] (value: a): Http.Response := Http.respond Http.Status.created value

--| A response with this status and `text` as its body, in UTF-8, marked with
--| this content type: `Http.Response.ofText Status.ok "text/plain; charset=utf-8" "up"`.
--| A content type that isn't fine for a header doesn't compile
--| ([`Http.Header.fine`]). Say `charset=utf-8` in it, or a client may guess
--| another. In `text/html`, text from outside must have been escaped.
def Http.Response.ofText (status: Http.Status) (contentType: Text)
    [auto clean: Http.Header.fine "content-type" contentType = True] (text: Text):
    Http.Response :=
  { status, headers = { entries = [Http.Header.of "content-type" contentType] }, body = text.utf8 }

--| 200, with `text` as it is, not as JSON:
--| `Http.okText "text/csv; charset=utf-8" (Csv.text rows)`
--| ([`Http.Response.ofText`]).
def Http.okText (contentType: Text)
    [auto clean: Http.Header.fine "content-type" contentType = True] (text: Text):
    Http.Response :=
  Http.Response.ofText Http.Status.ok contentType text

--| A response with this status and `bytes` as its body, just as they are,
--| marked with this content type: `Http.Response.ofBytes Status.created "image/png" image`.
--| A content type that isn't fine for a header doesn't compile
--| ([`Http.Header.fine`]).
def Http.Response.ofBytes (status: Http.Status) (contentType: Text)
    [auto clean: Http.Header.fine "content-type" contentType = True] (bytes: Bytes):
    Http.Response :=
  { status, headers = { entries = [Http.Header.of "content-type" contentType] }, body = bytes }

--| 200, with `bytes` as they are, for a PDF, an image or a zip file:
--| `Http.okBytes "application/pdf" invoice` ([`Http.Response.ofBytes`]). To
--| have a browser save it under a name,
--| `.withHeader "content-disposition" "attachment; filename=\"invoice.pdf\""`
--| (RFC 6266).
def Http.okBytes (contentType: Text)
    [auto clean: Http.Header.fine "content-type" contentType = True] (bytes: Bytes):
    Http.Response :=
  Http.Response.ofBytes Http.Status.ok contentType bytes

--| 204, with no body.
def Http.noContent: Http.Response := Http.Response.empty Http.Status.noContent

--| A response's body as an `a`: for a test that reads an answer back.
--| `Err` says why not: the body isn't UTF-8, isn't JSON, or isn't an `a`.
def Http.Response.json (response: Http.Response) (a: Type) [auto codec: Json.Codec a]: Result a Text :=
  match response.body.toText with
    | None => Err "the body isn't UTF-8"
    | Some text => (Json.decodeText [a := a] text).mapError (.message)

--| A refusal, as every client sees one: its status, and a JSON body
--| `{"code": …, "message": …, "details": …}`. `code` is for programs and
--| doesn't change; `message` is for people; `details` is whatever helps,
--| and is left out of the body when nothing does (when it is `{}` or
--| `null`).
--|
--| The body holds `message` and `details` exactly as given: a client that
--| reads the JSON gets the same text back, whatever characters are in it,
--| so a message in Arabic or Hebrew keeps its direction marks. A message
--| that quotes the caller therefore quotes whatever the caller sent. Where
--| that would mislead a person reading it (a mark that reverses the text
--| after it), write the quoted part out:
--| `"no such user ${name.showingDirection}"` ([`Text.showingDirection`]),
--| as the library does for what its own messages quote
--| ([`Json.Error.message`]).
type Http.ApiError = {
  status: Http.Status,
  code: Text,
  message: Text,
  details: Json,
  -- Headers the refusal's response carries besides its content type: a 405's `allow`.
  headers: List Http.Header := [],
  -- Why, for the service's log: never sent, and printed only when the status is 500 or more.
  reason: Option Text := None
}

--| The refusal as a response. Its `reason` is no part of it
--| ([`Http.ApiError.reasonHidden`]).
def Http.ApiError.toResponse (error: Http.ApiError): Http.Response :=
  let details := if error.details == JObject [] ∨ error.details == Json.JNull then [] else [("details", error.details)]
  let response :=
    Http.Response.ofJson error.status
      (JObject [("code", JText error.code), ("message", JText error.message), ..details])
  { response | headers = { entries = response.headers.entries ++ error.headers } }

--| Why a refusal can't be given a header of each of these names, or `[]`:
--| it is no header's name, or the service writes that header itself, for
--| the body that a refusal has.
def Http.ApiError.headerFaults (names: List Text): List Text := names.filterMap (name =>
  let plain := name.toAsciiLower
  if ¬Http.Header.fine plain "" then Some "${Json.encodeText name} is no header's name"
  else if Http.Header.framing plain ∨ plain == "content-type" then Some "the service writes ${plain} itself"
  else None)

--| The refusal with these headers, each a name and a value, in place of any
--| it had with those names: `error.withHeaders [("retry-after", "${seconds}")]`.
--| They are written as a call's are ([`Http.Client.call`]): the names are
--| checked when compiled, and a value may be known only when the program
--| runs. A value that no header can have, one with a line end in it, is
--| left out, and the refusal goes without that header.
def Http.ApiError.withHeaders (error: Http.ApiError) (headers: List (Text, Text))
    [auto settable: Http.ApiError.headerFaults (headers.map (.fst)) = []]:
    Http.ApiError :=
  let added := headers.filterMap ((name, value) => Http.Header.parse name value)
  let kept := error.headers.filter (old => ¬added.any (.name == old.name))
  { error | headers = kept ++ added }

--| Ends the request with a refusal:
--| `Http.refuse Http.Status.unprocessable "weight_refused" "a parcel weighs between 1 g and 30 kg"`.
--| With headers, if it needs any ([`Http.ApiError.withHeaders`]):
--| `Http.refuse Http.Status.tooManyRequests "too_often" "ask again later" (headers := [("retry-after", "${seconds}")])`.
def Http.refuse (status: Http.Status) (code message: Text) (headers: List (Text, Text) := [])
    [auto settable: Http.ApiError.headerFaults (headers.map (.fst)) = []]:
    {Throw Http.ApiError} a :=
  let error: Http.ApiError := { status, code, message, details = JObject [] }
  Throw.throw (error.withHeaders headers)

--| [`Http.refuse`] with details: `Http.refuseWith status code message (Json.encode ask)`.
def Http.refuseWith (status: Http.Status) (code message: Text) (details: Json) (headers: List (Text, Text) := [])
    [auto settable: Http.ApiError.headerFaults (headers.map (.fst)) = []]:
    {Throw Http.ApiError} a :=
  let error: Http.ApiError := { status, code, message, details }
  Throw.throw (error.withHeaders headers)

--| The request's body as an `a`, or a 400 with the code `bad_body` saying
--| where it went wrong: `request.json Ask`. The request's `content-type`
--| isn't looked at.
def Http.Request.json (request: Http.Request) (a: Type) [auto codec: Json.Codec a]: {Throw Http.ApiError} a :=
  match request.body.toText with
    | None => Http.refuse Http.Status.badRequest "bad_body" "the body isn't UTF-8"
    | Some text =>
      match Json.decodeText [a := a] text with
        | Ok value => value
        | Err why => Http.refuse Http.Status.badRequest "bad_body" why.message

--| Whether a character may be in a token as an `authorization` header
--| writes one, before any `=` at its end: a letter, a digit or one of
--| `-._~+/` (RFC 9110 §11.2's `token68`, RFC 6750 §2.1's `b64token`).
def Http.Header.token68Char (char: Char): Bool := char.isAsciiAlphanumeric ∨ char ∈ ['-', '.', '_', '~', '+', '/']

--| The token the request signs in with: `abc123` of the one header
--| `authorization: Bearer abc123` (RFC 6750 §2.1). `Bearer` may be in any
--| case and have more than one space after it (RFC 9110 §11.1, §11.4).
--| `None` with no such header or with two, for another scheme, and for a
--| token with a character none has ([`Http.Header.token68Char`]), a space
--| among them. It is a [`Std.Secret`], so printing it shows `***`.
--|
--| It says what the caller sent, not that it is good: look the token up, by
--| a hash of `token.reveal`, or compare it with the one there is
--| ([`Std.Secret.same`]).
--| [`Http.Request.notSignedIn`] is the refusal when it isn't there or isn't
--| good.
def Http.Request.bearer (request: Http.Request): Option Std.Secret :=
  let [credentials] := request.headers.getAll "authorization" else None
  let (scheme, rest) <- credentials.splitOnce " "
  let token := rest.toList.dropWhile (== ' ')
  let padding := token.dropWhile Http.Header.token68Char
  if scheme.toAsciiLower == "bearer" ∧ padding.length < token.length ∧ padding.all (== '=') then
    Some (Std.Secret.of (Text.fromList token))
  else None

--| The refusal of a request that needs a caller who is known: 401, the code
--| `not_signed_in`, and the `www-authenticate` header that a 401 must have
--| (RFC 9110 §15.5.2), asking for a bearer token. For a request that has
--| one ([`Http.Request.bearer`]) the header says too that it is no good,
--| `error="invalid_token"` (RFC 6750 §3.1). With `personOf` the service's
--| own look-up:
--|
--|     let person := (request.bearer.flatMap personOf).orThrow request.notSignedIn
--|
--| An ordinary value: for words of your own,
--| `{ request.notSignedIn | message = "…" }`.
def Http.Request.notSignedIn (request: Http.Request): Http.ApiError := {
  status = Http.Status.unauthorized,
  code = "not_signed_in",
  message = "this needs a header with a token that is good: authorization: Bearer TOKEN",
  details = JObject [],
  headers = [
    if request.bearer.isSome then Http.Header.of "www-authenticate" "Bearer realm=\"service\", error=\"invalid_token\""
    else Http.Header.of "www-authenticate" "Bearer realm=\"service\""
  ]
}

--| The refusal of a service that could answer if it were asked again: 503,
--| the code `busy`, and `why` for the log only. Made for a transaction that
--| met others on each of its tries, `Sql.transaction (busy := Http.busy) (() => …)`
--| ([`Sql.transaction`]), and an ordinary function: for words of your own,
--| `why => { Http.busy why | message = "…" }`.
def Http.busy (why: Text): Http.ApiError := {
  status = Http.Status.serviceUnavailable,
  code = "busy",
  message = "the service is busy: ask again in a moment",
  details = JObject [],
  reason = Some why
}

--| What a service's log says of the refusal: its code and its reason, if
--| the status is 500 or more, and nothing of a refusal that is the caller's
--| doing.
def Http.ApiError.logged (error: Http.ApiError): Option Text :=
  if error.status.code < 500 then None
  else
    match error.reason with
      | Some why => Some "${error.code}: ${why}"
      | None => Some error.code

--| What a failure nobody meant is answered with: 500, the code `internal`,
--| and no reason.
def Http.Response.failed: Http.Response := Http.ApiError.toResponse {
  status = Http.Status.internalError,
  code = "internal",
  message = "something went wrong",
  details = JObject []
}

--| A request's answer, and what whoever runs the service is told of it:
--| `failure` is the reason if it was a failure nobody meant, and `refusal`
--| is of a thrown refusal with a status of 500 or more
--| ([`Http.ApiError.logged`]). Neither is in `response`. `code` is a thrown
--| refusal's code, whatever its status. [`Http.Outcome.line`] is all of it
--| in one line for a log.
type Http.Outcome = {
  response: Http.Response,
  failure: Option Text,
  refusal: Option Text := None,
  code: Option Text := None
}

--| One request to its outcome. What `respond` returns is the response; a
--| refusal it throws becomes that refusal's response; a `Fail` becomes
--| [`Http.Response.failed`], with the message kept beside it for a log.
--| The result's row has neither `Throw` nor `Fail`: whatever `respond`
--| does, there is a response. Any other ability of `respond`'s stays in the
--| row for the caller to handle, round one request or round all of them.
--| A server's loop runs this for each request.
def Http.outcome (respond: Http.Request → {Throw Http.ApiError, Fail | e} Http.Response) (request: Http.Request):
    {e} Http.Outcome :=
  Fail.recover (why => { response = Http.Response.failed, failure = Some why }) (() =>
    Throw.recover
      (error => { response = error.toResponse, failure = None, refusal = error.logged, code = Some error.code })
      (() => { response = respond request, failure = None }))

--| One request to its answer: [`Http.outcome`]'s response. What a test
--| calls, `Http.answer routes (Http.Test.get "/zones/2")`.
def Http.answer (respond: Http.Request → {Throw Http.ApiError, Fail | e} Http.Response) (request: Http.Request):
    {e} Http.Response :=
  (Http.outcome respond request).response

--| The bytes with each `%XX` replaced by the byte it writes, after `done`
--| (newest first), or `None` at a `%` that isn't followed by two
--| hexadecimal digits.
@[tailrec]
def Http.Target.unescapeOnto (done: List Byte): (bytes: List Byte) → Option (List Byte)
  | [] => Some done.reverse
  | [byte, ..rest] =>
    if byte.value == 37 then
      match rest with
        | [high, low, ..after] =>
          match (high.hexDigit, low.hexDigit) with
            | (Some h, Some l) => Http.Target.unescapeOnto [Byte.wrap (h * 16 + l), ..done] after
            | _ => None
        | _ => None
    else Http.Target.unescapeOnto [byte, ..done] rest

--| Whether a character past ASCII is one that some programs end a line
--| at: the controls U+0080 to U+009F (U+0085 is "next line"), and the line
--| and paragraph separators U+2028 and U+2029. Text from a request that a
--| service may print holds none of them, so a request can't forge a line.
def Http.breaksLine (char: Char): Bool :=
  (128 ≤ char.toNat ∧ char.toNat ≤ 159) ∨ char.toNat == 8232 ∨ char.toNat == 8233

--| One piece of a target (a path segment, a query name or value) as text:
--| percent-decoded once. `None` for a bad escape, a decoded control byte
--| (NUL among them), bytes that aren't UTF-8, or a character that
--| [`Http.breaksLine`].
def Http.Target.decoded (piece: Bytes): Option Text := match Http.Target.unescapeOnto [] piece.toList with
  | Some bytes =>
    if bytes.all (byte => 32 ≤ byte.value ∧ byte.value ≠ 127) then
      (Bytes.fromList bytes).toText.filter (text => ¬text.any Http.breaksLine)
    else None
  | None => None

--| Whether a byte's character is written as itself in an address and
--| never escaped: a letter, a digit, `-`, `.`, `_` or `~` (RFC 3986 §2.3).
def Http.Target.unreserved (byte: Nat): Bool :=
  (97 ≤ byte ∧ byte ≤ 122)
    ∨ (65 ≤ byte ∧ byte ≤ 90)
    ∨ (48 ≤ byte ∧ byte ≤ 57)
    ∨ byte == 45
    ∨ byte == 46
    ∨ byte == 95
    ∨ byte == 126

--| Whether some `%XX` among the bytes writes a character that
--| [`Http.Target.unreserved`] says is never escaped: `%61` for `a`.
def Http.Target.spare: (bytes: List Byte) → Bool
  | [] => False
  | [byte, ..rest] =>
    if byte.value == 37 then
      match rest with
        | [high, low, ..after] =>
          match (high.hexDigit, low.hexDigit) with
            | (Some h, Some l) => Http.Target.unreserved (h * 16 + l) ∨ Http.Target.spare after
            | _ => False
        | _ => False
    else Http.Target.spare rest

--| A path's segments as text, from the pieces between its slashes. The
--| last may be empty (the path ended with a slash) and is kept, as `""`.
def Http.Target.segments: (pieces: List Bytes) → {Throw Text} List Text
  | [] => []
  | [piece, ..rest] =>
    Throw.ensure (¬piece.isEmpty ∨ rest.isEmpty) "the path has an empty segment"
    Throw.ensure (piece != ".".utf8 ∧ piece != "..".utf8) "the path has a `.` or `..` segment"
    Throw.ensure (¬Http.Target.spare piece.toList) "the path escapes a letter, a digit, `-`, `.`, `_` or `~`"
    let segment :=
      (Http.Target.decoded piece).orThrow
          "the target has a bad escape, a control or line-breaking character, or bytes that aren't UTF-8"
    [segment, ..Http.Target.segments rest]

--| A request's target (in origin form, `/zones/2?unit=kg`) as its path
--| segments and its query pairs, or why it is refused. A path has one
--| spelling, so that a rule about an address can't be passed by writing
--| the address another way: an empty segment (`//`), a `.` or `..`
--| segment, and an escape of a character that needs none (`%61` for `a`)
--| are refused. A slash at the end is kept as a last, empty segment, so
--| `/zones/` is not `/zones`; `/` alone has no segments. The path is cut at
--| each `/` first and each segment decoded second, so `%2F` is a slash
--| inside a segment and never makes a new one. The query is cut at `&` and
--| each piece at its first `=`, then decoded; a `+` stays a `+`.
def Http.Target.read (origin: Bytes): {Throw Text} (List Text, List (Text, Text)) :=
  Throw.ensure (origin.startsWith "/".utf8) "the target starts with a slash"
  let (path, query) := match origin.find 0 "?".utf8 with
    | Some at => (origin.take at, origin.drop (at + 1))
    | None => (origin, Bytes.empty)
  let piece := (bytes: Bytes) =>
    (Http.Target.decoded bytes).orThrow
        "the target has a bad escape, a control or line-breaking character, or bytes that aren't UTF-8"
  let segments := if path.length == 1 then [] else Http.Target.segments ((path.drop 1).split "/".utf8)
  let pairs :=
    (query.split "&".utf8).filter (pair => ¬pair.isEmpty)
      |> .map (pair =>
        match pair.find 0 "=".utf8 with
          | Some at => (piece (pair.take at), piece (pair.drop (at + 1)))
          | None => (piece pair, ""))
  (segments, pairs)

--| Whether a server reads this target, and so whether a test may ask for
--| it.
def Http.Target.served (target: Text): Bool := (Throw.toOption (() => Http.Target.read target.utf8)).isSome

--| A target as the server reads it ([`Http.Target.read`]), escapes and
--| all: `/zones/2?unit=kg` is the segments `zones` and `2` and the pair
--| `unit`, `kg`. One the server refuses has no segments and no pairs.
def Http.Test.target (target: Text): (List Text, List (Text, Text)) :=
  Throw.orElse ([], []) (() => Http.Target.read target.utf8)

--| A request with this method, target and body, and no headers. The
--| target is one the server reads: `Http.Test.get "/zones//2"` doesn't
--| check, since a real request for it is answered 400 before any route
--| sees it. That is decided where the call is written, so the target is
--| written out there: over several, map a list of requests
--| (`[Http.Test.get "/a", Http.Test.get "/b"].map routes.answer`), not a
--| list of targets, whose `target` in the function is not yet known
--| (`E-AUTO-STUCK`).
--| For an address made when the test runs, [`Http.Test.to`] makes the
--| request from a path.
def Http.Test.request (method: Http.Method) (target: Text)
    [auto served: Http.Target.served target = True] (body: Bytes):
    Http.Request :=
  let (path, query) := Http.Test.target target
  { method, path, query, headers = Http.Headers.empty, body }

--| A GET of `target`: `Http.Test.get "/zones/2"`.
def Http.Test.get (target: Text) [auto served: Http.Target.served target = True]: Http.Request :=
  Http.Test.request Get target Bytes.empty

--| A POST to `target` with `value` as its JSON body.
def Http.Test.post [auto codec: Json.Codec a] (target: Text)
    [auto served: Http.Target.served target = True] (value: a):
    Http.Request :=
  Http.Test.request Post target (Json.encodeText value).utf8

--| A POST to `target` with this text as its body, for a body that isn't
--| what the service expects.
def Http.Test.postText (target: Text) [auto served: Http.Target.served target = True] (body: Text): Http.Request :=
  Http.Test.request Post target body.utf8

--| A PUT to `target` with `value` as its JSON body.
def Http.Test.put [auto codec: Json.Codec a] (target: Text)
    [auto served: Http.Target.served target = True] (value: a):
    Http.Request :=
  Http.Test.request Put target (Json.encodeText value).utf8

--| A PUT to `target` with this text as its body, for a body that isn't what
--| the service expects.
def Http.Test.putText (target: Text) [auto served: Http.Target.served target = True] (body: Text): Http.Request :=
  Http.Test.request Put target body.utf8

--| A DELETE of `target`: `Http.Test.delete "/loans/1"`.
def Http.Test.delete (target: Text) [auto served: Http.Target.served target = True]: Http.Request :=
  Http.Test.request Http.Method.Delete target Bytes.empty

--| The request with one more header, whose value may be made when the test
--| runs: `Http.Test.withHeader ask "authorization" "Bearer ${token}"`. It
--| fails when the two can't be a header ([`Http.Header.parse`]). For a value
--| written out there is [`Http.Request.withHeader`].
def Http.Test.withHeader (request: Http.Request) (name value: Text): {Fail} Http.Request :=
  let header := (Http.Header.parse name value).orFail "no request can carry this as a header: ${name}: ${value}"
  { request | headers = request.headers.with header }

--| A refusal's response has the refusal's status.
theorem Http.ApiError.toResponseStatus ∀ (error: Http.ApiError): error.toResponse.status = error.status := byComputing

--| A refusal's response is the same whatever its reason, so the caller can't
--| learn of it.
theorem Http.ApiError.reasonHidden ∀ (error: Http.ApiError) (reason: Option Text):
    { error | reason }.toResponse = error.toResponse :=
  byComputing

--| What `respond` returns is the answer.
theorem Http.outcomeReturned ∀ (response: Http.Response) (request: Http.Request):
    Http.outcome (_ => response) request = { response, failure = None } :=
  byComputing

--| A thrown refusal is answered with its response, and isn't a failure; one
--| of 500 or more is told to the log.
theorem Http.outcomeThrown ∀ (error: Http.ApiError) (request: Http.Request):
    Http.outcome (_ => Throw.throw error) request
      = { response = error.toResponse, failure = None, refusal = error.logged, code = Some error.code } :=
  byComputing

--| A failure is answered with the fixed 500, whatever its message, and the
--| message is kept beside it.
theorem Http.outcomeFailed ∀ (why: Text) (request: Http.Request):
    Http.outcome (_ => Fail.fail why) request = { response = Http.Response.failed, failure = Some why } :=
  byComputing

--| Everything [`Http.outcome`] can do, for any `respond` that throws and
--| fails and does nothing else: it returns, throws or fails, and the
--| outcome is the one of [`Http.outcomeReturned`], [`Http.outcomeThrown`]
--| or [`Http.outcomeFailed`].
theorem Http.outcomeCases ∀ (respond: Http.Request → {Throw Http.ApiError, Fail} Http.Response) (request: Http.Request):
    Http.outcome respond request
      = (match Fail.toResult (() => Throw.toResult (() => respond request)) with
        | Ok (Ok response) => { response, failure = None }
        | Ok (Err error) =>
          { response = error.toResponse, failure = None, refusal = error.logged, code = Some error.code }
        | Err why => { response = Http.Response.failed, failure = Some why }) :=
  match reify (() => respond request) with
    | return response => byComputing
    | Throw.raise error, _ => byComputing
    | Fail.stop why, _ => byComputing

--| A 500 never shows its reason: either there is no failure to report, or
--| the response is the fixed one.
theorem Http.outcomeFailureHidden ∀
    (respond: Http.Request → {Throw Http.ApiError, Fail} Http.Response) (request: Http.Request):
    (Http.outcome respond request).failure = None ∨ (Http.outcome respond request).response = Http.Response.failed :=
  match reify (() => respond request) with
    | return response => Inl byComputing
    | Throw.raise error, _ => Inl byComputing
    | Fail.stop message, _ => Inr byComputing

type Http.Tests.Ask = { postcode: Text, grams: SafeNat }

instance Http.Tests.Ask.json: Json.Codec Http.Tests.Ask := {
  described = {
    shape = Described.Shape.SRecord "Ask" [
      { name = "postcode", shape = Json.shapeOf Text },
      { name = "grams", shape = Json.shapeOf SafeNat }
    ],
    toData = ask => Described.Data.DCase 0 [Json.dataOf ask.postcode, Json.dataOf ask.grams],
    fromData = match
      | Described.Data.DCase 0 [postcode, grams] => (Json.valueOf postcode).flatMap (readPostcode =>
        (Json.valueOf grams).map (readGrams => { postcode = readPostcode, grams = readGrams }))
      | _ => Described.notA "Ask"
  }
}

def Http.Tests.routes (request: Http.Request): {Throw Http.ApiError, Fail} Http.Response :=
  match (request.method, request.path) with
    | (Post, ["quotes"]) =>
      let ask := request.json Http.Tests.Ask
      if ask.grams.toNat > 30000 then
        Http.refuseWith Http.Status.unprocessable "weight_refused" "too heavy" (Json.encode ask)
      Http.ok ask
    | (Get, ["broken"]) => Fail.fail "the rate table is empty"
    | (Get, ["echo"]) => Http.ok (request.query.map (.snd))
    | (Http.Method.Delete, ["quotes", _]) => Http.noContent
    | _ => Http.refuse Http.Status.notFound "no_such_route" "nothing here"

def Http.Tests.bodyText (response: Http.Response): Text := response.body.toText.getOrElse "not UTF-8"

test "Http: a status from a literal, and from a number" :=
  (Http.Status.of 418).code == 418
    ∧ Http.Status.parse 99 == None
    ∧ Http.Status.parse 600 == None
    ∧ Http.Status.parse 404 == Some Http.Status.notFound
test "Http: a header's name is lower-cased, and found in any case" :=
  ((Http.Header.parse "X-User" "ada").map (header => ({ entries = [header] }: Http.Headers))).flatMap (.get "x-USER")
    == Some "ada"
test "Http: a header can't hold a line end, in its value or its name" :=
  [
    Http.Header.parse "x-user" "ada\r\nset-cookie: admin=1",
    Http.Header.parse "x-user" "ada\nset-cookie: admin=1",
    Http.Header.parse "x-user\r\nset-cookie" "ada",
    Http.Header.parse "x user" "ada",
    Http.Header.parse "x-user:" "ada",
    Http.Header.parse "" "ada"
  ]
    == [None, None, None, None, None, None]
test "Http: a header's value may hold spaces and tabs" :=
  (Http.Header.parse "accept" "text/html,\tapplication/json; q=0.9").isSome
test "Http: ok is 200, JSON, and marked so" :=
  let response := Http.ok ({ postcode = "IV27 4AA", grams = 1000 }: Http.Tests.Ask)
  (response.status.code, response.headers.get "Content-Type", Http.Tests.bodyText response)
    == (200, Some "application/json", "{\"postcode\":\"IV27 4AA\",\"grams\":1000}")
test "Http: text that isn't JSON is sent as it is, with its content type" :=
  let response := Http.okText "text/csv; charset=utf-8" "name\r\nZoë\r\n"
  (response.status.code, response.headers.getAll "content-type", Http.Tests.bodyText response)
    == (200, ["text/csv; charset=utf-8"], "name\r\nZoë\r\n")
test "Http: withHeader adds after the others" :=
  ((Http.noContent.withHeader "cache-control" "no-store").withHeader "x-a" "1").headers.entries.map (.name)
    == ["cache-control", "x-a"]
test "Http: a request's JSON body, answered and read back" :=
  (Http.answer Http.Tests.routes
        (Http.Test.post "/quotes" ({ postcode = "IV27 4AA", grams = 1000 }: Http.Tests.Ask))).json Http.Tests.Ask
    == Ok { postcode = "IV27 4AA", grams = 1000 }
test "Http: a refusal has its status and the one body" :=
  let response :=
    Http.answer Http.Tests.routes (Http.Test.post "/quotes" ({ postcode = "IV27 4AA", grams = 40000 }: Http.Tests.Ask))
  (response.status.code, Http.Tests.bodyText response)
    == (
      422,
      "{\"code\":\"weight_refused\",\"message\":\"too heavy\",\"details\":{\"postcode\":\"IV27 4AA\",\"grams\":40000}}"
    )
test "Http: a refusal's message is read back as the handler wrote it, a direction mark too" :=
  let said := "no such user ada\u{202e}nimda \u{200f}"
  let response := Http.answer (_ => Http.refuse Http.Status.notFound "no_such_user" said) (Http.Test.get "/users/ada")
  (response.json Json).map (body => body.field "message") == Ok (Some (JText said))
test "Http: a handler writes out the direction marks in what it quotes, and the client reads that" :=
  let name := "ada\u{202e}nimda"
  let response :=
    Http.answer
      (_ => Http.refuse Http.Status.notFound "no_such_user" "no such user ${name.showingDirection}")
      (Http.Test.get "/users/ada")
  (response.json Json).map (body => body.field "message") == Ok (Some (JText "no such user ada\\u{202e}nimda"))
test "Http: the library's own refusal writes out a direction mark in the body it quotes" :=
  let response :=
    Http.answer Http.Tests.routes (Http.Test.postText "/quotes" "{\"postcode\":\"IV27\",\"grams\":\"ten\u{202e}\"}")
  (
    response.status.code,
    (Http.Tests.bodyText response).any Char.changesDirection,
    (Http.Tests.bodyText response).contains "u{202e}"
  )
    == (400, False, True)
test "Http: a body that isn't the type, isn't JSON, isn't UTF-8" :=
  [
    Http.Test.postText "/quotes" "{\"postcode\":\"IV27 4AA\",\"grams\":\"heavy\"}",
    Http.Test.postText "/quotes" "{\"postcode\":",
    Http.Test.request Post "/quotes" (Bytes.fromNats [255, 254])
  ].map
    (request => Http.Tests.bodyText (Http.answer Http.Tests.routes request))
    == ["{\"code\":\"bad_body\",\"message\":\"grams: expected a whole number, found \\\"heavy\\\"\"}",
      "{\"code\":\"bad_body\",\"message\":\"line 1, column 13: expected a value, found the end\"}",
      "{\"code\":\"bad_body\",\"message\":\"the body isn't UTF-8\"}"]
test "Http: a body that is no JSON by PUT, and a header made when the test runs" :=
  let ask := Http.Test.putText "/quotes/7" "{\"postcode\":"
  let token := "abc" ++ "123"
  let signed := Http.Test.withHeader ask "Authorization" "Bearer ${token}"
  let broken := Fail.toResult (() => Http.Test.withHeader ask "x-user" "ada\nx-role: admin")
  (ask.method, ask.path, ask.body.toText) == (Put, ["quotes", "7"], Some "{\"postcode\":")
    ∧ signed.headers.get "authorization" == Some "Bearer abc123"
    ∧ broken.isErr
test "Http: a refusal of 500 or more is told to the log with its reason, which isn't sent; a caller's own isn't" :=
  let thrown := (error: Http.ApiError) => Http.outcome (_ => Throw.throw error) (Http.Test.get "/")
  let busy := thrown (Http.busy "tried 3 times")
  let down: Http.ApiError :=
    { status = Http.Status.badGateway, code = "zones_down", message = "no zones", details = JObject [] }
  (busy.response.status.code, Http.Tests.bodyText busy.response, busy.failure, busy.refusal)
    == (
      503,
      "{\"code\":\"busy\",\"message\":\"the service is busy: ask again in a moment\"}",
      None,
      Some "busy: tried 3 times"
    )
    ∧ (thrown down).refusal == Some "zones_down"
    ∧ (thrown { down | status = Http.Status.conflict, reason = Some "why" }).refusal == None

test "Http: a failure is a 500 that doesn't say why, and the reason is beside it" :=
  let outcome := Http.outcome Http.Tests.routes (Http.Test.get "/broken")
  (outcome.response.status.code, Http.Tests.bodyText outcome.response, outcome.failure)
    == (500, "{\"code\":\"internal\",\"message\":\"something went wrong\"}", Some "the rate table is empty")
test "Http: statuses of the other routes" :=
  [Http.Test.get "/nowhere", Http.Test.delete "/quotes/7", Http.Test.get "/quotes"].map (request =>
    (Http.answer Http.Tests.routes request).status.code)
    == [404, 204, 404]
test "Http: a test's PUT and DELETE carry their method, address and body" :=
  let put := Http.Test.put "/quotes/7?dry" ({ postcode = "IV27 4AA", grams = 1000 }: Http.Tests.Ask)
  let delete := Http.Test.delete "/quotes/7"
  (put.method.name, put.path, put.query, put.body.toText)
    == ("PUT", ["quotes", "7"], [("dry", "")], Some "{\"postcode\":\"IV27 4AA\",\"grams\":1000}")
    ∧ (delete.method.name, delete.path, delete.body.toList) == ("DELETE", ["quotes", "7"], [])
test "Http: a test request's path and query" :=
  let request := (Http.Test.get "/echo?unit=kg&deep&x=1=2").withHeader "x-user" "ada"
  (request.path, request.query, request.headers.get "x-user")
    == (["echo"], [("unit", "kg"), ("deep", ""), ("x", "1=2")], Some "ada")
test "Http: the query reaches the handler" :=
  (Http.answer Http.Tests.routes (Http.Test.get "/echo?a=1&b=2")).json (List Text) == Ok ["1", "2"]
test "Http: a handler's own ability stays in the row" :=
  Emit.toListIn (() =>
    (Http.answer
      (request =>
        Emit.emit "asked"
        Http.Tests.routes request)
      (Http.Test.get "/nowhere")).status.code)
    == (["asked"], 404)

test "Http: a printed request or response masks what signs a caller in, and nothing else" :=
  let request := (Http.Test.get "/parcels").withHeader "authorization" "Bearer abc123" |> .withHeader "x-user" "ada"
  let response := (Http.ok "hi").withHeader "set-cookie" "session=abc123"
  ("${request.headers}", "${response.headers}")
    == (
      "{ entries = [authorization: ***, x-user: ada] }",
      "{ entries = [content-type: application/json, set-cookie: ***] }"
    )

test "Http: a masked header is still read and compared by its value" :=
  let one := (Http.Test.get "/").withHeader "cookie" "a=1"
  let two := (Http.Test.get "/").withHeader "cookie" "a=2"
  (one.headers.get "cookie", one == two, "${one.headers}" == "${two.headers}") == (Some "a=1", False, True)

test "Http.Request.bearer: one token, after the scheme in any case, and nothing else" :=
  let signed := (value: Text) =>
    { Http.Test.get "/" | headers = { entries = (Http.Header.parse "Authorization" value).toList } }
  ["Bearer mF_9.B5f-4.1JqM", "bearer abc", "BEARER   a+b/c~==", "Bearer a"].map (value =>
    (signed value).bearer.map .reveal)
    == [Some "mF_9.B5f-4.1JqM", Some "abc", Some "a+b/c~==", Some "a"]
    ∧ ["", "Bearer", "Bearer ", "Bearer ==", "Bearer a=b", "Bearer a b", "Bearer a, Bearer b", "Bearer \ta", "Bearer é",
      "Bearera", "Basic YTpi", "abc"].all
      (value => (signed value).bearer.isNone)
    ∧ ((signed "Bearer a").withHeader "authorization" "Bearer a").bearer.isNone
    ∧ (Http.Test.get "/").bearer.isNone
    ∧ "${(signed "Bearer abc").bearer}" == "Some ***"

test "Http.Request.notSignedIn: a 401 that asks for a token, and says when the one sent is no good" :=
  let refused := (request: Http.Request) =>
    let response := Http.answer (asked => Throw.throw asked.notSignedIn) request
    (response.status.code, response.headers.getAll "www-authenticate")
  (refused (Http.Test.get "/"), refused ((Http.Test.get "/").withHeader "authorization" "Bearer abc"))
    == ((401, ["Bearer realm=\"service\""]), (401, ["Bearer realm=\"service\", error=\"invalid_token\""]))

test "Http.Date.text: the RFC's example, the first second, a leap day and a year's last second" :=
  [784111777, 0, -1, 951782400, 1709251199, 4102444799].map (seconds => Http.Date.text (Instant.ofSeconds seconds))
    == ["Sun, 06 Nov 1994 08:49:37 GMT", "Thu, 01 Jan 1970 00:00:00 GMT", "Wed, 31 Dec 1969 23:59:59 GMT",
      "Tue, 29 Feb 2000 00:00:00 GMT", "Thu, 29 Feb 2024 23:59:59 GMT", "Thu, 31 Dec 2099 23:59:59 GMT"]

test "Http: a response is dated once, and one that has a date keeps it" :=
  let dated := (Http.ok "hi").dated (Instant.ofSeconds 784111777)
  (dated.headers.getAll "date", (dated.dated (Instant.ofSeconds 0)).headers.getAll "date")
    == (["Sun, 06 Nov 1994 08:49:37 GMT"], ["Sun, 06 Nov 1994 08:49:37 GMT"])

test "Http.refuse: headers with values known only at run time, and none that would break its line" :=
  let refused := (seconds: Text) =>
    (Http.answer
          (_ =>
            Http.refuse Http.Status.tooManyRequests "too_often" "wait"
              (headers := [("Retry-After", seconds), ("x-limit", "5")]))
          (Http.Test.get "/")).headers.entries.drop 1
      |> .map (header => (header.name, header.value))
  refused "7" == [("retry-after", "7"), ("x-limit", "5")] ∧ refused "7\r\nx: y" == [("x-limit", "5")]

test "Http.ApiError.withHeaders: in place of one it had, and not one that the service writes itself" :=
  let error := (Http.busy "").withHeaders [("retry-after", "1"), ("x-a", "b")]
  (error.withHeaders [("Retry-After", "2")]).headers.map (.value) == ["b", "2"]
    ∧ (Http.ApiError.headerFaults ["retry-after", "allow", "Content-Type", "content-length", "a b", ""]).length == 4
