import Http.Method (Get, Post)
import Http.Problem (BadCall, NotSent, NoAnswer, Refused, Misread)
import Http.Unfinished (Broken, TooMany)

--| `Http.Client`: calling another service, or somebody else's API, over
--| HTTP. A call is typed at both ends: a [`Http.Path`] says what goes into
--| the address and the body, and the type asked for says what the answer
--| is read as.
--|
--|   import Std (Http, Result, SafeNat, Text)
--|   import Std.Http (Client, Hole, Origin, Path, Problem)
--|   import Std.Http.Method (Get)
--|
--|   @[json]
--|   type Repo = { name: Text, stars: SafeNat }
--|
--|   def tracker: Origin := Origin.of "https://api.tracker.example/v2"
--|
--|   def Tracker.repo: Path Text := Path.from "repos" |> .hole (Hole.text "name")
--|
--|   def repo (name: Text): {Client} Result Repo Problem := Client.call Get tracker Tracker.repo name Repo
--|
--|   def Tracker.fake: Http.Routes e := [Http.Route.on Get Tracker.repo (name => Http.ok ({ name, stars = 3 }: Repo))]
--|
--|   test "a repo" := (Client.answeredBy Tracker.fake.answer (() => repo "wort")).map (.stars) == Ok 3
--|
--| What a call can come to is a sum, [`Http.Problem`], so a `match` says
--| what is done with each. Nothing is tried twice, except a call refused
--| for an old token ([`Http.Client.signedInBy`]), and one refused for a rate
--| limit where the program asks for that ([`Http.Client.waiting`]).
--|
--| `Http.Client` is an ability with one operation, so a function that calls
--| out says so in its type, and a test answers it from memory:
--| [`Http.Client.answeredBy`] with the other side's own routes, or
--| [`Http.Client.failing`]. [`Http.Client.overNet`] sends the calls over the
--| network, in `main`; to `http` origins only, so far.
-- (docs/proposals/typed-http-client.md §3, §6; docs/proposals/http-client.md §3, §5)

-- Where the other side is

--| Whether these can be an origin's parts: a host that a `host` header can
--| name ([`Http.Wire.isHost`]), in lower case and with no port in it, a
--| port from 1 to 65535, and segments an address can have.
def Http.Origin.fine (host: Text) (port: Nat) (under: List Text): Bool :=
  host != ""
    ∧ host.toAsciiLower == host
    ∧ Http.Wire.isHost host
    ∧ (if host.startsWith "[" then host.endsWith "]" else ¬host.contains ":")
    ∧ 1 ≤ port
    ∧ port ≤ 65535
    ∧ under.all Http.Link.isSegment

--| Where a service is: its scheme (`secure` is `https`), host and port, and
--| the path in front of every address of its API, which is `["v2"]` for
--| `https://api.example.com/v2`. Made with [`Http.Origin.of`],
--| [`Http.Origin.parse`] or [`Http.Origin.fromEnv`]. `==` compares all
--| four.
type Http.Origin = {
  secure: Bool,
  host: Text,
  port: Nat,
  under: List Text,
  clean: Http.Origin.fine host port under = True
}

--| The port of an address that names none: 443 for `https`, 80 for `http`.
def Http.Origin.usualPort (secure: Bool): Nat := if secure then 443 else 80

--| An address cut into its scheme, host, port and the rest, which starts at
--| the first `/`, `?` or `#` after the host. `None` for a scheme that isn't
--| `http` or `https`, and for a port that isn't a number written the one
--| way.
def Http.Origin.cut (address: Text): Option (Bool, Text, Nat, Text) :=
  let (scheme, afterScheme) <- address.splitOnce "://"
  let secure <- if scheme.toAsciiLower == "https" then Some True
  else if scheme.toAsciiLower == "http" then Some False
  else None
  let (authority, rest) := afterScheme.toList.span (char => char ≠ '/' ∧ char ≠ '?' ∧ char ≠ '#')
  let whole := (Text.fromList authority).toAsciiLower
  let (name, after) := match whole.splitOnce "]" with
    | Some (inside, after) => (inside ++ "]", after)
    | None =>
      match whole.splitOnce ":" with
        | Some (name, port) => (name, ":" ++ port)
        | None => (whole, "")
  let port <- match after with
    | "" => Some (Http.Origin.usualPort secure)
    | ":" ++ digits => Http.Hole.readNat digits
    | _ => None
  Some (secure, name, port, Text.fromList rest)

--| The origin an address names: `https://api.example.com/v2`, with a port
--| if it isn't the usual one. A slash at the end is the same as none.
--| `None` for anything else: another scheme, no host, a user name, a
--| query, a `#`, or a path that a server refuses
--| ([`Http.Target.read`]).
def Http.Origin.parse (address: Text): Option Http.Origin :=
  let (secure, host, port, rest) <- Http.Origin.cut address
  let (segments, _) <- if rest == "" then Some ([], []) else Throw.toOption (() => Http.Target.read rest.utf8)
  let under := if segments.last == Some "" then segments.dropRight 1 else segments
  if rest.contains "?" ∨ rest.contains "#" then None
  else if clean: Http.Origin.fine host port under = True then Some { secure, host, port, under, clean }
  else None

--| The origin that was read, where one was.
def Http.Origin.found: (read: Option Http.Origin) → (reads: read.isSome = True) → Http.Origin
  | Some origin, _ => origin
  | None, _reads => cases

--| The origin, from a literal: `Http.Origin.of "https://api.example.com/v2"`.
--| One that [`Http.Origin.parse`] doesn't take doesn't compile.
def Http.Origin.of (address: Text) [auto reads: (Http.Origin.parse address).isSome = True]: Http.Origin :=
  Http.Origin.found (Http.Origin.parse address) reads

--| The origin that the environment variable `name` holds. Fails, naming the
--| variable and not what it held, when it isn't set, isn't one, or is an
--| `https` one: no call can be sent there yet ([`Http.Client.overNet`]),
--| and a program should say so as it starts and not at its first call.
def Http.Origin.fromEnv (name: Text): {Env, Fail} Http.Origin :=
  let origin :=
    ((Env.get name).flatMap Http.Origin.parse).orFail "${name}: expected an address such as http://127.0.0.1:8080/v2"
  if origin.secure then Fail.fail "${name}: an https address, and calls can be sent to http ones only, so far"
  origin

--| The origin as it is written, with its port only where that isn't the
--| usual one: [`Http.Origin.parse`] reads it back.
def Http.Origin.text (origin: Http.Origin): Text :=
  let scheme := if origin.secure then "https" else "http"
  let port := if origin.port == Http.Origin.usualPort origin.secure then "" else ":${origin.port}"
  let under := if origin.under.isEmpty then "" else Http.Link.text { segments = origin.under, query = [] }
  "${scheme}://${origin.host}${port}${under}"

--| The address.
instance Http.Origin.instShow: Show Http.Origin := Show.fromText Http.Origin.text

--| The longest address of the other side's that is followed, in bytes, from
--| the path on.
def Http.Origin.longest: Nat := 8192

--| Whether a character can stand in a request line's address: a printed
--| ASCII one, no space and no `#`.
def Http.Call.visible (char: Char): Bool := 33 ≤ char.toNat ∧ char.toNat ≤ 126 ∧ char ≠ '#'

--| The path and the query, as a request to this origin has them, of an
--| address the other side sent, such as the next page's, and the address
--| itself from its path on, for the call's `target`: in a query `+` and
--| `%2B` read as the same here and mean different things to many servers,
--| so it is sent as it was written. (`None` for it if it has characters past
--| ASCII, which are written the usual way.)
--|
--| The address is a whole one, or starts at the host's root
--| (`/v2/issues?page=2`). `None` when it isn't under this origin: another
--| scheme, host or port, or outside the path in front. So following an
--| address never leaves the origin. `None` too for one that a server
--| refuses ([`Http.Target.read`]: a `..`, an escaped line end) or that is
--| over [`Http.Origin.longest`].
def Http.Origin.follow (origin: Http.Origin) (address: Text): Option (List Text, List (Text, Text), Option Text) :=
  let rest <- if address.startsWith "/" then Some address
  else
    match Http.Origin.cut address with
      | Some (secure, host, port, rest) =>
        if secure == origin.secure ∧ host == origin.host ∧ port == origin.port then Some rest else None
      | None => None
  let (segments, query) <- if rest.contains "#" ∨ Http.Origin.longest < rest.utf8.length then None
  else Throw.toOption (() => Http.Target.read rest.utf8)
  let path <- Http.Path.strip origin.under segments
  Some (path, query, if rest.all Http.Call.visible then Some rest else None)

-- One call

--| The most bytes an answer's body may have where a call doesn't say: 1 MiB.
def Http.Call.usualBody: Nat := 1048576

--| A call: a request to an origin, and how long all of it may take, from
--| finding the other side to the last byte of its answer. There is always a
--| limit, 5 seconds unless it is given, since a service that waits for
--| another serves nobody meanwhile.
--|
--| `mostBody` is how many bytes the answer's body may have, 1 MiB
--| ([`Http.Call.usualBody`]) unless it is given. An answer with more is
--| `Unreadable`, whatever its status, and the rest of it isn't received.
--|
--| The request's path is the one after the origin's own
--| ([`Http.Call.onWire`] joins them), so the other side's routes, in
--| memory, see the addresses they are written with.
--|
--| `target` is the whole address after the host as it must be written, for
--| one whose spelling matters: a link that the other side sent, or a path
--| that ends in a slash on purpose. The typed calls fill it in. It is used
--| only where it says the same address as the request
--| ([`Http.Call.written`]).
--|
--| A call prints as [`Http.Call.line`], without what is secret in it.
type Http.Call = {
  to: Http.Origin,
  request: Http.Request,
  within: Duration := Duration.ofSeconds 5,
  mostBody: Nat := Http.Call.usualBody,
  target: Option Text := None
}

--| The call's `target`, if it is one that can be sent for its request: of
--| printed ASCII characters, and either the request's own address
--| ([`Http.Link.text`]) or another spelling that a server reads as the same
--| segments and query ([`Http.Target.read`]). So a target can't send a call
--| anywhere its request doesn't go.
def Http.Call.written (call: Http.Call): Option Text :=
  let segments := call.to.under ++ call.request.path
  let query := call.request.query
  call.target.filter (text =>
    text.all Http.Call.visible
      ∧ (text == Http.Link.text { segments, query }
        ∨ Throw.toOption (() => Http.Target.read text.utf8) == Some (segments, query)))

--| What a request says of the program that sends it where the program
--| doesn't say it itself: the library's name, with no version and nothing
--| of the program or the machine. Many public APIs refuse a request with no
--| `user-agent`, and some ask for the program's name and an address to
--| write to: `Client.withHeaders tracker [("user-agent", "acme-shop (ops@acme.example)")] (() => …)`.
-- RFC 9110 §10.1.5: a user agent SHOULD send one, with no needlessly fine detail in it.
def Http.Client.userAgent: Http.Header := Http.Header.of "user-agent" "stitchwort"

--| The request as it goes over the network: the path with the origin's in
--| front, one `host` header, from the origin, whatever the request had, and
--| a `user-agent` if it had none ([`Http.Client.userAgent`]).
def Http.Call.onWire (call: Http.Call): Http.Request :=
  let port := if call.to.port == Http.Origin.usualPort call.to.secure then "" else ":${call.to.port}"
  let others := call.request.headers.entries.filter (.name != "host")
  let agent := if others.any (.name == "user-agent") then [] else [Http.Client.userAgent]
  { call.request |
    path = call.to.under ++ call.request.path,
    headers = { entries = (Http.Header.parse "host" "${call.to.host}${port}").toList ++ agent ++ others }
  }

--| The call in one line, for a log: `GET https://api.example.com/v2/repos/wort?fields=***`.
--| A query's names are there and its values aren't, since an API may take a
--| token in one. No header is. The path is there whole, so a token that an
--| API takes in its path shows.
def Http.Call.line (call: Http.Call): Text :=
  let query := call.request.query.map (pair => "${Http.Link.encode pair.fst}=***")
  let asked := if query.isEmpty then "" else "?" ++ Text.join query '&'
  "${Http.Link.encode call.request.method.name} ${call.to}${Http.Link.text { segments = call.request.path, query = [] }}${asked}"

--| As [`Http.Call.line`] writes it: no header, no body and no value of the
--| query.
instance Http.Call.instShow: Show Http.Call := Show.fromText Http.Call.line

--| Why a call got no response. `why` is for a log, and holds no token, no
--| header's value and nothing that was received.
--|
--| - `BadCall`: this call can't be sent, whatever the network does. It was
--|   not: nothing has happened over there.
--| - `NotSent`: the network didn't reach the other side in the time there
--|   was. Nothing has happened over there.
--| - `NoAnswer`: it was sent, in whole or in part, and no whole answer
--|   came: the time ran out or the connection was lost. Something may have
--|   happened over there.
--| - `Unreadable`: an answer came, or something in place of one, and it
--|   can't be read: it is too long, or it isn't HTTP as the client reads
--|   it. `status` is what it said, if it got that far. Something may have
--|   happened over there, as after any answer.
type Http.Unanswered =
  | BadCall (why: Text)
  | NotSent (why: Text)
  | NoAnswer (why: Text)
  | Unreadable (why: Text) (status: Option Http.Status)

--| Calling other services. One operation: everything else is a function
--| over it.
ability Http.Client where
  send: Http.Call → {Http.Client} Result Http.Response Http.Unanswered -- sends the request, once, and waits for the whole answer, at most as long as the call says

-- What can go wrong

--| How much of a body [`Http.Misread`] keeps, in characters.
def Http.Misread.kept: Nat := 200

--| An answer that isn't what it was read as: the call ([`Http.Call.line`]),
--| the answer's status (`None` if what came had none that could be read),
--| the reader's own message (`owner: expected an object, found "ada"`), and
--| the start of the body, at most [`Http.Misread.kept`] characters, since
--| `<!DOCTYPE` there usually means that something between the two answered.
--| `start` is empty for an answer that couldn't be received whole.
--|
--| `why` quotes the body, and `start` is some of it, so either may hold what
--| the other side meant to keep between the two, a new token among it. So
--| it prints with `shown`, the same message with `***` for what was in the
--| body ([`Json.Error.shown`]); all of it is [`Http.Misread.inFull`].
type Http.Misread = {
  asked: Text,
  status: Option Http.Status,
  why: Text,
  start: Text := "",
  shown: Text := "***"
}

--| What the answer's status says, for a message: `200`, or that there was
--| none.
def Http.Misread.answered (misread: Http.Misread): Text := match misread.status with
  | Some status => "${status}"
  | None => "something came"

--| What went wrong, for a log or a person: the call, the status and the
--| reader's message, with every value of the body's written `***` and the
--| names of your own type as they are:
--| `GET https://api.example.com/repos/wort: 200, and the answer doesn't read: owner: expected an object, found "***"`.
def Http.Misread.describe (misread: Http.Misread): Text :=
  "${misread.asked}: ${misread.answered}, and the answer doesn't read: ${misread.shown}"

--| All of it, on one line, with the reader's message and the start of the
--| body as they were: for trying out an API, and not for a log, since a
--| body may hold a token.
def Http.Misread.inFull (misread: Http.Misread): Text :=
  "${misread.asked}: ${misread.answered}, and the answer doesn't read: ${misread.why}; it starts ${Json.encodeText misread.start}"

--| As [`Http.Misread.describe`] writes it.
instance Http.Misread.instShow: Show Http.Misread := Show.fromText Http.Misread.describe

--| What went wrong with a typed call. In each, `asked` is the call as
--| [`Http.Call.line`] writes it.
--|
--| - `BadCall`: a call that can't be sent, whoever is there: a hole of the
--|   path holds an empty text, `.` or `..`, a header's value or the token
--|   has a line end in it, or the origin is an `https` one, for now. A
--|   mistake on this side, in the program, its settings or what its own
--|   caller gave it. It wasn't sent, and asking again gives the same.
--| - `NotSent`: the network didn't reach the other side: it is down, or the
--|   way to it is, or the one that gives the tokens
--|   ([`Http.Client.signedInBy`]). Nothing has happened there.
--| - `NoAnswer`: it was sent, and no whole answer came. The other side may
--|   have acted on it.
--| - `Refused`: an answer that isn't a 2xx, whole, so that its body can be
--|   read as the other side's own type for it ([`Http.Problem.refusedAs`]).
--|   A redirect is one of these: none is followed.
--| - `Misread`: an answer came, and isn't what this side said it would be: a
--|   2xx whose body isn't the type promised, a refusal whose body isn't the
--|   type it was read as, one with more bytes than `mostBody`, or one that
--|   isn't HTTP. The other side may have acted on the call: what the
--|   `status` says of that is still so.
--|
--| It prints as [`Http.Problem.describe`], which holds no token that was
--| sent in a header or a query, and no value from the answer's body.
type Http.Problem =
  | BadCall (why: Text) (asked: Text)
  | NotSent (why: Text) (asked: Text)
  | NoAnswer (why: Text) (asked: Text)
  | Refused (response: Http.Response) (asked: Text)
  | Misread (misread: Http.Misread)

--| What went wrong in one line, for a log or a person: the call and what
--| came of it, such as `GET https://api.example.com/repos/wort: refused, 404`.
--| It has no header, no query's value and no value from the answer's body
--| ([`Http.Misread.describe`]).
def Http.Problem.describe: (problem: Http.Problem) → Text
  | BadCall why asked => "${asked}: can't be sent: ${why}"
  | NotSent why asked => "${asked}: not sent: ${why}"
  | NoAnswer why asked => "${asked}: no answer: ${why}"
  | Refused response asked => "${asked}: refused, ${response.status}"
  | Misread misread => misread.describe

--| As [`Http.Problem.describe`] writes it.
instance Http.Problem.instShow: Show Http.Problem := Show.fromText Http.Problem.describe

--| Gives up because of the problem: a `Fail` with
--| [`Http.Problem.describe`]'s words. In a service that is a 500 whose
--| reason is in the log and not in the answer.
def Http.Problem.fail (problem: Http.Problem): {Fail} a := Fail.fail problem.describe

--| Whether the other side is out of order for now, so that asking again later
--| may go better. These are:
--|
--| - `NotSent` and `NoAnswer`: it can't be reached, or is silent.
--| - a refusal of 408 (it waited too long for the request), 429 (too many
--|   requests) or a 5xx, but for 501 and 505, which say that it can't do this
--|   at all.
--| - a `Misread` with one of those statuses: a refusal whose body wasn't
--|   what [`Http.Problem.refusedAs`] was told.
--|
--| Every other problem is a mistake, theirs or ours, that comes back with the
--| next try: another 4xx, a redirect, an answer that isn't the type promised
--| or isn't HTTP, a `BadCall`. In a service the first kind is a 503 to its own
--| caller, and the second a 500 ([`Http.Problem.fail`]).
--|
--| It doesn't say that nothing was done. After a `NoAnswer`, a 408 or a 5xx
--| the other side may have acted on the call, so one that changes something is
--| repeated only if doing it twice does no harm: a `Put`, or a `Post` with an
--| idempotency key (RFC 9110 §9.2.2). When to ask again is
--| [`Http.Problem.retryAfter`].
def Http.Problem.isOutage: (problem: Http.Problem) → Bool
  | BadCall _ _ => False
  | NotSent _ _ => True
  | NoAnswer _ _ => True
  | Refused response _ => response.status.isOutage
  | Misread misread => misread.status.any (.isOutage)

--| How long the other side asks to be left alone, from the `retry-after` of a
--| refusal (RFC 9110 §10.2.3), which is a number of seconds or a date; `now`
--| is for the date, and one that has gone by is no time at all. `None` if it
--| doesn't say, or says something else.
--|
--|     let wait := (problem.retryAfter (Clock.now ())).getOr (Duration.ofSeconds 10)
--|
--| The number is theirs and may be of any size: put a limit to it,
--| `Ord.min wait (Duration.ofHours 1)`, before a program waits so long or
--| saves the moment in a database. A 429 or a 503 often has one, and
--| [`Http.Problem.isOutage`] is true of many problems that have none. To
--| have the call sent again after the wait, [`Http.Client.waiting`].
def Http.Problem.retryAfter (problem: Http.Problem) (now: Instant): Option Duration := match problem with
  | Refused response _ => response.retryAfter now
  | _ => None

--| [`Http.Problem.retryAfter`] of the response itself, whatever its status.
def Http.Response.retryAfter (response: Http.Response) (now: Instant): Option Duration :=
  let asked <- response.headers.get "retry-after"
  match asked.toNat with
    | Some seconds => Some (Duration.ofSeconds seconds)
    | None => (Http.Date.read asked now).map (.since now)

--| The `code` of a refusal written as our own services write them
--| ([`Http.ApiError`]), or `None` for a body of another shape.
def Http.Response.refusalCode (response: Http.Response): Option Text :=
  match (response.json Json).toOption.flatMap (.field "code") with
    | Some (Json.JText code) => Some code
    | _ => None

--| The `code` of one of our own services' refusals: `Some "no_such_postcode"`.
--| `None` for every other problem, and for a refusal with a body of another
--| shape.
def Http.Problem.code: (problem: Http.Problem) → Option Text
  | Refused response _ => response.refusalCode
  | _ => None

-- Headers

--| Why a call's header can't have this name, or `None`: it is no header's
--| name, or the client writes that header itself, since it says where the
--| request goes, where it ends or how the answer comes. In any case, and
--| with `_` for `-`, which some servers read as the same.
def Http.Client.nameFault (name: Text): Option Text :=
  let plain := name.toAsciiLower.replace "_" "-"
  if ¬Http.Header.fine name.toAsciiLower "" then Some "${Json.encodeText name} is no header's name"
  else if Http.Header.framing plain
    ∨ plain ∈ ["host", "accept-encoding", "expect", "keep-alive", "te", "trailer", "upgrade"] then
    Some "the client writes ${plain} itself"
  else None

--| [`Http.Client.nameFault`], and that a header for a secret isn't written
--| out as text, where a log would show it.
def Http.Client.textFault (name: Text): Option Text := match Http.Client.nameFault name with
  | Some why => Some why
  | None =>
    if Http.Header.signsIn name then
      Some
        "${name.toAsciiLower} holds a secret: ${if name.toAsciiLower == "authorization" then "Client.signedIn or Client.signedInBasic" else "Client.signedIn"} sends it, as a Secret"
    else None

--| Why a call can't have headers of these names, or `[]`. The names of
--| headers written at a call are checked when it is compiled, and the
--| values, which may be known only then, when it runs
--| ([`Http.Request.withHeaders`]).
def Http.Client.headerFaults (names: List Text): List Text := names.filterMap Http.Client.textFault

--| The header of a call, or why it can't be sent, without its value.
def Http.Client.header (name value: Text): Result Http.Header Text := match Http.Client.textFault name with
  | Some why => Err why
  | None =>
    (Http.Header.parse name value).toResult
      "the value of the header ${name.toAsciiLower} has a control character, such as a line end"

--| The request with these headers, each a name and a value, in place of any
--| it had with those names: `request.withHeaders [("if-none-match", tag)]`.
--| `Err` says why one can't be sent: a value with a line end in it, or a
--| name that a program can't set ([`Http.Client.headerFaults`]). The words
--| have no value in them. A typed call does this with its `headers`.
def Http.Request.withHeaders (request: Http.Request): (headers: List (Text, Text)) → Result Http.Request Text
  | [] => Ok request
  | [first, ..rest] => (Result.traverse [first, ..rest] ((name, value) => Http.Client.header name value)).map (added =>
    let kept := request.headers.entries.filter (old => ¬added.any (.name == old.name))
    { request | headers = { entries = kept ++ added } })

--| Runs `prog` with these headers on every call it makes to `to`, for what
--| an API wants of each: a version, the type of the answer, who is calling.
--|
--|     Client.withHeaders tracker [("accept", "application/vnd.tracker+json"), ("x-api-version", "3")] (() => …)
--|
--| A header that a call has already stays as the call has it, so one call can
--| differ (`headers`, of [`Http.Client.call`]) and of two of these the inner one
--| counts. A call to any other origin is passed on as it is. A header the
--| client writes itself, such as `host` or `content-length`, doesn't
--| compile, and neither does one for a secret, which is
--| [`Http.Client.signedIn`]'s. A value that can't be sent, with a line end
--| in it, makes the call a `BadCall`.
def Http.Client.withHeaders (to: Http.Origin) (headers: List (Text, Text))
    [auto settable: Http.Client.headerFaults (headers.map (.fst)) = []] (prog: () → {Http.Client | e} a):
    {Http.Client | e} a :=
  handle prog() with
    | return result => result
    | Http.Client.send call, resume =>
      if call.to != to then resume (Http.Client.send call)
      else
        let missing := headers.filter (header => (call.request.headers.get header.fst).isNone)
        match call.request.withHeaders missing with
          | Ok request => resume (Http.Client.send { call | request })
          | Err why => resume (Err (Http.Unanswered.BadCall why))

--| Runs `prog` with each pause cut short at `deadline`, which is a time of
--| [`Clock.elapsed`] in microseconds.
def Http.Client.pausingUntil (deadline: Nat) (prog: () → {Clock | e} a): {Clock | e} a :=
  handle prog() with
    | return result => result
    | Clock.now _, resume => resume (Clock.now ())
    | Clock.elapsed _, resume => resume (Clock.elapsed ())
    | Clock.pause length, resume =>
      Clock.pause (Duration.ofMicros (Nat.min length.toMicros (deadline - (Clock.elapsed ()).toMicros)))
      resume ()

--| Runs `prog` with one limit of time for all its calls together, beside
--| the one that each has: `Client.allWithin (Duration.ofSeconds 8) (() => Client.pages …)`.
--| A call gets what is left of it if that is less than its own `within`, and
--| with nothing left it is `NotSent`. The time starts when `prog` does, and
--| whatever `prog` does between its calls counts. A [`Clock.pause`] inside
--| ends when the time does, so that waiting ([`Http.Client.waiting`]) can't
--| go past it either.
def Http.Client.allWithin (total: Duration) (prog: () → {Http.Client, Clock | e} a): {Http.Client, Clock | e} a :=
  let deadline := (Clock.elapsed ()).toMicros + total.toMicros
  handle Http.Client.pausingUntil deadline prog with
    | return result => result
    | Http.Client.send call, resume =>
      let left := deadline - (Clock.elapsed ()).toMicros
      if left == 0 then
        resume (Err (Http.Unanswered.NotSent "the ${total.toMillis} ms for all the calls together had gone"))
      else
        let within := Duration.ofMicros (Nat.min call.within.toMicros left)
        resume (Http.Client.send { call | within })

-- Typed calls

--| The target of a request made from a path, if the path was given a slash
--| at its end ([`Http.Path.slash`]).
def Http.Origin.slashed (to: Http.Origin) (path: Http.Path a) (request: Http.Request): Option Text :=
  if path.endsInSlash then Some (Http.Link.text { segments = to.under ++ request.path, query = request.query })
  else None

--| The body of an answer as an `a`, or the `Misread` that says why not.
def Http.Client.reads (asked: Text) (response: Http.Response) (a: Type) [auto codec: Json.Codec a]:
    Result a Http.Problem :=
  let misread := (why shown: Text) =>
    Misread {
      asked,
      status = Some response.status,
      why,
      -- No character takes more than four bytes.
      start = (response.body.take (4 * Http.Misread.kept)).toTextLossy.take Http.Misread.kept,
      shown
    }
  match response.body.toText with
    | None => Err (misread "the body isn't UTF-8" "the body isn't UTF-8")
    | Some text => (Json.decodeText [a := a] text).mapError (error => misread error.message error.shown)

--| A refusal read as the other side's own type for it, whatever its status
--| is: for an API whose every refusal has one shape,
--| `problem.refusedAs GitHubError`. Another problem stays as it was, and a
--| refusal whose body isn't an `a` is a `Misread`, with the refusal's
--| status. For one status, [`Http.Problem.refusedWith`].
def Http.Problem.refusedAs (problem: Http.Problem) (a: Type) [auto codec: Json.Codec a]: Result a Http.Problem :=
  match problem with
    | Refused response asked => Http.Client.reads asked response a
    | _ => Err problem

--| A refusal with this status read as the other side's own type for it, as
--| [`Http.Problem.refusedAs`] does; one with another status stays as it
--| was. For an API that answers 422 with an `Invalid`:
--|
--|     match Client.call Post tracker Tracker.open (name, draft) Issue with
--|       | Ok issue => Ok (Created issue)
--|       | Err problem => (problem.refusedWith Status.unprocessable Invalid).map Rejected
def Http.Problem.refusedWith (problem: Http.Problem) (status: Http.Status) (a: Type) [auto codec: Json.Codec a]:
    Result a Http.Problem :=
  match problem with
    | Refused response _ => if response.status == status then problem.refusedAs a else Err problem
    | _ => Err problem

--| Sends the call, and gives the whole answer if it is a 2xx. (An
--| [`Http.Status`] is 200 or more, so a 1xx is never an answer.)
def Http.Client.sent (call: Http.Call): {Http.Client} Result Http.Response Http.Problem :=
  match Http.Client.send call with
    | Ok response => if response.status.code < 300 then Ok response else Err (Refused response call.line)
    | Err (Http.Unanswered.BadCall why) => Err (BadCall why call.line)
    | Err (Http.Unanswered.NotSent why) => Err (NotSent why call.line)
    | Err (Http.Unanswered.NoAnswer why) => Err (NoAnswer why call.line)
    | Err (Http.Unanswered.Unreadable why status) => Err (Misread { asked = call.line, status, why, shown = why })

--| Why a path whose holes hold these is no address.
def Http.Client.noAddress: Text := "a hole of its path is empty, `.` or `..`"

--| The request for `method` at the path, sent, and the answer whole if it
--| is a 2xx: for one with no body, such as a 204, or whose headers matter.
--| [`Http.Client.call`] reads the body too, and says what `within`,
--| `mostBody` and `headers` are.
def Http.Client.callWhole (method: Http.Method) (to: Http.Origin) (path: Http.Path a) (holes: a)
    (within: Duration := Duration.ofSeconds 5) (mostBody: Nat := Http.Call.usualBody) (headers: List (Text, Text) := [])
    [auto settable: Http.Client.headerFaults (headers.map (.fst)) = []]:
    {Http.Client} Result Http.Response Http.Problem :=
  match Http.Request.to method path holes with
    | Some request =>
      match request.withHeaders headers with
        | Ok request => Http.Client.sent { to, request, within, mostBody, target = to.slashed path request }
        | Err why => Err (BadCall why ({ to, request }: Http.Call).line)
    | None =>
      Err (BadCall Http.Client.noAddress ({ to, request = Http.Request.printed method path holes }: Http.Call).line)

--| A typed call: the request for `method` at the path, given what its holes
--| hold (its `.body` hole included), and the answer's body read as a `b`.
--| `Client.call Get tracker Tracker.repo "wort" Repo` is an `Ok` of a
--| `Repo`, or the [`Http.Problem`] that a `match` takes apart. It is sent
--| once. After the type come, where they are wanted:
--|
--| - `(within := Duration.ofSeconds 30)`: how long all of it may take, 5
--|   seconds unless it is given.
--| - `(mostBody := 8 * 1048576)`: how many bytes the answer's body may have,
--|   1 MiB unless it is given. A longer one is a `Misread`.
--| - `(headers := [("idempotency-key", key)])`: headers of this call, each in
--|   place of one that it had. The names are checked when compiled, as
--|   [`Http.Client.withHeaders`] says, which is for the headers that every
--|   call to an API has. With a value that can't be sent, one with a line
--|   end in it, the call is a `BadCall`.
--|
--| For a path with no holes, [`Http.Client.callFixed`].
def Http.Client.call (method: Http.Method) (to: Http.Origin) (path: Http.Path a) (holes: a) (b: Type)
    [auto codec: Json.Codec b] (within: Duration := Duration.ofSeconds 5)
    (mostBody: Nat := Http.Call.usualBody) (headers: List (Text, Text) := [])
    [auto settable: Http.Client.headerFaults (headers.map (.fst)) = []]:
    {Http.Client} Result b Http.Problem :=
  match Http.Client.callWhole method to path holes (within := within) (mostBody := mostBody) (headers := headers) with
    | Ok response =>
      let asked: Http.Call := { to, request = Http.Request.printed method path holes }
      Http.Client.reads asked.line response b
    | Err problem => Err problem

--| [`Http.Client.call`] for a path with no holes, as [`Http.Route.fixed`] and
--| [`Http.Endpoint.fixed`] are for a service:
--| `Client.callFixed Get tracker (Path.from "health") Health`.
def Http.Client.callFixed (method: Http.Method) (to: Http.Origin) (path: Http.FixedPath) (b: Type)
    [auto codec: Json.Codec b] (within: Duration := Duration.ofSeconds 5)
    (mostBody: Nat := Http.Call.usualBody) (headers: List (Text, Text) := [])
    [auto settable: Http.Client.headerFaults (headers.map (.fst)) = []]:
    {Http.Client} Result b Http.Problem :=
  Http.Client.call method to path.path () b (within := within) (mostBody := mostBody) (headers := headers)

--| [`Http.Client.call`] for a caller with nothing to decide: a problem is a
--| `Fail` with [`Http.Problem.describe`]'s words.
def Http.Client.callOrFail (method: Http.Method) (to: Http.Origin) (path: Http.Path a) (holes: a) (b: Type)
    [auto codec: Json.Codec b] (within: Duration := Duration.ofSeconds 5)
    (mostBody: Nat := Http.Call.usualBody) (headers: List (Text, Text) := [])
    [auto settable: Http.Client.headerFaults (headers.map (.fst)) = []]:
    {Http.Client, Fail} b :=
  match Http.Client.call method to path holes b (within := within) (mostBody := mostBody) (headers := headers) with
    | Ok answer => answer
    | Err problem => problem.fail

-- Signing in

--| What an `authorization` header says of this user and password by HTTP
--| Basic. It is as secret as they are.
def Http.Client.basic (user password: Std.Secret): Text :=
  "Basic " ++ Base64.encode "${user.reveal}:${password.reveal}".utf8

--| Whether a header can carry this text as a token, just as it is: it isn't
--| empty, and every character is a printed ASCII one. So a token with a
--| line end after it, as a file or an environment variable often leaves
--| one, can't be sent.
def Http.Header.carries (token: Text): Bool := token != "" ∧ token.all (char => 33 ≤ char.toNat ∧ char.toNat ≤ 126)

--| The request with this token and no other: `authorization: Bearer TOKEN`
--| in place of any `authorization` header it had
--| ([`Http.Request.withBearerCarries`]). `None` if a header can't carry
--| the token ([`Http.Header.carries`]). The request still prints with the
--| token as `***`. For a call, [`Http.Client.signedIn`] does this.
def Http.Request.withBearer (request: Http.Request) (token: Std.Secret): Option Http.Request :=
  if Http.Header.carries token.reveal then
    (Http.Header.parse "authorization" ("Bearer " ++ token.reveal)).map (header =>
      { request | headers = { entries = [header, ..request.headers.entries.filter (.name != "authorization")] } })
  else None

--| The request with this key in a header of its own, `x-api-key: KEY`, in
--| place of any header it had of that name. `None` if a header can't carry
--| the key ([`Http.Header.carries`]) or have the name. The request prints
--| with the key as `***`, whatever the header is called. For a call,
--| [`Http.Client.signedIn`] does this.
def Http.Request.withKey (request: Http.Request) (header: Text) (key: Std.Secret): Option Http.Request :=
  if Http.Header.carries key.reveal then
    (Http.Header.parse header key.reveal).map (parsed =>
      let others := request.headers.entries.filter (.name != parsed.name)
      { request | headers = { entries = [{ parsed | secret = True }, ..others] } })
  else None

--| Sends the call with the token on it, as [`Http.Client.signedIn`] says, or
--| says that it can't: a token that no header can carry is a `BadCall`,
--| never a call without it.
def Http.Client.sendSigned (call: Http.Call) (token: Std.Secret) (header: Text := "authorization"):
    {Http.Client} Result Http.Response Http.Unanswered :=
  let signed :=
    if header.toAsciiLower == "authorization" then call.request.withBearer token else call.request.withKey header token
  match signed with
    | Some request => Http.Client.send { call | request }
    | None => Err (Http.Unanswered.BadCall "its token is empty, or has a character no token has, such as a line end")

--| Runs `prog` with the token on every call it makes to `to`, so that none
--| of them can forget it: `Client.signedIn tracker token (() => …)`. The
--| token goes to that origin only, its path in front included; a call to
--| any other is passed on as it is. Two APIs are two of these, one inside
--| the other.
--|
--| The token is sent as `authorization: Bearer TOKEN`. For an API that takes
--| a key in a header of its own, name the header, and the key is sent there
--| just as it is: `Client.signedIn tracker key (header := "x-api-key") (() => …)`.
--| Either prints as `***`. For a user and a password, or an API that takes
--| its key as the user of HTTP Basic, [`Http.Client.signedInBasic`].
--|
--| The token is the same for as long as `prog` runs, and a 401 is the call's
--| answer. For one that has to be fetched, or that runs out,
--| [`Http.Client.signedInBy`].
--|
--| Nothing here refuses to send a token over `http`, which anybody on the
--| way can read: give it an `https` origin.
def Http.Client.signedIn (to: Http.Origin) (token: Std.Secret) (header: Text := "authorization")
    [auto named: Http.Client.nameFault header = None] (prog: () → {Http.Client | e} a):
    {Http.Client | e} a :=
  handle prog() with
    | return result => result
    | Http.Client.send call, resume =>
      resume (if call.to != to then Http.Client.send call else Http.Client.sendSigned call token (header := header))

--| A token that a sign-in gave, and how long it lasts from then on, where the
--| API says: `{ secret = Secret.of answer.accessToken, lasts = Some (Duration.ofSeconds 3600) }`.
--| It prints with the token as `***`.
type Http.Token = { secret: Std.Secret, lasts: Option Duration := None }

--| How long the token is used before another is fetched: all the time that it
--| lasts but the end, a tenth of it and at most 30 seconds, so that none runs
--| out on its way. `None` for one that doesn't say how long it lasts.
def Http.Token.usedFor (token: Http.Token): Option Duration := token.lasts.map (lasts =>
  let all := lasts.toMicros
  Duration.ofMicros (all - Nat.min (all / 10) (Duration.ofSeconds 30).toMicros))

--| A token in use, and the time of [`Clock.elapsed`] from which another is
--| fetched before a call is sent.
type Http.Token.Held = { secret: Std.Secret, until: Option Duration }

--| The token, held since `at`. `None` for one that no header can carry: it
--| isn't kept, so the next call signs in again.
def Http.Token.heldSince (token: Http.Token) (at: Duration): Option Http.Token.Held :=
  if Http.Header.carries token.secret.reveal then
    Some { secret = token.secret, until = token.usedFor.map (time => Duration.ofMicros (at.toMicros + time.toMicros)) }
  else None

--| What a call comes to that has no token because signing in failed: nothing
--| happened over there, and whether asking again may help is as for the
--| sign-in ([`Http.Problem.isOutage`]). It has the sign-in's own line, which
--| holds no secret.
def Http.Problem.unsigned (problem: Http.Problem): Http.Unanswered :=
  let why := "there is no token for it: ${problem}"
  if problem.isOutage then Http.Unanswered.NotSent why else Http.Unanswered.BadCall why

--| Runs `prog` with a token on every call it makes to `to`, as
--| [`Http.Client.signedIn`] does, and gets the token itself, by `signIn`:
--|
--|     import Std (Duration, Http, Result, SafeNat, Secret, Text)
--|     import Std.Http (Client, Origin, Path, Problem)
--|     import Std.Http.Method (Post)
--|
--|     @[json]
--|     type Granted = { token: Text, seconds: SafeNat }
--|
--|     --| Changes the key for a token.
--|     def signIn (login: Origin) (key: Secret) (): {Client} Result Http.Token Problem :=
--|       (Client.call Post login (Path.from "token" |> .form) [("key", key.reveal)] Granted).map (granted =>
--|         { secret = Secret.of granted.token, lasts = Some (Duration.ofSeconds granted.seconds.toNat) })
--|
--| and then `Client.signedInBy api (signIn login key) (() => …)`. OAuth 2's
--| client credentials are an example in the guide's chapter 12.
--|
--| It signs in at the first call and not before, and keeps the token for the
--| calls after it. It signs in again:
--|
--| - before a call, when the time that the token lasts is nearly over
--|   ([`Http.Token.usedFor`]), counted from before it was asked for;
--| - when the other side answers 401. The call is then sent once more, with
--|   its time limit again. A 401 to a token just fetched is the answer.
--|
--| So one call signs in once at most. If that fails, the call is a `NotSent`
--| where asking again later may help, or else a `BadCall`, with the sign-in's
--| own problem in its words ([`Http.Problem.unsigned`]).
--|
--| **The token is kept for as long as `prog` runs.** Put this round the whole
--| program in `main`, `Client.signedInBy api (signIn login key) (() => Http.serveWith respond)`,
--| and not round each request's calls, which would sign in for each request.
--|
--| `signIn` runs outside, so a call that it makes doesn't carry the token,
--| and may go to the same origin. It may be a program with abilities of its
--| own. `(first := some)` is a token to begin with, such as one saved from an
--| earlier run, with the time it still has. `header` is as for `signedIn`.
def Http.Client.signedInBy (to: Http.Origin) (signIn: () → {Http.Client, Clock | e} Result Http.Token Http.Problem)
    (first: Option Http.Token := None) (header: Text := "authorization")
    [auto named: Http.Client.nameFault header = None] (prog: () → {Http.Client, Clock | e} a):
    {Http.Client, Clock | e} a :=
  let go: Option Http.Token.Held → {Http.Client, Clock | e} a :=
    handle prog() with
      | return result => _ => result
      | Http.Client.send call, resume => held =>
        if call.to != to then resume (Http.Client.send call) held
        else
          let now := Clock.elapsed ()
          let inUse := held.filter (.until.all (until => now < until))
          let answer := inUse.map (token => Http.Client.sendSigned call token.secret (header := header))
          let refused := match answer with
            | Some (Ok response) => response.status == Http.Status.unauthorized
            | _ => False
          match if refused then None else answer with
            | Some answer => resume answer held
            | None =>
              let asked := Clock.elapsed ()
              match signIn() with
                | Ok token =>
                  resume (Http.Client.sendSigned call token.secret (header := header)) (token.heldSince asked)
                | Err problem => resume (Err problem.unsigned) None
  go (first.flatMap (.heldSince (Clock.elapsed ())))

--| Why HTTP Basic can't carry this user and password (RFC 7617 §2), or
--| `None`, in words that hold neither: a colon in the user would end it,
--| and no control character may be sent. Both empty are refused as an empty
--| token is, since that is a secret that was never set.
def Http.Client.basicFault (user password: Std.Secret): Option Text :=
  let control := (text: Text) => text.any (char => char.toNat < 32 ∨ char.toNat == 127)
  if user.reveal == "" ∧ password.reveal == "" then Some "its user name and its password are both empty"
  else if user.reveal.contains ":" then Some "its user name has a colon, which HTTP Basic can't carry"
  else if control user.reveal then Some "its user name has a control character, such as a line end"
  else if control password.reveal then Some "its password has a control character, such as a line end"
  else None

--| The request signed by HTTP Basic (RFC 7617): `authorization: Basic …`,
--| the user, a colon and the password in Base64, in place of any
--| `authorization` header it had ([`Http.Request.withBasicCarries`]). Text
--| that isn't ASCII goes as UTF-8. `Err` says why it can't be sent
--| ([`Http.Client.basicFault`]). The request prints with the header as `***`.
--| For a call, [`Http.Client.signedInBasic`] does this.
def Http.Request.withBasic (request: Http.Request) (user password: Std.Secret): Result Http.Request Text :=
  match Http.Client.basicFault user password with
    | Some why => Err why
    | None =>
      match Http.Header.parse "authorization" (Http.Client.basic user password) with
        | Some header =>
          let others := request.headers.entries.filter (.name != "authorization")
          Ok { request | headers = { entries = [header, ..others] } }
        | None => Err "its user name and password make no header"

--| Runs `prog` with a user and a password on every call it makes to `to`,
--| by HTTP Basic (RFC 7617), as [`Http.Client.signedIn`] does with a token:
--| they go to that origin only, its path in front included.
--|
--|     Client.signedInBasic billing (Secret.of "ada") (password := password) (() => …)
--|
--| An API that takes its key as the user, with no password, is
--| `Client.signedInBasic billing key (() => …)`. That is why the user is a
--| `Secret` too. Neither is printed, plain or in Base64: the header prints
--| as `***`.
--|
--| A user with a colon in it, or a control character in either, such as the
--| line end after a password read from a file, makes the call a `BadCall`,
--| and nothing is sent.
--|
--| Base64 hides nothing: over `http` anybody on the way can read both. Give
--| it an `https` origin.
def Http.Client.signedInBasic (to: Http.Origin) (user: Std.Secret)
    (password: Std.Secret := Std.Secret.of "") (prog: () → {Http.Client | e} a):
    {Http.Client | e} a :=
  handle prog() with
    | return result => result
    | Http.Client.send call, resume =>
      if call.to != to then resume (Http.Client.send call)
      else
        match call.request.withBasic user password with
          | Ok request => resume (Http.Client.send { call | request })
          | Err why => resume (Err (Http.Unanswered.BadCall why))

-- Pages

--| A list read in pages that wasn't read to its end, and the items of the
--| pages that were read, in order. `Broken` is a page that couldn't be had;
--| `TooMany` is as many pages as were allowed, with another after them.
type Http.Unfinished (a: Type) =
  | Broken (items: List a) (problem: Http.Problem)
  | TooMany (items: List a)

--| What went wrong in one line, for a log or a person, with how many items
--| were read and none of them.
def Http.Unfinished.describe: (unfinished: Http.Unfinished a) → Text
  | Broken items problem => "${problem.describe} (after ${items.length} items)"
  | TooMany items => "more pages than are allowed (after ${items.length} items)"

--| [`Http.Client.pages`] from `cursor` on, after the pages whose items are
--| `got`, newest first.
def Http.Client.pagesFrom (items: page → List a) (next: page → Option cursor)
    (ask: Option cursor → {e} Result page Http.Problem) (got: List (List a)) (cursor: Option cursor):
    (most: Nat) → {e} Result (List a) (Http.Unfinished a)
  | 0 => Err (TooMany got.reverse.concat)
  | Succ most =>
    match ask cursor with
      | Err problem => Err (Broken got.reverse.concat problem)
      | Ok page =>
        match next page with
          | None => Ok [items page, ..got].reverse.concat
          | Some after => Http.Client.pagesFrom items next ask [items page, ..got] (Some after) most

--| The items of a list that an API gives a page at a time, each page saying
--| where the next one starts. `ask` gets a page, the first for `None`;
--| `items` and `next` read it. It asks for each page once, in order, stops at
--| the first with no next, and never asks for more than `most`:
--|
--|     Client.pages (most := 20)
--|       (cursor => Client.call Get tracker Tracker.issues (name, cursor) IssuePage)
--|       (.items)
--|       (.next)
--|
--| For an API that says where the next page is in a header,
--| [`Http.Client.linkedPages`].
def Http.Client.pages (most: Nat) (ask: Option cursor → {e} Result page Http.Problem)
    (items: page → List a) (next: page → Option cursor):
    {e} Result (List a) (Http.Unfinished a) :=
  Http.Client.pagesFrom items next ask [] None most

--| One link of a `link` header (RFC 8288 §3): the address between `<` and
--| `>`, as it was written, and its parameters in order, names in lower
--| case. (An [`Http.Link`] is an address of our own.)
type Http.WebLink = { target: Text, params: List (Text, Text) }

--| A quoted text (RFC 9110 §5.6.4), after its first `"`.
def Http.WebLink.quoted(): {Parse Char} Text :=
  let chars := Parse.many (() =>
    match Parse.optional (() => Parse.char '\\') with
      | Some _ => Parse.satisfy "a character" (_ => True)
      | None => Parse.satisfy "a character of the quoted text" (char => char ≠ '"' ∧ char ≠ '\\'))
  Parse.char '"'
  Text.fromList chars

--| Spaces and tabs, perhaps none.
def Http.WebLink.blanks(): {Parse Char} () :=
  let _ := Parse.takeWhile (char => char == ' ' ∨ char == '\t')
  ()

--| A name or value that isn't quoted: one or more of a header name's
--| characters, in any case.
def Http.WebLink.token(): {Parse Char} Text :=
  let token := Parse.takeWhile (char => char.isAsciiAlphanumeric ∨ Http.Header.tokenChar char.toNat)
  if token == "" then Parse.expected "a name"
  token

--| One link: `<address>` and then `; name=value` any number of times.
def Http.WebLink.one(): {Parse Char} Http.WebLink :=
  Parse.char '<'
  let target := Parse.takeWhile (char => char ≠ '>' ∧ char ≠ '<' ∧ char ≠ '"' ∧ char ≠ ' ')
  Parse.char '>'
  let params := Parse.many (() =>
    Http.WebLink.blanks()
    Parse.char ';'
    Http.WebLink.blanks()
    let name := Http.WebLink.token()
    Http.WebLink.blanks()
    let value := match Parse.optional (() => Parse.char '=') with
      | None => ""
      | Some _ =>
        Http.WebLink.blanks()
        match Parse.optional (() => Parse.char '"') with
          | Some _ => Http.WebLink.quoted()
          | None => Http.WebLink.token()
    (name.toAsciiLower, value))
  { target, params }

--| The links of a `link` header's value, in order, or why it isn't one. The
--| whole value must read: `<https://api.example.com/issues?page=2>; rel="next", <…>; rel="last"`.
def Http.WebLink.read (value: Text): Result (List Http.WebLink) Text := Fail.toResult (() =>
  Parse.line value (() =>
    Http.WebLink.blanks()
    let links := Parse.sepBy1 Http.WebLink.one (() =>
      Http.WebLink.blanks()
      Parse.char ','
      Http.WebLink.blanks())
    Http.WebLink.blanks()
    links.toList))

--| Whether the link is for the relation, which is one of the words of its
--| first `rel`, in any case (RFC 8288 §3.3). A link with an `anchor` is about
--| another address than the one asked for, so it is for none.
def Http.WebLink.isFor (link: Http.WebLink) (relation: Text): Bool :=
  let words := ((link.params.lookup "rel").getOr "").toAsciiLower.split ' '
  relation ∈ words.toList ∧ (link.params.lookup "anchor").isNone

--| The address of the page after this answer, from its `link` headers: the
--| one link with `rel="next"`. `Ok None` if there is none, and `Err` if a
--| header doesn't read or two links disagree.
def Http.Response.nextLink (response: Http.Response): Result (Option Text) Text :=
  match Result.traverse (response.headers.getAll "link") Http.WebLink.read with
    | Err why => Err "the link header: ${why}"
    | Ok links =>
      match (links.concat.filter (.isFor "next")).map (.target) with
        | [] => Ok None
        | [target, ..others] =>
          if others.all (== target) then Ok (Some target) else Err "the link header has two next pages"

--| One page of [`Http.Client.linkedPages`], and the call for the page after
--| it, whose address goes as the other side wrote it.
def Http.Client.linkedPage (call: Http.Call) (page: Type) [auto codec: Json.Codec page]:
    {Http.Client} Result (page, Option Http.Call) Http.Problem :=
  match Http.Client.sent call with
    | Err problem => Err problem
    | Ok response =>
      let misread := (why shown: Text) => Misread { asked = call.line, status = Some response.status, why, shown }
      match (Http.Client.reads call.line response page, response.nextLink) with
        | (Err problem, _) => Err problem
        | (_, Err why) => Err (misread why "the link header names no one next page")
        | (Ok read, Ok None) => Ok (read, None)
        | (Ok read, Ok (Some next)) =>
          match call.to.follow next with
            | Some (path, query, target) => Ok (read, Some { call | request = { call.request | path, query }, target })
            | None =>
              let outside := (address: Text) => "the next page isn't an address under ${call.to}: ${address}"
              Err (misread (outside (Json.encodeText next)) (outside "\"***\""))

--| The items of a list that an API gives a page at a time, with the next
--| page's address in a `link` header marked `rel="next"` (RFC 8288). `page`
--| is the type of a page and `items` finds the items in one, as in
--| [`Http.Client.pages`]:
--| `Client.linkedPages (most := 20) tracker Tracker.issues name IssuePage (.data)`.
--| Where each page is a bare JSON list, as GitHub's are, the page is the
--| items: `Client.linkedPages (most := 20) tracker Tracker.issues name (List Issue) id`, with `import Std (id)`.
--| Each page is asked for once, with a GET, and no more than `most` of them.
--|
--| A header that doesn't read, or a next page that isn't under the origin
--| ([`Http.Origin.follow`]), ends it with a `Misread`: no other machine is
--| ever asked. `within`, `mostBody` and `headers` are for each page
--| ([`Http.Client.call`]); a limit for all of them together is
--| [`Http.Client.allWithin`].
def Http.Client.linkedPages (most: Nat) (to: Http.Origin) (path: Http.Path a) (holes: a) (page: Type)
    [auto codec: Json.Codec page] (items: page → List b) (within: Duration := Duration.ofSeconds 5)
    (mostBody: Nat := Http.Call.usualBody) (headers: List (Text, Text) := [])
    [auto settable: Http.Client.headerFaults (headers.map (.fst)) = []]:
    {Http.Client} Result (List b) (Http.Unfinished b) :=
  let first: Http.Call := { to, request = Http.Request.printed Get path holes, within, mostBody }
  if path.addresses first.request.path then
    match first.request.withHeaders headers with
      | Ok request =>
        let start := { first | request, target = to.slashed path request }
        Http.Client.pages most (next => Http.Client.linkedPage (next.getOr start) page) (read => items read.fst) (.snd)
      | Err why => Err (Broken [] (BadCall why first.line))
  else Err (Broken [] (BadCall Http.Client.noAddress first.line))

-- Pretend networks, for tests

--| Runs `prog` with every call answered by `respond`, in memory:
--| `Client.answeredBy routes.answer (() => …)`, with the other side's own
--| routes, or a few written for the test on the paths the calls use. It is
--| the request alone that `respond` sees: whatever origin it was for is
--| taken for this one, and the time limit plays no part.
def Http.Client.answeredBy (respond: Http.Request → {e} Http.Response) (prog: () → {Http.Client | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Http.Client.send call, resume => resume (Ok (respond call.request))

--| Runs `prog` with every call failing in this way:
--| `Client.failing (Unanswered.NotSent "connection refused") (() => …)` is
--| the other side being down.
def Http.Client.failing (how: Http.Unanswered) (prog: () → {Http.Client | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Http.Client.send _, resume => resume (Err how)

--| What each call comes to: `answers 0 call` the first, `answers 1 call` the
--| next, an answer or a failure. A theorem about every `answers: Client.Answers`
--| is about whatever the other side does, a call that succeeds the second time
--| included.
def Http.Client.Answers: Type := (made: Nat) → (call: Http.Call) → Result Http.Response Http.Unanswered

--| [`Http.Client.given`] for a program that has made `made` calls before.
def Http.Client.givenFrom (answers: Http.Client.Answers) (made: Nat) (prog: () → {Http.Client | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Http.Client.send call, resume => before => resume (answers before call) (before + 1)
  run made

--| Runs `prog` with its calls answered in turn, in memory, by
--| [`Http.Client.Answers`]:
--| `Client.given (made _ => if made == 0 then Err (NoAnswer "3 s") else Ok answer) (() => …)`
--| is an API that is slow once. For theorems about any answers at all:
--| [`Sql.StepsCalling`] is one for a program with a database.
def Http.Client.given (answers: Http.Client.Answers) (prog: () → {Http.Client | e} a): {e} a :=
  Http.Client.givenFrom answers 0 prog

-- Tests

def Http.Tests.Client.api: Http.Origin := Http.Origin.of "https://api.example.com/v2"

def Http.Tests.Client.item: Http.Path (Text, Option Text) :=
  Http.Path.from "items" |> .hole (Http.Hole.text "name") |> .query (Http.Hole.text "key")

def Http.Tests.Client.get (name: Text): {Http.Client} Result Nat Http.Problem :=
  Http.Client.call Get Http.Tests.Client.api Http.Tests.Client.item (name, Some "k3y") Nat [codec := Json.digits]

--| Every call the program made, in order, each answered by `respond`.
def Http.Tests.Client.watched (respond: Http.Request → Http.Response) (prog: () → {Http.Client} a):
    (List Http.Call, a) :=
  Emit.toList (() =>
    handle prog() with
      | return result => result
      | Http.Client.send call, resume =>
        Emit.emit call
        resume (Ok (respond call.request)))

test "Http.Origin: what is read, and that it is written back" :=
  ["https://api.example.com", "http://localhost:8080", "https://API.example.com:443/v2/", "http://[::1]:81/a/b%20c",
    "HTTP://a:80"].map
    (address => (Http.Origin.parse address).map (.text))
    == [
      Some "https://api.example.com",
      Some "http://localhost:8080",
      Some "https://api.example.com/v2",
      Some "http://[::1]:81/a/b%20c",
      Some "http://a"
    ]

test "Http.Origin: what isn't one" :=
  ["", "api.example.com", "ftp://a", "https://", "https:///v2", "https://ada:pw@a", "https://a:0", "https://a:65536",
    "https://a:080", "https://a:", "https://a b", "https://a\r\nx: y", "https://a?x=1", "https://a/v2?",
    "https://a/v2#x", "https://a//b", "https://a/../b", "https://[::1]x"].filter
    (address => (Http.Origin.parse address).isSome)
    == []

test "Http.Origin.fromEnv: names the variable and not what it held" :=
  let read := (held: Text) =>
    Fail.toResult (() => Env.fixed [("API", held)] (() => Http.Origin.fromEnv "API")) |> .map (.text)
  read "http://a/v2" == Ok "http://a/v2"
    ∧ read "http://ada:pw@a" == Err "API: expected an address such as http://127.0.0.1:8080/v2"
    ∧ read "https://a/v2" == Err "API: an https address, and calls can be sent to http ones only, so far"

test "Http.Origin.follow: only what is under the origin" :=
  ["https://api.example.com/v2/items?page=2", "/v2/items", "https://api.example.com:443/v2",
    "https://api.example.com/v3/items", "http://api.example.com/v2/items", "https://evil.example/v2/items",
    "https://api.example.com.evil.example/v2", "https://api.example.com@evil.example/v2", "//evil.example/v2",
    "/v2/../v3", "?page=2", "/v2/items#x"].map
    (address => (Http.Tests.Client.api.follow address).map ((path, query, _) => (path, query)))
    == [
      Some (["items"], [("page", "2")]),
      Some (["items"], []),
      Some ([], []),
      None,
      None,
      None,
      None,
      None,
      None,
      None,
      None,
      None
    ]

test "Http.Origin.follow: the address is kept as it was written, and refused with a line end or past its length" :=
  let kept := (address: Text) => (Http.Tests.Client.api.follow address).map ((_, _, target) => target)
  let long := (count: Nat) => "/v2/${"a".repeat (count - 4)}"
  [
    kept "https://api.example.com/v2/items/?q=foo+bar&raw&t=a:b/c,d%2F",
    kept "/v2/items?a=é",
    kept "/v2/items?a=b%0Ac",
    kept "/v2/items?a=b\nc"
  ]
    == [Some (Some "/v2/items/?q=foo+bar&raw&t=a:b/c,d%2F"), Some None, None, None]
    ∧ [long 8192, long 8193].map (address => (kept address).isSome) == [True, False]

test "Http.Call.written: only a spelling of the request's own address" :=
  let call: Http.Call := { to = Http.Tests.Client.api, request = Http.Test.get "/items/?q=a%2Bb" }
  ["/v2/items/?q=a+b", "/v2/items/?q=a%2Bb", "/v2/items/?q=a%2bb", "/v2/items?q=a+b", "/v3/items/?q=a+b",
    "/v2/items/?q=a+b HTTP/1.1\r\nx: y", "/v2/items/?q=a+b#c"].map
    (target => ({ call | target = Some target }.written).isSome)
    == [True, True, True, False, False, False, False]

test "Http.Call: printed, it has no query's value, header or body, and its method makes no second line" :=
  let request := (Http.Test.postText "/items?key=s3cret" "s3cret").withHeader "x-note" "s3cret"
  let call: Http.Call :=
    { to = Http.Tests.Client.api, request = { request | method = Http.Method.Other "GET\n200 forged" } }
  "${call}" == "GET%0A200%20forged https://api.example.com/v2/items?key=***"

test "Http.Request.withHeaders: one content-type, in place of the body's own" :=
  let request := Http.Request.printed Post Http.Tests.Client.note "a"
  (request.withHeaders [("content-type", "application/vnd.x+json")]).map (.headers.getAll "content-type")
    == Ok ["application/vnd.x+json"]

test "Http.Call.onWire: the origin's path in front, and its host whatever the request said" :=
  let request := (Http.Test.get "/items/a?key=1").withHeader "host" "other" |> .withHeader "accept" "*/*"
  let to := Http.Origin.of "http://localhost:8080/v2"
  ({ to, request }: Http.Call).onWire.toBytes.toText
    == Some "GET /v2/items/a?key=1 HTTP/1.1\r\nhost: localhost:8080\r\nuser-agent: stitchwort\r\naccept: */*\r\n\r\n"

test "Http.Client.call: each way it can go, in words that hold no query's value and nothing of a body" :=
  let answered := (respond: Http.Request → Http.Response) =>
    "${Http.Client.answeredBy respond (() => Http.Tests.Client.get "a b")}"
  let failing := (how: Http.Unanswered) => "${Http.Client.failing how (() => Http.Tests.Client.get "a b")}"
  [
    answered (_ => Http.Response.ofText Http.Status.ok "application/json" "7"),
    answered (_ => Http.Response.ofText Http.Status.ok "application/json" "\"s3cret\""),
    answered (_ => Http.Response.ofText Http.Status.notFound "text/plain" "s3cret"),
    failing (Http.Unanswered.NotSent "connection refused"),
    failing (Http.Unanswered.NoAnswer "nothing in 5 s"),
    failing (Http.Unanswered.BadCall "no"),
    failing (Http.Unanswered.Unreadable "the body is over 9 bytes" (Some Http.Status.ok)),
    failing (Http.Unanswered.Unreadable "it isn't HTTP" None),
    "${Http.Client.answeredBy (_ => Http.noContent) (() => Http.Tests.Client.get "..")}"
  ]
    == ["Ok 7",
      "Err (GET https://api.example.com/v2/items/a%20b?key=***: 200, and the answer doesn't read: expected a whole number, found \"***\")",
      "Err (GET https://api.example.com/v2/items/a%20b?key=***: refused, 404)",
      "Err (GET https://api.example.com/v2/items/a%20b?key=***: not sent: connection refused)",
      "Err (GET https://api.example.com/v2/items/a%20b?key=***: no answer: nothing in 5 s)",
      "Err (GET https://api.example.com/v2/items/a%20b?key=***: can't be sent: no)",
      "Err (GET https://api.example.com/v2/items/a%20b?key=***: 200, and the answer doesn't read: the body is over 9 bytes)",
      "Err (GET https://api.example.com/v2/items/a%20b?key=***: something came, and the answer doesn't read: it isn't HTTP)",
      "Err (GET https://api.example.com/v2/items/..?key=***: can't be sent: a hole of its path is empty, `.` or `..`)"]

test "Http.Misread: keeps the reader's message and a bounded start of the body" :=
  let page := "<html>" ++ Text.join (List.replicate 500 "é") ' '
  match Http.Client.answeredBy (_ => Http.okText "text/html" page) (() => Http.Tests.Client.get "a") with
    | Err (Misread misread) =>
      misread.why == "line 1, column 1: expected a value, found '<'"
        ∧ misread.describe.endsWith "line 1, column 1: expected a value, found ***"
        ∧ misread.start == page.take 200
        ∧ misread.inFull.contains "it starts \"<html>é"
        ∧ ¬misread.describe.contains "html"
    | _ => False

@[json]
type Http.Tests.Client.Held = {
  @[json.name "weight_gram"] grams: SafeNat,
  rates: Map Text SafeNat := Map.empty
}

--| What a log is told of this body, read as an `a`.
def Http.Tests.Client.misreads (a: Type) [auto codec: Json.Codec a] (body: Text): Text :=
  match Http.Client.reads "GET x" (Http.okText "application/json" body) a with
    | Ok _ => "read"
    | Err problem => (problem.describe.stripPrefix "GET x: 200, and the answer doesn't read: ").getOr problem.describe

test "Http.Misread.describe: the names of our type are shown, and nothing of the body" :=
  [
    Http.Tests.Client.misreads Http.Tests.Client.Held "{\"weight\":7}",
    Http.Tests.Client.misreads Http.Tests.Client.Held "{\"weight_gram\":\"s3cret, found null\"}",
    Http.Tests.Client.misreads Http.Tests.Client.Held "{\"weight_gram\":7,\"rates\":{\"s3cret\":\"x\"}}",
    Http.Tests.Client.misreads Http.Tests.Client.Held "{\"weight_gram\":9007199254740992}",
    Http.Tests.Client.misreads Http.Tests.Client.Held "{\"s3cret\":1,\"s3cret\":2}",
    Http.Tests.Client.misreads Http.Tests.Client.Held "null",
    Http.Tests.Client.misreads Instant "\"s3cret\"",
    Http.Tests.Client.misreads (Map Nat Text) "{\"s3cret\":\"x\"}"
  ]
    == ["missing field \"weight_gram\"", "weight_gram: expected a whole number, found \"***\"",
      "rates.***: expected a whole number, found \"***\"",
      "weight_gram: expected a whole number from 0 to 9007199254740991, found ***",
      "line 1, column 13: the key \"***\" a second time", "expected an object, found null",
      "expected a moment such as \"2026-12-24T14:08:01Z\" (six decimals at most), found \"***\"",
      "refused by the type's own check"]

test "Http.Client.call: a number where a text was wanted isn't in the words for a log" :=
  let read := () => Http.Client.call Get Http.Tests.Client.api (Http.Path.from "pin").path () Text
  match Http.Client.answeredBy (_ => Http.okText "application/json" "1250") read with
    | Err problem => ¬problem.describe.contains "1250" ∧ problem.describe.contains "expected text"
    | Ok _ => False

test "Http.Client.call: the time limit is always there, and is the one given" :=
  let limits := (prog: () → {Http.Client} Result Nat Http.Problem) =>
    (Http.Tests.Client.watched (_ => Http.noContent) prog).fst.map (.within.toMillis)
  let slow := () =>
    Http.Client.call Get Http.Tests.Client.api Http.Tests.Client.item
      ("a", None)
      Nat
      [codec := Json.digits]
      (within := Duration.ofSeconds 30)
  limits (() => Http.Tests.Client.get "a") ++ limits slow == [5000, 30000]

test "Http.Client.callFixed: a path with no holes" :=
  let ask := () => Http.Client.callFixed Get Http.Tests.Client.api (Http.Path.from "health" |> .at "db") Text
  let (calls, answer) := Http.Tests.Client.watched (_ => Http.ok "up") ask
  (calls.map (call => "${call}"), answer.toOption) == (["GET https://api.example.com/v2/health/db"], Some "up")

test "Http.Client.allWithin: each call gets what is left of the time, and with none left isn't sent" :=
  let (given, said) := Emit.toList (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      handle Http.Client.allWithin (Duration.ofSeconds 6) (() =>
        [1, 2, 3, 4].map (_ => "${Http.Tests.Client.get "a"}")) with
        | return result => result
        | Http.Client.send call, resume =>
          Emit.emit call.within.toMillis
          Clock.pause (Duration.ofMillis 2500)
          resume (Ok (Http.okText "application/json" "7"))))
  (given, said)
    == (
      [5000, 3500, 1000],
      ["Ok 7", "Ok 7", "Ok 7",
        "Err (GET https://api.example.com/v2/items/a?key=***: not sent: the 6000 ms for all the calls together had gone)"]
    )

test "Http.Client.callWhole: an answer with no body" :=
  Http.Client.answeredBy (_ => Http.noContent) (() =>
    Http.Client.callWhole Http.Method.Delete Http.Tests.Client.api Http.Tests.Client.item ("a", None))
    |> .toOption
    |> .map (.status)
    == Some Http.Status.noContent

test "Http.Client.callOrFail: the answer, or a Fail with the problem's words" :=
  let ask := () =>
    Http.Client.callOrFail Get Http.Tests.Client.api Http.Tests.Client.item ("a", None) Nat [codec := Json.digits]
  Fail.toResult (() => Http.Client.answeredBy (_ => Http.okText "application/json" "7") ask) == Ok 7
    ∧ Fail.toResult (() => Http.Client.answeredBy (_ => Http.noContent) ask)
      == Err
          "GET https://api.example.com/v2/items/a: 204, and the answer doesn't read: line 1, column 1: expected a value, found the end"

test "Http.Problem.isOutage: what may go better later, by status and by kind" :=
  let status := (code: Http.Status) => (Refused (Http.Response.empty code) "GET /").isOutage
  let misread := (status: Option Http.Status) => (Misread { asked = "GET /", status, why = "" }).isOutage
  [408, 429, 500, 502, 503, 504, 599].all (code => (Http.Status.parse code).any status)
    ∧ [301, 400, 401, 402, 404, 409, 410, 422, 501, 505].all (code =>
      (Http.Status.parse code).any (code => ¬status code))
    ∧ [NotSent "" "", NoAnswer "" ""].all (.isOutage)
    ∧ ¬(BadCall "" "").isOutage
    ∧ [None, Some Http.Status.ok, Some Http.Status.serviceUnavailable].map misread == [False, False, True]

test "Http.Problem.retryAfter: seconds, a date in each of its three forms, and what is neither" :=
  let now := Instant.at (Date.of 1994 11 6) 8 49 7
  let asked := (text: Text) =>
    let error := (Http.busy "").withHeaders [("retry-after", text)]
    (Refused error.toResponse "GET /").retryAfter now |> .map (.toSeconds)
  ["120", "Sun, 06 Nov 1994 08:49:37 GMT", "Sunday, 06-Nov-94 08:49:37 GMT", "Sun Nov  6 08:49:37 1994"].map asked
    == [Some 120, Some 30, Some 30, Some 30]
    ∧ ["Sun, 06 Nov 1994 08:49:00 GMT", "Sun Nov 16 08:49:07 1994", "Sun, 06 Nov 1994 08:49:60 GMT"].map asked
      == [Some 0, Some 864000, Some 52]
    ∧ ["-1", "1.5", "soon", "Sun, 31 Feb 1994 08:49:37 GMT", "Sun, 06 Nov 1994 08:49:37 CET"].all (text =>
      (asked text).isNone)
    ∧ ((Refused (Http.Response.empty Http.Status.serviceUnavailable) "GET /").retryAfter now).isNone

test "Http.Date.read: what Http.Date.text writes, and two digits of a year by the clock" :=
  let now := Instant.at (Date.of 2026 12 26) 19 0 0
  let year := (text: Text) => (Http.Date.read text now).map (.date.year)
  Http.Date.read (Http.Date.text now) now == Some now
    ∧ ["76", "77", "00", "26"].map (two => year "Sunday, 06-Nov-${two} 08:49:37 GMT")
      == [Some 2076, Some 1977, Some 2000, Some 2026]

test "Http.Problem.code, refusedAs and refusedWith: our own services' code, and another's body as its type" :=
  let problemOf := (response: Http.Response) =>
    match Http.Client.answeredBy (_ => response) (() => Http.Tests.Client.get "a") with
      | Ok _ => None
      | Err problem => Some problem
  let ours := problemOf (Http.answer (_ => Http.refuse Http.Status.notFound "no_such_item" "no") (Http.Test.get "/"))
  let theirs := problemOf (Http.respond Http.Status.unprocessable ["name"])
  let read := (problem: Option Http.Problem) (status: Http.Status) =>
    problem.flatMap (.refusedWith status (List Text) |> .toOption)
  (ours.flatMap (.code), theirs.flatMap (.code)) == (Some "no_such_item", None)
    ∧ read theirs Http.Status.unprocessable == Some ["name"]
    ∧ read theirs Http.Status.notFound == None
    ∧ read ours Http.Status.notFound == None
    ∧ theirs.flatMap (.refusedAs (List Text) |> .toOption) == Some ["name"]

--| What each call carried and where it went, under a sign-in by `signIn`
--| that begins with the token `old`, or with none, for an API that takes only
--| `good`.
def Http.Tests.Client.signed (good: Text) (signIn: () → {Http.Client, Clock} Result Http.Token Http.Problem)
    (first: Option Http.Token := Some { secret = Std.Secret.of "old" }) (prog: () → {Http.Client, Clock} a):
    (List (Text, Option Text), a) :=
  let respond := (request: Http.Request) =>
    if request.path == ["open"] ∨ request.bearer.any (.same (Std.Secret.of good)) then
      Http.okText "application/json" "7"
    else Http.Response.empty Http.Status.unauthorized
  let (calls, result) := Http.Tests.Client.watched respond (() =>
    Clock.fixed (Instant.ofSeconds 0) (() => Http.Client.signedInBy Http.Tests.Client.api signIn (first := first) prog))
  (calls.map (call => ("${call.to}/${Text.join call.request.path '/'}", call.request.bearer.map .reveal)), result)

--| A sign-in that calls another origin and gives this token, for this many seconds.
def Http.Tests.Client.granted (token: Text) (seconds: Option Nat) (): {Http.Client} Result Http.Token Http.Problem :=
  let asked := Http.Client.callWhole Post (Http.Origin.of "https://login.example.com") (Http.Path.from "open").path ()
  asked.map (_ => { secret = Std.Secret.of token, lasts = seconds.map Duration.ofSeconds })

test "Http.Client.signedInBy: with no token it signs in at the first call, and keeps the token" :=
  let twice := () => ((Http.Tests.Client.get "a").isOk, (Http.Tests.Client.get "b").isOk)
  Http.Tests.Client.signed "new" (Http.Tests.Client.granted "new" None) (first := None) twice
    == (
      [
        ("https://login.example.com/open", None),
        ("https://api.example.com/v2/items/a", Some "new"),
        ("https://api.example.com/v2/items/b", Some "new")
      ],
      (True, True)
    )

test "Http.Client.signedInBy: a program that makes no call doesn't sign in" :=
  Http.Tests.Client.signed "new" (Http.Tests.Client.granted "new" None) (first := None) (() => 3) == ([], 3)

test "Http.Client.signedInBy: a 401 has a token fetched and the call sent once more, and later calls use the new one" :=
  let twice := () => ((Http.Tests.Client.get "a").isOk, (Http.Tests.Client.get "b").isOk)
  Http.Tests.Client.signed "new" (Http.Tests.Client.granted "new" (Some 3600)) twice
    == (
      [
        ("https://api.example.com/v2/items/a", Some "old"),
        ("https://login.example.com/open", None),
        ("https://api.example.com/v2/items/a", Some "new"),
        ("https://api.example.com/v2/items/b", Some "new")
      ],
      (True, True)
    )

test "Http.Client.signedInBy: a token just fetched that is refused is the answer, after one sign-in" :=
  let (calls, answer) :=
    Http.Tests.Client.signed "none" (Http.Tests.Client.granted "newer" None) (() => Http.Tests.Client.get "a")
  (calls.map (.snd), "${answer}")
    == ([Some "old", None, Some "newer"], "Err (GET https://api.example.com/v2/items/a?key=***: refused, 401)")

--| Which calls signed in, one call after each pause of so many seconds, with
--| a token that lasts so many.
def Http.Tests.Client.signsIn (lasts: Nat) (pauses: List Nat): List Bool :=
  let calls :=
    (Http.Tests.Client.signed "new" (Http.Tests.Client.granted "new" (Some lasts)) (first := None) (() =>
      pauses.forEach (seconds =>
        Clock.pause (Duration.ofSeconds seconds)
        let _ := Http.Tests.Client.get "a"
        ()))).fst
  calls.map (.snd |> .isNone)

test "Http.Client.signedInBy: a new token before the end of the old one, 30 seconds or a tenth of its time" :=
  Http.Tests.Client.signsIn 3600 [5, 3569, 1, 1] == [True, False, False, True, False, False]
    ∧ Http.Tests.Client.signsIn 10 [0, 8, 1] == [True, False, False, True, False]

test "Http.Client.signedInBy: a token to begin with is used for the time it has left" :=
  let saved: Http.Token := { secret = Std.Secret.of "new", lasts = Some (Duration.ofSeconds 100) }
  let calls :=
    (Http.Tests.Client.signed "new" (Http.Tests.Client.granted "new" None) (first := Some saved) (() =>
      let _ := Http.Tests.Client.get "a"
      Clock.pause (Duration.ofSeconds 90)
      Http.Tests.Client.get "b")).fst
  calls.map (.snd) == [Some "new", None, Some "new"]

test "Http.Client.signedInBy: a sign-in that fails is what the call comes to, an outage only if the sign-in's is" :=
  let answer := (status: Http.Status) =>
    let signIn := () => Err (Refused (Http.Response.empty status) "POST https://login.example.com/open")
    (Http.Tests.Client.signed "new" signIn (first := None) (() => Http.Tests.Client.get "a"))
  let (none, down) := answer Http.Status.serviceUnavailable
  let (_, wrong) := answer Http.Status.unauthorized
  let isOutage := matches | Err problem if Http.Problem.isOutage problem
  none == []
    ∧ isOutage down
    ∧ ¬isOutage wrong
    ∧ "${wrong}"
      == "Err (GET https://api.example.com/v2/items/a?key=***: can't be sent: there is no token for it: POST https://login.example.com/open: refused, 401)"

test "Http.Client.signedIn: the token goes to no other origin, scheme, port or path in front" :=
  let elsewhere := () =>
    ["https://other.example/v2", "http://api.example.com/v2", "https://api.example.com:444/v2",
      "https://api.example.com"].forEach
      (address =>
        match Http.Origin.parse address with
          | Some to =>
            let _ := Http.Client.callWhole Get to (Http.Path.from "open").path ()
            ()
          | None => ())
  (Http.Tests.Client.signed "old" (Http.Tests.Client.granted "new" None) elsewhere).fst.map (.snd)
    == [None, None, None, None]

test "Http.Client.signedIn: a token no header can carry is a failure, and nothing is sent" :=
  ["", "abc\n", "a b", "abc\r\nx-role: admin", "é"].all (token =>
    let (calls, answer) := Http.Tests.Client.watched (_ => Http.okText "application/json" "7") (() =>
      Http.Client.signedIn Http.Tests.Client.api (Std.Secret.of token) (() => Http.Tests.Client.get "a"))
    calls.isEmpty
      ∧ (match answer with
        | Err (BadCall why _) => token == "" ∨ ¬why.contains token
        | _ => False))

test "Http.Client.signedInBy: a token that can't be sent is a failure without it, and the next call signs in again" :=
  let twice := () => ("${Http.Tests.Client.get "a"}", "${Http.Tests.Client.get "b"}")
  let (calls, (first, second)) :=
    Http.Tests.Client.signed "new" (Http.Tests.Client.granted "n3w\n" None) (first := None) twice
  calls.map (.snd) == [None, None]
    ∧ [first, second].all (answer => answer.contains "can't be sent" ∧ ¬answer.contains "n3w")

test "Http.Token: printed as ***" :=
  ¬"${({ secret = Std.Secret.of "t0ken", lasts = Some (Duration.ofSeconds 5) }: Http.Token)}".contains "t0ken"

test "Http.Request.withBearer: in place of the header there was, and printed as ***" :=
  let request := (Http.Test.get "/").withHeader "authorization" "Basic YTpi" |> .withHeader "x-a" "1"
  (request.withBearer (Std.Secret.of "abc")).map (signed =>
    (signed.headers.getAll "authorization", "${signed.headers}"))
    == Some (["Bearer abc"], "{ entries = [authorization: ***, x-a: 1] }")

--| The headers of each call made, as they are, secrets too.
def Http.Tests.Client.carried (prog: () → {Http.Client} a): List (List (Text, Text)) :=
  let (calls, _) := Http.Tests.Client.watched (_ => Http.okText "application/json" "7") prog
  calls.map (.request.headers.entries.map (header => (header.name, header.value)))

def Http.Tests.Client.note: Http.Path Text := Http.Path.from "notes" |> .body Text

test "Http.Client.call: its headers, in any case, in place of what the path gives" :=
  let key := "k-1"
  Http.Tests.Client.carried (() =>
    let _ :=
      Http.Client.call Post Http.Tests.Client.api Http.Tests.Client.note "a" Text
        (headers := [("Idempotency-Key", key), ("content-type", "application/merge-patch+json")])
    ())
    == [[("idempotency-key", "k-1"), ("content-type", "application/merge-patch+json")]]

test "Http.Client.call: a header's value with a line end is a failure without it in the words, and nothing is sent" :=
  ["a\r\nx-role: admin", "a\n", "\u{0}"].all (tag =>
    let (calls, answer) := Http.Tests.Client.watched (_ => Http.okText "application/json" "\"b\"") (() =>
      Http.Client.call Get Http.Tests.Client.api
        (Http.Path.from "notes").path
        ()
        Text
        (headers := [("if-none-match", tag)]))
    calls.isEmpty
      ∧ (match answer with
        | Err (BadCall why _) =>
          why == "the value of the header if-none-match has a control character, such as a line end"
        | _ => False))

test "Http.Client.headerFaults: what the client writes itself, a secret's header, and what is no name" :=
  Http.Client.headerFaults ["accept", "X-Api-Version", "content-type", "user-agent", "if-none-match"] == []
    ∧ ["Host", "content-length", "Transfer-Encoding", "transfer_encoding", "connection", "accept-encoding",
      "Authorization", "cookie", "x-api-key", "", "a b", "a:", "a\r\nb"].all
      (name => (Http.Client.headerFaults [name]).length == 1)

--| A call to this origin with these headers of its own.
def Http.Tests.Client.sending (to: Http.Origin) (headers: List (Text, Text)): {Http.Client} () :=
  let _ := (Http.Test.get "/").withHeaders headers |> .map (request => Http.Client.send { to, request })
  ()

test "Http.Client.withHeaders: on every call to its origin, but for what the call or an inner one says, and to no other" :=
  Http.Tests.Client.carried (() =>
    Http.Client.withHeaders Http.Tests.Client.api [("accept", "a/b"), ("x-version", "1")] (() =>
      Http.Tests.Client.sending Http.Tests.Client.api []
      Http.Tests.Client.sending Http.Tests.Client.api [("x-version", "2")]
      Http.Tests.Client.sending (Http.Origin.of "https://other.example") []
      Http.Client.withHeaders Http.Tests.Client.api [("X-Version", "3")] (() =>
        Http.Tests.Client.sending Http.Tests.Client.api [])))
    == [
      [("accept", "a/b"), ("x-version", "1")],
      [("x-version", "2"), ("accept", "a/b")],
      [],
      [("x-version", "3"), ("accept", "a/b")]
    ]

test "Http.Client.withHeaders: a value that can't be sent is a failure, and nothing is sent" :=
  let (calls, answer) := Http.Tests.Client.watched (_ => Http.okText "application/json" "7") (() =>
    Http.Client.withHeaders Http.Tests.Client.api [("x-version", "s3cret\n")] (() => Http.Tests.Client.get "a"))
  (calls.length, "${answer}")
    == (
      0,
      "Err (GET https://api.example.com/v2/items/a?key=***: can't be sent: the value of the header x-version has a control character, such as a line end)"
    )

test "Http.Client.signedInBy: a key in a header of its own, printed as ***, fetched anew, and sent to no other origin" :=
  let respond := (request: Http.Request) =>
    if request.headers.get "x-acme" == Some "new" then Http.okText "application/json" "7"
    else Http.Response.empty Http.Status.unauthorized
  let (calls, answer) := Http.Tests.Client.watched respond (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Http.Client.signedInBy Http.Tests.Client.api
        (() => Ok { secret = Std.Secret.of "new" })
        (first := Some { secret = Std.Secret.of "old" })
        (header := "X-Acme")
        (() =>
          let _ := Http.Client.callWhole Get (Http.Origin.of "https://other.example") (Http.Path.from "open").path ()
          Http.Tests.Client.get "a")))
  (calls.map (.request.headers.get "x-acme"), answer.toOption) == ([None, Some "old", Some "new"], Some 7)
    ∧ calls.all (call => ¬"${call}".contains "old" ∧ ¬"${call}".contains "new")

test "Http.Client.signedIn: a key no header can carry is a failure, and nothing is sent" :=
  let (calls, answer) := Http.Tests.Client.watched (_ => Http.okText "application/json" "7") (() =>
    Http.Client.signedIn Http.Tests.Client.api (Std.Secret.of "k3y\n") (header := "x-api-key") (() =>
      Http.Tests.Client.get "a"))
  calls.isEmpty ∧ "${answer}".contains "can't be sent" ∧ ¬"${answer}".contains "k3y"

test "Http.Client.signedInBasic: RFC 7617's two examples, and a key with no password" :=
  let sent := (user password: Text) =>
    Http.Tests.Client.carried (() =>
      Http.Client.signedInBasic Http.Tests.Client.api (Std.Secret.of user) (password := Std.Secret.of password) (() =>
        Http.Tests.Client.sending Http.Tests.Client.api []))
  let keyed := Http.Tests.Client.carried (() =>
    Http.Client.signedInBasic Http.Tests.Client.api (Std.Secret.of "sk_test") (() =>
      Http.Tests.Client.sending Http.Tests.Client.api []))
  (sent "Aladdin" "open sesame", sent "test" "123£", keyed)
    == (
      [[("authorization", "Basic QWxhZGRpbjpvcGVuIHNlc2FtZQ==")]],
      [[("authorization", "Basic dGVzdDoxMjPCow==")]],
      [[("authorization", "Basic c2tfdGVzdDo=")]]
    )

test "Http.Client.signedInBasic: on every call to its origin, a next page's too, and to no other" :=
  let address := (call: Http.Call) => "${call.to}/${Text.join call.request.path '/'}"
  let signed := (third: Text) =>
    let (calls, _) := Http.Tests.Client.watched (Http.Tests.Client.linked third) (() =>
      Http.Client.signedInBasic Http.Tests.Client.api (Std.Secret.of "key") (() =>
        let _ := Http.Client.callWhole Get (Http.Origin.of "https://other.example") (Http.Path.from "a").path ()
        let _ := Http.Client.callWhole Get (Http.Origin.of "http://api.example.com/v2") (Http.Path.from "b").path ()
        Http.Client.linkedPages (most := 5) Http.Tests.Client.api (Http.Path.from "items").path () (List Text) (items =>
          items)))
    calls.map (call => (address call, (call.request.headers.get "authorization").isSome))
  signed "/v2/items?page=3"
    == [
      ("https://other.example/a", False),
      ("http://api.example.com/v2/b", False),
      ("https://api.example.com/v2/items", True),
      ("https://api.example.com/v2/items", True),
      ("https://api.example.com/v2/items", True)
    ]
    ∧ (signed "https://other.example/items").all ((to, carries) => carries == to.startsWith "https://api.example.com/")

test "Http.Client.signedInBasic: a user or a password that can't be sent is a failure without it, and nothing is sent" :=
  let asked := (user password: Text) =>
    let (calls, answer) := Http.Tests.Client.watched (_ => Http.okText "application/json" "7") (() =>
      Http.Client.signedInBasic Http.Tests.Client.api (Std.Secret.of user) (password := Std.Secret.of password) (() =>
        Http.Tests.Client.get "a"))
    (calls.length, "${answer}")
  let why := (words: Text) => (0, "Err (GET https://api.example.com/v2/items/a?key=***: can't be sent: ${words})")
  asked "ad:a" "hunter2" == why "its user name has a colon, which HTTP Basic can't carry"
    ∧ asked "ada\r\n" "hunter2" == why "its user name has a control character, such as a line end"
    ∧ asked "ada" "hunter2\n" == why "its password has a control character, such as a line end"
    ∧ asked "ada" "hunter\u{7f}" == why "its password has a control character, such as a line end"
    ∧ asked "" "" == why "its user name and its password are both empty"
    ∧ (asked "" "hunter2").fst == 1
    ∧ (asked "ada" "a:b").fst == 1

test "Http.Client.signedInBasic: neither the user nor the password is shown, plain or in Base64" :=
  let refused := (_: Http.Request) => Http.Response.empty Http.Status.unauthorized
  let (calls, answer) := Http.Tests.Client.watched refused (() =>
    Http.Client.signedInBasic Http.Tests.Client.api
      (Std.Secret.of "Aladdin")
      (password := Std.Secret.of "open sesame")
      (() => Http.Tests.Client.get "a"))
  let shown := "${calls} ${answer} ${calls.map (.line)}"
  calls.length == 1 ∧ ["Aladdin", "open sesame", "QWxhZGRpbjpvcGVuIHNlc2FtZQ"].all (text => ¬shown.contains text)

--| An API of three pages, linked, whose second page's next is `third`.
def Http.Tests.Client.linked (third: Text) (request: Http.Request): Http.Response :=
  let linked := (response: Http.Response) (value: Text) =>
    { response | headers = { entries = response.headers.entries ++ (Http.Header.parse "link" value).toList } }
  match (request.path, request.query) with
    | (["items"], []) => linked (Http.ok ["a", "b"]) "<https://api.example.com/v2/items?page=2>; rel=\"next\""
    | (["items"], [("page", "2")]) => linked (Http.ok ["c"]) "</v2/items>; rel=\"first\", <${third}>; rel=\"next\""
    | (["items"], [("page", "3")]) => Http.ok ["d"]
    | _ => Http.Response.empty Http.Status.notFound

test "Http.Client: the limit on an answer's body is always there, and is the one given, on every page" :=
  let limits := (prog: () → {Http.Client} ()) =>
    (Http.Tests.Client.watched (Http.Tests.Client.linked "/v2/items?page=3") prog).fst.map (call =>
      (call.mostBody, call.request.headers.get "x-a"))
  let items := (Http.Path.from "items").path
  limits (() =>
    let _ := Http.Client.call Get Http.Tests.Client.api items () (List Text)
    let _ := Http.Client.call Get Http.Tests.Client.api items () (List Text) (mostBody := 9)
    let _ :=
      Http.Client.linkedPages
        (most := 5)
        Http.Tests.Client.api
        items
        ()
        (List Text)
        id
        (mostBody := 8)
        (headers := [("x-a", "1")])
    ())
    == [(1048576, None), (9, None), (8, Some "1"), (8, Some "1"), (8, Some "1")]

test "Http.Client.pages: stops at the last page, at the limit, and at a page that fails, keeping what was read" :=
  let ask := (cursor: Option Nat) =>
    let page := cursor.getOr 1
    Emit.emit page
    if page == 4 then Err (NotSent "down" "GET x") else Ok page
  let read := (most last: Nat) =>
    let (asked, result) := Emit.toList (() =>
      Http.Client.pages most ask (page => [page * 10, page * 10 + 1]) (page =>
        if page < last then Some (page + 1) else None))
    match result with
      | Ok items => (asked, items, "")
      | Err unfinished => (asked, unfinished.items, unfinished.describe)
  [read 5 2, read 2 2, read 1 2, read 0 2, read 9 9]
    == [
      ([1, 2], [10, 11, 20, 21], ""),
      ([1, 2], [10, 11, 20, 21], ""),
      ([1], [10, 11], "more pages than are allowed (after 2 items)"),
      ([], [], "more pages than are allowed (after 0 items)"),
      ([1, 2, 3, 4], [10, 11, 20, 21, 30, 31], "GET x: not sent: down (after 6 items)")
    ]

test "Http.WebLink.read: links, their parameters, and what isn't one" :=
  Http.WebLink.read "<https://a/x?page=2,3>; rel=\"next\", </y> ;REL = last; title=\"a, \\\"b\\\"; c\""
    == Ok [
      { target = "https://a/x?page=2,3", params = [("rel", "next")] },
      { target = "/y", params = [("rel", "last"), ("title", "a, \"b\"; c")] }
    ]
    ∧ ["", "https://a; rel=next", "<https://a; rel=next", "<a>; rel=\"next", "<a>; rel=", "<a>; =next", "<a> rel=next",
      "<a>; rel=next junk", "<a>,", "<a b>; rel=next"].all
      (value => (Http.WebLink.read value).isErr)

test "Http.Response.nextLink: one of the relations in any case, no anchor, and no two that disagree" :=
  let next := (values: List Text) =>
    let entries := values.filterMap (value => Http.Header.parse "link" value)
    ({ Http.noContent | headers = { entries } }: Http.Response).nextLink |> .mapError (_ => ())
  [
    next [],
    next ["<a>; rel=prev", "<b>; rel=\"last NEXT\""],
    next ["<a>; rel=next; anchor=\"/x\""],
    next ["<a>; rel=prev; rel=next"],
    next ["<a>; rel=next, <a>; rel=next"],
    next ["<a>; rel=next, <b>; rel=next"],
    next ["nonsense"]
  ]
    == [Ok None, Ok (Some "b"), Ok None, Ok None, Ok (Some "a"), Err (), Err ()]

test "Http.Client.linkedPages: every page in order, and never one outside the origin" :=
  let read := (third: Text) =>
    let (calls, result) := Http.Tests.Client.watched (Http.Tests.Client.linked third) (() =>
      Http.Client.linkedPages (most := 5) Http.Tests.Client.api (Http.Path.from "items").path () (List Text) id)
    match result with
      | Ok items => (calls.length, items, "")
      | Err unfinished => (calls.length, unfinished.items, unfinished.describe)
  [read "/v2/items?page=3", read "https://evil.example/v2/items?page=3"]
    == [
      (3, ["a", "b", "c", "d"], ""),
      (
        2,
        ["a", "b"],
        "GET https://api.example.com/v2/items?page=***: 200, and the answer doesn't read: the next page isn't an address under https://api.example.com/v2: \"***\" (after 2 items)"
      )
    ]

@[json]
type Http.Tests.Client.Page = { data: List Text }

test "Http.Client.linkedPages: pages that are objects, with the items in a field" :=
  let respond := (request: Http.Request) =>
    let page := (data: List Text) => Http.ok ({ data }: Http.Tests.Client.Page)
    if request.query == [] then (page ["a", "b"]).withHeader "link" "</v2/items?page=2>; rel=next" else page ["c"]
  let read := () =>
    Http.Client.linkedPages
      (most := 5)
      Http.Tests.Client.api
      (Http.Path.from "items").path
      ()
      Http.Tests.Client.Page
      (.data)
  match Http.Client.answeredBy respond read with
    | Ok items => items == ["a", "b", "c"]
    | Err _ => False

test "Http.Client.given: each call gets its own answer, a failure or a response" :=
  let answers: Http.Client.Answers := made _ =>
    if made == 0 then Err (Http.Unanswered.NoAnswer "nothing in 5 s")
    else Ok (Http.Response.ofText Http.Status.ok "application/json" "${made}")
  Http.Client.given answers (() => List.range 0 3 |> .map (_ => (Http.Tests.Client.get "a").toOption))
    == [None, Some 1, Some 2]
