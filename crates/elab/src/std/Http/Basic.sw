import Http.Method (Get)
import Http.Problem (Refused)

--| HTTP Basic (RFC 7617) for a service: who the caller says they are, by a
--| user name and a password, and the refusal that asks for them.
--| [`Http.Request.basic`] reads what [`Http.Client.signedInBasic`] sends
--| ([`Http.Request.basicReadsWithBasic`]).
--|
--|   import Std (Fail, Http, Secret, Throw)
--|   import Std.Http (ApiError, Client, Origin, Path, Request, Response, Route)
--|   import Std.Http.Method (Get)
--|
--|   def respond (password: Secret) (request: Request): {Throw ApiError, Fail} Response :=
--|     if request.basic.any (.is (Secret.of "ada") password) then
--|       Http.Routes.respond [Route.fixed Get (Path.from "reports") (() => Http.ok "all well")] request
--|     else Throw.throw (Http.notSignedInBasic (realm := "reports"))
--|
--|   test "ada reads the reports with the password" :=
--|     let to := Origin.of "https://reports.example.com"
--|     Client.answeredBy (Http.answer (respond (Secret.of "tandem"))) (() =>
--|       Client.signedInBasic to (Secret.of "ada") (password := Secret.of "tandem") (() =>
--|         Client.callFixed Get to (Path.from "reports") Text))
--|       == Ok "all well"
--|
--| Base64 hides nothing: over plain `http` anybody on the way reads both, so
--| put a proxy that speaks TLS in front of the service.
-- The client's half, and the one definition of what the header says, are in
-- Http/Client.sw: `Http.Client.basic` and `Http.Client.basicFault`.

--| What a caller signs in with by HTTP Basic. Neither part prints. An API
--| may take a key as the user, with an empty password.
type Http.Login = { user: Std.Secret, password: Std.Secret }

--| Whether the caller gave this user and this password. As with
--| [`Crypto.sameBytes`], which compares both parts every time, how long it
--| takes says how long they are and nothing else about them. For a service
--| with one user, whose password comes from the environment. A table of
--| users keeps a slow hash of each password instead
--| ([`Crypto.pbkdf2HmacSha256`]).
def Http.Login.is (login: Http.Login) (user password: Std.Secret): Bool :=
  let sameUser := Crypto.sameBytes login.user.reveal.utf8 user.reveal.utf8
  let samePassword := Crypto.sameBytes login.password.reveal.utf8 password.reveal.utf8
  (sameUser, samePassword) == (True, True)

--| The user and the password that a header's Base64 stands for: UTF-8,
--| divided at the first colon. `None` if it isn't that, and for what a
--| client may not send ([`Http.Client.basicFault`]).
def Http.Login.read (base64: Text): Option Http.Login :=
  let bytes <- Base64.decode base64
  let text <- bytes.toText
  let (before, after) <- text.splitOnce ":"
  let user := Std.Secret.of before
  let password := Std.Secret.of after
  match Http.Client.basicFault user password with
    | Some _ => None
    | None => Some { user, password }

--| The user and the password the request signs in with, from its one header
--| `authorization: Basic …` (RFC 7617 §2). `Basic` may be in any case and
--| have more than one space after it (RFC 9110 §11.1, §11.4). The first
--| colon divides, so a password may have colons in it. `None` with no such
--| header or with two, for another scheme, and where the rest isn't Base64
--| of UTF-8 with a colon in it. `None` too for a control character in
--| either part, which RFC 7617 doesn't allow, and for both parts empty.
--|
--| It says what the caller sent, not that it is right: compare it
--| ([`Http.Login.is`]) or look the user up. [`Http.notSignedInBasic`] is the
--| refusal when it isn't there or isn't right.
def Http.Request.basic (request: Http.Request): Option Http.Login :=
  let [credentials] := request.headers.getAll "authorization" else None
  let (scheme, rest) <- credentials.splitOnce " "
  if scheme.toAsciiLower == "basic" then Http.Login.read (Text.fromList (rest.toList.dropWhile (== ' '))) else None

--| Why a text can't be the realm of [`Http.notSignedInBasic`], or `[]`: it
--| is sent in double quotes, so it has neither those nor a backslash, and
--| only printed ASCII characters.
def Http.realmFaults (realm: Text): List Text :=
  if realm.all (char => 32 ≤ char.toNat ∧ char.toNat < 127 ∧ char ≠ '"' ∧ char ≠ '\\') then []
  else ["a realm is printed ASCII characters without '\"' or '\\'"]

--| The refusal of a request that needs a caller who is known by HTTP Basic:
--| 401, the code `not_signed_in`, and the `www-authenticate` header that a
--| 401 must have (RFC 9110 §15.5.2), asking for a user and a password in
--| UTF-8 (RFC 7617 §2.1). A browser then asks its user for them. `realm`
--| names what they are good for, and a browser may show it:
--|
--|     let login := request.basic.orThrow (Http.notSignedInBasic (realm := "reports"))
--|
--| It is the same for a request with a wrong password as for one with none,
--| since HTTP Basic has no word for the difference. It is an ordinary value:
--| for words of your own, `{ Http.notSignedInBasic () | message = "…" }`.
--| For a bearer token, [`Http.Request.notSignedIn`].
def Http.notSignedInBasic (realm: Text := "service") [auto quotable: Http.realmFaults realm = []]: Http.ApiError := {
  status = Http.Status.unauthorized,
  code = "not_signed_in",
  message = "this needs a user name and a password that are right, by HTTP Basic",
  details = JObject [],
  headers = (Http.Header.parse "www-authenticate" "Basic realm=\"${realm}\", charset=\"UTF-8\"").toList
}

-- Tests

--| What a request with this `authorization` signs in with, revealed.
def Http.Tests.Basic.read (value: Text): Option (Pair Text Text) :=
  let request := { Http.Test.get "/" | headers = { entries = (Http.Header.parse "authorization" value).toList } }
  request.basic.map (login => (login.user.reveal, login.password.reveal))

--| The same, with the part after `Basic ` written from its bytes.
def Http.Tests.Basic.readBytes (bytes: Bytes): Option (Pair Text Text) :=
  Http.Tests.Basic.read ("Basic " ++ Base64.encode bytes)

test "Http.Request.basic: RFC 7617's two examples, the scheme in any case, and the first colon divides" :=
  let read := Http.Tests.Basic.read
  read "Basic QWxhZGRpbjpvcGVuIHNlc2FtZQ==" == Some ("Aladdin", "open sesame")
    ∧ read "BASIC   dGVzdDoxMjPCow==" == Some ("test", "123£")
    ∧ Http.Tests.Basic.readBytes "ada:a:b:".utf8 == Some ("ada", "a:b:")
    ∧ Http.Tests.Basic.readBytes "key:".utf8 == Some ("key", "")
    ∧ Http.Tests.Basic.readBytes ":word".utf8 == Some ("", "word")

test "Http.Request.basic: nothing for another scheme, bad Base64, no colon, bytes that aren't UTF-8 and two headers" :=
  let signed := (Http.Test.get "/").withHeader "authorization" "Basic YTpi"
  ["", "Basic", "Basic ", "Basic YTpi YTpi", "Basic YTpi=", "Basic YTp", "Basic YT-i", "Basic \tYTpi", "Basicc YTpi",
    "Bearer YTpi", "YTpi"].all
    (value => Http.Tests.Basic.read value == None)
    ∧ ["nocolon", ":", "a\n:b", "a:b\u{7f}"].all (text => Http.Tests.Basic.readBytes text.utf8 == None)
    ∧ Http.Tests.Basic.readBytes (Bytes.fromNats [97, 58, 255]) == None
    ∧ signed.basic.isSome
    ∧ (signed.withHeader "authorization" "Basic YTpi").basic.isNone
    ∧ (Http.Test.get "/").basic.isNone

--| A service with one user, that says who asked.
def Http.Tests.Basic.respond (request: Http.Request): {Throw Http.ApiError} Http.Response :=
  if request.basic.any (.is (Std.Secret.of "ada") (Std.Secret.of "open: sesame")) then Http.ok "hello"
  else Throw.throw (Http.notSignedInBasic (realm := "reports"))

test "Http.Request.basic: a service answers what Http.Client.signedInBasic signs, and refuses the rest with a 401" :=
  let to := Http.Origin.of "https://api.example.com"
  let asked := (user password: Text) =>
    Http.Client.answeredBy (Http.answer Http.Tests.Basic.respond) (() =>
      Http.Client.signedInBasic to (Std.Secret.of user) (password := Std.Secret.of password) (() =>
        match Http.Client.call Get to (Http.Path.from "a").path () Text with
          | Ok text => text
          | Err (Refused response _) => "${response.status.code} ${response.headers.getAll "www-authenticate"}"
          | Err problem => problem.describe))
  let refused := "401 [\"Basic realm=\\\"reports\\\", charset=\\\"UTF-8\\\"\"]"
  [asked "ada" "open: sesame", asked "ada" "open", asked "bob" "open: sesame", asked "ada" ""]
    == ["hello", refused, refused, refused]

test "Http.Request.basic: neither part is printed" :=
  "${((Http.Test.get "/").withHeader "authorization" "Basic YTpi").basic}" == "Some { user = ***, password = *** }"

test "Http.realmFaults: a quote, a backslash and what isn't printed ASCII" :=
  ["service", "the Reports, 2026", ""].all (realm => Http.realmFaults realm == [])
    ∧ ["a\"b", "a\\b", "a\nb", "é"].all (realm => Http.realmFaults realm != [])
