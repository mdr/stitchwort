--| What is proved of [`Http.Client`]'s pieces, whatever is asked and
--| whatever answers: a request signed with a token, or with a user and a
--| password, carries them, and a service reads that user and password from
--| it; and reading a list in pages reads each page once, in order, and
--| stops.
--|
--| Not here: that every call under [`Http.Client.signedIn`], or under
--| [`Http.Client.signedInBasic`], carries them, for any program. It needs
--| an induction over everything a program does, which `match reify` doesn't
--| give; the handlers send by [`Http.Client.sendSigned`] and
--| [`Http.Request.withBasic`] alone, and their tests try the cases.

--| A header that was read has the name, in lower case, and the value it was
--| read from.
theorem Http.Header.parseGives ∀ (name value: Text) (header: Http.Header)
    (read: Http.Header.parse name value = Some header):
    header.name = name.toAsciiLower ∧ header.value = value :=
  if clean: Http.Header.fine name.toAsciiLower value = True then
    let is := Option.someInjective (Eq.trans (Http.Header.parse.eq.ifTrue name value clean).flipped read)
    rewrite <- is then Both byComputing byComputing
  else
    Void.impossible (Option.noneNotSome header (Eq.trans (Http.Header.parse.eq.ifFalse name value clean).flipped read))

--| A signed request carries the token, whatever `authorization` it had
--| before.
theorem Http.Request.withBearerCarries ∀ (request signed: Http.Request) (token: Std.Secret)
    (done: request.withBearer token = Some signed):
    signed.headers.get "authorization" = Some ("Bearer " ++ token.reveal) :=
  if fine: Http.Header.carries token.reveal = True then
    let sent := Eq.trans (Http.Request.withBearer.eq.ifTrue request token fine).flipped done
    match read: Http.Header.parse "authorization" ("Bearer " ++ token.reveal), sent with
      | Some header, sent =>
        let is := Http.Header.parseGives "authorization" ("Bearer " ++ token.reveal) header read
        rewrite <- Option.someInjective sent, is.left, is.right
  else
    Void.impossible
      (Option.noneNotSome signed (Eq.trans (Http.Request.withBearer.eq.ifFalse request token fine).flipped done))

--| A request with a key in a header of its own carries it, whatever it had
--| under that name before, and the header is secret, so it prints as `***`.
theorem Http.Request.withKeyCarries ∀ (request signed: Http.Request) (header: Text) (key: Std.Secret)
    (done: request.withKey header key = Some signed):
    (signed.headers.entries.take 1).map (entry => (entry.name, entry.value, entry.secret))
      = [(header.toAsciiLower, key.reveal, True)] :=
  if fine: Http.Header.carries key.reveal = True then
    let sent := Eq.trans (Http.Request.withKey.eq.ifTrue request header key fine).flipped done
    match read: Http.Header.parse header key.reveal, sent with
      | Some parsed, sent =>
        let is := Http.Header.parseGives header key.reveal parsed read
        rewrite <- Option.someInjective sent, is.left, is.right
  else
    Void.impossible
      (Option.noneNotSome signed (Eq.trans (Http.Request.withKey.eq.ifFalse request header key fine).flipped done))

--| A request signed by HTTP Basic carries the user and the password, as
--| RFC 7617 writes them, whatever `authorization` it had before.
theorem Http.Request.withBasicCarries ∀ (request signed: Http.Request) (user password: Std.Secret)
    (done: request.withBasic user password = Ok signed):
    signed.headers.get "authorization" = Some (Http.Client.basic user password) :=
  match fault: Http.Client.basicFault user password, done with
    | Some _, done => cases
    | None, done =>
      match read: Http.Header.parse "authorization" (Http.Client.basic user password), done with
        | None, done => cases
        | Some header, done =>
          let is := Http.Header.parseGives "authorization" (Http.Client.basic user password) header read
          rewrite <- Result.okInjective done, is.left, is.right

--| The user that HTTP Basic can carry has no colon.
theorem Http.Client.basicNoColon ∀ (user password: Std.Secret)
    (fine: Http.Client.basicFault user password = None):
    user.reveal.contains ":" = False :=
  match user.reveal == "" ∧ password.reveal == "", user.reveal.contains ":", fine with
    | True, _, fine => cases
    | False, True, fine => cases
    | False, False, _ => byComputing

--| Without the headers of one name there is none of that name.
theorem Http.Headers.othersUnsigned ∀ (headers: List Http.Header):
    (headers.filter (.name != "authorization")).filter (.name == "authorization") = [] :=
  match headers with
    | [] => byComputing
    | [header, ..rest] =>
      match named: header.name == "authorization" with
        | True => Http.Headers.othersUnsigned rest
        | False => rewrite named, Http.Headers.othersUnsigned rest

--| A service reads from a request signed by HTTP Basic the user and the
--| password that signed it, for every two that can be sent, whatever
--| `authorization` the request had before.
--|
--| The user has no colon, or the request wouldn't have been signed, so the
--| first colon of what was encoded is the one between the two.
theorem Http.Request.basicReadsWithBasic ∀ (request signed: Http.Request) (user password: Std.Secret)
    (done: request.withBasic user password = Ok signed):
    signed.basic = Some { user, password } :=
  match fault: Http.Client.basicFault user password, done with
    | Some _, done => cases
    | None, done =>
      match read: Http.Header.parse "authorization" (Http.Client.basic user password), done with
        | None, done => cases
        | Some header, done =>
          let is := Http.Header.parseGives "authorization" (Http.Client.basic user password) header read
          rewrite <- Result.okInjective done,
              is.left,
              is.right,
              Http.Headers.othersUnsigned request.headers.entries then
            let pair := "${user.reveal}:${password.reveal}"
            let base64 := Base64.encode pair.utf8
            let back := Base64.decodeEncode pair.utf8
            let split: pair.splitOnce ":" = Some (user.reveal, password.reveal) :=
              Text.splitOnceAtMark ':' user.reveal password.reveal (Http.Client.basicNoColon user password fault)
            calc (Http.Client.basic user password).splitOnce " "
              |> .flatMap
                ((scheme, rest) =>
                  if scheme.toAsciiLower == "basic" then
                    Http.Login.read (Text.fromList (rest.toList.dropWhile (== ' ')))
                  else None)
              _ = Http.Login.read (Text.fromList (base64.toList.dropWhile (== ' '))) := byComputing
              _ = Http.Login.read base64 :=
                rewrite Base64.decodedNotSpaced base64 pair.utf8 back, Text.fromToList base64
              _ = Some { user, password } :=
                rewrite back,
                    Bytes.utf8RoundTrip pair,
                    split,
                    Std.Secret.ofReveal user,
                    Std.Secret.ofReveal password,
                    fault,
                    Std.Secret.ofReveal user,
                    Std.Secret.ofReveal password

--| An API that serves the list of pages `[first, ..rest]`, as an `ask` for
--| [`Http.Client.pages`]: a cursor is where in the list it stands, the page there and
--| those after it. It emits each page that it is asked for.
def Http.Client.Book.ask (first: page) (rest: List page) (cursor: Option (page, List page)):
    {Emit page} Result (page, List page) Http.Problem :=
  let open := cursor.getOr (first, rest)
  Emit.emit open.fst
  Ok open

--| The cursor of the page after this one.
def Http.Client.Book.next: (open: (page, List page)) → Option (page, List page)
  | (_, []) => None
  | (_, [after, ..rest]) => Some (after, rest)

--| What reading the book should come to, given the items of the pages read:
--| all of them, or `TooMany` if the book is longer than was allowed.
def Http.Client.Book.answer (most: Nat) (book: List page) (items: List a): Result (List a) (Http.Unfinished a) :=
  if book.length ≤ most then Ok items else Err (Http.Unfinished.TooMany items)

--| [`Http.Client.pagesReads`] from the middle of the book, after the pages in `got`.
theorem Http.Client.pagesFromReads ∀ (items: page → List a) (start first: page) (later rest: List page)
    (most: Nat) (got: List (List a)):
    Emit.toList (() =>
      Http.Client.pagesFrom
        (open => items open.fst)
        Http.Client.Book.next
        (Http.Client.Book.ask start later)
        got
        (Some (first, rest))
        most)
      = (
        [first, ..rest].take most,
        Http.Client.Book.answer most [first, ..rest] (got.reverse ++ ([first, ..rest].take most).map items).concat
      ) :=
  match most, rest with
    | 0, _ => rewrite List.appendNil got.reverse
    | Succ 0, [] => rewrite List.reverseCons (items first) got
    | Succ (Succ _), [] => rewrite List.reverseCons (items first) got
    | Succ most, [after, ..rest] =>
      rewrite <- List.reverseConsAppend (items first) got (([after, ..rest].take most).map items) then
        Eq.cong (Emit.consFst first) (Http.Client.pagesFromReads items start after later rest most [items first, ..got])

--| Reading an API's pages asks for each page once, in order, up to the last
--| or to the `most` allowed, and gives the items of just those pages, in
--| order: all of them if the book has no more than `most` pages, and
--| `TooMany` if it has.
theorem Http.Client.pagesReads ∀ (items: page → List a) (first: page) (rest: List page) (most: Nat):
    Emit.toList (() =>
      Http.Client.pages most (Http.Client.Book.ask first rest) (open => items open.fst) Http.Client.Book.next)
      = (
        [first, ..rest].take most,
        Http.Client.Book.answer most [first, ..rest] (([first, ..rest].take most).map items).concat
      ) :=
  match most, rest with
    | 0, _ => byComputing
    | Succ 0, [] => byComputing
    | Succ (Succ _), [] => byComputing
    | Succ most, [after, ..rest] =>
      Eq.cong
        (Emit.consFst first)
        (Http.Client.pagesFromReads items first after [after, ..rest] rest most [items first])
