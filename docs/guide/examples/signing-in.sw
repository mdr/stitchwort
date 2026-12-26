-- Chapter 14: signing in. An owner signs up, is given a token once, and with
-- it books bicycles in and sees their own jobs and nobody else's. Chapter 15:
-- the rule kept by a handler that makes a token, and by the whole service. Only
-- the tables these need are here.
import Std (Bytes, Crypto, Entropy, Fail, Http, Json, List, Nat, Option, Result, Secret, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Head, Post)
import Std.Http.OpenApi.Scheme (Bearer)
import Std.Sql.Way (Kept)

-- begin records
--| Somebody whose bicycles are here. `tokenHash` is the SHA-256 of the token
--| they sign in with; the token itself is kept nowhere.
@[sql]
type Owner = { id: Nat, name: Text, tokenHash: Text }

--| A bicycle left for repair. `owner` is an owner's number.
@[sql]
type Job = { id: Nat, bike: Text, owner: Nat }

type Shop = { owners: List Owner, jobs: List Job }
-- end records

def Shop.ownerOf: Sql.Link Shop Job Owner := Sql.link .jobs .owner (to := .owners) (key := .id)

def Owners.table: Sql.Table Shop Owner :=
  Sql.table .owners (key := .id) |> .withMade .id |> .withUnique .tokenHash |> .referredToBy Shop.ownerOf

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id) |> .withMade .id |> .refersBy Shop.ownerOf

-- begin sign-up
@[json]
type NewOwner = { name: Text }

@[json]
type SignedUp = { token: Text }

def newToken (): {Entropy, Fail} Text := Crypto.hex ((Entropy.bytes 32).orFail "the system gives no random bytes")

def newOwner (name tokenHash: Text): Sql.Add Shop := Owners.table.add (id => { id, name, tokenHash })

--| Takes an owner on. The answer is the only time the token is shown.
def signUp (new: NewOwner): {Entropy, Sql Shop, Fail} Response :=
  let token := newToken ()
  match (newOwner new.name (Crypto.sha256Hex token)).save with
    | Ok _ => Http.created ({ token }: SignedUp)
    | Err _ => Fail.fail "the owner could not be added"
-- end sign-up

-- begin signed-in
def ownerBy (token: Secret): Sql.Query Shop Owner :=
  Owners.table.all |> .whereIs .tokenHash (Crypto.sha256Hex token.reveal)

--| Answers with `handler`, given the owner whose token the request carries,
--| or refuses with a 401. Looking the token up and what `handler` does are
--| one transaction.
def signedIn (request: Request) (handler: Owner → {Sql Shop, Fail, Throw ApiError} Response):
    {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    let owner := request.bearer.flatMap (token => (ownerBy token).first.fetch)
    handler (owner.orThrow request.notSignedIn))
-- end signed-in

-- begin handlers
@[json]
type NewJob = { bike: Text }

def booked (new: NewJob) (owner: Owner): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Jobs.table.add (id => { id, bike = new.bike, owner = owner.id })).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err _ => Http.refuse Status.conflict "not_booked" "the job could not be booked"

--| One of the owner's jobs. Another owner's is a 404, as one that isn't there is.
def shown (id: Nat) (owner: Owner): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Jobs.table.all |> .whereIs .id id |> .whereIs .owner owner.id).first.fetch with
    | Some job => Http.ok job.bike
    | None => Http.refuse Status.notFound "no_such_job" "no job of yours has that number"
-- end handlers

-- begin routes
def Paths.job: Path Nat := Path.from "jobs" |> .hole (Hole.nat "id")

def respond (request: Request): {Entropy, Sql Shop, Fail, Throw ApiError} Response :=
  let routes := [
    Route.fixed Get (Path.from "health") (() => Http.ok "up"),
    Route.on Post (Path.from "owners" |> .body NewOwner) signUp,
    Route.on Post (Path.from "jobs" |> .body NewJob) (new => signedIn request (booked new)),
    Route.on Get Paths.job (id => signedIn request (shown id))
  ]
  -- begin described
  let description := Route.fixed Get (Path.from "openapi.json") (() =>
    Http.ok
      (Http.OpenApi.document "Workshop" "1" routes
        |> Http.OpenApi.securedBy "token" Bearer ["POST /jobs", "GET /jobs/{id}"]))
  Http.Routes.respond [..routes, description] request
-- end described
-- end routes

-- begin tests
def shop: Shop := {
  owners = [
    { id = 1, name = "ada", tokenHash = Crypto.sha256Hex "adas-token" },
    { id = 2, name = "bob", tokenHash = Crypto.sha256Hex "bobs-token" }
  ],
  jobs = [{ id = 1, bike = "tandem", owner = 1 }]
}

--| The answers to `requests` in turn, and the shop afterwards.
def served (requests: List Request): (Shop, List Response) :=
  Sql.onModel shop Kept (() => Entropy.predictable 0 (() => requests.map (Http.answer respond)))

def carrying (token: Text) (request: Request): {Fail} Request :=
  Http.Test.withHeader request "authorization" "Bearer ${token}"

test "ada sees her job; to bob it isn't there; no token and a wrong one are a 401" :=
  let ask := Http.Test.get "/jobs/1"
  let answers := (served [carrying "adas-token" ask, carrying "bobs-token" ask, ask, carrying "eves-token" ask]).snd
  answers.map .status.code == [200, 404, 401, 401]
    ∧ answers.map (.headers.get "www-authenticate")
      == [None, None, Some "Bearer realm=\"service\"", Some "Bearer realm=\"service\", error=\"invalid_token\""]

test "the token from signing up signs in, and only its hash is kept" :=
  let (after, signedUp) := served [Http.Test.post "/owners" ({ name = "cy" }: NewOwner)]
  let token := ((signedUp.head.flatMap (answer => (answer.json SignedUp).toOption)).orFail "no token").token
  let book := carrying token (Http.Test.post "/jobs" ({ bike = "trike" }: NewJob))
  (Sql.onModel after Kept (() => Entropy.none (() => (Http.answer respond book).status.code))).snd == 201
    ∧ (after.owners.map .tokenHash).contains (Crypto.sha256Hex token)
    ∧ !(after.owners.map .tokenHash).contains token
-- end tests

-- begin described-test
test "without a token, the operations the description says need one answer 401, and no others" :=
  let described := (served [Http.Test.get "/openapi.json"]).snd.head
  let description := (described.flatMap (answer => (answer.json Json).toOption)).orFail "no description"
  let asks := [
    ("GET /health", Http.Test.get "/health"),
    ("HEAD /health", Http.Test.request Head "/health" Bytes.empty),
    ("POST /owners", Http.Test.post "/owners" ({ name = "cy" }: NewOwner)),
    ("POST /jobs", Http.Test.post "/jobs" ({ bike = "trike" }: NewJob)),
    ("GET /jobs/{id}", Http.Test.get "/jobs/1"),
    ("HEAD /jobs/{id}", Http.Test.request Head "/jobs/1" Bytes.empty)
  ]
  let refused := asks.filter (ask => (served [ask.snd]).snd.map .status.code == [401])
  asks.map .fst == Http.OpenApi.operations description ∧ refused.map .fst == Http.OpenApi.secured description
-- end described-test

--| Every job is for an owner there is.
def Shop.Homed (shop: Shop): Prop := ∀ (job ∈ shop.jobs) => ∃ (owner ∈ shop.owners) => owner.id = job.owner

theorem newOwnerHomed ∀ (shop after: Shop) (name hash: Text) (id: Nat)
    (before: shop.Homed) (done: (newOwner name hash).Allows shop (Ok (id, after))):
    after.Homed :=
  rewrite (newOwner name hash).savedIs shop id after done then
    (job member => match before job member with | Witness owner (there, same) => Witness owner (Inr there, same))

-- begin sign-up-keeps
--| Signing up keeps the rule, whatever the system gives for a token.
theorem signUpKeeps ∀ (shop: Shop) (way: Sql.Way) (source: Entropy.Source) (new: NewOwner) (before: shop.Homed):
    Sql.keeps Shop.Homed shop way (Sql.outcomeFrom [r := ApiError] source (() => signUp new)) :=
  match source 0 32 with
    | None => before
    | Some bytes =>
      let hash := Crypto.sha256Hex (Crypto.hex bytes)
      match ran: (newOwner new.name hash).onModel way shop with
        | Err _ => before
        | Ok (id, after) =>
          newOwnerHomed shop after new.name hash id before (Sql.Add.onModelSaved _ way shop after id ran)
-- end sign-up-keeps

--| The write `booked` makes, named for the proof.
def bookJob (bike: Text) (owner: Nat): Sql.Add Shop := Jobs.table.add (id => { id, bike, owner })

theorem bookHomed ∀ (shop after: Shop) (new: NewJob) (owner: Owner) (id: Nat) (before: shop.Homed)
    (there: owner ∈ shop.owners) (done: (bookJob new.bike owner.id).Allows shop (Ok (id, after))):
    after.Homed :=
  rewrite (bookJob new.bike owner.id).savedIs shop id after done then
    (job member =>
      match member with
        | Inl isNew => Witness owner (there, rewrite <- isNew)
        | Inr old => before job old)

--| The owner a token finds is one the shop has.
theorem ownerFound ∀ (shop: Shop) (way: Sql.Way) (token: Secret) (owner: Owner)
    (found: (ownerBy token).first.means way shop = Some owner):
    owner ∈ shop.owners :=
  (Owners.table.all.firstWhereIs .tokenHash (Crypto.sha256Hex token.reveal) way shop owner found).left

-- begin booked-keeps
--| Booking a job keeps the rule, whoever asks: a request with no token, or
--| with one that finds nobody, changes nothing.
theorem bookedKeeps ∀ (shop: Shop) (way: Sql.Way) (request: Request) (new: NewJob) (before: shop.Homed):
    Sql.keeps Shop.Homed shop way (Sql.outcome (() => signedIn request (booked new))) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match bearer: request.bearer with
      | None => before
      | Some token =>
        match found: (ownerBy token).first.means way shop with
          | None => before
          | Some owner =>
            match ran: (bookJob new.bike owner.id).onModel way shop with
              | Err _ => before
              | Ok (id, after) =>
                bookHomed shop after new owner id before
                  (ownerFound shop way token owner found)
                  (Sql.Add.onModelSaved _ way shop after id ran)
-- end booked-keeps

-- begin signed-in-keeps
--| A handler behind `signedIn` keeps a rule if what it does in the transaction,
--| for an owner the shop has, keeps it.
theorem signedInKeeps ∀ [rule: Shop → Prop] (shop: Shop) (way: Sql.Way) (request: Request)
    (handler: Owner → {Sql Shop, Fail, Throw ApiError} Response) (before: rule shop)
    (inside: ∀ (closed: Sql.Closed) => ∀ (owner ∈ shop.owners) => Sql.Within rule
      (left _ => rule left)
      closed
      shop
      shop
      way.asked
      (() => handler owner)):
    Sql.keeps rule shop way (Sql.outcome (() => signedIn request handler)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match bearer: request.bearer with
      | None => before
      | Some token =>
        match found: (ownerBy token).first.means way shop with
          | None => before
          | Some owner => inside closed owner (ownerFound shop way token owner found)

--| `bookedKeeps` again, with only what `booked` itself does left to say.
theorem bookedInside ∀ (shop: Shop) (way: Sql.Way) (request: Request) (new: NewJob) (before: shop.Homed):
    Sql.keeps Shop.Homed shop way (Sql.outcome (() => signedIn request (booked new))) :=
  signedInKeeps shop way request (booked new) before (closed owner there =>
    match ran: (bookJob new.bike owner.id).onModel way.asked shop with
      | Err _ => before
      | Ok (id, after) =>
        bookHomed shop after new owner id before there (Sql.Add.onModelSaved _ way.asked shop after id ran))
-- end signed-in-keeps

-- begin shown-reads
--| Looking at a job only reads, whoever asks.
theorem shownOnlyReads ∀ (request: Request) (id: Nat): Sql.OnlyReads (() => signedIn request (shown id)) := rule =>
  cases then Sql.Steps.transaction cases
-- end shown-reads

-- begin every-request
--| Whatever is asked of the service, and whatever the system gives for a token,
--| every job is still for an owner there is.
theorem everyRequestKeeps ∀ (shop: Shop) (way: Sql.Way) (source: Entropy.Source)
    (request: Request) (before: shop.Homed):
    Sql.keeps Shop.Homed shop way (Sql.outcomeFrom source (() => respond request)) :=
  Http.Routes.everyRespond _ request
    (answer => Sql.keeps Shop.Homed shop way (Sql.outcomeFrom source (() => answer ())))
    before
    (allowed => before)
    (
      Http.Route.fixedKeeps _ _ _ _ _ before,
      Http.Route.onKeeps _ _ _ _ _ (new => signUpKeeps shop way source new before) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (new => Sql.keepsWithEntropy (bookedKeeps shop way request new before))
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (id => Sql.keepsWithEntropy ((shownOnlyReads request id).keeps before))
        (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      ()
    )
-- end every-request

-- begin every-mixture
--| However many requests come at once, each with random bytes of its own.
theorem everyMixtureKeeps ∀ (shop: Shop) (turns: List (Sql.Turn (Entropy.Source, Request))) (before: shop.Homed):
    (Sql.mixed ((source, request) => Sql.outcomeFrom source (() => respond request)) shop turns).now.Homed :=
  Sql.everyMixtureKeeps Shop.Homed _ shop turns
    ((source, request) way now => everyRequestKeeps now way source request)
    before
-- end every-mixture
