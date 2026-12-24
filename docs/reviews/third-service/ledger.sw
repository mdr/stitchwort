-- A ledger of accounts, in pence. POST /accounts opens one, GET /accounts/{id}
-- shows it, POST /movements pays money in or moves it between two accounts,
-- GET /total says how much the ledger holds, GET /movements?last=N lists the
-- latest movements.
import Std (Env, Fail, Http, IO, Json, List, Nat, Option, Result, SafeNat, Secret, State, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Head, Post)

@[json]
type Account = { owner: Text, @[json.digits] pence: Nat }

--| Money paid in from outside, or moved between two accounts. An account's
--| number is its place in the ledger, counting from 0.
@[json, json.tag "kind"]
type Movement =
  | @[json.name "deposit"] Deposit (to: SafeNat) (pence: SafeNat)
  | @[json.name "transfer"] Transfer (from: SafeNat) (to: SafeNat) (pence: SafeNat)

--| Everything the service knows: the accounts, and the movements that made
--| them what they are, latest first.
@[json]
type Ledger = { accounts: List Account, movements: List Movement }

@[json]
type Opening = { owner: Text }

@[json]
type Opened = { id: SafeNat, account: Account }

@[json]
type Total = { @[json.digits] pence: Nat, @[json.digits] accounts: Nat }

@[json]
type Short = { @[json.digits] has: Nat, @[json.digits] asked: Nat }

type Refusal =
  | NoSuchAccount (id: Nat)
  | SameAccount
  | Nothing
  | Insufficient (short: Short)
  | OverLimit (limit: Nat)

def Ledger.empty: Ledger := { accounts = [], movements = [] }

--| All the money in the ledger.
def Ledger.total (ledger: Ledger): Nat := (ledger.accounts.map (.pence)).sum

def Ledger.balance (ledger: Ledger) (id: Nat): Option Nat := (ledger.accounts.get id).map (.pence)

--| The ledger with `pence` more in account `to`.
def Ledger.deposit (ledger: Ledger) (to pence: Nat): Result Ledger Refusal :=
  let Some account := ledger.accounts.get to else Err (NoSuchAccount to)
  Ok { ledger | accounts = ledger.accounts.set to { account | pence = account.pence + pence } }

--| The ledger with `pence` moved from one account to another. Nobody goes
--| overdrawn: an account that holds less than `pence` is refused.
def Ledger.transfer (ledger: Ledger) (from to pence: Nat): Result Ledger Refusal :=
  if from == to then Err SameAccount
  else
    let Some source := ledger.accounts.get from else Err (NoSuchAccount from)
    let Some target := ledger.accounts.get to else Err (NoSuchAccount to)
    if source.pence < pence then Err (Insufficient { has = source.pence, asked = pence })
    else
      Ok { ledger |
        accounts = ledger.accounts.set from { source | pence = source.pence - pence }
          |> .set to { target | pence = target.pence + pence }
      }

--| The ledger after a movement, which is then the latest it remembers.
--| No movement is of nothing, and none is of more than `limit`.
def Ledger.move (ledger: Ledger) (limit: Nat) (movement: Movement): Result Ledger Refusal :=
  let moved := match movement with
    | Deposit to pence =>
      if pence.toNat == 0 then Err Nothing
      else if pence.toNat > limit then Err (OverLimit limit)
      else ledger.deposit to.toNat pence.toNat
    | Transfer from to pence =>
      if pence.toNat == 0 then Err Nothing
      else if pence.toNat > limit then Err (OverLimit limit)
      else ledger.transfer from.toNat to.toNat pence.toNat
  moved.map (after => { after | movements = [movement, ..after.movements] })

type Settings = { port: Nat, key: Secret, limit: Nat }

def Settings.read (): {Env, Fail} Settings :=
  let port := Env.getOr "LEDGER_PORT" "8080"
  let limit := Env.getOr "LEDGER_LIMIT" "100000"
  {
    port = (port.toNat.filter (n => n ≤ 65535)).orFail "LEDGER_PORT: expected a number up to 65535, got '${port}'",
    key = (Secret.fromEnv "LEDGER_KEY").orFail "LEDGER_KEY: not set",
    limit = limit.toNat.orFail "LEDGER_LIMIT: expected a number of pence, got '${limit}'"
  }

def refused: Refusal → {Throw ApiError} a
  | NoSuchAccount id => Http.refuse Status.notFound "no_such_account" "no account has the number ${id}"
  | SameAccount => Http.refuse Status.unprocessable "same_account" "a transfer is between two different accounts"
  | Nothing => Http.refuse Status.unprocessable "nothing_moved" "a movement is of at least a penny"
  | Insufficient short =>
    Http.refuseWith Status.conflict "insufficient_funds" "the account holds less than that" (Json.encode short)
  | OverLimit limit => Http.refuse Status.unprocessable "over_limit" "one movement is of at most ${limit} pence"

--| Makes a movement, or refuses it and leaves the ledger as it was.
def moved (settings: Settings) (movement: Movement): {Throw ApiError, State Ledger} Total :=
  match (State.get ()).move settings.limit movement with
    | Err refusal => refused refusal
    | Ok ledger =>
      State.put ledger
      { pence = ledger.total, accounts = ledger.accounts.length }

def Settings.guard (settings: Settings) (request: Request): {Throw ApiError} () := match request.method with
  | Get => ()
  | Head => ()
  | _ =>
    if request.headers.get "x-ledger-key" == Some settings.key.reveal then ()
    else Http.refuse Status.unauthorized "no_key" "moving money needs the key in x-ledger-key"

def Paths.account: Path Nat := Path.from "accounts" |> .hole (Hole.nat "id")

def respond (settings: Settings) (request: Request): {Throw ApiError, Fail, State Ledger} Response :=
  settings.guard request
  Http.Routes.respond
    [
      Route.on Post (Path.from "accounts" |> .body Opening) (opening =>
        let ledger: Ledger := State.get ()
        let account: Account := { owner = opening.owner, pence = 0 }
        State.put { ledger | accounts = ledger.accounts ++ [account] }
        let Some id := SafeNat.ofNat ledger.accounts.length else Fail.fail "more accounts than can be numbered"
        Http.created ({ id, account }: Opened)),
      Route.on Get Paths.account (id =>
        let Some account := (State.get ()).accounts.get id else refused (NoSuchAccount id)
        Http.ok account),
      Route.on Post (Path.from "movements" |> .body Movement) (movement => Http.ok (moved settings movement)),
      Route.on Get (Path.from "movements" |> .query (Hole.nat "last")) (last =>
        Http.ok ((State.get ()).movements.take (last.getOrElse 10))),
      Route.fixed Get (Path.from "total") (() =>
        let ledger := State.get ()
        Http.ok ({ pence = ledger.total, accounts = ledger.accounts.length }: Total))
    ]
    request

def main(): {IO, Fail, Partial} () := Env.real (() =>
  let settings := Settings.read ()
  State.eval Ledger.empty (() => Http.serveWith (port := settings.port) (respond settings)))

--| The answers to `requests` in turn, from a ledger that starts empty.
def served (requests: List Request): Result (List Text) Text := Fail.toResult (() =>
  Env.fixed [("LEDGER_KEY", "sesame"), ("LEDGER_LIMIT", "500")] (() =>
    let settings := Settings.read ()
    State.eval Ledger.empty (() =>
      requests.map (request =>
        let response := Http.answer (respond settings) request
        "${response.status.code} ${response.body.toText.getOrElse "?"}"))))

def keyed (request: Request): Request := request.withHeader "x-ledger-key" "sesame"

def open (owner: Text): Request := keyed (Http.Test.post "/accounts" ({ owner }: Opening))

def move (movement: Movement): Request := keyed (Http.Test.post "/movements" movement)

test "money comes in, moves, and is all still there" :=
  served [
    open "ada",
    open "brook",
    move (Deposit 0 300),
    move (Transfer 0 1 120),
    Http.Test.get "/accounts/0",
    Http.Test.get "/total"
  ]
    == Ok ["201 {\"id\":0,\"account\":{\"owner\":\"ada\",\"pence\":0}}",
      "201 {\"id\":1,\"account\":{\"owner\":\"brook\",\"pence\":0}}", "200 {\"pence\":300,\"accounts\":2}",
      "200 {\"pence\":300,\"accounts\":2}", "200 {\"owner\":\"ada\",\"pence\":180}",
      "200 {\"pence\":300,\"accounts\":2}"]

test "each refusal, in the service's words" :=
  served [
    open "ada",
    open "brook",
    move (Deposit 0 300),
    move (Transfer 0 1 301),
    move (Transfer 0 0 1),
    move (Transfer 0 7 1),
    move (Deposit 1 0),
    move (Deposit 1 501),
    Http.Test.post "/movements" (Deposit 1 5),
    keyed (Http.Test.postText "/movements" "{\"kind\":\"gift\",\"to\":1,\"pence\":5}"),
    Http.Test.get "/movements?last=1"
  ]
    == Ok ["201 {\"id\":0,\"account\":{\"owner\":\"ada\",\"pence\":0}}",
      "201 {\"id\":1,\"account\":{\"owner\":\"brook\",\"pence\":0}}", "200 {\"pence\":300,\"accounts\":2}",
      "409 {\"code\":\"insufficient_funds\",\"message\":\"the account holds less than that\",\"details\":{\"has\":300,\"asked\":301}}",
      "422 {\"code\":\"same_account\",\"message\":\"a transfer is between two different accounts\"}",
      "404 {\"code\":\"no_such_account\",\"message\":\"no account has the number 7\"}",
      "422 {\"code\":\"nothing_moved\",\"message\":\"a movement is of at least a penny\"}",
      "422 {\"code\":\"over_limit\",\"message\":\"one movement is of at most 500 pence\"}",
      "401 {\"code\":\"no_key\",\"message\":\"moving money needs the key in x-ledger-key\"}",
      "400 {\"code\":\"bad_body\",\"message\":\"kind: no case \\\"gift\\\": expected \\\"deposit\\\" or \\\"transfer\\\"\"}",
      "200 [{\"kind\":\"deposit\",\"to\":0,\"pence\":300}]"]

--| A transfer neither makes money nor loses it.
theorem Ledger.transferKeepsTotal ∀ (ledger: Ledger) (from to pence: Nat) (after: Ledger)
    (done: ledger.transfer from to pence = Ok after):
    after.total = ledger.total :=
  match differ: from == to with
    | False =>
      match foundFrom: ledger.accounts.get from with
        | Some source =>
          match foundTo: ledger.accounts.get to with
            | Some target =>
              match enough: source.pence < pence with
                | False =>
                  let paid: Account := { source | pence = source.pence - pence }
                  let other: to ≠ from := arithmetic
                  let stillThere: (ledger.accounts.set from paid).get to = Some target :=
                    rewrite List.getSetOther ledger.accounts from paid to other then foundTo
                  rewrite <- Result.okInjective done then
                    arithmetic [
                      List.sumMapSet ledger.accounts from source paid (.pence) foundFrom,
                      List.sumMapSet
                        (ledger.accounts.set from paid)
                        to
                        target
                        { target | pence = target.pence + pence }
                        (.pence)
                        stillThere
                    ]

--| A deposit adds exactly what was paid in.
theorem Ledger.depositAddsPence ∀ (ledger: Ledger) (to pence: Nat) (after: Ledger)
    (done: ledger.deposit to pence = Ok after):
    after.total = ledger.total + pence :=
  match found: ledger.accounts.get to with
    | Some account =>
      rewrite <- Result.okInjective done then
        arithmetic [
          List.sumMapSet ledger.accounts to account { account | pence = account.pence + pence } (.pence) found
        ]

--| Nobody pays out more than they hold.
theorem Ledger.noOverdraft ∀ (ledger: Ledger) (from to pence has: Nat)
    (holds: ledger.balance from = Some has)
    (short: has < pence)
    (others: from ≠ to)
    (there: ledger.balance to ≠ None):
    ledger.transfer from to pence = Err (Insufficient { has, asked = pence }) :=
  cases

--| A movement the service refuses changes nothing it knows.
theorem refusedChangesNothing ∀ (settings: Settings) (movement: Movement) (ledger: Ledger) (error: ApiError)
    (refused: (State.run ledger (() => Throw.toResult (() => moved settings movement))).snd = Err error):
    (State.run ledger (() => Throw.toResult (() => moved settings movement))).fst = ledger :=
  cases

--| What a movement brings in from outside: a deposit's pence, and nothing for a transfer.
def Movement.paidIn: Movement → Nat
  | Deposit _ pence => pence.toNat
  | Transfer _ _ _ => 0

--| Money enters the ledger only by a deposit: whatever movement the service
--| makes, the total rises by what that movement paid in.
theorem Ledger.moveAddsWhatIsPaidIn ∀ (ledger: Ledger) (limit: Nat) (movement: Movement) (after: Ledger)
    (done: ledger.move limit movement = Ok after):
    after.total = ledger.total + movement.paidIn :=
  match movement with
    | Deposit to pence =>
      match pence.toNat == 0 with
        | False =>
          match pence.toNat > limit with
            | False =>
              match made: ledger.deposit to.toNat pence.toNat with
                | Ok between =>
                  rewrite <- Result.okInjective done then
                    Ledger.depositAddsPence ledger to.toNat pence.toNat between made
    | Transfer from to pence =>
      match pence.toNat == 0 with
        | False =>
          match pence.toNat > limit with
            | False =>
              match made: ledger.transfer from.toNat to.toNat pence.toNat with
                | Ok between =>
                  rewrite <- Result.okInjective done then
                    Ledger.transferKeepsTotal ledger from.toNat to.toNat pence.toNat between made

--| Looking changes nothing: whatever `GET` is asked of the service, at any
--| address and whatever the ledger holds, the ledger is afterwards as it was.
--| Proof idea: `Http.Routes.everyRespond` over the routes inside `respond`,
--| the property being what `respond` does with the routes' answer (`service`
--| is its body with `answer ()` where the routes were); the two `Post`
--| routes don't take a `GET`, and the others only read.
theorem getChangesNothing ∀ (settings: Settings) (request: Request) (ledger: Ledger)
    (looking: request.method = Get):
    (State.run ledger (() => Http.answer (respond settings) request)).fst = ledger :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Throw ApiError, Fail, State Ledger} Response := () =>
        settings.guard request
        answer ()
      (State.run ledger (() => Http.answer (_ => service ()) request)).fst = ledger)
    (rewrite looking)
    (allowed => rewrite looking)
    (
      Http.Route.skips _ _ _ (rewrite looking),
      Http.Route.onKeeps _ _ _ _ _ (id => rewrite looking then cases) (error refused => rewrite looking),
      Http.Route.skips _ _ _ (rewrite looking),
      Http.Route.onKeeps _ _ _ _ _ (last => rewrite looking) (error refused => rewrite looking),
      Http.Route.fixedKeeps _ _ _ _ _ (rewrite looking),
      ()
    )
