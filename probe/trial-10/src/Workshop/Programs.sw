namespace Workshop.Programs

--| The three programs: the service, the worker beside it, and one that takes on staff.
import Std (
  Bool,
  Clock,
  Crypto,
  Duration,
  Entropy,
  Env,
  Fail,
  Http,
  IO,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Result,
  Secret,
  Sql,
  Text,
  Throw
)
import Std.Http (Client, Origin)
import Workshop (Service, Work)
import Workshop.Schema (Schema)
import Workshop.Service (Settings)
import Workshop.Tables (Role, Shop, Staffs, Tables)
import Workshop.Work (Apis)

def secret (name: Text): {Env, Fail} Secret := (Secret.fromEnv name).orFail "${name}: not set"

--| Runs `prog` with the two APIs' addresses, and our keys on every call to them.
def withApis (prog: Apis → {Client, Env, Fail | e} a): {Client, Env, Fail | e} a :=
  let apis: Apis := { payments = Origin.fromEnv "PAYMENTS_URL", messages = Origin.fromEnv "MESSAGES_URL" }
  Client.signedInBasic apis.payments (secret "PAYMENTS_KEY") (() =>
    Client.signedIn apis.messages (secret "MESSAGES_TOKEN") (() => prog apis))

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

--| Runs `prog` on the real network, clock, environment and database.
def onHost (prog: () → {Client, Env, Clock, Entropy, Sql Shop, IO, Fail, Partial} ()): {IO, Fail, Partial} () :=
  Net.real (() =>
    Entropy.system (() =>
      Clock.real (() =>
        Env.real (() =>
          let database := Postgres.Settings.fromEnv "SHOP_DB"
          Sql.overPostgres database Schema.current (tables := Tables.all) (notes := noted) (() =>
            Client.overNet prog)))))

def serve (): {IO, Fail, Partial} () := onHost (() =>
  let port := (Env.getOr "PORT" "8080").toNat.orFail "PORT: expected a number"
  withApis (apis =>
    let settings: Settings := { apis, hookKey = secret "HOOK_KEY" }
    Http.serveWith (port := port) (Service.respond settings)))

--| A round of work every two seconds, for ever. A round that fails is logged, and the next one tries again.
def rounds (apis: Apis): {Client, Clock, Sql Shop, IO, Partial} () :=
  match Fail.toResult (() => Throw.toResult (() => Work.round apis)) with
    | Ok (Ok lines) => lines.forEach IO.printError
    | Ok (Err refusal) => IO.printError "round: ${refusal.message}"
    | Err why => IO.printError "round: ${why}"
  Clock.pause (Duration.ofSeconds 2)
  rounds apis

def work (): {IO, Fail, Partial} () := onHost (() => withApis rounds)

--| Takes somebody on: `NAME desk` or `NAME reader`. Prints their token, once.
def takeOn (): {IO, Fail, Partial} () := onHost (() =>
  match IO.args () with
    | [name, word] =>
      let role := (Role.spelling.read word).orFail "a role is desk or reader"
      let token := Crypto.hex ((Entropy.bytes 32).orFail "the system gives no random bytes")
      match (Staffs.table.add (id => { id, name, token_hash = Crypto.sha256Hex token, role })).save with
        | Ok _ => IO.print token
        | Err clash => Fail.fail "${clash}"
    | _ => Fail.fail "give a name and a role")
