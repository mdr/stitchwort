namespace Gym.Main
-- The service, the worker, and a front desk that calls the service: `serve`, `work` and `desk …`.
import Std (Clock, Duration, Entropy, Env, Fail, Http, IO, List, Net, Postgres, Result, Secret, Sql, Text)
import Std.Http (Client, Origin, RateLimit)
import Gym.Data (Gym, Tables)
import Gym.Desk (Desk)
import Gym.Mollie (Shop)
import Gym.Schema (Schema)
import Gym.Service (respond)
import Gym.Worker (round)

def Shop.fromEnv (): {Env, Fail} Shop :=
  let ours := Env.getOr "GYM_URL" "http://127.0.0.1:8080"
  { api = Origin.fromEnv "MOLLIE_URL", back = "${ours}/thanks", hook = "${ours}/payments/hook" }

--| Runs `prog` on the real network, clock and database, with calls to Mollie signed by `MOLLIE_KEY`. A 429 is
--| waited for, for two seconds at most, since the service answers nobody else meanwhile.
def onHost (prog: Shop → {Client, Env, Clock, Sql Gym, IO, Fail, Partial} ()): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let shop := Shop.fromEnv ()
        let key := (Secret.fromEnv "MOLLIE_KEY").orFail "MOLLIE_KEY: not set"
        let database := Postgres.Settings.fromEnv "GYM_DB"
        Sql.overPostgres database Schema.current (tables := Tables.all) (() =>
          Client.overNet (() =>
            Client.waiting shop.api RateLimit.retryAfter (longest := Duration.ofSeconds 2) (() =>
              Client.signedIn shop.api key (() => prog shop))))))))

--| Round after round. One that fails is logged, and the next tries again.
def rounds (shop: Shop): {Client, Clock, Sql Gym, IO, Partial} () :=
  match Fail.toResult (() => round shop) with
    | Ok lines => lines.forEach IO.printError
    | Err why => IO.printError "this round: ${why}"
  Clock.pause (Duration.ofSeconds 2)
  rounds shop

def serve (): {IO, Fail, Partial} () := onHost (shop =>
  let port := (Env.getOr "PORT" "8080").toNat.orFail "PORT: expected a number"
  Http.serveWith (port := port) (respond shop))

--| Runs one command of the front desk, as whoever `GYM_TOKEN` is for.
def desk (words: List Text): {IO, Fail} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let gym := Origin.fromEnv "GYM_URL"
      let token := (Secret.fromEnv "GYM_TOKEN").orFail "GYM_TOKEN: not set"
      let lines := Client.overNet (() => Client.signedIn gym token (() => Desk.run gym words))
      lines.forEach IO.print)))

def main (): {IO, Fail, Partial} () := match IO.args () with
  | ["serve"] => serve ()
  | ["work"] => onHost rounds
  | ["desk", ..words] => desk words
  | _ => Fail.fail "say `serve`, `work` or `desk …`"
