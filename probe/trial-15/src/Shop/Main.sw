namespace Shop.Main

-- Two programs over one database: `serve` answers requests, and `work` sends the reminders.
import Std (Clock, Entropy, Env, Fail, Http, IO, List, Net, Postgres, Secret, Sql, Text)
import Std.Http (Client, Origin)
import Shop.Reminders (rounds)
import Shop.Schema (Schema)
import Shop.Service (respond)
import Shop.Store (Shop, Tables)

def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

def onHost (prog: () → {Client, Env, Clock, Sql Shop, IO, Fail, Partial} ()): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let database := Postgres.Settings.fromEnv "SHOP_DB"
        Sql.overPostgres database Schema.current (tables := Tables.all) (notes := noted) (() => Client.overNet prog)))))

def work (): {IO, Fail, Partial} () := onHost (() =>
  let api := Origin.fromEnv "SMS_URL"
  let key := (Secret.fromEnv "SMS_KEY").orFail "SMS_KEY: not set"
  Client.signedIn api key (() => rounds api))

def serve (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let database := Postgres.Settings.fromEnv "SHOP_DB"
        let weather := Origin.fromEnv "WEATHER_URL"
        let port := (Env.getOr "PORT" "8080").toNat.orFail "PORT: expected a number"
        Sql.overPostgres database Schema.current (tables := Tables.all) (notes := noted) (() =>
          Client.overNet (() => Http.serveWith (port := port) (respond weather)))))))

def main (): {IO, Fail, Partial} () := match IO.args () with
  | ["serve"] => serve ()
  | ["work"] => work ()
  | _ => Fail.fail "say `serve` or `work`"
