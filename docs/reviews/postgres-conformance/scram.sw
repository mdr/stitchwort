-- Signing in to a real PostgreSQL with a password, by SCRAM-SHA-256
-- (SW-8000). scram.sh starts a server whose only way in is
-- `scram-sha-256`, PostgreSQL's normal password setting, and runs this:
--
--   $ PGPASSWORD_DESK=… stitchwort run scram.sw -- PORT
--
-- scram-output.txt is what scram.sh printed against PostgreSQL 18.7.
import Std (Clock, Duration, Entropy, Env, IO, List, Nat, Net, Option, Postgres, Result, Secret, Text)
import Std.Postgres.SignInWith (NoPasswordSent, Password)

def settings (port: Nat) (signIn: Postgres.SignInWith): Postgres.Settings :=
  { address = { host = "127.0.0.1", port }, user = "desk", database = "desk", signIn }

--| Connects, asks who it is signed in as and how, and says how long the
--| sign-in took.
def attempt (label: Text) (settings: Postgres.Settings): {Net, Clock, Entropy, IO} () :=
  let before := (Clock.elapsed ()).toMicros
  let connected := Postgres.connect settings
  let took := (Clock.elapsed ()).toMicros - before
  match connected with
    | Err failure => IO.print "${label}: ${failure.describe}"
    | Ok connection =>
      let (answer, after) :=
        connection.ask (Postgres.Query.plain "select current_user, current_setting('password_encryption')")
      let _ := after.close
      match answer with
        | Ok said => IO.print "${label}: signed in, ${said.rows.map (.map (.getOr "null"))}"
        | Err failure => IO.print "${label}: signed in, then ${failure.describe}"
      IO.printError "${label}: connecting and signing in took ${took} microseconds"

def main (): {IO} () := Entropy.system (() =>
  Net.real (() =>
    Clock.real (() =>
      Env.real (() =>
        match ((IO.args ()).map .toNat, Secret.fromEnv "PGPASSWORD_DESK") with
          | ([Some port], Some password) =>
            attempt "the right password" (settings port (Password password))
            attempt "the right password again" (settings port (Password password))
            attempt "a wrong password" (settings port (Password (Secret.of "not-the-password")))
            attempt "no password" (settings port NoPasswordSent)
            attempt "a limit of 1,000 iterations" { settings port (Password password) | scramRoundsAtMost = 1000 }
            attempt "at least 5,000 iterations" { settings port (Password password) | scramRoundsAtLeast = 5000 }
          | _ => IO.print "usage: PGPASSWORD_DESK=… stitchwort run scram.sw -- PORT"))))
