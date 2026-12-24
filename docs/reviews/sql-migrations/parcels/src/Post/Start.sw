-- What the parcel service does when it connects, before it listens
-- (docs/reviews/sql-migrations/verify.sh shows it at work):
--
--   stitchwort run Post.Start.main -- 127.0.0.1 PORT USER DATABASE migrations
--
-- It prints the report of `Sql.verify` and how long the check took, and
-- fails when a difference stops the service.
namespace Post.Start

import Std (Clock, Fail, Files, IO, Net, Postgres, Sql)

def checked (arguments: List Text): {Net, Clock, Files, IO} Result () Text := match arguments with
  | [host, port, user, database, folder] =>
    let migrations <- Sql.Migrate.files folder.toPath
    (match Postgres.connect { address = { host, port = port.toNat.getOr 5432 }, user, database } with
      | Err failure => Err failure.describe
      | Ok connection =>
        let before := Clock.elapsed ()
        let (outcome, after) := Sql.verify connection Post.Schema.current migrations
        let took := (Clock.elapsed ()).toMicros - before.toMicros
        let _ := after.close
        IO.print "the check took ${took / 1000}.${(took % 1000) / 100} ms"
        match outcome with
          | Err why => Err "the database could not be asked: ${why}"
          | Ok report =>
            report.notes.forEach (note => IO.print "note: ${note}")
            if report.stops.isEmpty then
              IO.print "the database is the schema: the service may listen"
              Ok ()
            else Err ((report.stops.map (stop => "stop: ${stop}")).joinWith "\n"))
  | _ => Err "usage: HOST PORT USER DATABASE MIGRATIONS"

def main (): {IO, Fail} () := match Net.real (() => Clock.real (() => Files.onDisk (() => checked (IO.args ())))) with
  | Ok _ => ()
  | Err why => Fail.fail why
