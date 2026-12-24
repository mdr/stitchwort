-- SW-8257: a request handler over `Net, Log, Clock, Sql.Db` and two abilities
-- of the author's own, on their models, answering as many requests as its
-- argument says.
namespace Probe

import Std (Clock, Date, Fail, Http, IO, Instant, List, Nat, Net, Option, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get)
import Std.Sql.Way (Kept)

type Job = { id: Nat, bike: Text, done: Bool }
type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id bike done => { id, bike, done }) |> .with (.id) |> .with (.bike) |> .with (.done))
    (key := (.id))
    |> .withMade (.id)

ability Log where
  log: Text → {Log} ()

def Log.count (prog: () → {Log | e} r): {e} (Nat, r) :=
  let go: Nat → {e} (Nat, r) :=
    handle prog() with
      | return x => lines => (lines, x)
      | Log.log _, k => lines => k () (lines + 1)
  go 0

-- The author's own: who has used how much, and what was seen.
ability Quota where
  spend: Nat → {Quota} Nat

def Quota.from (start: Nat) (prog: () → {Quota | e} r): {e} (Nat, r) :=
  let go: Nat → {e} (Nat, r) :=
    handle prog() with
      | return x => spent => (spent, x)
      | Quota.spend n, k => spent => k (spent + n) (spent + n)
  go start

ability Audit where
  saw: Nat → {Audit} ()

def Audit.total (prog: () → {Audit | e} r): {e} (Nat, r) :=
  let go: Nat → {e} (Nat, r) :=
    handle prog() with
      | return x => total => (total, x)
      | Audit.saw n, k => total => k () (total + n)
  go 0

def shown (id: Nat): {Net, Log, Clock, Sql Shop, Audit, Quota, Fail, Throw ApiError} Response :=
  Log.log "asked for job ${id}"
  Audit.saw id
  let spent := Quota.spend 1
  let at := Clock.now ()
  if Net.askedToStop () then Http.refuse Status.conflict "stopping" "try another"
  else
    match (Jobs.table.all |> .whereIs (.id) id |> .first |> .fetch) with
      | Some job => Http.ok "${job.bike} ${spent} ${at}"
      | None => Http.refuse Status.notFound "no_such_job" "no job has that number"

def respond (request: Request): {Throw ApiError, Fail, Net, Log, Clock, Sql Shop, Audit, Quota} Response :=
  Http.Routes.respond [Route.on Get (Path.from "jobs" |> .hole (Hole.nat "job")) shown] request

def serve: Nat → Nat → {Net, Log, Clock, Sql Shop, Audit, Quota} Nat
  | 0, codes => codes
  | Succ n, codes =>
    let request := if n % 2 == 0 then Http.Test.get "/jobs/1" else Http.Test.get "/jobs/3"
    let answer := Http.answer respond request
    serve n ((codes + answer.status.code) % 1000007)

def shop: Shop := { jobs = [{ id = 1, bike = "tandem", done = False }, { id = 2, bike = "trike", done = True }] }

def main(): {IO} () :=
  let rounds := (IO.args ()).head.flatMap .toNat |> .getOr 3
  let (lines, (total, (spent, (_, (codes, _))))) := Log.count (() =>
    Audit.total (() =>
      Quota.from 0 (() =>
        Sql.onModel shop Kept (() =>
          Net.scripted [] (() => Clock.fixed (Instant.at (Date.of 2026 12 23) 9 30 0) (() => serve rounds 0))))))
  IO.print "${codes} ${lines} ${total} ${spent}"
