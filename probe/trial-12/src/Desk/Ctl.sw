-- The desk's API from the command line: `sync`, `list [STATUS]`, `show ID`, `ask REQUEST PAYMENT PENCE`.
namespace Desk.Ctl

import Desk.Api (Api)
import Std (Clock, Duration, Env, Fail, IO, Nat, Net, Option, SafeNat, Text)
import Std.Http (Client, Origin)

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let desk := Origin.fromEnv "DESK_URL"
      Client.overNet (() =>
        match IO.args () with
          | ["sync"] => IO.print "${Api.sync.callOrFail desk () (within := Duration.ofSeconds 25)}"
          | ["list"] => (Api.refunds.callOrFail desk None).forEach (row => IO.print "${row}")
          | ["list", status] => (Api.refunds.callOrFail desk (Some status)).forEach (row => IO.print "${row}")
          | ["show", id] => IO.print "${Api.refund.callOrFail desk id}"
          | ["ask", request, payment, pence] =>
            let pence := (pence.toNat.flatMap SafeNat.ofNat).orFail "PENCE: expected a number"
            match Api.ask.callOrFail desk { request, payment, pence } with
              | Ok ask => IO.print "${ask}"
              | Err clash => IO.print "used before: ${clash}"
          | _ => Fail.fail "say sync, list, show or ask"))))
