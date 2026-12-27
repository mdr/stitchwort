namespace Workshop.Try

--| Lists the payments the API has, two to a page.
import Std (Clock, Env, Fail, IO, List, Net, Result)
import Std.Http (Client)
import Workshop (Payments, Programs)

def main(): {IO, Fail} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      Client.overNet (() =>
        Programs.withApis (apis =>
          match Payments.all apis.payments (perPage := 2) with
            | Ok payments => IO.print "${payments.map .id}"
            | Err unfinished => IO.print unfinished.describe)))))
