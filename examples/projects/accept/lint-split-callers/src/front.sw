--| Serves a value read before the server starts. No caller could put the read
--| and the write in one transaction, so this is reported here, though nothing
--| in this namespace runs it.
namespace Front

import Rooms (Bookings, Inn)
import Std (Fail, Http, IO, Sql)

def counting (): {Sql Inn, IO, Fail, Partial} () :=
  let count := Bookings.table.all.fetch.length
  Http.serveWith (request =>
    let _ := (Bookings.table.insert { room = count, guest = "Ada" }).save
    Http.ok "saved")
