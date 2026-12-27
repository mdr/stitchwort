-- expect-warning: L-SPLIT-TRANSACTION
-- A check made before the server starts, which only decides whether it starts,
-- is not a read that the requests' writes rest on. A value read before it and
-- used in a handler is one, and so is the check for what the definition itself
-- writes. The definitions in the first part are not reported, those in the
-- second are.
import Std (Bool, Fail, Http, IO, List, Nat, Sql, Text, Throw)
import Std.Http (ApiError, Request, Response)

@[sql]
type Booking = { room: Nat, guest: Text }

type Inn = { bookings: List Booking }

def Bookings.table: Sql.Table Inn Booking := Sql.table .bookings (key := .room)

def full: {Sql Inn, Fail} Bool := (Bookings.table.all |> .whereIs (.room) 1).any.fetch

def saved (room: Nat): {Sql Inn, Fail} Bool := (Bookings.table.insert { room, guest = "ada" }).save.isOk

def respond (request: Request): {Sql Inn, Throw ApiError, Fail, IO} Response :=
  let _ := saved request.body.length
  Http.ok "saved"

-- Not reported.

--| The check only decides whether the server starts.
def checksFirst (): {Sql Inn, IO, Fail, Partial} () :=
  if full then Fail.fail "full"
  Http.serveWith (request => respond request)

--| The same with the handler by its name.
def checksThenNamed (): {Sql Inn, IO, Fail, Partial} () := if full then Fail.fail "full" else Http.serveWith respond

--| The server is in a helper.
def serves (): {Sql Inn, IO, Fail, Partial} () := Http.serveWith respond

def checksThenHelper (): {Sql Inn, IO, Fail, Partial} () :=
  if full then Fail.fail "full"
  serves ()

--| What the handler goes over came with the request.
def checksThenLoops (): {Sql Inn, IO, Fail, Partial} () :=
  if full then Fail.fail "full"
  Http.serveWith (request =>
    [1, 2].forEach (room =>
      let _ := saved (room + request.body.length)
      ())
    Http.ok "saved")

--| What stops a handler stops nothing after the server.
def writesWhenStopped (): {Sql Inn, IO, Fail, Partial} () :=
  Http.serveWith (request => if full then Fail.fail "full" else Http.ok "free")
  let _ := saved 1
  ()

--| What was read before the server started is read again where it is used.
def readsAgain (): {Sql Inn, IO, Fail, Partial} () :=
  let _ := Bookings.table.all.fetch.length
  Http.serveWith (request =>
    let _ := Sql.transaction (() => saved Bookings.table.all.fetch.length)
    respond request)

-- Reported. In the first four a request writes what was read before the server
-- started, and the note says to read it again in the handler (SW-8829).

--| The number was read before the server started, and each request writes it.
def usesInHandler (): {Sql Inn, IO, Fail, Partial} () :=
  let count := Bookings.table.all.fetch.length
  Http.serveWith (request =>
    let _ := saved count
    respond request)

def servesFor (count: Nat): {Sql Inn, IO, Fail, Partial} () := Http.serveWith (request =>
  let _ := saved count
  respond request)

--| The same, handed to a helper.
def handsOn (): {Sql Inn, IO, Fail, Partial} () := servesFor Bookings.table.all.fetch.length

def withCount (use: Nat → {Sql Inn, IO, Fail, Partial} ()): {Sql Inn, IO, Fail, Partial} () :=
  use Bookings.table.all.fetch.length

--| The same, handed to a function in which the server is.
def handedTo (): {Sql Inn, IO, Fail, Partial} () := withCount (count => servesFor count)

def handedToLambda (): {Sql Inn, IO, Fail, Partial} () := withCount (count =>
  Http.serveWith (request =>
    let _ := saved count
    respond request))

--| It writes before it serves.
def writesBefore (): {Sql Inn, IO, Fail, Partial} () :=
  if full then Fail.fail "full"
  let _ := saved 1
  Http.serveWith respond

--| It writes once the server has stopped.
def writesAfter (): {Sql Inn, IO, Fail, Partial} () :=
  if full then Fail.fail "full"
  Http.serveWith respond
  let _ := saved 1
  ()

--| The handler reads and writes itself.
def handlerSplits (): {Sql Inn, IO, Fail, Partial} () :=
  Http.serveWith (request => if full then Http.ok "full" else respond request)

--| Not a server: it runs `work` until it says that it is done.
def retry (work: () → {IO, Partial | e} Bool): {IO, Partial | e} () := if work () then () else retry work

--| The write is run on the strength of the check.
def checksThenRetries (): {Sql Inn, IO, Fail, Partial} () :=
  if full then Fail.fail "full"
  retry (() => saved 1)
