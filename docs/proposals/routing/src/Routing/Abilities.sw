--| For comparison, not a candidate: routing as Unison's `@unison/routes`
--| does it. A route is a computation that asks the `Dispatch` ability whether
--| the request is its own and gets the holes' values back; alternatives are
--| tried in turn. It reads well, and nothing can be asked of the routes but
--| to run them: no listing, no 405, no check for a route that can't be
--| reached. (Decision D4178 is that routes are a list of values.)
namespace Routing.Abilities

import Std (Empty, List, Nat, Option, Text)
import Routing.Base (Fits, Get, Handlers, Method, Request, Response, request)
import Routing.Pipes (Path, Paths)

ability Dispatch where
  asked: () → {Dispatch} Request
  skip: () → {Dispatch} Empty

--| The holes' values, if the request is for this method and path; otherwise
--| the next alternative is tried.
def route (method: Method) (path: Path f r) (make: f): {Dispatch} r :=
  let asked := Dispatch.asked ()
  if ¬asked.method.same method then Empty.absurd (Dispatch.skip ())
  else
    match path.feed make asked asked.path with
      | Fits (found, []) => found
      | _ => Empty.absurd (Dispatch.skip ())

def attempt (asked: Request) (alternative: () → {Dispatch} Response): Option Response :=
  handle alternative() with
    | return response => Some response
    | Dispatch.asked (), resume => resume asked
    | Dispatch.skip (), _ => None

def serve (alternatives: List (() → {Dispatch} Response)) (asked: Request): Response :=
  alternatives.findMap (attempt asked) |> .getOr { status = 404, body = "nothing here" }

def showParcel (): {Dispatch} Response :=
  let id := route Get Paths.parcel (id => id)
  Handlers.show id (Dispatch.asked ())

def showEvent (): {Dispatch} Response :=
  let (id, seq) := route Get Paths.event (id seq => (id, seq))
  Handlers.event id seq (Dispatch.asked ())

def blankForm (): {Dispatch} Response :=
  route Get Paths.blank ()
  Handlers.blank (Dispatch.asked ())

def routes: List (() → {Dispatch} Response) := [showParcel, showEvent, blankForm]

def answer (asked: Request): (Nat, Text) := (let response := serve routes asked; (response.status, response.body))

test "answers, and a wrong method is only a 404" :=
  [
    answer (request Get ["parcels", "7"]),
    answer (request Get ["parcels", "7", "events", "2"]),
    answer (request Post ["parcels", "7"])
  ]
    == [(200, "parcel 7"), (200, "parcel 7 event 2"), (404, "nothing here")]
