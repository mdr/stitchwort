-- Chapter 12, "One thing proved": a fact about a whole service that has a
-- query parameter, bodies and routes under a prefix. Nothing but a POST is
-- ever answered 201.
import Std (Http, List, Nat, Option, Text, Throw)
import Std.Http (ApiError, Hole, Path, Route, Status)
import Std.Http.Method (Get, Post, Put)

@[json]
type Note = { title: Text, tag: Text }

def Paths.notes: Path (Option Text) := Path.from "notes" |> .query (Hole.text "tag")

def Paths.note: Path Nat := Path.from "notes" |> .hole (Hole.nat "id")

def shelf: List Note := [{ title = "milk", tag = "shop" }, { title = "call Ada", tag = "work" }]

def found (id: Nat): {Throw ApiError} Note :=
  let Some note := shelf.get id else Http.refuse Status.notFound "no_such_note" "no note has that number"
  note

def tagged (tag: Option Text): List Note := match tag with
  | Some wanted => shelf.filter (.tag == wanted)
  | None => shelf

def admin: Http.Routes e := [Route.fixed Get (Path.from "count") (() => Http.ok "${shelf.length} notes")]

def routes: Http.Routes e := [
  Route.on Post (Path.from "notes" |> .body Note) (note => Http.created note),
  Route.on Get Paths.notes (tag => Http.ok (tagged tag)),
  Route.on Get Paths.note (id => Http.ok (found id)),
  Route.on Put (Paths.note |> .body Note) ((_, note) => Http.ok note),
  ..admin.under "admin"
]

test "each route answers" :=
  [
    Http.Test.postText "/notes" "{\"title\":\"eggs\",\"tag\":\"shop\"}",
    Http.Test.get "/notes?tag=shop",
    Http.Test.get "/notes/1",
    Http.Test.get "/notes/7",
    Http.Test.postText "/notes" "{",
    Http.Test.get "/admin/count"
  ].map
    (request => (routes.answer request).status.code)
    == [201, 200, 200, 404, 400, 200]

-- begin only-post-creates
--| Nothing but a POST is ever answered 201: whatever the address, the
--| query and the body, and under `/admin` too. Each route has its proof, in
--| the list's order. The creating route may use that the request is a
--| POST (`own`); every other answer is some other status, so `made`, which
--| says it was 201, can't hold; a query or a body that doesn't read is a
--| 400 (`bad`); and `/notes/{id}` has nothing to refuse with.
theorem onlyPostCreates ∀ (request: Http.Request)
    (created: (routes.answer request).status.code = 201):
    request.method.name = "POST" :=
  Http.Routes.everyAnswer routes request
    (answer => (answer ()).status.code = 201 → request.method.name = "POST")
    (wrong => arithmetic)
    (allowed wrong => arithmetic)
    (
      Http.Route.ownKeeps _ _ _ (own => Http.Route.onKeeps _ _ _ _ _ (note made => own) (error bad made => arithmetic)),
      Http.Route.onKeeps _ _ _ _ _ (tag made => arithmetic) (error bad made => arithmetic),
      Http.Route.onQuietKeeps _ _ _ _ _ (Http.FixedPath.holeQuiet _ _) (id made =>
        match shelf.get id with | None => arithmetic),
      Http.Route.onKeeps _ _ _ _ _ (pair made => arithmetic) (error bad made => arithmetic),
      Http.Routes.underKeeps admin "admin" _ _ (rest => (Http.Route.fixedKeeps _ _ _ _ _ (made => arithmetic), ()))
    )
    created
-- end only-post-creates
