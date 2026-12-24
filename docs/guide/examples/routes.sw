-- Chapter 8: routes as a list of values.
import Std (Fail, Http, IO, List, Nat, Option, Result, SafeNat, Text, Throw)
import Std.Http (ApiError, Hole, Path, Response, Route, Status)
import Std.Http.Method (Get, Post)

-- begin routes
type Shelf = new Nat

def Shelf.hole: Hole Shelf := (Hole.nat "shelf").as "Shelf" Shelf (.value)

def Paths.book: Path (Shelf, Nat) := Path.from "shelves" |> .hole Shelf.hole |> .at "books" |> .hole (Hole.nat "place")

def Paths.search: Path (Option Text) := Path.from "books" |> .query (Hole.text "title")

def book (shelf: Shelf) (place: Nat): {Throw ApiError} Text :=
  if place > 40 then Http.refuse Status.notFound "no_such_book" "a shelf holds 40 books"
  "book ${place} on shelf ${shelf.value}"

def routes: Http.Routes e := [
  Route.on Get Paths.book ((shelf, place) => Http.ok (book shelf place)),
  Route.on Get Paths.search (title => Http.ok "looking for ${title.getOrElse "anything"}"),
  Route.on Post (Path.from "totals" |> .body (List SafeNat)) (numbers => Http.ok "${numbers.length} numbers"),
  Route.fixed Get (Path.from "shelves" |> .at "count") (() => Http.ok "12 shelves")
]
-- end routes

-- begin routes-tests
test "a book" := Http.answer routes.respond (Http.Test.get "/shelves/3/books/7") == Http.ok "book 7 on shelf 3"
test "each ending has its status" :=
  [
    Http.Test.get "/books?title=emma",
    Http.Test.get "/shelves/3/books/70",
    Http.Test.get "/shelves/three/books/7",
    Http.Test.get "/totals",
    Http.Test.postText "/totals" "[1, 2,"
  ].map
    (request => (Http.answer routes.respond request).status.code)
    == [200, 404, 404, 405, 400]
test "a 405 says what the address takes" :=
  (Http.answer routes.respond (Http.Test.get "/totals")).headers.get "allow" == Some "POST"
test "the listing" :=
  routes.describe
    == ["GET /shelves/{shelf: Shelf}/books/{place: Nat}", "GET /books ?title: Text", "POST /totals body: JSON",
      "GET /shelves/count"]
test "links come from the same paths" :=
  [Paths.book.link (Shelf 3, 7), Paths.search.link (Some "war & peace")]
    == ["/shelves/3/books/7", "/books?title=war%20%26%20peace"]
test "and requests, for holes known only when the test runs" :=
  [3, 4].map (shelf => Http.answer routes.respond (Http.Test.to Get Paths.book (Shelf shelf, 7)))
    == [Http.ok "book 7 on shelf 3", Http.ok "book 7 on shelf 4"]
-- end routes-tests

-- begin routes-hidden
theorem nothingHidden: Http.Routes.hidden (routes: Http.Routes e) = [] := byComputing
-- end routes-hidden

-- begin routes-main
def main(): {IO, Fail, Partial} () := Http.serve (port := 8080) routes
-- end routes-main
