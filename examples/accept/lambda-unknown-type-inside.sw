-- A lambda inside the value that an argument, a `let` or a list's item is,
-- where nothing has said the type yet (SW-7688): in a constructor, in a pair,
-- in the arms of an `if` or a `match`, at the end of a block, or as what
-- another lambda gives. It is inferred as an argument is
-- (lambda-unknown-type-builder.sw), so what is written after it may say what
-- its parameters are. Each definition is given with the types written too: it
-- is the same term, but for a written type that an arm keeps.
import Std (Bool, List, Map, Nat, Option, Text)

type Request = { path: List Text, user: Option Text }

type Route (h: Type) = { name: Text, handler: h }

def Route.of (name: Text) (handler: h): Route h := { name, handler }

def Route.with (route: Route (a → b)) (x: a): Route b := { name = route.name, handler = route.handler x }

def request: Request := { path = ["parcels", "7"], user = Some "ada" }

def optionWritten: Option Nat := Some ((asked: Request) => asked.path.length) |> .map (f => f request)

def option: Option Nat := Some (asked => asked.path.length) |> .map (f => f request)

test "in a constructor" := option == Some 2 ∧ optionWritten == Some 2

def tableWritten: Option Nat :=
  Map.fromList [("size", (n: Nat) => n + 1), ("twice", (n: Nat) => n * 2)] |> .get "twice" |> .map (f => f 4)

def table: Option Nat := Map.fromList [("size", n => n + 1), ("twice", n => n * 2)] |> .get "twice" |> .map (f => f 4)

test "in a table's pairs" := table == Some 8 ∧ tableWritten == Some 8

def armsWritten (open: Bool): Route Nat :=
  Route.of "arms" (if open then (asked: Request) => asked.path.length else (_: Request) => 0) |> .with request

def arms (open: Bool): Route Nat :=
  Route.of "arms" (if open then asked => asked.path.length else _ => 0) |> .with request

test "in an if's arms" := (arms True).handler == 2 ∧ (armsWritten True).handler == 2

def matchedWritten (limit: Option Nat): Route Nat :=
  Route.of "matched"
    (match limit with
      | Some most => (asked: Request) => asked.path.length.min most
      | None => (asked: Request) => asked.path.length)
    |> .with request

def matched (limit: Option Nat): Route Nat :=
  Route.of "matched"
    (match limit with
      | Some most => asked => asked.path.length.min most
      | None => asked => asked.path.length)
    |> .with request

test "in a match's arms" := (matched (Some 1)).handler == 1 ∧ (matchedWritten None).handler == 2

def blockWritten (n: Nat): Route Nat :=
  Route.of "block" (let most := n + 1; (asked: Request) => asked.path.length + most) |> .with request

def block (n: Nat): Route Nat :=
  Route.of "block" (let most := n + 1; asked => asked.path.length + most) |> .with request

test "at the end of a block" := (block 1).handler == 4 ∧ (blockWritten 1).handler == 4

def givenWritten: Route Nat :=
  Route.of "given" ((x, y) => (asked: Request) => asked.path.length + x + y) |> .with (1, 2) |> .with request

def given: Route Nat := Route.of "given" ((x, y) => asked => asked.path.length + x + y) |> .with (1, 2) |> .with request

test "given by a function of a pair" := given.handler == 5 ∧ givenWritten.handler == 5
