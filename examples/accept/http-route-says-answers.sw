-- A rule about every request to a service with routes that say what their answers
-- are, for a description of the service (`.answers`, `.answersBytes`). What a
-- route says changes nothing of what its handler does, so its proof is that of
-- the route without it, inside `Route.answersHandles`. (SW-8749)
import Std (Bytes, Fail, Http, List, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route)
import Std.Http.Method (Get)

type Shop = { names: List Text }

def Paths.named: Path Text := Path.from "names" |> .hole (Hole.text "name")

def exported (name: Text): Response := Http.okText "text/csv" "name\n${name}\n"

def drawn (name: Text): Response := Http.okBytes "image/x-name" name.utf8

def respond (request: Request): {Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.on Get Paths.named exported |> .answers "text/csv",
      Route.on Get (Paths.named |> .at "picture") drawn |> .answersBytes "image/x-name",
      Route.on Get (Paths.named |> .at "plain") exported
    ]
    request

theorem everyRequest ∀ (rule: Shop → Prop) (request: Request) (shop: Shop) (way: Sql.Way) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule shop way (Sql.outcome (() => answer ())))
    (error => before)
    (
      Route.answersHandles (Route.handles (name => before)),
      Route.answersBytesHandles (Route.handles (name => before)),
      Route.handles (name => before),
      ()
    )
