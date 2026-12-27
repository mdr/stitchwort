namespace Workshop.Messages

--| The messages API: camelCase, a bearer token, and 429 with `retry-after`.
import Std (Duration, Http, Instant, Json, Option, Result, Text)
import Std.Http (Client, Origin, Path, Problem)
import Std.Http.Method (Post)
import Std.Http.Problem (Refused)

@[json]
type NewMessage = { clientReference: Text, toName: Text, bodyText: Text }

@[json]
type Message = { messageId: Text, queuedAt: Instant }

def Paths.messages: Path NewMessage := Path.from "messages" |> .body NewMessage

def send (api: Origin) (new: NewMessage): {Client} Result Message Problem :=
  Client.call Post api Paths.messages new Message (within := Duration.ofSeconds 3)

--| How long to wait before the next try: what the API asked for, or ten seconds.
def waitFor (problem: Problem): Duration :=
  let asked := match problem with
    | Refused response _ => (response.headers.get "retry-after").flatMap .toNat
    | _ => None
  Duration.ofSeconds ((asked.getOr 10).min 3600)
