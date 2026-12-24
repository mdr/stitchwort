-- Chapter 13: a service that remembers. A lending desk for a tool library:
-- POST /tools adds a tool, GET /tools/{id} shows it, POST /tools/{id}/loans
-- lends one of it.
import Std (Disk, Env, Fail, Files, Http, IO, Json, SafeNat, Secret, State, Throw)
import Std.FileError (NotFound)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Head, Post)

-- begin types
--| A kind of tool: how many the library owns, and how many are out.
@[json]
type Tool = {
  name: Text,
  @[json.digits] owned: Nat,
  @[json.digits] lent: Nat,
  ok: lent ≤ owned
}

--| What the service knows, which is also what its file holds. A tool's
--| number is its place in the list, counting from 1.
@[json]
type Desk = { tools: List Tool }

@[json]
type NewTool = { name: Text, count: SafeNat }
-- end types

-- begin rules
def Tool.new (name: Text) (owned: Nat): Tool := { name, owned, lent = 0, ok = arithmetic }

--| The tool with one more out, or `None` when none is left.
def Tool.lendOne (tool: Tool): Option Tool :=
  if h: tool.lent < tool.owned then Some { tool | lent = tool.lent + 1, ok = h } else None

def Desk.tool (desk: Desk) (id: Nat): Option Tool := if id == 0 then None else desk.tools.get (id - 1)

type Refusal = | NoSuchTool | NoneLeft

--| The desk after lending one of tool `id`.
def Desk.lend (desk: Desk) (id: Nat): Result Desk Refusal :=
  let Some tool := desk.tool id else Err NoSuchTool
  let Some lent := tool.lendOne else Err NoneLeft
  Ok { tools = desk.tools.set (id - 1) lent }
-- end rules

-- begin theorem
--| A tool that is all out is never lent, whatever else the desk holds.
theorem Desk.allOutRefused ∀ (desk: Desk) (id: Nat) (tool: Tool)
    (found: desk.tool id = Some tool)
    (allOut: tool.lent = tool.owned):
    desk.lend id = Err NoneLeft :=
  cases
-- end theorem

-- begin settings
type Settings = { port: Nat, file: Std.Path, key: Secret }

def Settings.read (): {Env, Fail} Settings :=
  let port := Env.getOr "DESK_PORT" "8080"
  {
    port = (port.toNat.filter (n => n ≤ 65535)).orFail "DESK_PORT: expected a number up to 65535, got '${port}'",
    file = (Env.getOr "DESK_FILE" "desk.json").toPath,
    key = (Secret.fromEnv "DESK_KEY").orFail "DESK_KEY: not set"
  }
-- end settings

-- begin file
--| The desk a file holds, or an empty desk when there is no file yet. A
--| file that doesn't read as a desk stops the program, and is left alone.
def Desk.load (file: Std.Path): {Files, Fail} Desk := match Files.read file with
  | Err (NotFound _) => { tools = [] }
  | Err error => Fail.fail "${error}"
  | Ok text =>
    Json.decodeText text
      |> match
        | Ok desk => desk
        | Err error => Fail.fail "${file} doesn't hold a desk (${error.message}); it is left as it is"

--| Makes `desk` what the service knows, once the file holds it.
def Desk.save (desk: Desk) (settings: Settings): {Files, Fail, State Desk} () :=
  match Files.write (settings.file, Json.encodeText desk) with
    | Ok _ => State.put desk
    | Err error => Fail.fail "${error}"
-- end file

-- begin service
--| Refuses a request that changes something and doesn't carry the key.
def Settings.guard (settings: Settings) (request: Request): {Throw ApiError} () := match request.method with
  | Get => ()
  | Head => ()
  | _ =>
    if request.headers.get "x-desk-key" == Some settings.key.reveal then ()
    else Http.refuse Status.unauthorized "no_key" "this needs the desk's key in x-desk-key"

def Paths.tool: Path Nat := Path.from "tools" |> .hole (Hole.nat "id")

--| The routes, over whatever holds the desk: `desk ()` is what the service
--| knows now, and `save` makes another desk what it knows.
def routes (desk: () → {e} Desk) (save: Desk → {Fail | e} ()): Http.Routes e := [
  Route.on Post (Path.from "tools" |> .body NewTool) (new =>
    let tools := (desk ()).tools ++ [Tool.new new.name new.count.toNat]
    save { tools }
    Http.created (Paths.tool.link tools.length)),
  Route.on Get Paths.tool (id =>
    let Some tool := (desk ()).tool id else Http.refuse Status.notFound "no_such_tool" "no tool has that number"
    Http.ok tool),
  Route.on Post (Paths.tool |> .at "loans") (id =>
    match (desk ()).lend id with
      | Err NoSuchTool => Http.refuse Status.notFound "no_such_tool" "no tool has that number"
      | Err NoneLeft => Http.refuse Status.conflict "none_left" "every one of those is out"
      | Ok lent =>
        save lent
        Http.created (lent.tool id))
]

def respond (settings: Settings) (request: Request): {Throw ApiError, Fail, State Desk, Files} Response :=
  settings.guard request
  (routes (() => State.get ()) (.save settings)).respond request
-- end service

-- begin main
def main(): {IO, Fail, Partial} () := Env.real (() =>
  Files.onDisk (() =>
    let settings := Settings.read ()
    let desk := Desk.load settings.file
    State.eval desk (() => Http.serveWith (port := settings.port) (respond settings))))
-- end main

-- begin served
--| The answers to `requests` in turn from a service started on `disk`, and
--| the disk afterwards; `Err` if the service wouldn't start.
def served (disk: Disk) (requests: List Request): (Disk, Result (List Response) Text) := Files.simulate disk (() =>
  Fail.toResult (() =>
    Env.fixed [("DESK_KEY", "sesame")] (() =>
      let settings := Settings.read ()
      State.eval (Desk.load settings.file) (() => requests.map (Http.answer (respond settings))))))

def keyed (request: Request): Request := request.withHeader "x-desk-key" "sesame"

def addSaw: Request := keyed (Http.Test.post "/tools" ({ name = "saw", count = 1 }: NewTool))

def borrowSaw: Request := keyed (Http.Test.request Post "/tools/1/loans" "".utf8)
-- end served

def codes (outcome: (Disk, Result (List Response) Text)): Result (List Nat) Text :=
  outcome.snd.map (.map (.status.code))

test "added, lent, and then none is left" :=
  codes (served Disk.empty [addSaw, borrowSaw, borrowSaw, Http.Test.get "/tools/1", Http.Test.get "/tools/2"])
    == Ok [201, 201, 409, 200, 404]

test "nothing changes without the key" :=
  let outcome := served Disk.empty [Http.Test.post "/tools" ({ name = "saw", count = 1 }: NewTool)]
  codes outcome == Ok [401] ∧ outcome.fst == Disk.empty

-- begin restart
test "a restart finds what was saved" :=
  let before := served Disk.empty [addSaw, borrowSaw]
  (served before.fst [Http.Test.get "/tools/1"]).snd.map (.map (.body.toText))
    == Ok [Some "{\"name\":\"saw\",\"owned\":1,\"lent\":1}"]

test "a damaged file stops the service, and is left as it was" :=
  let damaged := Disk.fromList [("desk.json".toPath, "{\"tools\":[{\"name\":\"saw\",\"owned\":1,\"lent\":2}]}")]
  served damaged [addSaw]
    == (damaged, Err "desk.json doesn't hold a desk (tools[0]: `Tool` needs lent ≤ owned); it is left as it is")
-- end restart

-- begin read-back-facts
--| A tool is read back from its JSON, the check of its `ok` passing again.
theorem Tool.faithful: Json.IsFaithful Tool := { whole = byComputing, fits = (scope tool => byComputing), back = cases }

--| A desk is, since its tools are.
theorem Desk.faithful: Json.IsFaithful Desk :=
  let tools := Json.faithfulList Tool.faithful
  {
    whole = byComputing,
    fits = (scope desk => rewrite tools.fits (scope.inside (Json.shapeOf Desk)) desk.tools),
    back = (desk => rewrite tools.back desk.tools)
  }
-- end read-back-facts

-- begin read-back
--| What the service saves, it can load: every desk's file reads as that desk.
theorem Desk.fileReadBack ∀ (desk: Desk): Json.decodeText (Json.encodeText desk) = Ok desk :=
  Desk.faithful.textReadBack desk byComputing byComputing byComputing
-- end read-back

-- begin looking
--| Looking writes nothing: whatever `GET` is asked of the service, at any
--| address and whatever it knows, the disk is afterwards as it was. Proof
--| idea: `Http.Routes.everyRespond` over `routes`, the property being what
--| `respond` does with the routes' answer (`service` is its body with
--| `answer ()` where the routes were); the two `Post` routes don't take a
--| `GET`, and the other only reads.
theorem lookingWritesNothing ∀ (settings: Settings) (request: Request) (desk: Desk) (disk: Disk)
    (looking: request.method = Get):
    (Files.simulate disk (() => State.run desk (() => Http.answer (respond settings) request))).fst = disk :=
  Http.Routes.everyRespond
    (routes (() => State.get ()) (.save settings))
    request
    (answer =>
      let service: () → {Throw ApiError, Fail, State Desk, Files} Response := () =>
        settings.guard request
        answer ()
      (Files.simulate disk (() => State.run desk (() => Http.answer (_ => service ()) request))).fst = disk)
    (rewrite looking)
    (allowed => rewrite looking)
    (
      Http.Route.skips _ _ _ (rewrite looking),
      Http.Route.onKeeps _ _ _ _ _ (id => rewrite looking then cases) (error refused => rewrite looking),
      Http.Route.skips _ _ _ (rewrite looking),
      ()
    )
-- end looking
