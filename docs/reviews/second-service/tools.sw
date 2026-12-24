-- A lending desk for a small library of tools: a service that remembers.
--
--   $ DESK_KEY=… DESK_FILE=desk.json DESK_PORT=20731 stitchwort run tools.sw
import Std (
  Bool,
  Disk,
  Env,
  Fail,
  FileError,
  Files,
  Http,
  IO,
  Json,
  List,
  Nat,
  Option,
  Result,
  SafeNat,
  Secret,
  State,
  Text,
  Throw
)
import Std.FileError (NotFound)
import Std.Http (ApiError, Hole, Request, Response, Route, Status)
import Std.Http.Method (Delete, Get, Head, Post)

-- What the desk knows, which is also what the file holds.

--| A kind of tool: how many the library owns and how many are out. There
--| is no `Tool` with more out than owned.
@[json]
type Tool = {
  name: Text,
  @[json.digits] owned: Nat,
  @[json.digits] lent: Nat,
  ok: lent ≤ owned
}

--| One loan of one tool. `days` is from 1 to 30; `back` once it is returned.
@[json]
type Loan = {
  @[json.digits] tool: Nat,
  member: Text,
  @[json.digits] days: Nat,
  back: Bool,
  ok: 1 ≤ days ∧ days ≤ 30
}

--| Tools and loans, each known by its place in its list, counting from 1.
@[json]
type Desk = { tools: List Tool, loans: List Loan }

def Desk.empty: Desk := { tools = [], loans = [] }

-- The rules, with no HTTP in them.

def Tool.new (name: Text) (owned: Nat): Tool := { name, owned, lent = 0, ok = arithmetic }

def Tool.left (tool: Tool): Nat := tool.owned - tool.lent

--| The tool with one more out, or `None` when none is left.
def Tool.lendOne (tool: Tool): Option Tool :=
  if h: tool.lent < tool.owned then Some { tool | lent = tool.lent + 1, ok = h } else None

--| The tool with one fewer out.
def Tool.takeBack (tool: Tool): Tool :=
  let ok := tool.ok
  { tool | lent = tool.lent - 1, ok = arithmetic }

--| A loan's length in days, from 1 to 30.
type Days = { days: Nat, ok: 1 ≤ days ∧ days ≤ 30 }

def Days.parse (days: Nat): Option Days := if h: 1 ≤ days ∧ days ≤ 30 then Some { days, ok = h } else None

type Refusal = | NoSuchTool | NoneLeft | NoSuchLoan | AlreadyBack

def Desk.tool (desk: Desk) (id: Nat): Option Tool := if id == 0 then None else desk.tools.get (id - 1)

def Desk.loan (desk: Desk) (id: Nat): Option Loan := if id == 0 then None else desk.loans.get (id - 1)

--| The desk with one more kind of tool, and the tool's number.
def Desk.add (desk: Desk) (tool: Tool): (Desk, Nat) := ({ desk | tools = desk.tools ++ [tool] }, desk.tools.length + 1)

--| Lends one of tool `id`: the desk afterwards and the loan's number.
def Desk.lend (desk: Desk) (id: Nat) (member: Text) (days: Days): Result (Desk, Nat) Refusal :=
  let Some tool := desk.tool id else Err NoSuchTool
  let Some lent := tool.lendOne else Err NoneLeft
  let loan: Loan := { tool = id, member, days = days.days, back = False, ok = days.ok }
  Ok ({ tools = desk.tools.set (id - 1) lent, loans = desk.loans ++ [loan] }, desk.loans.length + 1)

--| Takes loan `id` back: its tool has one fewer out, and the loan is kept, marked.
def Desk.giveBack (desk: Desk) (id: Nat): Result Desk Refusal :=
  let Some loan := desk.loan id else Err NoSuchLoan
  if loan.back then Err AlreadyBack
  else
    let tools := match desk.tool loan.tool with
      | Some tool => desk.tools.set (loan.tool - 1) tool.takeBack
      | None => desk.tools
    Ok { tools, loans = desk.loans.set (id - 1) { loan | back = True } }

--| A tool with none left is never lent out by the desk.
theorem Desk.noneLeftRefused ∀ (desk: Desk) (id: Nat) (tool: Tool) (member: Text) (days: Days)
    (found: desk.tool id = Some tool)
    (none: tool.left = 0):
    desk.lend id member days = Err NoneLeft :=
  let ok := tool.ok
  cases

--| A tool with none left is never lent.
theorem Tool.noneLeftNotLent ∀ (tool: Tool) (none: tool.left = 0): tool.lendOne = None :=
  let ok := tool.ok
  cases

--| A loan given back can't be given back again.
theorem Desk.backOnce ∀ (desk after: Desk) (id: Nat)
    (given: desk.giveBack id = Ok after):
    after.giveBack id = Err AlreadyBack :=
  match found: desk.loan id with
    | Some loan =>
      match back: loan.back with
        | False =>
          match zero: id == 0 with
            | False =>
              let read := List.getSetFound desk.loans (id - 1) { loan | back = True } loan found
              cases

--| Giving a loan back leaves every other loan as it was.
theorem Desk.backKeepsOthers ∀ (desk after: Desk) (id other: Nat)
    (given: desk.giveBack id = Ok after)
    (differ: other ≠ id):
    after.loan other = desk.loan other :=
  match found: desk.loan id with
    | Some loan =>
      match back: loan.back with
        | False =>
          match zero: id == 0 with
            | False =>
              match otherZero: other == 0 with
                | True => cases
                | False =>
                  let apart: other - 1 ≠ id - 1 := arithmetic
                  let kept := List.getSetOther desk.loans (id - 1) { loan | back = True } (other - 1) apart
                  cases

-- What crosses the wire.

@[json]
type NewTool = { name: Text, count: SafeNat }

@[json]
type LoanAsk = { member: Text, days: SafeNat }

@[json]
type ToolView = {
  @[json.digits] id: Nat,
  name: Text,
  @[json.digits] owned: Nat,
  @[json.digits] available: Nat
}

@[json]
type LoanView = {
  @[json.digits] id: Nat,
  @[json.digits] tool: Nat,
  member: Text,
  @[json.digits] days: Nat
}

def Tool.view (tool: Tool) (id: Nat): ToolView := { id, name = tool.name, owned = tool.owned, available = tool.left }

def Desk.views (desk: Desk): List ToolView := desk.tools.withIndex.map ((index, tool) => tool.view (index + 1))

-- Settings, from the environment.

type Config = { port: Nat, file: Std.Path, key: Secret }

def Config.read (): {Env, Fail} Config :=
  let portText := Env.getOr "DESK_PORT" "8080"
  let port :=
    (portText.toNat.filter (n => n ≤ 65535)).orFail "DESK_PORT: expected a number up to 65535, got '${portText}'"
  let key := (Secret.fromEnv "DESK_KEY").orFail "DESK_KEY: not set"
  if key.reveal == "" then Fail.fail "DESK_KEY: empty"
  { port, file = (Env.getOr "DESK_FILE" "desk.json").toPath, key }

-- The file.

--| The desk a file holds, and an empty desk when there is no file yet. A
--| file that doesn't read as a desk stops the program, and is left alone.
def Desk.load (file: Std.Path): {Files, Fail} Desk := match Files.read file with
  | Err (NotFound _) => Desk.empty
  | Err error => Fail.fail "${error}"
  | Ok text =>
    match (Json.decodeText text: Result Desk Json.Error) with
      | Ok desk => desk
      | Err error => Fail.fail "${file} doesn't hold a desk (${error.message}); it is left as it is"

--| Makes `desk` what the service knows, once the file holds it.
def Desk.commit (desk: Desk) (config: Config): {Files, Fail, State Desk} () :=
  match Files.write (config.file, Json.encodeText desk) with
    | Ok _ => State.put desk
    | Err error => Fail.fail "${error}"

-- The service.

def Refusal.refuse: Refusal → {Throw ApiError} a
  | NoSuchTool => Http.refuse Status.notFound "no_such_tool" "no tool has that number"
  | NoneLeft => Http.refuse Status.conflict "none_left" "every one of those is out"
  | NoSuchLoan => Http.refuse Status.notFound "no_such_loan" "no loan has that number"
  | AlreadyBack => Http.refuse Status.conflict "already_back" "that loan was given back before"

--| Refuses a request that changes something and doesn't carry the key.
def Config.guard (config: Config) (request: Request): {Throw ApiError} () := match request.method with
  | Get => ()
  | Head => ()
  | _ =>
    if request.headers.get "x-desk-key" == Some config.key.reveal then ()
    else Http.refuse Status.unauthorized "no_key" "this needs the desk's key in x-desk-key"

def Paths.tool: Http.Path Nat := Http.Path.from "tools" |> .hole (Hole.nat "id")

def readBool: Text → Option Bool := match some
  | "true" => True
  | "false" => False

def availableOnly: Hole Bool :=
  (Hole.text "available").refine "Bool" readBool (flag => if flag then "true" else "false")

def respond (config: Config) (request: Request): {Throw ApiError, Fail, State Desk, Files} Response :=
  config.guard request
  Http.Routes.respond
    [
      Route.on Post (Http.Path.from "tools" |> .body NewTool) (new =>
        if new.name == "" then Http.refuse Status.unprocessable "no_name" "a tool has a name"
        let (desk, id) := (State.get ()).add (Tool.new new.name new.count.toNat)
        desk.commit config
        Http.created ((Tool.new new.name new.count.toNat).view id)),
      Route.on Get (Http.Path.from "tools" |> .query availableOnly) (only =>
        let views := (State.get ()).views
        Http.ok (if only.getOrElse False then views.filter (view => view.available > 0) else views)),
      Route.on Get Paths.tool (id =>
        let Some tool := (State.get ()).tool id else Refusal.refuse NoSuchTool
        Http.ok (tool.view id)),
      Route.on Post (Paths.tool |> .at "loans" |> .body LoanAsk) ((id, ask) =>
        let Some days := Days.parse ask.days.toNat
          else Http.refuse Status.unprocessable "days_refused" "a loan is for 1 to 30 days"
        match (State.get ()).lend id ask.member days with
          | Err refusal => refusal.refuse
          | Ok (desk, loan) =>
            desk.commit config
            Http.created ({ id = loan, tool = id, member = ask.member, days = days.days }: LoanView)),
      Route.on Delete (Http.Path.from "loans" |> .hole (Hole.nat "id")) (id =>
        match (State.get ()).giveBack id with
          | Err refusal => refusal.refuse
          | Ok desk =>
            desk.commit config
            Http.noContent)
    ]
    request

def main(): {IO, Fail, Partial} () := Env.real (() =>
  Files.onDisk (() =>
    let config := Config.read ()
    let desk := Desk.load config.file
    State.eval desk (() => Http.serveWith (port := config.port) (respond config))))

-- Tests: no network, a pretend disk and a pretend environment.

def deskFile: Std.Path := "desk.json".toPath

--| The answers to `requests` in turn, from a service started on `disk`,
--| and the disk afterwards; `Err` if the service wouldn't start.
def served (disk: Disk) (requests: List Request): (Disk, Result (List Response) Text) := Files.simulate disk (() =>
  Fail.toResult (() =>
    Env.fixed [("DESK_KEY", "sesame"), ("DESK_FILE", "desk.json")] (() =>
      let config := Config.read ()
      State.eval (Desk.load config.file) (() => requests.map (Http.answer (respond config))))))

def codes (outcome: (Disk, Result (List Response) Text)): Result (List Nat) Text :=
  outcome.snd.map (.map (.status.code))

def keyed (request: Request): Request := request.withHeader "x-desk-key" "sesame"

def addSaw: Request := keyed (Http.Test.post "/tools" ({ name = "saw", count = 1 }: NewTool))

def borrowSaw: Request := keyed (Http.Test.post "/tools/1/loans" ({ member = "ada", days = 7 }: LoanAsk))

def returnFirst: Request := keyed (Http.Test.request Delete "/loans/1" "".utf8)

test "a tool is added, lent, shown and given back" :=
  (served Disk.empty [addSaw, borrowSaw, Http.Test.get "/tools/1", returnFirst, Http.Test.get "/tools"]).snd.map
    (.map (.body.toText))
    == Ok [
      Some "{\"id\":1,\"name\":\"saw\",\"owned\":1,\"available\":1}",
      Some "{\"id\":1,\"tool\":1,\"member\":\"ada\",\"days\":7}",
      Some "{\"id\":1,\"name\":\"saw\",\"owned\":1,\"available\":0}",
      Some "",
      Some "[{\"id\":1,\"name\":\"saw\",\"owned\":1,\"available\":1}]"
    ]

test "only the available tools, when asked" :=
  (served Disk.empty [addSaw, borrowSaw, Http.Test.get "/tools?available=true"]).snd.map (responses =>
    responses.map (.body.toText) |> .last)
    == Ok (Some (Some "[]"))

test "each way of going wrong has its status" :=
  codes
    (served Disk.empty [
      addSaw,
      borrowSaw,
      borrowSaw,
      returnFirst,
      returnFirst,
      keyed (Http.Test.post "/tools/1/loans" ({ member = "ada", days = 0 }: LoanAsk)),
      keyed (Http.Test.post "/tools/1/loans" ({ member = "ada", days = 31 }: LoanAsk)),
      keyed (Http.Test.post "/tools/9/loans" ({ member = "ada", days = 7 }: LoanAsk)),
      keyed (Http.Test.request Delete "/loans/9" "".utf8),
      keyed (Http.Test.post "/tools" ({ name = "", count = 1 }: NewTool)),
      keyed (Http.Test.postText "/tools" "{\"name\":\"saw\"}"),
      Http.Test.get "/tools/9",
      Http.Test.get "/tools/0",
      Http.Test.get "/tools?available=perhaps",
      Http.Test.get "/nowhere",
      keyed (Http.Test.request Delete "/tools/1" "".utf8)
    ])
    == Ok [201, 201, 409, 204, 409, 422, 422, 404, 404, 422, 400, 404, 404, 400, 404, 405]

test "nothing changes without the key, or with a wrong one" :=
  let outcome := served Disk.empty [
    Http.Test.post "/tools" ({ name = "saw", count = 1 }: NewTool),
    (Http.Test.post "/tools" ({ name = "saw", count = 1 }: NewTool)).withHeader "x-desk-key" "guess",
    Http.Test.request Delete "/loans/1" "".utf8,
    Http.Test.get "/tools"
  ]
  codes outcome == Ok [401, 401, 401, 200] ∧ outcome.fst == Disk.empty

test "a restart finds what was saved" :=
  let first := served Disk.empty [addSaw, borrowSaw]
  (served first.fst [Http.Test.get "/tools/1", borrowSaw]).snd.map (.map (.body.toText))
    == Ok [
      Some "{\"id\":1,\"name\":\"saw\",\"owned\":1,\"available\":0}",
      Some "{\"code\":\"none_left\",\"message\":\"every one of those is out\"}"
    ]

test "what the file holds" :=
  (served Disk.empty [addSaw, borrowSaw]).fst.read deskFile
    == Ok
        "{\"tools\":[{\"name\":\"saw\",\"owned\":1,\"lent\":1}],\"loans\":[{\"tool\":1,\"member\":\"ada\",\"days\":7,\"back\":false}]}"

test "a damaged file stops the service and is left as it was" :=
  let damaged := Disk.fromList [(deskFile, "{\"tools\":[{\"name\":\"saw\",\"owned\":1,\"lent\":")]
  served damaged [addSaw]
    == (
      damaged,
      Err "desk.json doesn't hold a desk (line 1, column 42: expected a value, found the end); it is left as it is"
    )

test "a file that breaks a rule is damaged too: more out than owned" :=
  let wrong := Disk.fromList [(deskFile, "{\"tools\":[{\"name\":\"saw\",\"owned\":1,\"lent\":2}],\"loans\":[]}")]
  let outcome := served wrong [addSaw]
  outcome.fst == wrong ∧ outcome.snd.isErr

test "the key is never printed" :=
  Env.fixed [("DESK_KEY", "sesame")] (() => Fail.toResult (() => "${(Config.read ()).key}")) == Ok "***"
