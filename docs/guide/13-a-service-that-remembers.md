# 13. A service that remembers

The service of [chapter 12](12-write-a-service.md) computes an answer and forgets the request. This one keeps what it is told. It is a lending desk for a small library of tools. It knows how many of each tool are out, saves that to a file, and finds it again after a restart. Its port, its file and a key that callers must show come from the environment. It too adds nothing to the language: what it knows is held by an ability handled round the server, as the log was in chapter 12.

The whole program is [examples/desk.sw](examples/desk.sw), about 120 lines without its tests. `POST /tools` adds a tool, `GET /tools/1` shows one, and `POST /tools/1/loans` lends one.

## What it knows

<!-- snippet: desk.sw#types -->
```stitchwort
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
```

`Desk` is the whole of what the service knows, and it is marked `@[json]` because the same value is what the file holds. A `Tool` carries a proof that no more are out than the library owns ([chapter 10](10-proofs.md), "Dependent types"), so no function here can make a tool that breaks the rule, and none has to check for one.

A proof field isn't written to the file. When a `Tool` is read, the fact is checked again, and a file that says two are out of one is refused as a file with a missing bracket is. That is the damaged file's test, below.

## The rules

<!-- snippet: desk.sw#rules -->
```stitchwort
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
```

`Tool.lendOne` is where the rule is kept: the `if` names its condition `h`, and `h` is the proof the new tool needs. `{ tool | lent = …, ok = h }` is a copy with those fields replaced ([chapter 3](03-data.md)); the old proof is about the old `lent`, so a new one is needed. It could be left out here, as in a literal, since the compiler looks for it among the facts and the `if` gives it; without the `if`, the function doesn't compile.

`Desk.lend` decides. It takes the desk as it is and gives the desk as it would be, or the reason why not. It has no state, no file and no HTTP in it. That makes it the function to prove something about:

<!-- snippet: desk.sw#theorem -->
```stitchwort
--| A tool that is all out is never lent, whatever else the desk holds.
theorem Desk.allOutRefused ∀ (desk: Desk) (id: Nat) (tool: Tool)
    (found: desk.tool id = Some tool)
    (allOut: tool.lent = tool.owned):
    desk.lend id = Err NoneLeft :=
  cases
```

`cases` follows the function's decisions and finds that with `lent = owned` the `if` in `lendOne` can only say no. The statement is about every desk and every tool, not the ones a test thought of.

## Settings

<!-- snippet: desk.sw#settings -->
```stitchwort
type Settings = { port: Nat, file: Std.Path, key: Secret }

def Settings.read (): {Env, Fail} Settings :=
  let port := Env.getOr "DESK_PORT" "8080"
  {
    port = (port.toNat.filter (n => n ≤ 65535)).orFail "DESK_PORT: expected a number up to 65535, got '${port}'",
    file = (Env.getOr "DESK_FILE" "desk.json").toPath,
    key = (Secret.fromEnv "DESK_KEY").orFail "DESK_KEY: not set"
  }
```

`Settings.read` performs `Env` ([chapter 8](08-abilities.md), "The clock and the environment") and fails with the variable's name when one is wrong or missing, so a service that is set up badly stops before it listens. The key is a `Secret` ([chapter 6](06-namespaces-and-library.md)): it prints as `***`, and `reveal` is the one way to read it. The file's path is written `Std.Path` in full, because the short name `Path` is the routes', imported from `Std.Http`.

## The file

<!-- snippet: desk.sw#file -->
```stitchwort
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
```

`Desk.load` runs once, at the start. No file means a new desk. A file that is there but doesn't read as a `Desk` is a failure, not an empty desk. Starting empty would overwrite it at the first change, and the data would be gone. Nothing at the call says which type `Json.decodeText` is to read: the arms do, since `desk` is what the function returns. That needs the value first, `Json.decodeText text |> match`. Written `match Json.decodeText text with`, the `match` waits for the type before it reads its arms, and the type has to be given: `(Json.decodeText text: Result Desk Json.Error)`.

`Desk.save` is the only place the state changes, and it writes the file first. `Files.write` replaces the file whole, through a temporary file, so the file never holds half a desk. Only when the write has worked does `State.put` show the new desk to later requests. If the write fails, the caller gets a 500, and the service and the file still agree. In the other order, a caller could be told 500 for a loan that the service goes on believing in until it is restarted.

## The service

<!-- snippet: desk.sw#service -->
```stitchwort
--| Refuses a request that changes something and doesn't carry the key.
def Settings.guard (settings: Settings) (request: Request): {Throw ApiError} () := match request.method with
  | Get => ()
  | Head => ()
  | _ =>
    if (request.headers.get "x-desk-key").any (given => settings.key.same (Secret.of given)) then ()
    else Http.refuse Status.forbidden "no_key" "this needs the desk's key in x-desk-key"

def Paths.tool: Path Nat := Path.from "tools" |> .hole (Hole.nat "id")

def respond (settings: Settings) (request: Request): {Throw ApiError, Fail, State Desk, Files} Response :=
  settings.guard request
  Http.Routes.respond
    [
      Route.on Post (Path.from "tools" |> .body NewTool) (new =>
        let tools := (State.get ()).tools ++ [Tool.new new.name new.count.toNat]
        ({ tools }: Desk).save settings
        Http.created (Paths.tool.link tools.length)),
      Route.on Get Paths.tool (id =>
        let Some tool := (State.get ()).tool id
          else Http.refuse Status.notFound "no_such_tool" "no tool has that number"
        Http.ok tool),
      Route.on Post (Paths.tool |> .at "loans") (id =>
        match (State.get ()).lend id with
          | Err NoSuchTool => Http.refuse Status.notFound "no_such_tool" "no tool has that number"
          | Err NoneLeft => Http.refuse Status.conflict "none_left" "every one of those is out"
          | Ok desk =>
            desk.save settings
            Http.created (desk.tool id))
    ]
    request
```

`respond` is a function from a request to a response, as chapter 12's logging service was, with two more abilities on its arrow: `State Desk` for what it knows and `Files` for saving it. A handler reads the desk with `State.get ()`, asks the rules what follows, and saves the result or refuses. A refusal leaves before `save`, so a refused request changes nothing.

`Settings.guard` runs before the routes. A request that isn't a `GET` or a `HEAD` must carry the key in the header `x-desk-key`. Without it the answer is a 403, whatever the address. It isn't a 401, because a 401 must name a way to sign in that HTTP knows, in the header `www-authenticate`, and a header of the desk's own is none; [chapter 14](14-a-service-with-a-database.md) signs callers in with a token and answers 401. `request.headers.get` finds a header whatever case its name was sent in. `settings.key.same` compares the key ([chapter 6](06-namespaces-and-library.md#a-type-that-is-never-shown)): `==` stops at the first character that differs, so the time it takes says something about how much of a guess was right.

## `main`, and why its order matters

<!-- snippet: desk.sw#main -->
```stitchwort
def main(): {IO, Fail, Partial} () := Env.real (() =>
  Files.onDisk (() =>
    let settings := Settings.read ()
    let desk := Desk.load settings.file
    State.eval desk (() => Http.serveWith (port := settings.port) (respond settings))))
```

Read it from the outside in. `Env.real` and `Files.onDisk` give the program its real environment and disk. What is inside them may perform `Env` and `Files`, and `main`'s own row is left with `IO`, `Fail` and `Partial`. The settings are read and the desk is loaded before anything listens. A failure in either ends the program at once, with the reason and status 1.

`State.eval desk` goes round the server, not inside `respond`. The state lasts as long as the computation that `State.eval` is round. Round `Http.serveWith`, that is every request until the service stops, so what one request saves the next one reads. Handled inside `respond`, each request would start again from the desk that was loaded, and the service would remember nothing while still writing its file.

## Tests: a pretend disk, and a restart

<!-- snippet: desk.sw#served -->
```stitchwort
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
```

`served` is `main` with pretend handlers: `Files.simulate` for the disk, `Env.fixed` for the environment, and a list of requests in place of the network, each answered by `Http.answer` as in chapter 12. The order matters here too. `Files.simulate` is outermost, so the disk comes back even when the service fails to start. That is how the test of a damaged file can say it was left as it was. `State.eval` is round the whole list, as it is round the server, so the second request sees what the first saved.

`Http.Test.request` builds a request for any method and body, and `keyed` adds the header. A restart is two calls of `served`, the second on the disk the first left:

<!-- snippet: desk.sw#restart -->
```stitchwort
test "a restart finds what was saved" :=
  let before := served Disk.empty [addSaw, borrowSaw]
  (served before.fst [Http.Test.get "/tools/1"]).snd.map (.map .body.toText)
    == Ok [Some "{\"name\":\"saw\",\"owned\":1,\"lent\":1}"]

test "a damaged file stops the service, and is left as it was" :=
  let damaged := Disk.fromList [("desk.json".toPath, "{\"tools\":[{\"name\":\"saw\",\"owned\":1,\"lent\":2}]}")]
  served damaged [addSaw]
    == (damaged, Err "desk.json doesn't hold a desk (tools[0]: `Tool` needs lent ≤ owned); it is left as it is")
```

The file has two more tests, of the statuses and of a request without the key.

The restart test saves one desk. A theorem says it of every desk:

<!-- snippet: desk.sw#read-back -->
```stitchwort
--| What the service saves, it can load: every desk's file reads as that desk.
theorem Desk.fileReadBack ∀ (desk: Desk): Json.decodeText (Json.encodeText desk) = Ok desk :=
  Desk.faithful.textReadBack desk byComputing byComputing byComputing
```

`Desk.faithful`, just above it in the file, is about a dozen lines: a tool is read back from its JSON (reading checks `lent ≤ owned` again, and it still holds), so a list of tools is, so a desk is. `Json.Faithful.textReadBack` then does the text, and asks three things of the *type*, each `byComputing`: that it holds no map, that no object is written with a key twice, and that nothing nests deeper than the reader takes. A type that holds a map proves `Json.FaithfulAsText` instead, which adds that a map's keys are written as different texts. A type that holds itself fails the third, and has `Json.FaithfulAsText.textReadBackShallow`, with a condition on the value.

## A fact about every request

The test of a request without the key tries one request. Chapter 12 proved a fact about every answer of a service whose routes perform nothing; this service's answer depends on what it knows, and may change the disk. So its fact is stated round the same pretend handlers `served` uses, for any desk and any disk:

<!-- snippet: desk.sw#looking -->
```stitchwort
--| Looking writes nothing: whatever `GET` is asked of the service, at any
--| address and whatever it knows, the disk is afterwards as it was. Proof
--| idea: `Http.Routes.everyRespond` over the routes inside `respond`, the
--| property being what `respond` does with the routes' answer (`service` is
--| its body with `answer ()` where the routes were); the two `Post` routes
--| don't take a `GET`, and the other only reads.
theorem lookingWritesNothing ∀ (settings: Settings) (request: Request) (desk: Desk) (disk: Disk)
    (looking: request.method = Get):
    (Files.simulate disk (() => State.run desk (() => Http.answer (respond settings) request))).fst = disk :=
  Http.Routes.everyRespond _ request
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
```

The statement runs one request, `Http.answer (respond settings) request`, from a service that knows `desk`, on `disk`, and says the disk afterwards (`.fst` of what `Files.simulate` gives) is `disk`. Nothing is said of the address: it holds of `GET /tools/1`, of a tool that isn't there, and of an address the service doesn't have.

`Http.Routes.everyRespond` is the law under chapter 12's `everyAnswer`. It is about what the routes do with a request, before `Http.answer` has made a response of a refusal, so its property is about `answer`, a thunk that still performs the routes' abilities. The property says what the service does with that answer. `service` is `respond`'s body again, with `answer ()` where the routes were, and the line after it is the theorem's statement with `service` in the place of `respond`. The type on the `let` has to be written: it is `respond`'s, and it is how the compiler knows that the routes' answer is used here as `respond` uses it. The `_` is the list of routes: the service is unchanged, its routes still inside `respond`, and the compiler finds them there.

Then the proofs, as in chapter 12: the 404, the 405, and one for each route. Every one starts from `looking`. Rewriting with it tells the guard that the request is a `GET`, so the guard passes, and what is left computes. The two `Post` routes don't take a `GET`, which is `Http.Route.skips`. The one `Get` route reads the desk and either finds the tool or refuses, and `cases` tries both. Add a route that writes the file on a `GET`, and this theorem stops compiling.

The law is `Http.Routes.everyRespond`. [examples/counting-rule.sw](examples/counting-rule.sw) is a service `respond` in `{Throw ApiError, Fail, State Nat}` whose `POST /count/3` adds to a count, and the rule that no request lowers it:

<!-- snippet: counting-rule.sw#rule -->
```
theorem bumpGrows ∀ (request: Request) (count by: Nat):
    count ≤ (State.run count (() => Http.answer (_ => bumpAnswer by) request)).fst :=
  match by == 0 with
    | True => arithmetic
    | False => arithmetic

theorem respondGrows ∀ (request: Request) (count: Nat):
    count ≤ (State.run count (() => Http.answer respond request)).fst :=
  Http.Routes.everyRespond _ request
    (answer => count ≤ (State.run count (() => Http.answer (_ => answer ()) request)).fst)
    cases
    (allowed => cases)
    (
      Http.Route.onKeeps _ _ _ _ _ (by => bumpGrows request count by) (error bad => cases),
      Http.Route.fixedKeeps _ _ _ _ _ cases,
      ()
    )
```

The property is the theorem's statement with `(_ => answer ())` where it has `respond`. `answer ()` stands where `State.run` runs it, so the compiler reads there that the routes perform `State`, and `_` finds them inside `respond`. Where the service does more than answer with its routes, as a guard before them, a `let` can hold its body, with the service's own type written on it: a `let` stands in no such place, so its type is what says which abilities the routes perform. Without the type, the property is read as one about routes that perform nothing, and those can't be the routes of `respond`.

Each route's proof is a fact about its handler: the first is the lemma `bumpGrows`, proved apart, about `bumpAnswer` answered as the service answers it. Its statement is the route's goal exactly, because the handler's row and the routes' row are the same list. A row keeps its abilities in an order: abilities that can only stop a computation (`Fail`, `Throw`, `Abort`, and any ability every one of whose operations returns `Empty`) come first, then the others, the library's before yours and by name, and a row with a tail (`{Throw ApiError, Fail | e}`, the routes' row) keeps the abilities it names before the tail. So `{Throw ApiError, Fail, State Nat}` is `Fail`, `Throw`, `State`, whichever way it is reached, and goals and messages print it in that order. Where two rows do hold the same abilities in different orders (a service that performs `Abort` too, say, which sorts before `Fail`), a computation is moved from one to the other; a lemma then may not fit, and the mismatch shows the moves as `(bumpAnswer by as {…})`. For a larger service, see [library-loans](../reviews/library-loans/src/Village/Rules.sw).

## Running it

```sh
$ DESK_KEY=sesame DESK_FILE=desk.json DESK_PORT=8080 stitchwort run desk.sw
listening on 127.0.0.1:8080
```

In another terminal:

```sh
$ curl localhost:8080/tools -H 'x-desk-key: sesame' -d '{"name":"saw","count":1}'
"/tools/1"
$ curl -X POST localhost:8080/tools/1/loans -H 'x-desk-key: sesame'
{"name":"saw","owned":1,"lent":1}
$ curl -X POST localhost:8080/tools/1/loans -H 'x-desk-key: sesame'
{"code":"none_left","message":"every one of those is out"}
$ curl -X POST localhost:8080/tools/1/loans
{"code":"no_key","message":"this needs the desk's key in x-desk-key"}
$ cat desk.json
{"tools":[{"name":"saw","owned":1,"lent":1}]}
```

Stop the service (Ctrl-C; it prints `stopped`) and start it again with the same command: `curl localhost:8080/tools/1` still answers `"lent":1`. Change that to `"lent":2` in the file, and the service won't start: it prints ``error: desk.json doesn't hold a desk (tools[0]: `Tool` needs lent ≤ owned); it is left as it is`` and ends with status 1.

## What isn't there

- One request at a time, as in chapter 12. That is also why a handler can read the desk, decide and save without anything coming between: no other request runs meanwhile.
- The whole file is written on every change, so each change costs a write of everything the desk knows.
- One key for everyone: the service doesn't know who is asking. [Chapter 14](14-a-service-with-a-database.md#signing-in) gives each person a token of their own.
- A tool can't be given back, and a loan has no due date. The desk counts what is out and nothing more.
- The theorem about lending is about `Desk.lend` alone. That the handlers call it, and save what it gives, is what the tests check. `lookingWritesNothing` is about every request, but only says that a `GET` leaves the file alone.
