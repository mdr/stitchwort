# The door to the host: one operation under `IO`

**Status:** a design paper for Matt's decisions (SW-7605, D4165, 23 December
2026, Fable), rewritten the same day after his answers. Nothing is built. It
is groundwork for [microservices.md](microservices.md), judged by what
[microservices/layered.sw](microservices/layered.sw)'s `main` and tests would
look like.

**Read with [first-service.md](first-service.md)** (SW-7711, 23 Dec 2026),
which set the service papers side by side. Where they differed, the first
version takes one spelling; these are the orchestrator's choices for the first
version, easy to change, and not decisions of Matt's. Whether logging and
sign-in belong to the framework is undecided (D4181). §5.1's `Net` takes
http.md §10's form: `receive` with a time limit (`(Socket, Duration) → {Net}
Result Net.Received Text`), `send` of a list of pieces, and `close`; without a
limit one silent client holds a one-at-a-time server for ever. §5.2's
`Service.run`, with its fixed row `{Clock, Log, Sql, Http.Client, Fail}` and
its database connection before listening, is one possible later wrapper, not
the first runner: the first is `Http.serve (port := …) routes`, whose handlers
have the open row `{Throw ApiError, Fail | e}`, so an application handles
`Clock` or its own abilities itself, round one request or round the server.
Where a listen or connect fails, keep the system's reason in the message
(running-a-service.md, finding 5). §5.1's `Sql` gives way to postgres.md §5's.

**Decided, and what each fixes here** (Matt, 23 Dec 2026):

- **D4166**: "`main` should be `IO` only (and/or `Fail/Partial` etc), but not
  these arbitrary effects. These framework effects would be provided by a
  framework runner and translated into IO as needed." So `Clock`, `Sql` and
  a server are ordinary abilities with ordinary handlers, real and fake, and
  the door to the host is underneath `IO`.
- **D4168**: "not yet ... for now we'll not support user native
  integrations." So everything behind the door is ours, shipped with the
  compiler. §7 says what keeps users' own native code possible later.
- That `main`'s type no longer names a database: "that's fine". In the
  playground, an operation it can't perform stops the run with a clear
  message. Nothing is worked out in advance.

Labels: **[run]** I ran it today with the release compiler; **[read]** from
this repository's code or docs, with file and line; **[web]** looked up on 23
December 2026 on the page linked, **[web, summary]** where only a search
summary was seen; **[guess]** an estimate with nothing measured behind it.
Sizes are agent time, in lane-hours.

## 0. The page that stands alone

**The problem.** Everything a program does to the outside world is wired into
the compiler by hand. `IO` has ten operations and `Files` four; one of them,
`randomSeed`, is named in 23 files under `crates/`. A service needs a clock,
environment variables, network connections and password hashing, and each
would be wired the same way.

**What you'd write.** Someone using a clock writes an ordinary ability and
hands a test an ordinary handler:

```
def stamp (line: Text): {Clock} Text := "${(Clock.now ()).value} ${line}"

test "stamped" := Clock.fixed (Instant 7) (() => stamp "hello") == "7 hello"
```

Someone running a service writes a `main` whose type says `IO` and no more,
and a framework's runner puts the real handlers on:

```
def main(): {IO, Fail, Partial} () :=
  let config := Service.fromEnvironment ()
  Service.run config (request =>
    Parcels.inSql (() => Courier.overHttp config.courier (() => serve tokens request)))
```

Nothing in either is new syntax. Only std's authors see the door:

```
def Clock.real (prog: () → {Clock | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | Clock.now _, resume => resume (Instant (IO.host ("clock.now", Absent)).asNat)   -- NEW: IO.host
```

**The recommendation.** With only our own bindings to carry, the design
shrinks to one thing:

1. *`IO` gains one operation,* `IO.host: (Text, Wire) → {IO} Wire`: the name
   of a host operation and its argument as plain data (numbers, text, bytes,
   lists, handles), answered with plain data. It is wired through the
   runners once. After that a new host operation is a Rust function in a
   table keyed by name, plus an ordinary Stitchwort wrapper in std beside the
   library that uses it. No declaration form, no new syntax, nothing for
   either formatter, and `IO.simulate` gains one clause for good.
2. *The wrapper is where an answer is checked.* It is a `match` on plain
   data, written in Stitchwort and total, so a wrong answer becomes an
   error value or a default, and a value with a proof in it (a validated
   weight) is rebuilt by checking. The checker never runs an operation, and
   no host operation can claim to be pure, so none can make a proof wrong.
3. *Network connections are the basic operation,* not SQLite (§5.4): Matt
   expects a service's database to be across a network, and with no user
   native code, sockets are how anyone adds a database or a client we didn't
   ship: by writing its protocol in Stitchwort.
4. *`Files` goes the same way* (Matt's tentative thought; question 1 in §6):
   an ordinary ability with a real handler in std, `Files.onDisk`, out of
   `main`'s row. Then there is one pattern, and `{IO}` means "the outside
   world, all of it", which is what D3596 wanted the name to mean.

This works today in miniature:
[host-abilities/sidecar.sw](host-abilities/sidecar.sw) is `layered.sw` with
its tests untouched and a `main` in `{IO, Partial}`, over a one-operation
ability of exactly this shape (a name and text out, text back), with real
SQLite and a clock on the other side of a pipe **[run]**.

**The cost.** About 30 to 45 lane-hours to a `curl` against the layered
service with its data in Postgres **[guess]**; the first stage (`IO.host`,
the clock and the environment) is 5 to 8. Names are strings, so a misspelt
one is found when it runs, by std's own tests. Every host operation pays for
building a small value each way and one handler above it, which is noise
beside a system call.

## 1. What people would write

**Using an ability:** nothing new. [host-abilities/clock.sw](host-abilities/clock.sw)
checks today **[run]**: the ability, two fakes (`Clock.fixed`,
`Clock.ticking`), `stamp` and `timed`, two tests, two theorems about the
fakes.

**Writing a framework ability** (std, or a framework's author): the ability,
a real handler into `IO`, fakes. All ordinary code. A real handler either
builds on other abilities' real handlers (`Sql.postgres` on `Net`) or, in
std only by convention, calls `IO.host`. No rule requires a fake: it is just
another handler.

**Running:** `main`'s row stays `{IO}` with any of `Fail` and `Partial` (and
`Files`, until question 1): `MainRow::ALL`, `crates/rt/src/ir.rs:84-95`;
anything else is `E-MAIN-TYPE`, whose note already says "other abilities
must be handled inside `main`" **[run]**. An application's own abilities
(`Parcels`, `Courier`) are handled by the application into the framework's,
inside the function it gives the runner (§5.2).

## 2. What we have

**Declared like any ability, known by name.** `ability IO where …` is
`crates/elab/src/std/core/IO.sw:24-34`; `Files` is
`std/Files/Files.sw:168-172`. Nothing in the source marks them. They are
performed by the host because `crates/core/src/registry.rs:608-621` lists
`Io` and a `Ctor(Builtin::Io)` per operation, and `:631-649` does the same
for `Files` and its reply types **[read]**. The registry matches names while
the prelude loads (`registry.rs:903-921`); lowering turns each into a
constructor index in `Shapes` (`crates/rt/src/lower.rs:306-394`,
`ir.rs:170-251`) **[read]**.

**Performed in three hand-written dispatches.**

| Runner | Where | Shape |
|---|---|---|
| Reference | `Session::perform`, `crates/driver/src/run.rs:755-885`; `perform_files` `:890-973` | a `match` over the kernel's values |
| Machine (also `run --native`, built executables, the playground) | `Runner::perform`, `crates/rt/src/run.rs:1173-1269`; `perform_files` `:1290-1356` | an `if` chain on constructor tags |
| JavaScript | `const perform`, a `switch` in the `RUNNER` string, `crates/js/src/run.rs:681-769` | JavaScript source in a Rust string |

The first two share the system calls (`crates/rt/src/host.rs`, `files.rs`).
**Native code performs nothing itself**: built executables run the same
`Runner`, generic over an `Executor` (`rt/src/run.rs:185`,
`native_abi.rs:1506`), and compiled code hands each operation back to it
**[read]**. `partial.md:780-785`: a step "describes host requests; it never
performs them" **[read]**. So an operation is already a message to the
runner; `IO.host` only makes one of them general.

**The other runners.** `build --js` exports pure functions only
(`crates/js/src/exports.rs:148-152`); `run --js` performs operations and
refuses a `Files` main with `E-JS-FILES` (`driver/src/driver.rs:2031-2039`).
The playground is the machine compiled to WebAssembly
(`crates/web/src/lib.rs:699-745`), with entropy swapped in through a hook
(`rt/src/host.rs:308-313`); `Files` operations there answer "not supported on
this platform" (`docs/reviews/SW-3338-files.md:140-149`) **[read]**.
`IO.simulate` and `Files.simulate` are ordinary handlers in std
(`IO.sw:75-92`, `Files.sw:287`).

**What adding one operation touches.** `randomSeed` is in 23 files under
`crates/` and one browser test: the registry, lowering, the IR's shapes, the
wire encoding, both runners, the JavaScript runner, the playground,
`IO.simulate`, `Terminal`'s handler, four unit-test stubs and nine test files
**[read]**. SW-3258 (consider a shared table) is on the board.

**Natives are a different thing.** A runtime native replaces a definition
*written in Stitchwort* when its content hash equals the one the Rust was
written for (`crates/rt/src/natives.rs:208-235`; 60 of them, and 31 kernel
pins in `crates/core/src/pins.rs:84`) **[read]**. A native is trusted *to
agree with a definition*; a host operation has no definition to agree with.
Nothing here changes natives.

**Values.** The machine's `Value` (`rt/src/value.rs:34-60`) has `Nat(u64)` or
`BigNat`, `Int`, `Float`, `Text`, `Array`, `Fun`, constructors as `Tag` or
`Data`, counted with `Rc`; there is no bytes variant (`readBytes` builds a
list of `Nat`, `rt/src/run.rs:1240-1245`), and the reference runner has its
own value type **[read]**. So each operation's reply is built twice by hand
today.

**Speed at the root.** "An operation is a trip to the runner": printing
every step costs 7,583 instructions a step, of which crossing one
translating handler is 3,333 (`docs/reviews/SW-7583-io-code.md:41,87-94`).
Its fix performs `IO` in place when no handler is pending (`:141-155`)
**[read]**.

**Earlier positions.** D3595: `Files` its own ability, "one per part of the
outside world"; D3596: `IO` becomes the name for the set of them
(`docs/worklog/2026-11-14.md:63`; `ability-granularity.md:710-721`; the set
names are SW-3267 and SW-3268) **[read]**. `ability-granularity.md:350-355`:
"Stitchwort has no foreign functions: the runner performs a fixed table of
operations". D1289: system `cc` and a prebuilt library. `build --native`
links `libstitchwort_standalone.a` with `-dead_strip` or `--gc-sections`
(`crates/cli/src/build.rs:56-78,631-656`); the sample is 2,265,384 bytes
with `--optimize` **[run]**.

## 3. What others do, and the options

| Language | Mechanism | Regret or cost |
|---|---|---|
| Unison | For years no user FFI: `IO` builtins fixed in the runtime, and Cloud's `Remote`, `Storage`, `Http` handled by its runner ([docs](https://www.unison.cloud/docs/core-concepts/)). 1.0 lists "dynamic FFI to DLLs", 2.0 adds C callbacks ([1.0](https://github.com/unisonweb/unison/releases/tag/release/1.0.0), [2.0](https://github.com/unisonweb/unison/releases/tag/release/2.0.0)) **[web]** | The closest to where D4166 and D4168 put us; they added the C door years later |
| Roc | The *platform*'s host owns `main` and implements every effect **[web, summary: [platforms](https://roc-lang.org/platforms)]** | Generated glue with wrong struct sizes ([#13716](https://github.com/roc-lang/roc/issues/13716), **[web, summary]**); poor link errors for platform authors ([#12067](https://github.com/roc-lang/roc/issues/12067)) **[web]** |
| Koka, Effekt | `extern` with a body per target, the effect written by hand ([console.kk](https://raw.githubusercontent.com/koka-lang/koka/dev/lib/std/core/console.kk), [FFI tour](https://effekt-lang.org/tour/ffi)) **[web]** | Effekt: "doesn't know anything about externs"; a wrong pure mark is unchecked |
| Gleam | `@external(erlang, "mod", "fn")` ([externals](https://gleam.run/documentation/externals/)) **[web]** | "cannot verify that the function implemented in the other language returns the specified types" |
| Lean 4 | `@[extern "c_name"]`, `@[implemented_by]` | The FFI "should be considered unstable" ([reference](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Foreign-Function-Interface/)); `native_decide` trusts every `@[extern]` and "can create invalid proofs" ([validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)) **[web]** |
| OCaml | `external f: t = "stub"`; C stubs follow GC rooting rules ([manual](https://ocaml.org/manual/5.3/intfc.html)) **[web]** | Rooting rules are a known bug source **[web, summary]**; "it is not possible for an effect to cross a call to `caml_callback`" ([effects](https://ocaml.org/manual/5.3/effects.html)) **[web]** |
| WASI, component model | Worlds list imports and exports; values copied between memories; resources are handles with destructors ([WIT](https://component-model.bytecodealliance.org/design/wit.html), [explainer](https://github.com/WebAssembly/component-model/blob/main/design/mvp/Explainer.md)) **[web]** | 0.2's async didn't compose; 0.3 announced June 2026 ([article](https://bytecodealliance.org/articles/WASI-0.3)) **[web]** |
| Erlang | Ports: another OS process on standard input and output. NIFs: C in the VM | "A native function that crashes will crash the whole VM" ([erl_nif](https://www.erlang.org/doc/apps/erts/erl_nif.html), [ports](https://www.erlang.org/doc/system/ports.html)) **[web]** |

Two lessons matter for what is left of the design: foreign code that can
claim purity is what breaks proofs (Lean), and handing foreign code the
runtime's own value layout is what binding authors regret (OCaml, Lean, Roc).
Neither can happen here while the bindings are ours and under `IO`.

**Is a declaration in Stitchwort needed at all?** Three forms were weighed,
for bindings only we write:

| | What a new operation costs | Against |
|---|---|---|
| (i) More operations in `ability IO`, with a table making that cheap | A line in `IO.sw`, a row, a clause in `IO.simulate` and in every other handler of `IO` (`Terminal.sw:322` is one) | `IO` grows to thirty-odd operations in the core that every program loads, with each one's reply types as registry built-ins; every handler of `IO` changes with each |
| (ii) `host def f: A → {IO, Fail} B`, a typed declaration with its body in the table | A declaration and a row | New syntax, in the parser and both formatters; the compiler must write an encoder and decoder per type; `Fail` forced into every row. It earns that only when someone other than us writes bindings |
| **(iii) One operation, `IO.host`, taking a name and plain data** | A Rust function under a name, and a wrapper function in std | Names are strings; wrappers code and decode by hand. Both are costs to std's authors only |

**Recommended: (iii).** It is the smallest thing that removes the 23 files,
it leaves `IO` and `IO.simulate` fixed for good, and (ii) can be added on top
later as a typed way to write the same call (§7). The table that (i) wanted
still exists, inside the runtime, keyed by name. Today's ten `IO` operations
stay as they are: `IO.simulate` gives them meanings that tests rely on, and
moving their dispatches into a shared table (SW-3258) is a tidy-up that this
design no longer depends on.

**What is kept from the earlier drafts, and why it still earns its place:**

| Kept | Why |
|---|---|
| The boundary as a message of plain data | It is what makes the operation *one* operation; it is also what lets a waiting request be parked later (§4.4) |
| Checked answers | Now free: the wrapper's `match` is the check |
| Handles | A socket has to be something; a counted handle released on its last reference is the simplest sound thing (§4.3) |
| One table | Keyed by name, one Rust body serving both runners |
| **Dropped** | `host ability`, `host def`, `@[fake]`, `hosts:` in `stitchwort.yaml`, a public provider crate and C header, process and JavaScript providers for projects, licences of users' code, `audit` listing foreign code, working out in advance what a program needs, copying for isolation's sake (our own Rust may share a text's buffer) |

## 4. The operation underneath

### 4.1 `IO.host` and `Wire`

```
--| Plain data: what crosses to the host and back.                 -- NEW, all of it, in std's core
type Host.Wire =
  | Absent                              -- no argument; no answer
  | Number (value: Int)
  | Words (text: Text)
  | Bytes (bytes: Bytes)                -- needs the bytes type (microservices.md, layer 2); `List Nat` until then
  | Items (items: List Host.Wire)       -- a record's fields, a list, a tagged choice as [Number tag, …]
  | Handle (handle: Host.Handle)        -- a socket, a listener (§4.3)

ability IO where
  …
  host: (Text, Host.Wire) → {IO} Host.Wire
```

- *In the runners:* one more constructor, wired once through the same places
  as `randomSeed`. Each runner converts its own value for a `Wire` to and
  from one Rust `Wire` enum, then looks the name up in
  `crates/rt/src/host/table.rs`: `fn(&mut HostState, Wire) -> Wire`, with a
  JavaScript body beside it where there is one.
- *A name the runner doesn't have* (a socket in the playground) stops the run
  with a clear message: "this runner can't perform `net.connect`".
- *`IO.simulate`* gains one clause, answering `Absent`, and never changes
  again. Wrappers turn `Absent` into their failure or a zero, as
  `randomSeed` gives 0 under `IO.simulate` today.
- *Does a host operation need simulating in a test?* No. Tests use fakes one
  level up (`Clock.fixed`, `Sql.inMemory`), and tests are pure, so a real
  handler can't run in one. If scripted answers are ever wanted,
  `IO.simulateWith` can take a function from call to answer.
- *Names* are `"clock.now"`, `"net.connect"`: a dotted namespace, so that a
  later source of operations (§7) can't collide with ours. std has one test
  per wrapper that runs it once, which is where a misspelt name is caught.

### 4.2 Trust

"Checking never runs effects" is principle 2 (`DESIGN.md:966` **[read]**),
and `IO.host` is an ordinary operation with ordinary types, so the kernel
learns nothing about any answer and nothing false can follow. The remaining
hazards are settled by where the code lives:

| Hazard | What happens |
|---|---|
| An answer of the wrong shape | The wrapper's `match` has a last arm; it returns its error or default |
| An answer that should carry a proof (`Weight`, with its `ok` field) | `Wire` can't hold one. The handler makes it by checking, as `Parcel.fromRow` does in the sample: a row whose weight fails `Weight.parse` is no parcel **[run]** |
| A claim to be pure | Can't be written: the only door is an `IO` operation. A fast pure function (SHA-256) is written in Stitchwort and may get a compiler native, pinned by hash, as now |
| The host's own Rust is wrong | Trusted, as the ten operations are today; file operations have a conformance test of real against simulated (`file-io-and-text.md:372-381`) and sockets should get the same against a loopback server |

### 4.3 Handles

A socket is a `Host.Handle`: a small counted value holding a number; the
runtime keeps the real thing in a table. When the last reference goes, the
runtime closes it. Counting is exact and there are no cycles, so release is
prompt, and a handler abandoned because an outer one threw still releases
what it held, with no `finally` in the language. Libraries wrap it: `type
Socket = new Host.Handle`. Use after an explicit close is an error answer (a
stale generation in the number). A handler that resumes twice around a host
operation performs it twice, which is a meaning, not a crash; nothing is
released twice. Handles don't cross between workers.

### 4.4 Waiting, and what concurrency will need

The first version performs `IO.host` by calling the Rust function and
waiting, as `readLine` does. What keeps concurrency open is the shape it
already has: the argument is owned plain data and nothing of ours is
borrowed, so a call can be *a numbered request answered later*, on another
thread or from an event loop; handles are numbers, not pointers; host state
belongs to one runtime instance, so shared-nothing workers are N instances.
The table marks operations that never wait (`clock.now`), and only those
could be performed in place (SW-7583).

**The host calling us.** `respond` looks like the mechanism turned round. It
isn't yet: in the sample **[run]** the program asks. One operation waits for
a request, one answers it, and the loop is a `Partial` function in
Stitchwort with the handlers put on inside, once per request. That loop is
D4166's framework runner. Workers need nothing more: N copies of the program
each ask on the same port. Parking needs the host to start `respond` while
others wait, so the loop becomes one host operation taking the function,
applied by the runtime; that function is plain `{IO}` code with every
handler already inside it, so D4166 has removed what was hard about it.

### 4.5 Fakes and laws

Fakes are handlers, and laws are theorems about them, in today's language
**[run, clock.sw]**:

```
theorem Clock.fixedTwice ∀ (at: Instant): Clock.fixed at Clock.twice = (at, at) := byComputing

theorem Clock.tickingNeverGoesBack ∀ (start step: Nat):
    (Clock.ticking start step Clock.twice).fst.value ≤ (Clock.ticking start step Clock.twice).snd.value :=
  arithmetic
```

The real clock is assumed to keep the law. `Clock.real` is a term, so the
statement can be written about it; it can't be proved, because `IO.host`'s
answer is unknown, and that is right: the assumption can't leak into a
proof. I found no language whose effect declarations carry laws **[web]**;
don't build syntax for it.

### 4.6 Speed and size

Over a pipe, the sample costs 17 µs a call and 100 µs for a request of six,
20,000 requests in 2.0 s on a busy machine **[run]**; that is the upper
bound, with a process switch in it. In process, `IO.host` costs what any
operation costs (a trip to the runner), plus a small `Wire` built each way
and a name looked up **[guess: under a microsecond]**, plus the one
translating handler D4166 puts above it, 3,333 instructions by SW-7583's
measure **[read]**. With a handler always pending, SW-7583's in-place `IO`
wouldn't apply inside a runner as that review describes it. All of it is
small beside a system call, and the handler cost is the general one the
open-row work is for.

Size: the table's functions are in `libstitchwort_standalone.a` and each is
reached only through the table, so dead-stripping can't drop them. Sockets,
a clock and the environment are the Rust standard library's and add little
**[guess]**. Anything heavy (TLS, SQLite, an HTTP stack) should be its own
archive, linked when the program's code contains its operations' names;
that is a string search over literals, and it can wait until the first
heavy one.

## 5. Recommendation

### 5.1 The operations, as std would write them

**A clock:**

```
type Instant = new Nat                                        -- milliseconds since 1970

ability Clock where
  now: () → {Clock} Instant

def Clock.real (prog: () → {Clock | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | Clock.now _, resume => resume (Instant (IO.host ("clock.now", Absent)).asNat)   -- asNat: 0 unless a Number

def Clock.fixed (at: Instant) (prog: () → {Clock | e} a): {e} a := …                  -- as clock.sw [run]
```

```rust
// crates/rt/src/host/table.rs: the one place a host operation is written
op!("clock.now", never_waits, native: |_, _| Wire::number(unix_millis()), js: "() => BigInt(Date.now())"),
```

**Network connections**, the basic operation (§5.4):

```
type Socket = new Host.Handle
type Listener = new Host.Handle

ability Net where
  connect: (Text, Nat) → {Net} Result Socket Text             -- a host and a port
  send: (Socket, Bytes) → {Net} Result () Text
  receive: Socket → {Net} Result (Option Bytes) Text          -- waits; None when the other end has closed
  listen: Nat → {Net} Result Listener Text                    -- a port on localhost
  accept: Listener → {Net} Result Socket Text                 -- waits

def Net.real (prog: () → {Net | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | Net.connect address, resume => resume (match IO.host ("net.connect", Items [Words address.fst, Number address.snd]) with
      | Handle socket => Ok (Socket socket)
      | Words why => Err why
      | _ => Err "no network here")
    | …
```

A fake `Net` is a handler holding scripted conversations; a test of a
Postgres client plays the server's bytes back to it.

**A database**, written in Stitchwort over `Net`:

```
ability Sql where
  query: (Text, List SqlValue) → {Sql} Result (List (List SqlValue)) SqlError

--| Speaks the Postgres protocol on one connection.
def Sql.postgres (db: Socket) (prog: () → {Sql | e} a): {Net | e} a := …
```

### 5.2 The framework runner (D4166)

A framework decides what a request handler may touch, as an ability row, and
its runner translates that row into `IO`:

```
def Service.run (config: Service.Config)
    (respond: Request → {Clock, Log, Sql, Http.Client, Fail} Response): {IO, Fail, Partial} () :=
  Net.real (() =>
    let db := (Net.connect (config.databaseHost, config.databasePort)).orFail "can't reach the database"
    let listener := (Net.listen config.port).orFail "can't listen on ${config.port}"
    Service.loop db listener respond)

def Service.loop (db: Socket) (listener: Listener)
    (respond: Request → {Clock, Log, Sql, Http.Client, Fail} Response): {Net, IO, Fail, Partial} () :=
  let Ok connection := Net.accept listener else _ => ()
  let request := Http.read connection                                       -- HTTP/1.1, in Stitchwort over `Parse`
  let response := Fail.recover Response.serverError (() =>                  -- one request's failure ends that request
    Clock.real (() => Log.asJsonLines (() => Sql.postgres db (() => Http.Client.overNet (() =>
      respond request)))))
  Http.write connection response
  Service.loop db listener respond
```

**`layered.sw`'s `main`**, with its service, controller, fakes and tests as
they are. An application adds an ability of its own by handling it into the
framework's, inside the function it hands over; the runner never hears of
`Parcels` or `Courier`:

```
def Parcels.inSql (prog: () → {Parcels | e} a): {Sql, Fail | e} a := …       -- each operation becomes a query
def Courier.overHttp (base: Text) (prog: () → {Courier | e} a): {Http.Client | e} a := …

def main(): {IO, Fail, Partial} () :=
  let config := Service.fromEnvironment ()
  Service.run config (request =>
    Parcels.inSql (() => Courier.overHttp config.courier (() => serve tokens request)))
```

`sidecar.sw` has this shape today **[run]**, with a pipe where the host is:

| End state | In `sidecar.sw` |
|---|---|
| `IO.host: (Text, Wire) → {IO} Wire` | `Host.call: (Text, List Text) → {Host} Text`, handled by `Host.overPipes` into `IO.print` and `IO.readLine` |
| Real handlers into it: `Clock.real`, `Sql.postgres`, `Http.Client.overNet` | `logOverHost` (which asks the host's clock), `parcelsInSqlite`, `courierOverHost` |
| The application's handlers composed | `real` |
| `Service.loop` | `serveAll`: ask for a request, put the handlers on, answer, go round; `{IO, Partial}` |
| `main: {IO, Fail, Partial}` | `main: {IO, Partial}` |
| The tests | `layered.sw`'s two, unchanged and passing, on fakes |

A framework open to other backends takes the handler as an argument:
`Service.run config (database := Sql.postgres db) …`.

### 5.3 `Files`, D3595 and D3596

**What is consistent.** D3595's substance is that code whose row says
`{Files}` touches files and nothing else, with one ability per part of the
outside world. D4166 keeps both: `{Clock}`, `{Net}`, `{Sql}` and `{Files}`
are narrow rows; what narrows them is a handler. D3596 wanted `IO` to *mean*
the whole outside world; with every host operation under it, it does.

**What isn't.** (1) D3595 as built puts `Files` in `main`'s row, performed by
the runner, and `file-io-and-text.md:276-280` says the next host abilities
follow that pattern; D4166 says they don't. (2) D3596's mechanism, names for
sets of abilities (SW-3267, SW-3268), has nothing left to do for `main` if
`IO` is one ability with everything under it. (3)
`ability-granularity.md:350-355` argued for no raw `IO` layer underneath;
D4166 makes `IO` that layer.

**`Files` treated like the others** (Matt, 23 Dec, tentative: "Possibly
`Files` is a mistake to be supported in `main`"):

```
-- before
def main(): {IO, Files, Fail} () :=
  let notes := (Files.read (Path "notes.txt")).orFail "no notes"
  IO.print notes

-- after
def main(): {IO, Fail} () := Files.onDisk (() =>
  let notes := (Files.read (Path "notes.txt")).orFail "no notes"
  IO.print notes)

-- the self-hosted formatter, tools/fmt/src/Fmt/Twin.sw:270, before and after
def main(): {Files, IO} ExitStatus := Args.runStatus program options run
def main(): {IO} ExitStatus := Files.onDisk (() => Args.runStatus program options run)
```

| | Effect |
|---|---|
| `Files.simulate`, `Files.tracing` | Unchanged: they are ordinary handlers already. `Files.onDisk` is one more, over four `IO.host` names, decoding `FileError`, `Entry` and `FileInfo` from `Wire` in about 40 lines of std **[guess]** |
| The guarantee | `{Files}` code still touches only files. `{IO}` code can touch files (by `IO.host ("file.read", …)`), so `{IO}` promises nothing: it means "anything outside". That *is* D3596's meaning for the name. What D3596 also kept, a row meaning "the console and nothing else", would be an ordinary `Console` ability handled into `IO`, if it is ever wanted |
| Speed | One translating handler between the program and the disk: about 3,333 instructions an operation by SW-7583's measure, not removed when compiled today, small beside reading a file. Printing inside `Files.onDisk` also crosses it, and loses SW-7583's in-place path. The formatter is the program to measure before and after |
| Error messages | `E-MAIN-TYPE` on `{Files}` should say "wrap `main`'s body in `Files.onDisk`". File errors are data and don't change. In the playground a file operation stops the run with the clear message of §4.1, where today it answers "not supported on this platform" as a `FileError` |
| The runners | `perform_files` in two runners, `E-JS-FILES`, `MainRow`'s `files` flag and the `Files` registry entries go; four table rows replace them |

**Recommended end state: yes, `Files` out of `main`**, and set names not
built for this. One pattern for every part of the outside world, one root
ability, one dispatch. It is question 1 below, since it reverses part of
D3595 and retires D3596's mechanism.

### 5.4 Sockets first, or SQLite built in?

Matt expects a service's database to be reached mostly over a network. That
does change the order.

| | Sockets as the basic operation, protocols in Stitchwort | SQLite built in |
|---|---|---|
| What we ship | five operations over the Rust standard library | a C library in the runtime, its own archive |
| What users can add without native code (D4168) | any protocol: Postgres, Redis, an HTTP client, SMTP | nothing; each further database is ours to bind |
| First database | a Postgres client in Stitchwort: start-up, password or trust sign-in, the simple query protocol, rows as text | three operations |
| Needs | the bytes type; `Parse` fast enough over bytes; SHA-256 and MD5 for sign-in (written in Stitchwort, natives if slow); TLS later, as a flag on `connect` | the bytes type for blobs only |
| Risk | protocol code is ours to maintain; speed of parsing unknown | none technical; little learned |

**Recommend sockets first, and no SQLite for now.** With no user native code,
sockets are the only way anything we didn't foresee gets connected, so they
have to be good; a Postgres client written on them is the proof that they
are, and it is what a real service would use. This sharpens, not reopens,
microservices.md's "who owns the socket": the *listening* side can still be
a Rust HTTP library behind one operation if parsing HTTP in Stitchwort
proves slow (stage 4's stop test). SQLite stays a good later addition for
tools that want a file, at 8 to 12 hours **[guess]**.

### 5.5 Stages

Sizes are lane-hours, **[guess]**, already scaled to how lanes have run.

| # | Stage | Ends in | Size | Stop if |
|---|---|---|---|---|
| 1 | **`IO.host`.** `Host.Wire`, the operation through the three dispatches, the name table with one Rust body for both runners, the `IO.simulate` clause, the playground's message. `Clock` and `Env` in std with real handlers, fakes and the laws of §4.5 | `Clock.real` runs under `run`, `build --native`, `run --js` and the playground | 5 to 8 | converting a `Wire` in the reference runner needs more than a small function: then the two value types are further apart than they look |
| 2 | **`Files.onDisk`**, if question 1 is yes: the four operations as table rows, `perform_files` and `MainRow`'s flag removed, the formatter's and examples' `main`s wrapped | one root ability | 4 to 6 | the formatter runs measurably slower on the repository: fix handler cost first, or keep `Files` at the root until then |
| 3 | **Handles and `Net`.** `Host.Handle` with release on the last reference, in the machine and native code; the five operations; a loopback conformance test; needs the bytes type (microservices.md layer 2, 8 to 12, not counted here) | a program that fetches a page from a local server | 6 to 10 | handles can't be released promptly from native code |
| 4 | **HTTP and `Service.run`.** HTTP/1.1 requests and responses over `Parse`, the runner of §5.2, one request at a time; then workers | `curl localhost:8080/parcels` against `layered.sw` on fakes behind a real socket | 8 to 12; workers 10 to 20 | a request costs over about 50 µs of our own time: bind a Rust HTTP library behind one operation instead |
| 5 | **A Postgres client** over `Net`: sign-in, simple queries, text rows; `Sql.postgres`, `Parcels.inSql` | the same `curl`, with the parcels in Postgres | 10 to 15 | the protocol code passes about 1,500 lines or needs TLS on day one: weigh a bound driver |
| 6 | **Parking** | thousands of waiting requests in one runtime | after microservices.md §6.3's experiment | |

Stage 1 is worth doing if everything after it were refused.

**Stage 2 as built (SW-7632, D4173).** `Files.onDisk (prog: () → {Files, IO |
e} a): {IO | e} a` is a handler in std (`std/Files/Files.sw`, about 60
lines) over four rows of the host table, `file.read`, `file.write`,
`file.list` and `file.info`, whose Rust bodies are the calls the runners
made before (`crates/rt/src/files.rs`). `perform_files` in both runners,
`MainRow`'s flag, the runtime's seventeen `Files` shapes and the registry's
nineteen `Files` entries are gone, and a `main` with `Files` in its row
gets `E-MAIN-TYPE` with a note saying to wrap its body in `Files.onDisk`.

- **What crosses.** A path is one `Words`, `path.normal.show`, which the
  host reads as it read a path's parts. An answer is `Items [Number 0,
  …payload]` for success, `Items [Number kind]` for an error that carries
  only the path (1 to 5, in `FileError`'s order) and `Items [Number 6, Words
  message]` for `OtherError`; the wrapper puts the operation's own path into
  the error, so the host never echoes one. A listing is `Items` of `Items
  [Words name, Number kind]`. Anything else, including the `Absent` that
  `IO.simulate` answers, is `OtherError path "there is no disk here"`.
- **Messages.** A probe of 36 operations (each error kind for each
  operation, a path with NUL, one built by hand, links, a device, a name too
  long) printed the same bytes before and after on the machine, the
  reference runner, `run --native` and a built executable **[run]**. A full
  disk wasn't tried: macOS has no `/dev/full`.
- **Where this differs from §5.3's table.** The playground still answers
  each operation with a `FileError` ("operation not supported on this
  platform", from the Rust standard library's stub), because the rows exist
  there too; it doesn't stop the run. `E-JS-FILES` becomes `E-JS-HOST`, raised
  before anything runs for a program that reaches a definition calling
  `IO.host` and holding the name of a row without JavaScript (the disk's,
  and the sockets'): without the check the first read would stop a program
  half way with stage 1's "this runner can't perform `file.read`". (Since
  SW-7749 the disk's rows have JavaScript, over Node's `fs`, so only the
  sockets' are refused.)
- **Speed.** The self-hosted formatter, built natively, over all 5,465
  `.sw` files of the repository (19.7 MB) in batch mode, three runs each,
  alternating, on a machine at load 100: 14.2 s of processor time before
  (13.5 to 14.6) and 14.5 s after (14.1 to 14.8); the same output, byte for
  byte **[run]**. The difference is inside the runs' spread, so the stop
  rule didn't fire. A written text is copied once more than before (into the
  `Wire`); a read one is still moved.

**Bytes, with stage 3's `Wire` (SW-7709).** `Host.Wire.Bytes (bytes:
Bytes)` exists once the sockets lane is in, with `Byte` and `Bytes` in the
core, `Wire::Bytes(Vec<u8>)` in Rust and an arm in each runner's two
conversions. So a file read as bytes needs no more of `Wire`: it is a row
`file.readBytes` with this stage's answer shape (`Items [Number 0, Bytes
…]`, the same error numbers, never 5) and a clause in `Files.onDisk`, and
`file.read` can stay as it is, or become that row with the UTF-8 check in
std. `IO.readBytes` is `IO`'s own operation and doesn't cross the table.
The file rows are marked as not waiting (`waits: false`): a regular file
answers at once, and the runners never wrote the program's output out
before a file operation.

**What a program can reach, listed (SW-7606).** `stitchwort audit FILE`
lists, for a file with a `main`, the host operations it can reach and
`IO`'s own, and the natives; `--trust` gives each operation's line from
the table (`Operation::does`, a field, so a new row can't be without
one). It is found from the code, as `E-JS-HOST` is: a definition that
calls `IO.host` counts for every table name it holds, so a handler
brings all the operations it has arms for (`Files.onDisk` lists
`file.write` for a program that only reads). Narrowing that to the
operations of the ability the program performs is not built. There is no
users' foreign code to list (D4168), which is what §3 dropped.

**The playground says so first (SW-7607).** The table's rows are the same
in every build; what differs is whether a row has a body
(`Operation::native` is `None` for sockets off Unix and for a wait in a
browser), so a runner that can't perform an operation can still name it
and say what it does. Because "can reach" counts a handler for every arm,
refusing every program that can reach an operation without a body would
refuse programs that run today (one that holds `Clock.real` and never
pauses). So a row says whether it is vital (`Operation::vital`): only
`net.listen` is, since every use of `Net.real` begins with it. The
playground refuses a program that can reach a vital operation it lacks
before it starts (`E-WEB-HOST`), and stops any other when the operation
is performed, with the operation's line in the message.

## 6. The questions that are Matt's

1. **Should `Files` leave `main`'s row?** *The problem:* under D4166 a clock
   or a database is an ordinary ability with a real handler into `IO`, but
   `Files` is performed by the runner and named in `main`'s type (D3595), so
   there are two patterns, and D3596's set names exist mostly to make the
   second comfortable. *The change:* `Files` becomes ordinary; std gains
   `Files.onDisk`; a program that reads files wraps `main`'s body in it (the
   formatter's `main` gains one call); set names aren't built for this. *The
   effect:* one pattern and one root ability; `{Files}` still means "only
   files"; `{IO}` means "anything outside", files included. *The cost:* one
   wrapper in every file-using `main`; about 3,333 instructions more a file
   operation until handlers get cheaper; D3595's "in `main`" half reversed,
   SW-3267 and SW-3268 closed; 4 to 6 lane-hours. *Recommend yes.*
2. **Sockets first, with database protocols written in Stitchwort, and no
   SQLite for now?** *Recommend yes* (§5.4). Cost: the first stored parcel
   comes after a Postgres client (10 to 15 hours) where built-in SQLite
   would be 8 to 12, and protocol code becomes ours to keep.

The earlier questions are answered or gone: `main`'s row (D4166), users'
native code (D4168), a required fake (withdrawn), and "the table before the
server" (stage 1 is now small enough to be the orchestrator's sequencing).

## 7. Later: users' own native code

D4168 leaves this for the backlog. Five things in the design above keep it
possible, and none costs anything now:

- **The door is a message of plain data.** A user's provider would be
  another source of names for the same table: a linked library or another
  process with one entry point, `(name, Wire) → Wire`. Nothing of the
  runtime's layout is exposed, so nothing has to be kept stable but `Wire`.
- **Names are dotted and ours start with words we own** (`clock.`, `net.`,
  `file.`), so a project's can't collide.
- **Handles are numbers with a release message**, not pointers.
- **No foreign code is pure.** If that ever changes it is a separate,
  trust-bearing decision.
- **A typed declaration can come later.** `host def f: A → {IO, Fail} B`, as
  option (ii) of §3, is a way to write a call to `IO.host` with the coding
  generated and the names listable, for the day `audit` must show a
  project's foreign code and a project file must grant it. It would not
  change what any existing program means.

## 8. What the experiments showed

All in [host-abilities/](host-abilities/), release compiler of 23 December.

- **`sidecar.sw` with `sidecar.py`** (`python3 sidecar.py stitchwort run
  sidecar.sw`). `layered.sw` unchanged but for its header comment and `main`
  (251 lines the same, both tests passing), plus 80 lines: §5.2's table. Six
  requests give 201, 200, 422, 502, 404, 401 with the structured bodies.
  Built with `--optimize`: 20,000 bookings, 120,001 host calls, 1.99 s. What
  it taught: one general operation is enough to carry a database, a clock, a
  courier and a server; the weight's proof had to be rebuilt on our side
  from the row's text (§4.2); the loop had to be `Partial` with handlers
  inside it (the runner's shape); and `main` needed nothing but `IO`.
- **`serve.py`** is the same program behind a real socket: it owns the HTTP
  connection, the JSON on the wire, SQLite in a file and the clock, one
  request at a time on localhost. Booking, reading back, a refused weight
  and a missing token gave 201, 200, 422 and 401, a read in about 1 ms
  **[run, by the orchestrator]**.
- **`clock.sw`**: the ability, two fakes, two tests and the two laws check.
  `Clock` left in `main`'s row gives `E-MAIN-TYPE`.

## 9. What I couldn't verify

- Web claims marked **[web, summary]** rest on a search summary. Quotations
  came through a fetcher that extracts text with a small model; check any
  before repeating it. Unison's 1.0 and 2.0 FFI and the WASI 0.3 date are as
  their pages were reported to me.
- The in-process cost of `IO.host` is a guess; only the pipe was measured,
  once, on a busy machine. The 3,333 instructions for a crossed handler is
  SW-7583's figure for a `translate` in a printing loop, applied by analogy.
- Whether the handler-removal work in progress would take `Files.onDisk` or
  `Clock.real` out of compiled code: not read.
- Everything about a Postgres client in Stitchwort is unmeasured: its size,
  the speed of `Parse` over bytes, and whether SHA-256 written in Stitchwort
  is fast enough for sign-in. microservices.md found whole client libraries
  in other languages at 138 KB and 840 KB of source.
- Whether `run --js` can perform a waiting operation such as `net.receive`:
  not read; it may be that `Net` is refused there as `Files` is today.
- `Service.run`, `Net.real`, `Clock.real` and the other §5 code are
  sketches; only `sidecar.sw` and `clock.sw` were checked. `let Ok x := e
  else _ => …` in `Service.loop` is microservices.md's proposed form, not
  today's.
- The code survey of §2 was done by a search agent; I re-read the registry,
  `MainRow`, the machine's dispatch, `host.rs` and the quoted lines of the
  proposals and SW-7583, not every line number in the tables.
