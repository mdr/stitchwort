# Host abilities: how a library declares what the host performs

**Status:** a design paper for Matt's decisions (SW-7605, D4165, 23 December
2026, Fable). Nothing is built. It is groundwork for
[microservices.md](microservices.md), and every option is judged by what
[microservices/layered.sw](microservices/layered.sw)'s `main` and tests would
look like.

Labels: **[run]** I ran it today with the release compiler; **[read]** from
this repository's code or docs, with file and line; **[web]** looked up on 23
December 2026 on the page linked, **[web, summary]** where only a search
summary of that page was seen; **[guess]** an estimate with nothing measured
behind it. Sizes are agent time, in lane-hours.

## 0. The page that stands alone

**The problem.** Everything a program does to the outside world is wired into
the compiler by hand. `IO` has ten operations and `Files` four; no attribute
marks them, the compiler just knows their names. One operation, `randomSeed`,
is named in 23 files under `crates/`. A service needs a clock, environment variables, a
listener, an HTTP client, SQLite and password hashing: six more of these, and
then whatever the next program needs. This is our foreign function interface,
so it is hard to change later.

**What you'd write.** Someone using a clock writes what they'd write for any
ability, and the test hands it a fake:

```
def stamp (line: Text): {Clock} Text := "${(Clock.now ()).value} ${line}"

test "stamped" := Clock.fixed (Instant 7) (() => stamp "hello") == "7 hello"
```

A library author writes one new word, `host`, and a fake:

```
host ability Clock where                       -- NEW: `host`
  now: () → {Clock} Instant

@[fake]                                        -- NEW: a host ability must have one
def Clock.fixed (at: Instant) (prog: () → {Clock | e} a): {e} a := …
```

and the operation's body in Rust (or C, or JavaScript for the browser), in a
*provider*: a small library with one entry point that takes an operation and
its argument as plain data and gives back the answer as plain data. Someone
running a service names the real things in `main`'s type and nowhere else:

```
def main(): {IO, Clock, Sqlite, Http.Server, Fail, Partial} () := …
```

The compiler supplies each one, or refuses before the program starts: "the
playground can't perform `Sqlite`; in a test or here, handle it with
`Sql.inMemory`". The service's tests don't change at all.

**The recommendation.** One declaration, one boundary, three places a provider
can live:

1. *The declaration is Stitchwort's* (`host ability`), and a host operation is
   always an ability operation, never a function that claims to be pure. The
   checker never runs operations, so no host code can make a proof wrong.
2. *The boundary is a message, not a C call into our values.* The argument is
   copied out as plain data (numbers, text, bytes, lists, records, handles);
   the answer is checked to be a value of the declared type as it comes back
   in. Foreign code never touches the runtime's memory or reference counts,
   which is where OCaml, Lean and Roc all report their binding bugs. It is
   also the shape that lets a waiting request be parked later.
3. *A provider is built in* (ours: `IO`, `Files`, `Clock`, in one table),
   *linked in* (SQLite; a project's own, named in `stitchwort.yaml`), or
   *another process* over a pipe. The last works today with no compiler
   change: [host-abilities/sidecar.sw](host-abilities/sidecar.sw) is
   `layered.sw` with its tests untouched and a `main` whose database, clock,
   courier and request loop are a 64-line Python script holding real SQLite,
   at 17 µs an operation **[run]**.

`IO` and `Files` move under the same declaration, so there is one mechanism,
not two.

**The cost.** About 35 to 55 lane-hours to a `curl` against the layered
service with SQLite **[guess]**, in four stages of which the first (one table
for the built-ins, 6 to 10 hours) pays for itself whatever is decided next.
Linked-in providers are trusted not to corrupt memory, and `audit` must list
them. Every operation pays a copy in and a copy out, which is noise beside a
system call but rules this door out for hot pure functions (those stay
compiler natives, pinned by hash as now). And binding authors must write a
fake, which for a raw driver may be a handler that only refuses.

## 1. What people would write

### 1.1 Using one

Nothing new. A host ability is an ability: `{Clock}` in a row, `Clock.now ()`
in the body, a handler in a test. [host-abilities/clock.sw](host-abilities/clock.sw)
checks today **[run]**, with two fakes (`Clock.fixed`, `Clock.ticking`), a
`timed` helper, a test, and two theorems about the fakes (§4.7).

### 1.2 Binding one

The Stitchwort half is the declaration, its fake, and ordinary code over them.
The foreign half is a provider. §5 shows a clock, SQLite and a server in full.

### 1.3 Running one: what `main`'s type says

Today `main`'s row is `{IO}` with any of `Fail`, `Files` and `Partial`
(`MainRow::ALL`, `crates/rt/src/ir.rs:84-95` **[read]**), and a declared
ability left in it is refused: "other abilities must be handled inside `main`"
(`E-MAIN-TYPE` **[run]**). Two ways to go:

| | `main: {IO}` for everything | `main: {IO, Clock, Sqlite, Http.Server}` |
|---|---|---|
| Real handlers | `Clock.real: (() → {Clock \| e} a) → {IO \| e} a`, written by the binder | none: the runner is the handler |
| What `{IO}` means | anything at all | the console |
| What the build links | must scan the program for uses | what `main`'s row names |
| Refusing in the playground | at the first operation, mid-run | before the run, naming the ability and its fake |
| `audit` | needs its own analysis | reads the row |
| Who else does it | Unison (`{IO, Exception}`), Roc (effectful `!` functions, one colour) | WASI worlds list imports; Koka and Effekt carry the effect on each extern **[web]** |

**Recommended: the row names them.** It is D3595 carried on ("one ability per
part of the outside world", `docs/worklog/2026-11-14.md:63` **[read]**), and
it keeps the claim in `ability-granularity.md:350-355` that there is no raw
layer under the abilities, "which is what makes `{Files}` a guarantee and not
a habit" **[read]**. D3596's set names (`IO` as a name for several) still
apply: a set is an abbreviation, and the row is what it expands to.

**Who may add to it:** any `host ability` in scope for which the build has a
provider. Providers come from two places only: the compiler's own, and the
`hosts:` key of the *running project's* `stitchwort.yaml` (§4.10). A library
can declare a host ability; it can't make your program link foreign code
without a line in your project file.

## 2. What we have

**Declared like any ability, known by name.** `ability IO where …` is
`crates/elab/src/std/core/IO.sw:24-34`; `Files` is
`std/Files/Files.sw:168-172`. Nothing in the source marks them. They are host
abilities because `crates/core/src/registry.rs:608-621` lists `Io` and a
`Ctor(Builtin::Io)` per operation (`%print` … `%printError`), and `:631-649`
does the same for `Files` and its reply types **[read]**. The elaborator names
each operation's constructor `%op` and the registry matches names while the
prelude loads (`registry.rs:903-921`); lowering turns each into a constructor
index held in `Shapes` (`crates/rt/src/lower.rs:306-394`, `ir.rs:170-251`).
No content hash is involved for operations **[read]**.

**Performed in three hand-written dispatches.**

| Runner | Where | Shape |
|---|---|---|
| Reference | `Session::perform`, `crates/driver/src/run.rs:755-885`; `perform_files` `:890-973` | a `match` over the kernel's values |
| Machine (also `run --native`, built executables, the playground) | `Runner::perform`, `crates/rt/src/run.rs:1173-1269`; `perform_files` `:1290-1356` | an `if` chain on constructor tags |
| JavaScript | `const perform`, a `switch` in the `RUNNER` string, `crates/js/src/run.rs:681-769` | JavaScript source in a Rust string |

The first two share the actual system calls (`crates/rt/src/host.rs`,
`files.rs`). **Native code performs nothing itself**: built executables run
the same `Runner`, generic over an `Executor` (`rt/src/run.rs:185`,
`native_abi.rs:1506`), and compiled code hands each operation back to it
**[read]**. `partial.md:780-785` states this as a rule: a step "describes host
requests; it never performs them", and "a foreign function that may not return
is an operation of a host signature" **[read]**. So the runtime already has
the shape this paper recommends; what's missing is a table and a declaration.

**The other runners.** `build --js` exports pure functions only
(`crates/js/src/exports.rs:148-152`), so it performs nothing; `run --js` does,
and refuses a `Files` main with `E-JS-FILES` (`driver/src/driver.rs:2031-2039`).
The playground is the machine compiled to WebAssembly
(`crates/web/src/lib.rs:699-745`, `live.rs:103-125`), with entropy swapped for
`crypto.getRandomValues` through a `set_random_source` hook (`rt/src/host.rs:308-313`);
it has no `Files` handling of its own, and operations answer "not supported on
this platform" (`docs/reviews/SW-3338-files.md:140-149`) **[read]**.
`IO.simulate` and `Files.simulate` are ordinary handlers in std
(`IO.sw:75-92`, `Files.sw:287`) **[read]**: they are the fakes, already.

**What adding one operation touches.** `randomSeed` (case-insensitive, with
`random_seed`) is in 23 files under `crates/` and one browser test: the
registry, lowering, the IR's shapes, the wire encoding, both runners, the
JavaScript runner, the playground, `IO.simulate`, `Terminal`'s handler, four
unit-test stubs and nine test files **[read]**. SW-3258 (consider a shared
table) is on the board.

**Natives are a different thing.** A runtime native replaces a definition
*written in Stitchwort* when that definition's content hash equals the hash
the Rust was written for (`crates/rt/src/natives.rs:208-235`; 60 such, and 31
kernel pins in `crates/core/src/pins.rs:84`); on a mismatch the definition is
compiled as written **[read]**. There is no per-native function pointer: one
`eval(shapes, op, args: &[&Value]) -> Value` (`rt/src/prims.rs:506`) matches
on the operation. `backend-trust.md:263-269` rejects putting the pin in std
source, and notes that Lean binds `@[extern]` by name, unchecked **[read]**.
Nothing here changes that: natives are trusted *to agree with a definition*,
host operations have no definition to agree with.

**A value at the boundary today** is the machine's `Value`
(`rt/src/value.rs:34-60`): `Nat(u64)` or `BigNat`, `Int`, `Float`, `Text` (a
slice of a shared buffer), `Array`, `Fun`, constructors as `Tag` or `Data`,
lists as cons cells, counted with `Rc`. There is no bytes variant:
`readBytes` builds a list of `Nat` (`rt/src/run.rs:1240-1245`). The reference
runner uses the kernel's own, separate, value type **[read]**. So "the
boundary" is already two representations, converted by hand per operation.

**Linking.** `build --native` links the program's objects with
`libstitchwort_standalone.a` (core, rt, syntax, host and the allocator;
`crates/standalone/Cargo.toml:12`) using `$CC`, the system libraries and
`-dead_strip` or `--gc-sections` (`crates/cli/src/build.rs:56-78,631-656`).
No ability is feature-gated **[read]**. The sidecar sample builds to 2,265,384
bytes with `--optimize` **[run]**.

**Performing at the root is slow, and SW-7583 would change how.** "An
operation is a trip to the runner": a loop that prints every step costs 7,583
instructions a step (`docs/reviews/SW-7583-io-code.md:41,87-94`). Its fix is
`%perform(op)` done in place when no handler is pending (`:141-155`)
**[read]**. That review is about speed, not about the duplication (the survey
found the duplication discussed in `file-io-and-text.md:72-77` and
`docs/reviews/SW-3338-files.md:356-360` instead). The two meet in one place:
an operation performed in place can't be parked, so the table of §5 needs a
flag per operation, "never waits", and only those may take SW-7583's path.

**Earlier positions.** No decision on foreign functions exists. `DESIGN.md:967`
plans a command "listing every `assume`, foreign function, proof hole and
conjecture"; `audit` today lists axioms and unfinished proofs, not natives or
host operations (`crates/driver/src/audit.rs:34,56-69`). File host code is
"trusted to that extent" by a conformance test of real against simulated
(`file-io-and-text.md:372-381`). D1289: system `cc` and a prebuilt library.
The repository is MIT (`README.md:75`); no paper mentions the licences of
linked code **[read]**.

## 3. The options

### 3.1 What others do, and what they regret

| Language | Mechanism | Regret or cost |
|---|---|---|
| Roc | The *platform*'s host owns `main` and implements every effect; hosted functions are declared without bodies in the platform header; compiled Roc reaches the host only through `roc_alloc` and friends plus those symbols **[web, summary: [platforms](https://roc-lang.org/platforms), [modules](https://www.roc-lang.org/docs/main/langref/modules/)]** | Generated glue with wrong struct sizes and tag offsets ([#13716](https://github.com/roc-lang/roc/issues/13716), **[web, summary]**); unhelpful link errors for platform authors ([#12067](https://github.com/roc-lang/roc/issues/12067)); older threads show host authors managing reference counts by hand. `Task` was replaced by effectful `!` functions ([0.1.0 notes](https://rtfeldman.com/roc-0.1.0)) **[web]** |
| Koka | `extern` with a body per target (`c`, `js`, `cs`), the effect in its type: `extern xprints(s: string): console ()` ([console.kk](https://raw.githubusercontent.com/koka-lang/koka/dev/lib/std/core/console.kk)) **[web]** | Nothing found saying the types are checked; presumably trusted |
| Effekt | `extern def` with `js`, `chez`, `llvm` bodies and an Effekt fallback; captures written by hand "since Effekt doesn't know anything about externs": `io` by default, `{}` pure, `async`; `extern resource` ([FFI tour](https://effekt-lang.org/tour/ffi)) **[web]** | A wrong `{}` is unchecked purity |
| Unison | For years no user FFI: `IO` builtins fixed in the runtime; Cloud's `Remote`, `Storage`, `Http` handled by the cloud runtime ([docs](https://www.unison.cloud/docs/core-concepts/)). 1.0 lists "dynamic FFI to DLLs" and 2.0 adds C callbacks ([1.0](https://github.com/unisonweb/unison/releases/tag/release/1.0.0), [2.0](https://github.com/unisonweb/unison/releases/tag/release/2.0.0)) **[web]** | They ended up adding the C door anyway, callbacks included |
| Gleam | `@external(erlang, "mod", "fn")`, one per target, a Gleam body as fallback ([externals](https://gleam.run/documentation/externals/)) **[web]** | The compiler "cannot verify that the function implemented in the other language returns the specified types"; "should be used sparingly" |
| Lean 4 | `@[extern "c_name"]` on a definition, `@[implemented_by]`, external classes with `finalize` for handles | The FFI "was designed for internal use in Lean and should be considered unstable"; owned and borrowed (`@&`) parameters ([reference](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Foreign-Function-Interface/)). `native_decide` trusts every `@[extern]` and "can create invalid proofs" when one disagrees with its definition ([validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)) **[web]**. Link-order trouble with several `extern_lib` **[web, summary]** |
| OCaml | `external f: t = "stub"`; C stubs follow `CAMLparam`/`CAMLreturn` rooting rules; custom blocks with finalisers; release the runtime lock to block, and then "must not access any OCaml data" ([manual](https://ocaml.org/manual/5.3/intfc.html)) **[web]** | The rooting rules are a known bug source ([a checker built for them](https://arxiv.org/abs/2307.14909), **[web, summary]**). "It is not possible for an effect to cross a call to `caml_callback`" ([effects](https://ocaml.org/manual/5.3/effects.html)) **[web]** |
| Rust | `unsafe extern` blocks (required since edition 2024), signatures the author's responsibility; `foo-sys` crates with `links`, one package per native library ([edition guide](https://doc.rust-lang.org/edition-guide/rust-2024/unsafe-extern.html), [build scripts](https://doc.rust-lang.org/cargo/reference/build-scripts.html)) **[web]** | Build scripts; a safe wrapper crate per library is the convention, not a check |
| WASI, component model | WIT *worlds* list imports and exports; values are copied between memories ("shared-nothing"); *resources* are handles with `own`/`borrow` and destructors ([WIT](https://component-model.bytecodealliance.org/design/wit.html), [explainer](https://github.com/WebAssembly/component-model/blob/main/design/mvp/Explainer.md)). `wasi:http/proxy` *exports* `incoming-handler`: the host calls the guest ([proxy.wit](https://raw.githubusercontent.com/WebAssembly/wasi-http/main/wit/proxy.wit)) **[web]** | 0.2's async didn't compose; 0.3, with native `async`, was announced in June 2026 with toolchains catching up ([article](https://bytecodealliance.org/articles/WASI-0.3)) **[web]**. Copying costs; a reported 3.5× on synchronous paths under async **[web, summary]** |
| Erlang | Ports: another OS process over standard input and output. NIFs: C in the VM | "A native function that crashes will crash the whole VM"; a NIF should return within about 1 ms or use dirty schedulers ([erl_nif](https://www.erlang.org/doc/apps/erts/erl_nif.html), [ports](https://www.erlang.org/doc/system/ports.html)) **[web]** |

Three lessons recur. Exposing the runtime's own value layout to foreign code
is what people regret (OCaml's roots, Lean's ownership marks, Roc's glue).
Letting foreign code claim purity is what breaks proofs (Lean). And systems
that started closed opened a general door later (Unison), while the newest
design in the list (the component model) chose copied values, handles and
declared worlds.

### 3.2 The five options against the service

| | What `main` and tests look like | For | Against |
|---|---|---|---|
| **(a) Built-ins, one table** | As §1.3, for abilities we ship | Small; no new trust; fixes today's 23 files | Closed: nobody else can bind Postgres or Redis; every binding is our maintenance; every executable carries everything unless gated |
| **(b) `host ability`, provider linked at build** | As §1.3, for any ability | Open; the declaration is checked Stitchwort; one mechanism | A provider interface to keep stable; linked foreign code is trusted for memory safety |
| **(c) Platforms** | `main` belongs to the host; the project picks one platform and gets its fixed abilities | Host-owned loop and concurrency for free; exact control of size | Every new *shape* of program needs someone to write a host; a library needing an effect is tied to platforms that offer it; two languages before "hello" |
| **(d) Messages to another process** | As §1.3 written with one `Host.call` ability over `IO` | Works today **[run]**; a crash or leak is the other process's; any language; nothing to trust in-process | 17 µs an operation **[run]**; two things to deploy; no browser |
| **(e) A C function interface, wrappers in Stitchwort** | `extern "C" def sqlite3_open: …` plus a hand-written ability over it | Bind a C library with no provider at all | The regrets above, all of them: layout, ownership, purity claims, callbacks, blocking calls, and no JavaScript target |

**The mix recommended:** (b)'s declaration with (d)'s boundary. The interface
between the runtime and a provider is one message-shaped call, *perform this
operation on this plain data, answer with plain data*, and a provider behind
it may be (a) a row in the runtime's table, (b) a linked library, or (d) a
process on a pipe. From (c) take the idea that the project file, not a
dependency, says what foreign code is linked (WIT's world). From (e) take
nothing user-visible: C calls happen inside a provider, written in a language
with a C interface of its own.

## 4. What each question comes to

### 4.1 Trust and soundness

"Checking never runs effects" is principle 2 (`DESIGN.md:966` **[read]**), and
an operation has no defining equation: the kernel knows a host operation only
as a constructor of its ability's signature. So nothing true or false can be
proved about a *real* answer, and a provider can't make a checked proof wrong.
What it can do is break the *running program*, which trusts its types:
compiled code doesn't test constructor tags it has proved impossible, and
proofs are erased. So:

| Hazard | Rule |
|---|---|
| An ill-shaped answer (a tag out of range, text that isn't UTF-8, a list where a number goes) | The runtime decodes every answer *at the declared type*; a failure is a run error naming the provider and operation. Today's hand-written operations get this by construction; a general door has to do it |
| An answer carrying a proof (`Weight`, with its `ok` field) | Not allowed in a host operation's types (`E-HOST-TYPE`). The library's wrapper makes the proof by checking, as `Parcel.fromRow` does in the sample: a row whose weight fails `Weight.parse` is no parcel **[run]**. `Fin n` with a literal bound is the one exception, range-checked at the boundary |
| An answer type the kernel thinks is empty (`exit: Nat → {Process} Empty`) | Legal, and it means "doesn't come back". No value decodes at an empty type, so a provider that answers anyway gets the run error above, not a proof of `False` at run time |
| A function as an argument | Not in the first version (§4.5); later, only functions the *runtime* calls, never a pointer the provider calls |
| An argument carrying a proof | Fine: the proof is erased and the provider never sees it. The provider can't rely on it either, since a fake-built value never reached it |
| An operation that claims to be pure | Can't be said. `host` applies to an ability's operations only. A fast pure function (SHA-256, say) is written in Stitchwort and may get a compiler native pinned by hash as today, trusted to agree with its definition; that stays ours, in the pin table |
| Linked foreign code scribbles on memory | Trusted not to; nothing checks it. The process transport (d) is the answer when that trust isn't wanted |

**What `audit` must list**, for a program: each host ability reachable from
`main` (they are in its row); for each, where its provider comes from (built
in, the project's `hosts:` line, a process), the content hash of the
declaration the provider was built for, its fake, and its stated licence.
`DESIGN.md:967` planned this listing; today's `audit` doesn't have it.

### 4.2 Values crossing

One *wire value* format, defined once, that both of our value types
(`rt::Value` and the kernel's) convert to and from, so a provider is written
once for every runner:

| Stitchwort type | On the wire | Notes |
|---|---|---|
| `Nat`, `Int` | a length and magnitude bytes | no limit; the provider's helper gives a `u64`/`i64` or fails the operation, so "too big" is an error, not a wrap |
| `Float`, `Bool`, `Char`, `()` | fixed forms | |
| `Text` | length and UTF-8, validated on the way in | as `RunError::InvalidUtf8` today |
| `Bytes` | length and bytes | needs the bytes type (microservices.md, layer 2); until then `List Nat` as `readBytes` |
| `List a`, `Option a`, `Result a b`, tuples | a count or a tag, then parts | |
| records, enumerations, `new` types | fields in order; a constructor index | declared types with no proof or function fields |
| `Host.Handle` | a provider's number, with a generation | below |

A value is copied out when the operation is performed and nothing of ours is
borrowed. That costs a copy for a large body or blob, and in exchange foreign
code never sees `Rc`, never needs to know about in-place update, and works
unchanged when the runtime's representation changes, when the provider is a
process, and when a request is parked on another thread.

**Handles.** A socket or a connection is a `Host.Handle`: on our side a small
counted value holding the provider and a number; on the provider's side an
entry in its own table. When the last reference goes, the runtime tells the
provider to release it. Counting is exact and there are no cycles (immutable
data), so release is prompt, and a handler that is abandoned because an outer
handler threw still releases what it held, with no `finally` in the language.
A library wraps it: `type Connection = new Host.Handle`. Use after an explicit
close is an ordinary error answer (the number's generation is stale), so every
operation taking a handle must have a failure in its answer type. A fake makes
its own handles from numbers (`Host.Handle.fake 0`); a real provider given one
answers with an error. Handles don't cross between workers: each worker has
its own provider instance and table.

### 4.3 Failure, time limits, cancellation

Expected failures are data in the answer type, as `Files` does with
`Result … FileError`. A time limit is an argument (`timeout := Seconds 2`) and
its expiry is such a failure. *Boundary faults* (no provider, an answer that
doesn't decode, a dead process) end the run as resource errors do now; a
server will want them to end one request instead, which is the "nothing
catches a failure in one request" gap in microservices.md §3 and not this
mechanism's to solve. Cancellation needs one thing from day one: every
operation in flight has a number, so that "drop request 17" can be said to a
provider later. Until parking exists nothing uses it.

### 4.4 Blocking, workers, parking

The first version performs an operation by calling the provider and waiting,
as `readLine` does now. What keeps later concurrency open is the shape, and
all of it is already implied by the message boundary:

- an operation is *a request that is answered later*: a number, an operation,
  owned data out; the same number and owned data back. Never a call that must
  return its answer on a stack that compiled code is waiting on;
- nothing borrowed survives the request, so the answer can arrive on another
  thread and the provider can be written as blocking code and run on a pool
  (Erlang's dirty schedulers, without the 1 ms rule leaking to authors);
- handles are numbers in the provider, not pointers into it;
- provider state belongs to one runtime instance, so shared-nothing workers
  are N instances;
- the table marks operations that never wait (`Clock.now`, `IO.print`), and
  only those may be performed in place (SW-7583).

The runtime side is ready in outline: an operation already reaches the runner
as a value with the rest of the computation (§2). What parking costs in
native code is still the experiment microservices.md §6.3 describes.

### 4.5 The host calling us

`respond` looks like the mechanism turned round, and the component model does
turn it round (`wasi:http/proxy` exports the handler). We don't need to, yet.
In the sample **[run]** the program asks: `server.next` is an operation that
waits for a request, `server.reply` answers it, and the loop is a `Partial`
function in Stitchwort with the handlers put on inside it, once per request.
Workers need nothing more: N copies of the program each ask `next` on the
same port.

Parking does need the host to start `respond` for a new request while others
wait, so `serve` becomes an operation that takes the function. Two things
make that safe, and both are restrictions on the declaration, not new
machinery. The *runtime* applies the function; the provider still only says
"a request arrived" and hears "here is the reply", the same two messages as
`next` and `reply`, so no foreign code calls into ours (OCaml's and Unison's
callback troubles don't arise). And the function's row may name host
abilities only, because a handler placed around the call to `serve` would not
be around runs the root starts. How to write that restriction is the open
design question of the last stage; nothing earlier depends on it.

### 4.6 Handlers that resume twice

Our continuations are values, so a handler that resumes twice around
`Sqlite.execute` performs it twice. That is a meaning, not a crash, and
handles are counted, so nothing is released twice. What goes wrong is intent:
two inserts. OCaml avoids the question by making continuations one-shot
(resuming twice raises) **[web]**; "Soundly Handling Linearity" reports
multi-shot handlers meeting file handles as a soundness problem in Links
**[web, summary: [paper](https://dl.acm.org/doi/10.1145/3632896)]**. For us it
is a lint at most: `Each` and a host ability in one row, with the host ability
handled outside. Lifetimes stay scopes or handles, never open/close pairs
(microservices.md §4.2).

### 4.7 Fakes and laws

**Can the declaration require a fake?** Yes, cheaply: a host ability must have
at least one `@[fake]` definition, checked by type alone: it takes a
`() → {A | e} a` and its own row has neither `A` nor any host ability. That
buys three things. Every refusal can name what to use instead. Every host
ability works in tests and the playground on the day it is written. And
someone has shown each operation's answer type can be produced. It doesn't
buy a *good* fake: a raw driver's may only refuse ("no database here"), with
the useful fake one level up (`Parcels` in a list), as in the sample.

**Laws.** Stated as theorems about the fakes, today's language
**[run, clock.sw]**:

```
theorem Clock.fixedTwice ∀ (at: Instant): Clock.fixed at Clock.twice = (at, at) := byComputing

theorem Clock.tickingNeverGoesBack ∀ (start step: Nat):
    (Clock.ticking start step Clock.twice).fst.value ≤ (Clock.ticking start step Clock.twice).snd.value :=
  arithmetic
```

The real clock is *assumed* to keep the law, and usefully the assumption can't
leak into the kernel: there is no term for the real handler to state it about.
I found no language whose effect declarations carry laws or require a test
handler; research on effect theories types handlers against equations
**[web, summary: [1](https://arxiv.org/pdf/2005.13654)]**. Don't build law
syntax. What ties real to fake in practice is what `Files` already has: a
conformance test running one script against both
(`file-io-and-text.md:372-381`). It suits SQLite and files; it can't suit a
clock.

### 4.8 What each command does

| Command | Built-in provider | Project provider | Otherwise |
|---|---|---|---|
| `check` | needs none: checks the declaration's rules and the fake | same | |
| `test` | tests are pure, so a host ability must be handled | same | "a test can't perform `Clock`: handle it with `Clock.fixed`" |
| `run`, `run --reference` | performed through the table | loaded as a dynamic library built from the same source, or started as a process | `E-HOST-MISSING`, naming the `hosts:` line to add |
| `build --native`, `--optimize` | the archive for each ability in `main`'s row is linked | its static library is linked | same error, at build time |
| `run --js` | where the table has a JavaScript body | where `hosts:` names a JavaScript module | refused before running, as `E-JS-FILES` is today |
| `build --js` | exports are pure (`exports.rs:148-152`), so nothing to do | | |
| Playground | where the table has a browser body (`IO`, clock, entropy) | never | refused before running, naming the fake |
| `IO.simulate` | is `IO`'s fake | | |

### 4.9 Size, licences, speed

Dead-stripping can't remove a provider that a table points at, so linking
goes by `main`'s row: each shipped provider with real weight (SQLite, an HTTP
stack) is its own archive beside `libstitchwort_standalone.a`, linked only
when named. A program that doesn't name `Http.Server` carries no server.
Baseline today is about 2.2 MB (roguelike 2,196,880 bytes,
`standalone-executables.md:937-939` **[read]**; the sidecar sample 2,265,384
**[run]**). `audit` and `build` print the licences of what was linked;
microservices.md §4.1 found the likely ones all permissive.

Speed per operation: over a pipe, 17 µs a call and 100 µs for a request of six
calls, 20,000 requests in 2.0 s on a busy machine **[run]**. In process, the
copy and check should be well under a microsecond for small values
**[guess]**, beside the several thousand instructions an operation already
costs as a trip to the runner (SW-7583). A database round trip is hundreds of
microseconds **[guess]**.

### 4.10 Depending on such a library, with no packages

A source folder outside the project is refused: `sources: [src, ../lib]` gives
`E-PROJECT-CONFIG`, "the source folder `../lib` is outside the project folder"
**[run]**. So until packages exist there are two homes: std with the runtime
(clock, environment, SQLite, the server), and a folder inside the project
(the `.sw` files under `src/`, the provider under `host/`, one `hosts:` line).
When packages come, a package with a provider needs a flag the depending
project must accept; the rule that only the running project's file links
foreign code is what makes that enforceable.

Version skew gets caught for free: the provider's generated interface file
carries the content hash of the declaration it was written for, and a build
or load with a different hash is refused, as a stale pin refuses std today
(`E-BUILTIN`, `pins.rs:19-23` **[read]**).

## 5. Recommendation

### 5.1 The end state, as code

`-- NEW` marks what doesn't exist. Everything else is today's syntax.

**A clock** (std, built in):

```
namespace Std.Clock

type Instant = new Nat                          -- milliseconds since 1970

host ability Clock where                        -- NEW
  now: () → {Clock} Instant

@[fake]                                         -- NEW
def Clock.fixed (at: Instant) (prog: () → {Clock | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Clock.now _, resume => resume at
```

```rust
// crates/rt/src/host/table.rs: the one place a built-in operation is written.
// The registry, lowering, both runners, the JavaScript switch and the
// playground read this table.
host_ability!("Clock", archive: none, [
    op!("now", never_waits, native: |_| Wire::nat(unix_millis()), js: "() => BigInt(Date.now())"),
]);
```

**SQLite** (std, its own archive; a project's own provider looks the same with
a `hosts:` line):

```
namespace Std.Sqlite

type Connection = new Host.Handle               -- NEW: Host.Handle
type SqlValue = | Null | Integer (value: Int) | Real (value: Float) | Words (text: Text) | Blob (bytes: List Nat)
type SqlError = { code: Nat, message: Text }

host ability Sqlite where                       -- NEW
  open: Text → {Sqlite} Result Connection SqlError
  query: (Connection, Text, List SqlValue) → {Sqlite} Result (List (List SqlValue)) SqlError

@[fake]                                         -- NEW; a driver's fake may only refuse
def Sqlite.absent (prog: () → {Sqlite | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Sqlite.open _, resume => resume (Err { code = 14, message = "no database here" })
    | Sqlite.query _, resume => resume (Err { code = 21, message = "no database here" })
```

```rust
// host/sqlite/src/lib.rs. The macro checks names and types against
// sqlite.host.json, which `stitchwort host interface Std.Sqlite` writes with
// the declaration's hash, and generates the one exported entry point.
#[stitchwort_host::provider("Std.Sqlite")]
impl Sqlite {
    fn open(&mut self, path: String) -> Result<Handle<rusqlite::Connection>, SqlError> { … }
    fn query(&mut self, on: &Handle<rusqlite::Connection>, sql: String, values: Vec<SqlValue>)
        -> Result<Vec<Vec<SqlValue>>, SqlError> { … }
}   // dropping the last Stitchwort reference to a Connection drops the rusqlite one
```

```yaml
# stitchwort.yaml, for a provider that isn't the compiler's own          NEW
hosts:
  Redis.Raw: { native: host/redis, js: none, licence: MIT }
```

**A server** (std, its own archive). First version, the program asks:

```
namespace Std.Http.Server

type Listener = new Host.Handle
type Exchange = new Host.Handle                 -- one request awaiting its reply

host ability Http.Server where                  -- NEW
  listen: Nat → {Http.Server} Result Listener Text              -- a port on localhost
  next: Listener → {Http.Server} Option (Exchange, RawRequest)  -- waits; None on shutdown
  reply: (Exchange, RawResponse) → {Http.Server} ()

--| Answers requests on `port` until the host shuts down.
def Http.serve (port: Nat) (respond: Request → {e} Response): {Http.Server, Fail, Partial | e} () := …
```

Later, for parking, `Http.serve` becomes a thin wrapper over one more
operation, `serve: (Listener, RawRequest → {…host abilities…} RawResponse) → {Http.Server} ()`
(§4.5), and callers of `Http.serve` change only in losing `Partial`.

**`layered.sw`'s `main`**, with its service, controller, fakes and tests as
they are:

```
def Parcels.inSqlite (db: Connection) (prog: () → {Parcels | e} a): {Sqlite, Fail | e} a := …
def Courier.overHttp (base: Text) (prog: () → {Courier | e} a): {Http.Client | e} a := …
def Log.asJsonLines (prog: () → {Log | e} a): {IO, Clock | e} a := …

def main(): {IO, Clock, Env, Sqlite, Http.Client, Http.Server, Fail, Partial} () :=
  let db := (Sqlite.open (Env.need "DATABASE")).orFail "can't open the database"
  Http.serve (port := 8080) (request =>
    Log.asJsonLines (() => Parcels.inSqlite db (() => Courier.overHttp (Env.need "COURIER") (() =>
      serve tokens request))))
```

The working stand-in for this is `sidecar.sw`'s last 80 lines **[run]**; its
`serveAll` is what `Http.serve` would be.

### 5.2 Stages

Sizes are lane-hours, **[guess]**, already scaled to how lanes have run.

| # | Stage | Ends in | Size | Stop if |
|---|---|---|---|---|
| 1 | **One table for the built-ins.** `IO` and `Files` operations described once (name, wire types, native body, JavaScript body, browser body or refusal, never-waits); the registry entries, shapes, lowering, the three dispatches and `MainRow` read it. No syntax, no behaviour change. Then `Clock.now` and `Env.get` as the first entries | adding an operation is one table row and its fake | 6 to 10 | the table can't express `keysMode`'s state or `readBytes` without special cases in more than a couple of places: then the dispatches differ for a reason and (a) is dearer than it looks |
| 2 | **The declaration.** `host ability`, `@[fake]`, the type rules of §4.1, `main`'s row taken from the declarations, refusals that name the fake, the `audit` listing. `IO` and `Files` are redeclared this way; `IO.simulate` and `Files.simulate` are marked as their fakes | the clock of §5.1 in std; `main: {IO, Clock}` runs everywhere, playground included | 8 to 12 | redeclaring `IO` needs exceptions to the rules (its `Console` record, say): the rules are wrong, fix them before anyone else binds |
| 3 | **Wire values and linked providers.** The wire format with conversions from both value types and checked decoding; `Host.Handle` with release on last reference; the provider crate and C header; `hosts:`; per-ability archives in `build --native`; dynamic loading for `run`. SQLite as the first | the SQLite of §5.1; a program that keeps data across runs | 12 to 20 | the copy and check cost over about 2 µs an operation for small values, or handles can't be released promptly from native code: measure before SQLite goes further |
| 4 | **The server, the program asking.** `Http.Server` over a Rust HTTP library behind a proxy, then workers | `curl localhost:8080/parcels` against `layered.sw` with SQLite | 8 to 12; workers 10 to 20 | microservices.md §6.2's tests |
| 5 | **Process providers and JavaScript modules** for projects, as wanted | a provider in any language; `run --js` with a project's host ability | 4 to 8 each | nobody asks |
| 6 | **Functions the runtime calls; parking** | thousands of waiting requests in one runtime | after microservices.md §6.3's experiment | |

Stage 1 alone is worth doing if everything after it were refused. Stages 1
and 2 together are option (a) done properly, with nothing foreign opened.

### 5.3 What moves

`IO` and `Files` end up declared `host ability` in std, provided by the
table. The registry keeps `IO` only as far as the runners need its reply
types built (`Console`, `FileError`). Natives and pins don't move. D3595 and
D3596 stand. The sentence "Stitchwort has no foreign functions"
(`ability-granularity.md:353`) becomes "foreign code is reachable only
through a host ability named in `main`'s row", which keeps what it was
defending.

## 6. The questions that are Matt's

1. **May a project link its own native provider, or only the compiler's?**
   *Recommend: yes, by a `hosts:` line in the running project's file, listed
   by `audit`.* Cost: such a program's memory safety rests on code we never
   saw, and the provider interface becomes something we must keep stable. Saying no
   means stages 1 and 2 only, plus process providers for everything else: safe, and
   every database driver is then ours to ship or 17 µs away.
2. **Does `main`'s type name each host ability (`{IO, Clock, Sqlite}`), or is
   everything `{IO}` with real handlers written into it?** *Recommend naming
   them.* Cost: long rows on real programs' `main` (set names, D3596, shorten
   them) and a row change when a program starts using the clock. It decides
   stage 2's design and what every binding's "real" side looks like.
3. **Must every host ability come with a fake, refused by the compiler
   otherwise?** *Recommend yes.* Cost: for raw drivers the fake will often
   only refuse, which looks like ceremony; in exchange every refusal can say
   what to write instead and every host ability is usable in a test from its
   first day.
4. **Stage 1 before the first server?** microservices.md leaned to adding the
   server as one more hand-wired built-in first. *Recommend the table first,
   then the server as rows in it.* Cost: 6 to 10 lane-hours before the first
   `curl`; saving: the server isn't wired by hand through twenty-odd files and then
   rewired.

## 7. What the experiments showed

All in [host-abilities/](host-abilities/), release compiler of 23 December.

- **`sidecar.sw` with `sidecar.py`** (run `python3 sidecar.py stitchwort run
  sidecar.sw`). `layered.sw` unchanged but for its header comment and `main` (251 lines
  the same, both tests passing), plus 80 lines: a one-operation `Host` ability interpreted into
  `IO.print` and `IO.readLine`, real handlers for `Parcels` (SQLite), `Courier`
  and `Log` (stamped by the host's clock), and a request loop. Six requests
  give 201, 200, 422, 502, 404, 401 with the structured bodies. It checked on
  the first attempt. Built with `--optimize`: 20,000 bookings, 120,001 host
  calls, 1.99 s. What it showed beyond "it works": the weight's proof had to be
  rebuilt on our side from the row's text, which is §4.1's rule discovered,
  not imposed; the loop had to be `Partial` with handlers inside it; and
  standard output was the protocol, so the program's own messages went to
  standard error.
- **`clock.sw`**: the ability, two fakes, a test and the two laws of §4.7
  check. Leaving `Clock` in `main`'s row gives `E-MAIN-TYPE` with a note that
  already says what to do.
- **A source folder outside the project** is refused (§4.10).

### The same program behind `curl`

[host-abilities/serve.py](host-abilities/serve.py) is the sidecar with a real
socket: it owns the HTTP connection, the JSON on the wire, SQLite in a file
and the clock, and answers one request at a time on localhost; `sidecar.sw`
is the same executable as above. Booking, reading back, a refused weight and
a missing token gave 201, 200, 422 and 401 with the structured bodies, a read
in about 1 ms **[run]**.

## 8. What I couldn't verify

- Web claims marked **[web, summary]** rest on a search summary, not the page.
  All quotations came through a fetcher that extracts text with a small model;
  check any before repeating it. The WASI 0.3 date and Unison's 1.0 and 2.0
  FFI are as their pages were reported to me; I didn't read the release notes
  myself. Whether Koka checks externs' types: nothing found either way. The
  state of Roc's surgical linker: not found.
- The in-process cost of the copy and check (§4.9) is a guess; only the pipe
  was measured, once, on a busy machine.
- Whether `run --js`'s generated code could wait on a promise from a
  JavaScript provider: not read.
- That a total fake always shows answer types can be produced is false for a
  fake that never resumes; §4.7 claims only the weaker thing.
- SQLite's size as its own archive, and how dynamic loading for `run` behaves
  on musl: not looked at.
- The code survey of §2 was done by a search agent; I re-read the registry,
  `MainRow`, the machine's dispatch, `host.rs`, and the quoted lines of the
  proposals and SW-7583, not every line number in the tables.
