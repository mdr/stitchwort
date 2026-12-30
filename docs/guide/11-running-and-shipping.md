# 11. Running and shipping

## Ways to run

| Command | Runs on | Use it for |
|---|---|---|
| `stitchwort run` | native code: types and proofs erased, `main` and everything it reaches compiled to machine code in memory (Cranelift) and run | the default |
| `stitchwort run --machine` | the same program as register code, run by a machine with its own stack | comparing with native code, profiling, and a host that can't run native code |
| `stitchwort run --reference` | the type checker's own evaluator | checking a surprise: it defines what programs mean, and it's much slower |
| `stitchwort run --js` | the program compiled to JavaScript, run with Node (`node` on the `PATH`) | heavy computation |

All of them print the same output and fail the same way, which the repository's tests check on every example program: the reference evaluator is the oracle, and the others are compared with it. `stitchwort test` runs the tests as native code too, and `--machine` and `--reference` choose the other two.

Native code is compiled on the first run, which takes milliseconds for a small program and seconds for a large one, and kept in the project's cache (`.stitchwort/cache/native-code`, beside the checked code), so running the program again compiles nothing until it changes. A very short program may still start a little slower than on the machine; a long one runs several times faster. `--no-cache` compiles everything afresh.

Native code is the default: a plain `stitchwort run` already runs it, so `--native` doesn't make a run faster. It only changes what happens when native code refuses a program. A plain run doesn't stop: it runs the whole program on the machine and says so once, with the reason, on standard error (`warning: running on the machine, not as native code: …`; `--verbose` says more). The same happens when the host won't give native code the large stack it reserves, or when `stitchwort` was built without the `native` feature. `--native` asks for native code and nothing else: if the program or the host can't do it, the run stops with an error and never quietly runs something else. `--verbose` works with or without it, and says on standard error what compiled and what didn't.

A first run after an edit also re-checks the changed code, which takes seconds. To see why a run was slow, use `--verbose`: it prints how long compiling took, and what came from the native code cache. `/usr/bin/time -p`'s `user` figure is CPU time, which a loaded machine doesn't change.

Exit codes: 0 on success; 1 when the program doesn't check, or `main` fails with `Fail`, or returns `ExitStatus.failure` (see [An exit status](#an-exit-status)), or reaches a `?` that isn't written yet; 2 when it fails while running: an `IO` error, or running out of resources (a deep recursion, a huge number). How deep a recursion may go depends on the runner (D3450): native code (the default, and `build`) allows 16 million pending calls, or fewer if a function's frames are so wide that 16 million wouldn't fit the 64 GiB cap on a native stack; `--machine` and `--reference` allow 2 million. So a recursion between the two depths stops with `E-RESOURCE` under `--machine` and carries on natively. The limit is the same on every run of a build, so a program fails at the same depth each time. A native run that recurses to its limit uses memory in proportion to the depth: several GB for a few million pending calls of a hundred bytes or more.

## Finding where the time goes

`stitchwort run --profile` runs the program as usual, then prints on standard error where its time went, one row per definition. It builds the program to a temporary native executable, as `build` does, and runs that under [samply](https://github.com/mstange/samply), a sampling profiler that must be on the `PATH` (`cargo install --locked samply`, or `nix shell nixpkgs#samply`; the repository's dev shell has it). Standard input, output and the program's arguments are passed through as for a plain run. Here is a program that sums primes by trial division:

<!-- snippet: primes.sw -->
```stitchwort
-- Chapter 11: a slow program to profile.
--
--   $ stitchwort run --profile primes.sw

import Std (IO, List)

def isPrime (n: Nat): Bool := n >= 2 && (List.range 2 n).all (d => d * d > n || n % d != 0)

def main(): {IO} () :=
  let primes := (List.range 0 12000).filter isPrime
  IO.print "${primes.length} primes, sum ${primes.sum}"
```

```
$ stitchwort run --profile --profile-top 6 primes.sw
1438 primes, sum 8034435
profile: 1.602 s in the program, 1,602 samples every 1 ms (native code, sampled by samply)
  self %    self s   total %   total s  definition
   50.9%     0.816     50.9%     0.816  Std.List.all
   48.9%     0.783     48.9%     0.783  Std.List.rangeFrom
    0.2%     0.003      0.2%     0.003  (runtime)
    0.0%     0.000     99.8%     1.599  (entry)
    0.0%     0.000     99.8%     1.599  Std.List.filter
```

Read it from the top: the run is nearly all `List.all` and `List.rangeFrom`, which `isPrime` calls: it builds the whole list `2, 3, …, n - 1` for every number it tests, though `all` stops at the first divisor, and on a prime it never stops early. A version that tries divisors only up to the square root, without a list, does far less work.

- **self** is the time spent in the definition's own code, **total** the time with it anywhere on the stack (so it includes what it calls). A recursive definition's time is counted once, however deep it goes. Time spent in the runtime (allocating, a built-in operation such as text or big-number arithmetic) is the self time of the definition that called it; `(runtime)` is time with no definition on the stack, such as starting up. Times are sampled every millisecond, so small numbers are rough, and only time on the CPU counts: a program waiting for input isn't charged for it.
- A lambda is counted under the definition it's written in, with `.λ` after: `isPrime.λ` is the lambda inside `isPrime`. The optimiser's specialised copies of a function (`List.all[empty]` in a native symbol) are counted as the function. A small function the optimiser inlined has no row of its own; its time is its caller's. A tail call replaces its caller's frame, so a definition that ends by calling another isn't on the stack while that one runs.

Where native code can't run the program (a build without native code, or a program that doesn't compile to it), or samply isn't on the `PATH`, `--profile` profiles the program on the machine instead, with a one-line warning saying why (`--verbose` says more). `--native --profile` makes that an error instead.

`stitchwort run --machine --profile` profiles the run on the machine, the bytecode runtime, which also counts each definition's calls exactly; the machine is slower than native code, but its `calls` column says how many times each definition ran. Here is 2020 day 11 of the AoC solutions (`aoc/`), a seating simulation that takes about 2.7 s on the machine:

```
$ stitchwort run --machine --profile --profile-top 8 Aoc.Year2020.Day11.main < inputs/2020/day11.txt
Part 1: 2354
Part 2: 2072
profile: 2.732 s in the program, 1,807 samples every 1 ms
  self %    self s   total %   total s          calls  definition
   59.0%     1.613     59.0%     1.613      9,789,020  Std.List.foldLeft
                                                         called from: Std.List.map 100%, Aoc.Year2020.Day11.main.λ <1%
   10.3%     0.282     90.2%     2.465      1,556,215  Std.List.map
                                                         called from: Aoc.Year2020.Day11.Layout.round 46%, Std.List.flatMap 26%, Std.List.map.λ 13%, others 15%
    9.2%     0.252      9.2%     0.252      1,522,762  Std.List.withIndexFrom
                                                         called from: Std.List.map 98%, Aoc.Year2020.Day11.Layout.round 1%, Aoc.Year2020.Day11.Rule.planFor <1%, others 1%
    8.0%     0.217      8.0%     0.217      1,470,720  Std.List.decEq
                                                         called from: Aoc.Year2020.Day11.Layout.settle 100%
    6.0%     0.163      8.7%     0.237      1,450,449  Aoc.Year2020.Day11.Rule.planFor.λ
                                                         called from: Std.List.map 100%
    1.4%     0.039      1.5%     0.040        143,644  Std.List.filter
    1.0%     0.027      2.4%     0.065        180,926  Std.List.filterMap
    1.0%     0.026     92.7%     2.534            160  Aoc.Year2020.Day11.Layout.settle
  (50 more; --profile-top 0 shows them all)
array copies: none
```

- **calls** is exact: how many times the definition was entered, each step of a loop included. **self** and **total** are as above.
- Under each of the first five rows a line says **who called it**: `called from: Aoc.Year2020.Day11.Layout.round 46%, Std.List.flatMap 26%, Std.List.map.λ 13%, others 15%`, the three callers that entered it most, as shares of its calls (`others` is the rest; a loop's own steps are nobody's call). `Std.List.foldLeft` shows `called from: Std.List.map 100%`, and `Rule.planFor.λ` shows `called from: Std.List.map 100%`: a hot function's callers are right under it, the definitions to change. The counts are exact and cost little (measured: under a few percent of the run).
- Before the array copies, the machine's profile hints the program's own definitions (not `Std.` library functions) called at least 1,000 times from another function on at most 8 distinct first arguments (counting numbers and tags by value, and heap values by pointer identity): ``compute once: `Rules.lookup`: 1,200 calls on 1 value; compute it once (guide: Keeping a derived value)``. A function's calls of itself, including a tail call that replaces its own frame, aren't counted. A method that rebuilds a `Map` from the same record on every call shows up here; see [Keeping a derived value](#keeping-a-derived-value) for the fixes. Native profiles don't count calls, so they have no such hint.
- After the table the machine's profile says how many arrays the run copied, because something else still held the array a `set`, `push` or `pop` changed, and the three definitions that copied the most elements: `array copies: 40 (20,000 elements in all, the largest 500)`, then a line each, `` `Copying.sharing`: 40 copies, 20,000 elements ``. `array copies: none` says every change was in place. A copy is as slow as the array is long, so a definition named here that you thought was O(1) per step is the one to look at (`W-ARRAY-COPY` points at the same line when it can see it). Native profiles don't count copies.

Read it from the top: about three fifths of the run is `List.foldLeft`'s own work, all of it entered from `List.map`, and `List.map` is on the stack for nearly all of the run (90% in total) though only 10% is its own work: the callers say its calls come from `Layout.round` and from `flatMap`, so every round rebuilds the whole grid as a list of lists. `List.decEq` is 8%, all from `Layout.settle` comparing a round's grid with the last to see whether it has settled. Dividing a total by its calls gives the cost of one call: 1.6 s over 9.8 million entries of `foldLeft` is 165 ns.

A run that's too slow to wait for can be stopped: Ctrl-C, or `timeout 30 stitchwort run --profile …`, prints the profile so far. `--profile-top N` shows N rows (25 by default; 0 for all). Profiling the machine slows a run by a few percent; samply adds a second or two after a native run to save its profile. `--js` and `--reference` don't take `--profile`. For more than the table, `samply record` on an executable from `stitchwort build` opens the whole profile in a browser, and the repository's `task profile:native` adds callers, runtime call counts and a split by bytecode instruction.

Profiling one part: `run` (and `build`) start any function of type `() → ()` with abilities among `IO`, `Fail` and `Partial`, not only `main`. Give a day an entry point per part, which reads the input and prints one answer:

```sw
def runPart1 (): {IO, Fail} () :=
  IO.print "${solvePart1 (parseEntries IO.readAll()) |> .orFail "no two entries sum to 2020"}"
```

and profile it alone with `stitchwort run --profile Aoc.Year2020.Day01.runPart1 < inputs/2020/day01.txt`.

## A standalone executable

`stitchwort build FILE` (or a project folder, or a function's full name) writes an executable that runs `main` and needs neither `stitchwort` nor the source. It links with the system's C compiler (`$CC`, or `cc`). `-o` names the executable. Like `run`, it compiles `main` and everything it reaches to native code, so the executable carries no machine; if some of it can't be compiled, `build` writes the machine's executable instead and says so once on standard error. `--native` fails in that case instead (it never falls back to anything else), and `--machine` asks for the machine's executable.

A built program can be left running, as a service is:

- **Its output can be read as a log.** What it prints reaches standard output within a few hundredths of a second, also while it goes on computing or waits, and to a pipe or a file as well as a terminal. (`stitchwort run` holds output until 8 KiB have gathered, the program reads input, or it ends; a signal that ends the run writes what is held first, on every runner, `--js` included.) Keys mode is the exception: there a frame is shown whole at the next read.
- **A signal loses nothing.** SIGTERM (what `docker stop` and `kill` send), Ctrl-C and a hang-up end the program at once, with everything it printed written first; a shell sees status 143, 130 or 129. If standard output is a pipe that is full and nobody reads, the program still ends within about half a second, without the output that didn't fit.
- **Its limits are fixed when it is built**, so it stops at the same point on every run. The depth of recursion is as for `run` (above). The step limit is 10 billion calls in one stretch of code that must end, and a stretch is over at each `IO` operation and each turn of a `Partial` recursion: a loop that runs for ever through `Partial`, as a service's does, never meets it, under `build` or `run`. A constant is computed once, when the program first reads it, so one that is never read uses none of the limit.
- **`STITCHWORT_NATIVE_FRAMES=N`**, set when the program runs, lowers its depth limit to `N` pending calls (it can't raise it; the machine's executable ignores it). The default of 16 million can touch several GB of stack before it is reached, so where memory is limited, in a container say, the system may kill the program first, with no message. With a lower ceiling the program stops with `E-RESOURCE` and names the recursion.

### Making it faster with clang

`stitchwort build --optimize FILE` makes the executable's machine code with [clang](https://clang.llvm.org) instead of Cranelift. The program runs faster and the build takes longer, so it is for an executable you will run a lot:

```
$ stitchwort build --optimize primes.sw
```

It does the same as an ordinary build's: the same output, errors, exit codes and step limit. One thing can differ. clang's functions use less stack, so a program whose frames are too wide for 16 million pending calls (see [Ways to run](#ways-to-run)) may recurse deeper before it stops.

- **You need clang**, a recent one; `gcc` won't do. On a Mac, Xcode's command line tools have it (`xcode-select --install`). `build` uses the `clang` on the `PATH`, or the one the environment variable `STITCHWORT_CLANG` names; linking is still `$CC`'s work. Without a clang that will do, the build stops with an error that says what is missing. It never makes the ordinary executable instead.
- **Build time.** The code is compiled in parts, several at once (`STITCHWORT_JOBS` says how many, by default up to 8), and the parts are kept in the project's cache, so building an unchanged program again is quick. `--verbose` says which clang it used, with what options, and how many parts it compiled.
- It goes with `--native`, which it implies: a program that can't be native code is an error. It doesn't go with `--machine`, `--js` or `--pc-map`. `run` doesn't have it.
- It has been tested on Macs with Apple silicon. Elsewhere it prints a warning that it hasn't been.

## An exit status

`main` may return an `ExitStatus` instead of `()`, and the program then ends with that number: `stitchwort run` on any runner, built executables and the playground (which shows `exit status 3` below the output when it isn't 0) all do. It is the way for a tool to say more than "worked" and "failed": `stitchwort fmt --check` exits 1 when a file would change and 2 when it can't read one.

<!-- snippet: exit-status.sw#main -->
```stitchwort
-- 0: nothing to fix; 1: something to fix; 3: no file named.
def verdict (arguments: List Text): ExitStatus := match arguments with
  | [] => ExitStatus.of 3
  | ["clean", ..rest] => ExitStatus.success
  | _ => ExitStatus.failure

def main(): {IO} ExitStatus :=
  let status := verdict (IO.args ())
  IO.print "exit status ${status}"
  status
```

The program's own arguments go after `--`; what comes before it is for `stitchwort run`:

<!-- output: run exit-status.sw -- clean -->
```text
exit status 0
```

With no argument it prints `exit status 3` and the shell sees 3.

`ExitStatus` holds a number from 0 to 255 (a `Fin 256`): a bigger one means different things on different systems, so `ExitStatus.of 300` is refused when the program is checked, and a number computed at run time goes through `ExitStatus.ofNatCheck`, which gives `None` when it is too big. The library names two statuses, `ExitStatus.success` (0, the only code that means the same everywhere) and `ExitStatus.failure` (1); a program names the others itself. A status is an ordinary value, so tests read it: `(IO.simulate [] program).snd` is the status a program would end with, and `(verdict []).toNat == 3` states it directly. `Fail` that nothing handles is still status 1, and a runtime error is still 2, so a program that returns 2 itself can't be told apart from one that ran out of resources.

## A command line

A program that takes options describes them once with `Args` (a standard library namespace), instead of matching on `IO.args()` by hand. From the description come the parser, the usage line, `--help` and the error messages. Each option is one combinator, and `.and` joins them: the function at the start takes the options' values in the same order and builds the program's own record. Write the function's parameter types; an unannotated lambda there isn't accepted yet.

<!-- snippet: args.sw#spec -->
```stitchwort
type Options = { shout: Bool, times: Nat, names: List Text }

def program: Args.Program := { name = "greet", about = "Greets each person." }

def options: Args.Spec Options :=
  Args.Spec.start ((shout: Bool) (times: Nat) (names: List Text) => ({ shout, times, names }: Options))
    |> .and (Args.flag "shout" (help := "Greet with three exclamation marks."))
    |> .and (Args.option "times" (default := 1) (help := "How often to greet each person."))
    |> .and (Args.arguments "NAME" (atLeast := 1) (help := "Who to greet."))
```

`Args.flag` is a switch, `Args.option` takes a value (`--times 2` or `--times=2`) and falls back to its `default`, `Args.required` and `Args.optional` take one that must or may be left out, `Args.many` one that can be repeated, and `Args.arguments` the plain arguments. Values are read by the `Args.Value` interface, which `Text`, `Nat`, `Int` and `Path` have; `Args.choice` makes one for a type with a finite list of values, read as each shows itself. `--` ends the options, so everything after it is an argument (a file called `-x` is still reachable), and a lone `-` is an argument. `--help` and `-h` print the help. An option that doesn't repeat is an error the second time, never "last one wins".

`Args.run` reads `IO.args()`, calls the program with its options, prints the help for `--help` (exit status 0) and, for a mistake, prints the message, the usage line and where the help is to standard error and exits with status 2 (`Args.misuse`: 2 is the usual code for a command used wrongly, in Bash's builtins, `argparse` and Go's `flag`, and it keeps that apart from 1, a program's own failure). Its program returns `()`, so `main` returns an `ExitStatus`; a program that picks its own statuses uses `Args.runStatus`, whose body returns an `ExitStatus`. Here is the first:

<!-- snippet: args.sw#main -->
```stitchwort
def greet (options: Options): {IO} () := options.names.forEach (name =>
  let line := if options.shout then "Hello, ${name}!!!" else "Hello, ${name}."
  List.replicate options.times line |> .forEach IO.print)

def main(): {IO, Fail} ExitStatus := Args.run program options greet
```

<!-- output: run args.sw -- --shout --times 2 Ada Grace -->
```text
Hello, Ada!!!
Hello, Ada!!!
Hello, Grace!!!
Hello, Grace!!!
```

<!-- output: run args.sw -- --help -->
```text
usage: greet [--shout] [--times N] NAME...
Greets each person.

arguments:
  NAME...     Who to greet.
options:
  --shout     Greet with three exclamation marks.
  --times N   How often to greet each person. (default: 1)
  -h, --help  Show this help.
```

Parsing itself is a pure function of a list of text, `Args.parse program options arguments`, whose result is `Run options`, `Help text` or `Wrong error`, so a command line is tested with plain tests and no `IO`. Each `Args.Error` is a value (`BadValue "--times" "twice" "a whole number"`) and `error.describe` is its message; `Args.problems options` lists a spec's own mistakes, such as a name used twice.

<!-- snippet: args.sw#tests -->
```stitchwort
def parse (arguments: List Text): Args.Outcome Options := Args.parse program options arguments

test "options, in any order, and the defaults" :=
  parse ["Ada", "--times=2", "--shout"] == Run { shout = True, times = 2, names = ["Ada"] }
    && parse ["Ada"] == Run { shout = False, times = 1, names = ["Ada"] }

test "after -- everything is a name" := parse ["--", "--shout"] == Run { shout = False, times = 1, names = ["--shout"] }

test "what is wrong" :=
  parse [] == Wrong (Missing "NAME")
    && parse ["--times", "twice", "Ada"] == Wrong (BadValue "--times" "twice" "a whole number")

test "--help is an outcome, not an effect" := match parse ["--help"] with
  | Help text => text.startsWith "usage: greet [--shout] [--times N] NAME..."
  | _ => False
```

## Exporting to JavaScript and TypeScript

`export` on a definition makes it part of the ES module that `stitchwort build --js` generates, with TypeScript declarations beside it. The rest of the program is compiled too, but only exports are visible:

<!-- snippet: export.sw -->
```stitchwort
-- Chapter 11: exporting functions to JavaScript and TypeScript.
import Std (List, Option, SafeNat, Text)

type Item = { name: Text, pence: Nat, note: Option Text }

type Discount = | NoDiscount | PercentOff (percent: Nat)

-- A `Nat` is a `bigint`, a record a plain object, an `Option` a value or
-- `undefined`, and a variant an object with a `$tag`.
export def total (items: List Item) (discount: Discount): Nat :=
  let full := items.map .pence |> .sum
  match discount with
    | NoDiscount => full
    | PercentOff percent => full - full * percent / 100

-- `SafeNat` is a whole number that fits a JS `number`.
export def count (items: List Item): Option SafeNat := SafeNat.ofNat items.length

-- A proof the caller can't give becomes a check when the function is called.
export def share (pence people: Nat): [auto someone: people ≠ 0] → Nat := pence / people

test "total" := total [{ name = "tea", pence = 250, note = None }] (PercentOff 10) == 225
```

```sh
stitchwort build --js export.sw -o out/      # writes out/export.js and out/export.d.ts
```

The declarations:

<!-- generated: build --js export.sw | export.d.ts -->
```ts
// Generated by stitchwort. Do not edit.

export declare class StitchwortInputError extends Error {}
export declare class StitchwortResourceError extends Error {}
export type Item = { readonly name: string; readonly pence: bigint; readonly note?: string };
export type Discount =
  | { readonly $tag: "NoDiscount" }
  | { readonly $tag: "PercentOff"; readonly percent: bigint };
export declare function total(items: readonly Item[], discount: Discount): bigint;
export declare function count(items: readonly Item[]): number | undefined;
export declare function share(pence: bigint, people: bigint): bigint;
```

How Stitchwort's types cross the boundary:

| Stitchwort | TypeScript |
|---|---|
| `Nat`, `Int` | `bigint` (no limit, like the Stitchwort numbers) |
| `SafeNat`, `SafeInt`, `Float` | `number` |
| `Bool`, `Text`, `Char` | `boolean`, `string`, `string` (one character) |
| `List a` | `readonly a[]` as a parameter, `a[]` in a result |
| `Option a` | `a \| undefined`; in a record, an optional property |
| a record | a plain object with its fields |
| a variant | an object with a `$tag` property naming the constructor, and its fields |
| `Map Text v` | a plain object used as a dictionary |
| a proof | nothing: proofs are erased |

Using the module from JavaScript:

<!-- snippet: use-export.mjs -->
```js
import { total, count, share, StitchwortInputError } from "./export.js";

const basket = [{ name: "tea", pence: 250n }];
console.log(total(basket, { $tag: "PercentOff", percent: 10n }));
console.log(count(basket));

for (const attempt of [() => share(100n, 0n), () => total([{ name: "tea", pence: 250 }], { $tag: "NoDiscount" })]) {
  try {
    attempt();
  } catch (e) {
    console.log(e instanceof StitchwortInputError, e.message);
  }
}
```

<!-- node: export.sw use-export.mjs -->
```text
225n
1
true precondition `people != 0` doesn't hold
true items[0].pence: expected a non-negative bigint
```

Everything that comes in is checked. A value of the wrong shape (a `number` where a `bigint` belongs, a missing field, an unknown `$tag`) is refused with a `StitchwortInputError` naming the path to the problem, rather than producing a wrong answer later. A proof the caller can't supply becomes a check: `share` asks for `people != 0`, so the generated code tests it on each call. Running out of stack, on a very deep recursion or very nested data, is a `StitchwortResourceError`.

This is where theorems pay off most: a function that's exported is called by code the compiler never sees, and a theorem about it ([chapter 10](10-proofs.md#a-specification-and-its-program)) holds for every input that passes the checks.

### Fitting an existing format

Attributes change how a type looks at the boundary, to match a JSON format an app already uses, without changing anything inside Stitchwort:

- `@[js.tag "type"]` on a variant type: the tag property is `type` instead of `$tag`;
- `@[js.name "…"]` on a constructor or a field: its tag value or key;
- `@[js.enum]` on a type whose constructors have no fields: a string union, `"IMPORTANT" | "SLIDE_TEXT"`;
- `@[js.unboxed]` on a one-field record: the field's own value, such as a plain `string` for a `UserId`, while Stitchwort still keeps `UserId`s and `OrderId`s apart;
- `@[js.optional]` on a constructor's `Option` field: an optional property.

The details, and the exact rules for each type, are in [syntax.md](../syntax.md#attributes) (sections Numbers in an `export`, `Option` in an `export`, `Map Text V` in an `export`, Attributes, Microtypes) and DESIGN.md §12. `--source-map` also writes a source map from the generated module to the `.sw` files.

## Performance notes

- **Numbers are unbounded.** `Nat` and `Int` never overflow. In native code and on the machine, a number that fits 64 bits is a machine integer and a bigger one a big integer; in JavaScript every `Nat` and `Int` is a `bigint`.
- **Tail calls are loops.** A function whose recursive call is the last thing it does runs in constant stack everywhere. That matters most in an exported module, which runs on the app's own JavaScript stack: there, a deep non-tail recursion over a long list can run out of stack (a `StitchwortResourceError`), so use an accumulator, as `sumFast` does in [chapter 10](10-proofs.md). Native code and the machine have their own stacks, and `stitchwort run --js` runs the program in a worker with a large one.
- **Proofs cost nothing at run time.** Theorems, proof fields and `auto` proofs are erased. A one-field record is stored as its field.
- **A field read in a lambda runs every time.** `cave.height` inside a lambda is `cave.rows.length`, called on each pass; hoist it into a `let` outside the lambda. In the AoC 2021 day 15 notes, that one `let` took the day's run from 31.7 s to 17.6 s (`aoc/NOTES-2021.md:3676`), and the proofs didn't change. Nothing warns about it, and hoisting by the compiler is parked (SW-1814).
- **Types shaped like `Nat` are numbers.** In native code and on the machine a `Fin n`, and any type of yours with one constructor that stores nothing and one that stores only a value of the type itself (proofs and indices aside), is a machine number, as `Nat` is, rather than a chain of cells. `Fin.toNat` and `Fin.ofNatLt` take constant time there, since the number is already the one they return.
- **Checking can compute.** Tests and `byComputing` proofs run code while checking. That's usually fast, but a proof that needs to compute a lot shows up as slow checking. A declaration still checking after about 7 seconds (250 million evaluation steps) gets a note on standard error, `` note: still checking `Main.t`: over 250,000,000 evaluation steps so far, unfolding `countdown` (each way of checking it stops at 10,000,000,000, so the total may be more) ``, and another each time the steps double; while the check is repeating work after an error (a `match` or `rewrite` tried again without its partial unfold, a pure call tried again as a run), the note says `trying other ways after one failed at FILE:LINE:COL` before the unfolding. A line says so before then too, a second or a few after the first way failed. The error itself is printed only once every way has failed, since one of them may yet succeed; to see it at once, stop the check with Ctrl-C. A way of checking it that takes 10 billion steps is given up; some of the ways tried after one failed have a limit of their own, so the total can be more. If the first way runs out, the declaration fails with `E-RESOURCE`, naming it and the definition it was unfolding. If a way before it found something wrong, that error is reported instead, with a note that another way ran out: the check isn't finished, so the program may be right as it is. If a branch of a `match` checked before it was wrong, the error is that branch's, with a note that another ran out. Either way the rest of the file is checked, a line at the end says `check stopped early`, and the exit code is 3. `STITCHWORT_TIMINGS=1` prints where the time went, declaration by declaration. For a slow run, `stitchwort run --profile` (above).
- **Results are cached.** The check cache and the test cache are keyed by content, so after the first run only what changed is checked and tested again. The standard library's part is shared by all your projects.
- **Checking uses several cores.** `stitchwort check` runs `auto` workers by default (the cores, at most 8, and one per 2 GB of memory); `--jobs 4` (or `-j 4`, or `STITCHWORT_JOBS=4`) asks for four, and `--jobs 1` for one. The workers check a project's namespaces side by side, each namespace once what it imports is done, filling the check cache; then the check runs as usual over what they wrote, so its messages and result are exactly one job's. Only the "still checking" notes can differ: they come in the order things happen, and a namespace that fails is checked by a worker and then again, so its notes can print twice. It helps a cold check of a project with many namespaces that don't import each other; a warm check has nothing to share out. With `--no-cache` the workers' results are kept in memory for the run. Each worker holds what its namespaces import, so memory grows with the jobs. `--recheck`, `--carry-over`, `--only`, `--no-project-cache` and the `--expand` options run one job. `stitchwort rename` uses as many workers when a rename makes many namespaces check again (renaming a function a shared module declares, say), with the same result as one job.
- **`include` is cheap.** A file read with `include "…"` becomes one compact text literal, so a large puzzle input costs no more than a string of the same size.

### Two quiet quadratic traps

Each of these is invisible on a short input, and nothing warns. The self-hosted formatter hit both, and one run over a 3,000-item list took 10.7 s (SW-3819).

**A list's length computed in every step.** `List.length` walks its whole argument, so asking for it again at each step of a walk over the same list makes the walk quadratic: the last step counts all n items and the earlier ones nearly as many. Numbering items is a common place to write it, where `done.length + 1` looks like a free counter:

<!-- snippet: performance.sw#quadratic-length -->
```stitchwort
-- slow: `done.length` walks the whole accumulator at every item
def numberSlow (items: List Nat) (done: List Text): List Text := match items with
  | [] => done.reverse
  | [item, ..rest] => numberSlow rest ["${done.length + 1}. ${item}", ..done]

-- fast: the next number is carried down, so nothing is counted again
def numberFast (items: List Nat) (next: Nat) (done: List Text): List Text := match items with
  | [] => done.reverse
  | [item, ..rest] => numberFast rest (next + 1) ["${next}. ${item}", ..done]
```
 The hint `length-in-loop` (`L-LENGTH-IN-LOOP`) flags the slow form, a length taken of a list the recursion passes on changed or of a `foldLeft`'s accumulator.
Carry the count down as a parameter, as `numberFast` does, or recurse on the list structurally and keep no count at all.

**Text built by interpolation in a loop.** `"${text}n=${item}\n"` makes a new text of the old one plus the item at every step, so each earlier piece is copied again at every later step: about n²/2 pieces' worth of copying for n pieces. Keep the pieces in a list and join them once with `Text.concat`, or `Text.joinWith` for a separator, which makes one text of the total length in one pass:

<!-- snippet: performance.sw#quadratic-text -->
```stitchwort
-- slow: each step copies all the text built so far
def reportSlow (items: List Nat): Text := items.foldLeft "" (text item => "${text}n=${item}\n")

-- fast: collect the lines and join them once
def reportFast (items: List Nat): Text := Text.concat (items.map (item => "n=${item}\n"))
```

A short test hides both traps. Measured with `stitchwort run` (native code, warm cache, `user` time from `/usr/bin/time -p`; a program that only prints takes 0.02 s):

| items | `done.length` each step | a counter carried down | text copied each step | lines joined once |
|---|---|---|---|---|
| 3,000 | 0.07 s | 0.05 s | 0.11 s | 0.05 s |
| 30,000 | 1.45 s | 0.06 s | 6.99 s | 0.06 s |

Ten times the items took about twenty times as long with the length recomputed and sixty times with the text copied, so both grow far faster than the input; the fixed versions hardly change.

### Keeping a derived value

A method is a function call. If it works something out from a field of the record, such as a `Map` built from a list field, it works it out again on every call, even though the record hasn't changed. Called once per item in a loop, the same map is rebuilt at every step. Nothing warns about it; `stitchwort run --profile` (see [Finding where the time goes](#finding-where-the-time-goes)) shows the time in the method and in `Map.fromList`. Here a price list's lookup method builds its map from `entries` on each call, and an order calls it once per item:

<!-- snippet: running-derived.sw#slow -->
```stitchwort
type PriceList = { entries: List (Text, Nat) }

-- slow: builds the whole map on every lookup
def PriceList.lookup (prices: PriceList) (item: Text): Option Nat := (Map.fromList prices.entries).get item

type Order = { items: List Text }

-- slow: one lookup per item, so the map is rebuilt for every item
def Order.total (order: Order) (prices: PriceList): Nat := order.items.filterMap (item => prices.lookup item) |> .sum
```

`prices.lookup item` looks like a property of `prices`, but it is `PriceList.lookup prices item`, and each call builds the map before the lookup.

**Compute it once, outside the loop.** Build the map with a `let` before the walk and pass it in to the function that does the walking. The `let` runs once per order, not once per item:

<!-- snippet: running-derived.sw#let -->
```stitchwort
-- fast: build the map once, then pass it in to the walk over the items
def Order.totalWith (order: Order) (table: Map Text Nat): Nat := order.items.filterMap (item => table.get item) |> .sum

def Order.totalFast (order: Order) (prices: PriceList): Nat :=
  let table := Map.fromList prices.entries
  order.totalWith table
```

**Keep it in the record.** When every caller needs the derived value, store it as a field and build the record through a constructor function that fills it in, so callers can't forget:

<!-- snippet: running-derived.sw#constructor -->
```stitchwort
-- The map is stored in the record, and only the constructor fills it in.
type IndexedPrices = { entries: List (Text, Nat), byName: Map Text Nat }

def IndexedPrices.of (entries: List (Text, Nat)): IndexedPrices := { entries, byName = Map.fromList entries }

-- fast: a read of the stored map
def IndexedPrices.lookup (prices: IndexedPrices) (item: Text): Option Nat := prices.byName.get item
```

Now `prices.lookup item` reads the stored map, built once when the record is built. Make updates through `IndexedPrices.of` too, so `entries` and `byName` stay in step. The map is built even if nothing is looked up, so for a single pass the `let` form does less work.

More: DESIGN.md §12 (the JavaScript contract), [evaluator-speed.md](../evaluator-speed.md), [fast-runtime.md](../proposals/fast-runtime.md), and [publishing.md](../publishing.md) for publishing the playground.

Next: [chapter 12](12-write-a-service.md) puts the pieces together in an HTTP service, tested without a network, run, built and stopped.
