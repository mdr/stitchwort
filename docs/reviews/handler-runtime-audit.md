# Does the runtime run handler programs as they are proved? (SW-7940)

24 December 2026, a paper lane on main at `163f823f57`, with batch 28's
compiler. It follows the audit of the night of 23 December
([night-of-23-dec-audit.md](night-of-23-dec-audit.md)), whose largest
uncovered part was the runtime's handler code. No compiler code was changed.
The probe programs, the generator and the comparison script are in
[handler-runtime-audit/](handler-runtime-audit/).

## Verdict

**No runner gave a wrong answer.** Every handler program tried printed the
same on the reference evaluator, the machine with handler removal switched
off (`STITCHWORT_DIRECT=0`), the machine, `run --native`, `run --js`, a built
executable and a `build --optimize` executable, wherever each of them
finished. 16 answers stated as `byComputing` theorems check, so the kernel
agrees with what was printed, and a deliberately wrong one is refused.

What differs between runners is how a run ends when it doesn't finish
normally: a deep handled recursion that the machine refuses and the others
finish, output not yet written when `run --js` is stopped by a signal, and an
exit code. None changes an answer. They are below.

This is evidence, not proof. About 35 minutes: about 85 printed lines of hand-written cases in
20 files, 590 generated programs, and a reading of the conditions the
shortcuts rest on by a second agent, which I spot-checked at five places but
did not repeat. Two conditions rest on "generated code is pure and total"
with no check behind them (C3 and C8 below); the programs aimed at them
passed, but they are where I would look first after any change to the pass.
What wasn't covered is at the end.

## Findings

None is a wrong answer.

### Low

1. **A handled recursion 3 million calls deep finishes everywhere but on the
   machine.** `deep.sw.txt`: `State.run 0 (() => nonTail 3000000)`, a
   recursion that isn't a tail call, under std's state handler.

   | Runner | Result |
   |---|---|
   | reference | stopped by my 6 GB cap (it recurses less deeply; documented) |
   | machine, `STITCHWORT_DIRECT=0` | both lines, 258 MB |
   | machine | first line, then `E-RESOURCE`: "recursed more deeply than allowed ... (1999999 frames pending)", exit 2 |
   | `run --native` | both lines, 2.1 GB |
   | `run --js` | both lines, 649 MB |
   | built executable | both lines, 1.7 GB |
   | `build --optimize` | both lines, 466 MB |

   This is the edge `docs/proposals/handler-removal.md` announces (Q1): with
   the handler removed, the recursion uses the plain call stack and meets its
   limit: 16 million calls natively and 2 million on the machine, which Matt
   accepted (D4112). The machine stopped at 2 million here, and native code
   went through at 3 million. So the same
   program has an answer on five runners and a refusal on one. Not a wrong
   answer: a refusal, with a clear message.

2. **`run --js` loses what was printed before a signal.** `q6.sw.txt` prints
   `before`, then loops for ever. Stopped with SIGTERM after 5 s, with output
   to a file or a pipe: the reference evaluator, the machine and native code
   leave `before`; `run --js` leaves nothing. It keeps prints in a buffer that
   is written before a read, on `write` and before a waiting host operation,
   and its signal handler doesn't write it. With a host operation in between
   (`sig1.sw.txt`, a 30 s `clock.pause` inside a handler) all five runners
   leave the same two lines and nothing after. No node process was left
   behind in either case.

3. **Reaching a `?` ends `run` with exit 1 and a built executable with
   exit 2** (`q3.sw.txt`), with the same `E-UNREACHABLE` message and the same
   output before it. An unknown host operation is exit 2 on all seven
   (`h1.sw.txt`).

### Notes, not findings

- `run` (any runner) writing to a file holds its output until the end, a
  read or a signal it handles; a built executable writes each line as it
  goes. So a run killed outright (SIGKILL, or a memory limit) leaves nothing
  from `run` and everything so far from an executable (`q2`, `q4`, `q5`).
  A service is a built executable, so its log is the safer case.
- A `return` clause takes a name, not a pattern (`| return (a, b) => …` is
  `E-PARSE`), unlike an operation's argument since SW-7602. Perhaps intended.

## The conditions, and how each was tried

"Right only if" conditions read from `crates/rt/src/fusion.rs`,
`direct/handlers.rs`, `direct/handlers/partial.rs` and `lower.rs`. Line
numbers are of main at `163f823f57`. `STITCHWORT_DIRECT_SIZES` confirmed that
the hand probes reach the pass (`a4`: six twins called, among them
`Std.State.run`, the probe's own state handler and the code under a catch).
"All agree" means the seven runners above.

| | The shortcut is right only if … | Enforced by | Tried with | Result |
|---|---|---|---|---|
| C1 | a state handler's `k v s′` becomes a jump only in tail position of the clause | `tail()`, `fusion.rs:405-575` | `after` in `a5`: the resumed result used afterwards, `k` under a lambda, `let rest := k n; st => rest …`; `tells` beside `count` everywhere | all agree |
| C2 | `let r := k v; r s′` is a jump only if `s′` doesn't read `r` | `!s.mentions(0)`, `fusion.rs:445`, `:652` | `a5` `after`, `Desk.total` | all agree; a next state computed from the resumed function itself wasn't written (it needs a recursive type) |
| C3 | a clause that isn't a lambda may be eta-expanded, "since generated code is pure and total" | **no check** (`fusion.rs:54`) | `q1`: a clause that prints before giving its state function, the function applied twice and never; `q5`, `q6`: a clause that loops before giving it | `q1` all agree (`clause 1` printed once, before `made`); `q6`: nothing is printed after `before` on any runner |
| C4 | a lifted match in a clause is inlined only when `k` is an argument, fully applied, and an arm jumps | `fusion.rs:547-563` | `a5` `forked`: pair state taken apart, one clause resuming twice, one never on a branch; `a3` pair and record states; the generator's `pairAsk`, `arrTells` | all agree |
| C5 | under a `Fail`-like row the forward has the elaborator's shape and the state doesn't use the continuation's binder | `final_forward`, `fusion.rs:580`; `lower.rs:1229-1251` | `a5` `underFail`: the initial state comes from an earlier `Fail.need`; `a4` `catches` | all agree |
| C6 | a handler is removed only if its clauses capture nothing and each is a tail resume or an abort | `site` `handlers.rs:1390`, `qualifies` `:1493`, `classify` `:1609` | clauses that resume on one branch only, capture a parameter (`constAsk c`), resume twice | all agree |
| C7 | a use of `k` under a lambda shows in the closure's captures (`mentions`, `:1645`, doesn't look inside) | no separate check | `a2`, `a6`: clauses that return `v => k v …` and store it | all agree |
| C8 | a let read once may move to its use, "the IR is pure" (`movable`, `:2808`; any call is movable) | **no check** beyond the shape | `q2`: a looping call bound before an operation and read in one branch after it; `q4`: a looping call nobody reads; `q3`: a `?`; `a3` `x7`, `x8`: a throw nobody reads; `h1`, `h2`: an unknown host operation nobody reads | the loop always loops before the next operation, the throw is always thrown, the host call always made |
| C9 | an abort carries the state at the raise, and the catch goes on from it | `operation` `:3809`, `caught` `:4078` | `a4` `f1`-`f4` (state changed before a `Fail`, read after the catch, catches in sequence), `n1`, `n2` (three nested catches of one ability that rethrow, seven inputs) | all agree; `f3`, `f4`, `n1`, `n2` also as theorems |
| C10 | an inner handler's forwarding rules cover its row | `forward_rules` `:1993` | `scaleAsk` (performs the ability it handles) inside itself and others; inner handlers in rows of five abilities (generator) | all agree |
| C11 | an inner handler is transparent only if it forwards operations unchanged | `passes_on` `:2013`, `forwards_same` `:2210` | `double` (re-performs each `tell` twice, once after resuming), `scaleAsk` | all agree |
| C12 | a table of direct entries, keyed by a lambda's arity and not its row, never applies a twin under the wrong handler | a typing argument (`:3878`) | `a4` `c1`-`c7`: one closure under two handlers of one ability, a closure made under one handler and run under three others, partial applications, a pure function in a list of effectful ones | all agree; `c4`, `c6` as theorems |
| C13 | the general runtime, called from a twin, starts from the current state and hands it back | `fold` `:3106` | a computation run twice, never, and stored (`a4` `c4`; `a2`) | all agree |
| C14 | around `Partial` code a tick or a call is never dropped or moved | `request` `handlers.rs:3138`, `drop_unread` `:2332` | `q2`, `q4`, `q5`, `q6` | all loop where the reference evaluator loops |
| C15 | the optimiser's second run doesn't touch partial twins (by name, `is_twin_name` `:210`) | not read on the optimiser's side | only through `q2`-`q6` | not tried directly |
| C16 | a value updated in place isn't one a stored resume still holds | the reference-counting pass, not read | `a2`: an array in `State` and a local array across a twice-resumed choice, both handler orders; `a6`: an array as the handler's own state with every paused point resumed again later, by hand and with std's `State` | all agree |
| C17 | past a budget (`MAX_TWINS`, `MAX_TABLE` 250, depth) the pass falls back | `handlers.rs:213-223` | not tried | |

Also from the brief's list: a resume used twice, never, stored and called
later, and called inside another handler (`a1`, `a2` `a6`); handlers of one
ability inside another, and of the same ability (`a4`, `a5` `s1`: `State`
inside `State`); recursion through a handler, tail and not (`a4` `r1`-`r3`,
`deep`); `Throw` and `Fail` crossing handlers in both orders (`a3` `x1`-`x8`);
order of evaluation against order of effects, twelve shapes (`a3` `o1`-`o12`:
operands, named arguments out of order, list, tuple and record literals,
`&&`, `||`, interpolation, `map` then `foldLeft`, unused lets).

`match reify` is a proof form and has no code at run time; it was not probed.

## Generated programs

- **The existing fuzzer** (`crates/cli/tests/extraction/effect_differential.rs`,
  run from batch 28's test binary): 40 fresh batches, seeds 79400000 to
  79400039, 320 programs, agree on the reference evaluator, the machine,
  JavaScript and native code in 63 s.
- **Its reach extended**: 25 of those modules (200 programs), saved with
  `STITCHWORT_EFFECT_FUZZ_DUMP`, also agree on the machine with
  `STITCHWORT_DIRECT=0`, a built executable and `build --optimize`, none of
  which the fuzzer runs.
- **A second, small generator** (`gen.py.txt`) for what the fuzzer doesn't
  make: std's `State` and `Throw` beside three abilities of its own, handlers
  whose state is a pair taken apart or an array, effectful functions kept as
  values, catches and inner handlers nested three deep, six random handler
  orders per program. 45 files, 270 handled runs: all agree on the reference
  evaluator, the machine with and without handler removal, native code,
  JavaScript and `--optimize`. About 15 minutes of machine time, rather more
  than the 10 asked for. 53 of the 270 lines hold a `None` (a throw that
  ended the branch), so not all are deep.

## `IO.host` and `Host.Wire`

By reading (a second agent's, with file and line) and four programs.

- **Can an answer be read as another operation's?** No route found. The call
  is synchronous on every runner: `crates/driver/src/run.rs:931-950`,
  `crates/rt/src/run.rs:1268-1291` and `crates/js/src/run.rs:924-931` each
  perform the operation and apply the continuation to its answer at once.
  There is no queue, id or pipelining; the machine's one `waiting` slot is
  for reads of input only. A twice-resumed computation performs a host
  operation after the choice once per branch, and one before it once (`h3`,
  all agree). The table's own comment (`host/table.rs:128-134`) says waiting
  operations will later be "requests answered later": that is when this
  question needs asking again.
- **Can an answer be lost?** A handler can't swallow `IO`. A host call
  nobody reads is still made, between the right prints, on all seven
  (`h1`, `h2`); std relies on that (`Clock.sw:94`).
- **After its handler is gone?** The real `IO` has no handler frame, and a
  stored resume can't leave a row with `IO`. Under `IO.simulate` every host
  operation answers `Absent` (`h4`, all agree).
- **A signal in the middle** of a host operation: `sig1`, above. All runners
  keep what was printed before it. Not tried: a signal during a file or
  socket write.
- **Differences in how runners treat a bad call**, read and not run:
  JavaScript looks the name up before decoding the argument, the others
  decode first, so an unknown name with an argument nested 129 deep gives
  different messages; JavaScript refuses a program that mentions a socket
  operation when it is built (`E-JS-HOST`), the others when it runs.

## What wasn't covered

- The reading of the conditions was one pass by a second agent, about a
  minute and a half of it; `T::caught`, `T::forwarding`, `partial::fuse`,
  the optimiser (`opt.rs`) and the reference-counting pass were not read.
  `effects.rs` was only searched.
- C15 and C17: the second optimiser run over partial twins, and the budgets.
- Whether `run --js` goes through the same handler-removal pass as the
  machine was not established; it agreed on everything.
- Programs with input (`readLine`), the terminal, files and sockets under
  handlers; `Emit`, `Each`, `Parse` and `Recall` from std as the handled
  abilities (the generator uses `State` and `Throw`).
- A resume stored in the handler's own state (it needs a recursive type).
- Large programs: nothing over about 100 lines; AoC and the roguelike were
  not compared across runners here.
- The playground (`crates/web`).

## Programs worth keeping as tests

All pass on every runner and none is in a test today, as far as I could see.
Expected output is beside each (`*.expected.txt`, the reference evaluator's).

| Files | Should go to |
|---|---|
| `a1`-`a6` | a case each of an every-runner test in `crates/cli/tests/running/effect_runtime.rs`, and of `optimized_programs_do_what_cranelifts_do` in `running/optimize.rs` (`a2` and `a6`, arrays against stored resumes, first) |
| `th1`, `th4` | `examples/accept`, as `byComputing` facts about handler stacks |
| `q1` | `crates/rt/tests/state_match.rs` or the running tests: a clause that prints before its state function |
| `q2`, `q4`, `q6` | a running test with a step limit in place of the timeout: the loop is reached before the next print |
| `h1`-`h4`, `sig1` | `crates/cli/tests/running/host.rs` |
| `deep` | beside `empty_row_non_tail_handlers_keep_the_stack_limit`, once finding 1 is decided |
| `gen.py.txt` | its shapes (std `State` and `Throw`, pair and array states, closures as values) as new kinds in `effect_differential.rs`, with `STITCHWORT_DIRECT=0` and `--optimize` as further backends |
