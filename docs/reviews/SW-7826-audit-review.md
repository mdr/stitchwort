# SW-7826 review: the audit reads a handler's clause only for an operation the program names

Reviewed: `lane/SW-7826`, commits 1510a976e7 and 93ff9face5 (`crates/rt/src/lower.rs`
`performed` and `read`, `driver/src/trust.rs`, `driver/src/meanings.rs`, the registry's three
SQL marks, `Net.sw`, `docs/syntax.md`, tests). Read only, from `git show`; the binary is the
branch's release build copied at 13:41 on 24 Dec 2026, before the worktree moved to
`lane/SW-8107`. Baseline: `ver-batch44`, both reading the branch's library.

**Verdict: merge, after two wording edits (findings 1 and 2).** I could not write a program
that performs an operation the audit leaves out: eight programs built to try, five of them
with a file on disk as the witness, and twelve of the repo's example programs, all list what
they do. The argument the code rests on holds as far as I can push it; where it rests on
something outside `read`, that is finding 3. SW-8107 (a host name handed to another
definition) is known and left out here.

## Findings, by cost to a reader of an audit

### 1. `--trust` now says "operations such as these"

The explanation's first sentence was "A program touches the world only through the operations
below, and these are the ones `main` can reach". It is now "only through operations such as
these", which reads as a sample, not the whole list: the one thing the list must not be taken
for. The last sentence says "uses" where the rule is "names". Suggested:

```
1. What the program can do outside itself. A program touches the world only
   through the operations below. One is listed if code that `main` can reach
   performs it, even in a branch it never takes. Of what a handler does, the
   part for one operation of its ability counts only if the program's code
   names that operation:
```

### 2. Two sentences claim more than is true today

- `performed`'s doc: "This must never find less than reading every body of `runs` whole would
  have." It now finds less on purpose. Suggested: "This must never leave out an operation the
  program could perform when run. It finds less than reading every body of `runs` whole only
  by skipping clauses whose operation no code it has read names, and such a clause can't run.
  Lowering finds some definitions by other ways than a name in a body (a text literal's
  expansion, a twin of `bind`, an export's validators), so any of `runs` that following names
  from the entry, with every clause read, doesn't come to is read as a root of its own."
- `docs/syntax.md`: "It errs towards listing, and never lists too little". With SW-8107 open
  that is not yet true. Either land SW-8107 first or say "(but see the definition named apart,
  below)" until it does.

### 3. The roots of the second pass: a gap that nothing can reach today

The first pass follows names with every clause read, and what it doesn't reach becomes a root
of the second. A definition that lowering reaches by a way that is not a name (a `bind` twin
through `runs_as`, an export's validator, a text literal's expansion) and that is *also* named
inside a clause the second pass skips is neither a root nor followed: its body is not read,
though it runs. Today every definition reached those ways is pure (validators decide a
proposition; the twins and the literal's expansion are the runtime's), so nothing it does can
be listed anyway, and I could not build a case. It is an invariant held by the library, not by
`read`: worth one sentence in the doc ("the definitions found those ways perform nothing") and
a test if lowering ever gains a non-name way to an effectful definition.

### 4. Small

- Divergence is no part of the report, before or after: `def main(): {IO, Partial} ()` gets no
  line saying it may not end. Not this lane's; a ticket if the audit should say it.
- `match io.iter_mut().find(…) { Some(_) => {} None => io.push(…) }` is
  `if !io.iter().any(…) { io.push(…) }`.
- The worktree's test binary now belongs to `lane/SW-8107`'s work in progress, so I could not
  run this lane's tests from it (three fail there on that lane's new wording). I ran two of the
  tests' programs through the copied binary instead; they give the lists the tests expect.

## The questions

**An operation's value without its constructor in code that was read.**
- A native: the natives are arithmetic, text, bytes, arrays, crypto and the running of
  abilities (`Effect.bind`, `lift`, `foldComp`, `runPure`); those pass operations on, none
  makes one. The registry knows `Fail`'s `%stop` but no runtime code builds it.
- A literal's expansion, a derived function, an instance, an implicit or default argument: each
  is a definition or a term with the constructor in it, read when reached. Tried: an instance
  holding `Store.save` used through `[auto saver: Saver a]`, a default argument `how := Store.save`,
  `o.map Store.save`: each lists `file.write` and writes the file.
- A cast or an equality proof: two operations' types are different data types, which nothing
  proves equal in closed code.
- `main`'s runner: it handles `IO` and `Fail`, and makes no operation.
- Erased but running: an effectful definition can't return a proposition (`E-UNIVERSE`, "an
  effectful function's result must be a type of data"); one returning a record that holds only
  a proof (`{IO} Seal n`) is read and listed (`IO.printError`, `file.write`), and runs.

**The dispatcher match.** Anything that is not `A.elim` with its implicit prefix and a clause
for every operation is read whole, which can only list more. Clause against constructor order:
an ability declared `zed`, `alpha`, `mid` with the handler's clauses written `alpha`, `mid`,
`zed`, each doing a different thing to the disk: performing `zed` lists `file.write` (and
writes `out-b-zed.txt`), `alpha` lists `file.list`, `mid` lists `file.read`. With a parameter
(`Store (s: Type)`, `save` and `load`): naming `save` lists `file.write` only. A single
operation: same. An operation can't take an implicit parameter (one argument, by the grammar).

**Roots.** Finding 3. Otherwise: a definition named only in a skipped clause is not read, and
can't run unless that clause does. The fixed point works across handlers: an inner handler
whose `keep` clause performs `count` to an outer handler whose `count` clause writes a file,
in a program that names only `keep`, lists `file.write`, and the file is written.

**The five kinds.** `IO`'s own operations and host operations: narrowed, as intended. Natives:
taken from lowering's reach as before, not narrowed. SQL meanings: their own walk over every
body, not narrowed; found through the registry now, and `examples/accept/sql-service.sw` still
reports "1 meaning given to SQL text: heaviest" and its theorems' "rests on the meaning" lines.
Divergence: not reported (finding 4).

**Against the truth.** No switch prints host calls, so the witness is what a run leaves behind
where there is one (a file, a line on standard error) and the source otherwise.

| Program | Baseline lists | Lane lists | What it does |
|---|---|---|---|
| `b-zed`, `b-alpha`, `b-mid` (above) | all four of the disk's | `file.write` / `file.list` / `file.read` | writes the file / prints 14 entries / prints the file's length |
| `c1` nested handlers | four | `file.write` | writes `out-c1.txt` |
| `c2` instance, `c3` default and `map` | four | `file.write` | write their files |
| `d2` result holding a proof | `IO.printError` + four | `IO.printError`, `file.write` | prints, writes |
| `a1` `main` in `{IO, Fail}`, a helper at a failure row | 6 | `IO.print`, `IO.printError`, `file.read` | as listed |
| guide `clock.sw` | 5 | `IO.print`, `clock.now`, `env.get` | names `Clock.now` only |
| guide `files.sw` | 7 | `IO.args`, `IO.print`, `IO.printError`, `file.read` | `tidy`, which writes, is reached only by tests |
| guide `desk.sw` | 19 | 17, without `file.list`, `file.info` | names `Files.read`, `Files.write` |
| guide `net-client.sw` | 10 | `IO.print`, `net.connect`, `net.receive`, `net.send`, `net.close` | names those four |
| guide `net.sw` | 10 | 7, without `net.connect`, `net.finish`, `stop.asked` | names `listen`, `accept`, `receive`, `send`, `close`, `stopListening` |
| guide services (`hello`, `logging`, `routes`, `quotes`, `calling`), `sql-service.sw`, `args.sw` | 14, 14, 14, 15, 15, 17, 3 | the same | `Http.serve` names every listening operation |

**Net.sw.** `Net.real`'s handler and `Net.onHost`'s (which `Net.listenOnly` uses) are the same
33 lines but one: `Net.connect ask, resume => resume (connect ask)` against `resume
(Net.connectOnHost ask)` (diffed). Clause for clause they match.

## What was run

The lane's binary and `ver-batch44` on: `a1`, `b-zed`, `b-alpha`, `b-mid`, `c1`–`c3`, `d1`
(refused), `d2`, `t1`–`t3`, `l1`, `l2` and the twelve examples, in
`/private/tmp/claude-550/s/318779087158/scratchpad/lane-7826-review/`; the probes run with the
lane's binary. No build, no suite, none of the lane's tests (see finding 4).
