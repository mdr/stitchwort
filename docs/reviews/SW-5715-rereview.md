# SW-5715 (cast stops) re-review: commit 12af14578

Reviewed 3 Dec 2026, read-only, against the lane's release binary in
`.claude/worktrees/SW-5715`. Scope: the second commit only.

## Verdict: merge

No wrong value escaped in 26 hole-carrying probes on four runtimes, and the over-stopping the
first review found is gone. No fixes required. Two small follow-ups are listed at the end.

## 1. Can a hole's proof now reach a cast and print a wrong value?

I found no way, by reading or by running.

### By reading

The new gate is sound if "the program" (the entry points and everything `assumption::mentions`
reaches from them) contains every definition a runtime can run.

- **`mentions` covers what runs.** For a definition it walks the type, body, run body,
  validators and `unfolding` list; for a data type its parameters, indices, fields and
  validators (`crates/core/src/assumption.rs:154`). Because types are included, the set is a
  superset of what the lowerers reach through bodies and run bodies.
- **The program is closed under calls.** A program definition only calls definitions it
  mentions, which are in the program. So the calls now skipped (from a definition outside the
  program) come from code that is never run. Dropping their taint loses nothing.
- **Dictionaries, constants, handlers and local functions are ordinary mentions.** An instance
  the checker chose, a constant, a handler clause and a lifted local function all appear as
  `Term::Def` in the caller's elaborated body. The runtime has no by-name lookup that bypasses
  them.
- **Entry points are passed at every site that sets stops.** `lower_fast` and the reference run
  use `main_roots(main)` (`run.rs:567`, `run.rs:701`); the JS program uses `main_roots`
  (`driver.rs:1716`); `extract` and `audit_tailrec` use every export; `extract_namespace` uses
  the exports it builds. `extract` generates only exports, so export roots match what it emits.
- **A theorem chain still reaches the hole.** `mentions` doesn't walk a stated theorem's proof,
  but a cache entry is written only when nothing in it relied on an assumption (invariant W),
  so a theorem that relies on a hole is never stated from the cache. Confirmed by running
  (`far`, below, cold and warm).
- **`matched` counts only program definitions** (`running`). A `case` a runtime copies comes
  from a definition it runs, so this loses nothing.
- **`note` keeps an assumption found on any walk.** This only adds stops.
- **The test runner is unchanged by this commit.** `test_run.rs` isn't in the diff, and it
  never calls `register_goal_messages`, so tests have no stops and need no entry points. A test
  that computes with a proof and relies on a hole is not run at all, as before (probe below).

### By running

All in `/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/sw-5715-review/p1/src/Probe/`.
Each entry would print `a` or `b` if a cast along a hole ran. Every one stopped with
`[E-UNREACHABLE] reached `?``, exit 1, on native, `--machine`, `--reference` and `--js`.

- **The first review's 15 probes** (`B.sw`: `ho`, `hoValue`, `mapped`, `rec`, `letBound`,
  `boxed`, `boxedS`, `flipped`, `wrapped`, `viaToEq`, `viaToSame`, `fnField`; `C.sw`: `mapped`,
  `wrapRun`, `mutual`): all still stop, with empty stdout.
- **New probes** (`D.sw`, with `Lem.sw`):

  | Entry | Shape | Result |
  |---|---|---|
  | `chained` | cast along a theorem two theorems from the hole | stops |
  | `far` | the same, with the hole in another namespace; run cold and warm | stops, names `far0` in `Lem.sw` |
  | `farS` | indexed match along a cross-namespace chain | stops |
  | `viaConst` | the cast in a constant | stops |
  | `viaInst` | the cast in a `Show` instance the checker picked for `"${…}"` | stops |
  | `viaHandler` | the cast in an ability handler's clause | stops, names `sameNB` |
  | `viaLocal` | the cast in a local `let` function | stops |
  | `mixed` | two sound casts and a `Map` call, then a cast along the hole | prints `4`, `5`, `1`, then stops |

- **`stitchwort test Probe.D`**: a test that casts along `natIsBool` reports
  `not run (it computes with a proof, and relies on `natIsBool`'s goal …)`.
- **The lane's tests**: `a_hole_the_program_never_uses_stops_no_cast`,
  `a_cast_through_a_definition_or_by_a_match_stops_the_run` and
  `a_cast_along_a_hole_stops_the_run_where_it_is_reached` pass (3 of 3, 44 s, `tools` binary).

Not tried: a derived instance (I know no way to put a cast in one), a built native executable
(by reading it goes through `lower_fast`, the same roots as `run`), and a JS export with a
proof parameter called from JavaScript.

## 2. Is it right that `soundM` and `soundWrap` now run?

Yes. Both print `4` on all four runtimes, and that is correct.

- `soundM` is `carry sameNN 4` and `soundWrap` is `wrap sameNN 4`. `sameNN: Same Nat Nat` is
  proved by `Here`. Each program reaches `carry`, `wrap` and `sameNN`, and no assumption, so
  `CastStops::of` returns `None`.
- The callers that pass `carry` a hole (`boxedS`, `flipped`, `wrapped`, `viaToSame`) are other
  entry points in the same file. They aren't in these programs and never run in them.
- Each of those callers, run as its own program, still stops (the table above).
- `mixed` shows the finer case too: in a program that does rely on a hole, the sound
  `carry sameNN 5` runs and only the cast along the hole stops.

## 3. Can a normal definition trip `overflowed` through `peel`?

Not that I could find.

- **Bodies:** `Def::arity` is defined as the number of leading lambdas of the submitted body,
  so `peel(body, arity)` succeeds by construction.
- **Run bodies:** `run_body_shape` (`crates/core/src/check.rs`) refuses a run body unless
  `body.count_lams() == def.arity`. Both `set_run_body` and `admit_trusted_run_body` call it.
- **By running:** the walk covers every loaded definition, so one that failed to peel would
  stop every cast in any program relying on a hole. `mixed` loads the prelude plus `List`,
  `Show`, `Map`, `Set`, `Array`, `Int` and `Text`, relies on a hole, and its sound casts run on
  all four runtimes. So nothing loaded there trips it.
- **What I didn't verify:** that the term `set_run_body` stores after checking keeps the lambda
  count it checked before. `mixed` covers it for the std it loads, not for all of std.

If it ever did trip, the failure is safe: every cast stops, naming a hole. No wrong value.

## Follow-ups (not blocking)

1. A unit test that `CastStops::of` over all of std, with one assumption as a root, doesn't end
   `overflowed`. It would catch a std definition whose body or run body doesn't peel, which
   today would show only as every cast stopping in programs with a hole.
2. A JS export probe: an exported function with a proof parameter, built with a hole elsewhere
   in the export set, called from Node.

## Working friction

- The brief said "rerun your earlier p1 probes", and the earlier `runall.sh` and probe files
  were still in the review folder. That saved most of the time; nothing lost.
- `runall.sh` trims the stop line to 40 characters, so it doesn't show which hole was named. I
  ran two entries by hand to read the name. About a minute; a wider cut in the script would fix
  it.
- The one-test-command limit was fine for this scope.
