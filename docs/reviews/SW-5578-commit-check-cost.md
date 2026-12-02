# SW-5578: what checking at commit time costs

Step 1 of D3877 (Matt, 2 Dec 2026: "Measure cost per commit to see if we can
afford it"). Nothing is switched on; the hooks, `flake.nix` and the board
are untouched. Measured 2 Dec 2026 on Speedwell, a lane worktree with a
release binary built once from `main` at 7e7ee4cb3 (`task build`, 40 s with
kache), `STITCHWORT_JOBS=2`, `nice -n 19`, other lanes running (5-minute load
6 to 13 throughout).

## What was timed

For each real commit, the namespaces its `.sw` files own (what hook (a) would
pass to `stitchwort check`; a std file is `check --std --std-dir ... FILE`; an
example file is the file itself, run from `examples/accept`):

- **warm:** check out the commit's parent, check once, check out the commit,
  time `check` with the same `--cache-dir` (kept across the whole run, so std
  and unrelated project entries were already cached, as in a lane that has
  been checking all day);
- **cold:** the same command with `--no-cache`, which also re-checks std.

Comparison of the target's own files only; dependents were not checked.

## Results (seconds; load is the 5-minute average at the start)

| Kind | Commit | Namespaces checked | Warm s | Cold s | Load |
|---|---|---|---|---|---|
| AoC | 21c3bdc83 (2026 day 2 Spec) | `Aoc.Year2026.Day02.Spec` | 0.6 | 5.2 | 11.9 |
| AoC | 52a2c5502 (2018 day 3, 4 files) | `Aoc.Year2018.Day03` (covers `.Proofs`) | 3.2 | 9.5 | 12.0 |
| AoC | cb0142d30 (2025 day 8, 3 files) | `Aoc.Year2025.Day08` | 1.0 | 6.1 | 13.2 |
| AoC | 7d9d680c2 (2018 day 5 React) | `Aoc.Year2018.Day05.Proofs` | 0.5 | 4.9 | 12.9 |
| std | e5a21c5cf (Bag.sw) | `--std Bag/Bag.sw` | 4.9 | 4.5 | 12.7 |
| std | b22ba856e (Permutations, Nat/Arith) | `--std List/Permutations.sw Nat/Arith.sw` | 2.5 | 2.2 | 12.4 |
| std | 9ac79c5bd (Bool, Nat/Arith, Text) | `--std Bool/Bool.sw Nat/Arith.sw Text/Text.sw` | 2.5 | 2.2 | 12.4 |
| example file | 3087551b1 (bag.sw, abstract-bag-closed.sw) | the two files | 0.7 | 9.7 | 12.3 |
| example file | af0a05922 (eta-implicit-from-arguments.sw) | the file | 9.1 | 8.5 | 12.4 |
| example project | 221bc2802 (cost-pilot, a new project) | `CostPilot.Lists CostPilot.Texts` | n/a (new) | 2.4 | 12.3 |
| tools/fmt | af0a05922 (FollowsBase.sw) | `Syntax.FollowsBase` | 2.4 | 19.3 | 11.8 |
| tools/fmt | 939f4122f (FollowsStatements.sw; same commit edited 14 std files) | `Syntax.FollowsStatements` | 30.1 | 30.2 | 10.7 |
| tools/fmt | a8f5f07c9 (JoinProofs, Driver1, GoodItemProofs) | `Fmt.JoinProofs Fmt.Tests Syntax.GoodItemProofs` | 18.5 | 28.0 | 8.8 |
| tools/fmt | a8f5f07c9 (also Lexer.sw, Token.sw, owned by `Syntax`) | `Syntax Fmt.JoinProofs Fmt.Tests` | 53.2 | 63.7 | 8.1 |
| games/rogue | HEAD 7e7ee4cb3, comment appended to Tests/Generate.sw | `Rogue.Tests` | 1.2 | 6.0 | 4.6 |
| games/rogue | HEAD, comment appended to Turn.sw | `Rogue` | 0.5 | 6.1 | 4.6 |

Per kind (warm / cold, median and worst):

| Kind | n | Warm median | Warm worst | Cold median | Cold worst |
|---|---|---|---|---|---|
| AoC day | 4 | 0.8 | 3.2 | 5.7 | 9.5 |
| std file | 3 | 2.5 | 4.9 | 2.2 | 4.5 |
| example file | 2 | 4.9 | 9.1 | 9.1 | 9.7 |
| example project | 1 | n/a | n/a | 2.4 | 2.4 |
| tools/fmt | 4 | 24.3 | 53.2 | 29.1 | 63.7 |
| games/rogue | 2 | 0.9 | 1.2 | 6.1 | 6.1 |

Hook (b), `cargo check -p <the crates the merge's Rust changed>` in this
worktree's `target` (debug profile, kache on), merge commits of 29 Nov to
2 Dec:

| Merge | Crates | s | Note |
|---|---|---|---|
| 25a21a01e (SW-5517) | `stitchwort-cli` | 25.7 | first run in the worktree: cold |
| a6a537464 (SW-5574) | `stitchwort-elab` | 13.3 | |
| 55eda57f8 (SW-5559) | `-driver -elab -lsp` | 16.6 | failed: E0063, `nav::Symbol` missing field `written`, `crates/driver/src/nav.rs:539` (a real break on `main`) |
| 03e7e463f (SW-5563) | `-core -driver` | 19.6, then 1.6 | the second is a repeat with nothing changed |

## Caveats

- The binary is newer than the commits. Commits from before 1 Dec (the
  fmt commits c5a2297f1, 82ae9ee2e, and the roguelike f5e08badc, 5ac854682,
  e4eefd977) aborted at once with `internal error: the prelude doesn't
  declare what the compiler needs: Function.compose`, because the run-time
  std was older than the binary. The rows above use commits it could read, and
  the roguelike was timed at HEAD with an appended comment. A comment edit
  hashes the same declarations, so those two warm figures are lower than a
  real edit would give.
- The std rows are the same warm and cold (`--std` rechecks the named file in
  full either way), and a std edit that others depend on is not rechecked
  here (dependents are out of scope).
- 939f4122f's warm figure equals its cold one because the same commit changed
  14 std files, which invalidates every cached entry above them.
- The load was 6 to 13 (other lanes running); on an idle machine every
  figure would be lower.

## Recommendation

- **(a) pre-commit check is affordable for AoC, std, example files, example
  projects and games/rogue**: warm under 5 s (median 1 to 2.5 s), cold at most
  10 s. A lane's cache is normally warm for these.
- **tools/fmt is the exception**: warm 2 to 53 s, cold 19 to 64 s, and the
  upper end comes from how the namespaces are chosen. A file in namespace
  `Syntax` or `Fmt` owns everything under it (the whole project), so a one-file
  edit costs a minute. Pass the staged files themselves (`check` takes `.sw`
  files, but runs them with one job) or only the namespaces that are exactly a
  file's own, not their children, for tools/fmt, or accept up to about a
  minute there.
- **Limits to build in:** skip with a warning when no release binary exists
  (as `dev/hooks/stitchwort-fmt-check` does) and when the binary is older
  than the std (the `Function.compose` failure above is a refusal that is not
  the commit's fault); cap the whole hook at about 90 s with `timeout` and let
  the commit through, with a warning, when it is hit; use `STITCHWORT_JOBS=2`;
  never `--no-cache`; open holes are warnings, so the default is right.
- **(b) pre-merge-commit `cargo check -p <crates>` is affordable**: 13 to 26 s
  with a cold per-worktree `target` (kache), under 2 s when nothing changed. It
  found a real break at 55eda57f8, which is evidence for it. Cap at 90 s too.
  Run it only when the merge touches `crates/**/*.rs`.

## Step 2: what was built and measured (D3879)

`dev/hooks/stitchwort-check` (pre-commit) and `dev/hooks/cargo-check-merge`
(`pre-merge-commit`, and `pre-commit` for a conflicted merge, which git runs
instead), declared in `flake.nix`; the rules are in `docs/workflow.md`, "Pre-commit
hook". Real commits and merges in the lane worktree (git's own hook run, whole
`git commit` or `git merge` wall time, load 4 to 7):

| Case | Result | Time s |
|---|---|---|
| AoC proof file with `1 = 2 := byComputing` | refused, error printed | 0.8 |
| same file with a hole `:= ?` | passed (aoc's `open-goals: error` exits 1; the hook lets goals-only output through) | 0.8 |
| std `Bag/Bag.sw` with a false theorem | refused (`E-STD-BROKEN`, `E-REFL`) | 5.6 |
| same with a true theorem | passed | 5.6 |
| `examples/accept/bag.sw`, false then true | refused, passed | 6.4, 0.6 |
| `examples/projects/accept/cost-pilot` `Lists.sw`, false then true | refused, passed | 1.9, 0.6 |
| tools/fmt `Syntax/FollowsBase.sw` (namespace `Syntax.FollowsBase`) | passed | 3.5 (first), 4.1 |
| tools/fmt `Syntax/Lexer.sw` (namespace `Syntax`, so the project) | passed | 62.9 |
| tools/fmt `Fmt/Rules.sw` (namespace `Fmt`) | passed | 79.6 |
| clean merge whose Rust doesn't compile (`crates/host`) | refused, 3.2 s, cargo's errors printed | 3.2 |
| clean merge of a docs-only branch | passed, nothing run | 0.2 |
| conflicted merge, resolved to a duplicate definition | refused at the pre-commit stage | 0.8 |
| the same, resolved correctly | passed | 0.7 |

Limits found:

- A namespace argument always includes the namespaces under it, so a file in
  tools/fmt's `Syntax` or `Fmt` costs 60 to 80 s, inside the 90 s cap. `check`
  has no "this namespace only" option, and a file argument misreports a file that
  uses its namespace's other files (`needs import Syntax (..)`), so it can't stand
  in for it. A "this namespace only" flag in `check` would remove the case.
- prek at the `pre-merge-commit` stage and `MERGE_HEAD`: git hasn't written
  `MERGE_HEAD` yet for a clean merge, so the script can't require it there
  (a first version did and passed a broken merge); only the pre-commit
  hook does.
- Both hooks are `verbose`, so every commit prints "cargo check (merge) ...
  Passed" (0.03 s when it isn't a merge).
