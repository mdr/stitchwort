# SW-7127 review: remembering short names that resolve to nothing

Reviewer: Opus paper lane, 16 Dec 2026. Branch `lane/SW-7127` (18087b5dc,
2ad6edd7e), against the base at 0537d871f.

**Verdict: drop.** The cache is sound as far as I can find, and it does
what it says on the pathological probe (l3000: 3.46 → 2.46 s user CPU,
measured here). On ordinary code it changes user CPU by 0.1 to 2.7%,
inside the run-to-run noise, under the 3% bar the brief set. The
remaining cost on long `let` blocks is the effects pre-pass walking every
later `let` at each `let`; SW-7126's proposal (effects memo across inert
lets) goes at that cause, and would make this cache redundant for its one
measured case.

## The change

`Scope` gains `misses`: four sets of short names (one per
`(followers, imports)` flag pair) that `resolve_short_in` found to resolve
to nothing, valid while a stamp matches. The stamp holds a version of each
`Logged` table the lookup reads (`entries`, `followers`, `std_root`;
`Logged::version` bumps on every insert, retain, remove, update and
`undo_to`, never going back), an `imports_epoch` for the plain import
maps (bumped by 2 in `take_imports`, `restore_imports`, `clear_imports`;
by 1 either side of `add_imports_noting`, so odd while they change), the
current file, the module root, `loading_prelude` and `loading`. The cache
is bypassed while the check cache records reads (`reads::on()`), while
`core_only` is set, while the epoch is odd, and not filled for a name that
has followers when followers are asked.

## 1. Soundness

### What `resolve_short_in` reads, and what covers each

| Input | Where read | Covered by |
|---|---|---|
| `entries` (incl. `Global::Pending` values) | `entry`, `get` at every level | `entries.version()` |
| `loading` (hides the loading file's `Pending` entries) | `is_hidden` | stamp `loading` |
| `core_only` | `is_hidden` | bypass |
| `followers` | `followed()` at every level | `followers.version()`; also not filled when `followers.get(x)` is some |
| `std_root` | Module (prelude loading), Default | `std_root.version()` |
| `imports[file]`, `renamed[file]`, `wildcards[file]` | Import, Wildcard | `imports_epoch` |
| current file | `current_file()` (`unit.module.file`/`item`) | stamp `file` |
| module root | `root()` (`unit.namespace_root`, or `Std.` while the prelude loads) | stamp `root` |
| `unit.loading_prelude` | Module, Default | stamp `loading_prelude` |
| `PRELUDE` | Default | constant |
| `visible_as` / `visible_as_named` (a nested `resolve_short`) | only through `followed()` | only reached when `followers.get(x)` is some, which is never cached |
| `qualifiers`, `extenders`, `namespaces`, `members`, `extensions` | not read by `resolve_short_in` | n/a |

Mutations checked:

- **`Logged` tables:** every `&mut self` method (`insert`, and through it
  `insert_absent` and `add`; `retain`; `remove` when a row goes; `update`;
  `undo_to`) bumps `version`. `set_generation` changes only the undo log.
  No code replaces `entries`, `followers` or `std_root` wholesale (which
  would reset a version to 0); replacing the whole `Scope` replaces
  `misses` with it.
- **Import maps:** the only writes are in `add_imports_noting` (lines
  ~3899-3925) and `add_wildcard` (called only from there), both inside the
  odd-epoch bracket in `add_imports`; `take_imports`, `restore_imports`,
  `clear_imports`; and `Scope::rewind`, which goes through
  `restore_imports`. A nested library load during `add_imports`
  (take → inner add → restore) keeps the epoch monotonic, so the inner
  file's lookups stamp a value no other state shares, and the outer stays
  odd after the restore.
- **`unit` fields** (`namespace_root`, `loading_prelude`, the module's
  file and item) are compared by value each lookup, so a change by any
  path is seen.
- **The language server** rewinds through `Journal::rewind` →
  `Scope::undo_to` (bumps every logged table) and `Scope::rewind` (bumps
  the epoch), so a re-check after an edit starts with the set emptied.
- **No `open`, local `export` or section construct** changes resolution
  inside a file: the file's `namespace` line is the module root, and
  locals (including `let`s and local `def`s) are resolved before
  `resolve_short_in` is reached.

### Side effects a remembered miss skips

`resolve_short_in` notes reads (bypassed while recording) and marks import
items used (`use_import`). A miss marks an item only through a row of the
Import level whose key `entry` hides, or through followers. Import rows
are only added for keys `get` sees at the time (others become qualifiers),
and hiding one later needs `loading`, `core_only` or `entries` to change,
all in the stamp or bypassed; the followers case isn't cached. So within
one stamp a cached miss would have marked nothing. Not blocking, but the
argument is non-local: a comment at `remember_miss` saying so would keep
the next change to the Import level honest.

### Probes (both binaries, `--no-cache`)

In `/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/r7127/`:

- `p1/a.sw` (single file): forward references, mutual recursion through a
  `match`, a constructor used before its type, `let` names that shadow
  and are shadowed by globals, a `let` calling a global declared after
  it. Both: `checked a.sw`, `run` prints `5 9 9 5 4`.
- `p2/` (three-namespace project): named, renamed (`three as tri`),
  wildcard (`(..)`) and repeated imports; a `let` named like an imported
  function; a name defined after its use; an unknown name and a name
  only reachable by its alias. Diagnostics identical byte for byte
  (`E-UNKNOWN-NAME` for `nosuch`, and for `three` with the "imports it as
  `tri`" note). After fixing those, `check --no-cache`, `check` twice
  (record, then replay) and `lint` agree.

I could not make a stale miss; by the table above I don't think one can
be made through any current path.

### Should-fix (if it were kept)

- `undo_to` bumps `version` even when nothing is undone, and
  `Scope::rewind` bumps the epoch even when the imports are unchanged;
  every elaborator rewind therefore empties the set. Harmless for
  soundness, but it throws the cache away more often than it needs to
  (bump only when `undone > 0`).
- Every lookup, hits included, now pays a `RefCell` borrow, an 8-field
  stamp comparison (a string compare of the root) and a hash of the name
  before the level walk. On ordinary code this roughly cancels what the
  misses save (numbers below).
- The comment on `use_import` above.

## 2. Value

`check --no-cache`, `STITCHWORT_JOBS=2`, `nice -n 15`, user CPU from
`/usr/bin/time -p`, 3 runs each, base and lane alternating. Base: main's
release binary (built 17:22, includes SW-7120, not SW-7122); lane: the
worktree's release binary (17:35). Machine load 27 to 35 throughout.

| Target | base mean (min) | lane mean (min) | change (mean) |
|---|---|---|---|
| `Aoc.Year2026.Day05` | 8.89 (8.72) | 8.77 (8.69) | −1.3% |
| `Aoc.Year2026.Day04` | 19.92 (19.27) | 19.75 (19.36) | −0.9% |
| `Aoc.Year2026.Day09` | 60.04 (56.40) | 58.08 (56.32) | −3.3% (min −0.1%) |
| std `Map/Map.sw` | 5.23 (5.10) | 5.09 (4.84) | −2.7% |
| std `List/SortLemmas.sw` | 2.52 (2.48) | 2.46 (2.45) | −2.4% |
| l3000 probe (1 run) | 3.46 | 2.46 | −29% |

Day09's mean is pulled by one slow first base run (64.5 s); its best
runs are equal. Every ordinary target is within noise and under 3%. The
gain also applies only where the check cache isn't recording reads
(`--no-cache`, single files, `check --std`): a normal project check with
the cache bypasses it.

Caveat: the lane binary is 3.5 MB larger than main's; I could not tell
whether it was built with test features unified (`test-bypass` adds
counting in `work_counts` and core). If it was, the lane numbers are
slightly pessimistic, but not enough to move ordinary code past 3%.

## Recommendation

Drop. If long `let` blocks matter, take SW-7126's route (stop the
pre-pass asking about every later `let` at each `let`) rather than
caching the answers. The `nesting` test's new `name_lookups` bound and the
`work_counts` counter go with the change.
