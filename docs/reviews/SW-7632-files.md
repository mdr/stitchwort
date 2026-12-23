# Review: `Files` leaves `main`'s row (SW-7632)

Reviewed: `git diff main...lane/SW-7632` at eaab20821c (40 files, +622 −581),
by reading and by running programs with the lane's own compiler and std
(copied to scratch), on the machine, `--native` and `--reference`. A paper
review: no cargo builds or cargo tests were run, the formatter was not rerun
over the repository, and the playground was judged from the code only.

**Verdict: merge.** Nothing found that is wrong in the trusted Rust, the
handler or the removal. One documentation claim is now false and should be
fixed in the same batch (finding 1); the rest can follow.

## Fix with the merge

1. **Two sentences say `{IO}` code can't touch files; it now can.**
   `crates/elab/src/std/Files/Files.sw:3-4` ("code that says only `{IO}`
   can't") and `docs/guide/08-abilities.md:512` ("a function whose row says
   `{IO}` can't touch a file"). Seen: a program with only `{IO}` in every row
   called `IO.host ("file.read", Host.Wire.Words "a.txt")` and the machine
   and the reference runner performed it. This is the design
   (host-abilities.md §5.3: "`{IO}` promises nothing"), so only the wording
   is wrong: what still holds is that `{Files}` code touches only files.

## Can follow

2. **The tests never name the machine.** `crates/cli/tests/running/files.rs`
   runs `[]`, `--reference` and `--native`; with the native feature `[]` is
   native code too, so the machine performs `file.*` only where a program
   falls back. My probes ran `--machine` by name and agreed with the other
   two (below), so this is a gap in the tests, not a bug. Add `--machine` to
   the three runner lists.
3. **The `E-MAIN-TYPE` note fires on any word `Files` in the type.** A
   program with its own `ability Files` (no std `Files` at all) is told to
   wrap its body in `Files.onDisk`. Seen with a three-line program. The
   check splits the printed type into words; comparing against the std
   ability's identity would be exact.
4. **`E-JS-FILES` matches a definition's name, and lost its label.** It is
   raised for any reachable definition called `Files.onDisk` or
   `Std.Files.onDisk`, so a program's own top-level `Files.onDisk` would be
   refused, and a later std wrapper that calls `file.*` by another route
   would not be: it stops mid-run with "this runner can't perform
   `file.read`" (seen, by calling `IO.host` directly under `--js`, after
   "start" was printed). The message also no longer points at source. A
   check on the host names a program can reach whose row has `js: None`
   would cover every such operation at once.
5. **A malformed answer reads as "there is no disk here".**
   `Files.hostError`'s last arm takes `Absent` and anything else of no known
   shape, so a host bug (say `Items [Number 6]` with no message) would be
   reported as a missing disk. Harmless; a different message for
   non-`Absent` would make such a bug findable.
6. **Reading a pipe with no writer waits for ever** (`fs::read` on a FIFO),
   and the size check before a read can be outrun by a file that grows.
   Both were so before this change (the bodies are unchanged); they matter
   more once a service reads paths it was sent. Not tried: it would hang.
7. **Std tests leave a few arms unread**: `hostError` kind 6 is covered,
   `hostKind`'s `Other` (2) and its default, `hostEntry`'s malformed arm and
   `infoAnswer`'s error arm are not. The Rust test covers the host's side of
   each.

## What I checked, by the brief's six points

**1. The four bodies.** `read`, `write`, `list` and `info` in
`crates/rt/src/files.rs` are untouched; the change adds `answer`,
`kind_number`, `place` and four `*_operation` wrappers. No path to a panic:
every shape mismatch is a `let … else` returning `Absent`, and nothing
indexes or unwraps. A path now crosses as one text (`path.normal.show`) and
is read back by `host_path([text], text.starts_with('/'))`; this equals the
old `host_path(parts, absolute)` for every `Path`, because `normal` removes
empty and `.` parts, so a relative path's text never starts with `/`, and
`.` and `/` read back as the start folder and the root. Seen on all three
runners, identical output:

| Case | Answer |
|---|---|
| NUL in the path | `OtherError`, "file name contained an unexpected NUL byte" |
| a 300-character name; a 10,000-character path | `OtherError`, "File name too long (os error 63)" |
| not UTF-8 contents | `NotText` |
| read, write of a folder; write of `.`, `/`, `..` | `NotAFile` |
| `{ parts = ["/etc/hosts"], absolute = False }` | relative, `NotFound` (as before) |
| `{ parts = ["/sub/", "..", "./a.txt"] }` | read through `sub/../a.txt` |
| write through a link | the target replaced, the link kept |
| write through a dangling link | the target created beside it, the link kept |
| write of a read-only file (444) | `NotPermitted`, contents unchanged |
| write of a file with mode 751 | replaced, mode still 751 |
| a new file | mode 644 under umask 022 |
| a file with a second hard link | the other name keeps the old text (documented) |
| write to `/dev/null` | ok, in place |
| write with no folder | `NotFound` |
| text containing NUL | written as is |

No temporary file was left behind after any of these. A partial write is as
before: temporary file beside the target, `sync_all`, rename.

**2. What was removed.** No reference remains to `perform_files`,
`FileShapes`, `Builtin::File*`, `Ability::Files`, `MainRow`'s flag or
`Event::File` (which nothing read). No `.sw`, doc or test outside the
proposals still writes `Files` in a `main`'s row except the test that
expects the refusal. A program in the old format is refused on reading:
`format version 5, not 6` (`codec.rs:437`), `3, not 4` (`linked.rs:428`),
and the runtime's build hash is checked as well; an executable built before
carries its own runtime and is unaffected. Not run: I had no old-format file.

**3. The handler.** `Files.simulate`, `Disk` and every theorem about them
are untouched, so a proof about `{Files}` code on the pretend disk says what
it said. No law true of the real disk before is false now: the bodies and
the path reading are the same, and errors carry the operation's own path as
before. Each clause resumes once, in tail position. Seen, identical on the
three runners: prints and file operations keep their order; `onDisk` inside
`onDisk` (the inner one acts); `onDisk` inside `Files.simulate` (the real
disk is written, the pretend one untouched); `Files.simulate` inside
`onDisk` (the real disk untouched); `Fail` raised inside `onDisk` under
`Fail.toResult` (the write before it stays, `Err` comes out); under
`IO.simulate` every operation is `OtherError … "there is no disk here"`;
`Fail` out of `onDisk` in `main` stops the run with its message. A program
can't answer `IO.host` alone from its own handler (a handler must cover all
of `IO`), so the only fake is a whole `IO` handler such as `IO.simulate`.
2,000,000 `Files.info` calls in a loop under `onDisk`: flat memory (171 MB
against 173 MB for 400,000, natively; 153 MB on the machine for both
20,000 and 400,000).

**4. The refusals and the docs.** `{Files, IO}` on `main`: `E-MAIN-TYPE`
with the note. `Files.onDisk (IO.print "x")` (no thunk): a type mismatch
naming `() → {Files, IO | _} _`. A `Files.read` in an `{IO}` `main` without
the wrapper: `E-ABILITY`, "add `Files` to the function's type … or handle
it", which doesn't name `Files.onDisk`; a note there would help the most
likely mistake. `--js`: refused before running, as the docs say, including
when the call is in a branch not taken. Playground: the rows exist on
`wasm32-unknown-unknown`, where `std::fs` returns "unsupported" errors
rather than panicking, and `write` returns before it reaches
`std::process::id`; so "every operation is an `OtherError`" is true from
the code. Not run in a browser.

**5. The formatter.** `tools/fmt/src/Fmt/Twin.sw:270` is the one change.
What differs per file: a read text is still moved into the value, a written
one is copied once more, and every operation (prints too) crosses one
handler. I did not rerun it; the author's figures (14.2 s before, 14.5 s
after, same bytes out, 5,465 files) are in host-abilities.md §5.5.

**6. Tests.** The new ones test what they claim: the Rust test checks each
answer shape and that seven wrong shapes write nothing; the CLI test pins
21 lines of output per runner; the conformance test still compares the real
disk with the model. Gaps: finding 2 (the machine by name), finding 7, and
nothing runs the four rows on wasm.
