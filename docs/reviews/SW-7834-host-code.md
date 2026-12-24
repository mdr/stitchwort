# Review: file operations on Node, and the clean stop's host code (SW-7834)

Reviewed: 227aa65bf6 (`crates/rt/src/files.js`, SW-7749), and a36f58e1dd,
efdf35ef0b, 1c7e3c629a (`stop.asked`, `stop.doing`, the capped write, the
first-byte limit; SW-7757, SW-7758, SW-7801), as they stand on main at
367a3ce45a. Fable, 24 Dec 2026, a reader who had not seen them. The earlier
reviews (SW-7632-files.md, SW-7754-net.md, SW-7709-net.md) were read and are
not repeated.

Method: the host code read (`files.js` beside `files.rs`, `host/stop.rs`,
the signal thread in `crates/host/src/terminal.rs`, `Net::asked`/`heed`),
then programs run with the compiler at `ver-batch13` and main's library, on
macOS, as the `agent` user. No build of the compiler; one `stitchwort build`
of a probe, for the built-executable path. Probes are beside this file as
`SW-7834-*.txt`. Each finding says **run** or **read**.

## Verdict

**Sound; nothing to revert.** The runners agree on files in every case I
could make, down to the bytes on disk; no program I wrote could crash a
runner or see anything it shouldn't through these operations; the stop does
what its documentation says on `run`, `run --machine` and a built
executable. Five small findings, none urgent. I changed one doc line
(finding 1).

## Findings, by weight

### 1. SIGQUIT and SIGHUP also ask for a clean stop; the docs named two signals (run)

`SW-7834-stop.sh.txt`, scenarios `quit` and `hup`: an idle `Http.serve`
sent SIGQUIT, or SIGHUP, prints `stopped` and exits 0, exactly as for
SIGTERM, on `run`, and SIGQUIT on a built executable. The signal thread
waits for all four (`heeded_signals`), and `stop::ask` doesn't look at
which came. `Net.stopCleanly`'s doc, `Http.serve`'s, `docs/syntax.md` and
the guide say "SIGTERM or SIGINT".

For SIGHUP that is surely wanted. SIGQUIT is the key a person presses
(Ctrl-\) when Ctrl-C didn't work; here it is the second press of either
that ends the program, so nothing is stuck, but it is a choice someone
should have made on purpose. **Fix:** I added the two signals to
`Net.stopCleanly`'s doc on this branch, so the doc is true; whether SIGQUIT
should end the program at once instead is a question for the orchestrator
(one line in `terminal.rs`: don't call `stop::ask` for it).

### 2. A signal in the middle of a write leaves `.NAME.PID-N.tmp` beside the file (run on Node, read natively)

`SW-7834-midway.sw.txt` writes a 30 MB text to `out.txt` over and over,
alternating two texts. Looked at eight times while it ran, and after the
program was ended, `out.txt` was always one whole text or the other
(30000000 or 30000001 bytes): **the interrupted write leaves the old file,
on `run` and on `--js`.** That is the property asked about, and it holds.

But ended by SIGTERM in the middle of a write (`--js`), the folder is left
with `.out.txt.19849-51.tmp`, 30 MB, beside it. Nothing removes it:
`files.js` unlinks the temporary only when a step throws, and natively
`files.rs` only on an error too (read; `interrupt::clean_up` knows the
runner's own temporaries, not these). A later `Files.list` of the folder
shows the stray file to the program. SW-7632's review saw no leftovers
because none of its cases ended the program. **Fix:** natively, record the
temporary with what `interrupt::clean_up` removes while the write is in
hand; on Node, an `exit`/signal hook that unlinks the one in hand; or, at
the least, a sentence in `Files.write`'s doc that a program ended in the
middle of a write can leave such a file.

### 3. The limit's line keeps direction marks and line separators from the program's words (run)

`SW-7834-doing.sw.txt` names what it is doing as
`"GET /a\nforged line \u{202e}desrever \u{2028}next\u{1b}[31m\u{85}x\u{200f}"`
and runs past its limit. The error stream gets (bytes checked with `od`):

```
asked to stop 800ms ago, and still answering GET /aforged line <U+202E>desrever <U+2028>next[31mx<U+200F>: ended
```

`still_doing` drops control characters (the newline, ESC and U+0085 are
gone) but not U+202E, U+200F or U+2028, which a terminal may show as a
reversal or a new line. `Http.serve` only ever passes a route's own
pattern, so nothing of a client's gets there today; but `Http.serveNaming`
is public, takes any function of the request, and relies on its doc
("never the client's text"). **Fix:** in `still_doing`, write out the
characters `Char.changesDirection` names, and U+2028 and U+2029, as the
library's `Text.showingDirection` does for the 500 line.

### 4. A program that finishes at the limit can be ended by the signal after printing its last line (run, once)

`stop.sh`, scenario `slow-done` with a handler of about 3 s and
`stopTime` 3 s: the caller got its whole answer (`"spun"`, curl status 0),
the program printed `stopped` and `after serve`, and its status was 143,
3.14 s after the signal, with no "still answering" line. With handlers of
0.4, 0.8, 1.2 and 2.2 s the status was 0. So this is the edge: the
library's own schedule (`Http.Serve.stopEnd`) runs to exactly the moment
the host's `stop-limit` thread ends the process, and whichever gets there
first wins. Nothing is lost (the output is flushed by the thread that ends
it), but an orchestrator sees 143 for a stop that was clean. **Fix:** give
the host's limit a small margin over the time the program asked for (say
250 ms), or have `Http.serve` ask for `stopTime` plus its own margin.

### 5. Killed outright, `stitchwort run --js` leaves Node writing files (run)

SIGKILL to `stitchwort run --js` in the middle of `midway.sw` left the
Node process (parent 1) still rewriting `out.txt`; I stopped it by PID.
With SIGTERM Node ended with the runner. This is SW-7664, already known;
what is new is that since 227aa65bf6 the orphan can change the disk.
**Fix:** as SW-7664; worth raising its weight.

## What I ran and found in agreement

### Files: four runners, the same program (question 1)

`SW-7834-files.sw.txt` does `read`, `info` and `list` of 24 paths and 20
writes, on a fixture `SW-7834-setup.sh.txt` makes afresh for each runner;
`SW-7834-state.sh.txt` prints every file's mode, size and first bytes
afterwards.

- `run` (native code), `--machine` and `--js`: the 98 lines of output are
  identical except eight `OtherError` messages, which carry the host's
  words (`Too many levels of symbolic links (os error 62)` against `ELOOP:
  too many symbolic links encountered, open 'loop1'`; `File name too long
  (os error 63)` against `ENAMETOOLONG: …`). `FileError`'s doc and
  `files.rs` both say these differ. The fixture afterwards is identical
  file for file, mode for mode (apart from the runner's own
  `.stitchwort/cache/native-code`).
- `--reference`: identical to native on the same fixture with a 3 KB
  "large" file. With the 30 MB file the reference evaluator passed 3 GB of
  memory and I stopped it; that is the evaluator's cost of a 30 MB text,
  not the file operations.

The cases, all the same `FileError` (or the same success) on each runner:
a missing file; a missing folder; a folder where a file is expected, and
the reverse (`a.txt/b`); no permission on a file (read `NotPermitted`,
`info` still answers) and on a folder; not UTF-8; a byte-order mark (kept
as U+FEFF); an empty file; 30 MB; a name with spaces, `é`, an emoji,
quotes, `*?\`; a name with a newline; a link to a file and to a folder; a
dangling link; a loop of two links; a path with a NUL (the same words on
Node as natively); the empty path; `..`; doubled slashes; a 300-byte name.
Writes: a new file; overwriting; overwriting with the empty text; the
folder missing (`NotFound`, no folder made); onto a folder; a read-only
file; into a read-only folder, new and existing; through a link (the link
stays, its target changes); through a dangling link (the target is made);
through a loop; a NUL; `""` and `..`; a file of mode 640 (kept); a name
with U+202E and a newline; a 230-byte name (the short temporary name's
case); a 300-byte name; a text with an emoji, a NUL and U+FEFF, read back
the same. No temporary file was left by any of these.

Not made: a file name that isn't UTF-8 (APFS refused to create one), a
file over 512 MB or 4 GB (the two documented limits), a FIFO or device, a
full disk, Linux.

### Unexpected shapes (question 3)

`SW-7834-host.sw.txt` calls `file.read`, `file.write`, `file.list` and
`file.info` through `IO.host` with 14 arguments each: `Absent`, numbers
(negative, 2^128), `Words ""`, a NUL, `Items` of the wrong length, order
and types, `Bytes`, and `Items` nested 100 deep. Native, machine and Node
give the same 56 answers: `Absent` for a wrong shape, the NUL refusal for
a NUL, and for `""` what the folder the program runs in gives. Nothing
crashed; nothing was written. `SW-7834-hoststop.sw.txt` does the same for
`stop.asked`, `stop.doing` and `stop.heed`: `Absent` or `Number 0`
throughout; `stop.heed` of a negative number or 2^128 registers nothing
or a day; after a real SIGTERM `stop.asked` says 1 and a
`clock.pause` of 11 days returns at once. Under `--js` a program that
would serve is refused before it starts (`E-JS-HOST`, naming `Net.real`).

### The stop (question 2)

`SW-7834-stop.sh.txt` with `SW-7834-serve.sw.txt` (a server with a route
that spins) and `SW-7834-idle.sw.txt`, on `run`, `run --machine` and the
built executable unless noted:

| Scenario | Result |
|---|---|
| idle server, SIGTERM; SIGINT | `stopped`, `main` goes on (`after serve`), status 0, in under 0.2 s |
| signal before `Http.serve` (the program is in a pause) | ended at once, 143, as before |
| a program that isn't a server, SIGINT | ended at once, 130, as before |
| handler outlives `stopTime` 3 s | `asked to stop 3s ago, and still answering GET /slow/{millions: Nat}: ended`, 143 at 3.0 to 3.1 s; the caller's connection drops |
| handler finishes within the time | the caller gets its answer, `stopped`, status 0 |
| second signal (TERM then INT) during a slow handler | ended at once by the second, 130 |
| a caller connected and silent at the signal (`run` only) | closed without an answer, `stopped`, status 0 after 1.1 s |
| descriptors while listening | three pipe ends (the stop pipe's two and the host's copy of the writing end) and the listener; nothing else |

By reading: nothing runs in a signal handler at all (the four signals are
blocked and a thread takes them with `sigwait`, so the locks and the write
to the pipe are ordinary code); a signal between a check and a wait can't
be lost, since it is a byte in a pipe that every wait polls and nobody
reads; `ask` takes the registration, so the second signal finds none and
ends the run; a program whose reader has gone gets `EPIPE`, not SIGPIPE
(ignored), and is ended at once. Whether Node, as the runner's child,
inherits the blocked signals I did not establish: I believe Rust's
`Command` clears the mask in a child but did not check its source, and
the one run (SIGTERM to the runner ended Node too) doesn't tell the two
apart. A shell's
background job has SIGINT and SIGQUIT ignored, which the runner respects
(`heeded_signals` leaves them out): my first SIGINT probes did nothing
for that reason, and `SW-7834-dfl.py.txt` puts the defaults back as a
terminal's foreground job has them.

### The documentation (question 4)

Read against what ran: `Files`' and `FileError`'s docs, `Files.onDisk`,
`Net.stopCleanly`, `Http.serveWith`, `Http.serveNaming`,
`Http.Serve.Settings`, the guide's and `syntax.md`'s paragraphs on the
stop. Each statement I could test held (status 0; 143; the second signal;
"still running is the whole program"; the pause that no longer waits; the
line's wording; `--js` refusing; "never creates a folder"; links
followed), except the list of signals (finding 1) and the silence about
the temporary file (finding 2).

## Not checked

- Linux (where the error numbers and `ELOOP`/`EROFS` paths differ), a
  read-only file system, a full disk, files over 512 MB.
- The answer's capped write to a slow reader and the first-byte limit
  beyond the one silent-caller run: the CLI's own `stopping` test covers
  the slow reader, and I did not repeat it.
- A signal in the middle of a native write (finding 2's native half is
  read, not run).
- Threads other than by reading; `--optimize` builds; the scripted network
  (1c7e3c629a is library code under `Net.scripted`, read only).
