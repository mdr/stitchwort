# SW-5749 review: playground loading stage A (diagnostics before the library's index)

Reviewed: `git diff main...lane/SW-5749` at b26be7e0b (one commit), by reading
the diff and the code around it in `crates/lsp/src/lib.rs` and
`crates/driver/src/live.rs`. One test run (below). 3 Dec 2026.

## Verdict: merge after fixes

The design is sound and the answers are the same as before in every ordinary
path. Two small fixes first (both a few lines, both in
`crates/lsp/src/lib.rs`); two follow-ups can be tickets.

### Fix before merging

1. **`library_due` is set after the publish, under a second lock**
   (`Checker::answer`, about line 4788). `publish` stores the project's
   answers, sends the diagnostics and the refresh requests, and only then does
   `answer` take the lock again to set `library_due`. A request that reads the
   library and reaches the main thread in that gap sees `library_due == false`,
   doesn't wait, and is answered from the project's files alone: find
   references silently without the library's uses, or an empty answer for a
   library document. The gap is short (the sends are rendezvous sends to the
   writer thread, so it grows with the number of files published), but the new
   CLI test asks at exactly that moment, straight after the diagnostics arrive,
   so on a loaded machine it can also fail now and then. Set the flag inside
   `publish_as`, under the same write lock that stores the answers (or before
   the notifications are sent).

2. **A step can run between `library_due` being set and the index being
   stored.** `Checker::library` runs only at the top of the `run_caught` loop.
   The usual route (step, `answer`, `announce`, loop top) gets there at once.
   But `publish_deferred` also calls `answer` (line 4856), in the middle of an
   iteration, and the same iteration can go on to `step_caught`. A request
   that reads the library during that step blocks the main thread until the
   step ends and the index is built: `await_library` sends with
   `to_checker.send`, deliberately without the cancel flag, and a blocked main
   thread can't deliver an edit's cancel either. So the freeze is one whole
   namespace check plus the index, with no way to interrupt it; in `tools/fmt`
   a namespace can take tens of seconds. It needs the first answers to have
   been deferred (an edit arrived during the first step) and a find references
   or a library document request during the next step, so it is rare. Fix:
   call `Checker::library` straight after `publish_deferred` too (or
   `continue` to the loop top when it published a project's answers).

### Follow-ups (tickets, not blockers)

3. **A panic in `Checker::library` is charged to the whole session.** It runs
   under `self.caught(None, …)`, so the panic has no workspace; `library_due`
   is still set in the shared `Nav`, so each restarted checker reloads the
   project and panics again at the loop top, until `BACKSTOP` (15) is spent
   and checking stops for every project. Before, the same indexing ran inside
   `step_caught`, and a panic quarantined that one project. The indexing code
   is unchanged and well exercised, so this is unlikely; the cheap fix is to
   clear `library_due` before indexing and run each workspace's index under
   `caught(Some(&key), …)`.

4. **The comment "They never change" on `library_stored` is stronger than the
   truth.** The library's text is fixed for the process (below), but which
   library files a session has loaded is not: `load_libraries_except(skip)`
   leaves out the bundle's `left_out` files, which load "when something needs
   them". The index holds the files loaded when it is built. This is no
   regression (before, it was built with the first answers, earlier still, and
   never again), but the comment should say "the library's text never changes;
   files loaded later are not added".

## 1. Correctness

Can a request answer wrong or empty, silently? Apart from fix 1, no.

- **What reads the library files' answers.** I checked every reader of
  `ws.files` on the main thread. Only two kinds look at `Place::Library`
  entries: a request about a library document (`locate`, `lookup` and the
  hover arm, all by `std_path(uri)`), and `references`, which walks every file
  of the workspace. `wants_library` covers both: every request about a
  document carries `textDocument.uri`, and references is named outright.
- **Requests in a project file.** Hover, definition, completion, signature
  help, tokens and hints read the project file's own answers; a library
  declaration's location and hover text travel in the reference to it.
  `bindings_of` reads the target's file only for locals, which are in the same
  file. Workspace symbols already left library files out (line 3644). Code
  lenses read the document's text only. So none of them needs the wait, as the
  lane says.
- **Rename.** A rename in a library document is refused on the main thread
  before any index is read (line 1753); a rename in a project runs on the
  checker with its own `skip_library_answers`, as before.
- **Library documents.** References, definition, hover, completion, document
  symbols, folding and tokens for a library document all carry
  `textDocument.uri`, so they wait (VS Code) or build the index (playground).
- **A project reload.** `forget` (quarantine, a stopped checker, a closed
  single file) removes the workspace's `WorkspaceNav`, so both flags reset and
  the index is built again. The playground's `forget_project` and a checker
  restart after a panic keep the `WorkspaceNav`, with `library_stored` true and
  the old library answers in `files`. Those answers stay valid: references are
  matched by `Loc` (library path and range), nothing tied to a session, and
  the text is the same.
- **Edits while the index is pending.** With threads, edits queue for the
  length of the index build; the same build sat inside the first `answer`
  before, equally uninterruptible, so nothing is worse. The index doesn't
  depend on the project's text. Without threads the index is built between
  ticks.
- **Two projects in one workspace.** Each workspace has its own flags and
  index, as before. `Main::library_due` asks whether any workspace is waiting,
  and `Checker::library` stores all that are, so a request about a library
  document can't pick a workspace whose index is missing while another's is
  due.
- **Before the first publish.** A request that reads the library before any
  answers exist is answered empty, as it was before the change.
- **A checker that dies or is cancelled.** `await_library` waits on a
  zero-capacity channel whose sender travels in `Edit::Library`. The sender is
  dropped when the checker applies the edit, when a panic unwinds through
  `apply`, or when the supervisor returns and the queue is discarded; a
  restarted checker shares the same receiver and applies the queued edit after
  `reopen`. I found no route that leaves the main thread waiting for ever. A
  project that has gone is marked not due and not stored, and its next
  answers ask again.

## 2. Concurrency

- **Deadlock: none found.** The main thread holds no lock while it waits (the
  read guard in `Main::library_due` is dropped before the send). The checker
  never waits on the main thread: its messages go straight to
  `connection.sender`, which the writer thread drains, and it sends requests
  to the client without waiting for replies.
- **Length of the freeze.** In the usual route the wait is the rest of the
  index build, which starts the moment the first answers are announced. The
  one longer case is fix 2.
- **Side effects of `Edit::Library` on the checker's loop.** It counts as an
  edit received: it starts the debounce pause, and a step that finishes while
  it is queued defers its answers to the next `publish_deferred`. Both only
  delay by a moment; nothing is lost. It does not set the cancel flag, so the
  check in progress isn't thrown away, as intended.

## 3. Staleness

The library's text cannot change while a server runs: `std_text()` is a
`OnceLock` read once at start (`crates/elab/src/std_dir.rs`), whatever
`--std-dir` says, and the server's start-up comment (line 714) already relies
on it. A std edit in the repo's own workspace is seen only by a new server
process, which builds the index afresh; edits to an open std document are not
checked at all (line 2586). So keeping the index across a reload gives the
same answers the rebuild would. The one thing that can differ is the set of
library files loaded (follow-up 4), which was already fixed at the first
answers before this change.

## 4. Tests

- **Lazy path** (`requests_that_read_the_library_are_answered_though_it_is_indexed_late`,
  `crates/lsp/tests/it/memory.rs`): good. It asserts the index is not stored
  after the first publish and after hover and definition in the project file,
  is stored after references, and that references include a library file; a
  second server asks a library document first. Without the change it doesn't
  compile (`Inline::library_stored` is new), and the two
  `!server.library_stored(root)` assertions are the ones that pin the laziness.
  Not run by me.
- **Threaded path** (`a_project_s_library_navigation_is_right_as_soon_as_it_is_checked`,
  `crates/cli/tests/server/lsp.rs`): it covers the wait, by asking straight
  after the diagnostics. It would pass before the change too (the index came
  with the first answers), so it guards the wait rather than showing the
  speed-up; it should fail if `await_library` were removed, since the request
  would beat the index build. I could not confirm that by mutation (read-only
  review). It is exposed to the race in fix 1.
- **Not covered:** a second project in the same server, a reload that keeps
  `library_stored`, and the deferred-publish route of fix 2. A reload case in
  the memory test (`forget_project`, open again, references still include the
  library) would be cheap.

**Run:** `STITCHWORT_TEST_THREADS=2 NEXTEST_TEST_THREADS=2 nice -n 19 nix
develop -c task test:one -- -E 'package(stitchwort-cli) & binary(server) &
test(a_project_s_library_navigation_is_right_as_soon_as_it_is_checked)'`:
1 passed, in 63.2 s (nextest marked it slow, over 60 s). I didn't compare that
with its neighbours' times; if it is mostly an uncached load of the library in
a temp folder, it is in line with them, but it is worth a look before it joins
the quick tier.

## Not checked

- The measured times in `docs/performance/log.md` (not rerun).
- The playground in a browser.
- The memory test (one test command allowed; I spent it on the threaded
  path).
- Whether the threaded test fails without `await_library`.

## Working friction

- The brief said the worktree "has release builds", but the one test still
  rebuilt five crates before running (seconds, through the cache) and then
  took 63 s; with a 20-minute limit and one test command, knowing the test's
  expected time up front would have let me choose between the two new tests
  on purpose rather than by guess. Cost: about 2 minutes of waiting. A line
  in the brief with each new test's run time would have helped.
- Otherwise none.
