# SW-5689 review: playground loading stage 1 (the day's file is shown first)

Commit 524f21ccf on `lane/SW-5689`, reviewed 3 Dec 2026 by reading the diff
and the code around it (`web/index.html`, `web/editor/src/editor-entry.js`,
`web/bundle-projects.sh`, `web/coi-serviceworker.js`, `web/tests/browser.mjs`).

## Verdict

**Merge after one fix** (finding 1). The rest can be follow-up tickets.

The normal paths are right: the early file and the archive open the same
document, typed text survives the archive landing with its caret, a saved
edit is previewed and kept, the held messages are released in order, and the
3 s cap holds in every path. The one fix is a navigation race that the lane
widens and that can now save one project's file as an edit of another's.

What was run: the new browser test alone, `web/test.sh --no-build "a day
link shows the day's own file"`: passed, 8.8 s. Everything else below is
from reading the code; none of the races was reproduced in a browser.

## Findings

### 1. Fix before merge: opening another entry during the early window can save the wrong text as an edit

`loadProject` has no guard against a second load starting while it waits.
Its landing code keeps "what was typed into an empty editor" as an edit:

```js
if (early ? source.value !== early.text : unedited === "" && source.value !== "") project.texts.set(project.open, source.value);
```

On main the editor stays empty until a project lands, so the second branch
only fires on real typing, or when two projects are in flight together (see
below). With this lane a preview fills the editor within about half a
second, so "the editor was empty and now isn't" no longer means "typed".

Traced case, first visit to an AoC day link, then choosing a roguelike entry
from the dropdown before the AoC archive lands (several seconds on a slow
line):

1. Load A (aoc): `unedited` is `""`. Its preview shows.
2. Load B (rogue): `unedited` is A's text. `previews++`, B's preview shows,
   `preview` is B's.
3. A's archive lands. `early` is null (the preview is B's), `preview` is
   set to null, `unedited === ""` and the editor holds B's file, so A's day
   file gets B's text. `showFile` opens A's document with it and the
   `refresh()` at the end stores it in localStorage as an edit of A's file.
4. B lands and shows correctly.

Result: B looks right, and the next visit to the AoC day shows the roguelike
file as "your edit" of it.

The same-project variant (day 1 then day 2 before day 1's file has come
back) puts day 2's text into day 1's `project.texts` in memory.

Main has the same kind of bug for two projects in flight (the second to
land gets the first's text; line 2462 on main), so this is not wholly new.
The lane makes it reachable from a single quick change of entry and moves
the damage to the entry no longer on show.

Suggested fix, small: give each `loadProject` call a number (as `previews`
does) and, after the awaits, return without touching `project`, `preview`
or the editor if a later load has started; or at least take the
`unedited === ""` branch only when no preview was shown since the load
began. A browser test: hold both archives, open aoc then rogue, release
aoc, and assert no `stitchwort.project.aoc.file.*` key was written.

### 2. Follow-up: a failed archive after the early show leaves a dead end

The lane's claim holds as far as it goes: the file stays on show and the
LSP messages stay held. But the catch in `loadProject` doesn't clear
`preview`, and `project` stays null, so afterwards:

- typing is saved nowhere (`refresh` skips the draft because `preview` is
  set, and there is no project to save an edit to);
- each edit starts a `render()` whose `serverCheck` waits on
  `source.settled(SINGLE_URI)`. That document was closed when the preview
  opened, so `settled` polls every 30 ms for good; each keystroke burst
  adds another loop;
- the pill says "The project didn't load" and nothing ever checks.

It takes the archive and the per-file fallback both failing (the line
dropping mid-load), so it is rare. Before the lane the same failure left a
working single-program editor. Either say in the output pane that the file
is read-only until a reload, or drop back to the default example. The
`settled` poll on a document that no longer exists is on main too (a saved
view tab calls `render()` at start-up before the project lands) and wants
its own small ticket: `settled` should give up when the uri has no file.

### 3. Follow-up: typing during the early window is not saved until the archive lands

`refresh` stores neither a draft nor an edit while `preview` is set. A
reload or a closed tab in that window loses the typing. The window is short
on a good line and long on a bad one. Storing it under the file's edit key
with `from` as the hash of the early text would do.

### 4. Note: the early text and the archive disagreeing

- Not typed into: the archive wins (`showFile` replaces the text; the caret
  goes to the start). Correct.
- Typed into: the edit is kept, recorded as made from the archive's text
  (`from: shortHash(bundled)`), though it was made from the early text. So
  no "the file changed" banner, and the edit silently carries the early
  version. Only reachable when a host serves the file and the archive from
  different builds under the same `?v=`, which the build change and the new
  byte-for-byte test rule out for one build. Acceptable.

### 5. Note: the test's order assertion can flake under load

The test asserts `Day01.sw` is asked for before the compiler. The compiler
is asked for at the 3 s cap regardless, and the patched `fetch` notes the
request before holding it. If the editor's code and the manifest take over
3 s to arrive from script start (a heavily loaded machine, a cold Chrome),
the assertion fails though the page is right. It took well under that here.
If it flakes, let the test set the cap (a `window` hook) or skip the
compiler half of the assertion when the cap fired.

### 6. Small

- The pill's text content reads "…12.3 MB· hovers and errors follow" (no
  space; the gap is CSS only), which is what a screen reader gets and what
  the first-load test's regex now matches. A leading space in the hint
  would fix it.
- Single-file examples show no "hovers and errors follow" hint, though
  their code is also on show before the compiler; only projects call
  `loading.reading()`.
- Held messages include requests (hover, `stitchwort/goalAt`) as well as
  notifications. They are sent late and their answers ignored, as already
  happens when the compiler is slow. A `$/cancelRequest` for a held request
  is not held, so it reaches the server first; harmless.
- If a previewed project is abandoned (another entry chosen and its load
  then fails), its `didOpen`/`didClose` pair stays in `held` for the
  session. A few hundred bytes.

## The questions asked

### Correctness

| Case | Result |
|---|---|
| Early file and archive disagree | Archive wins unless typed into; see finding 4. |
| Typing before the archive lands | Kept. The preview and the project use the same document uri, and `open` leaves a document alone when the text is the same, so the caret, scroll and undo history survive. The server gets the archive's text with `addProject`, then the held `didOpen` and `didChange`s in order, so it ends on the typed text. Not persisted until landing (finding 3). |
| Typing before the preview arrives | The preview stands down (`source.value !== unedited`), and the SW-5646 behaviour applies as on main. |
| A saved edit on reload | The preview shows the saved edit without a request; on landing the texts match, nothing is overwritten, and the stale-edit banner still appears when the bundled file has changed. Typing on top of it is kept. |
| Failed archive after the early show | File stays, messages held, as the lane says; but a dead end (finding 2). |
| Held messages against `addProject` | No race: `addProject` posts the project and then the held messages in one synchronous run, and the hold test and `projects.push` are on the same thread. A respawn clears `held` and the reconnecting client sends `didOpen` again, which is held again if the project isn't there. |
| Single-file examples | `SINGLE_URI` (`file:///playground/main.sw`) has no group, so nothing is held. `showText` cancels any preview and releases the compiler. |
| Non-AoC projects | Same path. The preview uses the stored open file when the manifest still has it, else the entry's own, matching `project.open`. A 404 for the file just skips the preview. |
| Another project during the early window | Wrong: finding 1. |

### The compiler hold

The cap is enforced in every path by construction: `firstSight` is a race
between `sighted` and a `setTimeout` of 3 s set when the script starts, and
nothing can cancel the timer. Paths where nothing shows (the editor's code
fails to load, a manifest never answers) start the compiler at 3 s. A bad
hash, a damaged shared link and a missing manifest all fall to
`loadExample("ex-lists")`, whose `showText` calls `sighted`. `previewFile`
calls it in a `finally`. In a background tab the timer may fire up to a
second late.

One cost to know about: on a revisit the compiler's read from the HTTP
cache used to start at `versionReady`, beside the editor's code; it now
waits for the editor's code, the manifest and the day's file. The lane's
one revisit measurement (live at 5.7 s before, 6.0 s after) is inside the
spread but is a single run each; worth a few more runs when stage 2 is
measured.

### Service worker and caching

- `coi-serviceworker.js` has no cache of its own and passes the page's
  `Request` object straight to `fetch`, so the request keeps whatever
  priority the page gave it. Whether Chrome applies a fetch priority hint
  to a request re-issued by a service worker I did not verify against a
  source; the lane's measurements were taken with the service worker
  registered and show the gain, which is the practical answer.
- The day's file is asked for at the same address (`?v=<projects hash>`)
  the per-file fallback and the saved-edit comparison already use, so it
  shares their HTTP cache entry; priority is not part of the cache key. A
  revisit reads it from the cache. It is one extra small request on a first
  visit.
- Firefox and Safari ignore `priority`; the ordering there comes from the
  sequencing in the code (archive and cache start after the preview), which
  doesn't depend on the hint.

### Tests

The new test does guard the ordering claim, in two ways: it holds the
archive, the check cache and the compiler and asserts the file is in the
editor and coloured meanwhile; and it asserts the order the requests were
made in. Undoing the hold or the "preview first" sequencing fails it. It
also covers the held `didOpen`, typing kept as an edit, and no draft
written. The byte-for-byte loop reads the built `pkg/` and covers all four
projects.

Not covered: the 3 s cap, a saved edit previewed on reload, the failed
archive, and changing entry during the early window (finding 1). The fetch
priorities can't be observed from the page beyond the argument; the patch
could assert `priority: "high"` on the day's file if wanted.

## Working friction

- The brief said `web/test.sh --no-build` takes a test name but not that
  it must run inside `nix develop`; the header of `web/test.sh` says so.
  Cost under a minute.
- None otherwise. The worktree having a built `web/pkg` saved a build.
