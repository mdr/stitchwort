# How the playground loads: first visit, revisit, and after a deploy (SW-5678)

**Status:** design note, 3 December 2026, for Matt's decisions. Nothing is
built. Questions are D3910 and D3911, at the [end](#9-decisions-for-matt).
A paper lane: I read the code on `main` at `4a1ba507b` and the build in the
main checkout's `web/pkg` (2 Dec, 21:46), asked the deployed site
(https://mdr.github.io/stitchwort/, `.github/workflows/playground.yml:2`)
for headers and byte counts with `curl`, and ran no build, browser or test.
A claim with a file:line is one I read; **[measured]** is a `curl` or `gzip`
figure from today; **[inferred]** and **[estimated]** mark reasoning I
didn't confirm. No time in this note is measured: stage 0 measures them.

Goal (Matt, 3 Dec): a link to an Advent of Code day should load reasonably
quickly for a first-time visitor, colour the code fast and let them start
on the day while the rest loads behind; a revisit should use what was
fetched before.

## 1. In short

**The benefit.** Someone following a day link sees the day's code, in
colour, in about a second on an ordinary connection, instead of after the
whole project and its check results have arrived. Hovers and errors follow
when the compiler is in; a revisit downloads nothing, and a deploy that
only changed AoC days or the page no longer makes everyone download the
compiler again.

**Three things the brief believed that the code says otherwise.**

1. **Colouring does not wait for the compiler.** The page has its own
   tokenizer, `colour()` (`web/index.html:3234`, following the lexer), and
   the editor applies it to every document from the first keystroke
   (`web/editor/src/editor-entry.js:43-56`, `:201`, `:585`). The server's
   semantic tokens are a second layer on top (`:948-995`). So no TextMate or
   Lezer grammar is needed. What is late is the *text*: the day's file is
   put in the editor only when the whole project archive and the day's
   check results have both arrived (`web/index.html`, `loadProject`: `await
   fetchProject`, `await cacheReady`, then `showFile`).
2. **The service worker is not for threads.** Cross-origin isolation is
   used for one shared counter that lets an edit stop a running check
   (`editor-entry.js:329`; without it the counter is `null`). It costs every
   first visit a page reload (`web/coi-serviceworker.js:134-136`), and puts
   every later request through a worker that rebuilds the response
   (`:62-82`).
3. **Revisits are already mostly cached,** by the browser's ordinary HTTP
   cache: a reload asked the server only for `version.json` and the page
   (`docs/proposals/playground-projects.md:736-739`). What a revisit pays is
   compute, not download: the compiler is compiled again from its bytes
   every time (`web/index.html:1106-1112`).

**The recommendation.** Keep the HTTP cache as the store and GitHub Pages
as the host for now, and change the *order* and the *keys*: show the day's
own file first; start every download at once and compile the compiler as
it streams in; give each file its own content hash so a deploy re-downloads
only what changed; and stop loading the library twice before the first
status. Persistent storage of our own (Cache Storage, IndexedDB) and a
grammar-based highlighter are not worth building. Measure first (stage 0):
I could time nothing, and two of the larger possible gains (the browser's
compiled-code cache, and fetching only the part of the library a day uses)
depend on facts only a browser run can give.

## 2. What a day link downloads

Bytes on the wire, as GitHub Pages serves them. Pages gzips some types and
not others, offers no Brotli or Zstandard (`Accept-Encoding: br` alone got
the full 17,188,456 bytes **[measured]**), and sends `cache-control:
max-age=600` on everything **[measured]**.

| File | As built | On the wire | Needed for |
|---|---|---|---|
| `index.html` | 177 KB | 50 KB **[measured]** | anything |
| `dist/editor.bundle.js` | 444 KB | 145 KB **[measured]** | the editor |
| `aoc/manifest.json` | 59 KB | 5 KB **[local gzip]** | knowing the day's files |
| the day's own files | 77 KB (2024 day 6) | about 20 KB **[estimated]** | reading the day |
| `aoc/project.bundle` (SW-5647, not yet deployed: 404 today) | 4.22 MB | 1.08 MB **[local gzip -6]** | the server's project |
| `stitchwort_web_bg.wasm` | 17.2 MB | 6.50 MB **[measured]** | hovers, errors, running |
| `std.bundle` | 3.84 MB | 0.79 MB **[measured]** | the same |
| `std.cache.gz` (25.0 MB inflated) | 6.12 MB | 6.12 MB **[measured]**, not recompressed | a project's first check |
| `aoc.cache/common.cache.gz` | 484 KB | 484 KB **[measured]** | replaying Aoc.Common |
| the day's `.cache.gz` | 98 KB median (SW-5651) | the same | replaying the day and its proofs |
| workers, bindings, `version.json` | 75 KB | about 20 KB | |
| **Total** | | **about 15.3 MB** | |

So 0.2 MB is enough to read the day in colour, and 15 MB stands between the
reader and the first hover. At 10 Mbit/s 15.3 MB is about 12 s; at 50
Mbit/s, 2.5 s; on a 4 Mbit/s phone connection, 30 s **[arithmetic, before
any compute]**. The compiler and the library's check results are 12.6 MB of
it.

## 3. The timelines today

With today's merges (SW-5646, SW-5647) deployed. Line numbers are
`web/index.html` unless said.

### 3.1 First visit to `#aoc/2024/day06`

| Step | What happens | What the reader sees |
|---|---|---|
| 1 | The page arrives. Its first script registers the service worker, which reloads the page once it is active (`coi-serviceworker.js:134-136`). Downloads begun before the reload are thrown away unless complete. | A blank editor, twice. |
| 2 | `version.json` is fetched, always from the server (`:1034`). Nothing else starts until it answers. | "Downloading the compiler" |
| 3 | Together: the compiler (`:1106`), the editor's code (`:3394`), the four projects' manifests (`:3818`). | An empty editor. |
| 4 | The manifest is in: the project archive and two check-result files start (`loadProject`; `:3586-3623`). All three must finish before the file is shown. They share the line with the compiler's 6.5 MB. | "Loading the project: n of 806 files", still no code. |
| 5 | The day's file appears, coloured by the page's tokenizer at once. Typing works and is kept (SW-5646). | **Code, in colour.** |
| 6 | The compiler finishes downloading, and only then is compiled, in one piece (`:1109-1112`). | "Compiling the compiler…" |
| 7 | The compiled module goes to the language server's worker (`editor-entry.js:246`), which only now starts fetching the library and its check results, 6.9 MB (`web/lsp-worker.js:42-72`). | "Downloading the standard library" |
| 8 | The library is loaded, its check results read, the project added (it waits for them, `lsp-worker.js:299`), the day's entries restored, the day checked by replay. | Semantic colours, hovers, errors, proof status. |
| 9 | Beside step 8 the page asks a *second* worker for the day's outline before it shows any status (`render`, `:3005`). That worker loads the library and its 25 MB of check results again (`web/playground-worker.js:103-110`). | |
| 10 | Run, Tests and the evaluator use that second kind of worker, which is never given the day's shipped check results (`playground-worker.js` has no restore; only the server gets them, `:3586`). So the first Run checks Aoc.Common and the day in the tab **[inferred]**. | A wait after pressing Run. |

Three things stand out. The reader waits for 1.7 MB they don't need before
seeing a 5 KB file (step 4). The 6.9 MB of library can't start until 6.5 MB
of compiler has arrived and been compiled (step 7), so the two largest
downloads run one after the other, and compiling overlaps with neither.
And the library is unpacked two or three times at once at the moment the
reader is waiting hardest (steps 8 to 10).

### 3.2 A revisit, same deploy

Every file is asked for as `?v=<hash>` (`:1038-1040`), so the browser's HTTP
cache has them. Within ten minutes nothing is asked; after that each file
costs one small "has it changed?" request, answered 304 **[measured]**:
about a dozen round trips, no bytes. Then steps 6 to 10 run again in full:
compile 17 MB, inflate and read 25 MB two or three times, load the project,
replay. That compute is the whole of a revisit's wait, and I have no
figure for it. SW-3061 measured 4.2 s for a day's first check with its
cache, which is the nearest thing.

What can lose the cache: the browser evicting it under its own rules (a
17 MB entry is large; I found no documented limits to cite, so stage 0
checks Chrome and Safari), and private windows.

### 3.3 A revisit after a deploy

`version.json` holds two hashes: one over the compiler, bindings, library,
both library caches, three workers and the editor (`web/write-version.sh:22`),
one over every project file. So any deploy that touches a worker script or
the editor's code re-downloads all 13.5 MB of compiler and library, and any
new AoC day re-downloads the project archive and every check-result file,
though their bytes are unchanged. Most deploys are of that kind
**[inferred]** from what has been merged this week.

A second, smaller fault: `index.html` itself is cached for ten minutes
while `version.json` is not, so for ten minutes after a deploy an old page
can load new workers. The `?v=` scheme stops an old worker meeting a new
bundle (`:1024-1029`) but not an old page meeting both.

## 4. The options

### 4.1 Instant colouring

**Problem.** None, for colour: it is there. The text is late (3.1, step 4).

- **A. Show the day's file first (recommended).** When the manifest
  arrives, fetch `day.open` on its own (the per-file URLs are still
  published beside the archive: `projectUrl`, `:1908`) and show it; the
  archive and check results follow and nothing waits on them but the
  server. Code in colour needs 0.2 MB. The other files of the day are in
  the tree as names until the archive lands a moment later.
- **B. A grammar-based highlighter (TextMate via a converter, or a Lezer
  grammar).** A second description of the language to keep in step with the
  lexer, for colours the tokenizer already gives. Rejected.
- **C. Inline the linked day's text in the HTML.** Pages is a static host
  and the day is in the URL's fragment, which the server never sees.
  Not possible there.

**How we'd know.** A browser test with the compiler's and the archive's
responses held back: the day's text and `hl-` spans are in the editor
anyway.

### 4.2 Starting everything at once

**Problem.** Three waits in a row that needn't be: `version.json` before
anything; the library after the compiler; compiling after downloading.

**Change.**

- The build writes the hashes into `index.html` itself, so the page knows
  every URL as it parses and can start the compiler, the editor, the
  library, its cache and the manifest in its first lines (`<link
  rel="preload">` where it helps). `version.json` stays for tools.
  This also closes the old-page-new-files gap of 3.3.
- The language server's worker is told the URLs before the module arrives
  and starts the library's two downloads at once (`lsp-worker.js:42`
  waits for one `init` message; split it in two).
- The compiler is compiled with `WebAssembly.compileStreaming(fetch(url))`
  instead of `compile(bytes)` after the download: the browser compiles
  while bytes arrive.
- Requests get priorities: the day's file and the editor high, the archive
  and caches low (`fetch`'s `priority` option; support across browsers not
  checked today, and harmless where ignored).

**What it should do.** On a slow line the total is bound by bytes and
changes little; on a fast line, where the wait is compute and round trips,
compile time disappears into download time. Stage 0's fast-line and
slow-line figures say how much.

**The compiled-code cache.** Chrome keeps the machine code it compiled for
a `.wasm` and reuses it on the next visit, but only for the streaming calls,
only for files over 128 kB, keyed by the file's URL *including its query
string*, and written once the optimising compiler has finished; a 304
keeps it valid, a fresh 200 discards it
([v8.dev, "Code caching for WebAssembly developers"](https://v8.dev/blog/wasm-code-caching)).
Firefox stores compiled code beside the HTTP cache entry for the streaming
calls (Mozilla [bug 1487113](https://bugzilla.mozilla.org/show_bug.cgi?id=1487113),
fixed in Firefox 67). For Safari I found no source saying it caches
compiled code between visits, so I assume it doesn't. Today's
`compile(bytes)` gets none of this anywhere.

Two things could still defeat it here, and I could not settle either from
sources. First, on Pages every response reaches the page through the
service worker as a rebuilt `Response` (`coi-serviceworker.js:78-82`);
Chrome's cache hangs off a handler on the original response's body
([`v8_wasm_response_extensions.cc`](https://chromium.googlesource.com/chromium/src/+/main/third_party/blink/renderer/bindings/core/v8/v8_wasm_response_extensions.cc)),
and whether a rebuilt one carries it I don't know. Second, counting bytes
for the progress bar (`fetchBytes`, `:1086`) means reading the body
ourselves, which also means handing the compiler a rebuilt response. If
the cache works only on the untouched response, the bar for the compiler
becomes "6.5 MB" without a moving count; I'd take that trade (my call,
§10). Stage 0 measures the first; the lane that makes the change measures
the second.

### 4.3 Persistent caching

**Problem.** A revisit should not download again, and a deploy should cost
only what changed.

- **A. The HTTP cache, with a hash per file (recommended).** Each file's
  URL carries its own content hash (or the file is named by it), listed in
  the page. A deploy that changes only AoC days re-downloads the archive
  and the changed days' check results; the 13.5 MB of compiler and library
  stay cached, because the Nix build gives the same bytes for the same
  sources **[inferred]**. It also keeps Chrome's and Firefox's compiled
  code, which is keyed to the URL. No storage code, no quota, no clean-up:
  the browser evicts old versions itself.
- **B. Cache Storage (or IndexedDB) written by the page, keyed by
  version.** A revisit then makes no requests at all. Against it: it saves
  only the dozen 304 round trips; we would own eviction (deleting old
  versions) and quota errors; Safari deletes script-written storage,
  service worker caches included, after seven days of browser use without
  a visit ([WebKit, "Full Third-Party Cookie Blocking and More"](https://webkit.org/blog/10218/full-third-party-cookie-blocking-and-more/)),
  so it is no more durable there; and a compiler fetched from Cache Storage
  may or may not get the compiled-code cache. Quotas themselves are no
  obstacle: an origin gets a share of the disk in the gigabytes in Chrome
  and Firefox, and "around 60%" in Safari, evicted least-recently-used
  under pressure
  ([MDN, "Storage quotas and eviction criteria"](https://developer.mozilla.org/en-US/docs/Web/API/Storage_API/Storage_quotas_and_eviction_criteria)).
  Not now; reconsider only if stage 0 shows a browser dropping the 17 MB
  entry from its HTTP cache.
- **C. The service worker precaches everything (an offline app).** The
  most machinery and the worst failure: a worker that serves a stale site
  until it is itself replaced. The present worker is vendored unchanged on
  purpose (`coi-serviceworker.js:2`). Rejected.

**How other systems do it.** The Rust and TypeScript playgrounds compile on
a server or ship a much smaller compiler, so they don't face this. Lean's
web editor runs Lean on a server. I know of no proof assistant that ships
its checker and library to the browser at this size, so there is no
practice to copy. (From memory, not checked today.)

### 4.4 A smaller compiler

The WebAssembly is already run through `wasm-opt -Oz` (`web/build.sh:10`).
Pages serves it gzipped at 6.50 MB; Brotli typically does 15 to 20% better
on WebAssembly **[estimated, not measured: no `brotli` on this machine
without fetching it]**, about 1 MB, and Pages can't serve it. Decompressing
Brotli ourselves in the page would give up streaming compilation's code
cache for that megabyte. So on Pages there is nothing to gain by
compression.

What is in the 17 MB is not known. One lane with `twiggy` (a size profiler
for WebAssembly) on a build would say whether a few items (generic code
copied many times, formatting machinery, tables) dominate. Splitting the
compiler into parts loaded on demand is not something Rust's WebAssembly
target supports in a way I'd build on; ruled out unless the profile
shows one large separable piece.

### 4.5 Less up front

- **The library's check results, 6.1 MB, 40% of the visit.** A day uses
  only the library namespaces it imports, directly or through `Aoc.Common`.
  The AoC results are already split per day and fetched as needed
  (SW-3061); the library's could be split the same way, by namespace, with
  the build recording for each day which library entries its check
  replayed, so the page fetches exactly those and the rest when something
  asks for them. How much that saves depends on how much of the library a
  day's imports reach, which I can't tell without a run: `Aoc.Common`
  imports 13 namespaces directly and the library has 159 files, but the
  reach through their own imports may be most of it. So this is two
  stages: a sizing (the build prints, for three days, the bytes of the
  library entries replayed) and then the split only if it saves a third or
  more. It needs the server to accept the library's results in parts and
  to check nothing in the library it wasn't asked about **[inferred]** that
  it already checks the library only on demand.
- **The day's files before the project.** 4.1 A does this for the reader.
  Doing it for the *server* too (checking the day before the other 800
  files have arrived) would need a project whose files come later, and the
  key of every cached result covers the list of all the project's
  namespaces (`crates/driver/src/project.rs:899-905`, from SW-5651). The
  archive is 1.08 MB of 15.3; not worth a server change. Rejected.
- **One load of the library, not two or three.** The outline that `render`
  asks of the second worker before any status (3.1, step 9) only parses.
  Ask the language server for it, or let the outline answer before that
  worker has loaded the library's check results. And give the Run worker
  the day's shipped results (or run through the server), so the first Run
  replays instead of checking. Both are plain wins once stage 0 confirms
  steps 9 and 10.

### 4.6 The host

Three of the limits above are GitHub Pages': no control over caching
headers (so every cached file is re-asked after ten minutes, and nothing
can be marked "never changes"), no Brotli, and no way to send the two
isolation headers, hence the service worker, its reload and its rebuilt
responses. A static host that takes a headers file removes all three;
Cloudflare Pages is one, with a 25 MiB limit per file
([Cloudflare Pages limits](https://developers.cloudflare.com/pages/platform/limits/)),
under which the 17.2 MB compiler fits with 1.5 times to spare. Pages'
own limits (1 GB site, 100 GB a month soft:
[GitHub Pages limits](https://docs.github.com/en/pages/getting-started-with-github-pages/github-pages-limits))
are not a problem. Whether the move is worth it turns on what the reload
and the service worker cost, which stage 0 measures. D3911.

## 5. When the day becomes interactive

Four moments, each with something true to say:

| Moment | Needs | The reader can | The page says |
|---|---|---|---|
| 1. Readable | 0.2 MB | read, scroll, select, type (kept as an edit) | "Loading the compiler: hovers and errors when it's here" with the bar |
| 2. Tree and tabs | + the archive, 1.1 MB | open the day's other files, the proofs, Aoc.Common | the same |
| 3. Live | + compiler, library and its results | hover, go to definition, see errors, run, test | the day's status |
| 4. Proofs shown as proved | + the day's check results replayed (0.6 MB, under a second **[estimated]**) | trust the status | "Day 6 and its proofs checked by the kernel" (`:3028`), with D3899's line on replay if Matt says yes |

Before moment 3 the page claims nothing about proofs: no tick, no
"checked", only the code. A proof is shown as proved only when this tab's
compiler has either checked it or replayed a result made by the same
compiler build on the same text (SW-5651 §5); that rule doesn't change.
Run and Tests are disabled until moment 3 with the reason on the button's
title, as they are while the compiler loads today.

Moments 3 and 4 should be one for a day whose cache fits; if the cache
doesn't fit, SW-5651's stage 2 makes the page say so.

## 6. The timelines after the change

**First visit.** HTML (50 KB) → at once and together: editor, manifest,
compiler (compiling as it arrives), library, library results → manifest
in: the day's file (high priority), then the archive and the day's results
(low) → **code in colour at about 0.2 MB** → the rest as bytes allow → live.
The total bytes are unchanged at 15.3 MB unless the library split (4.5)
proves out; what changes is that the reader has the code for all of that
time, and that compute overlaps download.

**Revisit.** A dozen 304s (none within ten minutes), compiled code from the
browser's cache in Chrome and Firefox if 4.2's doubts resolve well, one
load of the library per worker that needs it, replay.

**After a deploy.** Only the files whose bytes changed. An AoC-only deploy:
the archive and the changed days' results, about 1.2 MB instead of 15.3.

**Budgets (D3910).** On a 10 Mbit/s line with 40 ms latency, a first visit
shows the day in colour within 1.5 s, and is live within 15 s; a revisit is
live within 3 s. Provisional until stage 0; a browser test then holds the
first number, which doesn't depend on the machine's speed, and stage 0's
script reports the others.

## 7. What it costs and rules out

- About six lanes of an hour or less (§10), all in `web/` and the build
  scripts except the library split.
- Hashes in `index.html` mean the page is generated by the build, not
  served as written; `web/serve.sh` and the tests need the same step or a
  fallback to today's `version.json` (keep the fallback).
- Per-file hashes rule out nothing. Not building Cache Storage rules out
  offline use, which nobody has asked for.
- Showing the file before the server has it means a short time when the
  editor has text and no language features; SW-5646 already accepted that
  and handles typing in it.

## 8. What I didn't cover

- Any timing. Everything in §3 and §6 about seconds is arithmetic on bytes.
- Safari and phones beyond the sources cited: WebKit has its own library
  cache file and a smaller stack; its HTTP cache's treatment of a 17 MB
  entry is unknown to me.
- The other projects (`rogue`, `sf`, `book`) and the single-file examples:
  the same changes apply, and they ship no check results.
- The guide page, and `lsp-search-worker.js` (a third load of the library,
  deliberately delayed until after the first check, `lsp-worker.js:102-111`).
- Whether deploys should become automatic (`playground.yml:8`).

## 9. Decisions for Matt

**D3910: are these the targets: on a 10 Mbit/s line, the day's code in
colour within 1.5 s of following a link, hovers and errors within 15 s, and
a revisit live within 3 s?** The problem: "reasonably quickly" needs
numbers or every stage argues its own. The change: these three, checked by
stage 0's script after each stage, the first also by a browser test. What
it does: says when to stop. The 15 s is close to what the bytes allow today
(12 s of download at that speed); getting well under it needs the library
split or a smaller compiler. [rec: yes, as provisional numbers that stage 0
may show to be wrong in either direction.]

**D3911: stay on GitHub Pages for now?** The problem: Pages forces a page
reload on every first visit, re-asks every file after ten minutes, and
can't serve Brotli; another static host would fix all three, at the price
of a second service to configure and a new address (or a redirect). The
change: none now; stage 0 measures what the reload and the service worker
cost, and the question comes back with that figure if it is more than
about a second. What it does: keeps hosting as code in this repo, with no
account elsewhere. [rec: yes, stay, until stage 0's figure; nothing in
stages 1 to 5 depends on the host.]

## 10. Calls I made

- No grammar-based highlighter: the tokenizer already colours instantly.
- The HTTP cache stays the store; no Cache Storage, IndexedDB or
  precaching service worker.
- Hashes per file, written into `index.html`; `version.json` kept as the
  fallback and for tools.
- If Chrome's compiled-code cache works only on an untouched response, the
  compiler's progress bar shows a size without a moving count.
- The server still gets the whole project before checking; only the reader
  gets the day's file early.
- The library split is gated on a sizing: build it only if a day needs a
  third less.
- The wording at moment 1 ("Loading the compiler: hovers and errors when
  it's here").

## 11. Tickets to file

In order of visible gain per hour, after the measuring lane. Stages 1 to 4
are independent of each other; 5b waits for 5a. Each browser lane runs only
the named tests from `web/tests/browser.mjs` (`web/test.sh` with name
filters, `web/tests/browser.mjs:25-30`), never the whole file.

| # | Stage | Model | Est. | Targeted tests |
|---|---|---|---|---|
| 0 | **Measure.** A script beside `web/tests/browser.mjs`, on its harness (raw DevTools protocol; it already throttles at `:672`), against the *deployed* site once today's merges are deployed (the workflow is manual). Profiles: 10 Mbit/s with 40 ms, 4 Mbit/s with 100 ms, unthrottled. For a first visit, a revisit and a revisit after 11 minutes, to `#aoc/2024/day06`: time to the day's text, to the first `hl-` span, compiler downloaded, compiled, library loaded (`ready` and `libraryCache.after`, `lsp-worker.js:83-87`), first semantic colours, first status, first Run output. Also: what the service worker's reload costs; whether steps 9 and 10 of §3.1 are as I read them; whether Chrome reuses compiled code through the service worker with `compileStreaming` (a two-line local patch, timed on a second load); whether the 17 MB entry survives in the HTTP cache. Results as a table in `docs/reviews/`. | Sonnet | 60 min | none: it is the measurement |
| 1 | **The day's file first** (4.1 A), with the moment-1 wording (§5) and request priorities. | Sonnet | 45 min | a new one: text and `hl-` spans present with the archive and compiler held back; "the compiler's files are asked for by content hash" |
| 2 | **Start everything at once** (4.2): the worker's two-part start, `compileStreaming`, and measuring the progress-bar trade. | Sonnet | 60 min | the load-progress tests by name; the new test from stage 1; stage 0's script on a local build |
| 3 | **One load of the library before the first status** (4.5): the outline without the second worker's library load; the Run worker given the day's shipped results. Only what stage 0 confirms. | Sonnet | 60 min | "an AoC day's first check replays the entries shipped with the page"; a new one: the first Run of a day writes no namespaces |
| 4 | **A hash per file, in the page** (4.3 A, 4.2): `write-version.sh` and the Nix package write per-file hashes and stamp `index.html`; fallback to `version.json`. | Sonnet | 60 min | "the compiler's files are asked for by content hash", extended: a rebuild with one AoC file changed keeps the compiler's URL |
| 5a | **Size the library split:** the cache build prints, for three days, the bytes of library entries each replayed. A build lane; report only. | Sonnet | 30 min | `task web:aoc-cache` |
| 5b | **Split the library's check results by namespace**, fetched by the day's recorded list and on demand. Only if 5a shows a third or more saved. Touches `crates/web` and `crates/lsp`. | Opus | 90 min | the std-cache browser tests by name; a new one: a day link fetches no library entry outside its list |
| 6 | **Profile the compiler's size** with `twiggy` on a release build; report the top items and whether anything is worth a ticket. | Sonnet | 30 min | none |

Stage 1 is built (SW-5689); its measurements are §10 of
[the stage 0 review](../reviews/SW-5688-playground-load-measurements.md).

SW-5651's stages (the build gate, the replay test, "Check whole project")
are separate and unchanged; its stage 2 test and stage 3 here touch the
same cache path, so run them one after the other.

Findings that are not stages:

- For ten minutes after a deploy an old `index.html` can load new workers
  and a new compiler (§3.3). Stage 4 fixes it.
- A client that accepts only Brotli gets the compiler uncompressed from
  Pages (17.2 MB). No browser does that; noted for the record.
- `docs/proposals/playground-projects.md` §10.2 still gives the compiler as
  2.6 MB; it is 17.2 MB now.
