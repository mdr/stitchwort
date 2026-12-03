# How the deployed playground loads: measurements (SW-5688)

3 December 2026. Stage 0 of
[docs/proposals/playground-loading.md](../proposals/playground-loading.md):
times for a day link on the deployed site, against the targets Matt approved
provisionally (D3910), and answers to that note's open questions.

## 1. In short

On a 10 Mbit/s line all three targets are missed today:

| Target (D3910, 10 Mbit/s, 40 ms) | Measured | Verdict |
|---|---|---|
| Code in colour within 1.5 s | 2.8 to 4.0 s (7 first visits) | missed by 1.3 to 2.5 s |
| Hovers and errors within 15 s | 17.7 to 19.7 s to the first diagnostics; a hover works 0.2 to 1 s later | missed by 3 to 5 s |
| A revisit live within 3 s | 5.6 to 7.1 s, on any line (13 revisits) | missed by 3 to 4 s |

Four things the numbers say that the design note didn't know:

1. **Every visit spends 5.2 to 6.6 s (most between 5.4 and 6.0) in the
   language server's first piece of work, and about 3 s of that (2.8 to
   3.6) is building the navigation and answers index of the whole
   library**, not checking or replaying the day (replay: 0.5 to 0.75 s). It is the same on a first visit, a revisit and an
   unthrottled line, so it is the whole of a revisit's wait and a third of a
   first visit's. Nothing in stages 1 to 5 touches it. It is now the first
   thing to fix (§7).
2. **Compiling the compiler costs nothing.** `WebAssembly.compile` of the
   17.2 MB takes 15 to 30 ms: Chrome compiles each function when it is first
   called. V8's compiled-code cache does work without the service worker
   (cache hit on the next visit) and does not work through it, but a hit
   changes no time that matters: the first check took 5.6 to 5.7 s with it
   and without. So `compileStreaming`, and the progress-bar trade that went
   with it, are not worth doing (§5.2).
3. **On a 10 Mbit/s line the downloads are already back to back**: the line
   is busy from 0.3 s until the library's check results land at 12 to 13 s
   (15.4 MB at 10 Mbit/s is 12.3 s). Starting them together (stage 2) can't
   shorten that. Only fewer bytes, or less work after them, can.
4. **GitHub Pages serves the same file with different ETags**, so a revisit
   that asks "has it changed?" is sometimes sent the whole 6.5 MB compiler
   again: it looks like 3 of the 7 such questions about the compiler in these
   runs (one seen with both ETags, two inferred). And
   the ten minutes of freshness are really ten minutes minus however long
   the CDN has held the file (0 to 491 s seen). Per-file hashes (stage 4)
   don't help with either on Pages (§5.4, and the hosting question in §8).

The service worker's reload costs a first visit 0.1 to 0.5 s and no
measurable time to live (§5.1).

## 2. Method

**The script.** `web/tests/load-timing.mjs` (`task web:load-timing -- …`;
described in `docs/testing.md`, "Timing a load"). It drives headless Chrome
over the DevTools protocol, as `web/tests/browser.mjs` does, against
https://mdr.github.io/stitchwort/ (`version.json`: compiler
`c7b4fd80a14d5e05`, deployed 11:24 UTC). Chrome 158, an Apple M1 Pro (10
cores). One browser at a time. 46 visits between 11:27 and 12:08 UTC.

**The scenarios.**

- *First visit*: a new, empty Chrome profile.
- *Revisit at once*: a second tab in the same browser a few seconds after
  the first is closed.
- *Revisit, browser restarted*: Chrome started again on the kept profile,
  under ten minutes later.
- *Revisit after more than ten minutes*: the real wait, once per profile:
  the four profiles' first visits ended by 11:46:03 and they were reopened
  from 11:57:31 in a newly started Chrome.
- Each to `#aoc/2026/day01` and to `#aoc/2024/day06` (the design note's
  larger day: four namespaces, a 197 KB check-result file against day 1's
  105 KB).

**Throttling.** `Network.emulateNetworkConditions`: 10 Mbit/s each way with
40 ms added to every request ("10 Mbit/s"), or none ("unthrottled", this
machine's own line: the compiler's 6.5 MB arrived in 0.9 to 1.4 s). It is
set on every target before it runs: the page, and the service worker, which
makes the real requests once it controls the page. Dedicated workers refuse
the command ("Not supported"); their requests go through the service worker
or the page's network stack and were throttled all the same (the library's
6.1 MB took 5.6 s). The emulation holds the transfer rate and adds latency
per request; it doesn't model connection set-up or TCP slow start, and it
sits on top of the real line to GitHub. One run at 4 Mbit/s with 100 ms is
in §3.4.

**Stages, and how each is detected.** Times are seconds from the moment the
navigation is sent, on the machine's clock, so they include the service
worker's reload. A script injected into every document reports marks
through `console.debug`; `--stages` prints this list.

| Stage | Detected by |
|---|---|
| Page shown | the first-contentful-paint entry of the document that stays (after the reload) |
| Code in colour | the editor's `.cm-content` has text and a span with an `hl-` class (polled every 25 ms) |
| Compiler downloaded | the page calls `WebAssembly.compile`, which it does when the last byte is in |
| Compiler compiled | that call's promise resolves |
| Library downloaded | the language server's worker posts progress phase `load` (`std.bundle` is in) |
| Library loaded | the later of that worker's `{ready}` and `{libraryCache}` messages (the library's check results are read) |
| First diagnostics | the first `textDocument/publishDiagnostics` from the worker |
| Semantic colours | the first answer to `textDocument/semanticTokens/full` |
| Hover working | a `.cm-tooltip` is in the page; the mouse is moved onto a token every 0.6 s from when the code shows, so it is good to about 0.6 s |
| Proofs replayed | the status pill reads "… and its proofs checked by the kernel" |

The script also records every request (from the network or the disk cache,
its bytes, its ETag and whether it was conditional), each worker started,
how long each request to a `playground-worker.js` took, the language
server's pieces of work with its own phase timers
(`stitchwort_driver::live::phases`), and with `--trace` V8's WebAssembly
trace events.

**Runs set aside.** Four of the first 18 visits took minutes instead of
seconds (first diagnostics at 96 s and 136 s; two cut off at 240 s). In each
the same work ran 15 to 40 times slower in every worker, and the page
never recorded a first paint: Chrome had taken the tab to be hidden and run
it at background priority, on a machine whose load average was 20 to 90
from other lanes. With `--disable-renderer-backgrounding
--disable-backgrounding-occluded-windows --disable-background-timer-throttling`
(now in the script) none of the next 28 visits did it. I take it for a
harness effect and left those four out; I didn't prove the cause. A real
visitor who opens the link in a background tab on a busy machine would see
the same, as on any site.

**Limits.** One machine, one browser (no Safari, Firefox or phone), one or
two runs per cell: read differences under about 0.5 s as noise. Machine
load varied between 9 and 90 and did not visibly move the compute times
(the first check stayed between 5.2 and 6.6 s).

## 3. The tables

Seconds from navigation. "First check" is the language server's work
before the first diagnostics, in seconds, with the part spent on the
library's index in brackets.

### 3.1 First visit

| | 10 Mbit/s, day 1 | 10 Mbit/s, 2024 day 6 | Unthrottled, day 1 | Unthrottled, 2024 day 6 |
|---|---|---|---|---|
| Page shown | 0.4 | 0.6 | 0.4 | 0.4 |
| Code in colour | 3.4 | 2.8 | 1.5 | 1.4 |
| Compiler downloaded | 7.4 | 6.2 | 1.4 | 1.5 |
| Compiler compiled | 7.4 | 6.2 | 1.5 | 1.5 |
| Library downloaded | 8.8 | 7.8 | 1.6 | 1.8 |
| Library loaded | 13.3 | 12.0 | 2.4 | 2.4 |
| First diagnostics | 18.9 | 17.7 | 7.8 | 8.4 |
| Semantic colours | 19.1 | 17.9 | 8.0 | 8.6 |
| Hover working | 19.1 | 18.7 | 8.0 | 9.0 |
| Proofs replayed | 19.1 | 18.0 | 8.0 | 8.6 |
| First check | 5.8 (3.2) | 5.9 (3.1) | 5.6 (3.0) | 6.2 (3.2) |
| From the network | 15.4 MB, 26 requests | 15.7 MB | 15.4 MB, 30 requests | 15.5 MB |

Other first visits of day 1 at 10 Mbit/s: code at 2.8, 3.2, 3.5, 3.6 s;
first diagnostics at 17.8, 18.2, 18.3, 19.1 s. A second 2024 day 6: code
4.0 s, diagnostics 19.7 s. Unthrottled day 1: code 1.0 to 1.5 s,
diagnostics 7.3 to 8.3 s (six visits).

Where a 10 Mbit/s first visit goes: 0.3 s to the page that stays; the
compiler's 6.5 MB until 6.2 to 7.4 s, sharing the line with the project
archive and the day's check results (1.7 MB, done at 2.7 to 3.5 s, which is
when the code appears); the library's 6.9 MB from then until 12 to 13 s;
then 5.5 to 6 s of first check with no network at all.

### 3.2 Revisit at once (same browser)

| | 10 Mbit/s, day 1 | Unthrottled, day 1 | Unthrottled, 2024 day 6 |
|---|---|---|---|
| Page shown | 0.1 | 0.2 | 0.1 |
| Code in colour | 0.2 | 0.5 | 0.2 |
| Compiler downloaded and compiled | 0.3 | 0.4 | 0.3 |
| Library loaded | 0.5 | 0.7 | 0.4 |
| First diagnostics | 5.9 | 6.4 | 6.4 |
| Hover working | 6.1 | 6.6 | 7.5 |
| Proofs replayed | 6.1 | 6.7 | 6.7 |
| First check | 5.6 (3.0) | 5.9 (3.2) | 6.2 (3.3) |
| From the network | 1 request (`version.json`, 304) | 5 requests, 0.06 MB | 1 request |

A second 10 Mbit/s day 1 revisit: 7.1 s (first check 6.6 s); unthrottled
revisits of day 1 on another profile: 5.6 and 5.9 s. The 10 Mbit/s
revisit of 2024 day 6 was sent the compiler and the project archive again
(7.6 MB) and was live at 13.3 s: §5.4.

### 3.3 Revisit after more than ten minutes (browser restarted)

| | 10 Mbit/s, day 1 | 10 Mbit/s, 2024 day 6 | Unthrottled, day 1 | Unthrottled, 2024 day 6 |
|---|---|---|---|---|
| Page shown | 0.3 | 0.2 | 0.2 | 0.2 |
| Code in colour | 1.0 | 0.6 | 0.3 | 0.5 |
| Compiler downloaded and compiled | 0.6 | 0.4 | 0.3 | 0.4 |
| Library loaded | 2.0 | 1.5 | 0.6 | 0.7 |
| First diagnostics | 6.3 | 5.9 | 6.1 | 6.3 |
| Hover working | 6.3 | 6.1 | 6.3 | 7.7 |
| Proofs replayed | 6.5 | 6.1 | 6.3 | 6.6 |
| First check | 5.4 (2.9) | 5.4 (2.9) | 5.7 (3.0) | 5.9 (3.1) |
| From the network | 22 requests, 15 answered 304, 0.03 MB | 22, 16, 0.02 MB | 22, 16, 0.02 MB | 22, 16, 0.02 MB |

So the 17 MB compiler stays in Chrome's HTTP cache across a restart and
eleven minutes, and a stale revisit costs about 16 small round trips: 0.1
to 0.5 s at 40 ms. A browser restarted within the ten minutes (10 Mbit/s,
day 1): 2 requests, live at 6.4 s.

### 3.4 Other lines

At 4 Mbit/s with 100 ms (one first visit, day 1): code at 5.5 s, compiler
downloaded 14.6 s, library loaded 28.7 s, first diagnostics 34.4 s, status
34.7 s; the reload cost 0.56 s.

### 3.5 Run

| | First Run | Second Run |
|---|---|---|
| 2026 day 1 (five pairs) | 2.7 to 3.5 s | 2.0 to 2.7 s |
| 2024 day 6 (four pairs) | 3.7 to 4.3 s | 2.8 to 2.9 s |

## 4. Against the targets

- **Code in colour, 1.5 s: 2.8 to 4.0 s.** The code waits for the project
  archive (1.1 MB) and two check-result files (0.6 MB), which share the
  line with the compiler. The manifest, which is all stage 1 needs before it
  can ask for the day's file, is in at 0.8 to 1.1 s (the status first reads
  "Loading the project" then), after `version.json` and the editor's code
  (0.6 to 0.8 s). So stage 1 should bring this to about 1.2 to 1.4 s
  (estimated: manifest time plus one round trip and a paint): inside the
  target, with little to spare. The service worker's reload is 0.15 to
  0.5 s of it, and the wait for `version.json` one round trip.
- **Hovers and errors, 15 s: 18 to 20 s.** 12.3 s of bytes, then the first
  check. Without the library's index in the first check (§7, stage A) this
  is about 15.5 s (estimated); getting clearly under 15 s also needs fewer
  bytes (the library split, or a smaller compiler).
- **Revisit live, 3 s: 6.1 to 7.1 s.** 0.5 s of loading, 5.4 to 6 s of
  first check. Without the library's index: about 3.2 s (estimated). The
  rest of the first check (replay 0.5, plan 0.4, and about 1.2 s the phase
  timers don't name) would have to give a little more.

I'd keep the three targets as they are. They are reachable, and each now
points at a named piece of work.

## 5. The open questions

### 5.1 What the service worker's reload costs a first visit

The first document lives 0.10 to 0.23 s unthrottled, 0.14 to 0.47 s at
10 Mbit/s and 0.56 s at 4 Mbit/s before the page that stays begins. Five of
14 first visits reloaded twice (three documents: once when the worker is
found, once more when it is active but not yet in control).

End to end it can't be seen: with the worker left out (`--no-sw`: no
registration, no reload, no isolation) a 10 Mbit/s first visit had its code
at 3.6 s and was live at 18.6 s, inside the range of the visits with it;
unthrottled, 7.8 s against 7.3 to 8.3 s.

The compiler's download begun by the first document is not thrown away, as
the note feared: Chrome's HTTP cache kept the transfer going and the
reloaded page's request joined it (it is reported as from the cache and
ends when a 6.5 MB download begun at 0.3 s would).

So the reload is worth 0.15 to 0.5 s of the 1.5 s code target and nothing
else. On its own it is no reason to move host. §5.4 is a better one.

### 5.2 Chrome's compiled-code cache

Measured by replacing the page's `WebAssembly.compile(bytes)` with
`compileStreaming` of a second fetch of the compiler (`--compile`), over
three or four visits on one profile, with V8's trace events:

| How the compiler is compiled | Cache written | Hit on the next visit | First check |
|---|---|---|---|
| `compile(bytes)`, as today | no | no | 5.2 to 5.6 s |
| `compileStreaming`, the fetch's own response, through the service worker | yes (`v8.wasm.cachedModule`) | **no**: 7,000 functions compiled again on each of three revisits | 5.4 to 5.7 s |
| `compileStreaming`, a response rebuilt around a byte-counting stream (what the progress bar needs) | **no** | no | 5.6 to 5.7 s |
| `compileStreaming`, the fetch's own response, service worker bypassed | yes | **yes** (`v8.wasm.moduleCacheHit`; functions compiled on first call fall from about 7,010 to 16 to 22, optimised compilations from about 1,820 to about 300) | 5.6 to 5.7 s |

So the note's two doubts were both right: the cache is not read through
this service worker, and not written through a rebuilt response. And a
fresh 200 for the compiler discards it, as V8's documentation says (the
third no-service-worker visit was sent the compiler again, §5.4, and
missed).

But it doesn't matter: with a hit, the first check took 5.67 and 5.60 s,
against 5.69 s on the visit that filled the cache, phase for phase the
same. Compiling was never the wait: `compile(bytes)` resolves in 15 to
30 ms (the streaming call in 75 to 90 ms), and functions are compiled as
they are first called.

**Call:** drop `compileStreaming` and the progress-bar trade from stage 2.
The compiler's progress bar keeps its moving count.

### 5.3 Whether the first Run checks the day in the tab

Yes, and so does every later Run. Each Run builds a new session and loads
the day's namespace from source, with the library's check results but
without the day's shipped ones (`crates/web/src/project.rs:382-406`,
`load_main`; `web/playground-worker.js` restores nothing). The times fit:
a second Run in the same worker still takes 2.0 to 2.9 s. I couldn't split
that between checking and running the program from outside; the first Run
costs 0.7 to 1.4 s more, which is a third `playground-worker.js` starting
and reading the library and its 25 MB of check results again.

Step 9 of the note's timeline is also as read: `render` asks a second
worker for the outline, and that worker fetches and reads the library and
its check results first. The answer comes 0.45 to 1.2 s after the compiler
is ready on a revisit or a fast line, and about 6 s after on a 10 Mbit/s
first visit (it waits for the same downloads). It is never what the status
waits for today, because the first check takes longer; it would be if the
first check fell under a second. In all, `std.cache.gz` is fetched four or
five times a visit (once from the network) and inflated in three or four
workers: the language server, the outline's worker, the search worker, and
Run's.

### 5.4 The HTTP cache on GitHub Pages

- **The large entries survive**: after eleven minutes and a browser
  restart all seven large files were revalidated (304) and read from disk,
  on all four profiles.
- **Freshness is shorter than ten minutes.** Pages' CDN sends `age`, and
  Chrome counts it against `max-age=600`: responses arrived with `age`
  between 0 and 491 s. A revisit 20 s after a first visit already
  revalidated four files, one six minutes after revalidated eleven.
- **The same file has more than one ETag.** Pages' ETag is the file's
  modification time and size (`W/"6b11515c-106768e"`: 11:24:12 and
  17,200,782 bytes), and its servers seem to have unpacked this deploy at
  different seconds (inferred from the ETags): the compiler was served as `6b11515c-…` and as `6b115158-…`,
  `std.bundle` as `6b11515b-…` and `6b115158-…`. A conditional request
  that reaches the other copy is answered 200 with the whole file. Seen
  twice with both ETags recorded (the compiler, 6.5 MB, and `std.bundle`,
  0.8 MB), and it is my explanation for two earlier revisits, before the
  script recorded ETags, that were sent the compiler and the 1.1 MB archive
  again while their neighbours got 304s. That makes the compiler
  re-downloaded on 3 of the 7 revisits that asked about it. At 10 Mbit/s
  that turned a 6 s revisit into a 13.3 s one.
- **A deploy therefore invalidates everything**, whatever the URLs say:
  each deploy gives every file a new modification time, so after one,
  every revalidation of an unchanged file is a 200. Stage 4 (a hash per
  file) was meant to make a deploy cost only what changed. On Pages it
  can't: the URL stays the same and the browser still has to ask, and the
  answer is the whole file.

## 6. Other things seen

- The status pill flickers between "Loading the compiler…" and "Downloading
  the compiler" two or three times in the first 0.7 s of a first visit (one
  per reload).
- A hover asked before the first check ends is answered with nothing once
  the project is added, and the tooltip only comes on a later mouse move
  (20.8 s in one run where the status was up at 19.3 s).
- Under 10 Mbit/s the bytes counted "from the network" are 8.7 MB on the
  visits where the reload interrupted the compiler's first request: the
  transfer went on in the cache, where the protocol doesn't report its
  size. The line carried 15.4 MB all the same.

## 7. A revised order for the stages

By seconds gained against the targets, per hour of work. Estimates are
mine, from the tables; none is measured.

| Order | Stage | Why here | Expected |
|---|---|---|---|
| 1 | **A (new): the first diagnostics before the library's index.** The first answers of a project include the whole library's navigation and answers index (`crates/driver/src/live.rs:1476-1488`, `library = !self.library_answered`; `crates/driver/src/nav.rs:472`). Publish the day's diagnostics and status first and build the library's part afterwards (or in the search worker, or ship it with `std.cache.gz`). Also name the 1.2 s of the first check that no phase timer covers. Opus (driver and language server), 60 min. | 3.0 to 3.3 s of every visit, the only stage that moves the revisit target | revisit 6.2 → about 3.2 s; first visit at 10 Mbit/s 18.5 → about 15.5 s; unthrottled 8 → about 5 s |
| 2 | **Stage 1: the day's file first.** As designed. | the only stage that moves the code target | code 2.8 to 4.0 → about 1.3 s at 10 Mbit/s |
| 3 | **The hosting decision (§8)**, before stage 4 is built. | stage 4 does nothing on Pages; random 6.5 MB re-downloads on revisits | a revisit never downloads; a deploy costs what changed |
| 4 | **Stage 5a: size the library split**, then 5b if it saves a third. | bytes are 12.3 of a 10 Mbit/s first visit's 18.5 s, and the library's check results are 6.1 MB of them | up to about 4 s at 10 Mbit/s if a day needs a third of the library |
| 5 | **Stage 6: profile the compiler's size.** | the other 6.5 MB | unknown |
| 6 | **Stage 3: one load of the library.** As designed, plus Run given the day's shipped results. | not on the path to the status today; saves a 25 MB read in each of two or three workers and 0.7 to 1.4 s of the first Run, more on phones | first Run about 1 s sooner; memory |
| 7 | **Stage 4: a hash per file**, only in the form the hosting decision leaves. | see 3 | |
| 8 | **Stage 2, cut down**: start the library's two downloads with the compiler's. No `compileStreaming`, no change to the progress bar. | the line is already saturated at 10 Mbit/s; compiling takes 20 ms | nothing at 10 Mbit/s; about 0.5 s on a fast line |

## 8. For Matt

**Should the hosting question (D3911) be reopened now?** The problem: on
GitHub Pages a returning visitor is, at random, sent the 6.5 MB compiler
again though nothing changed (3 of 7 times here), every deploy makes every
visitor download all 15 MB again whatever we do with file names, and
nothing stays fresh longer than ten minutes. The reload, which D3911 was
waiting on, turned out small (0.1 to 0.5 s). The change, one of: (a) a
static host that takes a headers file, where hashed files are marked as
never changing (the design note names Cloudflare Pages; its limits and
header support were checked for that note, not again today); or (b) stay
on Pages and keep the large files in Cache Storage under their content
hashes, which the note rejected as more machinery (eviction, Safari's
seven-day rule). What it does: a revisit downloads nothing and is live in
the first-check time alone; a deploy costs only the files whose bytes
changed. My recommendation: (a), decided before stage 4 is built; stages A
and 1 don't depend on it.

**Do the D3910 targets stand?** Recommendation: yes, unchanged (§4).

## 9. What I didn't do

- Safari, Firefox, a phone, or a slower CPU. The first check's 5.5 s is an
  M1 Pro's; a phone's will be several times that.
- More than one or two runs per cell, or a profile of the 1.2 s of the
  first check outside the named phases.
- Split a Run's time between checking and running.
- The other projects and the single-file examples.
- A local build with any of the changes: every figure is the deployed
  site's.

## 10. After stage 1 (SW-5689)

Stage 1 is built: a first visit asks for the day's own file as soon as the
manifest is in and shows it; the project's archive and the day's check
results start once it is on show, and so does the compiler's download.
Measured the same day with the same script and machine, at 10 Mbit/s with
40 ms, on a local build served as Pages serves it (gzip, ten minutes of
freshness, no isolation headers, so the service worker registers and
reloads). "Before" is the same build with the page and the editor's code
of the commit before the change. Local serving has no real round trips or
connection set-up beyond the emulated 40 ms, so expect the deployed site a
few tenths of a second slower; before, the local figures matched the
deployed ones (3.1 to 3.8 s here, 2.8 to 4.0 s deployed).

| First visit, 10 Mbit/s | Before | After |
|---|---|---|
| Code in colour, 2026 day 1 (three visits each) | 3.14, 3.15, 3.76 s | 0.51, 0.68, 0.70 s |
| Code in colour, 2024 day 6 (one each) | 3.22 s | 0.52 s |
| Compiler downloaded | 7.3 to 7.8 s | 7.2 to 7.6 s |
| First diagnostics | 18.3 to 18.6 s | 18.2 to 19.1 s |
| Proofs replayed | 18.5 to 18.8 s | 18.4 to 19.4 s |

A revisit at once (one each): code at 0.23 s before, 0.17 s after; live at
5.7 s and 6.0 s, inside the first check's spread.

Two things the numbers showed on the way. Asking for the day's file first
was not enough on its own: with the compiler's download under way, the
editor's code (0.14 MB) took until 1.3 s to arrive and the code showed at
1.45 s. Holding the compiler's download until the first sight is on show
(capped at 3 s) brought that to 0.5 to 0.7 s and cost the time to live
nothing measurable, since the line is busy either way. And the web font
(0.30 MB from fonts.gstatic.com) is asked for at 0.2 s and is twice the
editor's code; it shares the line with it.
