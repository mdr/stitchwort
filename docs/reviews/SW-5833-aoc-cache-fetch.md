# SW-5833: does the playground fetch other days' AoC cache files before a whole-project check reaches them?

Opus paper lane, 4 Dec 2026, 10:03-10:15. Read-only on main (c3fd5336e); web/pkg from 3 Dec 15:55.

## Short answer

No. The page fetches two files, `common.cache.gz` and the opened day's file, and nothing else. Every
other day is checked in the tab whenever the server's scope reaches it. Since D3845 (SW-5433) that no
longer happens on landing: the server checks only the open files' cones. It happens in three cases:

1. the **Check whole project** button (or `?check=all`);
2. opening a file of **another day** from the tree, tabs or go-to-definition (the picker fetches that
   day's file, the tree does not);
3. opening an **Aoc.Common** file. This is the surprising one: the scope is the open files'
   *dependents* plus what those use, so every day that uses that Common file is checked.

Measured: with every file fetched, the whole project replays in **21 s** with no namespace elaborated.
Today it takes **175 s**, with 318 namespaces elaborated in the tab.

## 1. What the page fetches, and when

`loadProject` (web/index.html ~2554) calls `giveShippedCache(name, day)` (~3729) once the day's
first file is on show. That function fetches `["common", "<year>-day<NN>"]`, minus groups fetched
already, at `priority: "low"`, and the project is given to the server only after both arrive.
Opening another day from the picker goes through `loadProject` again, so that day's file is fetched
(the browser test "an AoC day's first check replays..." covers this). `openFile` (~2398), used by the
tree, the tabs and go-to-definition, fetches nothing. Neither does the **Check whole project**
button (~2295), which sends `stitchwort/checkProject` and nothing else.

So the fetch is per day, triggered by the picker. Nothing is fetched up front, and nothing is
fetched lazily for the server's own needs.

## 2. When the check reaches a namespace with no entry

It is checked in the tab: a miss. The server doesn't wait and doesn't skip. `Checker::pump`
(crates/lsp/src/lib.rs ~4716) calls `caches.restore_pending` before every step, so entries that
arrive mid-sweep are used by every namespace after that point. A namespace already elaborated is not
redone. The mechanism for lazy delivery is therefore already there; only the page never sends them.

## 3. Cost

**Bytes** (web/pkg/projects/aoc.cache, computed from file sizes):

| | gz bytes |
|---|---|
| all 82 files | 9,061,802 (8.6 MiB) |
| common | 490,327 |
| a day | 29-295 KB, mean 106 KB |
| first visit today: common + one day | 0.52-0.79 MB |
| the other 81 days, for a whole-project check | about 8.3-8.5 MB, about 7 s at 10 Mbit/s (estimated) |

**CPU** (measured with headless Chrome on Speedwell, the harness's `FIRST_CHECK` probe. Other lanes'
builds ran at the same time, at **load 7 rising to 140**, so the times are inflated and only the
ratios and counts are firm):

| Run | First check settled | Whole project idle | Elaborated in tab | Replayed | Longest tick |
|---|---|---|---|---|---|
| A: `?check=all#aoc/2020/day20`, page as on main | 3.6 s | **174.5 s** | 318 | 7 | 37.5 s |
| B: same, page patched to fetch all 82 files up front | 4.1 s | **21.1 s** | **0** | 325 | 4.4 s |
| C: day 20, then open `src/Aoc/Common/Grid.sw` from the tree | 3.8 s (0 elaborated) | +120.6 s after the open | **123 namespaces, 31 days** | none fetched | |

In run B, SW-5823's any-order replay held across the whole project: 325 of 325 entries replayed and
0 namespaces were elaborated. The first check was 0.5 s later because 9 MB was fetched before live,
on localhost. On a real link that would add about 7 s to a first visit, which is why up-front
fetching is wrong (below). Run A's longest tick, 37.5 s, is one server step during which no
diagnostics move.

## 4. What D3845 means for the sweep today

D3845 (Matt, 1 Dec): the playground checks the open files "and what they import", with a button for
the whole project. SW-5433 built it as the `openScope` option. A landing on a day elaborates no other
day (measured busy time 53.5 s down to 3.9 s in the first 60 s). So the sweep the brief describes
(focus day, then the other namespaces) runs only in cases 1-3 above. Each of them is a person's
explicit or near-explicit act, but case 3 isn't what D3845 says: the code's scope is *dependents of
the open files plus what they use* (crates/driver/src/live.rs ~1791), not "what they import". A
go-to-definition into `Aoc.Common.Grid` costs two minutes of CPU, measured under load.

## 5. Recommended end state

Fetch on demand, keyed by namespace, and make the check wait for files already on their way. Don't
fetch after live.

- **Not "fetch everything after live".** That costs about 8.4 MB, roughly 3.5 times SW-5808's 2.43 MB
  first visit, on every visit. Since D3845 most visits never use it. The std-cache rest is different:
  every check needs it, and the AoC days don't.
- **Check whole project:** the page fetches every group not yet fetched (`index.json` lists them),
  hands them over, then sends `checkProject`. The button reads "Fetching check results…" meanwhile.
  This is about 7 s of download at 10 Mbit/s against about 150 s of CPU, the 175 s and 21 s measured
  above. Stage 3 already makes the server wait for the rest of std before elaborating outside the
  day's list. AoC files are the same kind of wait, done on the page.
- **Another day's file opened outside the picker:** map path to namespace (the outline's
  `namespaceOf`) and namespace to group (`index.json` `namespaces`). Fetch that group before or
  alongside the `didOpen`, the way `loadProject` does.
- **An Aoc.Common file opened:** either fetch every group whose namespaces depend on it, or, cleaner,
  narrow the playground's scope to the words of D3845 ("what they import": the open files'
  namespaces and their closure, not their dependents). Narrowing is a scope question for Matt; see
  the decision below.
- **Later, if cases multiply:** a server notification listing the namespaces its plan is about to
  elaborate with no entry, so the page fetches their groups. One mechanism would cover the button,
  tree opens and `?check=all` without the page guessing. This isn't needed for SW-5810.

## What to fold into SW-5810

1. Make `giveShippedCache` take a list of groups. Add `fetchAllShipped()`, and call it from the
   **Check whole project** button and from `?check=all` before `checkProject` or the first check.
2. Make `openFile` fetch the opened file's group when it belongs to a day not fetched yet.
3. Change the browser test "Check whole project checks the files nobody opened, and shows its
   progress". It now asserts that another day's namespaces are *written* (elaborated). It should
   assert they are *replayed*, written empty, with every group in `stats.shipped`. Its 420 s wait
   could then drop to about 60 s.
4. Webkit has its own folder (`aoc.cache.webkit/index.json`). Read the index from
   `shippedCacheDir()`, not a fixed `aoc.cache`. My probe hard-coded `aoc.cache`, which is fine for
   Chrome only.
5. Keep the case-3 fix (Aoc.Common opened) out of SW-5810 until Matt has answered the decision below.

## Decision for Matt

**D?: in the playground, does opening a file also check the files that use it?** Today it does
(dependents), so opening `Aoc/Common/Grid.sw` checks 31 days. D3845's words were "what they
import". [rec: imports only (open files plus what they use) in the playground; VS Code unchanged;
"Check whole project" still checks everything.] Errors that an edit to a Common file causes in
other days would then show only on the button.

## Findings worth filing

- Case 3 above (a scope wider than D3845's words): a scope or semantics ticket, pending the decision.
- Run A's 37.5 s single server tick during the whole-project check. One step held the worker for
  37 s, so diagnostics and progress froze meanwhile. Worth a look at which namespace (perf; profile
  first).
- `openFile` paths into another day miss even without the button. This is small and can go in
  SW-5810 (item 2).

## Working friction

- **My setup script deleted `web/tests/browser.mjs` in the main checkout for about a minute.** I
  built a symlink farm of `web/` in my scratch folder, and `tests` became a symlink to the repo's
  folder, so a later `rm` of what I took for a link removed the real file. I restored it at once with
  `git restore web/tests/browser.mjs`, and `git status` is clean again; nothing else was touched. It
  cost about 2 minutes. What would have helped is an `--index`, or a `PAGE_OVERRIDE`-style
  environment switch in `browser.mjs`, so a probe can serve a patched `index.html` without copying
  the web folder. The harness's `overrides` map is only reachable from inside the file. A line in
  docs/testing.md on "probing a page variant" would do too.
- **Load from other lanes went from 7 to 140 during my probes**, so the probe times are inflated
  and the ratios are what to trust. The brief could say which builds are running at the same time.
  It cost nothing beyond the hedging.
- **The brief's premise was out of date.** It said the playground sweeps the whole project, but
  SW-5433 stopped that. It cost about 3 minutes to establish. A pointer to SW-5433 in the brief
  would have saved them.
