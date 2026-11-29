# Board

The task list for Stitchwort: a small kanban board shared by Matt and the AI
agents (Claude Opus and Sonnet lanes in git worktrees, DeepSeek and GLM via
OpenCode in scratch clones). It replaces the old `TODO.md`.

- Data: [`tickets.json`](tickets.json), committed to git.
- Web page: `./board/serve.sh` (inside `nix develop`), then open
  <http://127.0.0.1:8020/>. Served on 127.0.0.1 only; `PORT=9000 ./board/serve.sh`
  picks another port. The page updates live when the file changes on disk
  (the CLI, another agent, `git pull`).
- Command line: `nix develop -c board/board <command>` (or `board/board` if
  `node` is on your PATH). Non-interactive, so agents can script it.

Only Node's standard library is used; there is nothing to install.

## Command line

```
board list [--archived] [--status S] [--agent A] [--label L] [--epic ID] [--json]
board show N [--json | --body-only] # also finds archived tickets (read-only)
board add "title" [--status S] [--agent A] [--where W] [--epic ID] [--label L]... [--body TEXT | --body-file F]
board move N STATUS
board assign N AGENT [--where W]     # a backlog/next ticket also moves to doing
board unassign N                     # clears agent and where
board edit N [--title T] [--status S] [--agent A] [--where W] [--epic ID|''] [--body TEXT | --body-file F]
             [--label L]...          # replace the labels
             [--add-label L]... [--rm-label L]...
board note N TEXT                   # append TEXT as a new paragraph; TEXT '-' reads stdin
board commit N HASH...               # record commits on the ticket
board rm N
board epics [--json]                # each epic: status, now, next, open/done counts
board epic ID [--json]              # one epic in full, with its open tickets
board apply-epics FILE [--force]    # set tickets' epics from a { "12": "epic-id" } file
board archive --before DATE         # move old done tickets to board/archive/
```

- `N` is a ticket number, written `12` or `SW-12`.
- `add` prints the new id (`SW-12`), so scripts can capture it:
  `id=$(board/board add "Fix the thing" --label bug)`.
- `--body-file -` reads the body from standard input.
- `note N TEXT` appends TEXT as a new paragraph to ticket N's body, keeping the
  old body, and bumps its `updated` date as `edit` does. TEXT `-` reads the note
  from standard input.
- `show --body-only` prints just the body, exactly as stored, with no header
  lines (and no "(archived, read-only)" marker). To add a note to a ticket's
  body, use `note`; do not print the old body and pipe it into `edit`:

  ```
  board/board note N "Progress: ..."
  printf '%s\n' "Progress: ..." | board/board note N -
  ```
- `archive` is described under "Archive" below; epics under "Epics".
- Statuses: `backlog`, `next`, `doing`, `review`, `done`.
- Agents: `Opus`, `Sonnet`, `DeepSeek`, `GLM`, `Matt`, `Claude`, or empty.
- Errors go to standard error with a message and exit status 1 (2 for no command).
- `BOARD_FILE=/path/to/file.json` points the CLI and the server at another file
  (the tests use this).

## Data format

`tickets.json` is pretty-printed with a stable key order, tickets sorted by
number, so diffs are readable.

```json
{
  "next": 13,
  "tickets": [
    {
      "id": 12,
      "title": "One line",
      "status": "backlog | next | doing | review | done",
      "agent": "",
      "where": "worktree, branch or clone path, or empty",
      "labels": ["elab", "bug"],
      "epic": "goal-as-written",
      "body": "markdown, as long as it needs to be",
      "created": "2026-10-19",
      "updated": "2026-10-19",
      "commits": ["abc1234"]
    }
  ]
}
```

- `epic` is optional (one-off tickets have none) and is left out of the file when empty. Its value is an epic id from [`epics.json`](epics.json); the CLI and the server refuse ids not in that file. `--epic ''` clears it.
- Tickets display as `SW-12`. Numbers are unique and never reused: `next` is the
  number the next ticket gets, it only increases, and `rm` does not give a
  number back. (If the file is edited by hand so `next` is too low, loading
  raises it above the largest id.)
- Within a column the web page lists tickets by number (lowest first), except
  Done, which shows the most recently updated first. Number order is therefore
  priority order inside Backlog and Next: add tickets to Next in the order the
  work should happen, or move them with `edit`/`move` as plans change.
- Writes are atomic (a temporary file in the same directory, then a rename) and
  every change re-reads the file first, under a lock directory
  (`tickets.json.lock`), so the CLI and the server never overwrite each other's
  changes. If a crashed process leaves the lock behind, it is ignored after 10
  seconds.
- Labels are free text, but four axes have a fixed vocabulary (below). Area
  labels such as `kernel`, `elab`, `syntax`, `aoc` and `docs` stay free.

## Triage labels (D3799, Matt, 29 Nov 2026)

Every ticket gets a `kind:` and an `impact:` label when it is filed or
triaged; bugs also get a `sev:`; `state:` only when it applies. They are
ordinary labels, so `board list --label impact:high` and the page's label
filter work on them.

The vocabulary lives in one place, `LABEL_VOCAB` in `board/lib.js`, read by
the CLI and the page. `board add` and `board edit` warn on stderr (never
refuse; the exit code and stdout are unchanged) when a `kind:`, `state:`,
`impact:`, `sev:` or `resolution:` label has an unknown value, and `board
add` also warns when the new ticket has no `kind:` or no `impact:` label. The
page has a filter for each of kind, state, impact and sev, which combine with
the other filters.

| Axis | Value | Means |
|---|---|---|
| `kind:` | `bug` | the code does something it shouldn't (wrong output, crash, bad message, unsound) |
| | `feature` | something a user can do that they can't today |
| | `improvement` | an existing feature works better: clearer, faster to use, more general |
| | `cleanup` | code or docs change with no visible effect: refactor, dead code, consolidation |
| | `proof` | a theorem or proof to write or strengthen |
| | `docs` | guide, reference, tutorial or design-note text |
| | `test` | tests, checks, fuzzers, the test harness |
| | `perf` | speed or memory, results unchanged |
| `state:` | `needs-decision` | can't start until Matt decides something; the ticket says what |
| | `needs-repro` | a suspected bug with no concrete reproducing case yet |
| | `confirmed` | a bug with a reproducing case written on the ticket (input, command, what happens, what should) |
| | `blocked` | waits on another ticket, named on the ticket |
| `impact:` | `high` | a user, a proof or the factory would clearly notice: wrong results, a common task made much easier, a stage unblocked |
| | `medium` | noticeable in some programs or workflows |
| | `low` | rarely noticed; nice to have |
| `sev:` (bugs) | `severe` | unsound, wrong result accepted, data lost, crash on valid input |
| | `major` | a feature fails or misleads for ordinary programs; workaround awkward |
| | `minor` | an edge case, or a clear workaround |
| | `cosmetic` | wording, layout, colours; nothing behaves wrongly |

A bug is `state:needs-repro` until someone writes a reproducing case on it;
then `state:confirmed`. Priority comes from impact and size (and severity
for bugs), not from ticket order.

Triage closes a ticket by moving it to `done` with a `resolution:` label
and a note saying why: `resolution:done-elsewhere` (with the commit or
ticket that did it), `resolution:duplicate` (with the ticket it repeats),
or `resolution:obsolete` (with the decision or change that made it moot).
`board archive` then moves it out like any done ticket.

Rules from the first grooming pass (D3800):

- A cited file or example counts towards `confirmed` only once someone has
  run it and seen the behaviour; until then the bug is `needs-repro`.
- A ticket with several items is labelled by its worst item.
- A "check whether X" ticket takes the kind of what it would find (a
  suspected bug is `kind:bug`, `state:needs-repro`).
- "Is this intended?" is `state:needs-decision`.
- A crash or panic is at least `sev:major`, even on invalid input.
- A part-done ticket stays live, retitled to what is left.

A grooming lane writes one JSON row per ticket (`id`, `verdict` = `live` or
a resolution, the axes, `size` S/M/L, `of`, `evidence`, `reason`), and the
orchestrator applies them in one write with `board/apply-triage.js ROWS.jsonl`
(`--dry-run` first): it replaces a live ticket's triage labels and adds a
triage note, or closes the ticket as above. Only backlog and next tickets
are touched.

## Epics

An epic is a big track of work: where it has got to, what is running, what comes
next. [`epics.json`](epics.json) holds them (committed, edited by hand by the
orchestrator); tickets point at one with their `epic` field. The board page opens
on the Epics view.

```json
{ "epics": [ {
    "id": "goal-as-written",           // short slug, lower case, digits and hyphens
    "title": "Goals as written",
    "goal": "One plain sentence: the end state.",
    "status": "active | paused | waiting-on-matt | done",
    "done": ["milestones in plain words, newest last (SW-1627)"],
    "now": ["what is running"],
    "next": ["the next one to three steps, in order"],
    "links": ["docs/proposals/goal-as-written.md", "D2475"]
} ] }
```

- `board epics` prints each epic's title, status, now, next and its open and done
  ticket counts; `board epic ID` prints one epic in full with its open tickets;
  `board list --epic ID` lists its tickets of every status.
- The counts cover live tickets only: done tickets that have been archived stop
  counting, so an epic's `done` milestones (not its count) are the record.
- Keep `done`/`now`/`next` current when lanes merge; that is the point of the page.
  A ticket with no sensible epic stays untagged; new findings get an epic when
  they are filed (`board add ... --epic ID`) or at triage.
- `board apply-epics FILE` sets epics in bulk from a JSON object of ticket number
  to epic id (`epic-tags.json` is the first tagging). It validates every id first,
  does not change `updated` (so Done keeps its order), skips tickets that already
  have a different epic unless `--force`, and reports how many it set, kept and
  could not find.

## Archive

To keep the board small, finished work moves out of `tickets.json` into
`board/archive/YYYY-MM.json` (the month of the ticket's `updated` date, which for
a done ticket is when it was finished). The files have the same ticket format,
wrapped as `{ "tickets": [...] }`, sorted by number, with no `next`.

```
board archive --before 2026-10-23   # every done ticket with updated < 2026-10-23
```

Rule: only `done` tickets are archived, and only those whose `updated` date is
strictly before DATE; the command is repeatable and merges into existing archive
files. Run it now and then with a date a day or two back, so recent done work
stays visible on the board. The first run (24 Oct 2026, `--before 2026-10-23`)
moved 297 tickets.

- Numbers are never reused: `next` in `tickets.json` is untouched by archiving, so
  `add` continues from it.
- `board show N` falls back to the archive and marks the ticket "(archived,
  read-only)"; `board list --archived` lists archived tickets (with the usual
  filters). `move`, `edit`, `assign`, `commit` and `rm` on an archived ticket
  fail with "SW-N is archived (read-only)". To change one, edit the archive file
  by hand.
- The web page and its API show only live tickets.
- The archive files are written before the board file, so a crash can leave a
  ticket in both (running the command again fixes it), never in neither.

## Web page

The page opens on the Epics view: one card per epic with its status, goal, the
latest three done milestones (older ones fold away), now, next, links and the
open and done ticket counts. Click a card to see that epic's tickets in the
columns below; "All epics" returns, and the Epics and Board buttons switch views
(`#epics`, `#board` and `#epic/ID` in the address select them). The Epic filter
in the header does the same, and "(no epic)" shows the untagged tickets.

Board view: columns Backlog, Next, In progress, Review, Done (Done shows the most recent
twelve; "Show all" expands it). Cards show the id, title, agent (coloured chip),
labels and `where`. Drag a card to another column to move it, click it to edit
every field (the body is plain text with a simple markdown preview), use
"+ Add ticket" (or a column's +) to create one. Delete asks for confirmation in
the page. Filter by agent, label or text; the bar under the header shows who has
what in progress or review.

### Documents and links

The board links to the repo's documents, so a proposal, note or review is one click
from the ticket or epic that mentions it.

- `/doc/<repo-relative path>` shows a git-tracked file: `.md` as a readable page
  (headings, lists, tables, code blocks; links between documents resolve relative to
  the file, so a proposal's link to another proposal works), and `.sw`, `.txt`,
  source and config files (`rs`, `toml`, `json`, `js`, `ts`, `html`, `css`, `nix`,
  `sh`, `yml`) as plain text with line numbers. `/doc/PATH#L120` highlights line 120
  (in markdown, the block holding that source line). `?raw` returns the bytes as
  `text/plain`. Only files in `git ls-files` are served (the list is re-read every
  few seconds); `..`, `.`, absolute paths, backslashes, untracked files, other
  extensions and symlinks that leave the repo are refused with 404. Page text is
  built from DOM nodes, never as HTML, so a document cannot inject markup.
- Auto-links, in ticket bodies (the editor's Preview tab) and in epic `links`, `done`,
  `now` and `next` text: a repo path with at least one directory (`docs/proposals/x.md`,
  `aoc/NOTES-2020.md`, `crates/elab/src/check.rs:2242`, where `:2242` jumps to the
  line) opens `/doc`; `SW-1642` opens that ticket (`/#ticket/1642` from elsewhere);
  `D2514` opens the board filtered by that text, so the tickets that record the
  decision show (`/#find/D2514`). The patterns are in [`links.js`](links.js), shared
  by the server and the pages, and the markdown renderer is [`render.js`](render.js).
- On each epic card, **Documents** lists the epic's `links` that are tracked
  documents, plus every `docs/reviews/SW-N-*.md` file whose ticket N has this epic
  (live or archived). The other links (decision numbers, directories) stay in the
  links line. See [`../docs/reviews/README.md`](../docs/reviews/README.md).

The JSON API used by the page: `GET /api/board` (tickets, plus `epics` with counts, `docs` and the non-document `links`), `POST /api/tickets`,
`PATCH /api/tickets/N`, `DELETE /api/tickets/N`, and `GET /api/events`
(Server-Sent Events, one `changed` event per file change).

## Conventions for agents

1. Take a ticket: `board assign N <your name> --where <worktree, branch or clone>`
   (this also moves it to `doing`). Work only on tickets assigned to you, or
   tickets you created for the work.
2. When you finish and the work is ready to be reviewed, move it:
   `board move N review`. Put anything the reviewer needs to know in the body
   (`board edit N --body-file notes.md`), or write the details in your final
   report.
3. The orchestrator reviews and merges, then records the commits and moves the
   ticket to done: `board commit N <hash>` and `board move N done`.
4. Findings you do not act on become new backlog tickets
   (`board add "title" --label bug --body "..."`), not edits to unrelated
   tickets. Do not put a new finding straight into `next` unless it blocks work in
   progress.
5. Keep ticket bodies as the place for the full detail (decisions, links,
   commit hashes, dates). One ticket per piece of work.
6. Worktrees and clones each have their own copy of `tickets.json`. A lane
   moves its own ticket in its worktree's copy and commits that change on its
   branch as its own commit; the orchestrator merges it with the lane
   (`task lane:merge` allows it) and then sets the final state on `main`
   (`CLAUDE.md`, "Lane agents"; D3740). Paper lanes that follow `dev/briefs/`
   and DeepSeek's scratch clones don't touch the board; the orchestrator
   applies their ticket changes.

Process notes (lanes, model tiers, the commit gate) are in
[../docs/workflow.md](../docs/workflow.md); what was done before the board is in
[../docs/history.md](../docs/history.md).

## Tests

```
nix develop -c node --test board/board.test.js
```

They run in `nix flake check` too (the `board` check).
