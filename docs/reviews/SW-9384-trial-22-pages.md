# Trial 22: notes to web pages, by a newcomer

> The program is in [SW-9384-pages](SW-9384-pages), the small programs behind the findings in [SW-9384-probes](SW-9384-probes).

Saturday 2 January 2027, 02:18 to about 02:50, on compiler `bf82bda0d3`, one worker (`STITCHWORT_JOBS=1`). Until the program and its proofs were done I looked only at the guide, `docs/syntax.md`, `--help`, `agent-guide`, `doc`, `search` and the compiler's messages. The library's source, the proposals and the board came after.

`pages build IN OUT` makes a page for each note, with a table of contents and an index; `pages check IN` lists dead links between notes, notes with the same name, skipped heading levels and unclosed code blocks.

## Verdict

Yes, I would use it for this. The program worked six minutes after I started, and all five things I was asked to prove are proved, with the limits listed below. I compared native code, JavaScript, `--machine` and `--reference` on odd inputs and **found no wrong answer among them**.

What would make me hesitate:

1. **`stitchwort eval` doesn't run some functions, and doesn't say so** (finding 1). It is the tool a newcomer reaches for first to see what a function does.
2. **Proofs about characters and texts have less help than proofs about numbers** (findings 3, 4 and 5).
3. **JavaScript needs several times the memory of native code** on one very long text (finding 2).

## Measured

### Times

| Step | Clock | Minutes |
|---|---|---|
| Guide, program and tests drafted (the compiler wasn't ready until 02:23:03) | 02:18:18-02:22 | 4 |
| Every file checks, 13 tests pass | 02:23:03-02:23:44 | 1 |
| The 2 MB notes, odd inputs, JavaScript | 02:23:51-02:24:10 | under 1 |
| Waiting for `search` to check the library | 02:24:27-02:28:36 | 4 |
| (a) escaping | to about 02:30 | 1.5 |
| (b) tags | to 02:30:50 | 1 |
| (c) table of contents | to 02:31:50 | 1 |
| (d) links and (e) text, first parts | to 02:35:46 | 4 |
| (d) and (e), the rest | to 02:37:06 | 1.5 |
| Five breaks | 02:37:13-02:37:33 | under 1 |
| Numbered lists: program, proofs, tests | 02:37:45-02:38:04 | under 1 |
| Looking for wrong answers, small programs, library source, the board | 02:38-02:47 | 9 |

The proofs took about 9 minutes. None resisted for 12. The Mac didn't sleep.

### Sizes, in lines

| | Before numbered lists | After |
|---|---|---|
| Program (6 files) | 510 | 523 |
| Tests (`Tests.sw`) | 60 (13 tests) | 68 (15 tests) |
| Proofs (`Spec.sw`, with its 2 tests) | 770 | 770 |

`make_notes.py`, which makes the large notes, is 22 lines. `audit Pages.Spec`: 72 theorems and 53 generated lemmas, none failed, one warning (below).

### Speed

60 notes, 2,011,692 bytes, giving 3.3 MB of pages:

| | Seconds | Peak memory |
|---|---|---|
| `run`, first time | 1.55 | |
| `run`, again | 1.20 | 238 MB |
| `run --js` | 1.68 | 447 MB |
| `build`, then the executable | 1.11, then 0.98 | 71 MB |

The pages were identical. After an edit the whole project checks in 0.3 to 3 s.

### What I compared

- **The program**, on 14 odd notes: empty, no final line break, a lone CR, only CRs, CRLF, emoji and joiners, NUL, a byte order mark, U+2028 and its kind, Unicode blanks, only line breaks, a line of over 250,000 characters, and names with `?#%"'`. All four runners gave the same pages.
- **The text functions** (`text-functions.sw`): about 40 functions on 41 odd texts, 737 lines of output, the same in all four.
- **Files** (`files-odd.sw`): bad UTF-8, links, a looping link, a pipe, an unreadable file, and names that are empty, too long or contain NUL. All four agree except that two rare errors are worded by the system (`Too many levels of symbolic links` or `ELOOP: …`).
- **Python's HTML parser** on the pages of the large, the odd and a huge set: every tag balanced, no repeated `id`, and none of 29,695 links inside the site dead.
- **`eval`**: see finding 1.

## What is proved

| | Theorems in `Spec.sw` | Limits |
|---|---|---|
| (a) | `escapeIsSafe`, `unescapeEscape` | none |
| (b) | `pageWellNested`: a small reader of tags gets through any page and ends outside every element | the reader is mine; `<meta>` and the doctype are exceptions named in it |
| (c) | `contentsAreTheHeadings`: same links, same words, same order; `anchorsDiffer` | none |
| (d) | `linkedNotesAreBuilt`, `everyLinkLeadsSomewhere`, `filesDiffer` | links in the article, not those to the index or from it |
| (e) | `lineIsKept`: the parts of a line, with their marks, are the line; `paragraphIsShown`; `unmarkedLineIsShown` | **partial**: nothing says that `blocks` keeps every line of the file, and lists and code blocks have no theorem of their own |

`audit` warns that its random inputs never met the conditions of `linkedNoteIsThere`. They can be met: the test "nothing wrong" is a clean set of notes.

## Findings, heaviest first

### 1. Misleading: `eval` gives back a call of a `decreasing` function instead of its value

`eval-stops.sw`: `halvings` is an ordinary function with `decreasing n`.

```
$ stitchwort run eval-stops.sw
9
$ stitchwort eval eval-stops.sw 'halvings 1000'
Probe.halvings 1000: Nat
$ stitchwort eval eval-stops.sw '[halvings 1000, 2 + 2]'
[Probe.halvings 1000, 4]: List Nat
$ stitchwort eval eval-stops.sw 'halvings 1000 == 9'
True: Bool
$ stitchwort eval eval-stops.sw '"${halvings 1000}"'
"9": Text
```

Expected: `9: Nat`. What happened: the call comes back, with exit 0 and no note. The last two lines show that it can be computed. The REPL does the same. In my program, `eval Read.sw 'blocks "a *b* c"'` gave `parts = Pages.Read.inlinesFrom [] ['a', ' ', …]`, which looks like a bug in my parser. The guide says only that `eval` "evaluates an expression". Cost: 2 minutes. Known: I found no ticket; SW-9317 (done) was another case of `eval` not running a call.

### 2. Slow (memory): JavaScript on one long text

`long-line.sw N` makes a text of 4N characters and splits, escapes, sorts and groups it. Peak memory, with a limit of 2,000 MB:

| N | native | JavaScript |
|---|---|---|
| 100,000 | 288 MB | 832 MB |
| 200,000 | 399 MB | 853 MB |
| 300,000 | 492 MB | 1,502 MB |
| 500,000 | 694 MB | stopped at the limit |

My program does the same: one note with a line of 2.0 million characters takes 611 MB natively, and passes 2,000 MB as JavaScript. Without the limit it might finish; I didn't try. 200,000 short lines are fine (496 MB). One recursive function alone isn't the cause (`js-memory.sw`: 4 million elements in 595 MB, native 155 MB). `--reference` took 62 s and 1,410 MB at N = 100,000, where native took 1 s. Known: I found no ticket for it.

### 3. Missing: `cases` and `byFacts` don't see that `'<' ∉ ['<', ..rest]` is impossible

`contradiction-in-membership.sw`. With `3 ∉ [3, ..xs]` among the hypotheses, `cases` closes any goal. With a character instead of a number:

```
[E-CASES] Error: `cases` found nothing to split on, and nothing closes the goal
  Note 1: goal: 1 = 2
  Note 2: the goal isn't stuck on anything `cases` can take apart, and neither `byComputing`, a contradiction, a hypothesis, `arithmetic` nor deciding it (as `byDecision` does) proves it; give this case's proof as `cases then t`
```

What works is `Void.impossible (h (Inl byComputing))`. Cost: about 1 minute. Known: no ticket found.

### 4. Missing: no `f.induct` when a pattern names three or more characters

`induct-refused.sw`. `['a', 'b', ..rest]` gets its induction principle. `['a', 'b', 'c', ..rest]` doesn't, nor does `"&lt;" ++ rest`, which is how one writes any unescaper. `doc` says so, in the kernel's words:

```
Not generated:
  Probe.three.induct  the kernel refused the generated proof (E-TERMINATION: can't show that `Probe.three.induct` terminates: this recursive call might not terminate: the 5th argument, `['b']`, isn't seen as smaller than `x`)
```

The function itself is accepted. I proved (a) without it. Known: near SW-9108 and SW-9281 (both done), which mended one literal; this is what is left.

### 5. Missing: three everyday facts about `Text`, and `search` buries the answer

`text-lemmas.sw` tries six facts with `auto`. `"" ++ t = t` and associativity hold by computing. These aren't in the library, and I proved the first two myself and went round the third:

- `t ++ "" = t`
- `Text.concat [t, ..ts] = t ++ Text.concat ts`
- `m.toText = n.toText → m = n` for `Nat` (the library has `Text.toNatToText`, from which it follows)

The sixth, equal characters make equal texts, **is** there twice (`Text.ext`, `Text.toListInjective`), and `search` finds it when asked. I had proved it again without finding it.

Searching for what isn't there gives no hint that it isn't:

- `_ ++ "" = (_: Text)` has 26 matches, the first ones equations of error messages, some from the library's own tests: `Http.Tests.ResponseReader.line (Err why) = "refused: " ++ …`.
- `_ ∈ List.filter _ _ ↔ _` lists SQL and graph lemmas first. The fact exists as `List.memFilter`, in one direction. `memFlatMap`, `memFilterMap` and `memSortOn` are `↔`, while `memFilter`, `memMap` and `memAppend` are one-way, with `…Intro` and `…Elim` partners, so the name doesn't tell you which you get.

Cost: about 2 minutes. Known: SW-4603 (backlog) is about search's first pass hiding general lemmas. I found nothing on the three facts.

### 6. Misleading: "universe mismatch" for a `let` that needed its type

In `Spec.sw`, in `filesDiffer`, write `let notIndex := isThere =>` without its type:

```
[E-MATCH-MOTIVE] Error: generalising this `match`'s scrutinee makes its type ill-formed
 626 │ ╭─▶       let (name, named, same) := List.memMapElim pageFile "index.html" (notes.map .name) isThere
 627 │ ├─▶       (fresh name named).right (sameFileSameName name "index" same)
     Note 1: a top-level helper with a written signature can always do what this `match` would: define one and call it
     Note 2: checking the type it would have: universe mismatch (expected something of type `Type`, but this has type `Prop`)
```

There is no `match` in sight, and the fix, a type on the `let`, isn't mentioned. **I couldn't make it small**: four short programs of the same shape check. Cost: 1 minute. Known: SW-5603 (backlog) is about this wording, SW-3562 (backlog) about types not known yet.

### 7. Slow: the first `search` checks the whole library

330 files with one worker: it went over my 2,000 MB limit after 27 s, then took until 4 minutes after the start, over several runs that each kept what was done. Once per compiler version and user. Known: SW-7810 (done) made it once per user.

### 8. Missing: a program can't make a folder

`pages build notes site` fails if `site` isn't there: `site/index.html: no such file or folder`. The guide says that `write` never creates one; nothing else does. Known: left out on purpose, `docs/proposals/file-io-and-text.md`, line 245. For a program that makes a site it is the first thing a user trips on.

### 9. Small ones

- **`"${a < b}"` is refused** though `"${a == b}"` works: "no `Show` instance for `Prop`" (`proposition-in-text.sw`). `(a < b: Bool)` is the way; the message doesn't say.
- **`rewrite` can't prove `[b, ..rest] ≠ []`** for a rule's condition (`rewrite-premise-cons.sw`). The message is clear, and `auto` in that place works.
- **A byte order mark stays in the text**, so `# Title` at the start of such a file isn't a heading. All runners agree. The guide and `docs/syntax.md` don't mention it for `Files.read`.

## Five mistakes on purpose

One at a time, each then put back.

| Mistake | Proofs | Tests | Does the message lead there? |
|---|---|---|---|
| Attribute value not escaped | `readAttr` | 1 of 15 | Yes: counterexample `value = "\""` |
| `</tag>` left out | `readHtml` | 3 of 15 | Yes: expected `… ++ ["</", tag.name, ">"]`, found without it |
| Headings on the page all numbered 1 | `headingsOfBlocks`, `addressesOfBlocks` | **none** | Yes: counterexample with two headings, `section-0` against `section-1` |
| Inner list items left out of `check` | `addressesOfBlocks` | **none** | Partly: the goal shows `items.map Item.line`, but it is one of two long terms to compare |
| Lines of a paragraph run together | `noHeadingsInLines`, `addressesOfLines`, `linesAreShown` | **none** | In the third error, yes: `left: ""`, `right: "\n"`. The first two only say that a rule's left side isn't in the goal |

The proofs noticed all five, my tests two. In the fourth, the program would have called a set of notes clean with a dead link in it.

## The change: numbered lists

`1. one` starts a numbered list. Lines new or changed: program 25, tests 9, **proofs 5**. It took under a minute.

- The compiler named every place: four patterns with "`Bullets` has 2 fields, but this pattern has 1", then one rule that still said `Ul`.
- No theorem's statement changed, and (e) still holds for each line.
- **The theorems didn't notice what the change loses**: a list that starts at 7 is shown from 1, and a paragraph that starts "1990. A good year" becomes a list. Both are my choices, and both fall in the gap in (e) above.

## Judged

What was good:

- **The messages.** A false statement gets a counterexample with both sides and the first difference. Goals are shown as written and as computed. Several told me to delete a step that did nothing.
- **Proof by induction over the HTML tree**, which goes through a list of children, worked at the first try.
- **Names can be guessed**, and `doc NAME` shows a function's equations and theorems.
- **Quick answers**: almost every check took a second or less, so I tried things rather than thought about them.
- **Files**: every failure is a value with a sentence in it, and a file replaced through a link keeps the link.

What the proofs cost: 770 lines for 510 of program. About 160 of them are the reader of tags and what it does with each piece. Most of the rest are short inductions saying that a function goes through `++`. I reshaped the program once for a proof: a pattern `['*', ' ', .._]` became an `if`, which made it simpler to show that the parser ends.
