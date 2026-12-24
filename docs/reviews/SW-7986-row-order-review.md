# Review of SW-7986: a body checked again with its inferred rows sorted

24 December 2026. Independent review of `lane/SW-7986` at `e23f1b0849`
(`git diff main...lane/SW-7986`). The new build is the author's release
binary of that head; the baseline is the compiler of batch 39
(`scratchpad/ver-batch39/stitchwort`), both reading this worktree's
library (the lane changes only a doc comment in it). Probes are in
[SW-7986-probes/](SW-7986-probes/); `cmp.sh.txt` there is the script
that runs a probe on both builds and on `run`, `--machine`, `--native`,
`--js` and `--reference`, and compares all ten outputs.

## Verdict

**Merge after two small fixes** (both wording, no code): findings 1 and
2. No program was found that means something else, is newly refused, or
reports another error. The change does less than its docs say, and
costs more on a failing body than its page says.

## Findings

### 1. The law still can't be applied to a common shape of service; the library doc says it can (medium)

- **Input:** [exfail.sw.txt](SW-7986-probes/exfail.sw.txt): the lane's
  own `examples/accept/row-order-two-abilities.sw` with three lines
  added to the `Post` handler, a `Fail.toResult (() => …)` whose result
  is matched. The service's row holds `Fail`, as every service's does.
- **What happened:** `respond`'s second check fails with `E-DUPLICATE`,
  the first check stands, the routes' row stays `State, Emit`, and the
  theorem fails as before the lane: `E-REWRITE-NOTHING` after 13.9 s of
  CPU. The control,
  [exfailord.sw.txt](SW-7986-probes/exfailord.sw.txt) (the same with
  `Emit.emit` moved above `State.put`), checks on both builds, so the
  order is the cause, not the added handler.
- **Why:** the page's "those that kept the first check". A handler
  called where the row around it already holds the ability it handles
  (`Fail.toResult` in a `{Fail}` function, `Throw.toResult`, a second
  `zedding` inside a first) gets a row argument `e` that holds the
  ability; seeded, `{Fail | e}` names it twice. The fallback is for the
  whole declaration, so one such call anywhere in a body leaves all its
  rows unsorted. It is not rare: of my ten probes' declarations with
  rows out of order (the guide's desk included), 7 of 23 fell back, all this way (`p1` `main`, `p3`
  `fallback`, `p6` `lib`, `p9` `useSplit`, `exfail`, `exfailord`, the
  guide's `served`).
- **What should happen:** until the separate ticket about `{Fail | e}`
  is done, the docs shouldn't promise it. `Http/RouteLaws.sw` now says
  `_` finds the routes "whatever abilities its handlers perform"; it
  should say: unless a handler handles an ability the service's own row
  also holds, and then a named list is the way. Same in
  `docs/proposals/proving-a-service.md` ("SW-7986 put that right"). The
  duplicate-row ticket should say that it is what finishes SW-7986, and
  carry `exfail.sw.txt` as its test.
- Also from the control: a body whose own rows are in order but which
  has one such call still fires (the call's row argument is out of
  order), fails the second check and is checked three times, for
  nothing.

### 2. "At most three checks of a body" is three per pass, not three in all (low; wording, and a cost to know about)

- **Input:** [p8.sw.txt](SW-7986-probes/p8.sw.txt), a body with an
  error (`v.nope`) and a row out of order.
- **What happened:** `row_order fires=2 fails=2` inside
  `local_retries fires=1`: the body is elaborated six times, where the
  baseline elaborates it twice. `rows_in_order` wraps each pass of
  `local_retries`' loop, and that loop sits inside `settle_retried`,
  `variables_retried` and `propositions_retried`, each of which can run
  it again. The messages are the baseline's, byte for byte.
- **What should happen:** the claim (the page's "Cost", the doc of
  `rows_in_order`, the test file's header) should read "three times as
  many checks as before, at most", not "three checks". It doesn't grow
  with nesting: that part is true, and
  `row_order::rows_out_of_order_cost_one_second_check_however_deep`
  passes (run from the author's test binary).
- **The cost in practice** is a failing body, which is what an editor
  mostly sees: with a row out of order every failing check costs three.
  The page's own slow case (a failing theorem at 18.6 s of CPU on the
  baseline) would be near a minute when the failure isn't about order.
  Worth a ticket: remember across the loop's passes that the seeds
  didn't help, or skip the second check when the first error is not a
  comparison of types.

### 3. The check on seeded rows is weaker than its doc says (low; read, not reproduced)

`seeded_rows_hold_their_seeds` accepts a row that ended with exactly its
seed's abilities. A seed that reached a row it wasn't taken from passes
if that row's body performs a subset of the seed: the row ends as the
seed, wider than its body needs. The doc says such a row "fails this".
I couldn't make a seed land on the wrong row: the key (place, own row
or row argument, nth of those alive) held in every probe, including one
lambda checked three times at three types through an or-pattern
([p5.sw.txt](SW-7986-probes/p5.sw.txt): seeds `own row 0` and `own row
1` at one place, delivered right), two row parameters of one call
(`p9`), and a lambda checked again by `lambda_row` inside both attempts
(`p6`, `p10`). Undo cuts the births with the unknowns, so a sub-check
that is undone doesn't shift the count. A wider row is still a term the
kernel checked, and a handler is found by its ability, so the worst
case is a hash that depends on a neighbour, not a wrong program. Fix
the doc comment to say what the check does; no code needed.

### 4. Smaller notes

- A second check that runs out of stack passes that on to the
  declaration (`let _ = …restore_attempt(saved)`), and the third check
  then fails at once: a body that checked once could be refused. It
  needs a second check deeper than the first by the margin left; not
  reproduced, and I don't think it's worth code.
- The trace prints a seed's place as `file:line:col` of its start, so
  two seeds can print the same (`row argument 0 at
  RouteLaws.sw:462:4` twice for `Http.Tests.tallying`): they are two
  spans with one start. Printing the end too would save the next
  reader a fright.
- Hover and goals now show the sorted row (`Shape → {Amb, Log, Zed}
  Nat`, was `{Zed, Log, Amb}`). Expected, but user-visible and not in
  the page.
- A partial group's rows (those holding the recursion signature) are
  skipped, as the page says: `wander` in `p10` never fires.
- `row_order::rows_out_of_order_cost_one_second_check_however_deep`
  took over 60 s here (three fresh sessions, each loading the library,
  on a loaded machine); the four tests took 102 s together.
- The lane's prelude snapshot was recorded against batch 39's main;
  main is at batch 40, so it conflicts and is recorded again by the
  batch.

## The questions

**1. Can a program mean something else?** None found. Ten programs,
each on five runners and two builds, the ten outputs of each program equal:

| Probe | What it has | Second check |
|---|---|---|
| `p1` | two handlers of one ability nested three ways, `resume` twice, an ability with a parameter at two types | falls back |
| `p2` | the same handlers in four nestings round lambdas with inferred rows, a handler inside such a lambda, lambdas in lambdas, a row-polymorphic helper | kept, 4 of 4 |
| `p3` | `match` helpers and local functions in such lambdas | one kept, one falls back |
| `p5` | one lambda checked at three types (or-pattern) | kept |
| `p6` | row variables in signatures; `Throw`, `Fail`, `State`, `Emit` with `Fail.toResult` and `Throw.toResult` inside | 2 kept, 1 falls back |
| `p7` | recursion through such a lambda, a method, an instance, a test | kept, 4 of 4 |
| `p9` | a call with two row parameters | falls back |
| `p10` | a partial lambda; a partial group | kept; not tried |

A row holds an ability once (a lambda that uses `Cell Nat` and `Cell
Text` is a type error on both builds), so a position in a row names one
ability and sorting can't change which handler an operation reaches.
The one way to two of a kind, `{Fail | e}` with `e` holding `Fail`,
always ends in `E-DUPLICATE` when seeded and so keeps the first check's
terms: the change does nothing new there (`p3`'s `fallback` has the
baseline's hash exactly).

**2. State carried between attempts.** Nothing found.
- Generated definitions: `p3` has the same 57 declaration names on both
  builds (`rescued.%match1..3`, `fallback.%match1..2`), so helper
  numbering starts afresh; the fallback's hashes equal the baseline's;
  only `rescued`, its two helpers that mention the row, and `main`
  moved.
- Warnings and hints: `lint` prints the same on both builds, each
  warning once, on the kept and the fallback path.
- Navigation and goals ([p4.sw.txt](SW-7986-probes/p4.sw.txt), open
  goals in an earlier declaration, in a kept body and in a fallback
  body): the index has the same symbols, references and diagnostics,
  differing only in the order shown in rows; no goal lost or doubled.
- The check cache: a warm `hash --json` equals the cold one.
- Order of files and declarations: seeds are made and used within one
  declaration's body, and the sort key is a name (question 6).
- Not run: the flags the outer retries read
  (`proposition_waited` and the like) when set by a second check that
  is then thrown away. By reading, they can only cause one more outer
  retry of a body that already failed.

**3. The seed's key.** Finding 3.

**4. Accepted before, refused now; the wrong attempt's message.** None
found. Every failing body I ran gave the baseline's output byte for byte
(`p8`, and the broken drafts of `p1`, `p5`, `p7` as I wrote them,
including `E-TERMINATION` reported after a kept second check).
[exbad.sw.txt](SW-7986-probes/exbad.sw.txt), a wrong proof of the
lane's example theorem, reports another error than the baseline
(`E-REFL` in 0.75 s, was `E-TYPE-MISMATCH` in 18.6 s): that is the
service's row now being sorted, and the new message is about the proof
that is wrong. Steps: the further checks have their own limits and
running out of steps in one isn't passed on; stack is (finding 4).
`check` sets no deadline (only search does).

**5. The bound.** Finding 2. `with_local_retries` is never inside
another (its reset would wipe the outer body's unknowns), so there is no
retry inside a retry of the same kind; the guard on `row_seeds` only
serves the closure itself.

**6. The order.** `AbilityInfo::order` is (not in `Std`, full path of
the ability): the same key a written row is sorted by, from names in
the source only, so the same in any process, file order or cache
state. Two abilities of one name in two namespaces differ by path.
Renaming an ability can move hashes of rows it is in, as it already
does for written rows. `row_with` sorts the seeded abilities and the
lambda's known needs together, so a row made in the second check is
sorted whichever it got.

**7. Is this the right place?** Yes, given that a row is an ordered
list to the kernel. Comparing rows without regard to order where the
law is applied doesn't help: `Http.Routes {State Nat, Emit Text}` and
`Http.Routes {Emit Text, State Nat}` are different types to the kernel,
and by then the order is inside the terms (each operation's injection
is built from positions when the row is extended). So either the order
is known before the first handler is checked, which needs a check to
find it, or injections are put off (the page's option B, a much larger
change to how every operation in an open row is built). Per lambda or
per call would double with nesting; the body is the smallest unit that
doesn't. The price is in findings 1 and 2: it is all or nothing for a
declaration, and it multiplies the checks of a failing one.

## Not done

- No build of my own; the lane's four tests were run from the author's
  test binary, nothing else of the suite.
- No project (`aoc`, `games/rogue`, `tools/fmt`) checked or timed, so
  no figure for what the second checks cost across a project.
- The effect fuzzer before and after, which the page's first version
  asked for and "What was built" doesn't mention.
- No seed made to land on the wrong row (finding 3 is from reading).
- The language server (only `check --index`).
