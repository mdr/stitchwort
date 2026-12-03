# Big-O bounds for AoC 2026 days 1 and 2: the plan (SW-5602)

**Status:** 2 December 2026. A planning note from a paper lane; nothing in the tree
changed. It builds on [cost-bounds.md](cost-bounds.md) (stages 0 to 2 merged, stage 3 on
`lane/SW-5565`, reviewed in `docs/reviews/SW-5565-cost-stage3-review.md`). Two decisions
for Matt (§3, Q-FAIL and Q-MAP); the rest are the orchestrator's calls.

The goal (Matt, 2 Dec 2026): "add Big O bounds for my 2026 Day One and Two Advent of Code
solutions ... treat that as the priority goal". The code is
`aoc/src/Aoc/Year2026/Day01/Day01.sw` (38 lines) and `Day02/Day02.sw` (56 lines).

How claims are marked: **[probed]** run today with the stage 3 binary
(`.claude/worktrees/SW-5565/target/release/stitchwort`) on scratch copies of the two days
and on std functions, by stating `X.time args = 0` and reading the result or the
`E-NO-TIME` reason; **[checked]** read in the code at the place given; **[inferred]**
reasoning, not run; **[estimated]** a number I expect.

## 0. In plain words

**The problem.** Both days are short, but between them they reach nearly every gap the
cost work has left: functions that can fail (`{Fail}`), instance methods (`Ord`, `Add`),
`Map` (a quotient, with no balance proof), and the merge sort's `n log n`, which nobody
has proved.

**The change.** Six enabling lanes, three of which can start now in parallel, then one
lane per day to state and prove the bounds.

**What it should do.** Day 2 gets its natural bounds: part 1 O(n), part 2 and the whole
run O(n log n), all proved. Day 1 gets the same class, O(n log n), once `Map`'s balance is
proved (stage 6, several Opus lanes). Before that it gets a weaker bound that is proved
all the same, O(n · d) with d distinct IDs (so O(n²) at worst), or O(n log n) resting on
two trusted, tested table entries for `Map`. Which of those is Matt's call (Q-MAP).
Estimated critical path: about 2½ hours of lane estimates to both days at the first
level, which past cost lanes suggest runs nearer 1¼ hours; balance adds 2¼ to 3¾ hours of
estimates (§4).

## 1. The target theorems

Sizes, in the problem's words:

- Day 1: `n` = the number of IDs (`ids.length`), `d` = the number of different IDs
  (`(idCounts ids).length`, at most `n`), `L` = the input's length in characters.
- Day 2: `n` = the number of instructions (`program.length`), `L` = the input's length.

Statements are in stage 3's syntax (`f.time ∈ O (g) where n := …`, docs/syntax.md "Time
bounds"), with `n log n` written `n * (n.log2 + 1)`: `Nat.log2 1 = 0`, and the `+ 1` keeps
the bound positive at `n = 1` (the review's point that `O` of a bound that is 0 somewhere
forces the cost to be bounded there). They would live in a new `Proofs/Cost.sw` beside each
day's correctness proofs, with no change to the solution files [sketch].

### Day 1 (Dusty Shed)

| Theorem | Statement | Class | Natural? |
| --- | --- | --- | --- |
| `parseIdsLinear` | `parseIds.time ∈ O (m) where m := input.length` | O(L) | Natural. Needs `{Fail}` time. Each line's error message (`"… '${line}'"`) is built whether or not the line parses (arguments are strict), which costs O(line) per line: still O(L). |
| `idCountsBound` | `idCounts.time ∈ O (n * (n.log2 + 1)) where n := ids.length` | O(n log d) ⊆ O(n log n) | Natural with balance. Without it, the provable statement is `O (n * n)`. |
| `idCountsFine` (optional) | `idCounts.time ∈ O (n * (d.log2 + 1)) where n := ids.length, d := (idCounts ids).length` | O(n log d) | Truer, but a size defined through the function being measured reads oddly. Leave it out unless Matt wants it. |
| `productOfFirstThreeLinear` | `productOfFirstThree.time ∈ O (d) where d := ranked.length` | O(d) | Natural. `rest.any` walks the rest of the ranking. |
| `part1Bound`, `part2Bound` | `solvePart1.time ∈ O (n * (n.log2 + 1)) where n := ids.length`, the same for part 2 | O(n log n) | Natural. The sort is O(d log d), the Bag O(n log d), and d ≤ n. |
| `dayBound` | `solve.time ∈ O (m * (m.log2 + 1)) where m := input.length`, for `solve` = parse then both parts | O(L log L) | Awkward in two ways: `main` is `{IO, Fail}` and has no time function, so the statement is about a pure-of-IO wrapper; and it needs `ids.length ≤ input.length + 1`. See below. |

### Day 2 (Fulminating Farmland)

| Theorem | Statement | Class | Natural? |
| --- | --- | --- | --- |
| `parseProgramLinear` | `parseProgram.time ∈ O (m) where m := input.length` | O(L) | Natural. Needs `{Fail}` time (`Color.fromLetter` fails on a bad letter, inside `List.map`). |
| `distanceToConstant` | `distanceTo.time ∈ O (1)` | O(1) | Natural, and provable today: `distanceTo.time Blue Red = 8` [probed]; an exact `≤ 8` by cases over 36 colour pairs, or by its two branches. |
| `part1Linear` | `solvePart1.time ∈ O (n) where n := program.length` | O(n) | Natural. Needs `sumBy`'s `Add` dictionary. |
| `furthestFirstBound` | `furthestFirst.time ∈ O (n * (n.log2 + 1)) where n := program.length` | O(n log n) | Natural. With six colours a counting sort would be O(n), but this is the code as written: a merge sort makes Θ(n log n) comparisons. |
| `part2Bound` | `solvePart2.time ∈ O (n * (n.log2 + 1)) where n := program.length` | O(n log n) | Natural, but `solvePart2` is written point-free (`solvePart1 ∘ furthestFirst`) and `solvePart2.time` doesn't exist today (§2). |
| `dayBound` | as day 1's, `O (m * (m.log2 + 1)) where m := input.length` | O(L log L) | As day 1. |

### The whole run (`main`)

Neither `main` can have a time function: it reads and prints (`{IO}`), and IO's cost is
its handler's. "The whole of main's work" is therefore stated about what `main` does
between the read and the prints. Two ways:

1. **A wrapper in the proofs folder** (recommended, the orchestrator's call): `def
   solve (input: Text): {Fail} (Nat, Nat) := let ids := parseIds input; (solvePart1 ids,
   solvePart2 ids)` in `Proofs/Cost.sw`, plus a theorem that `main` is `IO.readAll`, then
   `solve`, then two prints (or just a doc line saying so). The solution files are
   untouched. Its bound follows from the parts by `Cost.addMax`, `Cost.comp` (with
   `Nat.log2Mono`) and the size lemma `ids.length ≤ input.length + 1`.
2. Restructure `main` around such a `solve`. That changes Matt's code for the tool's
   sake; not worth it.

`IO.print "${…}"` adds the cost of showing two numbers, O(digits), which no statement
needs to mention.

## 2. What each function's time needs

Probed by naming `X.time` on small arguments with the stage 3 binary. "Derives" means
`f.time` is generated today; the number is its value on the probe's arguments.

| Function | Day | `.time` today [probed] | What blocks it | Covered by |
| --- | --- | --- | --- | --- |
| `Text.lines` | 1 | Derives: `"a\nb"` → 23. Linear walk (`Text.linesFrom`) [checked] | Nothing; needs an O(L) lemma | New, in the size-lemma lane (L5) |
| `Text.toNat` | 1 | Derives: `"12"` → 24, by its definition (`readDigits`) | Nothing for the class. It is a native at run time (`registry.rs`), so its counted cost is the definition's, not the runtime's | SW-5566 (stage 4 table); not on the critical path |
| `Option.orFail`, `Fail.need` | 1 | `E-NO-TIME`: "performs abilities" | `{Fail}` time | New: L2 (Q-FAIL) |
| `Fail.fail` | 1, 2 | `E-NO-TIME`: "performs abilities" | `{Fail}` time | L2 |
| `Text.trim` | 2 | Derives: `" a "` → 35 | Nothing for the class; a native at run time | SW-5566 |
| `.chars` | 2 | The `MkText` field, a projection: free. `Text.toList.time "ab"` = 1, though the runtime's `toList` builds a list, O(L) | Nothing for the class (the `map` after it walks the same characters) | SW-5566 |
| `List.map` | 1, 2 | Derives at the pure row (`List.mapTimeIs`, stage 3). Both days call it with a lambda that may fail, at the `{Fail}` row, which stage 3 refuses | `{Fail}` time, at a row with an ability in it | L2 |
| `List.toBag`, `Bag.fromList`, `Bag.add` | 1 | `E-NO-TIME`: `Bag.empty` → `Map.empty` → `Map.ofRaw` "computes with a quotient"; `Bag.add` → `Map.Tree.insertWith` → `Ord.compare` "returns a function" | The `Ord` dictionary; the quotient; balance for a log bound | SW-5596 (L1); new quotient lane (L4); stage 6 / SW-5535 (L7) |
| `Bag.entries` (`Map.toList`) | 1 | `E-NO-TIME`: "computes with a quotient" | The quotient | L4 |
| `List.sortOn`, `List.sortOnDescending` | 1, 2 | `E-NO-TIME`: `Ord.compare` "returns a function" | The `Ord` dictionary. The sort under it, `List.sortWith`, derives (`[3, 1, 2]` with `Nat.leq` → 21), but its O(n log n) is unproved | L1; new merge-sort lane (L3) |
| `List.any` | 1 | Derives: `[1, 2]` → 4 | Nothing; needs an O(n) lemma with a constant-cost test (as `List.mapTimeConstant`) | L5 |
| `List.zipWithNext` | 2 | Derives: `[1, 2, 3]` → 3 | Nothing; O(n) lemma | L5 |
| `List.sumBy` | 2 | `E-NO-TIME`: `Add.add` "returns a function" | The `Add` dictionary | L1 |
| `Function.uncurry` | 2 | Derives: → 4 with a cost-1 function | Nothing | – |
| `Color.index`, `Color.count` | 2 | `index` derives (1); `count` is a constant, free (stage 2) | Nothing | – |
| `distanceTo`, `Color.backFromRed` | 2 | Derive: 8 and 8 | Nothing; constant-bound lemmas | Day 2 lane |
| `%`, `-`, `*`, `+` on `Nat` | 1, 2 | Derive, constant at every size tried: `Nat.mod.time` 5 (at 7 % 3 and 70000 % 300), `sub` 2, `mul` 3, `add` 2, `compare` 3 | Nothing for the class: the natives `div`, `sub`, `mul` already count one each, and the extra calls are the definitions' wrapping | SW-5588 makes each 1; not needed |
| `solvePart2` (day 2) | 2 | `E-UNKNOWN-FIELD`: "`Function` has no field or function `time`". It has no parameters; its body is `solvePart1 ∘ furthestFirst` | Point-free definitions get no time function | New: L6 |
| `ContainerId` (`new Nat`) | 1 | A wrapper, free at run time [inferred] | Nothing | – |
| `main` | 1, 2 | `{IO, Fail}` | IO is out of scope by design | The wrapper, §1 |

Day 1's own definitions: `parseIds`, `solvePart1`, `solvePart2` and `productOfFirstThree`
are `{Fail}` (`E-NO-TIME`, "performs abilities"); `idCounts` is pure but blocked by the
Bag. Day 2's: `parseProgram` and `Color.fromLetter` are `{Fail}`; `solvePart1` is blocked
by `sumBy`, `furthestFirst` by `sortOn`; `distanceTo`, `Color.backFromRed` and
`Color.index` derive [probed].

So the blockers, by how much of the goal each holds up:

1. **`{Fail}`**: every parse, and all of day 1's parts.
2. **Dictionary methods** (SW-5596): every sort, the Bag, `sumBy`.
3. **The merge sort's `n log n`**: both days' headline bounds. `sortWith.time` derives
   today, so this proof can start now.
4. **`Map` through a quotient**, then **balance**: day 1 only. The quotient is a gap the
   staging in cost-bounds.md doesn't list (§3.4).
5. **Point-free `solvePart2`**: day 2's part 2 only; small.

## 3. Design gaps that need a decision

### 3.1 The time of a `{Fail}` function (Q-FAIL, Matt's)

**The problem.** `f.time` exists only for pure definitions, because an effect's cost
depends on its handler (cost-bounds.md §6.3). But `Fail` is a special case: its one
operation, `stop`, returns `Empty`, so no handler can resume the computation
(`std/Fail/Fail.sw`, the ability's doc) [checked]. Whatever the handler does, the
computation's own work ends at the first failure. So its cost up to that point doesn't
depend on the handler, and it is well defined.

**Options.**

- **A. Cost up to the first failure** (recommended). `f.time` for a `{Fail}` definition
  counts calls as now, and at a call that may fail it reads the callee's outcome, as
  `Fail.toOption` would: on failure it stops there, on success it carries on with the
  value. `Fail.fail msg` costs one call plus building `msg`. The handler's own work is
  outside, charged to whoever runs the handler (as a callee's work is charged to its
  caller). Covers every ability whose operations all return `Empty` (`Fail`, `Abort`);
  other abilities stay `E-NO-TIME`. Bounds then hold for every input, valid or not, which
  is what "O(L)" means to a reader. Map, filter and fold at the `{Fail}` row: the row
  glue (`bindIn` and the like) at a non-empty row is real work at run time, but bounded
  per call (the review's point on the specialiser's fallback), so it is charged as free,
  as at the pure row, and the docs say "up to a constant factor" for this row.
- **B. The success path only**: `f.time x` is the count on the assumption that every call
  succeeds, a hypothesis in each theorem (`parseIds input = Ok ids →`). Simpler to say,
  but a time function can't be defined without values for the calls that fail, so it
  would be a relation, not a function: more machinery and weaker statements.
- **C. Hand-written time functions** for each `{Fail}` definition. Trusted per function,
  the failure mode D3873 was chosen to avoid.

**Recommendation: A.** It is the derivation the code already does, plus one case for a
call that may fail. Statements read the same as for pure functions.

### 3.2 Natives: one step, or by size (no new decision)

D3873 decided this (the runtime's costs), and SW-5566 (stage 4) is the table. For these
two days it changes no class: every text native they reach (`toNat`, `trim`,
`toList`) either is followed by a walk over the same characters or works on one line, and
`Nat` arithmetic is constant at every size probed (IDs and distances are machine-sized).
The one under-count today is `Text.toList` at 1 where the runtime builds the list, which
the following `map` dominates. So stage 4 should run, but the day bounds don't wait for
it. The theorems' honesty does depend on it: until the table lands, "O(L)" is about the
definitions' costs, which here agree with the runtime's up to a constant [inferred].

### 3.3 Dictionary methods (orchestrator's call)

`Ord.compare` and `Add.add` are refused as "returns a function" because a method is a
projection of a dictionary. Two cases, both needed:

- **A dictionary parameter** (`List.sortOn [auto ord: Ord k]`): one cost parameter per
  method the definition calls, after the function parameters' (`compareTime: k → k →
  Nat`), exactly as stage 3 treats a function parameter. That is SW-5596 as filed.
- **A known instance** (day 1's `ContainerId` `Ord`, day 2's `Nat` `Add` inside
  `sumBy` at a known type): the caller passes the instance method's own time
  (`Nat.compare.time`), as stage 3 passes `g.time` for a named `g`.

This follows D3876's pattern, so it is an implementation call, not a new question.

### 3.4 `Map` and `Bag`: a quotient, and balance (Q-MAP, Matt's)

(Since built: `@[time]`, SW-5607, and balance, SW-5612. Which `Map` and `Set` operations
have a declared time and which are still missing is in
[map-set-times.md](map-set-times.md) §5.)

**A gap not in the staging.** `Map k v` is a record holding `Quot (Map.Raw k v)
Map.Raw.Equiv` (`std/Map/Map.sw:23-28`) [checked]: two trees with the same entries are
the same map. So a `Map` operation's time can't be a function of the map: the same map
can be a shallow tree or a deep one, and the runtime runs whichever representative it
holds. `Quot.lift` needs a function that respects the equivalence, and an exact call
count doesn't. That is why `Map.toList.time` is refused ("computes with a quotient")
[probed], and no amount of balance proof alone fixes it.

The fix, whatever Q-MAP decides: **a time through a quotient is a declared bound in
terms the quotient respects** (the map's size), with the proof that the representative's
derived time is below it for every representative. `Map.toList.time m := m.size + 1`,
proved from `Map.Raw.toList.time r ≤ r.size + 1` for every `r`; `Map.insertWith.time m
… := (compareTime-bound + c) * (H (m.size) + 1)`, from `Map.Tree.insertWith.time t ≤
… * (height t + 1)` and `height t ≤ H (size t)` for every tree that can occur. Those
`f.time` are upper bounds, not exact counts, and the audit checks `≤` for them. This is a
small, user-visible change to what `f.time` means for these functions; it rides on
Q-MAP.

**Balance.** For `H = log`, every tree that can occur must be balanced, so balance has
to be an invariant of `Map.Raw` itself (like `Ordered` and `Sized`), kept by every
operation that builds a tree: stage 6, 3 to 5 Opus lanes. Only `insertWith` matters to
day 1, but a property of "every representative" can't be proved for one operation alone.
For `H(s) = s`, nothing is needed: a tree's height is at most its size.

**Options.**

- **A. Proved now, weaker; proved and tight later** (recommended). With `H(s) = s`, day
  1's Bag costs O(n · d), so `idCounts`, both parts and the day are proved at
  `O (n * n)` (and `O (n * d)` in two sizes) within the first wave. Stage 6 then changes
  `H` to a logarithm and the same proofs give `O (n * (n.log2 + 1))`; only the Map
  lemmas' bodies change. Nothing is trusted at any point. Day 2 is unaffected.
- **B. O(n log n) now, on trust.** Declare `Map.insertWith` and `Map.toList` costs as
  table entries, like D3873's natives: trusted, with a growth audit on the machine.
  Day 1's headline bound lands in the first wave, but rests on two unproved entries
  until stage 6, and the Map doc's O(log n) claim stays unproved.
- **C. Wait for stage 6** before stating day 1's bounds. No interim result.
- *Not recommended:* a sorted-list Bag. It would make the proof cheap by making Matt's
  program slower (inserting into a sorted list is O(d), so the Bag would be O(n · d)
  at run time too), and it changes the solution to suit the tool.

**Recommendation: A**, with stage 6 started in the same wave so the tight bound follows.

## 4. The chain of lanes

Estimates from the cost lanes' actuals: stage 1 12 min (est. 40), stage 2 56 (est. 75),
stage 2 follow-up 21 (est. 50), stage 3 62 (est. 90). So cost lanes have run at 0.3 to
0.75 of their estimates, about half on average; the column "likely" is half the
estimate.

| # | Lane | Needs | Model | Est. | Likely | Matt? |
| --- | --- | --- | --- | --- | --- | --- |
| L0 | Merge SW-5565 (stage 3) after its review fixes | – | (in flight) | – | – | – |
| L1 | SW-5596: dictionary methods, a cost parameter per method, a known instance passing its method's time; `sumBy` and `sortOn` derive; audit shapes | L0 | Opus | 45 | 25 | No |
| L2 | `{Fail}` time: cost to the first failure (§3.1 A), `Fail.fail`, `need`, `orFail`, `map` at the `{Fail}` row; docs/syntax.md, E-NO-TIME, audit shapes including a failing run | L0, Q-FAIL | Opus | 60 | 35 | Q-FAIL |
| L3 | Merge sort: `List.merge.time ≤ xs.length + ys.length + 1`; the binary-counter invariant (slot `i` holds a run of `2^i`); `List.sortWith.time xs le leTime ≤ c * (k + 1) * n * (n.log2 + 1) + d` for a `le` costing at most `k`; then `sortOn`/`sortOnDescending` and their `O` forms after L1 | L0 (L1 for the last step) | Opus | 2 × 45 | 50 | No |
| L4 | Time through a quotient (§3.4): declared, proved bounds for `Map.toList`, `Map.insertWith`, `Map.empty`; `Bag.fromList ∈ O(n * (H d + 1))`, `Bag.entries ∈ O(d)`; with `H(s) = s` | L1, Q-MAP | Opus | 60 | 35 | Q-MAP |
| L5 | Size and linear lemmas: `ids.length ≤ input.length + 1` (`Text.lines`), `(idCounts ids).length ≤ ids.length` (from `Bag.memEntries`, `Bag.sumEntries`, `Bag.sizeFromList`), `program.length ≤ input.length`; `Text.lines`, `List.any`, `List.zipWithNext` in O(n) | L0 | Sonnet | 30 | 15 | No |
| L6 | Point-free definitions: `f.time` for a definition with no parameters whose body is a function (eta-expanded, so `solvePart2.time program` exists); `∘`'s time | L0 | Sonnet | 25 | 15 | No |
| L7 | Day 2's bounds (`Proofs/Cost.sw`): §1's day 2 table and the `solve` wrapper | L1, L2, L3, L5, L6 | Sonnet | 40 | 20 | No |
| L8 | Day 1's bounds at `O (n * n)` (Q-MAP A), and `O (n * d)` | L1, L2, L3, L4, L5 | Opus | 45 | 25 | No |
| L9 | Stage 6: balance as an invariant of `Map.Raw`, kept by every operation; `height ≤ c * log2 (size + 1)`; `H` becomes a logarithm; day 1 re-proved at `O (n * (n.log2 + 1))` | L4 | Opus | 3–5 × 45 | 70–115 | No (stage 6 is already planned) |

L7 is Sonnet: once the lemmas exist, the day proofs are composition with `Cost.add`,
`Cost.addMax`, `Cost.comp` and `Nat.log2Mono`. L8 is Opus because day 1 has more
interacting sizes (n, d, L) and the first use of the quotient bounds.

**In parallel.** L1, L2, L3 (first part) and L5 can all start as soon as stage 3 merges:
three build lanes plus a Sonnet one, within the three-lane rule if L5 waits for a slot.
L6 fits in any slot. L4 follows L1; L3's last step follows L1. L9 can start after L4
(it changes L4's `H`) and runs beside L7 and L8.

**Critical path** (estimates): L0 → L3 (90) → L7 (40) for day 2, about 2¼ h; L0 → L1
(45) → L4 (60) → L8 (45), 2½ h, for day 1 at `O(n²)`. Likely: about 1¼ h to both days at
the first level, with three lanes running. Day 1 at `O(n log n)`: L9 adds 2¼ to 3¾ h of
estimates (70 to 115 min likely, more if the weight-balance proof is as long as the
order proofs, about 900 lines in `Raw.sw`, cost-bounds.md §8).

**Total lane time** (L1 to L8): 390 min estimated, about 200 likely; with L9, 525 to 615
estimated.

**Where Matt is needed:** Q-FAIL before L2 starts, Q-MAP before L4 starts. Both can be
asked now; nothing else in the chain waits on him.

## 5. Questions for Matt

**Q-FAIL: time for functions that can fail?** *The problem:* most of both days' code
can fail (`{Fail}`), and time functions exist only for pure code. *The change:* a
function that can fail is timed up to its first failure, which is well defined because
nothing can resume a failure. *What it should do:* "parsing is O(L)" becomes a theorem
that holds on every input, valid or not; about a 35-minute Opus lane [estimated].
**[rec: yes, option A]**

**Q-MAP: how to bound day 1's Bag before Map's balance is proved?** *The problem:*
day 1 counts IDs in a `Bag`, which is a `Map`, and nothing proves `Map` is balanced; an
O(log n) step is a doc claim only. *The change:* prove day 1 at O(n · d) (O(n²) at
worst) now, with nothing trusted, and tighten it to O(n log n) when the balance proof
(stage 6) lands; the alternative is O(n log n) now on two trusted, machine-tested cost
entries. *What it should do:* both days have proved bounds in about 1¼ hours of lane
time; day 1's tight bound follows stage 6, 1 to 2 hours more [estimated]. **[rec: prove
O(n · d) now, tighten with stage 6]**

## Findings to file

- `Map` is a quotient, so no `Map` operation can have an exact derived time; cost-bounds.md
  §9's stage 6 (balance) doesn't cover this. Fold into L4.
- A point-free definition (`def solvePart2: Program → Nat := solvePart1 ∘ furthestFirst`)
  has no `.time`, and the error is `E-UNKNOWN-FIELD` ("`Function` has no field or
  function `time`") rather than `E-NO-TIME` with a reason. L6.
- `Nat.mod.time` is 5 and `Nat.sub.time` 2 where the runtime does one native operation
  each (already SW-5588).
- Day 1's `parseIds` builds its error message for every line, including the lines that
  parse, because arguments are strict: a cost of O(line) per line that the program
  doesn't need. Harmless for the class; a lazy message (`orFailWith (() => …)`) would
  avoid it if it ever showed in a profile. Not worth a ticket on its own.
