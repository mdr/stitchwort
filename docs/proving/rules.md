# The rules, with their reasons

Part of the [proving guide](../proving-guide.md), which has them in short.

The guide is for an AI agent proving theorems in Stitchwort: AoC proofs, the
roguelike's, std's. It holds the rules a proof lane follows, the workflow
that works, which tool fits which goal, what the common errors usually mean,
and the performance traps. Every rule comes from something our own lanes ran
into ([agentic-proving.md](../research/agentic-proving.md) §5, `aoc/NOTES-2024.md`,
`games/rogue/PROOFS.md`, `games/rogue/NOTES.md`). The skill file of card C21 in
that note is the model: in that paper, a short list of rules and pitfalls
took one model's shortcuts (`assume`s left in proofs) from 18 to 0.

These aren't style. A lane that breaks one has to say so in its report.

1. **Never weaken a statement to make a proof go through.** Don't change the
   conclusion, don't add a hypothesis, don't narrow a type. If a hypothesis
   really is needed, add it, and list it in the report under "Not proved",
   with why the statement is false or out of reach without it. Our lanes did
   this every time (8 cases, all disclosed: agentic-proving.md §5 J). For example, AoC day 8
   proves part 2 only for antennas on the map, and says why that's needed:
   antennas at rows 100 and 101 below a 1 by 1 map would break it (aoc/NOTES-2024.md:2090–2096).
   Day 19 states that every theorem takes `Striped patterns`
   (aoc/NOTES-2024.md:6042); day 21 that `part1Correct` and `part2Correct`
   assume `Optimal` (aoc/NOTES-2024.md:7016).
2. **Prove against a spec written in the problem's own words**, kept apart
   from the program. The AoC days have `Spec/Spec.sw`, which reads like the
   puzzle (`aoc/src/Aoc/Year2024/Day06/Spec/Spec.sw` quotes it: "If there is
   something directly in front of you, turn right 90 degrees"). The proofs
   then say the program computes what the spec says. A spec copied from the
   program proves nothing. On day 4 the spec caught a bug that a test had
   recorded as correct (aoc/NOTES-2024.md:803–822). A spec bug is reported
   as a bug, not modelled around.
3. **Run `stitchwort audit` on the namespaces you touched before reporting,
   and read every line** ([workflow.md](../workflow.md#how-a-proof-lane-finishes),
   [syntax.md](../syntax.md#auditing-theorems-stitchwort-audit)). `✗` is a
   failure: fix it or list it under "Not proved". `!` is a warning: read the
   statement and decide whether its hypotheses contradict each other. For a
   vacuity warning (random inputs never met the hypotheses), add a closed
   witness theorem that applies it to arguments for every hypothesis
   (`theorem fooExample: … := foo 3 byComputing`); the warning becomes a pass
   and `--verbose` names the witness. Quote the summary line in the report.
4. **No new `opaque` definition just to get past a check.** `opaque` is
   honest when it stops the checker computing something it should only name
   ([performance.md](performance.md)). It doesn't make anything true, but it changes what later
   proofs can see. Each new `opaque def` gets a comment saying why
   (as `games/rogue/src/Rogue/Random.sw:11–14` has for `lcg`), and a line in
   the report.
5. **Report "not proved" honestly.** Unfinished (`?`), proved only under an
   added hypothesis, proved for a different statement, or only tested: each
   is "Not proved", with what's missing. "Tested on the examples" is not
   proved. "No counterexample found" is not proved.
6. **Break the program once, and check the proofs fail.** Change a `<=` to
   `<`, or drop a step; the proofs about it should stop checking, often with
   a counterexample. Our lanes did this by hand on 17 days, for example
   aoc/NOTES-2024.md:1772–1774 ("Changing the program's `last <= target` to
   `last < target` makes `canMakeReaches` fail with a counterexample").
   Put the program back afterwards.
