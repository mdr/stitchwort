# The old bug tickets: which are gone (SW-8931)

28 December 2026. The board's open bug tickets up to SW-7700 (backlog and
next), 216 of them, tried against batch 97's compiler (`24b4261486`) and
its standard library. No ticket and no code was changed.

| Class | Tickets |
|---|---|
| Gone | 42 |
| Real, seen today | 57 |
| Partly | 15 |
| Parked on a decision or another ticket | 26 |
| Not checked, or not reproduced | 76 |

**Nothing false got past the kernel in anything tried here.** That is not
an audit: the probes were for these tickets, plus a rerun of SW-5687's 27.

How to read the tables:

- "Read" means the code was read and nothing was run.
- A ticket is under Gone only if its own reproducer (or one recorded on it)
  now behaves, or the change that mended it is known. Where only a
  reproducer of mine behaves, it is under Not checked, as "not reproduced".
- Some rows under Gone rest on less than the others: 1843, 2078, 2593,
  2974, 3627 and 5326 were read, not run; 2653, 2829 and 4303 rest on
  earlier passes; 5360's test wasn't run; 4046's original case, in
  tools/fmt, wasn't tried; 5504's three shapes are mine.

## Gone

| SW | What | Evidence |
|---|---|---|
| 859 | postponable lambda settles a shared type too early | the ticket's three `twice` cases (A, B, C) all check |
| 1263 | `cases` after `rewrite`, in an arm | `aoc/src/Aoc/Year2020/Day04/Proofs/Rules.sw` `yearChars` now is the very proof the ticket says fails |
| 1843 | a kept stuck unfolding is never recomputed after a new solution | mended by a4d6f980b2 (SW-8755): a stuck unfolding is made again once there are more solutions, as `docs/core.md` says. Read; the ticket has no reproducer |
| 1846 | `.field` on a receiver whose type is a stale stuck call | the audit's reproducer, `(mk h 3).pred`, checks |
| 1968 | formatter depth | 100,000 nested brackets, applications, lists and a `+` chain, 20,000 `if`s: E-RESOURCE "nested too deeply to parse", exit 2, no crash |
| 2078 | possible panic when an unknown is solved with a value of another type | the panics are now `ResourceError::IllTyped`: 9950e458df (SW-6959), c028f5b4f2 (SW-6958), 89e882ec14 (SW-6960, SW-6962). Read, not run |
| 2270 | same-definition argument try leaves a transitivity break | conversion now takes any two proofs of one proposition as equal (`docs/core.md`, rule I); the review's triangle, all three sides, checks |
| 2593 | search panics on ill-typed solutions | same mends as 2078. The unmerged branch `lane/SW-2593` (typed holes) is an idea left over, not a bug |
| 2653 | hover and `--counterexamples` differ | the ticket's own reproducer gave the same answer in both, three times (SW-5099's pass, 29 Nov); not rerun |
| 2829 | a carried `rewrite` motive fails later with a confusing message | the reproducer it names is now `examples/accept/rewrite-decision-plain-first.sw` (SW-5099's pass); the wish for a stricter check is all that is left |
| 2974 | `value::project` panics on another type's constructor | same mends as 2078 |
| 3261 | a broken theorem header in a std file gives E-USES-FAILED for its dependents | in a copy of std: only the header's own error, nothing for its two dependents; the other half was d1f8d16601 |
| 3421 | `match` on a call of a bounded search runs out | the notes' 13 lines (10,000 steps) check at once |
| 3422 | a pure `map` at the end of {Fail} code runs in Fail | the notes' shape, `Result.okInjective` and all, checks |
| 3425 | a type's nickname is lost through record fields | `.widen` is found through a field, a map, a pattern and a `let` |
| 3468 | E-MATCH-MOTIVE on a let-bound proof as second scrutinee | the ticket's own probe checks |
| 3483 | fuzz mutants of 2024 days 4 and 6 take over 90 s to refuse | the ticket's four mutants, made in a copy: 24, 2, 2 and 1 s (the last is now a valid proof) |
| 3627 | `fmt` takes any two multi-line tokens as the same | their values are compared by the tree check (`same_program`, d9b0978ad0, SW-3610). Read, not run |
| 3691 | should field accessors be offered as imports | `import Probe.Types.Lexeme (size)` is a valid import, so offering it is right: not a bug |
| 3741 | `match` refines one place but not the same test inside another definition | 3341e71ecf (SW-3758); `examples/accept/match-refines-uncovered-copy.sw` names this ticket and checks |
| 3780 | W-MATCH-NOT-FOUND from a named number match's default arm | the shape checks with no warning |
| 4046 | a hypothesis given the wrong number of arguments is slow | SW-5099's probe (`spread 30`, over 120 s then) now gives the right error in 1 to 4 s; the original, in tools/fmt, not tried |
| 4269 | `fmt` breaks inside a call in `match induct (…)` | breaks before `match induct` and keeps the call whole |
| 4303 | unifier: eta before unfolding | bc256b182 and f104f7721 (SW-4434), and two earlier passes; not rerun |
| 4366 | `fmt` breaks a long `match induct` header mid-argument | as 4269 |
| 4932 | a refused equation over a tower of casts, 7.8 s and 1.9 GB | the ticket's file: 5 s and 431 MB, of which loading the library is most |
| 5053 | `fmt` breaks a type header mid-type | the ticket's probe breaks between parameters |
| 5098 | `doc NAME FILE` on a scratch file gives E-INTERNAL | a copied binary on a file outside the repo answers; so did two earlier passes. The ticket suspects a binary copied during a build |
| 5179 | E-ABILITY lands at the use of a `let`, not at the call | it lands at `(if c then xs else ys).map halve` |
| 5180 | an equation shows an unreduced redex | the goal after `rewrite` and `flag.induct`'s cases show `flag rest == None` |
| 5188 | the hook says Passed when it skips | the skip is shown (SW-3953), and 195e25b21f (SW-5514) finds a `target/<triple>/release` build, the case reported |
| 5206 | fuzz: a value read back outside its context panics | the ticket's trigger checks |
| 5240 | `let asProp: small x := less` refused | the ticket's three lines check |
| 5254 | a fact for `arithmetic` that uses a `let` whose lambda waited | the review's probe checks |
| 5256 | a rule's number literal is defaulted too early | the review's probe checks |
| 5257 | a `calc` step through such a `let` | the review's probe checks |
| 5326 | a glued call keeps a stuck unfolding after its unknowns are solved | a4d6f980b2 (SW-8755), as 1843; read, no reproducer |
| 5360 | a search test panics "applying an equation" | that place now gives IllTyped (9950e458df, SW-6959). The test itself wasn't run |
| 5504 | `patlet::proposition` misses a stuck call into Prop | `patlet::stuck_proposition` now covers it (7a28aaecae, SW-8419); three shapes check |
| 5719 | kernel unit tests for `check_ctor`'s loop | both are in `crates/core/tests/it/kernel.rs` (SW-5650): `nested_constructors_are_checked_in_a_loop`, `a_bad_field_deep_in_nested_constructors_is_rejected` |
| 7057 | hover from a carried-over cache entry | SW-7315 found it is by design; the test's fix is its own ticket, SW-7319 |
| 7579 | `cases` on a membership joined with another equation | both shapes check |

## Real

R1 to R6 are in "Reproducers" below. The other reproducers are on the
tickets or in the reviews they name.

| SW | Kind, size of the mend | What | Evidence today |
|---|---|---|---|
| 929 | wrong refusal, medium | `match` last resort: generalise at the end | the ticket's probe: E-CANNOT-INFER. Rare |
| 1419 | std parser too lenient, small | `Parse.all` accepts a stray `\r` | theorems that `"12\r"` and `"12\n\r"` parse to 12 check |
| 1543 | wrong refusal, medium | `Parse.readsMap` on a parser written as a record | R1 below; the `let` form and a call both check. First reproducer |
| 1842 | wrong refusal, large (SW-1866) | stale calls inside a constructor's arguments | the audit's `pickHead [?b]`: E-TYPE-MISMATCH, also with SW-8755 in |
| 1844 | wrong refusal, large (SW-1866) or small alone | a tactic doesn't evaluate its goal afresh | `pickBoth x (Both byComputing algebra)`: E-ALGEBRA; `byComputing` in its place works |
| 1901 | internal, small | glue switched by hand in `decide_from` | read: `crates/elab/src/auto.rs:3891` |
| 2872 | cost, medium | a goal that names a big computation | five goals on `countDown 100000 [] = []`: 2 s, about 0.4 s each |
| 3070 | wrong refusal, small | gluing off: a `match e:` equation has no type as written | fails only with STITCHWORT_GLUE=0 |
| 3075 | wrong refusal, small | gluing off: the sides of an `∧` | the same |
| 3106 | wrong refusal, small | gluing off: a fact with no written type | the same |
| 3309 | wrong refusal, medium | clause lambda with a record pattern given to `Parse.one` | E-CANNOT-INFER; `[t := Placed]` mends it |
| 3437 | wrong refusal, medium | a proof search in a lambda runs before a later argument fixes its type | `lambdaFirst`: E-ARITHMETIC "needs to know the goal" |
| 3673 | wrong refusal, medium | a tuple lambda nested in another lambda | the ticket's probe: E-TYPE-MISMATCH, expected `(_, q)` |
| 3689 | wrong refusal, small | a line starting with `_` read as a `calc` step | the ticket's probe: E-PARSE |
| 3775 | wrong refusal, medium | E-PARTIAL-MIXED from a guessed dot-call cycle | `examples/reject/partial-mixed-dot-guess.sw` still refused |
| 3812 | test-only, small | the reference evaluator and a Float's bits | read: `compact_or_lazy` gives None for a Float |
| 3834 | cost, test-only, small | the reference evaluator writes literals as Succ^n | read: no cap in `nat()` |
| 3901 | wrong refusal, medium | an untyped lambda applied on the spot | `((a) (b) => a.length + b.length) [1] [True]`: E-CANNOT-INFER |
| 3996 | cosmetic, small | `fmt`: a closer after own-line comments, with its own comment | unchanged; which layout is right is undecided |
| 4001 | cosmetic, small | `fmt`: `rewrite <- -- c` | unchanged; whether it is a bug is undecided |
| 4059 | wrong refusal, medium | a recursive theorem passed whole to a lemma | the ticket's probe: E-TERMINATION |
| 4298 | wrong refusal, medium | no `f.induct` for a call on a grandchild in a lifted match | g4: E-TERMINATION |
| 4299 | wrong refusal, medium | no equation for an overlapped arm with a lifted match | g5: E-NO-EQUATION for `g5.eq2` |
| 4651 | internal, medium | evaluation leaves an over-applied folded call | read: `docs/core.md`, known gap G12, no reachable case known |
| 5096 | wrong exit code, small | `dev tree --spans` | "0 not parsed" and exit 1 |
| 5110 | poor message, small | a text too long to hold | `Text.repeat "ab" 3000000000`: "took more evaluation steps than allowed" |
| 5117 | poor message, small | E-REFL suggests a local `def` that can't work | note 2 on `body-match-calls-owner` unchanged |
| 5129 | poor behaviour, small | a stack overflow leaves the terminal in keys mode | read: `on_fault` still exits without restoring it |
| 5178 | cosmetic, small | `fmt` of `(match …).map f` | `.map` hangs, its argument on the next line |
| 5207 | poor message, medium | `size size`: the kernel refuses what the elaborator made | `size size = size size` is refused by the kernel at a generated name; nothing false gets in |
| 5236 | wrong answer from a tool, small | `uses` misses a reused lambda helper's owner | `uses isBig2` leaves out the theorem whose text names it |
| 5243 | wrong refusal, medium | `rewrite` can't find a `%` that computed away | R2 below: `rewrite rows, columns` fails, `rewrite columns, rows` works |
| 5245 | wrong warning, medium | `audit`: "0 of 1500 cases" on easy hypotheses | reproduced with `claim ∈ claims`, `claim.rect.contains point` |
| 5316 | poor message, small | E-AUTO-NONE says to write a `Decidable` instance | still does for a record of laws |
| 5390 | wrong refusal, medium | `(f: Type -> Type) (x: f a)` | E-UNKNOWN-NAME `a` |
| 5432 | test tool, small | `web/serve.sh` | read: still Python's server |
| 5718 | missing tests, small | the kernel audit's new angles as soundness examples | the seven probes are still refused with the right errors; `examples/soundness` has nothing naming the audit |
| 5730 | wrong refusal, small | no way to name `Spot.%compare.time` | E-PARSE; the way round it is documented |
| 6377 | wrong refusal, large | alike definitions with a lambda leaf, stuck on the match | bare still E-REFL; R3 below: `wrapA q x = wrapB q x` checks but applied to 3 it doesn't |
| 6466 | wrong refusal, medium | `Eq.cong` with a lambda giving a function | "expected `_b`"; an earlier fix was taken back (64de3dade0) |
| 6480 | wrong refusal and cost, medium | a big literal unfolded into Succs | `p.first + 100000000000000`: E-RESOURCE, 4 s, 1.1 GB |
| 6858 | wrong refusal, medium | a `type`'s fields are read outside an abstract type's home | in a copy of std's `BiMap.sw`: E-ABSTRACT on `result.forward`; the same as a `def` is fine |
| 7204 | poor answer, medium | `search --at` with `a + 2 ≤ b + 2` | searches `a ≤ b`, so `monoAdd` isn't found |
| 7320 | internal, small | two switches read directly | read: `equations.rs:2595`, `auto.rs:3839` |
| 7329 | wrong refusal, medium | a `match` that uses a local `def` through a `let` or `auto` | R4 below: E-LOCAL-DEFINITION twice |
| 7344 | internal, small | `untouched.rs` counts only variables | read: line 283 |
| 7527 | rule to settle, small | an unread constant's work is dropped | the program still ends, its huge constant never computed |
| 7543 | wrong behaviour on Linux, small | `nohup stitchwort check` | read: `crates/cli/src/main.rs:3292` still has its own signal set |
| 7558 | wrong warning, small | W-ARRAY-COPY under `State.run` | still warns |
| 7587 | tooling, small | `nix develop` reinstalls the hooks | read: `flake.nix` 514-527, at every entry |
| 7610 | wrong refusal, small | a theorem's implicit type also written as `[a := a]` | E-UNKNOWN-NAME; a `def`, or `[a: Type]`, is fine |
| 7643 | cost, medium to large | nested catches through `let`s | R5 below: 4, 5, 6 deep: 1, 5, 23 s; 8 not in 60 s. It is the check, not the build |
| 7646 | cost (runs until stopped), medium | a huge number and a rule with unknowns | the ticket's five shapes: stopped at 25 s |
| 7647 | cost, medium | `search --lemmas --at` with a huge call | 17 s and 1.4 GB, past its 10 s (was 34 s) |
| 7664 | wrong behaviour, small | `run --js` leaves node running | run: node still ran after stitchwort was killed |
| 7665 | cost (runs until stopped), medium | `rewrite j`, j about something else | the ticket's u17: stopped at 25 s |
| 7666 | wrong advice, small | L-REWRITE-UNUSED | r42: the rule it calls unused can't be removed, `byComputing` alone fails |

## Partly

| SW | What | Done, and what is left |
|---|---|---|
| 1979 | panic hygiene | done: the NO_ETA guard (SW-4719); `LeafPath` is gone. Left: `search.rs:2755`'s catch, and 1901 |
| 2264 | stale calls rechecked three deep | SW-8755 remakes a call's own unfolding, and a call four deep now checks. Left: BLOCKED_DEPTH is still 3; and R6 below fails one deep, where `[b := True]` checks (probably SW-1866's) |
| 2694 | internal terms in E-REFL's note | comparisons print as written. Left: `((a ∈ xs): Bool) = (a ≤ 3 && a ≠ 2)` prints `(List.decMem a xs).holds` for `a ∈ xs` |
| 3085 | `.read` on a Witness-bound `holds` | works on a real test. Left: the gluing-off half, as 3106 |
| 3375 | the equation of a guarded arm with a hole for its body | the equation now carries its guard, `∀ (guard: 4 ≤ x) => …`. Left: the small test it asks for, not looked for |
| 3466 | friction from SW-3418 | the `h.impossible` part is out of date. Left: both arms still E-REFL, with clear notes |
| 3650 | friction from Toy++ | §2.5 checks. Left: §2.4 `hidden` (E-REFL `_measure _x`), §2.6 `useLater` (E-TYPE-MISMATCH) |
| 4037 | findings from SW-4023 | importing a method now says what to write. Items 2 and 3 not rebuilt |
| 4517 | `rewrite etaTwo _` | checks. Left: E-REWRITE-NOTHING prints `x y => _y` |
| 5192 | `firstInvalidFrom.induct` refused | E-NO-INDUCT now gives the reason. Left: that shape still has no induction principle (as 4298) |
| 5448 | effect rows after SW-5435 | the bracketed lambda is fine (57b9334d95, SW-5451). Left: `compose double (x => x + 1) (x => odd x)`: E-ABILITY; plain `odd` works |
| 5495 | `--expand-facts` prints an unrelated `cases` | not seen. Left, new: it prints `(k.read h).impossible`, which doesn't check (E-CANNOT-INFER) |
| 6966 | arm-by-arm decision after a retry | stage 1 done (baeb9adf2d, SW-7316). The rest waits on D4123 to D4125 |
| 7000 | `auto` tries `arithmetic` only when the module reaches it | a note now says so. Left: `0 < n` from `2 ≤ n` still depends on an unrelated use elsewhere in the file (D4097) |
| 7330 | a note naming the `let` | the wrong E-MATCH-MOTIVE is gone. Left: no such note on E-LOCAL-DEFINITION |

## Parked

Listed as they are. "Still …" is there where a probe had been run anyway.

| SW | What | Waits on |
|---|---|---|
| 1059 | 2024 day 5's rule order | D2157 |
| 1060 | 2024 day 14's even grids | D2158 |
| 1605 | an unannotated thunk `let` for an effectful parameter | D3998; still E-TYPE-MISMATCH |
| 1847 | `rename`'s checks re-evaluate a stale call | SW-1866 |
| 1978 | a step limit that skips an equation lemma | the rule is agreed (D2770 to D2773), the change isn't made |
| 2222 | trip journal | D3220 |
| 2639 | conversion keeps 1.6 KB a level | memory limit, D3474 and D3754 |
| 2673 | a cache folder copied with a project is trusted | D3757: leave it |
| 2956 | a 2^128 literal given to a decreasing function | memory limit, D3754 |
| 3331 | `same_heads`' sealed-call branch | waits on 3330 |
| 3868 | a self-hosted formatter message | tools/fmt is frozen |
| 3977 | `f !!b` | needs a decision |
| 4212 | `fun` read as a parameter name | tools/fmt is frozen |
| 4602 | `let size := …` before a `match` | waits on a D question; still E-CANNOT-INFER |
| 4837 | carried-over cache hits and the core's digest | needs a decision |
| 4843 | the reference validator skips silently | needs a decision |
| 4887 | four checks over 2 GB | memory limit, D3754 |
| 5208 | three mutants over 2 GB | memory limit, D3754 |
| 6422 | equations between types | design: std's lemmas take their type in Type; still E-UNIVERSE |
| 7209 | an effect row in an `Ops op res` branch | D4107 |
| 7210 | `Quot.lift` whose result is a computation | D4107; only std can name the type |
| 7211 | a goal prints one step in | waits on a D question; still so |
| 7325 | decision helpers hash differently after a retry | D4123 to D4125 |
| 7385 | catch-all facts for grouped helpers | D4134; still E-TYPE-MISMATCH |
| 7402 | which `?` a fast run stops at | D4135 |
| 7676 | a request that might not finish can't be kept | kernel question; still E-POSITIVITY |

## Not checked

The first fifteen were tried and not reproduced. The rest need an editor, a
browser, a build, another machine or a long run, or have no known input.

| SW | What | Why not |
|---|---|---|
| 1270 | `rewrite … at h` misses `Text.take` terms | not reproduced: four shapes of mine check; the original isn't recorded |
| 3084 | some `==` facts read wrongly | not reproduced by two earlier passes; the days themselves not tried |
| 3271 | implicit record not inferred through Reads | not reproduced: three shapes check; the ticket's gb2.sw wasn't kept |
| 3731 | examples recheck std's Parse files | not reproduced from a scratch folder; not tried in `examples/` |
| 3848 | mutual row-polymorphic functions | not reproduced: a small pair, calls in `let`s and in a `match`, checks |
| 4067 | coverage needs an explicit `never` arm | not reproduced: a two-shape rule checks without one |
| 4532 | `--expand-walk` output doesn't check | `walk-nested-bind.sw`'s does; the one named is in tools/fmt |
| 5054 | matching on a parameter when the goal is a Prop record | not reproduced: one outer match checks |
| 5216 | W-MATCH-NOT-FOUND's note | not reproduced: no warning on an alike definition |
| 5244 | `algebra` and `let k := q - h` | not reproduced: my two forms check |
| 5246 | impossible arms at a quarter's corner | my version fails for the plain corner too, so it isn't the ticket's; the real one is in 2018 day 3's `Quadtree.sw` |
| 5262 | W-NO-EFFECT after a type mismatch | not reproduced in two forms |
| 5499 | two lambda judgements | not reproduced: four probes behave |
| 5529 | `Eq.subst` with a dependent-proof motive | not reproduced: `Bounded.same`, rebuilt, checks |
| 7363 | kernel debug output on programs that check | not reproduced: two catch-all probes print no refusal |
| 1453 | a large paste | browser |
| 1969 | stack overflow on the language server's thread | editor; the process now has a handler with a message (SW-5126), so probably gone |
| 2633 | a changed file outside any project | editor |
| 3218 | Rust compiler crashes | Overmind's builds |
| 4895 | stale hover race | editor |
| 5372 | an old language server's colours | editor |
| 5457 | scope after a checker restart | browser |
| 5600 | a cancel just before a job starts | editor, a race; never confirmed |
| 5659 | 2024 day 22 has no cache entry | browser |
| 5660 | WebKit's cache lacks four days | browser |
| 7549 | a link with a line after a failed load | browser |
| 2585 | crashes on Overmind | machine; 5034's flipped bits are a likely cause |
| 4502 | `dev/fmt-twin` batch mode | needs tools/fmt over all the goldens |
| 4429 | brackets before `->` in the two formatters | tools/fmt |
| 5467 | no LeftArrow in the self-hosted lexer | tools/fmt |
| 3822 | a trailing comment after the last `->` | internal to `tidy.rs`; fmt can't parse the case |
| 4103 | "can be deleted" on arms that are needed | only known in tools/fmt |
| 2668 | SameStatement and a re-proved theorem | needs the trial API |
| 2772 | a kernel test in a debug build | needs a build |
| 2884 | the reference evaluator's stack | needs a test edit |
| 4634 | STITCHWORT_BIG_READBACK's follow-ups | debug output, no input named |
| 4652 | steps depend on what was checked before | needs whole tools/fmt runs |
| 4908 | stack overflow in a lane's release build | needs a kache build |
| 6579 | a proof search test | 728 s; the test was rewritten since (SW-7156) |
| 6800 | alike chains run out | 4,000 deep checks natively; the ticket is about the browser's stack |
| 6822 | hashing nested helpers | the browser's stack |
| 2418 | walks that write a shared value as a tree | an audit; fuzz runs |
| 2449 | the soundness fuzzer's memory | long fuzz runs |
| 5482 | a fuzz stack overflow | long fuzz run; didn't come back on 2 Dec |
| 5729 | `solveAtMost`, 250M steps | the probe's folder is gone |
| 1648 | `Parse.runsOneOfFirst` under `rewrite` | needs the old day 19 proof |
| 1902 | dot-call tables replay a stale failure | no input known |
| 1926 | effect rows: retry before settling | read: the planned `settle_own_empty` isn't there; no failing input |
| 1931 | a std file that fails to check | needs a long-lived session |
| 1967 | compiling for the runtime becomes fallible | 3,000 nested sums run; deeper runs out of memory first (SW-5118) |
| 2604 | walks that take no budget steps | a claim about time, no reproducer |
| 2776 | `same_closure_solved` stays exponential | internal, never confirmed; the function is still there |
| 2787 | uncharged recursion down `let` chains | memory runs out first (SW-5118); `probe::walk` still doesn't count a `let` |
| 3041 | decisions stuck inside | internal, no input |
| 3143 | stack guard through `force` | needs a small test thread |
| 3237 | "the definition last entered" | internal, no input |
| 3330 | undoing a failed nested comparison | needs a unit test; the taken-back fix is on `lane/SW-3330` |
| 3841 | `--counterexamples` misses one | two earlier passes didn't reproduce it; not rerun |
| 4677 | two stuck casts of different shapes | no reproducer known |
| 4687 | marks kept through an undone solution | no reproducer known |
| 4692 | display choices by conversion | an audit |
| 5029 | SW-5017's review findings | internal; one needs a compiler bug to reach |
| 5109 | `mark()`/`reset()` and instance obligations | an audit |
| 5161 | value-deep walks with no cap | an audit; the functions are still there |
| 5250 | clause-lambda reuse drops column data | no reproducer known |
| 5327 | the queue and a bare unknown's arguments | never seen failing |
| 5437 | `check --std` passes an ambiguous constructor | a user file gives E-AMBIGUOUS, as it should; std not tried |
| 5468 | readers of computation types | an audit |
| 5489 | types found by name alone | an audit |
| 6294 | `compare_named` at the end of an application | no reproducer known |
| 6321 | a failed attempt's helpers stay | no reproducer; the ticket itself says it could be closed |
| 7044 | `search_pending` and set-aside obligations | no reproducer known |
| 7135 | W-ARRAY-COPY copies the optimiser's rules | needs bodies past the optimiser's limits |
| 7550 | printing a goal inside the equation probe | its effect was never confirmed |
| 7634 | STITCHWORT_DIRECT_RESIDUALS' message | read only where it is mentioned |
| 1699 | a `rewrite` with several rules ends in the wrong resource error | the file it names, m6.sw, was never kept |

## Reproducers

**R1 (SW-1543).** `b` is refused with E-TYPE-MISMATCH; `a` and `c` check.
The program has to be written as `a` or `c` for the proof's sake.

```stitchwort
import Std (Parse, Nat, Char, List, NonEmptyList)
type Ticket = { fields: List Nat }
def Written (spec: List Char → NonEmptyList Nat → Prop) (read: List Char) (value: Ticket): Prop :=
  ∃ (v: NonEmptyList Nat) => spec read v ∧ value = { fields = v.toList }
def numbers(): {Parse Char} NonEmptyList Nat := Parse.sepBy1 Parse.nat (() => Parse.char ',')
def build (v: NonEmptyList Nat): Ticket := { fields = v.toList }
def viaCall(): {Parse Char} Ticket := build (numbers())
def viaRecord(): {Parse Char} Ticket := { fields = numbers().toList }
def viaLet(): {Parse Char} Ticket :=
  let v := numbers()
  { fields = v.toList }
theorem a [spec: List Char → NonEmptyList Nat → Prop] (h: Parse.Reads numbers spec):
    Parse.Reads viaCall (Written spec) := Parse.readsMap numbers build spec h
theorem b [spec: List Char → NonEmptyList Nat → Prop] (h: Parse.Reads numbers spec):
    Parse.Reads viaRecord (Written spec) := Parse.readsMap numbers build spec h
theorem c [spec: List Char → NonEmptyList Nat → Prop] (h: Parse.Reads numbers spec):
    Parse.Reads viaLet (Written spec) := Parse.readsMap numbers build spec h
```

**R2 (SW-5243).** E-REWRITE-NOTHING, looking for `a % width`: rewriting
`a / width` first turned `a % width` into `a - b / width * width`.
`rewrite columns, rows` checks.

```stitchwort
theorem rowsFirst ∀ (a b width: Nat) (rows: a / width = b / width) (columns: a % width = b % width):
    a / width * width + a % width = b / width * width + b % width := rewrite rows, columns
```

**R3 (SW-6377).** `whole` checks, `applied` is E-REFL.

```stitchwort
def wrapA (q: Bool) (x: Nat): Nat → Nat := match q with | True => (m: Nat) => m + x | False => (m: Nat) => m
def wrapB (q: Bool) (x: Nat): Nat → Nat := match q with | True => (m: Nat) => m + x | False => (m: Nat) => m
theorem whole ∀ (q: Bool) (x: Nat): wrapA q x = wrapB q x := byComputing
theorem applied ∀ (q: Bool) (x: Nat): wrapA q x 3 = wrapB q x 3 := byComputing
```

**R4 (SW-7329).** E-LOCAL-DEFINITION on `weight`. With `x + 1` for `x + m`
the same shape checks.

```stitchwort
def autoUses (xs: List Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else 0
  def weight (x: Nat): Nat := x + m
  match xs.minBy weight with
    | None => 0
    | Some chosen => chosen
```

**R5 (SW-7643).** `python3 docs/reviews/SW-7581-probes/seqg.py N nest`, then
`check`: about five times longer for each catch more. What runs is still
"checking Main.body", unfolding `Effect.rowOp`.

**R6 (SW-2264).** `p1` is E-TYPE-MISMATCH: "this has type `… pick True 5 =
pick True 5`" where `5 = 5` is expected. Where `pick` takes the number as a
second parameter instead of giving a function, it checks, also four calls
deep.

```stitchwort
def flip (b: Bool): Bool := match b with | True => False | False => True
def pick (b: Bool): Nat → Nat := match b with | True => n => n | False => n => 0
theorem l1 [b: Bool]: b = b ∧ pick (flip b) 5 = pick (flip b) 5 := Both byComputing byComputing
theorem p1: False = False ∧ pick True 5 = 5 := l1
```

## Found on the way

No ticket was looked for beyond a search of the board for the first.

- `type Claim = new (0 = 1)`, or any `new` of a proposition such as
  `type Small (n: Nat) = new (n < 3)`, is E-INTERNAL: "deriving `Show` for
  `Claim` failed … this is a bug in the compiler". As a record,
  `{ proof: n < 3 }`, it is fine. The board has no ticket for it.
- `fmt` took over 40 s (stopped) on one body with 20,000 `let` lines;
  20,000 `if`s and 100,000 nested brackets are refused at once.
- `check --expand-facts` can print a term that doesn't check: see 5495.
