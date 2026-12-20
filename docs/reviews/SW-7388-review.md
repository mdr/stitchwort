# SW-7388 review: constant literal characters and known functions in records

Reviewer: Opus, 20 Dec 2026. Branch `lane/SW-7388`, commit 825b185495
(`crates/rt/src/opt.rs`, two rules), plus one fix made in review.

## Verdict

**Merge, with the review's fix.** Neither rule can miscompile: the IR the
optimiser works on is pure (effects are `Effect.Comp` values performed by
the runtime, and no IR expression aborts), constants are shared through
the pool by reference count so no consumer can update one in place, and
`Lit::Chars` was already a constant every back end handles (the lowering
makes it from the kernel's `Term::Chars`). The request exclusion is a
performance condition, not a correctness one. Every probe agrees across
the machine, native code, the reference evaluator, JavaScript and main's
binary.

One regression found and fixed here (7 lines, with a test that fails
without it): rule 1 broke the fold `%TextFromList(%TextToList(t)) → t`
for literals, since the inner call is now `chars"t"` before the outer one
is simplified; `Text.fromList "hé".toList` compiled to
`%TextFromList(chars"hé")` where main gives `"hé"`. `prim` now folds
`%TextFromList` of a `Lit::Chars` to the `Lit::Text`.

The loosened `handler_direct` test still guards unrolling (below); no
change needed.

## 1. Rule 1: `%TextToList` of a text literal is `Lit::Chars`

- **In-place updates.** Both runners load a constant by cloning it from
  the pool (`machine.rs` `Instr::Const`: `image.pool[k].clone()`;
  `n1.rs` `Instr::Const`: `clone_from` the pool slot), so the pool's own
  reference keeps the count at two or more. `CtorReuse`, `DropReuse` and
  `Unpack` all test uniqueness at run time (`unique(&cell.0)`,
  `Rc::get_mut`), never from a static claim, so a constant list is copied,
  not mutated. `borrow.rs` marks a non-plain constant `St::Own`, which is
  what any owned reference is; ownership there decides who drops, not
  whether the cell may be written. Probe: `("abc".toList.set n 'z').map
  up` called four times, `.reverse` of the literal, and the literal used
  in three places in one function, before and after a `set`: all copies
  print unchanged on machine, native, reference and JS, matching main.
- **Copy counts.** Machine and native run the same IR, so the same
  constant is cloned at the same points; `copy_model` and the reuse tests
  pass (below).
- **Long literals.** `str_chars` builds the list in a loop, and `Fields`'
  `Drop` frees a chain with a work list, so there is no recursion at
  either end. Probe: a 200,000-character literal filtered, measured and
  reversed agrees everywhere. Cost to note: the list is now built when the
  code is generated and kept for the program's life, even on a path that
  never runs (about 64 MB more peak RSS for that probe: 285 MB against
  main's 221 MB). Real programs' literals are short; if embedded inputs
  become common, a length cap on the rule (keep `%TextToList` above, say,
  4 KB) would bound it. Not a blocker.
- **Non-ASCII.** `Lit::Chars` holds the `str` and `str_chars` walks
  `chars()`, so code points, not bytes: `"héllo→🎉ß".toList` is 8
  characters, prints the same, and `stripPrefixBy` against it matches,
  on all four runners.
- **JavaScript.** `crates/js` compiles kernel terms (`Term::Chars` in
  `js/src/expr.rs`), not this IR, so the pass never reaches it; `run --js`
  of the probes agrees anyway.
- **Missed fold (fixed).** See the verdict. Hashes and results were
  unaffected; only the instruction count of programs that round-trip a
  literal through a list.

## 2. Rule 2: a record with a known function gets its other fields bound to `let`s

- **Evaluation order, duplication, dropped work.** The fields become
  `let`s in field order, each bound once, so nothing is computed twice and
  array operations meet their arguments in the same order (uniqueness
  unchanged). A field the body no longer reads is dropped by `let_with`'s
  `0 => return body`, which is the optimiser's policy everywhere and is
  sound because the IR is pure and total: an effect is an `Effect.Comp`
  value sequenced by `%EffectBind` before the record is built (in the
  probe, `{ items = failing n, same = Text.sameChar }` with `failing`
  calling `Fail.fail` still fails for `n = 5`, and an `IO.readLine` in a
  field is still read, the next `readLine` getting the following line).
  The IR has no aborting primitive (`Abort` is an ability); `Unreachable`
  only stands for arms that can't happen.
- **Other effectful shapes.** `%EffectBind` and the other effect natives
  are `Prim`s, not `Ctor`s, so the rule never splits them; a resumption
  or a lambda that performs is a value, and binding a value to a `let`
  changes nothing. So "don't let-bind anything effectful" isn't the
  condition: nothing is effectful at this level. What the exclusion
  protects is the *shape* handler removal recognises: a request
  `Call(L(op), done-k)` with its operation's argument in place. Splitting
  it is still correct (the operation goes to the effect runtime), only
  slower, as the lane measured (scan 70.6 G with requests split).
- **Scope of the exclusion.** `Some(*t) != self.cx.types.comp` guards all
  three triggers, not only the new one, so a request is no longer split
  by the old `small_data` trigger either (it was, on main, whenever its
  operation's argument was small data under unrolling). That is the right
  general condition for this site: every `Effect.Comp` constructor is a
  shape the direct-style pass matches, and keeping requests whole can only
  give handler removal more to work with. A request nested in a non-comp
  record is still bound to a `let` whole, never split. Measured flat on
  bridge, disk and octopus.
- **Runtime texts.** A probe parser picking from texts built at run time
  (`"${line}()"`) runs with 0 operations routed on the lane, and its
  165,000 `Text.sameChar` calls on main are gone (compared directly in a
  `stripPrefixBy` copy).

## 3. `handler_direct::literal_lists_of_alternatives_unroll_and_agree`

The test now asks for `on[1] >= off[1]` (copies of `oneOfFrom`). Dumping
both programs: with unrolling off the lane makes `oneOfFrom[20]` (first
alternative `word`) and `oneOfFrom[13]` (`letters`' first), and with it on
`oneOfFrom[41]` (`word` again) and `[13]`; main made none off and one
(`[40]`, `word`) on. In every case the copy's `Cons` arm recurses into the
generic `oneOfFrom[handled]` with the rest of the list a run-time value,
so `oneOfFrom`'s extra copy on main was a copy on its first argument,
which the lane now makes without unrolling too; it never counted
per-element unrolling. Unrolling in handler twins is still guarded
strictly by `List.find` (`pick`'s twin): `find[…][handled][2]`, `[3]`
and `[4]` appear only with unrolling on; and in plain code by `firstSome`
(`%match1[39]`, `[40]`). So the test still guards what it says; no
tightening needed.

## Evidence

All with `STITCHWORT_TEST_THREADS=2 NEXTEST_TEST_THREADS=2 nice -n 19`,
one at a time.

| Run | Result |
|---|---|
| rt `it`, excluding the four sweeps | 168 of 169 passed; `lower::a_function_nothing_reaches_is_dropped` fails, as on the base (SW-7383) |
| rt lib (`kind(lib)`) | 87 of 87 passed |
| native `it`, excluding `examples_agree` and `aoc` | 128 of 129 passed; `reuse::the_depth_note_counts_copies_as_their_original` fails with both rules switched off too: it is the base's, fixed on main by 19323d5fa0 (SW-7383) |
| cli `running`, `copy_model` and `run::` (with the fold fix) | 55 of 55 passed |
| `lower::a_literal_and_its_comparison_are_known` with the fold fix | passes; fails without it (`%TextFromList(chars"hé")`) |

Probes (`run --machine`, `--native`, `--reference`, `--js`, and main's
binary), all agreeing: a literal's list updated with `set` and then
`map`, four calls of the same function and the literal in three places; a
non-ASCII literal; a record with a known function and a field that calls
`Fail.fail`, and one whose field reads a line of input; a parser over
50,000 repetitions (`Parse.sepBy` of `Parse.text "mul("`), and over 3,000
lines with run-time texts; a 200,000-character literal.

## Findings

- `Parse.oneOf` over a literal list in a handler twin isn't unrolled past
  its first alternative, on main or here: the copy's `Cons` arm calls the
  generic `oneOfFrom[handled]` with the rest of the list (`[Parse.nat,
  between]` in the test) as a run-time value, so those alternatives are
  called through closures. Worth a ticket under stage 5.
- A text literal's list is built at code generation and kept for the
  program's life; a cap on the literal's length would bound it if large
  embedded inputs appear.
