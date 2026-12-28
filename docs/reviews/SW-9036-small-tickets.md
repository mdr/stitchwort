# Which small tickets are still true (SW-9036)

28 December 2026, 22:21 to 22:38. A paper lane with probes, so that build lanes
don't work on what is already fixed.

**How.** Each ticket's program was written small and run with the compiler of
c4c50324be and its library, three and a half hours older than this branch
(7ff98d80b9), where the code was read. The single-file probes were then run
again with lane SW-8815's last build (e8b786dd3d with that lane's changes) and
this branch's library: every output was the same. The counts in `aoc/` copies,
the trial's service and `lint --fix` on a project are from the older one only. Counts are by a text script over the
library, `aoc/`, `games/rogue`, `tools/fmt` and `apps/`, except where it says
that programs were run. "Not traced" means that I saw it fixed and didn't look
for the commit.

**In short.** Of 32 tickets, 2 are fixed, 8 are part fixed and 22 are still
true. Of the five new hints, two are worth building: SW-7874 (`cases then t`
with a `t` nothing uses) and, narrowed to programs, SW-9030. I would close
SW-9031, SW-9032 and SW-6720.

## Verdicts

Size is the change, not the tests: small is one function, medium a few.

| Ticket | Verdict | What is left | Where | Size | Matt? |
|---|---|---|---|---|---|
| 7660 L-SHADOW on parsers | true | 10 L-SHADOW and 4 L-LET-ELSE in `reader.sw`, as filed | `lint_shadow.rs`, `Expr::Match` and `head_variable` | small | no |
| 7796 three finds | part | only the guide's sentence on witnesses | `docs/guide/10-proofs.md:1769` | small | no |
| 8093 foldRight for a type | true | the advice can't be followed | `lint.rs`, `fold_diagnostic` | small | no |
| 8579 unused Throw | true | right about the body, but dropping it breaks the proofs | `lint_unused_ability.rs`, the note | small | no |
| 9030 pattern hides a constant | true | new hint, in programs only | `lint_shadow.rs` | medium | no |
| 9031 `x - y ≤ z` | true | don't build | | | no |
| 9032 own `length` | true | don't build | | | no |
| 6720 vacuous hypothesis | true for `lint` | don't build: `audit` warns of all six forms tried | | | no |
| 7874 unused `t` of `cases then t` | part | `cases then` with an empty type now reads `t`; the rest is silent | `cases.rs`, `lint.rs` | medium | no |
| 3542 E-NONEXHAUSTIVE | true | arm lines above the box; "alternative" | `missing.rs` (`merge`), `matching.rs` (`in_context`) | small | no |
| 3543 unclosed `(` | true | no label on the open bracket | `parser/cursor.rs`, `expect`; `recovery.rs` | small | no |
| 3544 `::` | true | "found `:`" | `parser/cursor.rs`, `unexpected` | small | no |
| 3793 three messages | part | swapped fold, and `∧` with variables; the E-RESOURCE one not reproduced | `numbers.rs:2791`, `check/checking.rs:3383` | small each | no |
| 5314 E-ARITY for `Monad Option` | part | `Monad Option` is accepted; a two-parameter type gets no advice | the mismatch in `check` | small | no |
| 5436 hidden constructors | true | all three parts | `lib.rs:7561` and `:10762`, `scope.rs` (E-IMPORT-UNKNOWN) | medium | no |
| 5988 `Nat.leq` and decreasing | fixed | not traced | | | |
| 7533 `axioms FILE NAME` | true | | `crates/cli/src/main.rs:6568` | small | no |
| 7787 `x.eq` | true | both parts, the first only for a definition | `equation_notes.rs:110`; unknown name `Eq` | small | no |
| 7813 sibling namespace | part | only the proof field with a default | field check, `records.rs` | small | no |
| 8428 sixth trial | part | `Last`; nine decimals; the rewrite part is mostly done | `import_hints.rs`; `Json/Codec.sw:292` | small each | no |
| 9018 "or handle it" | true | both parts | `effects.rs:1363`; the second waits, as its ticket says | small | no |
| 5178 `(match …).map f` | true | | `crates/fmt/src/printer/rules.rs`, and `tools/fmt` if a slice reaches it | medium | no |
| 5228 forall-arrow fix | true | naming both lints doesn't help | `crates/driver/src/lint_fix.rs`, `blame` | small | no |
| 5880 a name twice | fixed | SW-5887, SW-5888 (9bb5c2f56a, 621d1f396f) | | | |
| 6821 other let-else shapes | true | waits for D4100 | `lint_let_else.rs`, or lowering | small or large | D4100 |
| 5859 docs of lints | part | the sentence in `docs/testing.md`; the file half is SW-6023 (391a5f05f7) | `docs/testing.md` | small | no |
| 5561 audit note | true | | `crates/driver/src/audit.rs:441` | small | no |
| 6104 names of `all` lemmas | true | | `List/Append.sw`, `List/Filter.sw`, callers | small | no |
| 3491 facts of the toy | part | one fact: the length of `Text.repeat` | `Text/Text.sw` or its laws | small | no |
| 2865 `toBoolOfNot` | true | | `core/Decidable.sw`, 5 Rust files | small | see below |
| 9034 `postOnce`'s doc | true | | `Http/RateLimit.sw:140` | small | no |
| 2705 where a fact lives | true | | `docs/proving-guide.md` | small | no |

## The new hints

### SW-7874: build it, a little wider than filed

```stitchwort
theorem gone (n: Nat) (h: n < 0): n = 7 := cases n then nonexistentLemma n
```

prints `checked`, `0 hints`. So do `cases b then nonexistentLemma b` with
`h: b = True` and `k: b = False`, or with `h: True = False`. With `h: Empty` in
scope, the ticket's own program, `nonexistentLemma` is now an
`E-UNKNOWN-NAME`. The same proof as a `match` already gets `W-REDUNDANT` on
the arm.

**How often.** By text, 93 places write `cases … then t`: 9 library, 20
`aoc/`, 64 `tools/fmt`, none in `games/rogue` or `apps`. I replaced `t` by an
unknown name in 19 of the 20 in `aoc/`, in a copy, and checked those six
namespaces. **Four still checked**, so their `t` is never read:

- `aoc/src/Aoc/Common/Proofs/Plane.sw:73`, `:76` and `:79`:
  `cases heading then byComputing`
- `aoc/src/Aoc/Year2018/Day05/Proofs/React.sw:20`: `cases rest then fully.right`

There are four real places, not five: the library's and `tools/fmt`'s 73 were
not run. In none of the four is a case impossible. Each case closes by
computing or by a hypothesis before `t` is tried, so the hint should say "no
case needed this `then`", not "every case was impossible".

**Would a reader thank us?** Yes. It is a dead step, as in
`L-REWRITE-THEN-COMPUTING`, and it can hide a typo.

**Fix.** Drop `then t`. In a probe `cases h then byComputing` and `cases h`
gave the same hash, so *same term* is the class to try, and `lint --fix` can
apply it if the hint is a warning, or by name if it is a hint. The note must
come from the try that succeeded, and must see a `t` read in any case. A
`cases` inside another's `then` is tried several times.

### SW-9030: build it for programs, not proofs

```stitchwort
def limit: Nat := 100
def overLimit (n: Option Nat): Nat := match n with
  | Some limit => limit + 1
  | None => 0
```

prints nothing. With the name unused, `lint` gives `L-UNUSED-PATTERN`, which
doesn't mention the constant.

**How often.** 663 top-level constants. A pattern variable has the name of one
in scope **8 times**, none in the library, `games/rogue` or `apps`:

- `aoc/src/Aoc/Year2020/Day06/Proofs/Complete.sw:28`,
  `Proofs/Sets.sw:14`, `:23`, `:41`, `:56` and `Proofs/Parse.sw:23`, `:33`:
  `Both same questions`, where the constant is the list `questions`
- `tools/fmt/src/Fmt/LaysKinds.sw:196`: `Chunk text width`

All 8 are in proofs and none is a mistake, so none of those readers would
thank us. In programs and tests it fires **0 times**. So: quiet in a theorem's
proof, as `L-SHADOW` is for lambdas, and it costs nobody anything and catches
the trap. Never for functions: 1,073 pattern variables have a function's name
(890 of them in `tools/fmt`), as in `| Some instruction =>`.

The script reads arms and `let` patterns. It doesn't read lambda parameters,
punned record fields or a name reached by its full path.

**Fix.** None for `lint --fix`: `| Some m if m = limit` is another program.
The message should show that line, and the label the constant.

### SW-9031: close it

`theorem close (a b: Nat) (h: b = 1000000) (k: a = 0): a - b ≤ 1` checks with
no hint. On `Nat` the shape is in 11 library headers, 12 in `aoc/`, 1 in
`games/rogue`. Leaving out `n - 1`, five places to judge by:

- `aoc/src/Aoc/Year2026/Day02/Proofs/Longest.sw:19` and `:34`: how much
  further back a move steps; 0 when it doesn't is what is meant
- `aoc/src/Aoc/Year2024/Day19/Proofs/Table.sw:12`: fuel, and `index ≤
  stripes.length` is there
- `aoc/src/Aoc/Year2018/Day04/Proofs/Part1.sw:27`: a nap's length
- `crates/elab/src/std/Nat/Arith.sw:58`, `Nat.subLe`: about subtraction itself

Nobody there would thank us, and every firing would need an `@[allow]`. No fix
could be applied: the statement would change. The decision that subtraction
stops at 0 stands (`docs/proposals/subtraction.md`). A sentence in the guide
on stating closeness with addition would do more.

### SW-9032: close it

A file's own `length` beside `[1, 2, 3].length` prints nothing. By name alone
there are 16 files, nearly all a record's field or another type's method. With
the same type for the first argument there is **one**:

- `tools/fmt/src/Syntax/Parser.sw:343`, `isSome (wanted: Tok): Option Tok →
  Bool`, beside `.isSome` at 385 and 1069. A reader might thank us.

Four that a rule by name would wrongly report: `Aoc/Year2025/Day09/Spec/Spec.sw:50`
(`from`), `Aoc/Year2020/Day07/Day07.sw:43` (`colour`),
`Aoc/Year2020/Day12/Day12.sw:48` (`action`), `Aoc/Common/Grid.sw:109`
(`cells`). Without the dot call, 7 more definitions share a name and type with
the library's (`merge`, `count`, `trimEnd`, …), some on purpose, in a `Spec`.
The fix would be a rename, which the author chooses.

### SW-6720: close it, `audit` covers it

`lint` says nothing of `1 = 2`, `Some n = None`, `n < 0`, `True = False`,
`Succ n = 0`, or `n > 10` with `n < 5`. `audit` warns of all six, and names the
hypothesis for the first five: "no input made the hypotheses true (0 of 1500
cases), every one rejected by hypothesis `1 = 2`". It is rightly silent where
the conclusion is `Void`.

By text there are four such hypotheses, all deliberate:
`std/Doc/Places.sw:822` and `:825`, `games/rogue/src/Rogue/Proofs/Occupancy.sw:15`
(all three conclude `Void`) and `tools/fmt/src/Fmt/SpeltSlots.sw:609`
(`never: False = True`, an impossible case as a lemma). A lint quiet for
`Void` would fire once, on the last. What `audit` misses is another thing:
`(h: ∀ (n: Nat) => n < 5)` passes it silently, which a lint on constructors
wouldn't find either.

## The noisy hints

**7660.** `reader.sw` gives 10 `L-SHADOW`, all of one shape:

```stitchwort
match takeExact n [] rest with
  | Some (body, rest) => Done { head, body } rest
```

The hint is already quiet when the scrutinee starts from the variable
(`match seen.insertNew x with | Some seen`, D3805). In all 10 the matched
expression uses `rest` as an argument, and the new `rest` is what is left of
it. Proposal: quiet when the scrutinee mentions the name anywhere. That
silences the 10, and still reports a name that the scrutinee doesn't use. The
4 `L-LET-ELSE` are right and have a fix.

**8093.** The hint's advice is refused. `def Row2 (xs: List Nat): Type :=
xs.foldRight () (x acc => (Fin x, acc))` gives `E-UNIVERSE`: `List.foldRight`
takes no `Type` as its result. The left fold's hint has the same fault.
Leave out a definition whose result is a `Type`, beside `result_is_prop`.

**8579.** Both hints are right that the body never performs `Throw`:
`Service.sw:84` (`signUpWith`) and `OverPostgresTests.sw:441`
(`Sql.Tests.failing`). But I dropped it from `signUpWith` in a copy, and
`Book.Rule` then has two errors, `E-UNSOLVED`: `Sql.Steps` and `Sql.outcome`
take the type thrown from the row, "so nothing says what `r` is". Keep the
hint, and add to its note for an ability with a parameter that a caller may
then have to give the type (`[r := ApiError]`).

**7796.** SW-7794 (f6968872c8) did the first two: `rewrite at, k` with a
hypothesis called `at` checks, and a `match induct` binder named as the
call's argument is quiet. An unrelated name still fires, as it should.
`docs/syntax.md` explains the witness that is applied directly; the guide
doesn't.

## The messages

- **3542.** `f` over `Red | Green | Blue` prints `| Blue => ?` between the
  error line and the box, then `try: add` with the same arm.
- **3543.** `def k (n: Nat): Nat := g (n + 1` prints "expected `)`, but reached
  the end of the declaration" with one label, at the end. A second label, "this
  `(` is still open", is wanted for `[` and `{` too, also when a new line
  starts a statement.
- **3544.** `x :: xs` prints "but found `:`", with the right note below.
- **3793.** `xs.foldLeft (acc x => acc + x) 0` now prints "expected `(_ → _ →
  _) → Nat → {_} (_ → _ → _)`, but this has type `Nat`" at the `0`: no better.
  `n + 0 = n ∧ 0 + n = n := byComputing` gets no advice; with no variables
  it is told of `byDecision`. Both should show `Both byComputing byComputing`.
  Two tries at the E-RESOURCE part checked, and the ticket has no program.
- **5314.** `Monad Option` is accepted (SW-6432), and `Monad (Result Nat)` is
  told of the lambda. `Monad Pair`, for a type of two parameters, says only
  "expected `Type → Type`, but this has type `Type → Type → Type`".
- **5436.** "these patterns match a `Turn`, but the argument has type `Either
  Nat Text`" has no note. With an imported `Cell`, `| None` on an `Option`
  gives "this pattern is an `Option`, but other patterns here are
  `Lib.Cells.Cell`" and no `W-CTOR-HIDES`. `import Std.Key (Key)` says "`Key`
  has no `Key`".
- **5988.** With `Nat.leq guess next` and with `guess ≤ next`, the recursive
  call in the `else` is accepted. Close it.
- **7533.** `axioms FILE slowConstant` says "there's no definition"; with
  `Prog.slowConstant` it answers.
- **7787.** `x.eq y` on a parameter works. On a definition, `grams.eq x` is "no
  such equation", though `Column.eq` exists. `[auto eq: Eq a]` is an unknown
  name with no mention of `DecEq`.
- **7813.** A sibling namespace is suggested: "`Shop.Goods` declares `price`:
  add `import Shop.Goods (price)`" (not traced). The note and the `try:` line
  say the same, as for every import, which I'd leave. Left: `{ size = 8, ok =
  nonsense }`, with a default for `ok`, isn't told to leave `ok` out.
- **8428.** `| Last` on a `Sql.Pieces` offers three types and `import
  Std.Sql.Attempts (Last)`, though the matched type is known. The rewrite now
  says first "to replace the right side by the left", unless that side is a
  bare variable, by choice (SW-1400). A moment with nine decimals is still
  "expected a moment such as …"; the words are in `Json.momentForm`.
- **9018.** `IO.print` in a pure function says "or handle it". Name
  `IO.simulate`; other abilities have handlers of other names, so a small
  table, or the library's own doc, is needed.

## Hints, lints and tooling

- **5178.** `(match o with | Some x => Some (x + 1) | None => None).map (x => x +
  1)` becomes `| None => None).map` and `(x => x + 1)` on the next line. The two
  formatters must agree, so the lane first finds out if a slice of
  `tools/fmt` reads this. If so it is a proof lane, not a small one.
- **5228.** `theorem t ∀ (m: Nat): (n: Nat) -> …`: `--fix=forall-arrow` is
  "refused: it would cause L-THEOREM-BINDERS", and
  `--fix=forall-arrow,theorem-binders` is refused the same way, since each
  class has its own rounds. SW-6846 lets a trial raise a *hint* that has its
  own fix; the same for a warning would do.
- **5880.** Two equal names in one arm now compare, and where a pattern can't
  fail they are `E-PATTERN-REPEAT`. Close it.
- **6821.** Silent for `None` and for the way out first, by design. D4100 was
  asked on 17 December and I found no answer. Leave it out of tonight.
- **5859.** `lint --fix FILE` works outside a project. The sentence in
  `docs/testing.md` is still wanted.
- **5561.** The warning still ends "the theorem is vacuous". Add the advice
  to state the lemma for any argument.

## Library and docs

- **6104.** `List.allMap` and `List.allAppend` are about `List.All`,
  `allMapBool` and `allAppendBool` about `all`. In `NonEmptyList` the plain
  names are about `all`. The Bool pair has about 28 uses, the other about 26.
- **3491.** `List.takeWhileOfAll` and `List.lastSome` exist. Nothing states
  the length of `Text.repeat`; `List.lengthConcatReplicate` is most of it.
- **2865.** `Decidable.toBoolOfNot` has 15 lines in `.sw` files, and is named
  in `reading.rs`, `derive.rs`, `derive_decide.rs`, `module.rs` and
  `equations.rs`. The ticket calls the name Matt's. It is a small
  naming, which since 14 November is the orchestrator's:
  `Decidable.holdsFalse`.
- **9034.** The doc says "after an answer that isn't a 4xx". It should add
  that after a 4xx the rule decides, and that with no answer the theorem says
  nothing.
- **2705.** The rule is `docs/proposals/bool-and-prop.md` §6.1.
  `docs/proposals/README.md` still calls D3479 open.

## Found on the way

- **`E-REWRITE-NOTHING` gives false advice before a hole.** `f b = 7 := rewrite
  h then ?` says "the proof checks without this rewrite … drop the `rewrite`".
  What follows is `?`, which checks against anything. The note should be left
  out when the rest has a goal open (`rewrite.rs`, `without_rewrite`).
- The note about `at` can read "as `rewrite … at at then …`" for a hypothesis
  called `at`.
- The arms of a bracketed `match` are indented 4 before `.map`, and 8 before
  `.getOrElse 0`. For SW-5178's lane.

## Lanes

Each 45 to 60 minutes. The new lints each add a line to `lint.rs`'s table, to
`docs/syntax.md` and a page in `docs/codes/`, so 1 and 2 don't run together.

| Lane | Tickets | Files |
|---|---|---|
| **1. The unused `then`** (hint) | 7874, then the four places in `aoc/` reported to their session | `cases.rs`, `lint.rs` |
| **2. Names that hide** (hint) | 9030, 7660, 8093 | `lint_shadow.rs`, `lint.rs` (`fold_diagnostic`) |
| **3. Fixes and notes** (hint) | 5228, 8579, 5561, 5859, 7796 | `driver/src/lint_fix.rs`, `driver/src/audit.rs`, `lint_unused_ability.rs`, `docs/testing.md`, guide chapter 10 |
| **4. Names and imports** (messages) | 5436, 8428 (`Last`), 7787, 7533 | `lib.rs`, `scope.rs`, `import_hints.rs`, `equation_notes.rs`, `cli/src/main.rs` |
| **5. The parser's messages** | 3543, 3544, 3542 | `crates/syntax/src/parser`, `missing.rs`, `matching.rs` |
| **6. Proof messages** | 3793, 7813, 5314, 9018 (first part), the rewrite note above | `checking.rs`, `numbers.rs`, `records.rs`, `effects.rs`, `rewrite.rs` |
| **7. Library and docs** | 9034, 3491, 6104, 2865, 2705, 8428 (moments) | `crates/elab/src/std`, the Rust files 2865 names, `docs/proving-guide.md` |

**Tonight:** 1 beside 4, then 2 beside 3. That is three hint lanes and one
other; with 7 in a spare hour it is near two thirds to one third. Any of 4 to
7 may run beside any hint lane. 5 moves many snapshots of parse errors, so it
runs beside no other message lane. 5178 stays alone, after the look at the slices. 6821
waits for D4100.

**Close:** 5988, 5880, and by the reasons above 9031, 9032 and 6720.
