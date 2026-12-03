# Review: SW-5735, set operators stage 1 (`⊆` and `⊇`)

Commit `ce09b9a8b` on `lane/SW-5735`, reviewed 3 Dec 2026 against `git diff main...lane/SW-5735`
(41 files, +905 −53). Probes ran with a copy of the worktree's release binary; the probe files are
beside this review (`p1.sw` to `p4.sw`, `l1.sw`, `l2.sw`, `f1.sw`, `t_*.sw`, `sub.sw`, `plain.sw`).

## Verdict: merge after fixes

No soundness problem, no narrowing of what was accepted, and the design matches D3930 to D3932.
Two doc fixes before merging (both one-liners), and one doc sentence worth adding. Everything else
is follow-up tickets.

**Fix before merge**

1. **`docs/codes/E-COMPARISON-CHAIN.md` doesn't mention `⊆`/`⊇`.** The page (and `stitchwort explain
   E-COMPARISON-CHAIN`) still lists only `=`, `==`, `!=` and `in` as operators that can't chain, and
   says "joined with `&&`", while the new message says "joined with `∧`". Add `⊆` and `⊇` to the
   list.
2. **`docs/syntax.md`'s `⊆` paragraph uses `∪`, which is still an error in stage 1:** "`a ∪ b ⊆ c ∧
   c ⊆ d` needs no brackets". Use `xs ++ ys ⊆ zs ∧ zs ⊆ ws` until stage 2 lands.
3. **(Recommended) `docs/syntax.md` understates where `if h:` fails.** It says only "other pairs of
   kinds have no decision yet". The proposal note's top block has the fuller truth: inside a larger
   condition the search decides `⊆` only when neither side computes. Probes that fail with
   `E-AUTO-NONE` when a side is a definition or a literal:
   - `if h: xs ⊆ allowedList ∧ n > 0` (p2 `d9`)
   - `if h: ¬(xs ⊆ allowedList)` (p2 `d10`)
   - `let ok := xs ⊆ allowedList` then `if ok` (p3 `e8`)

   One sentence in syntax.md, or fix the cause (finding A below).

## 1. Same term

Holds, by construction and by test.

- `subset.rs::proposition` builds the same `Expr` the bounded binder lowers to (`Pi` with a hole
  domain, body `x ∈ a → x ∈ b`) and elaborates it, so there is no second term-building path.
- `hash_stability::subset_hashes_as_the_long_form` passes (my one test command, 1.5 s). It covers
  a statement, hypotheses, `⊇`, mixed kinds, a side named `x`, and both Bool readings.
- **Binder naming and capture.** `member_name` picks `x`, or `x1`, `x2`… when either side mentions
  the name. Probes pass: `x ⊆ x1` with both names taken (p1 `g13`, l2 `shadow`), `⊆` inside a
  lambda binding `x` (l2 `cap`, test ran), a side with its own `x =>` lambda (l2 `lam`). The Bool
  reading `a.all (x => x ∈ b)` uses the same name choice.
- **Not covered by the hash test:** `if h: a ⊆ b`. There is no long form to compare with when a
  side computes (the long form fails `E-AUTO-NONE`; see `t_long.sw`), so this is a new term, not a
  resugaring. That is fine, but worth knowing: `if h: [1, 2] ⊆ ys` checks and `if h: (∀ (x ∈ [1,
  2]) => x ∈ ys)` does not.

## 2. Bool and decision paths

**Sound.** The named instance is elaborated as an ordinary surface expression with its type
written (`Decidable (a ⊆ b)`), then checked by the kernel like anything else. A wrong pairing can
only produce an error. Placement in `if_h_condition` (after the `let`-chain case, before the
generic `check_type`) is correct for the bare condition, brackets included (p2 `d1`).

**Well-placed? Only for the bare `if h: a ⊆ b`.** The special case is at the `if`, not in the
decision search, so everything that reaches the search still fails when a side computes: `∧`, `¬`,
a `let`-bound proposition (the three probes above). See finding A.

**Double elaboration: yes, and it shows.** In `if h: a ⊆ b` each side is elaborated for real three
times (once in the proposition, once as the instance's argument, once in the annotation), plus
probing passes under snapshot (`sides` in `decision`, again in `infer_subset`, and `container_kind`
in each `∈`).

- **Effects:** no problem. `if h:` with an effectful side is refused cleanly (`E-ABILITY`, p4
  `h2`), and in Bool positions `effects.rs` lifts the sides first, so they run once (p4 `h3` to
  `h5` check).
- **Lifted matches:** no problem found. A side with an inner `match` lambda checks (p3 `e2`, `e3`),
  lint warnings appear once.
- **Holes:** a `?` in a side gives a confusing mismatch, because the two elaborations make two
  holes: "expected `Decidable (∀ (x: Nat) => x ∈ _ → x ∈ ys)`, but this has type `Decidable (_ ⊆
  ys)`" (p2 `d17`). The goal is still reported once.
- **Cost:** measured with a 3,000-element literal on the left, `check --no-cache`, one run each:

  | File | Form | Time |
  |---|---|---|
  | `t_sub.sw` | `if h: [..] ⊆ ys` | 9.4 s |
  | `t_prop.sw` | `[..] ⊆ ys` as a `Prop` | 2.1 s |
  | `t_bool.sw` | `[..] ⊆ ys` as a `Bool` | 2.2 s |
  | `t_all.sw` | `[..].all (x => x ∈ ys)` | 2.0 s |

  About 8× the proposition's cost over the ~1 s baseline. Irrelevant for ordinary sides, real for
  a large literal. Finding B.

**List-of-Int and `new` types.** `decision` treats `List`, `IntList` and `NewList` alike and names
`List.decSubset`, which needs only `DecEq`. Probes check and run correctly: `xs ⊆ [1, 2, 3]` on
`List Int` (`d5`), Int ranges on either side (`d6b`, `d6e`), Nat ranges (`d6`). The Bool reading
goes through `check_member` per element, so it keeps the Int range's bounds test. One difference:
`if h: xs ⊆ a ..< b` on Ints walks the range with `contains` (the instance), where the Bool reading
compares bounds. Correct, slower on a wide range; low priority.

An element type without `DecEq` gives `E-INSTANCE-NONE` with the usual note in both readings (p2
`d15`, `d16`).

## 3. The printer

Correct on every must-not case I tried; it under-prints in one situation.

Prints `⊆` (p1): written with `⊆`, with a bounded binder, in full, with a named proof binder
(`g8`), a range on the left (`0 ..< n ⊆ xs`, `g2`), under `→`, `=`, `↔`, `¬`, with `if` and lambda
operands bracketed correctly (`g3`, `g4`, `g10`, `g11`, `g16`). All of these read back.

Correctly keeps the `∀` (p1): the larger side mentions `x` (`g6`), the element isn't the bare
variable (`g7`, `g15`), the body is `∉` (`g9`), an implicit binder (`g14`), a bag on either side
(`g5`; bags never print as `∈`, as before).

**Under-prints after another binder (finding C).** `forall` tries `subset` only at the head of a
binder run, so a `⊆` that follows a binder is absorbed into the group:

- `∀ (s: Set Nat) => s ⊆ t` shows as `∀ (s: Set Nat) (x ∈ s) => x ∈ t` (`g1`)
- `∀ (xs ∈ xss) => xs ⊆ ys` shows as `∀ (xs ∈ xss) (x ∈ xs) => x ∈ ys` (`g12`)

Both are true to the term, so nothing is wrong, but the user wrote `⊆` and doesn't get it back.

## 4. Library loading

It works, including without an import: `xs.toSet ⊆ ys.toSet` in a file with no `import Std (Set)`
checks and runs for `if h:` and Bool (l1). `List.decSubset` is safe: it sits in `List.decMem`'s
file, and `MEMBERSHIP` names `decMem`.

`Set.decSubset` is the fragile one. It is found only because it shares `Set/Spec.sw` with
`Set.isSubset`, which the `Ref::Dot "isSubset"` pulls in. Moving either declaration to another
file turns `if h: a ⊆ b` on sets into an unknown-name error for `Std.Set.decSubset`, with nothing
at the declaration saying so. `examples/accept/subset.sw` and the std test would catch it after
the fact.

Cleaner end states, best first:

- Fix the search (finding A), so the instance is found like any other and nothing names it.
- Failing that, a typed ref: the collector emits "the decision of `⊆`", resolved to
  `Set.decSubset` only when `Std.Set` is among the loaded types, as the comment in `module.rs`
  says naming it outright can't do.
- At least a comment on `Set.decSubset` in `Spec.sw` saying it must stay in `isSubset`'s file.

## 5. Precedence and parsing

All as documented (p3, `f1.sw`):

- **Sections:** `(⊆ a)`, `(a ⊆)`, `(⊇ a)`, bare `(⊆)` check.
- **Leading-operator line:** a line starting `⊆` continues the one above (`e13`); the Rust
  formatter joins it.
- **With `∧`, `→`, `↔`, `++`, ranges, `|>`, `if`:** `a ++ b ⊆ c`, `0 ..< 3 ⊆ ys`, `xs ⊆ ys → p`,
  `xs ⊆ ys ↔ ys ⊆ zs`, `xs ⊆ if c then …` all group as the table says.
- **Chains:** `a ⊆ b ⊆ c`, `a ⊆ b ⊇ c`, `a ⊆ b = c`, `a = b ⊆ c`, `n < 3 ⊆ ys` are all
  `E-COMPARISON-CHAIN`.

Two rough edges:

- **`x ∈ xs ⊆ ys` is a bare `E-PARSE`**, "expected the end of the declaration, but found `⊆`" (p3
  `e14`). `cmp_expr` hands off to `membership()` before the new chain check, and `membership()`
  doesn't know the two tokens. Should be the chain error.
- **`¬ xs ⊆ ys` is `(¬xs) ⊆ ys`**, reported as "expected `Bool`, but this has type `List Nat`"
  (p3 `e17`). `!x in xs` has a dedicated error for the same slip (`negation.rs`); `⊆` has none.

## 6. Errors

Wording is good and the codes fit:

- Not a collection: "`⊆` needs a list, a set, a map or a bag on each side", labelled "this is a
  `Text`" (`e24`, `e28`).
- Map or bag on the left of a test: names `m.keySet ⊆ b` (`e27`).
- `⊂`, `⊈`: the lexer notes name the replacement (`e19`, `e20`).
- Chain: see fix 1 for the codes page. The note's suggestion is odd for `xs ⊆ ys == True` ("`a ⊆
  b ∧ b == c`"), but that is how the other chain errors behave.

Poor, but not from this lane's code:

- **`E-AUTO-NONE` prints the computed proposition**, not what was written: `if h: xs ⊆ allowed`
  (list in a set) reports "no way to decide `∀ (x ∈ xs) => (match (match if x.equal 2 then …`"
  with four notes about hidden matches (p2 `d7`). With `⊆` this is now one keystroke away.
- A user type called `Set` gets "needs a list, a set, …" labelled "this is a `Set`" (l2 `own`).
  Same as `∈` today.
- A `match` as the left side fails with "expected `List (_ True xs ys zs)`" (p4 `f1`). The long
  form fails the same way (`f2`), so it predates the lane.

## 7. Docs

- `docs/guide/examples/proofs.sw` checks; `examples/accept/subset.sw` passes its 7 tests.
- Guide ch. 10's paragraph is accurate.
- syntax.md: accurate apart from fixes 2 and 3. The leading-operator list, precedence table,
  sections list and printing paragraph match what the probes show. The printing paragraph could
  add "unless another binder precedes it" if finding C isn't fixed.
- Not updated: `editors/vscode/syntaxes/stitchwort.tmLanguage.json`'s operator class
  (`[∈∉→↔∧∨¬≤≥≠∘]`) lacks `⊆⊇`, so they aren't highlighted.

## 8. Formatters

- **Self-hosted (`tools/fmt`) refuses, confirmed by running it.** The twin's `tokens` stage on a
  one-line file with `⊆` prints "error: unexpected character `⊆`" and tokenises the same file
  with `=` (`twin2.log`). The arm is `Syntax/Lexer.sw:460`: any character at or above 128 that
  `Tok.unicodeAlias` doesn't list fails.
- **Rust formatter round-trips.** `f1.sw`: spacing fixed (`a⊆b` to `a ⊆ b`), a long `∧` chain of
  `⊆`/`⊇` breaks at `∧`, sections and `if h: (a ⊆ b)` kept, second run identical, output checks.

## 9. Scope

Nothing accepted before is refused. Both characters were lexer errors anywhere outside text and
comments, the only removed reject example is the old hint (`logic-unicode-subset.sw`), and the
other changes to `UNSUPPORTED` only reword notes on characters that stay errors. `membership.rs`'s
change is a refinement of an enum with the same branches. No proved tool or acceptance theorem is
touched.

## Findings to file

| | Finding | Suggested size |
|---|---|---|
| A | Decision search can't find an instance whose conclusion is a `∀` once a side computes; `⊆` works around it only for the bare `if h:`. Match instances before computing the proposition. Removes `subset::decision`, the loading fragility and the double elaboration together | Opus, design first |
| B | `if h: a ⊆ b` elaborates each side three times (8× cost on a large literal; a `?` side gives a mismatch between two holes). If A isn't done: infer the instance call once and take the proposition from its type | Sonnet |
| C | Printer: `⊆` isn't shown after another binder in the same run (`g1`, `g12`) | DeepSeek |
| D | `x ∈ xs ⊆ ys` should be `E-COMPARISON-CHAIN`, not a bare `E-PARSE` | DeepSeek |
| E | `¬ xs ⊆ ys`: a hint like `!x in xs`'s | DeepSeek |
| F | No decision for mixed kinds (`if h: xs ⊆ aSet`), though the Bool test exists; an instance via `all` per pair, or one generic | Sonnet |
| G | `E-AUTO-NONE` should print the proposition as written when it was computed away | Sonnet |
| H | VS Code grammar: add `⊆⊇` | DeepSeek |
| I | `tools/fmt/dev/README.md`'s slim-copy file list is stale: needs `Driver1`, `Predicates`, `Slice6a` | board edit |

## Probes run

- `check` on `p1.sw` (18 goal-printer cases), `p2.sw` (17 decision and Bool cases), `p3.sw` (28
  parsing, section, chain and error cases), `p4.sw` (match sides, `&&`, holes, effects).
- `test` on `p2ok.sw`, `l1.sw`, `l2.sw`, `subset.sw` (the lane's example): all tests that could
  run passed. One of my own tests had a wrong proof (`byComputing` for a list membership) and
  didn't run.
- `fmt` on `f1.sw`, twice, then `check`.
- The twin, interpreted from a slim copy, `--stage tokens` on `sub.sw` and `plain.sw`.
- Timing: `check --no-cache` on six `t_*.sw` files, one run each.
- One test command: `hash_stability::subset_hashes_as_the_long_form`, passed.

Two results I first read as lane bugs and then cleared: `if i < xs.length && asked ⊆ c then
xs.getLt i` fails `E-AUTO-STUCK`, but so does the same line with `.all` or `∈` in place of `⊆`
(p4 `g2`, `g3`); and the `match`-side failure above.

## Working friction

- **`tools/fmt/dev/README.md`'s recipe for the twin is stale.** Its file list omits three files
  `Twin.sw` now needs, so the first run failed with three unknown names after about a minute.
  Cost: about 3 minutes. Help: fix the list (finding I), or a task that builds the slim copy.
- **No cheap way to compare two declarations' hashes from the CLI.** Item 1 asks whether hashes
  match in every position; the only route is a Rust test, and the brief allows one test command.
  I spent it on the lane's own test and argued `if h:` from the code. Help: a `stitchwort hash
  FILE` (or a line in the brief saying which test is the hash oracle).
- **The brief's "check `E-COMPARISON-CHAIN`'s docs/codes page"** was a useful pointer; nothing in
  the lane agent instructions says error-code pages are part of "update the docs" for a lane that
  extends an error. A line in `CLAUDE.md`'s "Always" list would have caught it in the lane.
- None otherwise: single-file `check`/`test` on scratch files without a project made probing
  fast.
