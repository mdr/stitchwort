# A method-style `match`: `x.match | …` (SW-5745)

**Status:** proposal, 3 Dec 2026. Nothing here is built. Two decisions
for Matt are in section 10 (D3936, D3937).

Matt's request (3 Dec): "I'm also interested in a syntax for making match
easier to use. We say match foo with and then the patterns. I'm interested
in a sort of method syntax alternative where you can say things like:
foo.match ...patterns..., and can make lambdas: |> .match ...patterns."

## 1. In short

**The problem.** A `match` names its subject first and in the middle of a
keyword pair: `match cave.name.toList with`. In a chain that reads forward
(`passes.map .seatId |> .sort |> gap`) the `match` is the one step that has
to be written back to front. The clause lambdas already let a value be piped
into a match (`value |> match | p => e`), but that is a different thing from
`match value with`: it is a lambda applied to the value, so in a proof it
doesn't refine the goal (probe in section 3).

**The change.** Three parts, small to large:

1. **`e.match | p => r | …`** is `match e with | p => r | …`: the same
   tree after lowering, the same term, the same hashes. Likewise
   `e.match some | …` and `e.matches | …`.
2. **A pipe into a match is that match.** `e |> match | …` (and so
   `e |> .match | …`) lowers to `match e with …`, as `xs |> .drop 1` already
   lowers to `xs.drop 1` with no lambda in between. Today's 19 piped sites
   change term and start refining in proofs.
3. **`.match | …`** on its own is the method section of part 1,
   `x => x.match | …`, which is exactly today's clause lambda `match | …`.
   Whether to accept this second spelling of the lambda is D3937.

**What it should do.** One meaning for "match on this value" however it is
written, so a pipeline or dot chain can end in a match without turning
round, and a proof may use any of the spellings. Estimated reach in the repo
(counted with grep, section 4): about 3,650 `match … with` whose subject is
a dot chain or call and could read forward, of 12,225 in all; 19 piped
matches today. Named matches (`match h: e with`, about 2,670), matches on
several values (about 2,540) and `match induct` (35) keep the prefix form:
nothing is proposed for them.

What the new form does **not** add: it does not let a match sit in the
middle of a dot chain. Arms run to the end of the expression, so `.match` is
always the last link, and after a call with arguments the space rule of
method sections means a pipe or brackets are still needed
(`xs.filter p |> .match | …`, section 5.3). Its gain over `|> match` is
three characters and the method reading; the gain that matters is part 2.

## 2. What exists today (each checked with main's binary, 3 Dec)

A probe project with `type Shape = | Circle (r: Nat) | Square (s: Nat) | Dot`:

| Written | Today |
|---|---|
| `s \|> match \| Circle r => r \| …` | checks; one line or arms on following lines |
| `xs.filter (n => n > 2) \|> match` + arms below | checks |
| `xs.filter … ` / `\|> .reverse` / `\|> match` + arms / `\|> .add 1` (the last pipe indented less than the arms) | checks: layout ends the arms |
| `s \|> matches \| Circle _`, `s \|> match some \| Circle r => r` | check |
| `(s, t) \|> match \| (Circle r, Dot) => r \| _ => 0` | checks |
| `s \|> match \| Circle r if r > n => r \| _ => 0` | checks (guards) |
| nested: an arm's result is `t \|> match` with its own arms indented further | checks |
| `s.match \| …` | `E-PARSE` "expected a field name after `.`" |
| `s \|> .match \| …`, `xs.map (.match \| …)` | `E-PARSE` "expected a name right after `.`" |
| `s.matches \| Circle _` | reads `s.matches` as a field, then fails on the `\|` |
| `def Shape.match (s: Shape): Nat := 1` | checks, though nothing can call it by dot (finding F2) |
| `type R = { match: Nat }` | `E-PARSE`: `match` is a keyword |

How the pipe is lowered (`crates/syntax/src/lower/exprs.rs`, `piped`): a
method section on the right becomes the call itself, with no lambda;
anything else, a clause lambda included, stays `Expr::Pipe(value, lambda)`.
A clause lambda is `%arg0 => match %arg0 with …`
(`lower/binding.rs`, `clause_lambda_of`).

## 3. The pipe form is not a `match` in a proof

```
def pick (b: Bool) (n: Nat): Nat := if b then n else 0

theorem viaWith ∀ (b: Bool) (n: Nat): pick b n <= n := match b with
  | True => Nat.leRefl n
  | False => Nat.zeroLe n

theorem viaPipe ∀ (b: Bool) (n: Nat): pick b n <= n := b |> match
  | True => Nat.leRefl n
  | False => Nat.zeroLe n
```

`viaWith` checks. `viaPipe` fails: `E-TYPE-MISMATCH` at the `True` arm,
"expected `0 ≤ n`, but this has type `n ≤ n`". The lambda's result type is
one type for both arms, so nothing is refined (and the message is
misleading: finding F1). This is the strongest reason to change something:
two spellings that read as the same thing and aren't. Part 2 removes the
difference.

## 4. Where it would be used

Counts over `aoc/src`, `games`, std and `tools` (grep, 3 Dec; approximate,
since a regular expression can't parse):

| Form | Sites |
|---|---|
| `match … with`, all | 12,225 |
| subject a single variable | 5,533 |
| subject a dot chain or call | about 3,650 |
| named, `match h: e with` | about 2,670 |
| several subjects | about 2,540 |
| `match induct` | 35 |
| piped: `\|> match` / `\|> match some` | 9 |
| piped: `\|> matches` | 10 |
| clause lambda in brackets, `(match \| …)` and friends | 69 |

Before and after, from the repo:

```
-- aoc/src/Aoc/Year2021/Day12/Day12.sw
def Cave.isBig (cave: Cave): Bool := match cave.name.toList with
  | [first, .._] => 65 <= first.toNat <= 90
  | [] => False

def Cave.isBig (cave: Cave): Bool := cave.name.toList.match
  | [first, .._] => 65 <= first.toNat <= 90
  | [] => False
```

```
-- aoc/src/Aoc/Year2024/Day03/Spec/Spec.sw
def enabledAfter (earlier: List Instruction): Bool := match earlier.filterMap setting |> .last with
  | Some enabled => enabled
  | None => True

def enabledAfter (earlier: List Instruction): Bool := earlier.filterMap setting |> .last |> .match
  | Some enabled => enabled
  | None => True
```

```
-- aoc/src/Aoc/Year2018/Day04/Day04.sw
def Record.fellAsleep (record: Record): Option Timestamp := record.event |> match some | FallsAsleep => record.time

def Record.fellAsleep (record: Record): Option Timestamp := record.event.match some | FallsAsleep => record.time
```

```
-- crates/elab/src/std/Parse/Tokens.sw
  token |> match some | { value = Word text, .. } => text

  token.match some | { value = Word text, .. } => text
```

```
-- games/rogue/src/Rogue/Rogue.sw
def ending (state: State): Text := match state.phase with

def ending (state: State): Text := state.phase.match
```

```
-- aoc/src/Aoc/Year2024/Day12/Day12.sw: unchanged text, new term (part 2)
  (garden.sameAcross position vertical, garden.sameAcross position horizontal)
    |> matches
      | (False, False)
      | (True, True) => …
```

The first two are the case for the feature: the subject is where the eye
already is. The last three show the limit: where `|> match` is already
written, the dot saves three characters.

## 5. The design

### 5.1 Grammar

In the grammar of a dot chain (an atom followed by `.name` links and call
brackets), one more link, allowed only as the last:

```
chain      ::= atom { '.' name | '()' } [ '.' matchTail ]
matchTail  ::= 'match' alts
             | 'match' 'some' alts
             | 'matches' alts          -- only when the next token is a `|` that starts an alternative
alts       ::= alt { alt }             -- as in a clause lambda, each with exactly one pattern
alt        ::= '|' pattern { '|' pattern } [ 'if' [ name ':' ] expr ] [ '=>' expr ]
```

- **No `with`.** The alternatives follow the keyword directly, as in a
  clause lambda. `e.match with` is an error (section 6).
- **No space before the dot.** `e.match` is the method form. ` .match` after
  a space is a method section (part 3), as ` .name` is.
- **`matches` stays a name elsewhere.** `jigsaw.matches tile edge`
  (`Jigsaw.matches`, 2020 day 20) and the fields called `matches` in
  `tools/fmt` are untouched: `.matches` is the test only straight before a
  `|` that starts an alternative, the rule bare `matches` has. On one line
  inside another `match`, `| A => t.matches | B => r` therefore reads
  `t.matches | B => r` as the test, as `| A => matches | B => r` already
  reads today (probed: the outer match is then `E-NONEXHAUSTIVE`). No site
  in the repo has `.matches |` (grep).
- **`some`** is a keyword only between `match` and `|`, as now.

### 5.2 What it means

`e.match alts` lowers to the tree of `match e with alts`
(`Expr::Match`, one unnamed scrutinee `e`), `e.match some alts` to that with
each result in `Some` and a last `_ => None`, and `e.matches alts` to that
with missing results `True` and a last `_ => False`: the wrapping
`clause_lambda_of` does, without the lambda. The lowered tree records which
spelling it came from only for messages (`W-MATCH-TOTAL`'s fix, "this
`.match some`"). So:

- the term and every hash are those of the `match … with` it stands for;
- as a definition's whole body on an unnamed parameter it joins the
  definition's case tree, with the same generated equations (`f.eq1`, …);
- anywhere else it is the same generated definition (`owner.%match1`), so a
  proof that writes the program's match again finds it whichever spelling
  either side used;
- in a proof it refines the goal and the hypotheses exactly as
  `match e with` does: a variable is refined, any other subject generalised,
  the hidden equation is added when an arm needs it, guards refine
  (D3701), `W-MATCH-NOT-FOUND` fires under the same conditions;
- a subject that performs abilities runs once, before the arms.

**The pipe (part 2).** `piped` gets one more case: when the right side is a
clause lambda of one parameter, `e |> match | …` lowers to the same
`Expr::Match` on `e`, with no lambda. A clause lambda of several parameters
piped into (`x |> match | a, b => …`, a partial application) stays a pipe.
Then these four are one term:

```
match e with | p => r
e.match | p => r
e |> match | p => r
e |> .match | p => r      -- if D3937 accepts the section
```

**The section (part 3).** ` .match alts` is `x => x.match alts`, which is
`x => match x with alts`: the clause lambda `match alts`, the same term
(including the rule that the same lambda written twice is one function,
docs/proposals/clause-lambdas-in-proofs.md). Nothing new reaches the
checker.

### 5.3 Precedence and layout

- **The dot binds as a method call does**, tighter than application and
  operators: `a + b.match | …` matches on `b`, and `f x.match | …` would
  match on `x` (and is refused, below). To match on a whole expression,
  bracket it or pipe it: `(a + b).match | …`, `a + b |> .match | …`. This is
  Rust's and Scala 3's choice for the dotted form (section 9).
- **The arms end where a `match`'s do.** The last arm's result runs to the
  end of the expression. On following lines the alternatives line up,
  further right than the line the `.match` is on, and a line indented less
  ends them, so a chain can go on after a match with a pipe (this works for
  `|> match` today, section 2):

  ```
  reading
    |> .match
      | Some level => level
      | None => 0
    |> .add 1
  ```

  On one line, going on needs brackets: `(s.match | A => 1 | B => 2) + 1`.
- **Always the last link.** `x.match | … .foo` can't be written: the `.foo`
  would belong to the last arm's result.
- **Nested matches** follow the existing rule of `|`: on one line an inner
  match takes the alternatives after it, so bracket it or use lines
  (`examples/reject/clause-lambda-nested-one-line.sw`).
- **As an argument it needs brackets**, like a clause lambda or any lambda:
  `f (x.match | A => 1 | B => 2)`.
- **After a call with arguments, a pipe.** By the space rule,
  `xs.filter p .match | …` would pass a section to `filter`. So:

  | Wanted | Write |
  |---|---|
  | match on a variable or a chain without arguments | `state.phase.match \| …` |
  | match on a call with arguments | `xs.filter p \|> .match \| …`, or `(xs.filter p).match \| …` |
  | a line that starts with the match | `\|> .match` (a line can't start with a method section, as now) |

  An unbracketed ` .match` in argument position is an error with this table
  in its note (section 6), never silently a section: a match swallowing the
  rest of the line as an argument is not what anyone means.

### 5.4 With the features of `match … with`

| Feature | With `.match` |
|---|---|
| Guards, `\| p if c => e` and `\| p if h: c => e` | as in any match; in a proof they refine (D3701) |
| Or-patterns, absurd arms `\| ()`, record and list patterns | unchanged |
| Dependent match, motive | the same elaboration: same refinement and generalisation, same `E-MATCH-MOTIVE` limits |
| Naming the equation, `match h: e with` | prefix only. `e.match h: \| …` puts the name after the thing it names and reads badly; the error points to the prefix form |
| Several subjects, `match a, b with` | prefix only. `(a, b).match \| (p, q) => …` matches the pair, which refines less than two subjects do; the error for two patterns says so |
| `match induct (f args) with`, `match reify` | prefix only |
| `with ?` (goal listing) | prefix only |

So the prefix form remains the full one and the proof form; the method form
covers the plain single-subject match, which is most program code.

### 5.5 Printing and round trips

- **Source.** The lossless tree gets one node kind, `PostfixMatch`
  (children: the receiver chain, the `.`, the keyword tokens, the
  alternatives), so `stitchwort fmt`, `rename`, `lint --fix` and the
  editor keep the spelling written. No tool rewrites one spelling into
  another, except a lint fix if D3937 asks for one.
- **Terms.** There is no new term, so goals, errors and `doc` print a
  match as they do today, in the prefix form (`match e with`), whichever way
  it was written. Text printed from a term and parsed again gives the same
  term.
- **Hashes.** `e.match …` hashes as `match e with …`. Part 2 changes the
  term of the 19 piped sites and what mentions them; their snapshots are
  re-recorded.

## 6. Error messages

All `E-PARSE` unless marked; wording to be settled in the lane.

| Written | Message and note |
|---|---|
| `f x.match \| A => 1 \| B => 2` | "a `.match` runs to the end of the expression, so as an argument it needs brackets" / "write `f (x.match \| …)`" |
| `xs.filter p .match \| …` | "`.match` after a space is a function, and here it would be passed to `xs.filter`" / "to match on the result write `xs.filter p \|> .match \| …` or `(xs.filter p).match \| …`; to pass the function, bracket it: `(.match \| …)`" |
| `x.match with \| …` | "`x.match` takes its alternatives directly: `x.match \| p => e`" / "`with` goes with the other form, `match x with`" |
| `x.match h: \| …` | "`.match` can't name its equation" / "write `match h: x with \| …`" |
| `x.match \| a, b => …` | "`.match` matches one value, and this alternative has 2 patterns" / "for several values write `match x, y with`, or match a tuple: `(x, y).match \| (a, b) => …`" |
| `x.match` with nothing after | "expected alternatives after `.match`: `x.match \| p => e`" |
| `x.match induct …` | "write `match induct (f args) with`" |
| a line starting `.match` | today's "a line can't start with a method section", its note naming `\|> .match` |
| `x.matches` then no `\|` | not an error: the field or method `matches` |
| `def T.match …`, `def T.matches`? | `T.match`: "`match` is a keyword, so it can't be used as a name" (F2). `T.matches` stays legal |
| missing case, redundant arm, `match some` where no `Option` is expected, `matches` not `Bool`, total `match some` | today's `E-NONEXHAUSTIVE`, `W-REDUNDANT`, `E-TYPE-MISMATCH` notes and `W-MATCH-TOTAL`, saying "this `.match`"; `W-MATCH-TOTAL`'s fix keeps the method spelling (`x.match some` to `x.match`) |

`stitchwort explain` needs no new code: these are forms of `E-PARSE`.

## 7. The two formatters

**The Rust formatter** (`crates/fmt`) gets a rule for `PostfixMatch`, the
alternatives laid out by the rule `Match` and `ClauseLambda` share
(`printer/rules.rs`, `alternatives`): a match written on one line that fits
stays on one line; otherwise each alternative on its own line, indented one
step from the line the `.match` is on; `.match` stays attached to its
receiver with no space, and `|> .match` keeps its pipe. It keeps the
spelling written and never moves between the four forms. This is a change
to `crates/fmt` during the freeze (D3677); new syntax is the case the freeze
allows for.

**The self-hosted formatter** (`tools/fmt`) **refuses** a source that uses
`e.match`, `e.matches |` or ` .match`: the form is outside every slice, and
this note does not propose moving it in (that is scope, Matt's: D3688,
D3704). `match` is a keyword to its reader, so `x.match` should be refused
already; `x.matches |` needs care, since `matches` after a dot reads as a
field name there, and the lane must show it refused, not formatted as a
field followed by something else. The stage adds must-refuse cases for
each spelling and touches no acceptance theorem and no must-accept file.
Part 2 changes no source text, so sources with `|> match` are formatted or
refused exactly as now.

## 8. Docs and lints

- `docs/syntax.md`: the `match` section and "Clause lambdas" gain the
  method form and the "four spellings, one term" rule; the pipe paragraph
  says a piped match is a match. `docs/guide/` likewise, examples checked.
  A feature-tour page (`web/guide/`): a chain ending in `.match` is
  something a newcomer from Scala or Rust would enjoy.
- House style, for CLAUDE.md's chaining paragraph once built: the method
  form where the subject is a chain or the end of a pipeline; `match x with`
  for proofs and wherever a name, several subjects or `induct` is needed.
  No sweep of the 5,500 single-variable matches is proposed: `match xs with`
  and `xs.match` are equally clear there.
- No new lint in the first stages. The existing clause-lambda lints
  (`match-lambda`, `match-some`, `matches`) keep proposing the bare
  spelling unless D3937 says otherwise.

## 9. Prior art

| Language | Form | Note |
|---|---|---|
| Scala 3 | `x match { case … }`, and since Scala 3 `xs.match …` after a period; matches chain | The infix form takes the whole infix expression as subject; the dotted form binds as a selection (`SimpleExpr '.' MatchClause`). [1] |
| Rust | `x.match { … }`, unstable (`#![feature(postfix_match)]`), RFC 3295, tracking issue 121618 | Motivated by method chains and by `.await`; binds as a method call. Still unstable when checked today. [2] |
| C# | `x switch { p => e, … }` | "An expression followed by the `switch` keyword"; subject first, no dot. [3] |
| F# | `function \| p -> e` | "a lambda expression in which pattern matching is performed immediately on the argument"; piped into with `\|>`. Stitchwort's `match \|`. [4] |
| Lean 4 | `fun \| p => e`, `match h : e with` | The same two forms Stitchwort has; no postfix match. [5] |
| Kotlin | `when (x) { … }` | Subject in brackets after the keyword; no postfix form. [6] (not re-read today) |
| Elixir | `x \|> case do … end` | A pipe into `case` is idiomatic and is the `case` itself, since `case` is a macro taking the subject first: the model for part 2. [7] (not re-read today) |
| Gleam | `case x { … }` | Prefix only; a pipe can't end in a `case` without a function. [8] (not re-read today) |
| Roc | `when x is` | Prefix only. [9] (not re-read today) |

What this says: subject-first matching is common and liked (Scala, C#), and
the two languages that added a *dotted* form to a prefix or infix one
(Scala 3, Rust) both made it bind like a method call, as proposed here.
Rust's has stayed unstable since 2024, a sign that a second spelling of
`match` is a real cost when the first is entrenched; here the second
spelling (`|> match`) already exists, and the proposal makes them agree.

Sources:

1. Scala 3 reference, "Match Expressions":
   https://docs.scala-lang.org/scala3/reference/changed-features/match-syntax.html
   (read 3 Dec 2026)
2. The Rust Unstable Book, `postfix_match`:
   https://doc.rust-lang.org/nightly/unstable-book/language-features/postfix-match.html
   (read 3 Dec 2026); tracking issue
   https://github.com/rust-lang/rust/issues/121618; RFC
   https://github.com/rust-lang/rfcs/pull/3295 (the RFC text itself was not
   reachable today; its motivation is quoted from memory of it)
3. C# reference, "switch expression":
   https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/operators/switch-expression
   (read 3 Dec 2026)
4. F# reference, "Match expressions":
   https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/match-expressions
   (read 3 Dec 2026)
5. The Lean Language Reference, "Pattern Matching":
   https://lean-lang.org/doc/reference/latest/Terms/Pattern-Matching/
   (read 3 Dec 2026)
6. Kotlin docs, "Conditions and loops", `when`:
   https://kotlinlang.org/docs/control-flow.html
7. Elixir docs, `Kernel.SpecialForms.case/2`:
   https://hexdocs.pm/elixir/Kernel.SpecialForms.html#case/2
8. The Gleam language tour, "Case expressions":
   https://tour.gleam.run/flow-control/case-expressions/
9. Roc tutorial, "Pattern matching":
   https://www.roc-lang.org/tutorial

Rows 6 to 9 are from what I know of those languages and were not checked
against the pages today; nothing in the design rests on them.

## 10. Recommendation and decisions for Matt

Build parts 1 and 2. Part 2 is the one with a measurable effect (a piped
match works in proofs and is one term with the prefix form); part 1 is
cheap once the parser has the node, and gives the form asked for.

**D3936: add `e.match | …` (with `e.match some` and `e.matches`), and make
a pipe into a match the match itself? [rec: yes]**

- *The problem:* a match can't end a forward chain without turning round,
  and the piped form that can is a different term that fails in proofs.
- *The change:* `e.match | …` and `e |> match | …` both mean
  `match e with | …`, exactly. Named, several-subject and `induct` matches
  keep the prefix form.
- *What it should do:* about 3,650 matches on a chain or call may be
  written subject-first (counted, section 4); the 19 piped ones become
  real matches (measured: a piped match in a proof fails today, section 3).
  The cost is a second everyday spelling of `match`, with a style line
  saying when to use which.
- *Alternative, smaller:* part 2 only (no new syntax; `|> match` simply
  becomes a real match). This covers the need with what is already
  written, and is what I would do if the dotted form looks like one
  spelling too many.

**D3937: the lambda. Is `.match | …` accepted beside `match | …`?
[rec: yes, both, same term, no lint between them for now]**

- *The problem:* with `x.match`, the section rule says `.match | …` is
  `x => x.match | …`, which is the clause lambda `match | …` that already
  exists. That is two spellings of one function.
- *The options:* (a) accept both, as the same term, and let use show which
  reads better (recommended: refusing `.match` would be the one method that
  has no section, and `|> .match` is the spelling asked for); (b) keep only
  bare `match |`, with `.match |` an error whose note says to drop the dot;
  (c) make `.match |` the one form and retire bare `match |` with a
  same-term lint fix over its 88 sites.
- *What it should do:* under (a), `xs.map (.match | A => 1 | B => 2)` and
  `xs.map (match | A => 1 | B => 2)` are both fine and identical to the
  checker. If one clearly wins after a few weeks of AoC days, a same-term
  lint makes it the house form then.

## 11. Stages

Agent time, from similar syntax lanes (a new node kind with lowering,
formatter rule, examples and docs).

| Stage | What | Model | Estimate |
|---|---|---|---|
| 1 | Parser node `PostfixMatch`, lowering to `Expr::Match`, `piped`'s new case, the errors of section 6, `examples/accept` and `examples/reject` files, a proof example where each spelling refines, re-recorded hash snapshots for the 19 piped sites, the Rust formatter rule with its tests, `docs/syntax.md` | Opus (core syntax, D2506) | 45 min |
| 2 | `tools/fmt` must-refuse cases for each spelling (no acceptance theorem or must-accept file touched); guide page and tour page | Sonnet | 25 min |
| 3 | If D3937 is (a) or (c): the section ` .match`, its argument-position error, and for (c) the lint and sweep | Sonnet (Opus for the parser part if stage 1 left it out) | 20 min |
| 4 | Optional: rewrite the clearest sites (section 4's first two kinds) in the AoC days being touched anyway; no repo-wide sweep | DeepSeek | 20 min |

Stage 1 can be split after `piped` (part 2 alone is about 15 min and needs
no formatter or docs change beyond a sentence) if D3936's answer is the
smaller alternative.

## 12. Findings

- **F1.** A piped clause lambda in a proof (`b |> match | True => … |
  False => …` against a goal that depends on `b`) fails with
  `E-TYPE-MISMATCH` "expected `0 ≤ n`, but this has type `n ≤ n`" at the
  `True` arm: the expected type shown is the other arm's. Part 2 removes the
  case; until then the message deserves a note ("a piped `match` doesn't
  refine the goal: write `match b with`").
- **F2.** `def Shape.match (s: Shape): Nat := 1` checks, although `match`
  is a keyword and `s.match` can't call it. A record field named `match` is
  already refused. The definition should be refused the same way.
