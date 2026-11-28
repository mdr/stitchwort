# Spelling the named match (SW-5039)

**Summary.** `match h: e with` names the equation each arm learns,
`h: e = pattern`. Everywhere else in Stitchwort, `x: T` means "`x` has type
`T`", so the spelling invites the reading "`h` has type `e`". Matt read
`match e1: Fail.toResult t1 with` that way (28 Nov 2026). `if h: P then`,
where `h` really does prove `P`, makes it worse: `match e: c < x with`
(2025 day 3) looks exactly like `if e: c < x`, but in the `False` arm `e`
proves that the test is false, not `c < x`.

**Recommendation: say the type.** Write `match h: e = _ with`. The colon then
keeps its one meaning: `h` has type `e = _`, an equation about the
scrutinee, with `_` standing for whatever each arm matched. This is the
spelling Lean itself uses where its colon is honest, `generalize h : e = x`.
It needs no new word and no change to either formatter or the editor, and
a reader can't take it for "`h` has type `e`", because the type shown is
visibly an equation. `if h: P then` stays as it is, since there the colon
is already honest.

**Runner-up: Idris 2's trailing word.** `match e proof h with` (Idris 2:
`with (e) proof p`). There is no colon to misread, but nothing on the
page says the proof is an *equation*, and `proof` is already a name in
core (`Witness value proof`), so it would have to be a contextual word that
ends a scrutinee.

`match e as h with`, `match h = e with` and the Agda-like `match e in h
with` are ruled out: each already means something else in Stitchwort, and
the last two already parse as valid scrutinees.

## Comparison

| Candidate | First reading by a newcomer | Clash with an existing meaning | Lean / Rocq / Agda reader | Parse | Formatters, editor |
|---|---|---|---|---|---|
| `match h: e with` (today) | "`h` has type `e`": wrong, as Matt found. Next to `if h: P` it reads as "`h` proves `e`" | `:` is "has type" everywhere else | Lean: identical (`match h : e with`). Rocq and Agda: unfamiliar | fine | none |
| **`match h: e = _ with`** | "`h` is an equation: `e` equals something". Right | none: `:` is "has type", `_` is "filled in for you" (here, per arm) | Lean: its `match h : e` with the type written out, as in its `generalize h : e = x`. Rocq, Agda: clear | Today's parse. The elaborator reads a named scrutinee of the form `e = _`. A decided comparison needs brackets: `(c < x) = _` (comparisons don't chain with `=`) | none in either formatter or the LSP. Docs, guide and error messages change |
| `match e proof h with` | "`h` is a proof about `e`". Mostly right, though it doesn't say "equation" | `proof` is a field and variable name in core (74 uses outside comments). It would need to be contextual | Idris 2: identical. Lean: unfamiliar | `e proof h` is an application today, so `proof` must end a scrutinee's application | Scrutinee node changes order (value, word, name) in both formatters and in tools/fmt's proofs; the LSP's scrutinee text matching changes |
| `match e as h with` | "`h` is another name for `e`" (its meaning in `import List (map as each)`), or a cast. Wrong | `as` is the import alias, and a common variable name (`match as, bs, vs with` in `Omega/Sound.sw`) | Rocq: `match e as x` binds `x` to the **scrutinee itself**, not an equation. Wrong | `e as h` is an application today | as for `proof` |
| `match h = e with` | "`h` is defined as `e`" (as `=` in a record literal). Wrong | Already valid: `h = e` is a proposition, and a proposition scrutinee is matched as the `Bool` that decides it (`crates/elab/src/matching.rs`, SW-206) | none | **ambiguous** with today's decided-equation scrutinee | — |
| `match e in h with` (after Agda) | "`e` is a member of `h`". Wrong | `in` is membership (`x in xs`, `∈`) | Agda: `with e in eq`. Familiar to Agda readers only | **ambiguous**: already a membership scrutinee | — |
| `match e eqn h with` (after Rocq) | "eqn" is cryptic to a newcomer | none (no uses) | Rocq: `destruct e eqn:H` | needs a contextual word, as `proof` does | as for `proof` |

## The colon in Stitchwort

`docs/syntax.md` (house style, near the top): `(n: Nat)`, `[a: Type]`,
`{ lo: Nat }`, `def f (n: Nat): Nat`, `let x: T := e`, `(e: T)`. Every one
of these means "has type". The same paragraph lists `match h: e with` and
`if h: P then …` in the same breath, as the same spacing.

- **`if h: P then`**: `h: P` in the `then` branch (and `¬P` in the `else`
  branch, as Lean has it). The colon is honest for the branch it annotates.
  **Keep it.** It is also what makes the named match misleading: `if e: c <
  x` and `match e: c < x` differ by one word, and only the first gives
  `e: c < x`.
- **`match h: e with`**: `h: e = p` in each arm. The colon is followed by
  something that isn't `h`'s type in any arm, nor even a proposition in
  most uses (`Fail.toResult t1` is a `Result`).

The proofs make the misreading easy. In `crates/elab/src/std/Fail/Walk.sw`
the theorem's hypotheses are written

```
(h1: Fail.toResult s1 = (Fail.toResult t1).map bl1)
```

and a few lines below, the proof says

```
match e1: Fail.toResult t1 with
```

The two have the same shape, and only the first is a type annotation.

## How the named match works today

- Parser: `crates/syntax/src/parser.rs`, `match_expr`. Each scrutinee may
  start with a lower-case name followed by `:` (a two-token lookahead),
  then an inline expression. Several scrutinees, each named or not, are
  separated by commas: `match h1: a, b with`. `match h: reify t` is
  refused there.
- Self-hosted formatter: `tools/fmt/src/Syntax/Expr.sw`, `type Scrutinee =
  { name: Option (Word, Word), value: Expr }`, the name and its colon
  printed before the value. The Rust formatter (`crates/fmt`) prints from
  the same CST.
- Elaborator: `crates/elab/src/matching.rs`. A proposition scrutinee is
  matched as the `Bool` that decides it (SW-206). That is why `match h: c <
  x with` and `match h: x = y with` exist, and it is what makes `match h =
  e` ambiguous.
- Spec: syntax-conveniences.md §4.6, adopted from Lean (the user's
  decision 5). `h: e = s` keeps the original expression, a named variable
  scrutinee is generalised, and only homogeneous equality is allowed
  (`E-MATCH-EQUATION`).
- Uses: about 2,630 lines in std, `aoc/`, `tools/`, `games/` and
  `examples/` (`grep -E "match [a-z][A-Za-z0-9']*: "`), 89 of them on a
  comparison (`match e: c < x with`). Migration cost doesn't count (D2303).

## What the candidate words already mean

| Word | Status | Meaning today | Source |
|---|---|---|---|
| `as` | not a keyword; a contextual word in imports | an import's alias: `import List (map as each)`. Also an ordinary name (`as`, `bs` lists in `std/Omega/Sound.sw`; `let as: …` in `std/Float/Theory.sw`) | `crates/syntax/src/parser.rs` `import_alias`; syntax.md "Imports" |
| `=` | operator | equality proposition; `field = value` in record literals and patterns | syntax.md |
| `in` | keyword (`KwIn`) | membership, `x in xs`, the same as `∈`. syntax.md says `in` can't separate `let`'s body for this reason | `crates/syntax/src/lexer.rs`, syntax.md "An expression `let`" |
| `with` | keyword | ends `match`'s scrutinees; also used in handlers | lexer |
| `eq` | ordinary name | `DecEq`'s superclass field in `Ord`; 236 uses | syntax.md "Interfaces" |
| `proof` | ordinary name | a field name in core: `Witness (value: a) (proof: p value)`, `Prop.Box.Mk (proof: a)`; 74 uses | `std/core/Logic.sw`, `std/core/Decidable.sw` |
| `eqn`, `equation` | unused | — | grep |

No proposal in `docs/proposals/` reserves `as`, `proof` or `eqn`
(searched for backquoted `x as y` forms).

## Prior art

| System | Spelling | What the name binds | Source |
|---|---|---|---|
| Lean 4 | `match h : e, … with \| p, … => f` | `h : e = p` in `f` | [Lean reference, Pattern Matching, 13.8.1.1 "Pattern Equality Proofs"](https://lean-lang.org/doc/reference/latest/Terms/Pattern-Matching/) |
| Lean 4 | `generalize h : e = x` | `h : e = x`. **Here the colon is honest** | [Lean tactic reference, `generalize`](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/) |
| Rocq | `destruct e eqn:H` | "a new hypothesis in each new subgoal that is an equality between the term being case-analyzed and the associated constructor (applied to its arguments)". The manual doesn't say which side is which | [Rocq 9.0 manual, Reasoning with inductive types](https://rocq-prover.org/doc/V9.0.0/refman/proofs/writing-proofs/reasoning-inductives.html) |
| Rocq | `case_eq e` | a variant of `case` "generating equalities between the original form of the term and the outcomes of the case analysis". The manual recommends `destruct … eqn:` instead | same page |
| Rocq | `match m as x in (I … y) return Q with` | `x` names the **matched term** in the return type `Q`, not an equation: "The variables which appear in the `in` and `as` clause are new and bounded in the property Q in the return clause" | [Rocq 9.0 manual, Extended pattern matching, "Dependent pattern matching"](https://rocq-prover.org/doc/V9.0.0/refman/language/extensions/match.html) |
| Agda | `f x with e in eq` (also `with n ← e in eq`) | `eq : e ≡ p`. The docs' example needs `m + m ≡ n` from `with n ← m + m in eq` | [Agda docs, With-Abstraction](https://agda.readthedocs.io/en/latest/language/with-abstraction.html). Added in 2.6.2 ("Internalised the inspect idiom", "Added native support for the Inspect Idiom": [Agda 2.6.2 changelog](https://hackage.haskell.org/package/Agda-2.6.2/changelog)) |
| Idris 2 | `f x with (e) proof eq` | an equation about `e` in each `with` clause | Not in the tutorial or reference pages I could find. Confirmed from the parser, [`src/Idris/Parser.idr`](https://github.com/idris-lang/Idris2/blob/main/src/Idris/Parser.idr) (`decoratedKeyword fname "proof"` after the bracketed `with` value), and the test [`tests/idris2/with/with005/WithProof.idr`](https://github.com/idris-lang/Idris2/blob/main/tests/idris2/with/with005/WithProof.idr) (`filterSquared p (x :: xs) with (p x) proof eq`, then `rewrite eq in …` in the `True` clause). The CHANGELOG notes "Added syntax to specifying quantity for proof in with-clause" |

How each reads to a newcomer: Lean's `match h : e` has the same problem as
ours, because Lean's colon also means "has type". Its `generalize h : e = x`
doesn't. Agda's and Idris's forms put a word between the expression and the
name (`in`, `proof`), and Rocq's says `eqn`. Three of the four systems
avoid a bare colon here, and only Rocq's word says "equation".

Not verified:
- **The direction of Rocq's `eqn:` equation.** The manual's wording, quoted
  above, names both sides but not their order.
- **The direction of Idris 2's `proof` equation.** The test is consistent
  with `p x = True`, but no doc page states it.
- **`remember e as x eqn:H` in Rocq.** I didn't reach its manual entry.
- **Haskell, F\* and Dafny.** Not surveyed. Haskell's `case` has no equation
  for the scrutinee to name. I didn't check the other two.

## The recommendation in detail: `match h: e = _ with`

**Meaning.** A named scrutinee must be an equation whose right side is a
bare `_`. `h` then has type `e = p` in the arm whose pattern is `p`. `_`
already means "a hole the compiler fills in" (`Expr::Hole`,
`crates/syntax/src/ast.rs`). Here the compiler fills it in with each arm's
pattern. The rest of §4.6 is unchanged: the original
expression is kept, a variable scrutinee is generalised, equality is
homogeneous, and the equation is unnamed when absent. Several scrutinees
are `match h1: a = _, h2: b = _ with`.

**What becomes an error.** `match h: e with`, with a fix-it to `match h: e
= _ with`. An unnamed `match e = _ with` is the same error: there is no
name to bind. A named match on a decided equation is `match h: (x = y) =
_ with`. Its right side is the decided equation, and the bare `_` comes
last.

**Ambiguity.** No new syntax: `h: e = _` already parses as a name and an
expression. The elaborator, not the parser, takes the top-level `= _` off a
named scrutinee. Today `x = _` as a scrutinee would be a decided equation
with a hole on one side, and nothing can solve the hole. Even so, the
change gives the form a new meaning only where it couldn't have one
already. `c < x = _` is `E-COMPARISON-CHAIN` (comparisons don't chain with
`=`), so the 89 comparison scrutinees gain brackets. They read better for
it, since `(c < x) = _` shows that the equation is about the test.

**Formatters and editor.** Neither the Rust formatter nor `tools/fmt`
changes. `tools/fmt`'s `Scrutinee` keeps its name and colon, and its value
is an ordinary `Infix` expression with an `Atom` `_`. Where the slices
that read `match` also read those (to be checked by the implementing lane;
I didn't trace the slice grammars), the two stay in sync with no new
proofs.
The LSP's "Split on" actions (`crates/lsp/src/arms.rs`) compare a
scrutinee's text with a variable's name, which a named scrutinee doesn't
match today either. They are unchanged.

**Docs.** syntax.md's house-style paragraph (which lists `match h: e with`
beside `if h: P`), the `match` section, and about 30 mentions elsewhere in
it. The guide's chapters 7 and 10 and their examples. syntax-conveniences.md
§4.6 gets a pointer to this note. Error messages that print `match h:`
(`crates/syntax` refuses `match h: reify t`, and `E-REWRITE-NOTHING`'s note)
change too.

**Cost to the reader.** Four more characters per use, and brackets on
comparisons. In return, the type is on the page, and the line no longer
looks like `if h: P`.

### Real uses, rewritten

**1. `crates/elab/src/std/Fail/Walk.sw`, `Fail.toResultAlike1`** (the line
Matt misread):

```
-- today
    match e1: Fail.toResult t1 with
      | Ok v1 => rewrite step v1
      | Err m => byComputing
-- recommended
    match e1: Fail.toResult t1 = _ with
-- runner-up
    match Fail.toResult t1 proof e1 with
-- rejected, for comparison
    match Fail.toResult t1 as e1 with
```

**2. `aoc/src/Aoc/Year2025/Day03/Proofs/Best.sw`, `pickGe`** (a decided
comparison; today it reads like `if e: c < x`):

```
-- today
      match e: c < x with
        | True => arithmetic [pickGe w more x more]
        | False => pickGe w more c after
-- recommended
      match e: (c < x) = _ with
-- runner-up
      match c < x proof e with
```

**3. `aoc/src/Aoc/Year2020/Day09/Proofs/Part1.sw`** (a long scrutinee that
already has a real type annotation inside it):

```
-- today
      match c: ({ numbers = front.take preamble }: Window).sumsTo number with
-- recommended
      match c: ({ numbers = front.take preamble }: Window).sumsTo number = _ with
-- runner-up
      match ({ numbers = front.take preamble }: Window).sumsTo number proof c with
```

In 3 the trailing form puts the name at the far end of a long line, after
an annotation that really is one. The recommended form keeps the name at
the front, where proofs look for it. The annotation that follows is now
true as well: `c` has type "this sum test equals _".

## Why not the runner-up

`match e proof h with` reads well in short cases, and Idris readers know it.
Against it:

- It doesn't say "equation". A newcomer learns that `h` is a proof but
  must guess what of. Matt's test asks that they can tell it is an equation
  about the scrutinee.
- `proof` is a name in core (`Witness x proof`). As a contextual word it has
  to end a scrutinee's application, so `match Witness x proof with` changes
  meaning, unless `proof` becomes a keyword and the field is renamed.
- It moves the name from the front of the line to the end, so the
  scrutinee node changes order in both formatters. That means new
  `tools/fmt` grammar and proofs, which by D3688 and D3704 must keep pace
  with the Rust formatter.

If Matt prefers no colon at all, it is the better of the word forms: `as`
means alias or the scrutinee itself, `in` and `=` already parse, and `eqn`
is cryptic.

## D question

**D3781: respell the named match as `match h: e = _ with`? [rec: yes]**

- **The problem.** `match h: e with` looks like a type annotation, "`h` has
  type `e`", but `h` is the equation `e = pattern`, and its type differs
  from arm to arm. Matt misread one in `Fail/Walk.sw`, and `match e: c < x`
  looks exactly like `if e: c < x`, which means something else.
- **The change.** Write the equation's type: `match h: e = _ with`, where
  `_` is each arm's pattern (`match e: (c < x) = _ with` for a comparison).
  The colon then means "has type" everywhere, as it does in Lean's
  `generalize h : e = x`. The old spelling becomes an error with a fix-it.
  `if h: P then` is unchanged. Runner-up: Idris 2's `match e proof h with`.
- **What it should do.** A reader sees from the line itself that `h` is an
  equation about the scrutinee (estimated; there's no measure but reading).
  Each use gains 4 characters, plus brackets on the 89 comparison uses
  (measured by grep). Neither formatter nor the editor changes, since the
  parse is unchanged. The work is the elaborator's check, error messages,
  syntax.md, the guide, and a sweep of about 2,630 uses (one Sonnet or
  DeepSeek lane, estimated).
