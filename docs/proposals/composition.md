# Function composition: `g ∘ f`

Opus paper lane, SW-5431, 1 December 2026. Code read at `60e46ac67`. No
builds; probes with the main checkout's release binary in a scratch
project. Migration cost is not counted (D2303).

How claims are marked: **[read]** in this repo, with the file;
**[probed]** checked with the release binary; **[cited]** from a page
fetched for this note (sources at the end); **[estimated]** mine.

## In plain words

**The problem.** Matt (relayed by the AoC 2018 session): "we should
definitely have the ability to compose functions ... perhaps a Unicode
operator as well would be quite nice." Today `factor ∘ distribute = id`
has to be written
`((p: (a, Either b c)) => factor (distribute p)) = id := Quot.funext _ _ _ _ factorDistribute`.

**The change.** A std function `Function.compose`, the operator `∘` for
it with the ASCII spelling `<<`, forward composition `f >> g` as the same
term as `g ∘ f`, and a lemma `Function.ext` so that a pointwise proof
gives the equation of functions. The example becomes
`theorem: factor ∘ distribute = id := Function.ext factorDistribute`.

**What it should do.** Each of the laws (pointwise unfolding,
associativity, both identity laws) is `byComputing`, and the helper needs
no `_ _ _ _` [probed]. Programs get `xs.map (show ∘ score)` in place of
`xs.map (x => show (score x))`.

## 1. What there is now

- **`id`** is `def id (x: a): a := x` in `crates/elab/src/std/core/Helpers.sw`,
  beside `uncurry`. It is `Std.id`, *not* in the prelude: a program needs
  `import Std (id)` [read, probed: `E-UNKNOWN-NAME` with that note].
- **`Function`** is a library namespace, `std/Function/Function.sw`, one
  theorem (`Function.involutionInjective`); loaded only when imported
  [read].
- **`Quot.funext`** (`std/Quot/Quot.sw:33`), `import Std (Quot)`:
  `theorem Quot.funext ∀ (a: Type) (b: a → Type) (f g: (x: a) → b x) (h: ∀ (x: a) => f x = g x): f = g`,
  from `Quot.sound` (its one axiom); `Quot.funextProp` for proof-valued
  functions. Stated at `Type 0` only (no universe polymorphism) [read].
- **The kernel has eta for functions** ("functions are equal to their
  eta-expansions", `Quot.rebuild`'s doc), so `x => id (f x)` is `f` by
  computing [read, probed].
- **`|>`** pipes into the first argument, level 7, left-grouping; its
  right operand is parsed at the `++` level (`append_expr` in
  `pipe_chain`, `crates/syntax/src/parser.rs`) [read].
- **Method sections** `.f args` are `x => x.f args`; one that starts an
  expression takes the whole expression, every binary operator included
  (D1192), `|>` too [read, docs/syntax.md "Method sections"].
- **Operator sections** `(op e)`, `(e op)`, `(op)` for
  `+ * / % ++ = != == < <= > >= && || in !in <->` (D1193, D1195) [read].
- **How operators are added.** Fixed tokens in `crates/syntax/src/lexer.rs`
  (`Tok`); Unicode spellings are `UNICODE_ALIASES`/`unicode_alias`, each the
  very token of its ASCII form (D1200); levels are hand-written functions
  in the parser (`logic_chain`, `cmp_expr`, `pipe_chain`, …); lowering
  (`crates/syntax/src/lower/exprs.rs`) turns an operator into a call of a
  fully qualified std name (`p <-> q` is `Std.Iff p q`). There is no
  user-defined notation (D1207) [read].
- **`∘` today** is in the lexer's `UNSUPPORTED` table: "there's no
  composition operator: write a lambda" [read]. `>>` is two `>` tokens and
  an `E-PARSE` ("expected an expression, but found `>`") [probed]; `<<`
  likewise.
- **Typing Unicode.** No input method or abbreviations exist: the VS Code
  extension only highlights `[∈∉→↔∧∨¬≤≥≠]` (`editors/vscode/syntaxes/
  stitchwort.tmLanguage.json:140`), and the web editor has nothing [read].
  So every Unicode operator needs an ASCII spelling people can type.
- **The self-hosted formatter** (`tools/fmt`) has its own lexer
  (`tools/fmt/src/Syntax/Lexer.sw`, `Tok.unicodeAlias`, with lexer proofs in
  `LexReadsProofs.sw`, `GoodItemProofs.sw`). Slice 1's alphabet
  (`Fmt/Grammar1.sw`, `Tok.alphabet1`) has the arithmetic, comparison and
  logic operators but not `|>`; no slice's grammar has `|>` [read].

## 2. Other languages

| Language | Name | Operator | Fixity | Forward | Definitional? |
|---|---|---|---|---|---|
| Lean 4 | `Function.comp` | `∘` (no ASCII) | `infixr:90`; `+` is 65, application `max` = 1024 | none in core | yes: `fun x => f (g x)`, `@[inline, implicit_reducible]` |
| Haskell | `(.)` | `.` | `infixr 9` (tightest operator) | `>>>` / `<<<`, `infixr 1` (Control.Category) | yes, a plain definition |
| Agda stdlib | `_∘_` (dependent), `_∘′_` | `∘` | `infixr 9` | none; `_|>_` is application, `infixl 0` | yes: `f ∘ g = λ x → f (g x)` |
| Idris 2 | `(.)` | `.` | `export infixr 9 ., .:` | none; `|>` is `infixl 0` | yes, `%inline` |
| F# | — | `<<` backward, `>>` forward | same level as `<op`/`>op`, left; looser than `::` and arithmetic, tighter than `&&` | `>>` | n/a (no proofs) |
| OCaml | `Fun.compose` (since 5.2) | none in Stdlib | — | none | n/a |

All are cited. Not verified: Haskell's `(.)` definition text and INLINE
pragma (the fetched page held only the fixity), and whether Agda's
`_∘_` reduces by `refl` in every case its dependent type allows (the
definition is a lambda, so it does for the non-dependent use).

What to take from this: every proof assistant makes it a plain function
that computes, right-grouping, binding tighter than arithmetic and looser
than application; `.` is unavailable to us (it is dot notation); `<<`/`>>`
are the established ASCII pair (F#, also Elm [not rechecked]).

## 3. The proposal

### 3.1 The function

```
--| `g` after `f`: `(g ∘ f) x` is `g (f x)`. …
def Function.compose (g: b → {e} c) (f: a → {e} b): a → {e} c := x => g (f x)
```

In `std/core/Helpers.sw`, beside `id`, because the operator lowers to
`Std.Function.compose` and must work without an import (as `<->` needs
`Std.Iff`). The name follows OCaml's `Fun.compose` and Lean's
`Function.comp` in the namespace std already has. Row-polymorphic, as
`List.map` is, so `parse >> solve` works when `parse` fails. *(Design's
call.)*

Alternative rejected: lowering `g ∘ f` straight to the lambda
`x => g (f x)` (as `a > b` is `b < a`), which keeps hashes and needs no
definition. But goals would then show the lambda, `rewrite`/`search`
couldn't find `?g ∘ ?f`, and `(∘)` as a value would have nothing to name.
A definition is what every proof assistant above does.

### 3.2 Spelling, precedence, grouping

- `g ∘ f`, ASCII `g << f`: one token, as D1200 requires (**Q1**).
- Forward `f >> g`: the same term as `g ∘ f`, the way `a > b` is `b < a`
  (**Q2**). Goals print `g ∘ f`. Operands are evaluated left to right as
  written; since they're nearly always names, this shows only with an
  operand that performs something, as for `>`.
- **Level 10.5**: tighter than `* / %` (and so than `++`, `..<`, `|>` and
  every comparison and connective), looser than prefix `!` `-` and
  application. `∘`/`<<` group to the right, `>>` to the left, which gives
  the same term: `h ∘ g ∘ f` is `h ∘ (g ∘ f)`, and `f >> g >> h` is
  `(f >> g) >> h`, which is `h ∘ (g ∘ f)`. Mixing the two without brackets
  is `E-PARSE` with a note to bracket (as `<` with `>`). Grouping doesn't
  matter to meaning (associativity is `byComputing`), only to the term
  and its printing.

How mixed expressions parse:

| Written | Is |
|---|---|
| `g ∘ f x` | `g ∘ (f x)`: application first; `(g ∘ f) x` needs brackets, as in Haskell |
| `g ∘ f = id` | `(g ∘ f) = id` |
| `x \|> g ∘ f` | `x \|> (g ∘ f)`, i.e. `g (f x)` (∘ is tighter than `++`, which bounds `\|>`'s operand) |
| `xs.map (show ∘ score)` | the composite passed as one argument |
| `not ∘ xs.contains` | `not ∘ (xs.contains)`: dots bind tightest |
| `!p ∘ q` | `(!p) ∘ q`, a type error; write `not ∘ q` |
| `a + g ∘ f` | `a + (g ∘ f)`, a type error naming `∘` |
| `(.name ∘ parse)` | `(x => x.name) ∘ parse`, see below |

- **Sections.** A method section stops before `∘`, `<<` and `>>`: their
  operands are functions, so `(.name ∘ parse)` composes the section rather
  than meaning `x => x.name ∘ parse`, which would only check if `x.name`
  were itself a function. An exception to D1192 (which a section's
  "operators included" list would otherwise extend to), recorded here as
  the design's call; the lane adds a reject example for the rare
  `x => x.f ∘ g` (write the lambda).
- **Operator sections** `(∘ f)`, `(g ∘)`, `(∘)` join the list in
  docs/syntax.md: `(∘)` is `g f => g ∘ f`, so `fs.foldRight (∘) id`
  composes a list of functions.
- **Layout.** A line starting with `∘`, `<<` or `>>` continues the line
  above (as for `|>` and the other infix operators no expression begins
  with), so a long forward chain may be broken before each `>>`.

### 3.3 Goals, hovers and messages

`Function.compose g f` prints `g ∘ f` whichever way it was written (`<<`,
`>>`, a call): one form, as statements print `∧` and `→` (D1204). Applied
to a third argument it prints `(g ∘ f) x`. Hover on the operator shows
`Function.compose` and its doc. The `UNSUPPORTED` entry for `∘` goes, and
the "Unicode spellings" table gains `<<` / `∘`.

### 3.4 Lemmas

In core (`core/Helpers.sw`, no import needed), all `byComputing` [probed,
with `compose` as a local definition, `Type 0`]:

- `Function.composeApply ∀ (g) (f) (x): (g ∘ f) x = g (f x)`: for
  `rewrite` and `search`; the checker sees it anyway.
- `Function.composeAssoc: (h ∘ g) ∘ f = h ∘ (g ∘ f)`.
- `Function.idCompose: id ∘ f = f` and `Function.composeId: f ∘ id = f`
  (eta makes both computations).

In `std/Function/Function.sw` (imports `Quot`; a program writes `import
Std (Function)`):

- `Function.ext ∀ [f g: a → b] (h: ∀ (x: a) => f x = g x): f = g`:
  `Quot.funext _ _ _ _ h`. `f` and `g` come from the goal, so
  `theorem: half ∘ twice = id := Function.ext halfTwice` and
  `Function.ext (n => arithmetic)` both check [probed]. Non-dependent; the
  dependent form stays `Quot.funext`.
- `Function.leftInverse ∀ [g: b → a] [f: a → b] (h: ∀ (x: a) => g (f x) = x): g ∘ f = id`:
  the motivating case by name; `Function.ext h` is its proof.

Like `Quot.funext`, all at `Type 0`.

A probe found one gap [probed]: with `compose` row-polymorphic,
`compose double parse` (`double: Nat → Nat`, `parse: Text → {Fail} Nat`)
is `E-TYPE-MISMATCH` ("expected `Text → Nat`, but this has type
`Text → {Fail} Nat`"): the first argument fixes the row to empty before
the second is seen. `compose (n => double n) parse` checks. Stage 1 must
make `double ∘ parse` check, or file the row inference as its own ticket
and note the workaround in the guide; the operator is much less useful
without it. Fixed by SW-5435: a pure function passed where the row is
still unknown is checked at the end of the call, so `parse` decides the
row (`examples/accept/pure-function-in-open-row.sw`).

### 3.5 Docs, formatters, tour, lint

- **docs/syntax.md**: the precedence table gains level 10.5; the Unicode
  table gains `<<`/`∘`; a short "Composition" section after "Pipe
  forward"; operator sections list; the leading-operator list under
  Blocks; the line "`>>` isn't an operator" goes.
- **Guide**: a few lines in the functions chapter, and in
  `docs/guide/10-proofs.md` the `Function.ext` pattern for equations
  between functions.
- **Tour**: a page `web/guide/41-composition.sw` (`show ∘ score`, a
  `>>` pipeline, `g ∘ f = id` by `Function.ext`).
- **VS Code grammar**: add `<<|>>|∘` to the operator regex.
- **Rust formatter** (`crates/fmt`): spaces around the operator, keeps the
  spelling written (D1209), breaks a long chain before each operator as
  for `|>`.
- **Self-hosted formatter** (`tools/fmt`): its lexer learns the tokens
  and the `∘` alias, with the lexer proofs extended (an alias proof like
  `aliasAscii` covers one more case). The construct stays **outside**
  every slice's grammar, as `|>` is, so the formatter refuses a file using
  it, never formats it differently (D3688, D3704). Moving it into a slice
  is scope, Matt's, and not proposed.
- **Lint** (**Q3**): `L-COMPOSE`, a hint, on `x => g (f x)` where `x`
  appears only there, has no written type, and `g`, `f` don't mention it;
  suggests `g ∘ f` (`--fix=compose`). Not on `x => f x` (eta), nor where
  either side is a method chain on `x` (that's `method-section`'s), nor
  three-deep chains beyond suggesting `h ∘ g ∘ f`. The two terms are
  convertible (proofs still check) but not identical: unlike
  `method-section`, a fix changes hashes.

## 4. Stages

Estimates in agent time, from similar past lanes (the bounded binders and
`<->` operator lanes) [estimated].

| Stage | Work | Model | Est. |
|---|---|---|---|
| 1 | `Function.compose` and the core lemmas; tokens `<<`, `>>`, alias `∘` (drop from `UNSUPPORTED`); parser level, grouping, mixing error, section stop, operator sections, layout; lowering; printer and hover; Rust formatter; row gap (§3.4) fixed or filed; accept/reject/goals examples; hash snapshots re-recorded (prelude grows) | Opus (syntax and std core, D2506) | 50 min |
| 2 | `Function.ext`, `Function.leftInverse`; docs/syntax.md, guide, tour page, VS Code grammar | Sonnet | 25 min |
| 3 | `tools/fmt` lexer: tokens, alias, proofs; refusal test | Sonnet (Opus if the lexer proofs resist) | 40 min |
| 4 | `L-COMPOSE` hint and fix (if Q3 is yes) | DeepSeek | 30 min |

Stages 2 to 4 can run in parallel after stage 1.

## 5. Decisions for Matt

**Q1 (stage 1 needs it): the ASCII spelling of `∘`.**
The problem: D1200 gives every Unicode operator an ASCII token, and
nothing in our editors types `∘`. Options: (a) `<<`, F#'s and Elm's
backward composition, free today; (b) `<<<`, Haskell's Category
spelling, rarer and clumsier; (c) no ASCII spelling, Unicode only, as in
Lean, breaking D1200. **Recommendation: (a) `<<`.**

**Q2 (stage 1): forward composition `f >> g`.**
The problem: our pipelines read left to right (`|>`, Gleam/Elixir style),
and `∘` reads right to left; `xs.map (parse >> score >> show)` reads in
run order. Options: (a) add `>>` as the same term as `g ∘ f`, printed
back as `∘` in goals, like `>` and `<` (one function, one set of lemmas);
(b) no forward form: `∘` only, and pipelines stay `x |> f |> g`.
**Recommendation: (a)**: it costs one token and a parser rule, and it
completes the F# pair people will expect once `<<` exists.

**Q3 (stage 4): a hint suggesting `∘`.**
The problem: existing code has many `x => g (f x)` lambdas, and new
users won't know the operator. Options: (a) `L-COMPOSE` as a hint, with
`--fix`, never applied unasked; (b) no lint. **Recommendation: (a)**, as
for `method-section`; note a fix changes hashes (the terms are
convertible, not identical).

**The design's calls** (recorded, not questions): the name
`Function.compose` in core; row-polymorphic signature; level 10.5 and the
groupings; sections stop at `∘`; `(∘)` sections; printing as `∘` always;
the lemma names; `Function.ext` in the `Function` library file; `id` stays
outside the prelude; outside the self-hosted formatter's slices.

## Sources

- Lean 4 `Function.comp`: <https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Prelude.lean>
  (definition, attributes); `∘` fixity `infixr:90`, `+` at 65, `max` 1024:
  <https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Notation.lean>
- Haskell `infixr 9 .`, `infixr 0 $`:
  <https://hackage-content.haskell.org/package/ghc-internal-9.1402.0/docs/src/GHC.Internal.Base.html>;
  `>>>`/`<<<` `infixr 1`:
  <https://hackage-content.haskell.org/package/base-4.22.1.0/docs/Control-Category.html>
- Agda `_∘_`, `_∘′_`, `_|>_` and fixities:
  <https://raw.githubusercontent.com/agda/agda-stdlib/master/src/Function/Base.agda>
- Idris 2 `(.)`: <https://raw.githubusercontent.com/idris-lang/Idris2/main/libs/prelude/Prelude/Basics.idr>;
  fixities: <https://raw.githubusercontent.com/idris-lang/Idris2/main/libs/prelude/Prelude/Ops.idr>
- F# `>>`, `<<`, precedence table:
  <https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/symbol-and-operator-reference/>
- OCaml `Fun.compose` (since 5.2): <https://ocaml.org/manual/5.3/api/Fun.html>
