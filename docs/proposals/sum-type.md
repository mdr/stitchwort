# A neutral two-way choice in std: `Either` (SW-5434)

**Status:** draft 1, 1 December 2026. Three decisions for Matt (§6), names
first; the rest is the design's call, marked so. Claims are marked
**[ran]** (probed with the release CLI of `main` at `bc7bccc15`, scratchpad
`lane-5434/`), **[read]** (this repo's code or docs) and **[cited]**
(another language's docs or source, linked).

## 1. The problem

Std's only data type with two alternatives is `Result a e` (`Ok`/`Err`). Its
names say success and failure, so a program that means "one of two kinds"
(Advent of Types' `distribute: (a, Either b c) → Either (a, b) (a, c)`, a
line that is either of two instruction kinds, a list split two ways) either
borrows `Result` and misleads the reader, or declares its own type, as the
AoC 2018 session did. Matt (relayed 1 Dec 2026): "we have like a result type
which is isomorphic but has a semantic implication for humans reading it ...
either is maybe more neutral."

## 2. What exists

**`Result`** **[read]** (`std/core/Result.sw`, `std/Result/Result.sw`):
`type Result (a: Type) (e: Type): Type = | Ok (value: a) | Err (error: e)`,
in the core and the prelude. API: `getOrElse`, `errorOrElse`, `IsOk`,
`okNotErr`, `errNotOk`, `decOk`, `decErr`, `decEq` (core); `map`,
`mapError`, `flatMap`, `toOption`, `isOk`, `traverse` (a `@[tailrec]`
loop), `Option.toResult`; lemmas `mapMap`, `okInjective`, `flatMapEqOk`,
`traverseCons`, `traverseAll2`, `traverseOfAll2`, `toOptionToResult`.
Instances `DecEq` (`core/DecEq.sw`) and `Show` (`core/Show.sw`), written
by hand. `Std.Fail` converts to and from it.

**`Or`** **[read]** (`core/Logic.sw`):
`type Or (p: Prop) (q: Prop): Prop = | Inl (left: p) | Inr (right: q)`,
written `p ∨ q`. It is a proposition, and the kernel has no cumulativity
(`docs/core.md`: "no cumulativity"), so it can't hold data and a data sum
can't be `Or` at `Type`. `Inl`/`Inr` are prelude constructors, so a data
sum can't reuse them either (D3615: one meaning per name in a file).

**Others** **[read]**: `Effect.Plus l r = | L | R` (effect signatures,
not for programs); `Nat.LexLess` has `First`/`Second` (a proposition);
`Std.Key` (terminal keys) has `Left` and `Right`, outside the prelude;
`examples/accept/eqeq-data.sw` declares `Either2 = | InL | InR` as a test
type.

**The prelude** **[read]** is a fixed list in `crates/elab/src/scope.rs`
(`PRELUDE`, D266): a core declaration not on it is `Std.X` and needs
`import Std (X)`. A probe adding `Either` to a copy of the core without
touching the list got `E-UNKNOWN-NAME ... isn't in the prelude; add import
Std (Either)` **[ran]**. Short names resolve by level: local, the file's
own, imported by name, `(..)`, then the prelude (docs/syntax.md, "A short
name"). A higher level wins silently; two things at one level are
`E-AMBIGUOUS` where used.

**Programs' `Left`/`Right`** **[read]** (grep of `aoc/`, `games/`,
`tools/`, `examples/` for type declarations): `Aoc.Common.Grid` `Direction
= | Up | Right | Down | Left`; 2025 day 1 `Turn = | Left (distance: Nat) |
Right (distance: Nat)`; 2025 day 7 `Turn = | Left | Right`; 2024 day 21
`Direction`; 2020 day 12 `Side = | Left | Right`; five `examples/accept`
files (`Turn`, `Direction`). The roguelike imports `Std.Key (Left, Right)`
in `Rogue.Input` and `Rogue.Proofs.Input`. No program declares a
constructor `Inl`/`Inr`; about 20 AoC proofs match on `Or`'s.

### 2.1 Probes: a std `Left` beside a program's **[ran]**

| Setup | Result |
|---|---|
| `import Std (Either)` (an `Either = \| Left \| Right` added to a scratch core), file declares `Turn = \| Left \| Right`, writes `Either.Left` | `W-CTOR-HIDES`: "the constructor `Left` hides `Either.Left` in this file"; the file's `Left` is `Turn.Left` everywhere |
| same, `match x with \| Left n => …` on `x: Either Nat Text` | `E-TYPE-MISMATCH`: "these patterns match a `Probe.Both.Turn`, but the argument has type `Either Nat Text`", **no note** about the hiding (finding F1) |
| `import Std (Key)`, own `Turn = \| Left \| Right`, writes `Key.Left` | `W-CTOR-HIDES` as above; checks |
| `import Std.Key (Left, Right)` and own `Left` | `E-IMPORT-CLASH`: "remove the import, and write `Std.Key.Left`" |
| a file importing both `Std (Key)` and `Probe.Imp (Turn)`, writing `Left` | `E-AMBIGUOUS`: "write `Probe.Imp.Turn.Left` or `Key.Left`" |
| prelude analogue: own `Cell = \| Wall \| None`, `\| None => 0` on an `Option` | `E-TYPE-MISMATCH` with the note "write `Option.None`" |
| prelude analogue: `import Probe.Pre (Cell)`, then `def o: Option Nat := None` | `E-TYPE-MISMATCH` "expected `Option Nat`, but this has type `Cell`", no warning, **no note** (finding F2) |
| a goal `(Left 3: Either Nat Text) = Right "x"` | `⊢ Left 3 = Right "x"` |

So: a program's own `Left` always beats std's, with or without the
prelude; it costs nothing unless one file wants both, and then the file
writes `Either.Left` (D3615's rule). The sharp edge is the error when the
two meet by accident (F1, F2), which is a diagnostics fix, not a reason to
pick other names.

## 3. Other languages **[cited]**

| Language | Type | Constructors | Where | Operator | Notes |
|---|---|---|---|---|---|
| Haskell | `Either a b` | `Left`, `Right` | Prelude | none | "the `Right` constructor is used to hold a correct value" (mnemonic); `either`, `lefts`, `rights`, `partitionEithers`, `isLeft`, `fromLeft` [H] |
| Lean 4 | `Sum α β` | `inl`, `inr` | `Init` (always) | `⊕`, `infixr:30`; `×` is 35, `→` 25, `∘` 90 | `PSum`/`⊕'` for sorts; `Except ε α = error \| ok` is the failure type [L1, L2, L3, L4] |
| Rust | none in std | | | | `Result` "represents either success (`Ok`) or failure (`Err`)" [R1]; the `either` crate's `Either` "is symmetric and treats its variants the same way", with `map_left`, `map_right`, `either`, `flip`, `left`, `right` [R2]; `itertools::partition_map` returns two collections from an `Either`-valued function [R3] |
| Scala | `Either[A, B]` | `Left`, `Right` | `scala.util`, default import | none | right-biased since 2.12 (`map` is on `Right`); `fold`, `swap`, `left` projection; collections' `partitionMap` [S] |
| OCaml | `Either.t` | `Left`, `Right` | stdlib, since 4.12 | none | neutral by design: use `Result` when one side means failure; `map ~left ~right`, `map_left`, `map_right`, `fold`, `is_left`, `find_left`, `equal`, `compare` (Left first); `List.partition_map` [O] |
| Agda | `A ⊎ B` | `inj₁`, `inj₂` | `Data.Sum` (import) | `⊎`, `infixr 1`; `×` is `infixr 2` | `[_,_]` eliminator, `map`, `map₁`, `map₂`, `swap`, `fromInj₁` [A1, A2] |

Not verified: whether Scala's `Either` docs state the Left-is-failure
convention in those words (the fetched page was summarised, not quoted);
whether OCaml's `Result` has a `to_either` (the 5.x `Result` page has none
that I found); Lean 4's `Except` constructor order is `error` then `ok`
[L2], checked; Lean's arrow precedence is the parser's `checkPrec 25` [L4].

The pattern: languages with a separate failure type (OCaml, Rust, Lean)
keep the sum neutral and unbiased; Haskell and Scala, which use `Either`
*as* the failure type, bias it to the right. Stitchwort has `Result`, so
it is in the first group.

## 4. The proposal

**Name** (decision A): `Either a b`, `Left (value: a) | Right (value: b)`.
The names most readers know (Haskell, Scala, OCaml, Rust's crate), read
aloud as what they are, and match the ticket's examples. `Sum`/`Inl`/`Inr`
is impossible (Or's names); `Sum` with other constructors (`InL`, `First`)
is less familiar and `InL` beside `Inl` is a trap. Direction types keep
their `Left`/`Right` at no cost (§2.1).

**Placement** (decision B): not in the prelude; `import Std (Either)`. It
lives in `std/Either/Either.sw`, outside the core (nothing in the core
needs it). Reasons: the prelude holds what syntax, operators and
`deriving` need, and `Option`/`Result` (prelude-slim.md); `Either` is
occasional. In the prelude it would still lose silently to a program's own
`Left`, so the clash argument is weak either way; the cost of the prelude
is that every program's goals and errors may mention `Either.Left` where
a file's `Turn.Left` hides it, and F2-style surprises in files that import
a direction type.

**Operator** (decision C): no `⊕` now. Stitchwort has no `×` either
(tuple types are `(a, b)`), Unicode is only a spelling of fixed ASCII
operators (D1200) and `⊕` has no ASCII form, and the lexer refuses it today
(`E-PARSE: unexpected character ⊕` **[ran]**). If wanted later: a type
operator, right-associative, tighter than `->` and `<->` and looser than
`||` would read `a ⊕ b → c` as `(a ⊕ b) → c` (Lean: `→` 25 < `⊕` 30); it
never meets `∘` (SW-5431) in practice, since one joins types and the other
functions, but the grammar needs an order: `⊕` looser than `∘`, as in Lean
(30 < 90). SW-5431's note hadn't landed when this was written. Rejected:
`a ∨ b` on types meaning `Either` (by the operands' sort, as `||` already
reads `Bool` or `Prop`): neat, but a third meaning for one token, and
`Inl` patterns wouldn't match it.

**Printing** (design's call): as written, `Either Nat Text` and `Left 3`
**[ran]**; where a file's own `Left` hides it, `Either.Left`, by D3615's
existing printer rule. `Show` gives `Left 3` / `Right "x"` (source form, as
`Result`'s does).

**Unbiased** (design's call): no `flatMap` or `traverse`: a computation
that stops at one side is `Result`'s job (or `Fail`'s). `map` takes a
function for each side, as OCaml's and Agda's do.

### 4.1 API (design's call; names follow `Option`/`Result`)

All in namespace `Either`, receivers first so dot notation reads:
`x.mapLeft f`. Functions taking `f` let it perform abilities, as
`Result.map` does (`(f: a → {e} c) → {e} …`).

| Function | Type | Notes |
|---|---|---|
| `Either.elim` | `(x: Either a b) → (onLeft: a → {e} c) → (onRight: b → {e} c) → {e} c` | Haskell's `either`, OCaml's `fold`; named as `Decidable.elim` (`Option.fold`'s name would suggest a list fold) |
| `Either.map` | `(x) → (f: a → {e} c) → (g: b → {e} d) → {e} Either c d` | `bimap` |
| `Either.mapLeft`, `Either.mapRight` | one side, the other kept | |
| `Either.swap` | `Either a b → Either b a` | `Pair` has no `swap` to match; fine |
| `Either.isLeft`, `Either.isRight` | `→ Bool` | |
| `Either.left`, `Either.right` | `→ Option a`, `→ Option b` | for `xs.filterMap .left` (Haskell's `lefts`) |
| `Either.leftOr`, `Either.rightOr` | `(x) → (fallback: a) → a` | `fromLeft`; `Option.getOr`'s naming |
| `Either.IsLeft` | `→ Prop` (`Unit`/`Void`) | how `leftNotRight` is proved, as `Result.IsOk` |
| `Either.decEq`, `instDecEq`, `instOrd` (`Left` before `Right`, as OCaml), `instShow` | | hand-written as `Result`'s are; `deriving` if std can use it there |
| `Either.toResult` | `Either a b → Result a b` | `Left` → `Ok` |
| `Result.toEither` | `Result a e → Either a e` | `Ok` → `Left` |
| `List.partitionMap` | `(xs: List a) → (f: a → {e} Either b c) → {e} Pair (List b) (List c)` | one pass, `@[tailrec]` like `List.partition`'s loop, order kept |

The conversions keep the type parameters in place (`Result a e ≅ Either a
e`, `Ok` ↔ `Left`), rather than Haskell's `Either e a`: for a neutral type
position is the only meaning, and `Result.toEither r` then needs no
re-reading of its type. `List.partitionMap` goes in `Either.sw` (as
`Option.toResult` sits in `Result.sw`), so `List` doesn't import `Either`.
Not proposed: `lefts`/`rights` (`filterMap .left` says it), `distribute`
and friends (a program's, or later if two programs want them).

### 4.2 Lemmas (design's call)

```
theorem Either.leftNotRight ∀ (x: a) (y: b): (Left x: Either a b) ≠ Right y
theorem Either.rightNotLeft ∀ (y: b) (x: a): (Right y: Either a b) ≠ Left x
theorem Either.leftInjective ∀ [x y: a] (h: (Left x: Either a b) = Left y): x = y
theorem Either.rightInjective ∀ [x y: b] (h: (Right x: Either a b) = Right y): x = y
theorem Either.swapSwap ∀ (x: Either a b): x.swap.swap = x
theorem Either.mapId ∀ (x: Either a b): x.map (v => v) (v => v) = x
theorem Either.mapMap ∀ (f: a → c) (g: b → d) (h: c → p) (k: d → q) (x: Either a b):
    (x.map f g).map h k = x.map (v => h (f v)) (v => k (g v))
theorem Either.mapLeftIsMap ∀ (f: a → c) (x: Either a b): x.mapLeft f = x.map f (v => v)
theorem Either.mapRightIsMap ∀ (g: b → d) (x: Either a b): x.mapRight g = x.map (v => v) g
theorem Either.elimSwap ∀ (f: a → c) (g: b → c) (x: Either a b): x.swap.elim g f = x.elim f g
theorem Either.elimMap ∀ (f: a → c) (g: b → d) (h: c → r) (k: d → r) (x: Either a b):
    (x.map f g).elim h k = x.elim (v => h (f v)) (v => k (g v))
theorem Either.isLeftNotIsRight ∀ (x: Either a b): x.isLeft = !x.isRight
theorem Either.toResultToEither ∀ (x: Either a b): x.toResult.toEither = x
theorem Result.toEitherToResult ∀ (r: Result a e): r.toEither.toResult = r
theorem List.partitionMapFilters ∀ (xs: List a) (f: a → Either b c):
    xs.partitionMap f = MkPair (xs.filterMap (v => (f v).left)) (xs.filterMap (v => (f v).right))
theorem List.partitionAsMap ∀ (xs: List a) (p: a → Bool):
    xs.partition p = xs.partitionMap (v => if p v then Left v else Right v)
theorem List.partitionMapLength ∀ (xs: List a) (f: a → Either b c):
    (xs.partitionMap f).fst.length + (xs.partitionMap f).snd.length = xs.length
```

`partitionMapFilters` mirrors `List.partitionFilters` and is the one the
others come from; `partitionAsMap` states the relation to `List.partition`
the ticket asks for (`partition` stays as it is: it needs no `Either` and
is the common case).

### 4.3 Runtime and docs

Runtime: nothing special. Data values are tagged objects in JS
(`{ tag: "Some", value: … }`, `crates/js`) **[read]**, and neither backend
special-cases `Result`, so `Either` needs no backend work.

Docs: a short section in guide chapter 3 ("Data") or 6 (library), after
`Result`, saying when to use which (`Result` when one side is a failure),
with a checked example; a line in the std index docs. No `docs/syntax.md`
change without an operator, and no tour page (not a feature a newcomer
would enjoy on its own; it can appear in `12-option-list.sw` if that page
grows a "two ways" example).

## 5. Stages

| Stage | Work | Model | Estimate (agent time) |
|---|---|---|---|
| E1 | `std/Either/Either.sw`: the type, §4.1's API, instances, §4.2's lemmas, tests; `Result.toEither`; `List.partitionMap` | Sonnet | 30-40 min |
| E2 | Guide section and std docs; replace the AoC 2018 session's own `Either` if it wants (through that session) | Sonnet or DeepSeek | 15 min |
| F | Findings F1 and F2 (§7) | DeepSeek | 20 min each |
| (B yes) | add `Either` to the core and `PRELUDE`; Rust list edit; core files move | Opus (std core) | +20 min |
| (C yes) | `⊕` token with an ASCII spelling, parser level, goal printer, Rust formatter, `tools/fmt` (reads it or refuses, D3704), syntax.md | Opus | 1-1.5 h |

E1 needs only decision A; B and C change where it lives or add a stage.

## 6. Decisions for Matt

**A. Names.** *Problem:* the type and its constructors. *Options:* (1)
`Either` / `Left` / `Right`; (2) `Sum` / `First` / `Second`; (3) `Sum`
with `InL` / `InR` (`Inl`/`Inr` are `Or`'s and can't be reused).
*Recommendation:* (1). Known from four languages, and a program's own
`Left`/`Right` keeps working (§2.1); a file wanting both writes
`Either.Left`.

**B. Prelude or import.** *Problem:* whether `Either` needs `import Std
(Either)`. *Options:* (1) import; (2) prelude, beside `Option` and
`Result`. *Recommendation:* (1): occasional use, keeps the prelude to
what syntax and errors need, and keeps `Either.Left` out of goals in files
that never mention it.

**C. A `⊕` type operator.** *Problem:* `a ⊕ b` reads well in statements.
*Options:* (1) none; (2) `⊕` with an ASCII spelling, tighter than `->`,
looser than `∘`, right-associative. *Recommendation:* (1) for now: no
`×` exists to pair it with, it needs a new ASCII operator, and both
formatters and the printer; revisit if proofs about sums become common.

## 7. Findings

- **F1** **[ran]**: a `match` whose arms use a hidden constructor gets
  "these patterns match a `Turn`, but the argument has type `Either Nat
  Text`" with no note naming the hiding; the single-pattern message has
  one ("write `Option.None` for that one"). The match-level message should
  say the same.
- **F2** **[ran]**: `import Probe.Pre (Cell)` brings `Cell.None`, which
  then hides the prelude's `None` with no warning (`W-CTOR-HIDES` covers
  only the file's own declarations), and `def o: Option Nat := None` gets a
  bare "expected `Option Nat`, but this has type `Cell`". The mismatch
  should carry the hiding note.
- **F3** **[ran]**: `import Std.Key (Key)` says "`Key` has no `Key`";
  it could suggest `import Std (Key)` (the type is `Std.Key`).

## Sources

- [H] Haskell `Data.Either`, base 4.22.1.0: https://hackage-content.haskell.org/package/base-4.22.1.0/docs/Data-Either.html
- [L1] Lean 4 `Sum`, `⊕` (`infixr:30`), `PSum`: https://github.com/leanprover/lean4/blob/master/src/Init/Core.lean
- [L2] Lean 4 `Except`: https://github.com/leanprover/lean4/blob/master/src/Init/Prelude.lean
- [L3] Lean 4 `×` (`infixr:35`), `∘` (`infixr:90`): https://github.com/leanprover/lean4/blob/master/src/Init/Notation.lean
- [L4] Lean 4 arrow (`checkPrec 25`): https://github.com/leanprover/lean4/blob/master/src/Lean/Parser/Term.lean
- [R1] Rust `Result`: https://doc.rust-lang.org/std/result/enum.Result.html
- [R2] `either` crate 1.19.0: https://docs.rs/either/latest/either/enum.Either.html
- [R3] `itertools` 0.15.0 `partition_map`: https://docs.rs/itertools/latest/itertools/trait.Itertools.html
- [S] Scala `Either`: https://www.scala-lang.org/api/current/scala/util/Either.html
- [O] OCaml `Either`: https://ocaml.org/manual/latest/api/Either.html
- [A1] Agda `Data.Sum.Base` (`infixr 1 _⊎_`): https://agda.github.io/agda-stdlib/master/Data.Sum.Base.html
- [A2] Agda `Data.Product.Base` (`infixr 2 _×_`): https://github.com/agda/agda-stdlib/blob/master/src/Data/Product/Base.agda
