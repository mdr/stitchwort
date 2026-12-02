# A derived index for enumerations (SW-5491)

**Status:** proposed, 2 December 2026: D3856-D3858 for Matt. A paper lane: nothing in
the tree changed. Asked by the AoC 2018 session for Matt.

How claims are marked: **[checked]** read in the code at the place given;
**[measured]** run today with the main checkout's release CLI (`check --no-cache`,
`STITCHWORT_TIMINGS=decls`, one run each); **[cited]** from a page fetched today,
linked; **[inferred]** reasoning, not run; **[estimated]** a number I expect.

## 1. In plain words

**The problem.** A type like `type Color = | Red | Orange | Yellow | Green | Blue
| Violet` already gets `==`, `<`, printing and a list of every value
(`Finite.all`), but no way to ask "which number is this colour?" or "how many
colours are there?". So programs write the table by hand and hard-code the count.
AoC 2026 day 2 has a six-line `Color.position` table and a `% 6`; 2024 day 6
writes a direction's number, its inverse, and three lemmas about them (19 lines)
so that a guard's state fits under a bound. Nothing checks that a table follows
the declaration order, which `<` uses.

**The change.** Every enumeration (a type whose constructors have no fields) gets
`Color.index` (0 for `Red`, 5 for `Violet`, the declaration order `<` already
uses), `Color.count` (6), `Color.fromIndex` (`Nat → Option Color`) and the
lemmas that tie them together, like `==` and `Finite` are today.

**What it should do.** Day 2 loses its table and its 6; day 6 loses 19 lines; the
facts a proof needs ("an index is below the count", "the same index means the same
colour", "`<` is `<` on indexes") come ready-made, also for a type with more than
64 constructors, where `cases` can't prove them at all today [measured, §3].

## 2. Where programs work around it today [checked, by grep]

Searched `aoc/`, `games/rogue`, `tools/fmt` and std for a function from a type to
`Nat` whose clauses list constructors with consecutive numbers, and for
`Finite.all … indexOf`.

| Where | What is written by hand | Lines |
|---|---|---|
| `aoc/src/Aoc/Year2026/Day02/Day02.sw` | `Color.position` table; `6` in `distanceTo`; `here.position + 1` in the spec | 7 |
| `aoc/src/Aoc/Year2024/Day06/Proofs/Bound.sw` | `directionIndex`, `directionOfIndex` (out of range is `Left`), `directionIndexSmall`, `directionOfIndexOf`, `directionIndexInjective`; the `* 4` in `stateCode` | 19 |
| `aoc/src/Aoc/Common/Proofs/Grid.sw` | `directionIndex`, used to prove four directions distinct (`notMemDirections`) | 5 |
| `aoc/src/Aoc/Year2024/Day21/Day21.sw` | `DirectionKey.index` over `Arrow Direction \| Activate` (a type **with** fields, five values) and `directionKeys`, a hand-written `Finite.all`, to tabulate a cost function | 8 |
| `crates/elab/src/std/core/Ordering.sw` | `Ordering.index`, used for `Ordering.decEq` (core, written before derivation exists, so it stays) | 4 |

Not counted: numbers that are the domain's (`Bool.toNat`, `Ansi.colourNumber`, 2021
day 10's `completionPoints`, the formatter's precedence levels). Nothing uses
`(Finite.all: List T).indexOf` yet. So: three hand-written enum indexes (two the
same `Direction` table), one for a type with fields, one in core.

## 3. What exists today

**Derived for every data type** (D3609; `crates/elab/src/derive*.rs`) [checked]:

- `T.%tag: T → Nat`, each constructor's position (two constructors or more), a
  kernel `Case` with a literal per branch (`derive.rs:1014`), not writable from
  source; and `T.%etaAt`: a value whose tag is `c` is constructor `c`.
- `==` and `<`; for an enumeration `T.%compare r s` is exactly
  `Nat.compare (T.%tag r) (T.%tag s)` (`derive_ord.rs`, header).
- `Finite` (`derive_finite.rs`): `T.%all`, constructors in declaration order, each
  with every value of its fields, first field slowest, matching `<`. None for a type
  with a `Nat`, function or recursive field.
- Public names too: `T.ext`, `T.induct`. A module that declares its own `T.ext`
  keeps it and the derived one is skipped (`derive_ext.rs`).

So the index already exists for every type and `<` and `==` run on it; it has no
public name and no lemmas.

**The workaround a user writes today** [measured, scratch probe]:

```text
def Color.position (c: Color): Nat := (Finite.all: List Color).indexOf c
theorem positionSmall ∀ (c: Color): c.position < 6 := cases c
theorem roundTrip ∀ (c: Color): (Finite.all: List Color).get c.position = Some c := cases c
```

It checks, but it searches the list at run time, still hard-codes 6, and the
lemmas cost a split per constructor:

| Constructors | Type's own derivation | `positionSmall` | `roundTrip` |
|---|---|---|---|
| 6 | 61K steps, 7 ms | 21K | 16K |
| 30 | 346K, 37 ms | 268K | 233K |
| 100 | 2.9M, 525 ms | refused: `E-CASES-BUDGET` (64 cases) | refused |

Stating "`a < b ↔ a.position < b.position`" and proving it by `cases a, b` fails
even at 6 constructors (`E-CASES` on the first pair) [measured].

## 4. What other systems do [cited, fetched 2 December 2026]

- **Haskell** ([Report 2010, ch. 11](https://www.haskell.org/onlinereport/haskell2010/haskellch11.html)):
  `deriving Enum` only for enumerations, "numbered left-to-right with the indices 0
  through n − 1"; `fromEnum` and `toEnum`, and "toEnum raises a runtime error if the
  Int argument is not the index of one of the constructors". `deriving Bounded` gives
  `minBound`/`maxBound`. Opt-in. Cost: a partial `toEnum`; the count is
  `fromEnum maxBound + 1`, by hand.
- **Lean 4** ([API docs, `CtorIdx`](https://lean-lang.org/doc/api/Lean/Meta/Constructions/CtorIdx.html);
  [v4.24.0 notes](https://lean-lang.org/doc/reference/latest/releases/v4.24.0)):
  `T.ctorIdx : T → Nat` is generated automatically for every inductive with more
  than one constructor, extended in 4.24 from enumerations to all inductives "as a
  building block" for `BEq` and `noConfusion`. Earlier it was `toCtorIdx`, and
  `deriving DecidableEq` added an undocumented `ofNat` and `ofNat_toCtorIdx`
  ([Zulip, Kyle Miller](https://leanprover-community.github.io/archive/stream/270676-lean4/topic/computable.20enumeration.html)).
  So Lean has our `%tag`, public, with no count and the inverse as a by-product.
- **Mathlib** ([`FinEnum`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/FinEnum.html)):
  a class with `card : ℕ` and `equiv : α ≃ Fin (card α)`, which "assigns each
  element a rank"; built from a duplicate-free list (`ofNodupList`: `List.idxOf` and
  `List.get`), no deriving handler on that page. The index is a list search, which
  the Zulip thread calls too slow to run.
- **Rust** ([Reference, Enumerations](https://doc.rust-lang.org/reference/items/enumerations.html)):
  a unit-only enum casts to an integer with `as`, implicit discriminants counting
  from 0 in declaration order, explicit ones allowed; no built-in conversion back,
  and `mem::discriminant` for enums with fields is opaque. Always available, no
  count, no inverse.
- **OCaml ppx_deriving `enum`** ([README](https://github.com/ocaml-ppx/ppx_deriving/blob/master/README.md)):
  for argument-less variants, `t_to_enum : t -> int`, `t_of_enum : int -> t option`
  (`None` out of range), and `min_t`, `max_t`; `[@value 42]` renumbers. Opt-in.

Everyone with an index numbers from 0 in declaration order. The total inverse
(Haskell) is the one choice that costs users at run time; OCaml's `option` is the
safe one. Only Mathlib states the bijection; the only derived lemma is Lean's `ofNat_toCtorIdx`.

## 5. Options

### 5.1 Which types

- **(a) Enumerations only** (every constructor without fields). The index is
  `%tag`, already built; the count is the number of constructors; the inverse is
  the list `%all` read at a position. Every lemma is about one level of constructors.
- **(b) Every type with a derived `Finite`**, the index being the position in
  `Finite.all`: for `| A | B (x: X) (y: Y) | C`, `B x y` is `1 + x.index * Y.count
  + y.index`. That covers 2024 day 21, but needs an index on every field type (a new
  interface, Mathlib's `FinEnum`) and arithmetic lemmas per constructor and field,
  the shape whose cost [derived-instances-rethink.md](derived-instances-rethink.md)
  warns of.
- **(c) A std function over any `Finite` type with `==`**: `Finite.all.indexOf x`,
  lemmas proved once (`List.indexOfLt` exists). No derivation, but a search at run
  time, and a hand-written `all` may repeat a value.

I recommend (a). (b)'s one user, day 21, wants a table keyed by the value more
than a number; (c) can go into std when someone needs it, with no decision.

### 5.2 Names

**`index`** (as `Ordering.index`, `List.indexOf`, day 21's `DirectionKey.index`)
over `ordinal` (unused in the repo) or `position` (a common field name:
`guard.position`). **`count`** (reads as `Color.count`; std's `List.count` takes a
test, and 2025 day 4 has a `Cell.count`) over `size` (more clashes: `Range.size`,
`Party.size`) or `card` (Mathlib's jargon). **`fromIndex`**, like `Char.fromNat`.

A clash rule is needed either way: as with `T.ext`, a module that declares any of
these names for its type keeps its own and gets none of the family (the lemmas
mention all three). 2025 day 4's `Cell` would keep its `Cell.count` and lose the
derived index; nothing else in the repo clashes [checked].

### 5.3 The inverse

`T.fromIndex: Nat → Option T` (OCaml's choice) is `T.%all.get i`, so
`fromIndex t.index = Some t` is also "`Finite.all` has `t` at `t.index`". `Fin
T.count → T` (Mathlib's) makes every caller build a `Fin` with a proof; a clamped
`Nat → T` (day 6's `| _ => Left`) hides mistakes. Recommend `Option`, with the lemma
that it is `Some` below the count; a `Fin` version is a line from those. An
implementation choice, not a question for Matt.

### 5.4 What is generated, for `type Color = | Red | … | Violet`

```text
def Color.index: Color → Nat                  -- the kernel term %tag is; 0 for an enum of one constructor
def Color.count: Nat := 6
def Color.fromIndex (i: Nat): Option Color := Color.%all.get i

theorem Color.indexLt ∀ (c: Color): c.index < Color.count
theorem Color.fromIndexIndex ∀ (c: Color): Color.fromIndex c.index = Some c
theorem Color.indexFromIndex ∀ (i: Nat) (c: Color) (h: Color.fromIndex i = Some c): c.index = i
theorem Color.fromIndexBelow ∀ (i: Nat) (h: i < Color.count): Color.fromIndex i ≠ None
theorem Color.indexInjective ∀ (a b: Color) (h: a.index = b.index): a = b
theorem Color.lessIndex ∀ (a b: Color): a < b ↔ a.index < b.index
theorem Color.allLength: (Finite.all: List Color).length = Color.count
```

Generated without the `cases` tactic or its budget: `fromIndexIndex` by one match on `c` (each branch computes
`get` on a literal list), `indexInjective` from it with no split, `lessIndex`
from `Nat.compare`'s laws since `<` is defined on `%tag` (§3), `allLength` and
`indexLt` by computing per branch through a `%cover`-style motive (as
`derive_finite.rs` does, so the list isn't refined into the statement).
`indexFromIndex` and `fromIndexBelow` need a split on `i` up to the count, generated
as a `Nat` match. Shared steps go in core lemmas proved once, as `Ordering.tagsTrans`
is for `<`.

### 5.5 Day 2, before and after (sketched, not checked)

```text
-- before                                          -- after
def Color.position: Color → Nat                   (nothing: Color.index is derived)
  | Red => 0  … | Violet => 5
def distanceTo (here target: Color): Nat :=        def distanceTo (here target: Color): Nat :=
  (target.position + 5 - here.position) % 6 + 1      (target.index + Color.count - 1 - here.index) % Color.count + 1
```

`distanceAgrees` stays `cases here, target` (36 pairs that compute, right for six
colours), so day 2's proofs don't shrink. The lemmas would allow one argument for
any number of colours: with `Color.fromIndexIndex`, std's `Stream.cycleAtLaps` and
the waypoints being `Color.fromIndex (i % Color.count)`, the search finds `target`
at `(target.index + count - 1 - here.index) % count` [inferred; needs a lemma tying
`Stream.findIndex` to `at`, not checked]. Where they pay today is 2024 day 6: its
four definitions and lemmas become `Direction.indexLt` and
`Direction.indexInjective`, `* 4` becomes `* Direction.count`; and `Aoc.Common`'s
`notMemDirections` can use `indexInjective` instead of its own table.

### 5.6 Always or opt-in

There is no `deriving` syntax: D3609 derives everything, and the only opt-out is
declaring your own. Opt-in would add syntax for one feature; always, with §5.2's
clash rule, fits what is there.

### 5.7 Cost

- **Elaboration** [estimated]: `index`, `count` and `fromIndex` are terms built
  directly, linear in constructors. The lemmas: `fromIndexIndex` walks `k` cells for
  constructor `k`, about n²/2 list steps (5,000 at 100 constructors); the rest are a
  branch per constructor or none. Against the type's own derivation today (61K steps
  at 6 constructors, 2.9M at 100, §3), I expect under 20% more, to be held by a
  step-budget test at 6 and 100 constructors like the one SW-3719 adds for wide
  records.
- **Hashes** [inferred]: new declarations only; every existing declaration keeps
  its term and hash. Hash snapshots listing a module's declarations gain lines for
  each enumeration, std's included (migration cost doesn't count, D2303). Core's
  `Bool` and `Ordering` come before derivation and keep their hand-written forms.

## 6. Recommendation

Derive `T.index`, `T.count`, `T.fromIndex: Nat → Option T` and the seven lemmas of
§5.4 for every enumeration, always, skipped when the module declares one of the
three names; types with fields get nothing new. Then rewrite 2024 day 6, day 2
and `Aoc.Common`'s grid to use them. One Opus lane (it generates kernel terms and
proofs) of about an hour [estimated from the derive lanes' actuals], plus a
Sonnet or DeepSeek follow-up for the three AoC files; the guide's page on data
types and `docs/syntax.md` gain a paragraph.

## 7. Questions for Matt

**D3856. Should every enumeration get `index`, `count` and `fromIndex`, with
lemmas, automatically, like `==` and `Finite`?** [rec: yes]

- *The problem.* A program that needs a colour's number or the number of colours
  writes a table and a constant by hand (three places in `aoc/`), and proofs about
  them need hand-written lemmas, which `cases` can't even prove past 64
  constructors.
- *The change.* The compiler names the constructor number it already uses for
  `==` and `<`, adds the count and the inverse, and proves seven facts about
  them; a module that defines one of the names itself keeps its own.
- *What it should do.* Day 2 loses its table and its 6, day 6 about 19 lines; the
  cost is under a fifth more on each enumeration's declaration [estimated].

**D3857. Call them `index`, `count` and `fromIndex`?** [rec: yes]

- *The problem.* The names are user-visible and other languages differ
  (`fromEnum`, `ctorIdx`, `ordinal`, `card`); `count` and `size` are also
  common user names (2025 day 4 has a `Cell.count` meaning something else).
- *The change.* `Color.index`, `Color.count`, `Color.fromIndex`, matching
  `List.indexOf`, `Ordering.index` and `Char.fromNat`.
- *What it should do.* `(target.index + Color.count - 1 - here.index) % Color.count`
  reads as the puzzle does; one clash in the repo, resolved by the module keeping
  its own name.

**D3858. Enumerations only, not types with fields?** [rec: yes]

- *The problem.* A type like 2024 day 21's `Arrow Direction | Activate` also
  has a finite list of values, and could get a numbering of them.
- *The change.* Leave it out: such a numbering needs every field's type to have
  one, arithmetic lemmas per constructor and a new interface, and its one user
  today wants a table keyed by the value more than a number.
- *What it should do.* Keeps the derivation to one level of constructors and
  cheap; day 21 keeps its hand-written index until a `Finite`-keyed table exists.
