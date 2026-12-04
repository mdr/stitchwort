# Dot notation through a type alias's namespace (SW-5853)

**Status:** D3941 accepted (Matt, 4 December 2026); S1 implemented (SW-5855). Design note,
4 December 2026, paper lane on Opus. Builds on [alias-functions.md](alias-functions.md) (28 Oct 2026), which chose
Lean's rule ("an alias's functions are found where the type mentions the alias") and listed
the Kotlin/Swift rule as option (c1); this note proposes a narrow, type-checked form of (c1)
as a **fallback** after Lean's rule fails.

Labels: **[run]** a probe run with main's release binary (`main` at `054a261dc`);
**[checked]** read in the source; **[inferred]** my reasoning.

## 1. In plain words

The problem. In 2026 day 4, `type Barcode = List Stripe` and `def Barcode.fewestInstructions`.
With `barcodes: List Barcode`, `barcodes.concat.fewestInstructions` fails with
`E-UNKNOWN-FIELD`: `List.concat` returns `List Stripe`, the name `Barcode` is gone, and dot
notation only looks in `List`. Today you write `barcodes.concat |> Barcode.fewestInstructions`,
`Barcode.fewestInstructions barcodes.concat`, or `(barcodes.concat: Barcode).fewestInstructions`.
The same happens after any generic list function: `bc.reverse.fewest`, `(bc ++ bc).fewest`
**[run]**.

The change. When the ordinary lookup finds nothing, look at the aliases the file can see
(its own, and those it imports) whose functions include that name, keep those whose type
**is** the value's type, and call the one that's left. Two or more left is an ambiguity
error listing them.

What it should do. `barcodes.concat.fewestInstructions` works and elaborates to exactly the
term `Barcode.fewestInstructions barcodes.concat` gives, so hashes and proofs are unchanged.
No program that checks today changes meaning, since the new search only runs where today's
answer is an error (§6). On main the number of existing workarounds it would simplify is
about zero (§6); the benefit is for new day code, where domain aliases are the house style.

## 2. Today's mechanics [checked]

- **An alias is a definition.** `type Barcode = List Stripe` and `def Bank: Type := List
  Battery` are both a `Def` whose body is a type and not a case tree. Nothing marks it as an
  alias; "a definition the view can unfold" is the working notion (`dot.rs`, `unfold`).
- **The view** (`find_in_view`, `dot.rs:1051`). From the receiver's type as written
  (`view_start`: an annotation, a variable's declared type, a call's declared result type,
  or a glued call value), it takes the head: a definition is tried as a namespace
  (`Barcode.f`), then unfolded once and the next head tried (`List.f`); a data type is the
  last step. The first namespace with `f` wins; extensions (`visible_extension`) are looked
  up at each head too. Aliases of aliases already work step by step: with `type Label =
  Barcode`, `l.fewest` on `l: Label` finds `Barcode.fewest` **[run]**.
- **Where the alias is lost.** Not in dot notation: the type of `barcodes.concat` is
  `List.concat`'s result type `List a` with `a := Stripe`. Unifying `List (List ?a)` with
  `List Barcode` unfolds `Barcode` to solve `?a`, so `Barcode` never appears in the result.
  For `concat`, `reverse` and `++` no unifier could keep it: the alias was never an
  instance of the result type's pattern. (alias-functions.md's "place 3" is a different
  loss, an unknown solved from an unfolded expected type.)
- **The error already finds the answer.** `unknown_member`'s note (`elsewhere_taking`,
  `unmentioned_alias`) scans the whole scope for some `U.f` whose first explicit parameter's
  type has one of the tried heads, and says "`barcodes.concat` has type `List Stripe` here,
  which doesn't mention `Barcode` … write `|> …Barcode.fewestInstructions …`, or annotate the
  value". It matches **heads only** and takes the alphabetically first: with `Row = List
  Nat` and `Barcode = List Stripe` both having `.score`, `(xs ++ xs).score` on `xs: List Nat`
  is told to use `Barcode.score`, which doesn't fit **[run]** (finding F1).
- **Who else uses the lookup.** `find_quietly` (`target`, `target_place`: the prefix-form
  attempt `prefix_form`, effects' `passed_args`); `section_partial` (method sections `.f`);
  `dot_on_reading` (a test fact's `h.left` retries on what it reads as, **after** an
  `E-UNKNOWN-FIELD`); completion (`receiver_members`, walking `heads`); `note_dot` feeds
  hover and go-to-definition from whatever the lookup found.

## 3. The rule, made precise

At the point where the view has run out (today's `unknown_member`, and the quiet path's
bare error just before it):

1. **Candidates.** Every alias `A` *visible in the file* (§4) with a member `A.f` that is a
   definition taking a value first, where `A`'s unfolding chain reaches one of the heads the
   view tried. This is a cheap filter by name and head, from an index built once per scope
   (member name → alias keys), not a scan of the scope per lookup (SW-4498 showed error-note
   scans are costly on chains of `.read`).
2. **Type match.** Keep `A.f` if the receiver's type unifies with `A.f`'s receiver
   parameter type, with fresh unknowns for `A.f`'s implicit parameters and none in the
   receiver's type; tried under an undo snapshot and always undone. For a closed alias
   (`Barcode`) this is a conversion check; for a generic one (`type Grid (a: Type) = List
   (List a)`, `Grid.cells [a] (g: Grid a)`) it solves `a` **[inferred]**.
3. **Choose.** Own namespace first: if exactly one candidate is declared in the file's own
   namespace, it wins (as an extension in your own namespace beats an imported one,
   `visible_extension`). Otherwise exactly one candidate is called; two or more is
   `E-AMBIGUOUS` listing them, sorted by full name, with the prefix form as the fix; none is
   today's `E-UNKNOWN-FIELD`, with F1 fixed.
4. **Elaborate** as if the receiver's view had reached `A` (owner `TyHead::Def(A)`): the
   existing `call` path puts the receiver at `A.f`'s parameter of type `A` and checks it
   there, which converts. The term is `A.f recv args`, the same as the prefix form.
5. **Unknown receiver types.** If the receiver's type still has an unsolved unknown where
   it matters (`[].numericPart`: `List ?m`), the fallback doesn't guess an element type from
   a method name: the call waits as it does today for an unknown head (postponement K2),
   and if nothing settles it, it's today's error.

## 4. Visibility

Options for "visible":

- **(v1) Every alias loaded.** Rejected: what is loaded depends on the command and on what
  other files were checked (lazy `Global::Pending`/`Unchecked` entries), so the same file
  could check differently from `check A` and `check A B`. Also spills every project alias's
  functions onto every list.
- **(v2) Aliases the file can name by their short name:** its own namespace's, and those its
  imports bring (`import M (Barcode)` or `import M (..)`), and the defaults (std has no
  aliases with functions today **[checked]**: none in `crates/elab/src/std`).
  Recommended. It is decided by the file's text alone, matches what a reader sees at the
  top of the file, and an imported alias must be loaded anyway.
- **(v3) Own namespace only.** Simplest and safest, but a day's Proofs and Tests files,
  which import the day's aliases, wouldn't get it.

Note that the ordinary rule (alias mentioned in the type) needs no import (namespaces.md
§4.8); the fallback is deliberately stricter, since it is a search.

## 5. Determinism and related forms

- **Order.** Candidates come from the file's scope, are filtered by a type test that
  doesn't depend on order, and an ambiguity lists all of them sorted. Declaration and
  import order can't change the result. The one order-like effect is "own namespace wins",
  which is by namespace, not position.
- **Method sections** (`bcs.map .fewest` on `List (List Stripe)`) and **pipes**
  (`… |> .fewest`): both reach `find_in_view` (`section_partial` through `find`, the pipe
  through `infer_dot`), so they get the fallback if it lives there. Sections keep the
  `T.f`-itself form, so `xs.map .fewest` and `xs.map Barcode.fewest` stay the same term.
- **Clause lambdas** (`match | …`, `matches | …`): no lookup of their own; dots inside them
  follow the rule above.
- **Prefix-form attempt and effects.** `target`/`target_place` use `find_quietly` on a type
  read off the syntax (`receiver_type`, often a declared result like `List a`). The quiet
  path must run the same fallback, or `prefix_form` and `effects::passed_args` would
  disagree with the call actually made; where `receiver_type` gives a type with unsolved
  parts, the quiet fallback answers "don't know" (None) and the full path decides.
- **Test facts.** `h.left` on a test fact retries on its reading after `E-UNKNOWN-FIELD`.
  The fallback must not pre-empt that: run the reading first for a test fact, then the alias
  fallback on the reading's type. Otherwise an alias of a reading's type could change which
  `.left` is meant (theoretical; none exist).
- **Completion** after a dot: `receiver_members` should add the fallback's candidates that
  pass the type test, ranked after the view's own namespaces, so the editor offers what
  `x.f` accepts (its doc says it uses "the rule `recv.field` itself is looked up by").
- **Hover and go-to-definition:** free, since `note_dot` records the function found.

## 6. Interactions and silent changes

| Case | Today | With the fallback |
|---|---|---|
| `barcodes.concat.fewest`, `bc.reverse.fewest`, `(bc ++ bc).fewest` | E-UNKNOWN-FIELD **[run]** | `Barcode.fewest …` |
| `bc |> .fewest`, `bcs.sumBy .fewest`, `l.fewest` with `Label = Barcode` | works **[run]** | unchanged (found by the view first) |
| `l.reverse.tag`, `Label.tag` on `Label = Barcode` | E-UNKNOWN-FIELD **[run]** | `Label.tag` (`Barcode` has no `tag`) |
| both `Barcode.f` and `Label.f` exist, receiver `List Stripe` | error | E-AMBIGUOUS (both match) |
| `rows.cells` on `rows: List (List Nat)`, `type Grid (a: Type) = List (List a)` | E-UNKNOWN-FIELD **[run]** | `Grid.cells` with `a := Nat` |
| `xs.reverse.width`, `type Line (a: Type) = List a` | E-UNKNOWN-FIELD **[run]** | `Line.width` on **every** list in a file that sees `Line` |
| `Line.width` and `Barcode.width`, receiver `List Stripe` | error | E-AMBIGUOUS: the general alias matches too |
| `(xs ++ xs).score`, `xs: List Nat`, `Row.score` and `Barcode.score` | note wrongly names `Barcode.score` **[run]** | `Row.score` (only `Row` matches) |
| `[].numericPart`, `Code = List NumericKey` | E-UNKNOWN-FIELD | waits; if unsettled, today's error |
| `new`-style types / one-field records / data types | their own namespace | unchanged: not aliases, never candidates |
| opaque type definitions, types defined by matching | not unfolded | never candidates (they don't unfold to the receiver's type) |

- **Silent changes to programs that check today:** none in the language **[inferred]**: the
  fallback only replaces an `E-UNKNOWN-FIELD`. Two indirect paths need care, both above:
  the test-fact retry, and section/prefix attempts that fall back on failure (both reach the
  same lookup, so they agree).
- **New fragility (the real cost).** A call that relies on the fallback can break at a
  distance: adding `Row.score` to an imported module, or importing a module with a generic
  alias that has `score`, turns a working `xs.score` into `E-AMBIGUOUS`. Calls found by the
  ordinary rule are never affected. "Own namespace wins" limits this to imports.
- **Generic aliases spill.** `type Line (a: Type) = List a` with `Line.width` gives every
  list `.width` in every file that imports `Line`. This is exactly alias-functions.md's
  complaint about Kotlin and Swift. Options: accept it (v2 confines it to importers); or
  exclude aliases that unfold to a bare type constructor applied to their own parameters
  (`Line a = List a`, a pure renaming). I'd accept it in stage 1 and revisit if it bites.
- **Workarounds on main to simplify:** about **0**. 18 aliases in aoc/ by a rough grep (none in games/ or
  std); about 8 have namespaced functions (`Code`, `Costs`, `Program`, `Polymer`, `FreeSpace`,
  `Bank`, `Links`, `Cell`). No `(e: Alias).f` annotation anywhere; the prefix calls
  (`Bank.best [0, 0, 5, 0] 2`, `FreeSpace.of …`, `Costs.yours`, `Cell.widen wall`) are
  constructors, literals (`List Nat`, not `Bank`, so the fallback wouldn't apply anyway),
  calls on values already typed with the alias, or proof statements in prefix style. 2026
  day 4 (the AoC session's branch, not on main) is the motivating case.

## 7. Alternatives

- **(A) The fallback (§3).** Recommended.
- **(B) Keep the alias in inferred types.** Can't reach this case: `List.concat`'s result
  `List a` never contained `Barcode`; keeping it would mean the checker guessing that a
  result of a generic function "is still a Barcode", which isn't true in general (`take 1`
  of a `Barcode` is a `List Stripe` as much as a `Barcode`). alias-functions.md's place 3 is
  a separate, still-open question.
- **(C) Better error only.** Fix F1 (type-check the suggested function), show the short name
  (`Barcode.fewest`, not `Probe.Main.Barcode.fewest`, finding F2), and attach a quick fix
  that rewrites to `|> Barcode.fewest` or the annotation. Cheap and worth doing whichever
  way D3941 goes; on its own, the day code still reads `barcodes.concat |>
  Barcode.fewestInstructions`.
- **(D) A lint** suggesting the annotation where the fallback *would* apply: only useful if
  the answer to D3941 is no; it's (C) with a warning level.
- **(E) Wrapper types** (one-field record): a namespace that always works, at the cost of
  wrapping in every lemma (alias-functions.md §5). Not for domain nouns in day code.

## 8. Recommendation and stages

Adopt (A) with visibility (v2), own namespace first, type-matched candidates, ambiguity as
an error, generic aliases included; plus (C)'s note fixes regardless.

| Stage | What | Model | Estimate (agent time) |
|---|---|---|---|
| S0 | F1 and F2: the note type-checks its suggestion and shows the short name; a reject example with `Row`/`Barcode` | Sonnet | 15 min |
| S1 | The fallback in `find_in_view` (and its quiet path), the member-name index over visible aliases, own-namespace preference, `E-AMBIGUOUS` wording, waiting on unknowns, test-fact order; accept and reject examples for each row of §6's table; namespaces.md §4.8, `docs/syntax.md` (the dot paragraph's "a nickname's functions are found only where the value's type mentions the nickname") and the guide. No syntax, so `tools/fmt` is untouched | Opus (dot lookup is elaborator core, D2506) | 40 min |
| S2 | Completion offers the fallback's members (ranked after the view's); hover/go-to-definition test on a fallback call | Sonnet | 20 min |
| S3 | 2026 day 4: `barcodes.concat.fewestInstructions` (the AoC session's own file; it adopts on its branch) | the AoC session | 5 min |

S1 needs no hash re-recording: no term changes for programs that check today.

**D3941: when `x.f` finds nothing in the namespaces of `x`'s type, should dot notation fall
back to the functions of the type aliases the file can see (its own namespace's and those it
imports), calling the one whose alias is `x`'s type, preferring the file's own namespace,
and reporting an ambiguity when several fit?** [rec: yes, generic aliases included; F1/F2
note fixes go ahead either way]

What Matt is choosing: day code reads `barcodes.concat.fewestInstructions` instead of
`barcodes.concat |> Barcode.fewestInstructions`, at the price of a rule that is a search
(a function on `Line a = List a` reaches every list in importing files) and a new way for an
import to make a working call ambiguous. It reverses part of alias-functions.md's stance
(Lean's rule only), so it's a user-visible language decision.

## Findings

- **F1** (bug, small): the `E-UNKNOWN-FIELD` note's alias suggestion matches heads only and
  takes the alphabetically first: on `List Nat` it suggests `Barcode.score` (a `List
  Stripe`) over `Row.score` **[run]**. `elsewhere_taking`, `dot.rs:1706`.
- **F2** (wording): the note names the function in full, `Probe.Main.Barcode.fewest`, in its
  own namespace where `Barcode.fewest` is what you'd write **[run]**.
- **F3** (wording): the note's pipe suggestion ends with ` …` (`|> Barcode.fewest …`) even when
  the function takes no further arguments.
- **F4** (docs): `docs/syntax.md` crib could say a type's parameters need types, `type Grid
  (a: Type) = …`; `type Grid a = …` is `E-PARSE` (the error says so clearly, so low value).

## Working friction

- The brief's example file `aoc/src/Aoc/Year2026/Day04/Day04.sw` isn't on main (it's on the
  AoC session's branch), so I reproduced it in a probe project instead. Cost about a minute;
  a line in the brief saying where the file lives would have saved it.
- Otherwise none: the brief's pointers (dot.rs, probes with the release binary) were enough,
  and `docs/proposals/alias-functions.md` held the prior decision, which the brief didn't
  mention; worth naming prior notes in a brief that revisits a decided rule.
