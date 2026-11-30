# VS Code colours: one colour per kind (SW-5293)

Status: proposal, for Matt's decisions (end of note). Paper lane, 30 Nov 2026.

Matt (30 Nov 2026), on a screenshot of `aoc/src/Aoc/Year2018/Day04/Day04.sw`:
"I find the sort of pinky purplish color a bit confusing. It's used for
keywords, but also sometimes for methods or functions and sometimes not.
It's not really clear what the rule is."

## Summary

- **The problem.** Two different near-pink colours are on screen, and
  neither one means "keyword" only. Keywords are pink (`#C586C0`).
  Functions defined in your own project are lavender (`#D2A8FF`). Functions
  from std are yellow (`#DCDCAA`). So the hidden rule is "pink-ish means a
  keyword *or* a function from this project; yellow means a function from
  std". On top of that, a bug paints every function *declaration* as a
  plain variable.
- **The cause.** Almost all of it comes from the theme, not from
  Stitchwort's classification. VS Code 1.147's default dark theme, *Dark
  2026*, is a GitHub-style palette laid over Dark+. It sets its own colour
  for functions (lavender) and keywords (coral), but Dark+ rules underneath
  win for keywords (`keyword.control`, pink) and std functions
  (`support.function`, yellow). The language server sends `function` for
  every function and adds the standard `defaultLibrary` modifier for std
  ones. The theme turns that modifier into a different colour family.
- **The change (recommended, option A).** Keep to standard token types,
  and change three things. Keywords use the `keyword.other` scope instead
  of `keyword.control`, so no default theme paints them pink. All functions
  get one colour wherever they're defined (a two-line mapping in
  `package.json`; the modifier stays on the wire for themes that want it).
  And fix the classification bugs: declarations come out as `variable`, and
  `Map.counts` is one token.
- **What it should do.** One rule a user can learn, the same in every
  default dark theme: keywords have a colour no name ever has, functions
  have one colour, and types and abilities are teal. In Dark 2026 that means
  keywords coral, functions lavender, types teal, constructors blue, and
  locals and fields plain. Nothing is pink any more. (Estimated from the
  theme sources; Matt can confirm on screen with *Developer: Inspect Editor
  Tokens and Scopes*.)

## 1. What colours what today

### The extension's side

- `editors/vscode/package.json` declares two custom token types:
  `theorem` (superType `function`) and `ability` (superType `interface`).
  Its `semanticTokenScopes` maps `keyword` → `keyword.control.stitchwort`,
  `theorem` → `entity.name.function.theorem.stitchwort` and `ability` →
  `entity.name.type.interface.stitchwort`. There are no
  `configurationDefaults` for colours (only format on save).
- The TextMate grammar (`syntaxes/stitchwort.tmLanguage.json`) gives every
  keyword the same scope, `keyword.control.stitchwort`. That covers `def`,
  `let`, `type`, `theorem`, `import` and the tactic words (`rewrite`,
  `cases`, `calc`, `byFacts`, …), as well as `if`, `match`, `for`, `in`, and
  the hole `?` (`keyword.control.hole`). The `definition` rule colours the
  name after `def`/`theorem` as `entity.name.function`. For `def
  Nap.minutes` it captures `Nap`, not `minutes`. Semantic tokens override
  that when they're on.
- The server's legend (`crates/driver/src/marks.rs`, `TOKEN_TYPES`) is
  `type, interface, enumMember, property, function, variable, theorem,
  ability, keyword`, with modifiers `declaration, defaultLibrary`.
  `token_type` maps what a name resolved to:

  | resolved kind | token type |
  |---|---|
  | `type`, `data`, `record` | `type` |
  | `ctor` | `enumMember` |
  | `field` | `property` |
  | `def` with a function signature, `op` | `function` |
  | `def` without one, `instance`, `local` | `variable` |
  | `theorem` / `ability` / `interface` | `theorem` / `ability` / `interface` |
  | `for`, a generator's `some`, `in` in a comprehension | `keyword` |

  A name whose target is in the library gets `defaultLibrary`. Declarations
  get `declaration`. Nothing distinguishes parameters, methods or
  namespaces.

### What the server sends for the day 4 snippet

I copied `Day04.sw` to a scratch project and drove the main checkout's
release binary through `stitchwort lsp` (initialize, didOpen,
`semanticTokens/full`, decoded with the legend). It reported no
diagnostics. Lines 125 to 141:

| identifier | token type | modifiers |
|---|---|---|
| `solvePart1`, `mostAsleepMinute`, `solvePart2` (declarations) | **`variable`** | declaration |
| `naps` (parameter) | `variable` | declaration |
| `List`, `Option`, `Nat`, `NonEmptyList` | `type` | defaultLibrary |
| `Nap` | `type` | |
| `Abort.toOption` (one token, both parts) | `function` | defaultLibrary |
| `.groupBy`, `.maxBy`, `.sumBy`, `.orAbort`, `.flatMap`, `.maxKeyBy`, `.map` | `function` | defaultLibrary |
| `Map.counts` (one token) | `function` | defaultLibrary |
| `.guard` (record field) | `property` | |
| `.length` (`Nap.length`, this file) | `function` | |
| `mostAsleepMinute` (call in solvePart1) | `function` | |
| `.minutes`, `nap.minutes` (`Nap.minutes`, this file) | `function` | |
| `guard`, `guardNaps`, `minute`, `count`, `nap` | `variable` | (declaration at binders) |
| `for`, `in` (comprehension) | `keyword` | |

So the names Matt saw as pink are exactly the `function` tokens *without*
`defaultLibrary`, and the yellow ones are the `function` tokens *with* it.
None of the guesses in the brief holds. The token isn't `macro` or
`keyword`, there's no `recursive` or `local` modifier, and computed fields
are ordinary functions here. Being declared in the same file is the
deciding fact, but only through the missing `defaultLibrary` modifier.

One mismatch with the screenshot notes: `.length` in `sumBy .length` is
`Nap.length` from this file, so by this analysis it should be lavender like
`.minutes`, not yellow. Worth a glance at the screenshot.

### Bug: every function declaration is a `variable`

`semantic_marks` decides whether an outline item is a function with
`item.ty.contains("->")`. But the outline prints types with `→` (`List Nap
→ Option Nat`, checked through `textDocument/documentSymbol`), so every
`def` declaration gets `variable`. Uses are classified from the reference's
signature and come out right. In Dark 2026 the declared name is plain
grey, in Dark+ light blue. It never has the function colour that its uses
have. The test `semantic_tokens_colour_names_by_what_they_resolve_to`
(`crates/lsp/tests/it/features.rs`) asserts `has("pick", "function")`,
which the *use* of `pick` in the theorem satisfies, so the test passes
despite the bug. The playground (`web/index.html`, `.sem-function`) has the
same bug.

### How VS Code turns token types into colours

VS Code's registry maps each standard type to TextMate scopes to probe in
the theme ([tokenClassificationRegistry.ts, lines 545–597][tcr]):
`function` → `entity.name.function` (then `support.function`),
`function.defaultLibrary` → `support.function`, `keyword` →
`keyword.control`, `variable` → `variable.other.readwrite`, `parameter` →
`variable.parameter`, `property` → `variable.other.property`, `enumMember`
→ `variable.other.enummember`, `type` → `entity.name.type`, `namespace` →
`entity.name.namespace`, `method` → `entity.name.function.member`.

Selectors are scored as follows ([same file, 397–420][tcr]): +10 for a
matching language, 100 minus the depth for the type, and +100 for each
modifier. So the generic default `function.defaultLibrary` (200) beats the
extension's own `function:stitchwort` mapping (110). The theme's own
`semanticTokenColors` rules beat all scope defaults
([colorThemeData.ts `getTokenStyle`][ctd]). An included theme's TextMate
rules load first, and a later rule of equal specificity wins (`score >=`,
[colorThemeData.ts `resolveScopes` and `_loadColorTheme`][ctd]).

VS Code 1.147 is installed here (`/Applications/Visual Studio
Code.app`), and its default dark theme is *Dark 2026*
([workbenchThemeService.ts at 1.147.0][wts], `COLOR_THEME_DARK = 'Dark
2026'`). `2026-dark.json` includes `dark_modern.json`, which includes
`dark_plus.json`, which includes `dark_vs.json`. Resolving each probe
scope against those files ([themes at 1.147.0][themes]; I emulated the
matcher, so treat the hex values as estimates):

| token | Dark+ | Dark Modern | **Dark 2026** (1.147, 1.148) | Light+ | Light 2026 |
|---|---|---|---|---|---|
| `keyword` (→ `keyword.control`) | **#C586C0 pink** | **#C586C0 pink** | **#C586C0 pink** (Dark+ rule) | #AF00DB purple | #AF00DB purple |
| `function` (own) | #DCDCAA yellow | #DCDCAA yellow | **#D2A8FF lavender** | #795E26 | #8250DF purple |
| `function.defaultLibrary` (std) | #DCDCAA yellow | #DCDCAA yellow | **#DCDCAA yellow** (Dark+ rule) | #795E26 | #795E26 |
| `method` | #DCDCAA | #DCDCAA | #D2A8FF | #795E26 | #8250DF |
| `theorem` (ours → `entity.name.function.theorem`) | #DCDCAA | #DCDCAA | #D2A8FF | #795E26 | #8250DF |
| `variable` | #9CDCFE | #9CDCFE | #C9D1D9 plain | #001080 | #1F2328 |
| `parameter` | #9CDCFE | #9CDCFE | #FFA657 orange | #001080 | #953800 |
| `property` | #9CDCFE | #9CDCFE | #C9D1D9 plain | #001080 | #1F2328 |
| `enumMember` | #4FC1FF | #4FC1FF | #79C0FF blue | #0070C1 | #0550AE |
| `type`, `interface`, `namespace`, `ability` | #4EC9B0 teal | #4EC9B0 | #4EC9B0 teal | #267F99 | #267F99 |
| scope `keyword.other` / `storage.type` | #569CD6 blue | #569CD6 | #FF7B72 coral | #0000FF | #CF222E red |

The screenshot as described (pink keywords and own functions, yellow std
functions, teal types, plain fields) matches the Dark 2026 column exactly
and doesn't match Dark+ or Dark Modern. In those two, own and std
functions are both yellow. So Matt is almost certainly on Dark 2026, the
default, and the "pinky purples" are two colours: `#C586C0` (keywords,
inherited from Dark+) and `#D2A8FF` (Dark 2026's function colour). The
light 2026 theme has the same pair (`#AF00DB` keywords, `#8250DF`
functions).

Upstream is moving. On VS Code `main`, commit 1567e37 ("Use blue keywords
in 2026 themes", 25 Nov 2026, [#350348][blue]) gives `keyword` and
`keyword.control` `#569CD6` in Dark 2026. It is not in 1.148.0 (released 25
Nov; I checked the file at that tag), so it would arrive in 1.149 at the
earliest. It would remove the keyword half of the clash in Dark 2026. It
doesn't touch the lavender/yellow split between own and std functions, and
it leaves Dark+/Dark Modern keywords pink. (A side note: on `main`, Light
2026 gives keywords and constructors the same `#0550AE`.)

Custom types: `theorem` falls back to the function colours, lavender in
Dark 2026, and a std theorem picks up `function.defaultLibrary` (score 199
against `theorem:stitchwort`'s 110), so it's yellow. That makes it part of
the same split. `ability` is teal, like types. Neither falls back to the
keyword pink.

## 2. Survey: how other language extensions do it

| | keywords | functions vs methods vs fields | declarations vs uses | library vs own | custom types |
|---|---|---|---|---|---|
| **rust-analyzer** | Two classes. The `keyword` token maps to `keyword.other.rust` (blue in Dark+), and `keyword.controlFlow` maps to `keyword.control.rust` (pink). [package.json][ra-pkg] | `function` and `method` both map to `entity.name.function.rust`. Fields are `property`, parameters `parameter`, modules `namespace`, enum variants `enumMember`. [to_proto.rs][ra-proto] | `declaration` modifier (from its `Definition`), and no styling for it in default themes | Sends `defaultLibrary` for std/core/alloc and a custom `library` for other crates, so its own functions and std functions are subject to Dark 2026's split as well. [highlight.rs][ra-hl] | Many (`builtinType`, `typeAlias`, `selfKeyword`, …), each with a standard superType, so they fall back sensibly |
| **Lean 4** (server + vscode-lean4) | Every keyword atom, tactics included, is one `keyword` token (pink in Dark+). `sorry`, `admit` and `stop` get a custom `leanSorryLike`. [SemanticHighlighting.lean][lean-sh] | Local variables are `variable`, field projections `property`, and a recursive definition's binder `function`. Global constants get no semantic token and are left to the grammar. | no | no | Markup types for doc comments only. `configurationDefaults` sets *bold/italic* through `editor.semanticTokenColorCustomizations` rules, with no colours. [package.json][lean-pkg] |
| **Haskell HLS** (semantic tokens plugin) | Not sent (the grammar colours them) | `function` vs `variable` by type: a function-typed binding is `function`. Class methods are `method`, record fields `property`, data constructors `enumMember`, modules `namespace`, type variables `typeParameter`, pattern synonyms `macro`. Configurable per kind. [Mappings.hs][hls-map], [Types.hs][hls-types] | no | no | none: every kind maps to a standard type |
| **Koka** | Grammar only (its language server has no semantic tokens handler; I checked the file tree of `src/Main/langserver`). It splits keywords: `keyword.declaration` for `fun`, `val`, `struct` (blue in Dark+) and `keyword.control` for control (pink). [koka.json][koka] | The declared name is `entity.name.function` | via grammar | n/a | n/a |
| **Gleam** (vscode-gleam) | Grammar only. Every keyword, including `fn`, `let` and `type`, is `keyword.control.gleam`, so all pink in Dark+, as Stitchwort does now. [gleam.tmLanguage.json][gleam] | `entity.name.function` | via grammar | n/a | n/a |

What I take from it:

- Nobody uses custom *colours*. rust-analyzer and Koka shape colour by
  choosing which standard TextMate scope a token maps to. That's the lever
  Stitchwort has too.
- Splitting keywords between `keyword.other` or a declaration scope (blue)
  and `keyword.control` (pink) is the Dark+ convention that Rust, Koka and
  TypeScript's grammar follow. Lean and Gleam use one keyword colour for
  everything.
- Methods are coloured like functions everywhere (rust-analyzer maps both
  to the same scope; every default theme agrees). Fields are their own,
  quieter colour.
- Font style, not colour, is the accepted way for an extension to add
  emphasis on top of any theme. vscode-lean4 ships bold/italic rules in
  `configurationDefaults`.
- Stitchwort's playground already follows "one colour per kind": keywords
  green; types and abilities teal; functions and theorems one colour,
  whatever library they come from; theorems italic; declarations bold
  (`web/index.html`, `.sem-*`). The guide says VS Code does the same
  (`docs/guide/01-getting-started.md`: "with declarations in bold (VS Code:
  semantic highlighting …)"). VS Code doesn't: no default theme styles
  `declaration`.

## 3. Proposal

The goal is a rule a user can learn in one sentence, holding in whichever
default theme they use: **keywords have a colour no name ever has; each
kind of name has one colour wherever it was defined.** The extension does
this only by choosing standard token types and the scopes they map to,
never by naming colours. A user's theme still decides what "the keyword
colour" and "the function colour" are.

### Option A: one colour per kind (recommended)

1. **Keywords off `keyword.control`.** In the grammar, every word
   keyword's scope becomes `keyword.other.stitchwort`. In `package.json`,
   `semanticTokenScopes` maps `keyword` to `keyword.other.stitchwort` (the
   comprehension `for`, `in` and `some`). Result: blue in Dark+, Dark
   Modern and Light+; coral `#FF7B72` in Dark 2026 as released, and blue
   once VS Code ships commit 1567e37. No default theme gives `keyword.other` to
   anything Stitchwort colours as a name. The hole `?` moves with them
   (`keyword.other.hole.stitchwort`). That's the orchestrator's call.
2. **One function colour.** Add to `semanticTokenScopes`:
   `"function.defaultLibrary": ["entity.name.function.stitchwort"]` and
   `"theorem.defaultLibrary": ["entity.name.function.theorem.stitchwort"]`.
   With the language suffix these score 210, above the generic 200, so std
   functions take the theme's function colour, as own functions do. The
   server keeps sending `defaultLibrary`. A theme that styles it on purpose
   in its `semanticTokenColors` still wins, and so do the user's
   `editor.semanticTokenColorCustomizations`.
3. **Fix the classification.**
   - Declarations: in `semantic_marks` (`crates/driver/src/marks.rs`),
     recognise a function-typed outline item by `→` as well as `->`. Better
     still, use a flag from the outline instead of parsing printed text.
     Then `def f (x: A): B` is `function` + `declaration`, like its uses.
     This bug fix stands regardless of the scheme chosen.
   - Qualified names: split `Map.counts`, `Abort.toOption`, `IO.print`
     and `Parse.char` at the last `.`. The prefix becomes `namespace` (a new
     legend entry, teal in all default themes, like the types it usually
     names) and the last part is coloured by what it resolves to.
   - Grammar: the `definition` rule captures the last segment of a dotted
     name (`minutes` in `def Nap.minutes`), with the type part as
     `entity.name.type`, for the moments before semantic tokens arrive.
4. **Tests.** `features.rs`: assert the *declaration* `pick` is `function`
   with `declaration`, a std call is `function` with `defaultLibrary`, and
   `Map.counts` comes out as `namespace` then `function`.
   `editors/vscode/test/grammar.test.js` looks for
   `keyword.control.stitchwort` and moves to the new scope. The playground
   needs no change beyond picking up the declaration fix.

The rule for a user: **"Keywords are their own colour (coral in Dark 2026,
blue in Dark+). Functions and theorems are one colour, yours and std's
alike. Types, abilities and namespaces are teal; constructors blue; locals
and fields plain."**

Cost: small. Two JSON files, one function in `marks.rs`, one grammar test
and one LSP test. One Sonnet lane.

### Option B: control flow stands out (the Rust/Koka/TypeScript convention)

Everything in A, except that keywords split in two. **Control-flow**
keywords (`if`, `then`, `else`, `match`, `matches`, `with`, `handle`,
`return`, `for`, `in`, a generator's or `match`'s `some`) stay on
`keyword.control`. **Everything else** goes to `keyword.other`: `def`,
`let`, `type`, `theorem`, `test`, `import`, `include`, `namespace`,
`export`, `interface`, `instance`, `ability`, `where`, `opaque`,
`unfolding`, `decreasing`, `exists`, `forall`, and the proof words
(`calc`, `rewrite`, `cases`, `byFacts`, `byWalking`, `arithmetic`,
`algebra`). The server's `keyword` token for the comprehension words
stays on `keyword.control`.

Rule: "pink is control flow; blue is the rest of the language". It reads
well in Dark+/Dark Modern. **But in Dark 2026 as released, the control
keywords stay `#C586C0` next to lavender `#D2A8FF` functions**: the clash
Matt reported, on fewer words. It only goes away when VS Code ships blue
keywords, and then both kinds of keyword are blue and the split is
invisible. Extra cost over A: a two-way keyword list in the grammar, kept
in step with `keyword_table!` in `crates/syntax/src/lexer.rs`. The
existing keyword-list test (`crates/syntax/tests/it/keywords.rs`) would
need the category.

### Option C: A plus emphasis by font style (most distinctive)

Everything in A, plus:

- **Declarations bold, theorems italic.** Through `configurationDefaults`:
  `"editor.semanticTokenColorCustomizations": {"rules":
  {"*.declaration:stitchwort": {"bold": true}, "theorem:stitchwort":
  {"italic": true}}}`. This is the vscode-lean4 pattern: font style only,
  no colours, scoped to Stitchwort. It makes VS Code match the playground
  and what the guide already claims. The user can turn it off in settings.
- **Parameters** as `parameter` (needs the elaborator's references to
  tell a parameter binder from a `let`). Dark 2026 makes them orange
  `#FFA657`, close to its coral keywords until blue keywords ship. In
  Dark+ they look like variables.
- **Methods**: a name reached by `.` (`naps.groupBy`, `.orAbort`) as
  `method`. In every default theme that's the function colour, so no
  visible change. It's information for themes and users who want to style
  it.
- **Function-valued locals** (`let twoDigits := number => …`) as
  `function`, as HLS does.

Rule: A's rule, plus "bold is where a name is defined; italic is a
theorem". Cost: A plus a `configurationDefaults` block, and an elaborator
change for parameters (the only part beyond small).

### Before and after: the day 4 snippet

Colours for Dark 2026 as installed (1.147). Dark Modern in brackets where
it differs.

| identifier | now: token → colour | A | B | C |
|---|---|---|---|---|
| `def`, `let` | grammar `keyword.control` → **pink** #C586C0 | coral #FF7B72 (blue) | coral (blue) | as A |
| `for`, `in` (comprehension) | `keyword` → **pink** | coral (blue) | **pink** (pink) | as A |
| `solvePart1`, `mostAsleepMinute`, `solvePart2` declared | `variable`+decl → plain (light blue) | `function`+decl → lavender (yellow) | as A | lavender, **bold** |
| `naps` parameter | `variable` → plain (light blue) | same | same | `parameter` → orange (light blue) |
| `List`, `Nap`, `Option`, `Nat`, `NonEmptyList` | `type` → teal | same | same | same |
| `Abort.toOption` | one `function`+lib token → yellow | `Abort` namespace teal, `toOption` lavender (yellow) | as A | as A |
| `.groupBy`, `.maxBy`, `.sumBy`, `.orAbort`, `.flatMap`, `.maxKeyBy`, `.map` | `function`+lib → **yellow** | lavender (yellow) | as A | `method` → lavender (yellow) |
| `Map.counts` | one token → yellow | `Map` teal, `counts` lavender (yellow) | as A | as A |
| `.guard`, `nap.guard` (field) | `property` → plain (light blue) | same | same | same |
| `.length`, `.minutes`, `nap.minutes` (this file) | `function` → **lavender** (yellow) | lavender (yellow) | as A | `method` → lavender (yellow) |
| `mostAsleepMinute` call | `function` → **lavender** (yellow) | same | same | same |
| `guard`, `guardNaps`, `minute`, `count`, `nap` | `variable` → plain (light blue) | same | same | same |

Under A, in Dark 2026 nothing is pink. The only near-purple is lavender,
and it means a function. In Dark Modern, keywords turn blue, and std and
own functions are both yellow, as they are today.

## 4. Decisions for Matt

These are user-visible, so they're Matt's.

- **D-a: Which scheme?** A (keywords their own non-pink colour; one colour
  per kind of name), B (control flow pink, other keywords blue) or C (A
  plus bold declarations, italic theorems, parameters and methods).
  **Recommendation: A now,** with C's two font styles (bold declarations,
  italic theorems) added if Matt likes the playground's look. It fixes the
  clash in the theme Matt uses today. B keeps it there until VS Code ships
  blue keywords.
- **D-b: Should std functions look the same as your own?** That is, map
  `function.defaultLibrary` back to the function colour, overriding the
  default theme's yellow-for-library split. **Recommendation: yes.** It's
  the split Matt found confusing. The playground already does it. The
  modifier stays on the wire for any theme that styles it deliberately.
- **D-c: Should the extension ever set colours itself?** For example
  theme-specific `editor.tokenColorCustomizations` for `[Dark 2026]`.
  **Recommendation: no.** Choose scopes and font styles only, so every
  theme, and every user's override, keeps working. That's also what
  rust-analyzer, vscode-lean4 and HLS do.

Not Matt's, and standing whichever scheme he picks: the declaration bug
(below). The orchestrator can schedule it now.

## As built (SW-5299, 30 Nov 2026)

Matt chose option A (D3824: "one colour per kind"), with std functions
looking like own ones and the extension never setting colours. Built: the
grammar's keyword scopes and the semantic `keyword` are `keyword.other`
(`keyword.other.hole` for `?`); `semanticTokenScopes` maps
`function.defaultLibrary` and `theorem.defaultLibrary` to the own-function
scopes, and the new `namespace` token type to `entity.name.namespace`; the
server splits `Map.counts` into `namespace` and the name (SW-5296); a
declaration is a `function` when its type has a Pi (SW-5295, from the
symbol's signature, not a printed arrow); the grammar's `definition` rule
captures the last segment of `def Nap.minutes` as the function and the rest
as a type (SW-5297). `.groupBy`-style method names keep their leading `.` in
the token, and lowercase-qualified names such as `nap.minutes` stay one
token (only a capitalised qualifier is a namespace). The resulting colours,
resolved against the theme JSON in VS Code 1.147 by a scope matcher (which
reproduced the colours Matt saw before the change):

| kind | Dark 2026 | Dark Modern | Dark+ | Light Modern | Light 2026 |
|---|---|---|---|---|---|
| keyword | #FF7B72 coral | #569CD6 blue | #569CD6 blue | #0000FF blue | #CF222E red |
| function, own | #D2A8FF | #DCDCAA | #DCDCAA | #795E26 | #8250DF |
| function, std | #D2A8FF | #DCDCAA | #DCDCAA | #795E26 | #8250DF |
| method (not emitted) | #D2A8FF | #DCDCAA | #DCDCAA | #795E26 | #8250DF |
| field | #C9D1D9 | #9CDCFE | #9CDCFE | #001080 | #1F2328 |
| type, ability, namespace | #4EC9B0 | #4EC9B0 | #4EC9B0 | #267F99 | #267F99 |
| constructor | #79C0FF | #4FC1FF | #4FC1FF | #0070C1 | #0550AE |
| variable | #C9D1D9 | #9CDCFE | #9CDCFE | #001080 | #1F2328 |
| parameter (not emitted) | #FFA657 | #9CDCFE | #9CDCFE | #001080 | #953800 |

### Keywords: a muted blue (SW-5308, D3826)

Matt, 30 Nov 2026: coral keywords read as errors ("anything reddish ... is
the colour of errors"); "let's try a muted blue" (D3826). Every keyword
scope in the grammar, and the semantic `keyword` token (through
`semanticTokenScopes`), is now `storage.modifier.stitchwort`. The `?` hole
is its child, `storage.modifier.hole.stitchwort`: the same colour by default,
and a theme or user can colour it apart. No colours are set by the
extension. Resolved with a scope matcher over the installed 1.147 theme
files (JSONC, `include` chains, most specific selector wins, as in
SW-5299); it reproduces the old column for `keyword.other`:

| kind | Dark 2026 | Dark Modern | Dark+ | Light Modern | Light 2026 | Light+ |
|---|---|---|---|---|---|---|
| keyword, hole | #569CD6 | #569CD6 | #569CD6 | #0000FF | #0000FF | #0000FF |
| (before) keyword | #FF7B72 | #569CD6 | #569CD6 | #0000FF | #CF222E | #0000FF |
| function | #D2A8FF | #DCDCAA | #DCDCAA | #795E26 | #8250DF | #795E26 |
| type, namespace | #4EC9B0 | #4EC9B0 | #4EC9B0 | #267F99 | #267F99 | #267F99 |
| constructor | #79C0FF | #4FC1FF | #4FC1FF | #0070C1 | #0550AE | #0070C1 |
| field, variable | #C9D1D9 | #9CDCFE | #9CDCFE | #001080 | #1F2328 | #001080 |

Nothing is red or pink in any of the six. Distances from the keyword colour
(CIE76 delta E, about 10 is easy to tell apart in text): constructors 13 in
Dark 2026 and 15 in Dark Modern and Dark+, so in the dark themes keywords
and constructors are two blues of one hue, the constructor lighter and
brighter, which is the weakest pair; types 54, functions 39 to 66 and
variables 27 to 38 are clear. In the light themes every pair is over 50
(constructors 81 to 96). Light 2026 and Light Modern/Light+ keywords are
pure #0000FF, which is not subtle, but it is the theme's own modifier
colour; Light 2026 has no muted blue for it (its keyword was red).

**The lavender `let` (not reproduced).** In Matt's screenshot `let` looked
function-coloured while `def`, `import` and `namespace` were coral. Checked:
the grammar's keyword list matches the lexer's `keyword_table!` word for word;
the real `vscode-textmate` engine (taken from VS Code 1.147's own
`node_modules.asar`) scopes `let` as a keyword in every `.sw` file of std,
`aoc/`, `games/` and `tools/` (none got another scope); and driving
`stitchwort lsp` over about 40 files (blocks with every `let` form, AoC
proofs, `tools/fmt`, examples) the server never emits a semantic token on
`let` (or any keyword but a comprehension's `for`, `some`, `in`). So no
cause was found in the grammar or the server; a stale token set (VS Code
applies the last tokens it got until the server's refresh arrives) or an
older installed server is the likely source. Two tests guard it: every
lexer keyword is a grammar keyword
(`editors/vscode/test/grammar.test.js`), and no semantic token lands on a
block's keywords (`semantic_tokens_leave_a_blocks_keywords_to_the_grammar`
in `crates/lsp/tests/it/features.rs`). Neither failed before; there was no
fix to make.

## Findings worth filing

1. **Function declarations are coloured as variables**
   (`crates/driver/src/marks.rs`, `semantic_marks`: `contains("->")`
   against outline types printed with `→`). Affects VS Code and the
   playground. The existing test misses it because it only checks a use.
   Small, Sonnet or DeepSeek, with a test on the declaration.
2. **The guide says VS Code shows declarations in bold**
   (`docs/guide/01-getting-started.md`, the editor feature list). It
   doesn't (only the playground does). Fix the guide, or add the
   `configurationDefaults` of option C.
3. **Qualified names are one token** (`Map.counts`, `IO.print`): the
   namespace part takes the function's colour.
4. **Grammar `definition` rule** captures `Nap` in `def Nap.minutes` as the
   function name (the TextMate fallback, before semantic tokens arrive).
5. Upstream (not ours): on VS Code `main`, Light 2026 gives keywords and
   constructors the same colour (`#0550AE`).

## Sources

- [tcr]: https://github.com/microsoft/vscode/blob/1.147.0/src/vs/platform/theme/common/tokenClassificationRegistry.ts
  (standard types, their probe scopes, `*.defaultLibrary` defaults; selector scoring)
- [ctd]: https://github.com/microsoft/vscode/blob/1.147.0/src/vs/workbench/services/themes/common/colorThemeData.ts
  (`getTokenStyle`, `resolveScopes`, `_loadColorTheme` include order)
- tokenClassificationExtensionPoint.ts at 1.147.0 (`semanticTokenScopes`
  keys are selectors with modifiers and language):
  https://github.com/microsoft/vscode/blob/1.147.0/src/vs/workbench/services/themes/common/tokenClassificationExtensionPoint.ts
- [wts]: https://github.com/microsoft/vscode/blob/1.147.0/src/vs/workbench/services/themes/common/workbenchThemeService.ts
  (`COLOR_THEME_DARK = 'Dark 2026'`)
- [themes]: https://github.com/microsoft/vscode/tree/1.147.0/extensions/theme-defaults/themes
  (`2026-dark.json`, `dark_modern.json`, `dark_plus.json`, `dark_vs.json`, light equivalents)
- [blue]: https://github.com/microsoft/vscode/pull/350348 (commit 1567e37 on `main`; not in 1.148.0)
- [ra-pkg]: https://github.com/rust-lang/rust-analyzer/blob/master/editors/code/package.json (`semanticTokenScopes`)
- [ra-proto]: https://github.com/rust-lang/rust-analyzer/blob/master/crates/rust-analyzer/src/lsp/to_proto.rs (symbol kind → token type, modifiers)
- [ra-hl]: https://github.com/rust-lang/rust-analyzer/blob/master/crates/ide/src/syntax_highlighting/highlight.rs (`Library`, `DefaultLibrary`)
- [lean-sh]: https://github.com/leanprover/lean4/blob/master/src/Lean/Server/FileWorker/SemanticHighlighting.lean
- [lean-pkg]: https://github.com/leanprover/vscode-lean4/blob/master/vscode-lean4/package.json (`configurationDefaults`)
- [hls-map]: https://github.com/haskell/haskell-language-server/blob/master/plugins/hls-semantic-tokens-plugin/src/Ide/Plugin/SemanticTokens/Mappings.hs
- [hls-types]: https://github.com/haskell/haskell-language-server/blob/master/plugins/hls-semantic-tokens-plugin/src/Ide/Plugin/SemanticTokens/Types.hs (default kind → standard type)
- [koka]: https://github.com/koka-lang/koka/blob/dev/support/vscode/koka.language-koka/syntaxes/koka.json
- [gleam]: https://github.com/gleam-lang/vscode-gleam/blob/main/syntaxes/gleam.tmLanguage.json
- Measured here: `stitchwort lsp` (main checkout release binary, built
  30 Nov 15:54) on a copy of `Day04.sw`; driver script and output in the
  lane's scratch folder (`drive.py`, `all.txt`); theme resolution by
  `resolve.py` there, an emulation of VS Code's scope matcher.
