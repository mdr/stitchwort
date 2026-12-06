# Brackets for `Vec`: list literals and list patterns (SW-6172)

**Status:** proposal, 6 December 2026. Nothing is built. Claims are marked
**[probed]** (checked today with the release binary on a probe project; the
probe is quoted), **[read]** (read in the file named), **[measured]** (a
grep, given), **[verified]** (fetched from the source in "Sources"),
**[estimated]** or **[unverified]**.

Matt's request (D3992): AoC 2026 day 6 writes `VCons next (walkOn wiring
current next fewer)`. Could `[next, ..walkOn …]` build a `Vec`, and
`[x, ..xs]` match one?

## 1. In short

- **The problem.** A `Vec` is written with its constructors:
  `VCons a (VCons b (VCons c (VCons d VNil)))` for four items
  (`aoc/src/Aoc/Year2025/Day07/Tests/Examples.sw:29`), and matched as
  `| VCons x (VCons y VNil)`. Brackets work for `List` and `NonEmptyList`
  but not here: `def lit: Vec Nat 3 := [1, 2, 3]` is "expected `Vec Nat 3`,
  but this has type `List _`" **[probed]**. Goals are worse than the
  source: `VCons x (VCons x v)` shows as `VCons (Succ n) x (VCons n x v)`,
  lengths and all, where the same list shows as `[x, x, ..xs]` **[probed]**.
- **The change.** Where a `Vec` is expected, brackets build one, exactly as
  they build a `NonEmptyList` there today: `[a, b, c]` is
  `VCons a (VCons b (VCons c VNil))`, `[x, ..v]` is `VCons x v`, and a
  spread anywhere else is a new `Vec.append`. On a `Vec`, `[]` and
  `[x, ..xs]` patterns are `VNil` and `VCons`. Goals and missing-case
  messages print brackets. `if c => x` and `for` items are refused: they
  make the length depend on a value.
- **What it should do.** The 133 `VCons` lines **[measured]** can be
  written as lists, with the same terms and hashes (no change for
  existing code), and every goal about a vector reads like one about a
  list. The length typing needs nothing new from the kernel: `n + 1`
  already is `Succ n` by computation **[probed]**.

## 2. What others do

| Language | Brackets for a length-indexed vector | Spreads | Patterns | Mechanism |
|---|---|---|---|---|
| **Idris 2** | yes: `intVec : Vect 5 Int = [1, 2, 3, 4, 5]` | no spread in literals; `++` | yes, `[x, y]` is `x :: y :: Nil` | by name: "any implementation of the names `Nil` and `::` can be written in list form"; `[< …]` likewise for `Lin`/`:<` **[verified]** |
| **Agda** | no list literals at all; the constructors are *named* `[]` and `_∷_`, so `x ∷ y ∷ []` reads like one | `_++_ : Vec A m → Vec A n → Vec A (m + n)`; snoc `_∷ʳ_ : Vec A n → A → Vec A (suc n)` | the constructors | "Currently only integer and string literals can be overloaded" **[verified]** |
| **Lean 4** | `#v[a, b, c]`, its own bracket, a macro to `Vector.mk (n := 3) #[a, b, c] rfl`; an unexpander prints it back | `Vector.append : Vector α n → Vector α m → Vector α (n + m)`, `push : … → Vector α (n + 1)`, `cast` with `h : n = m` | none shown for `#v` (a `Vector` is an array plus a size proof, not a cons list) | a term macro **[verified]** |
| **Rocq** | `[x; y; z]` in `VectorNotations`, a scope opened by hand, separate from lists' | `append : t A n → t A p → t A (n + p)`; `shiftin : A → t A n → t A (S n)` | the notations | notation scopes **[verified]** |
| **Haskell** | `OverloadedLists`: `[x, y, z]` is `fromListN 3 (x : y : z : [])` for any `IsList` | n/a (no length index) | `f [x, y, z]` is `f (toList -> [x, y, z])`, a view pattern | a class, `IsList`, with `fromList`, `toList`, `fromListN` **[verified]** |
| **Swift** | `ExpressibleByArrayLiteral`: "You can use an array literal anywhere an instance of an `ExpressibleByArrayLiteral` type is expected"; arrays, sets and option sets conform | n/a | none | a protocol, `init(arrayLiteral:)` **[verified]** |
| **Dart** | `[…]` lists, `{…}` sets and maps; the type comes from the elements or the declared type, `{}` defaulting to a map | `...e` | none | built in **[verified]** |

What this says for us:

- The dependently typed languages that let `Vec` use list brackets (Idris
  always, Rocq by notation) do it by *constructors*, so patterns come free
  and a pattern refines the length as a constructor pattern does. The
  class-based ones (Haskell, Swift) can't express a length, and Haskell's
  patterns go through `toList`, which would lose the length refinement.
- Nobody types a spread in a vector literal; everyone has an `append` whose
  length is `n + m` with recursion on the first, and a snoc. Agda and Rocq
  type the snoc `suc n`, Lean `n + 1`, which is the same for us (§3).
- Lean chose a different bracket, `#v[…]`. We don't need one: like
  `NonEmptyList`, the expected type says which it is.

## 3. Lengths

**What `+` does.** `Nat.add` recurses on its first argument, and the kernel
adds two rules for the second (`docs/core.md`, "`+` computes on both
sides" **[read]**): `m + 0 → m` and `m + Succ n → Succ (m + n)`. So
`x + 1` is `Succ x` and `x + (y + 2)` is `(x + y) + 2` by computation, while
`n + m` and `m + n`, and the two bracketings of a triple sum, stay
different until proved equal. Probed with an `app` defined like Agda's:

```
def app: (u: Vec a n) → (v: Vec a m) → Vec a (n + m)
  | VNil, v => v
  | VCons x xs, v => VCons x (app xs v)
```

| Written | Expected | Result **[probed]** |
|---|---|---|
| `app (VCons 1 VNil) (VCons 2 (VCons 3 VNil))` | `Vec Nat 3` | accepted |
| `v` | `Vec a (0 + n)`, and `Vec a (n + 0)` | both accepted |
| `app v (VCons x VNil)` | `Vec a (Succ n)` | accepted |
| `VCons x v` | `Vec a (n + 1)` | accepted |
| `app u (VCons x v)` | `Vec a (Succ (n + m))` | accepted |
| `app u v` | `Vec a (m + n)` | refused: "expected `Vec a (m + n)`, but this has type `Vec a (n + m)`" |
| `app (app u v) w` | `Vec a (n + (m + k))` | refused, `n + m + k` against `n + (m + k)` |

**Each form's length.** Items count one each; a spread counts its vector's
length; they add left to right:

| Literal | Term | Length | Converts with |
|---|---|---|---|
| `[]` | `VNil` | `0` | |
| `[a, b, c]` | `VCons a (VCons b (VCons c VNil))` | `3` | |
| `[x, ..v]` | `VCons x v` | `Succ n` | `n + 1`, `1 + n` |
| `[..v, x]` | `Vec.append v [x]` | `n + 1`, which computes to `Succ n` | `Succ n` |
| `[..u, x, ..v]` | `Vec.append u (VCons x v)` | `n + Succ m`, so `Succ (n + m)` | |
| `[..u, ..v]` | `Vec.append u v` | `n + m` | not `m + n` |

So everything a reader would expect converts, except where the
expected length is a reordering, which is a theorem (`Nat.addComm`) and
needs `rewrite` or a cast, exactly as `app u v` against `m + n` needs one
today. The literal is no worse than the hand-written term because it *is*
the hand-written term. A `Vec.cast` (Lean's: a vector "with a provably
equal length") is a small std addition for that case.

**How it is checked.** Items against the element type; spreads inferred,
each must be a `Vec a k`; then the built term's length unifies with the
expected one. An unknown length is solved: `let v: Vec Nat _ := [1, 2, 3]`
gives `Vec Nat 3`. A literal of known length against a different number
gets a message of its own, not a raw mismatch:

```
[E-VEC-LENGTH] this list has 3 items, but a `Vec Nat 4` has 4
```

and with spreads, the two lengths with the note "lengths are compared by
computing: `n + m` and `m + n` are equal only by `Nat.addComm`; write the
spreads in the order of the expected length, or rewrite with
`Nat.addComm`".

**Refused items** (each `E-VEC-LITERAL`, naming the item):

- `if c => x`: "a `Vec`'s length is in its type, and this item is there
  only when `c` holds". Note: "build a `List` and convert it with
  `Vec.fromList`, whose length is the list's, or give both cases an item,
  `if c then x else y`".
- `for x in xs => e`: the same, "its number of items depends on `xs`".
  Note: "to keep a vector's length, map over it: `v.map f`". (A filter-free
  `for` over one `Vec` does have a known length; allowing it later is
  possible but not worth a rule now.)
- A spread that isn't a `Vec` (a `List`, `Option`, `Set`, anything read
  through `ToList`): the lists' spread rule would give a length
  `xs.length`, which is honest but almost never what the expected type
  says, so a silent `Vec.fromList` would turn into confusing mismatches.
  Refused with the note "spread a `Vec`; for a list, `Vec.fromList xs`
  has length `xs.length`, and `Vec.ofList n xs` checks it is `n`". My call,
  reversible.

`NonEmptyList`'s special cases don't carry over: a `Vec` may be empty, so
an all-spread or empty literal is fine.

## 4. Patterns

On a value whose type is a `Vec`, `[]` is `VNil` and `[p, ..q]` is
`VCons p q`, and `[x, y]` is `VCons x (VCons y VNil)`. That is a two-line
change where list patterns become constructors (`crates/elab/src/lib.rs`,
the `Pattern::Nil` / `Pattern::Cons` arms beside `NonEmptyList`'s
**[read]**). Because they *are* constructor patterns, everything indexed
matching already does applies unchanged:

- Index unification: `[x, y]` against `Vec a n` refines `n` to `2` in that
  arm; against `Vec a (Succ n)`, `[]` is the existing warning "`VNil`
  can't be here: … would need `Succ n = 0`" **[probed]**, which should then
  say `[]`.
- Coverage: on `Vec a n`, `[]` and `[x, ..rest]` cover everything, as on a
  list; the missing-cases message prints brackets
  (`crates/elab/src/missing.rs` already does this for `List` and
  `NonEmptyList` **[read]**; today a `Vec` gets `| VCons _ (VCons _ (VCons _
  _)) => ?` **[probed]**).
- What isn't there for lists isn't there for vectors: `..` only last;
  `VCons [n := k] x xs`, which names the length, stays constructor syntax.
- Text patterns (`"--" ++ rest`) are for `Text` and `List Char`; a
  `Vec Char n` doesn't get them.

## 5. Mechanism

**(a) Expected-type dispatch, as `NonEmptyList`** (`check.rs`, the
`Expr::List` arm before `list_literal` **[read]**). `Vec` becomes a
registry builtin like `NonEmptyList` (with `VNil`, `VCons` and a new
`Vec.append`), and the literal and pattern arms gain a `Vec` case. Terms
are the constructors and `append`, so code written either way has the same
hash, and nothing existing changes. The long-literal chunking that lists
use applies as is, with `Vec.append`, since chunk lengths are numbers.

**(b) A general interface**, Haskell's `IsList` or Swift's
`ExpressibleByArrayLiteral`: `Set`, `Map`, `Array`, `NonEmptyList` and
`Vec` would each give an instance and brackets would build any of them. It
doesn't fit here:

- A length needs an *indexed* interface (`nil: c 0`, `cons: a → c n → c
  (Succ n)`, `append: c n → c m → c (n + m)`), which only `Vec` would
  implement; `Set` and `Map` can't (duplicates), and `NonEmptyList` needs
  a different rule (non-empty, not length). So it is two interfaces, one
  with a single user.
- Patterns through an interface go through `toList` (Haskell's view
  pattern), which loses the length refinement that makes `Vec` worth
  having.
- If lists themselves went through it, every list literal's term and hash
  would change (allowed, D2303), and checking would look up an instance at
  every bracket for no gain to lists.
- Set, map and array literals are a separate question, and
  collection-literals.md §5 already settled on `[…].toSet` for them.

**(c) Idris's rule, by constructors**, generalised: an attribute on any
type with a nil-like and a cons-like constructor (`@[listSyntax]`, and an
`append` for spreads) gives it brackets in terms and patterns. This is (a)
made open; it would serve a user's own indexed list (a `SnocList`, an
`All` proof list). Today there is no second such type in the repo, so it
would be a feature without a user.

**Recommendation: (a).** It is what `NonEmptyList` does, it is
constructors (so patterns, coverage and refinement are free), and it
leaves existing terms alone. If a second nil/cons type wants brackets, (a)
turns into (c) by replacing the builtin check with the attribute; nothing
written in the meantime changes.

## 6. Interactions

- **Formatters.** The syntax is the list syntax that exists: which type a
  literal builds is decided after parsing. So neither formatter changes,
  `tools/fmt`'s slices already read and print every form here
  (`followsListSpread`, `tools/fmt/src/Syntax/FollowsBase.sw` **[read]**),
  and nothing is refused or narrowed: no D3688 question. (`tools/fmt` has
  no `VCons` **[measured]**.)
- **Goals and hover.** A `VCons`/`VNil` chain prints as a list:
  `[x, x, ..v]`, not `VCons (Succ n) x (VCons n x v)`. This is a printer
  change only (`quote_shown`); terms and hashes are unchanged. A partly
  applied `VCons x` (a function) prints as now. Hover on a literal shows its
  `Vec` type.
- **Lint.** `L-VEC-BRACKETS`, a hint like `L-NONEMPTY-BRACKETS`,
  convertible (same term, so `lint --fix` may apply it): `VCons x xs`,
  applied to both arguments, is `[x, ..xs]`, and a chain ending in `VNil`
  is `[x, y, z]`; in patterns too. Not fired on `VCons` used as a function
  (`lights => VCons l lights` stays, though `lights => [l, ..lights]` is
  also fine) nor where `[n := k]` is named.
- **No expected type.** Brackets stay a `List`, as today; `[1, 2].map f`
  is a list map. A `Vec` literal needs the type to be known when the
  literal is checked (an annotation, a parameter, a return type), the same
  rule `NonEmptyList` has. When it isn't, the existing mismatch gets the
  note "brackets build a `List` unless a `Vec` is expected where they are
  written; annotate, `([a, b]: Vec Nat 2)`".
- **Proofs.** Nothing to relearn: `[x, ..v]` *is* `VCons x v`, so every
  `Vec` lemma applies unchanged. `Vec.append` needs its lemmas
  (`toListAppend`, `getOrAppend`, `appendNil` with `Vec.cast` or as a
  `toList` equation) in the stage that adds it.
- **The day 6 line.** `VCons next (walkOn wiring current next fewer)`
  becomes `[next, ..walkOn wiring current next fewer]`: one character
  shorter, so the gain on single conses is consistency with lists, not
  length. The gains are fixed vectors (`[a, b, c, d]`), patterns, and
  goals.

Counts **[measured]**: `grep -rnw VCons --include='*.sw'`: 95 lines in
std, 38 in `aoc/`, 0 in `games/` and `tools/`; `VNil`: 50 lines.

## 7. Staging

| Stage | What | Size [estimated, agent time] |
|---|---|---|
| 1 | `Vec` builtin; literals of items and a final spread (`VNil`/`VCons` only); `[]` and `[p, ..q]` patterns; `E-VEC-LENGTH`, `E-VEC-LITERAL`; missing cases and goals print brackets; syntax.md, guide `docs/guide/` section on `Vec`, a feature-tour line | 45-60 min, Opus (checker and printer) |
| 2 | `Vec.append` and `Vec.cast` with lemmas in std; middle and multiple spreads | 30 min, Sonnet (std) plus 15 min for the checker |
| 3 | `L-VEC-BRACKETS` and a sweep of std and `aoc/` (about 133 lines; proofs recheck by namespace) | 20 min lint, DeepSeek for the sweep |

Stage 1 alone covers the day 6 lines, the fixed vectors and every pattern.

Calls I made (reversible; say if you disagree): non-`Vec` spreads
refused; `if` and `for` items refused; no new bracket (`#v[…]`); the
lint is a hint, not a warning.

## 8. Questions for Matt

**D3993: Let brackets build and match a `Vec` where one is expected?**
[rec: yes]
*Problem:* a `Vec` is written `VCons a (VCons b VNil)` and matched as
`| VCons x (VCons y VNil)`, and goals show it with its lengths,
`VCons (Succ n) x (VCons n x v)` **[probed]**; 133 lines use `VCons`
**[measured]**. *Change:* where a `Vec` is expected, `[a, b]`, `[x, ..v]`
and `[..u, ..v]` build one (constructors, and `Vec.append` for other
spreads), `[]` and `[x, ..xs]` match one, and goals print brackets.
`if` and `for` items are refused, as they make the length depend on a
value. *Effect:* vectors read like lists in code, patterns and goals; the
terms are the ones written by hand today, so no hash or proof changes,
and lengths like `n + 1` already convert with `Succ n`.

**D3994: Special-case `Vec`, or make brackets open to any type?**
[rec: special-case `Vec`, as `NonEmptyList` is]
*Problem:* other collections could want brackets too. *Options:* (a)
`Vec` by name in the checker, like `NonEmptyList`; (b) an interface like
Haskell's `IsList` that `Set`, `Map`, `Array` and `Vec` implement, which
can't express a length without a second, indexed interface and can't
refine lengths in patterns; (c) Idris's rule, an attribute naming any
type's nil and cons constructors. *Effect:* (a) is the smallest and keeps
every existing term; it can become (c) when a second such type exists,
with nothing rewritten. (b) changes every list literal's term and buys
nothing that `.toSet` doesn't already give.

**D3995: Add a hint that rewrites `VCons x xs` to `[x, ..xs]`, and sweep
std and `aoc/` with it?** [rec: yes, after stage 2]
*Problem:* once brackets work, two spellings of the same vector sit side
by side, and the proved code in `aoc/` would keep the old one. *Change:*
`L-VEC-BRACKETS`, a fix-it hint like `L-NONEMPTY-BRACKETS` (same term, so
safe to apply), then one sweep. *Effect:* one way to write a vector
across the repo; proofs are unchanged in meaning, rechecked per
namespace.

## Sources

Fetched 6 December 2026.

- Idris 2, "Types and Functions" (list and snoc-list syntax, `Vect`
  example): https://idris2.readthedocs.io/en/latest/tutorial/typesfuns.html
- Agda, "Built-ins" (`LIST`, no list literals):
  https://agda.readthedocs.io/en/latest/language/built-ins.html
- Agda, "Literal Overloading" ("only integer and string literals"):
  https://agda.readthedocs.io/en/latest/language/literal-overloading.html
- Agda standard library, `Data.Vec.Base` (`[]`, `_∷_`, `_++_`, `_∷ʳ_`):
  https://agda.github.io/agda-stdlib/master/Data.Vec.Base.html
- Lean 4, `Init.Data.Vector.Basic` docs (`Vector`, `#v[…]`, `append`,
  `push`, `cast`):
  https://leanprover-community.github.io/mathlib4_docs/Init/Data/Vector/Basic.html
  and source (the `#v` macro and unexpander):
  https://github.com/leanprover/lean4/blob/master/src/Init/Data/Vector/Basic.lean
- Rocq, `Stdlib.Vectors.VectorDef` (`VectorNotations`, `append`,
  `shiftin`): https://rocq-prover.org/doc/V9.0.0/stdlib/Stdlib.Vectors.VectorDef.html
- GHC User's Guide, "Overloaded lists":
  https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/overloaded_lists.html
- Swift, `ExpressibleByArrayLiteral` doc comment:
  https://raw.githubusercontent.com/swiftlang/swift/main/stdlib/public/core/CompilerProtocols.swift
- Dart, "Collections": https://dart.dev/language/collections
- In the repo: `docs/proposals/collection-literals.md`,
  `docs/proposals/non-empty-lists.md` §7, `docs/proposals/vec.md`,
  `docs/core.md` ("`+` computes on both sides", "Sums stuck on an
  unknown"), `crates/elab/src/check.rs` (`non_empty_literal`,
  `list_literal`), `crates/elab/src/lib.rs` (list patterns),
  `crates/elab/src/missing.rs`.
