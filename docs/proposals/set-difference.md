# Proposal: `∖` and `∅`, and `Bag`'s set operators

**Status:** proposal, 5 December 2026, for Matt's decisions D3971 to D3973. Ticket SW-5740
(stage 6 of [set-operators.md](set-operators.md), §4.3 and §9). Written against `main` at
`b8ba326c6`, where `⊆ ⊇ ∪ ∩` are built with the `Union` and `Intersect` interfaces
(`std/Set/Operators.sw`), stage 3's lemmas and the `L-SUBSET` hint. A paper design: nothing
here was built or run; "should work" is from reading the code. Migration cost is not
counted (D2303).

Paths under `std/` are `crates/elab/src/std/`.

## 0. Summary

**The problem.** A set with something taken away is written `Set.difference a b` or
`a.difference b`, and the empty set `Set.empty`, in the middle of statements that now say
`a ⊆ b ∪ c`. `∖` and `∅` are still lexer errors whose hints name those functions
(`crates/syntax/src/lexer.rs:1504-1505`). "These two sets share nothing" has no short form at
all. And `Bag` has no union, intersection or subset of any kind (`std/Bag/Bag.sw:17-20` lists
them as planned, D3865).

**The change.**

- A third lawful interface, `Difference`, over `Intersect`, holding both `∅` and `∖`, with
  Mathlib's two difference laws, an empty law and distributivity. `Set` is its one instance:
  on sets `a ∖ b` is the term `Set.difference a b` and `∅` is `Set.empty`.
- `∅` is a constant that takes its type from where it stands: `s = ∅`, `a ∩ b = ∅`,
  `(∅: Set Nat)`. With nothing saying which type, it is an error asking for one.
- `∖` sits at `∩`'s level and needs brackets beside `∪`, `∩` or another `∖`, because the
  provers disagree on how `a ∪ b ∖ c` groups.
- `Bag` gets `∪` (the larger count), `∩` (the smaller), `+` (counts added) and `-` (counts
  subtracted, down to 0), each through its existing lawful interface; no `∖` and no `∅`,
  because a bag's difference breaks the set laws. `a ⊆ b` on bags already means "every item
  of `a` is in `b`" (members, not counts, as `∈` and Mathlib); the count-wise "fits inside"
  is a named test, `a.fitsIn b`.

**What it should do.**

- `theorem ∀ (a b: Set Nat): a ∖ b ⊆ a`, `(a ∖ b) ∩ b = ∅` and `a ∖ b = ∅ ↔ a ⊆ b` are
  accepted and print that way in goals and hovers.
- `a ∩ b = ∅` is the way to say two sets are disjoint, with lemmas behind it.
- `m1 ∖ m2` on maps, `xs ∖ ys` on lists and `bag1 ∖ bag2` are errors saying what to write.
- `([1, 1, 2].toBag ∪ [1, 3].toBag).count 1` is 2, and `(a ∪ b).toSet = a.toSet ∪ b.toSet`
  is a std lemma.

## 1. What is there today

- **Lexer.** `∖` and `∅` are in `UNSUPPORTED` with hints "write `Set.difference a b`, or
  `a.difference b`" and "write `Set.empty` or `[]`" (`lexer.rs:1504-1505`; unit test at
  `lexer.rs:2028`).
- **Functions.** `Set.difference [auto ord: Ord k] (a b: Set k)` is `Map.difference` on the
  items (`std/Set/Set.sw:94`); `Set.empty` (`Set.sw:16`) needs `k` and its `Ord` from
  context. Lemmas: `Set.containsDifference` (`Set/Spec.sw:292`), `containsDifferenceIff`
  (`Spec.sw:552`), `sizeDifferenceSubset` (`Spec.sw:847`).
- **Maps.** `Map.difference (a: Map k v) (b: Map k w): Map k v` keeps `a`'s entries whose keys
  aren't in `b` (`std/Map/Map.sw:333`); its two sides have different types. Maps have no
  `Union` instance (`set_operators.rs`, `no_instance_note`).
- **Interfaces.** `Intersect` has `Union` as its parent; both one-parameter, laws only about
  the operations (set-operators.md, "Stage 2"). `Add` has `zero`, `add` and the commutative
  monoid laws; `Sub` has `Add` as parent and the one law `(x + y) - y = x`, whose doc says set
  difference "keeps a named function" (`std/core/AddMul.sw:23-27`, D3883).
- **`⊆` on bags** is accepted as a proposition: `subset.rs:51` treats a `Bag` as keys, so
  `a ⊆ b` is `∀ (x ∈ a) => x ∈ b`, membership only; no `Bool` form.
- **`Bag`** stores a `Map k Nat` with every count at least 1 (D3862). Its doc names the
  planned two-bag operations: `addAll` (counts added), `union` (larger), `intersect`
  (smaller), `difference` (subtracted, down to 0), to be written with their first user
  (D3865, `docs/proposals/bag.md` §7). It has `Bag.ext` (same counts, same bag) and an
  `Ord` instance by its map (`Bag.sw:187`), so `≤` on bags is already taken by that order.
- **Use.** `aoc/` has about 10 `.difference` calls and 58 `Set.empty`s; std has 136 lines
  with either, 6 of them in theorem statements' first lines. No std or AoC code combines two
  bags. A type named `Std.Empty` exists (`std/Abort/Abort.sw:16`), so the
  interface can't be called `Empty`.
- **Editors.** `editors/vscode/unicodeSymbols.json` maps `\subseteq`, `\supseteq`, `\cup`,
  `\cap` (and `\in`, `\forall`, …); nothing for `∖` or `∅`.
- **`tools/fmt`.** `Tok.unicodeAlias` (`tools/fmt/src/Syntax/Token.sw:241`) lists `∈ ∉ → ↔
  ∧ ∨ ¬ ≤ ≥ ≠ ∘ ∃ ∀` only; its lexer fails on any other non-ASCII character, so it already
  refuses `∖` and `∅`, as it does `⊆` and `∪`.

## 2. Other systems

- **Lean 4 core** (`src/Init/Core.lean`, read 5 Dec 2026): `class SDiff (α) where sdiff : α →
  α → α`, written `infix:70 " \\ "` (the ASCII backslash), at `∩`'s level (`infixl:70 " ∩
  "`) and above `∪` (`infixl:65`), and declared `infix`, not `infixl`: as I read Lean's
  notation rules, `a \ b \ c` and `a ∩ b \ c` don't parse without brackets (not run).
  `class EmptyCollection (α) where emptyCollection : α`, with `notation "∅"` and `{}`. Both
  are notation classes with no laws.
- **Mathlib** (`Mathlib/Order/BooleanAlgebra/Defs.lean`, read 5 Dec 2026): the laws are in
  `class GeneralizedBooleanAlgebra (α) extends DistribLattice α, SDiff α, Bot α` with
  `sup_inf_sdiff : a ⊓ b ⊔ a \ b = a` and `inf_inf_sdiff : a ⊓ b ⊓ a \ b = ⊥`.
- **Mathlib `Multiset`** ([Defs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Multiset/Defs.html),
  read 5 Dec 2026): `s ⊆ t` is `∀ a ∈ s, a ∈ t`, and its doc says it doesn't bound
  multiplicities; `s ≤ t` is the count-wise "submultiset". bag.md §3 (with sources) has the
  rest: `+` adds counts, `∪` the larger, `∩` the smaller, `-` truncated subtraction.
- **Isabelle/HOL** (`src/HOL/Set.thy`, read 5 Dec 2026): difference is `A - B` by default,
  with `∖` (`\<setminus>`) as an input abbreviation, `infixl 65`, the level of `∪` (`Un`, 65)
  and below `∩` (70). So Isabelle reads `A ∪ B ∖ C` as `(A ∪ B) ∖ C` and Lean as
  `A ∪ (B ∖ C)`. The empty set is `{}`.
- **Haskell `Data.Set`** (`Data.Set.Internal` source on Hackage, read 5 Dec 2026):
  `(\\) :: Ord a => Set a -> Set a -> Set a`, `infixl 9`, and `difference`.
- Python's `set - other` and `Counter`'s `-` (truncated) are as in set-operators.md §3 and
  bag.md §3; I didn't recheck them.

## 3. `∖` and `∅`: one interface over `Intersect`

```
interface Difference (s: Type) = {
  intersect: Intersect s,                                                  -- parent
  empty: s,
  difference: s → s → s,
  unionEmpty:          ∀ (a: s) => Union.union a empty = a,
  intersectUnion:      ∀ (a b c: s) => Intersect.intersect a (Union.union b c)
                          = Union.union (Intersect.intersect a b) (Intersect.intersect a c),
  unionDifference:     ∀ (a b: s) => Union.union (Intersect.intersect a b) (difference a b) = a,
  intersectDifference: ∀ (a b: s) => Intersect.intersect (Intersect.intersect a b) (difference a b) = empty
}
```

In words: joining nothing adds nothing; `∩` spreads over `∪`; and `a ∖ b` is what, put back
with the part of `a` that is in `b`, makes `a`, and shares nothing with that part.

- **Why `∅` and `∖` together.** `∖`'s laws need an empty value (`(a ∩ b) ∩ (a ∖ b) = ∅`), and
  `∅` on its own would need a law tying it to `∪` anyway. One interface keeps the parent
  chain a line (`Union` ← `Intersect` ← `Difference`), with no diamonds (set-operators.md §8).
  A type with an empty value but no lawful difference (`Bag`) doesn't get `∅`; it keeps
  `Bag.empty`. A separate `EmptySet` interface between `Intersect` and `Difference` would give
  bags `∅` for one more interface and instance; I'd add it only if a second such type turns
  up (Calls).
- **Why distributivity.** Without it the two difference laws don't pin `a ∖ b` down: in a
  lattice that doesn't distribute, more than one value can satisfy them, so a generic proof
  couldn't rely on what `∖` is. With it, `a ∖ b` is determined, and the standard facts
  (`a ∖ a = ∅`, `a ∖ ∅ = a`, `∅ ∖ a = ∅`, `a ∩ ∅ = ∅`) follow generically. Mathlib requires
  the same (`extends DistribLattice`).
- **`Set`'s instance**, `Set.instDifference`, has `empty = Set.empty`, `difference =
  Set.difference`; each law is `Set.ext` with `containsUnion`, `containsIntersect`,
  `containsDifference` and a `Bool` identity, like stage 2's. New `Bool` lemmas: `orFalse`,
  `andOrDistrib`, and the two "`(x && y) || (x && !y) = x`" and "`(x && y) && (x && !y) =
  False`" facts, if std doesn't have them under other names.
- **No other instance.** `Map` and `List` have no `Intersect`, so they can't have
  `Difference`; `Bag`'s truncated difference breaks `unionDifference` (§5). The errors:
  - map: "maps have no `Difference` instance, as they have no `∪`; write `a.difference b` for
    `a`'s entries whose keys aren't in `b`, or `∖` on their `keySet`s";
  - list: "write `xs.filter (x => x ∉ ys)`, or make them sets";
  - bag: "a bag's difference is `-` (counts subtracted, down to 0), which doesn't keep the set
    laws `∖` promises";
  - `∅` where a map or list is expected: "write `Map.empty`" / "write `[]`".

### 3.1 Typing `∅`

`∅` is an atom, elaborated as `Difference.empty` at the expected type, found as `+` finds
`Add.add` (`interfaces::method_call` with no arguments; with the instance known, the term is
`Set.empty` with its `Ord`). So:

- **It needs a type from where it stands.** `s = ∅` and `s == ∅` (the right of `=` is checked
  against the left), `a ∩ b = ∅`, `a ∪ ∅`, an argument `f ∅` whose parameter is a `Set`, a
  `def` with a declared type, `(∅: Set Nat)`.
- **With none, an error, not a guess.** `∅ = s` infers its left side first, finds nothing, and
  stops: `E-CANNOT-INFER` "can't tell which empty collection `∅` is", note "write `s = ∅`, or
  give it a type: `(∅: Set Nat)`". The same for `let e := ∅` and `x ∈ ∅` (`∈` infers its
  container). `set_operators.rs` already handles a side it can't type this way (it infers the
  other side and unifies, then errors if still unknown), so `∅ ∪ s` works and `∅ ∪ ∅` with no
  expected type is the error. There is no default type (no "`Set` unless told otherwise"):
  nothing else in the language defaults a collection.
- **Not a pattern.** `Set` is abstract, so `match s with | ∅ => …` would have nothing to match;
  the parser refuses `∅` in a pattern with "test `s.isEmpty`, or `s = ∅` in a statement".
- **Where a `Bool` is expected**, `s == ∅` uses `Set`'s `DecEq` as any `==` does; `s.isEmpty`
  stays the cheaper test, and a reading `Set.isEmptyReads: s.isEmpty ↔ s = ∅` joins them.

### 3.2 Precedence of `∖`

| Level | Operators | Grouping |
|---|---|---|
| 8.3 | `∪` | left |
| 8.6 | `∩` **`∖`** | `∩` left; `∖` none, and not mixed |

`∖` sits at `∩`'s level (Lean), and needs brackets whenever it meets `∪`, `∩` or another `∖`:
`a ∖ b ∖ c`, `a ∩ b ∖ c` and `a ∪ b ∖ c` are errors, "bracket the `∖`: `(a ∪ b) ∖ c` or
`a ∪ (b ∖ c)`". `a ∖ b ⊆ a`, `x ∈ a ∖ b` and `a ∖ b = ∅` need none, since `⊆ ∈ =` are
looser anyway; `s.insert x ∖ t` and `f a ∖ g b` read as expected, `∖` being looser than
application and `+`.

The reason is §2: Lean puts `∖` with `∩`, Isabelle with `∪`, so a reader from either reads
`a ∪ b ∖ c` differently, and `a ∖ b ∖ c` is a classic slip (it is `a ∖ (b ∪ c)` when grouped
left). The cost is a pair of brackets in the rare mixed expression, and a parser rule of a
new kind: an operand of `∪` or `∩` that is an unbracketed `∖` node, or the reverse, is an
error (the parser has non-grouping levels, as for `=`, but not yet a rule between two levels).
D3972 asks; the alternative I'd pick second is Lean's reading with brackets only for
`∖` with itself and `∩`.

### 3.3 Unicode only

As D3932 decided for `⊆ ⊇ ∪ ∩`: the ASCII way is the function, `a.difference b` and
`Set.empty`. Lean's ASCII backslash is not available as an operator here without a new token
whose meaning beside escapes in text would be confusing, and `-` was ruled out for
difference by D3883 (`Sub`'s law fails on sets: `(a ∪ b) ∖ b ≠ a`).

## 4. Lemmas

On `Set`, stated with the operators, in `std/Set/Operators.sw` beside stage 3's:

- `Set.memDifference: (key ∈ a ∖ b) ↔ (key ∈ a ∧ key ∉ b)` (from `containsDifferenceIff`);
  `Set.notMemEmpty: key ∉ (∅: Set k)`.
- `Set.emptySubset: ∅ ⊆ a`; `Set.subsetEmpty: (a ⊆ ∅) ↔ (a = ∅)`.
- `Set.differenceSubset: a ∖ b ⊆ a`; `Set.differenceDisjoint: (a ∖ b) ∩ b = ∅`;
  `Set.differenceUnion: (a ∖ b) ∪ b = a ∪ b`; `Set.differenceEmptyIff: (a ∖ b = ∅) ↔ (a ⊆ b)`;
  `Set.subsetDifference: (c ⊆ a ∖ b) ↔ (c ⊆ a ∧ c ∩ b = ∅)`.
- `Set.isEmptyReads: s.isEmpty ↔ s = ∅` (a `@[reading]`), `Set.sizeEmpty: (∅: Set k).size = 0`,
  and `Set.sizeDifferenceSubset` restated with `∖` and `⊆`.

Generic, over `[auto d: Difference s]`, as stage 3 did for `Union.unionLeftComm`:
`Difference.intersectEmpty` (`a ∩ ∅ = ∅`), `emptyUnion`, `differenceSelf` (`a ∖ a = ∅`),
`differenceEmpty` (`a ∖ ∅ = a`), `emptyDifference` (`∅ ∖ a = ∅`). These are short chains of
the laws and absorption; `differenceSelf` is the longest (about 6 steps).

Disjointness gets no new name: `a ∩ b = ∅` is short enough, and `List.Disjoint`
(`std/List/Toolkit.sw:685`) stays the list form.

## 5. `Bag`

Counts, not members, decide what a bag operation is (bag.md §3, D3865's meanings):

| Operator | Function | Count of `x` | Interface | Laws hold? |
|---|---|---|---|---|
| `a ∪ b` | `Bag.union` | `max` | `Union` | yes: `max` is associative, commutative, `max n n = n` |
| `a ∩ b` | `Bag.intersect` | `min` | `Intersect` | yes, with absorption: `max a (min a b) = a`, `min a (max a b) = a` |
| `a + b` | `Bag.addAll` | sum | `Add` (`zero = Bag.empty`) | yes: a commutative monoid |
| `a - b` | `Bag.difference` | subtracted, down to 0 | `Sub` | yes: `(a + b) - b = a` count-wise |
| `a ∖ b` | none | | `Difference` | no: with `a` = two 1s and `b` = one 1, `(a ∩ b) ∪ (a - b)` has `max 1 1 = 1`, not 2 |
| `∅` | none (`Bag.empty`) | | | comes only with `∖` |

So `∖`'s refusal on bags points at `-`, which is what Mathlib and Python's `Counter` use for
it. Each law is `Bag.ext` with a count lemma (`countUnion: (a ∪ b).count x = Nat.max …`,
and likewise) and a `Nat.max`/`Nat.min` fact; `Nat.min` and `Nat.max` exist
(`std/Nat/Arith.sw:649-652`), some of their laws may be new.

- **`⊆` on bags stays members only**, since `⊆` is `∈` spelled out (D3930) and `∈` on a bag is
  "has at least one". It is Mathlib's meaning too (§2). It does mean `[1].toBag ⊆ [1,
  1].toBag` and the reverse both hold, and that `a ⊆ b` doesn't give `a ∪ b = b` on bags; the
  `⊆` hover on two bags says "every item of `a` is in `b`, whatever the counts; for counts,
  `a.fitsIn b`".
- **Count-wise inclusion is a named test**, `Bag.fitsIn (a b: Bag k): Bool`, "`a` can be taken
  out of `b`": every count of `a` at most `b`'s, with a reading `fitsIn ↔ ∀ (x: k) => a.count
  x ≤ b.count x` and `Bag.fitsInIffUnion: a.fitsIn b ↔ a ∪ b = b`. Mathlib spells it `≤`, but
  `≤` on bags is already `Bag.instOrd`'s order (`Bag.sw:187`), which sorts bags and can't
  change meaning. The name is a suggestion ("can I make this word from these tiles" is the AoC
  use); `isSubBag` is the other candidate.
- **Lemmas:** `countUnion`, `countIntersect`, `countAddAll`, `countDifference`;
  `toSetUnion: (a ∪ b).toSet = a.toSet ∪ b.toSet`, `toSetIntersect`, `toSetAddAll` (also
  `∪`); `sizeAddAll: (a + b).size = a.size + b.size`; `toBagAppend: (xs ++ ys).toBag =
  xs.toBag + ys.toBag`. No `toSet` lemma for `-`: `(a - b).toSet` isn't `a.toSet ∖ b.toSet`.
- **`+` on a type that isn't a number** has a precedent in `-` on `Mod` (subtraction.md §3.1)
  through the same dictionary path; I didn't confirm `+` takes the same route outside
  `numbers.rs`'s number groups (`numbers.rs:5-13`). If it doesn't, stage 3 keeps `addAll`
  named and files a ticket.
- **Why now, against D3865** ("write each with its first user"): the operators and their laws
  are the user. With `Union` and `Intersect` in std, `Bag` is the one other std type where
  the laws hold, and the instances are what make `∪` on bags mean the larger count rather
  than an error; std gains proved facts either way (CLAUDE.md, "a really rich standard
  library"). D3973 asks.

## 6. Tooling

- **Lexer/parser:** `∖` and `∅` out of `UNSUPPORTED` (`lexer.rs:1504-1505`; the unit test at
  `lexer.rs:2028` and `examples/reject/logic-unicode-*` that pin the hints change); `Tok`,
  `BinOp::Difference`, an `∅` atom node, the bracket rule of §3.2; sections `(∖)` and
  `(∖ b)` as "Operator sections" (`(∅)` is just `∅`).
- **Elaborator:** `∖` in `set_operators.rs` beside `∪`/`∩` (`through` gains
  `("Std.Difference", "difference")`, `no_instance_note` the map, list and bag notes); `∅` a
  new small case there; `effects.rs` and `lint.rs`'s binary-operator lists gain `∖`.
- **Printer** (`pretty.rs:2546-2552`): `Set.difference`, `Difference.difference` print as
  `∖` (with brackets by §3.2's rule), `Set.empty` and `Difference.empty` as `∅`, under the same
  `sets` guard (not in JavaScript output, not in ASCII mode). `Bag.union` and `Bag.intersect`
  print as `∪`, `∩` through `Union.union`, as for sets; `Bag.addAll`/`difference` as `+`/`-`
  through `Add`/`Sub`, as `Nat.add` does. A printed `∅` reads back where its context types it,
  which is everywhere a goal or hover puts it (an operand of a typed operator, or `= ∅`).
- **Hover:** on `∖` the instance's function, through `note_operator` as `∪` does; on `∅`
  "`Set.empty`: the empty `Set Nat`", with the type.
- **Rust formatter** (`crates/fmt/src/spacing.rs`, `parens.rs`): `∖` spaced as `∪`; `∅` an
  atom; brackets kept where §3.2 needs them.
- **Self-hosted formatter (`tools/fmt`):** no change. Its lexer refuses any character
  `Tok.unicodeAlias` doesn't list (§1), so a file with `∖` or `∅` is refused, never
  formatted differently (CLAUDE.md, "The two formatters behave the same"). Moving them into a
  slice is Matt's (D3704); not proposed.
- **VS Code:** `"setminus": "∖"`, `"emptyset": "∅"` in `editors/vscode/unicodeSymbols.json`
  (LaTeX's names, as `\subseteq` and `\cup` are), with its test.
- **Lints and sweeps.** No lint on code calls: `a.difference b` and `Set.empty` are the ASCII
  forms and stay fine. In std statements, `Set.difference`/`Set.empty` (6 theorem lines by
  pattern, more in hypotheses) are swept to `∖`/`∅` by hand in the lemma stage, as stage 4
  swept unions; the terms are the same, so hashes shouldn't move. `aoc/` is the AoC session's.
- **Docs:** `docs/syntax.md` (the symbol table at line 48, precedence, sections), the guide's
  sets section with checked examples. Not a tour page of its own: the set-operators page
  gains a line (Matt, 4 Dec 2026: the tour is highlights).

## 7. Questions for Matt

- **D3971: add `∖` and `∅` for sets, through one lawful interface?** *The problem:* set
  difference and the empty set are still spelled `a.difference b` and `Set.empty` inside
  statements that otherwise use `⊆ ∪ ∩`, and "these share nothing" has no short form. *The
  change:* a `Difference` interface over `Intersect` holding `∅` and `∖`, with the empty law,
  distributivity and Mathlib's two difference laws; `Set` its one instance; Unicode only, as
  D3932; `∅` takes its type from where it stands and is an error where nothing says which
  type. *What it should do:* `a ∖ b ⊆ a` and `a ∩ b = ∅` read as in a textbook and are the
  same terms as the calls; maps, lists and bags are refused with what to write instead; `∅ =
  s` asks to be turned round or typed. [rec: yes]
- **D3972: how does `∖` group beside `∪` and `∩`?** *The problem:* Lean reads `a ∪ b ∖ c` as
  `a ∪ (b ∖ c)`, Isabelle as `(a ∪ b) ∖ c`, so whichever we pick, some readers misread it;
  and `a ∖ b ∖ c` is easy to get wrong. *The change:* `∖` at `∩`'s level, with brackets
  required whenever it meets `∪`, `∩` or another `∖`. *What it should do:* every mixed
  expression says its grouping; `x ∈ a ∖ b`, `a ∖ b ⊆ a` and `a ∖ b = ∅` need no brackets.
  Costs a new kind of parser rule. [rec: brackets required; second choice Lean's grouping]
- **D3973: give `Bag` its operators now: `∪` the larger count, `∩` the smaller, `+` adds,
  `-` subtracts down to 0, `⊆` members only, and `a.fitsIn b` for counts?** *The problem:*
  D3865 fixed these meanings but waited for a program to need them; with lawful `∪`/`∩` in
  std, `bag1 ∪ bag2` is today an error, and "fits inside, counting" has no name. *The
  change:* the four functions with their instances and count lemmas, `fitsIn` with a reading,
  in one Sonnet stage; `∖` and `∅` refused on bags, pointing at `-` and `Bag.empty`. *What it
  should do:* a bag of ones behaves as its set under `∪` and `∩`
  (`(a ∪ b).toSet = a.toSet ∪ b.toSet`), `(xs ++ ys).toBag = xs.toBag + ys.toBag`, and AoC
  "can I spell this from these letters" is `word.toBag.fitsIn tiles`. Reopens D3865's
  timing, not its meanings. [rec: yes, now]

## 8. Calls I made

- One interface for `∅` and `∖`, not two; an `EmptySet` step only if a second type needs `∅`
  without `∖` (bags alone don't justify it: `Bag.empty` is fine).
- `Difference` carries distributivity so `∖` is determined; no "Boolean algebra" name in
  user-facing text.
- Named `Difference` (not `Empty`, taken by `Std.Empty`; not `SDiff`); the fields `empty` and
  `difference` match `Set`'s functions. Law names are suggestions.
- No default type for `∅`; `∅` not a pattern.
- `∅` doesn't cover maps or lists (no lawful `∪`), so `∅` means "the empty set", not "any
  empty collection" as Lean's `EmptyCollection` does.
- Bag's difference is `-` through `Sub`, as the `Sub` doc already anticipates for set-like
  types, and never `∖`.
- `⊆` on bags left as built (members only); no lint, just the hover note.
- Count-wise inclusion is `fitsIn`, not `≤` (taken by `Bag.instOrd`).
- No lint on `a.difference b` or `Set.empty` in code; statements in std swept in the lemma
  stage.
- No tour page; a line on the existing one.

## 9. Stages

Stage 1 waits for D3971 and D3972; stage 3 for D3973 and can run beside stage 2 (it touches
`Bag` and, for `fitsIn`'s hover note, nothing in the lexer). Estimates in agent time.

| # | Stage | Model | Est. | Tests |
|---|---|---|---|---|
| 1 | `∖` and `∅`: tokens, the bracket rule, sections, `∅` atom; `Difference` and `Set.instDifference` with its four laws (and the `Bool` lemmas); elaboration in `set_operators.rs` with the map/list/bag notes and the untyped-`∅` error; printer; hover; Rust formatter; VS Code symbols; confirm `tools/fmt` refuses both; `docs/syntax.md`. | Opus (syntax, core language) | 45 min | `check --std` of `Set/Operators.sw`; new `examples/accept/set-difference.sw` (statements, `a ∩ b = ∅`, `(∖ b)` in a map, a user type with all three instances); `examples/reject/difference-*.sw` (map, list, bag, `∅ = s`, `a ∪ b ∖ c`, `a ∖ b ∖ c`, `∅` as a pattern); the changed `logic-unicode-*` rejects and the lexer unit test by name; one goals example printing `∖` and `∅`; the hash snapshots the brief names (new std definitions) |
| 2 | Lemmas of §4 (`Set` and generic), `Set.isEmptyReads`; sweep std statements to `∖`/`∅`; guide's sets section. | Sonnet | 25 min | `check --std` of each changed file; the guide examples for that chapter by name; hash snapshots (terms unchanged expected) |
| 3 | `Bag.union`, `intersect`, `addAll`, `difference`, `fitsIn`; `Union`, `Intersect`, `Add`, `Sub` instances; the lemmas of §5; `Bag.sw`'s "planned" paragraph rewritten; the `⊆` hover note on bags. After D3973. | Sonnet | 35 min | `check --std` of `Bag/Bag.sw` and the new file; an accept example (`∪`, `∩`, `+`, `-` on bags, `fitsIn`); hash snapshots |

## 10. Not covered

- Whether `+` reaches a non-number `Add` instance the way `-` reaches `Mod`'s (§5).
- Whether Lean really rejects `a ∩ b \ c` unbracketed; read from the `infix` declaration, not
  run (§2).
- `⊂`, `⊃`, `⊈` stay as set-operators.md §4.3 left them.
- `∈` through an interface (set-operators.md §10), which would let `∅`'s law say "nothing is
  a member".
