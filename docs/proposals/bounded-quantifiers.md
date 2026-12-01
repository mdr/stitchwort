# Bounded quantifiers: `∀ (x ∈ xs) => P`

SW-5393. Design note, 1 December 2026. Reopens D1206 ("no bounded
quantifier syntax, not now", [logic-notation.md](logic-notation.md) §6.1)
at Matt's request (D3840). Decisions for Matt: D3841 to D3844, §10.

## 1. Summary

**The problem.** A statement about every element of a collection says the
element's type and then says the element is in the collection:

```
def Highest (adapters: List Nat) (highest: Nat): Prop :=
  highest ∈ adapters ∧ (∀ (x: Nat) => x ∈ adapters → x ≤ highest)
```

The type is noise (it is the list's element type), the name is written
twice, and the reader has to see that `x ∈ adapters →` is the range of the
quantifier rather than one premise among several. The repo has about 300
statements of exactly this shape (`∀ (x: T) => x ∈ c → …`: 101 in std, 171
in `aoc/`, 9 in `games/rogue`, 14 in `examples/`) and about 45 of the `∃`
shape (`∃ (x: T) => x ∈ c ∧ …`), counted with `rg` over `*.sw`.

**The change.** After `∀` and `∃`, a binder may name its range instead of
its type:

```
def Highest (adapters: List Nat) (highest: Nat): Prop :=
  highest ∈ adapters ∧ (∀ (x ∈ adapters) => x ≤ highest)
```

`∀ (x ∈ c) => P` is `∀ (x: _) => x ∈ c → P`, and `∃ (x ∈ c) => P` is
`∃ (x: _) => x ∈ c ∧ P`, the type being the element type of `c`. It is pure
sugar: the term, the hash, the proof and what `rewrite` sees are those of
the written-out form, so a proof is exactly what it is today (`x mem => …`
for the `∀`, `(x, mem, p)` for the `∃`).

**What it should do.** Matt's example, `∀ (id: ContainerId) => id ∈ [a, b,
c] → …`, becomes `∀ (id ∈ [a, b, c]) => …`. Day 21 of 2020's nested
statement (`aoc/src/Aoc/Year2020/Day21/Spec/Spec.sw:56`),

```
∀ (food: Food) => food ∈ list.foods
  → ∀ (allergen: Allergen) => allergen ∈ food.allergens → holder allergen ∈ food.ingredients
```

becomes `∀ (food ∈ list.foods) (allergen ∈ food.allergens) => holder
allergen ∈ food.ingredients`. Goals print it back that way (D3843). We'd
know it works by: accept examples whose sugared and written-out statements
have the same hash (a `hash_stability` case), a goals example, reject
examples for the errors in §6, and a sample of std/AoC statements converted
with their proofs unchanged.

**Recommendation.** Take the orchestrator's starting shape, with four
refinements argued below: several binders interleave (each binder is its own
quantifier and premise, so `∀ (a ∈ xs) (b ∈ ys)` is the nested form, as in
Lean); the written type goes inside, `∀ ((x: T) ∈ xs)`, because `(x: T ∈
xs)` already means something; the lowering is purely syntactic, with the
type a hole, so every inference question has today's answer for `∀ (x: _)
=> x ∈ c → P`; and goals fold the written-out form back to the sugar only
when it is exactly that shape.

## 2. Why D1206 said "not now", and why it's safe now

D1206's worry (logic-notation.md §6.1, the paragraph after "A **bounded**
form") was that the bounded form would be written `(e in xs) -> e in ys`,
and that is already a function type: a premise, a proof of `e in xs` for an
`e` in scope. Two valid readings of the same text.

That worry doesn't apply to a binder after `∀` or `∃`, because those
keywords always introduce new variables, and today `(x ∈ xs)` is not a
valid binder after either:

- `∀`'s parameters (`forall_expr`, `crates/syntax/src/parser.rs:3850`) are a
  bare name, `_`, `(names: T)` (only when `annotated_param_ahead`,
  `parser.rs:3250`, sees names then `:`), or an implicit group. `(x ∈ xs)`
  falls to the `_ => break` arm, and with no groups the parser reports "a
  parameter after ∀" (`parser.rs:3889`). So the text is an error today.
- `∃` parses a lambda (`exists_expr`, `parser.rs:3816`). `lambda_ahead`
  (`parser.rs:4007`) skips a bracketed group without looking inside it, so it
  says yes to `(x ∈ xs) =>`, and the lambda's parameter is then parsed as a
  pattern, which can't contain `∈`. Also an error today.

So the form takes text that has no meaning now; nothing that checks today
changes meaning. The bare function type `(x ∈ xs) → P` keeps its present
meaning (a premise), and is not sugar for anything.

D1206 also said `List.All (e => e in ys) xs` and the written-out form were
"already short". The counts in §1 say people write the written-out form a
lot, and it is the form Matt finds noisy; `List.All` is a different term
that proofs must unfold.

## 3. Grammar

```
quantifier  ::= ("∀" | "forall" | "∃" | "exists") binder+ "=>" expr
binder      ::= (today's binders) | bounded
bounded     ::= "(" name+ ("∈" | "in") expr ")"
              | "(" "(" name+ ":" type ")" ("∈" | "in") expr ")"
```

`∈` and `in` are one token (D1200, `crates/syntax/src/lexer.rs:1428`), so
`forall (x in xs) => P` is the ASCII spelling, as for every operator.

### 3.1 Several binders

**The problem.** `∀ (a ∈ xs) (b ∈ ys) => P` could put both variables first
and both premises after them, or alternate them:

- grouped: `∀ (a: A) (b: B) => a ∈ xs → b ∈ ys → P`
- interleaved: `∀ (a: A) => a ∈ xs → ∀ (b: B) => b ∈ ys → P`

**The change.** Interleaved. Each bounded binder is one variable and its
premise, in the order written; `(a b ∈ xs)` is `(a ∈ xs) (b ∈ xs)`, as every
group is shorthand for a parameter per name (D3679, `docs/syntax.md:404`).

**Why.**

1. It composes: `∀ (a ∈ xs) (b ∈ ys) => P` is exactly `∀ (a ∈ xs) => ∀ (b
   ∈ ys) => P`, as `∀ (a: A) (b: B)` is `∀ (a: A) => ∀ (b: B)` today.
   Grouped would make adding a second binder reorder the first one's
   proof arguments.
2. Lean's binder predicates are one binder each (`syntax "∀ " binderIdent
   binderPred ", " term`, `src/Init/BinderPredicates.lean` in lean4), so
   Lean users write `∀ a ∈ xs, ∀ b ∈ ys, P`: the interleaved term.
3. A proof reads in the same order as the statement: `a ma b mb => …`.

**What it costs.** The repo's two-variable statements are grouped today
(`∀ (x y: Nat) => x ∈ pages → y ∈ pages → …`,
`aoc/src/Aoc/Year2024/Day05/Spec/Spec.sw:47`). Converting one to the sugar
changes its term and its proof's argument order (`x y mx my` becomes `x mx y
my`), so an adoption sweep (§9, stage 4) rewrites those proofs or leaves
them. Migration cost doesn't count against the end state (D2303), and
interleaved is the end state that composes.

A later binder's range may mention an earlier variable either way: `∀ (row
∈ grid) (cell ∈ row) => …`.

### 3.2 Mixing with ordinary binders

Any order: `∀ (n: Nat) (x ∈ xs n) [a: Type] => P`. Each binder lowers in
place, the bounded ones to their pair. A bounded binder can't be implicit or
`auto` (`[x ∈ xs]` stays a list literal position and is an error after `∀`,
as `[x]` is): an implicit variable with an explicit premise would be filled
in from a proof argument, which is not a quantifier anyone writes.

### 3.3 `=>`, not `->`

Matt wrote `∀ (id ∈ [a, b, c]) -> …`. The separator is `=>`, as for every
`∀` and `∃` (D3458, D1203): the parameters are a lambda's and the body
takes everything to its right. `->` stays the arrow inside the body, so
`∀ (id ∈ ids) => Ready id -> Started id` is "for every id in ids, if ready
then started". `∀ (x ∈ xs) -> P` is today's E-PARSE "`=>` after the
parameters of ∀"; stage 1 adds a note for this case naming `=>`, as the
note for Lean's `,` does (`parser.rs:3895`).

### 3.4 Writing the type

**The problem.** The type is usually obvious from the range, but not
always: `∀ (n ∈ [1, 2, 3])` is over `Nat` by default, and a reader of `∀
(id ∈ config.ids)` may want to see `ContainerId`.

**Options.**

| Spelling | For | Against |
|---|---|---|
| (a) `∀ (id: ContainerId ∈ ids)` | reads like Lean's `(x : α) ∈ s`, shortest | **already valid**: `∀ (h: x ∈ xs) => P` binds a proof `h` of `x ∈ xs`, a common form. `(id: ContainerId ∈ ids)` is that, a proof named `id` of `ContainerId ∈ ids` (a type error, but a parse the parser must keep). Rules it out. |
| (b) `∀ (id ∈ ids: ContainerId)` | no nesting | the type is far from its name; reads as if `ids` had the type; every other binder has the type right after the name |
| (c) `∀ ((id: ContainerId) ∈ ids)` | the binder is today's `(id: ContainerId)`, then `∈ ids`; unambiguous (`((` can't start a binder today); mirrors the typed pattern `((a, b): A)` (`parser.rs:3260`) | two brackets |
| (d) no new form: `∀ (id ∈ (ids: List ContainerId))` | free: a type ascription on the range already works | says the list's type, not the element's; clumsy |

**Recommendation: (c).** (a) is out, (b) breaks the "type next to the name"
rule, and (d) needs nothing from us and stays available. (c) with a group:
`∀ ((a b: Nat) ∈ xs)`.

The written type does more than inform: the elaborator records it for dot
notation (`cx.set_written`, `crates/elab/src/check.rs:3371`), so a type
alias written there is where `id.method` starts looking, as for any
parameter. Unwritten, the variable's type is whatever the range's element
type was solved to (inferred, not run: medium confidence that this differs
in practice only for aliases).

## 4. What it lowers to

In the syntax crate's lowering, beside `forall`
(`crates/syntax/src/lower/binding.rs:566`) and `exists`
(`binding.rs:554`), term for term:

| Written | Lowered `Expr` |
|---|---|
| `∀ (x ∈ c) => P` | `Pi { name: x, dom: Hole, cod: Arrow(Binary(In, Var x, c), P) }` |
| `∀ ((x: T) ∈ c) => P` | the same with `dom: T` |
| `∀ (a b ∈ c) => P` | `∀ (a ∈ c) => ∀ (b ∈ c) => P` |
| `∃ (x ∈ c) => P` | `Std.Exists _ (x => Binary(And, Binary(In, Var x, c), P))` |
| `∃ ((x: T) ∈ c) => P` | the same with a typed lambda `(x: T) => …` |

- `Binary(In, …)` is the expression `x ∈ c` would parse to, so the
  elaborator's membership dispatch (`crates/elab/src/membership.rs:41`)
  chooses `List.Mem x c` for a list and `c.contains x = True` for a set or a
  map, exactly as for a written `x ∈ c`. The synthesized `Var x` gets the
  binder name's span and the `In` the `∈` token's, so errors land on the
  source.
- `c` is copied once per name in `(a b ∈ c)`, each copy elaborated in turn,
  as a group's type is today (D3679).
- The hole is the same `Expr::Hole` a bare name binder gets
  (`binding.rs:588`), so `∀ (x ∈ c) => P` elaborates exactly as the
  already-valid `∀ (x: _) => x ∈ c → P` does. That is the whole design for
  inference (§5), and it keeps the elaborator unchanged.

Because the sugar ends in the syntax crate, the kernel, the core terms,
hashes, `rewrite`, `auto`'s reading of `∀ … x ∈ xs → …` hypotheses
(`docs/syntax.md:2355`), the binder sweep and proof search all see the
written-out form. Hashes are equal to the written-out form's when it writes
`_` or the same type the range's element type solves to; a hand-written
alias that differs from the solved type is a different term today too.
`docs/core.md` doesn't change (no kernel change).

## 5. Where the element type comes from

From the range, through the membership elaboration: `container_kind`
(`membership.rs:85`) infers `c`'s type; for a list the proposition is
`List.Mem x c`, whose implicit element type unifies with the hole; for a set
or map, `c.contains x` checks `x` against the key type. Cases:

- **Known container** (`ids: List ContainerId`): the hole is
  `ContainerId`.
- **A literal of numbers** (`∀ (n ∈ [1, 2, 3]) => n < 5`): the numerals wait,
  as in `∀ (n: _) => n ∈ [1, 2, 3] → n < 5` today, and take their default
  (`Nat`) at the end; `((n: Int) ∈ [1, 2, 3])` makes them `Int`.
- **A range** (`∀ (i ∈ 0 ..< n) => …`): `Nat` (or the `new` type over it,
  D3833), and `arithmetic` already reads `i ∈ a ..< b` as bounds
  (`docs/syntax.md:2370`). This is the bounded-number quantifier, `∀ i < n`
  in Lean's style, for free.
- **A container whose type is an unknown** (a metavariable):
  `container_kind` takes it to be a list (`membership.rs:121`), as for `x ∈
  c` today.
- **Nothing fixes it** (`∀ (x ∈ []) => True`): the hole is unsolved and the
  error is the one `∀ (x: _) => …` gives today; stage 1 adds a note saying to
  write `((x: T) ∈ …)`.

The membership premise comes before `P` in the lowered term, so the type is
solved before `P` is elaborated and dot calls on `x` in `P` see it.

## 6. Errors

| Case | Today's machinery | Stage 1 adds |
|---|---|---|
| range not a container, `∀ (x ∈ 5)` | `E-TYPE-MISMATCH` "`in` needs a list, a set or a map on its right" at the range (`membership.rs:133`) | a note: "in `∀ (x ∈ c)`, `c` is what `x` ranges over" |
| element type not inferable, `∀ (x ∈ [])` | the unsolved-hole error at `x` | a note naming `((x: T) ∈ …)` |
| `->` after the binders | E-PARSE "`=>` after the parameters of ∀" | a note for the bounded form |
| a pattern, `∀ ((a, b) ∈ pairs)` | — | E-PARSE: a bounded binder is names; write `∀ (pair ∈ pairs) => let (a, b) := pair …` or `∀ (a: A) (b: B) => (a, b) ∈ pairs → …` |
| other relations, `∀ (x ∉ xs)`, `∀ (n < 10)` | — | E-PARSE naming `∈` as the one bound |
| `[x ∈ xs]` after `∀` | today's error | nothing |

**`∈` on a map** is not an error: `x ∈ m` on a `Map` is its keys (D1201,
`docs/syntax.md:2453`), so `∀ (k ∈ m) => P` ranges over the keys. That's
the language's existing meaning, and the bounded form reuses it rather than
inventing another (a call I made). Someone wanting entries writes the range
as a list of them.

## 7. Printing: goals, hover and messages

**The problem.** If goals print the written-out form, the user writes `∀ (x
∈ xs) => P` and the goal says `∀ (x: Nat) => x ∈ xs → P`; with D1204 the
printer shows notation whichever spelling the source used, and should here
too.

**The change.** The `∀` printer (`Printer::forall`,
`crates/core/src/pretty.rs:2122`) builds runs of binders; today an unused
explicit premise ends the run (`pretty.rs:2128`), so `x ∈ xs → P` stays an
implication. It gains one case: a binder `x` followed directly by an
explicit premise that is membership of `x` (`Printer::membership`,
`pretty.rs:2888`, the element exactly the variable just bound, the
container not mentioning it), whose proof the rest doesn't use, prints as
`(x ∈ c)` and the run continues. `∃` likewise
(`pretty.rs:1229`): a body `x ∈ c ∧ P` prints as `∃ (x ∈ c) => P`.
Consecutive bounded binders with the same printed range group: `(a b ∈
xs)`.

**When it doesn't fold:**

- the premise's proof is used by the rest (a dependent premise);
- the premise isn't directly after its variable, which is how the grouped
  `∀ (x y: Nat) => x ∈ xs → y ∈ xs → …` prints: as written, since folding it
  would print a different term;
- membership in a set or map: the printer shows `s.contains x = True` as it
  is today (it only recognizes `List.Mem`); a small separate ticket teaches
  it `x ∈ s` for sets and map keys, and the fold follows (§9, stage 3);
- `ASCII` mode prints `forall (x in xs) => P` (the `sym` choice, as for
  every symbol).

**What is lost.** The folded form doesn't show the variable's type. Hover on
the variable shows it, and the goal's context lists it once the proof has
taken the binder (`x: ContainerId`). Mathlib's delaborator makes the same
trade: it prints `∀ x, x ∈ s → p` as `∀ x ∈ s, p` when the variables
match (`delabPi`, `Mathlib/Util/Delaborators.lean`, under the options
`pp.notation` and `pp.mathlib.binderPredicates`), and `∃` likewise.

Hover on the bounded binder's name shows `x: T`; hover on `∈` shows what
it elaborated to (`List.Mem x xs`), as for any `∈`.

## 8. Formatters, lints, docs

**Rust formatter** (`crates/fmt`). A new tree node for the bounded binder
(`NodeKind::BoundedParam`, inside `Forall` and `Exists`), printed as
`(names ∈ range)` and `((names: T) ∈ range)`, keeping whichever spelling of
`∈`/`in` the source used (D1209). A long range breaks as a long type in
`(x: T)` does (`crates/fmt/src/printer/rules.rs:1042` lays out `Forall`'s
children; `merge.rs:126` maps its parameters to `LambdaParam`, which the new
node joins).

**Self-hosted formatter** (`tools/fmt`). `∀` and `∃` are inside slices 2 to
6a (`Binding BindsForall (Some _) params …`,
`tools/fmt/src/Fmt/Slice2.sw:42`), but their parameters must pass
`paramsWithin2` (`Slice2.sw:51`), which accepts only `NameParam` and
`Grouped` and refuses every other parameter (`[_, ..rest] => False`). So the
bounded binder is outside every slice, and the self-hosted formatter refuses
a file containing it: either its parser can't read it (an E-PARSE, which is
a refusal), or, if stage 2 adds a `Bounded` constructor to its `Param`
(`tools/fmt/src/Syntax/Expr.sw:233`) for parity, the slice tests refuse it.
Stage 2 adds a must-refuse test either way. Moving it into a slice is
Matt's call (D3688); not asked now, since no slice proof needs it.

**Lints and sweeps.**

- `L-THEOREM-BINDERS` and `stitchwort sweep theorem-binders`
  (`crates/driver/src/binder_sweep.rs`) move a statement's leading `∀`
  variables before the colon. A bounded binder can't move: a header
  parameter needs a type and its premise needs a name. The sweep gets a
  skip reason (`BoundedBinder`) and the lint stays quiet; D3844 is whether
  that is the house style.
- `L-FORALL-ARROW` is unaffected.
- A new hint, `L-BOUNDED-FORALL`, on `∀ (x: T) => x ∈ c → P` that the
  printer would fold (§7), with the quick fix "Write ∀ (x ∈ c)"; it says
  when `T` is not what `c`'s element type would give, and then offers
  `((x: T) ∈ c)`. Only if D3843 says yes.

**Docs.** `docs/syntax.md`: the `forall` and `exists` bullets in "Logic
notation" (`docs/syntax.md:2456-2457`), the crib's quantifier line
(`syntax.md:16`), and std's doc comment that writes Lean's `∀ y ∈ xs, …`
(`syntax.md:1273`, from `List.memMaxAllBy`'s doc) in our spelling. Guide:
`docs/guide/10-proofs.md`. Tour: `web/guide/36-forall.sw` gets two
entries (a bounded `∀` over a list literal, and `∃ (x ∈ xs)` proved by a
tuple); a newcomer would enjoy it. The `logic-notation.md` decisions list
gets a line: D1206 replaced by D3841.

## 9. Other systems

- **Lean 4.** `∀ x ∈ s, p` is a macro to `∀ x, x ∈ s → p`, and `∃ x ∈ s, p`
  to `∃ x, x ∈ s ∧ p`; one binder per form (`src/Init/BinderPredicates.lean`,
  `binder_predicate x " ∈ " y`). Mathlib adds more relations (`>`, `≤`, `⊆`,
  …) and the delaborator above. Ours is the same meaning and the same
  interleaving, with `=>` and brackets as our `∀` already has.
- **Dafny.** `forall x | x in s :: P` (a range after `|`) and `forall x ::
  x in s ==> P` mean the same, the range being a filter on the bound
  variable (Dafny reference manual, quantifier expressions; from memory,
  not checked here). Isabelle writes `∀x∈A. P x` (`Ball`), a separate
  constant rather than sugar: a different term from `∀x. x ∈ A ⟶ P x`
  (from memory). We follow Lean: sugar, same term.

## 10. Decisions for Matt

**D3841. Bounded binders after `∀` and `∃`:** `∀ (x ∈ c) => P` is `∀ (x: _)
=> x ∈ c → P` and `∃ (x ∈ c) => P` is `∃ (x: _) => x ∈ c ∧ P`, the same
terms; several binders interleave (`∀ (a ∈ xs) (b ∈ ys)` is the nested
form, and `(a b ∈ xs)` is `(a ∈ xs) (b ∈ xs)`); `=>` as for every `∀`;
`∈` only (not `∉`, `<`). Replaces D1206. *[rec: yes: it reads as the
sentence, takes text that is an error today, and changes no proof.]*

**D3842. The written type goes inside: `∀ ((x: T) ∈ c) => P`.**
`(x: T ∈ c)` already means a proof named `x`. *[rec: yes: the only
spelling that keeps the type next to its name without a clash.]*

**D3843. Goals print the sugar, and a hint suggests it.** Goals, hover and
messages print `∀ (x: T) => x ∈ c → P` (the premise directly after its
variable, its proof unused) as `∀ (x ∈ c) => P`, and `∃` likewise, whichever
was written (as D1204 does for operators); the hint `L-BOUNDED-FORALL`
offers the rewrite in source, and a sweep adopts it in std and `aoc/` for
the single-variable shapes, whose proofs don't change. *[rec: yes: printing
both ways for one meaning is what D1204 avoided; the sweep is mechanical
since terms and proofs are unchanged.]*

**D3844. A theorem's bounded `∀` stays after the colon.** House style puts a
theorem's variables before the colon (D3470, D3471). A bounded binder
can't go there without naming its premise and writing its type
(`theorem t ∀ (x: T) (mem: x ∈ xs): P`), which is what the sugar removes. So
`theorem allReady: ∀ (id ∈ ids) => Ready id := …` is house style, the
theorem-binders lint and sweep leave it alone, and a header form (say `(x ∈
xs) as mem`) is not added. *[rec: yes for now: a header form needs a
spelling for the premise's name, and the ~50 header-shaped theorems in the
repo can wait to see how the statement form reads in use.]*

### Calls I made

- The lowering is in the syntax crate with the type a hole; no elaborator
  change (§4, §5).
- `∈` on a map ranges over keys, as `k ∈ m` does (§6).
- No pattern binders and no implicit bounded binders (§3.2, §6).
- The printer folds only the exact interleaved shape, lists first, sets and
  maps after the printer learns their `∈` (§7).
- The new `tools/fmt` behaviour is refusal; no slice change (§8).

## 11. Tickets to file

In order; stage 1 needs D3841 and D3842, stage 3 and 4 need D3843, stage 5
needs D3844.

1. **Parse and lower bounded binders** (Opus: syntax, core language, D2506;
   45 min). Parser (`forall_expr`, `exists_expr` and the lambda parameter
   path for `∃`), the new node, the lowering of §4, the E-PARSE notes of §6
   and §3.3, the two elaboration notes (range, unsolved type). Rust
   formatter printing and its idempotence test for the node. Docs:
   `docs/syntax.md` (§8), `docs/guide/10-proofs.md`, tour page
   `web/guide/36-forall.sw`; replace D1206 in `logic-notation.md`'s list.
   Tests: new `examples/accept/bounded-quantifiers.sw` (list, set, map
   keys, range, literal, annotated, interleaved with a dependent range,
   `∃` with a proof tuple, ASCII `forall (x in xs)`), a
   `hash_stability` case comparing sugar with the written-out form,
   `examples/reject/bounded-*.sw` for each row of §6; run by name with
   `task test:one`, plus the existing `logic-unicode-forall` and
   `logic-in-not-a-collection` examples and the parser's forall tests in
   `crates/syntax/src/tree.rs`.
2. **`tools/fmt` refuses the bounded binder** (Sonnet; 20 min). A
   must-refuse test in `tools/fmt/src/Fmt/Tests/`, and, if its parser
   should keep parity, a `Bounded` `Param` constructor that no slice
   accepts. Check: `check` of the `Fmt` test namespace touched.
3. **Goals fold the sugar** (Sonnet; 40 min). `Printer::forall` and the
   `∃` case in `crates/core/src/pretty.rs` (§7), lists only. Tests:
   `examples/goals/bounded-quantifiers.sw`, and the existing
   `examples/goals/logic-notation.sw` by name. Then, separately, **sets
   and map keys print as `x ∈ s`** (Sonnet; 30 min) and the fold extends
   to them.
4. **`L-BOUNDED-FORALL` hint and adoption sweep** (Sonnet for the lint,
   45 min; DeepSeek for running the sweep over std and `aoc/` by
   namespace, 60 min, single-variable shapes only, proofs unchanged).
   Tests: an accept example with the warning and quick fix; `check` of
   each namespace it edits.
5. **Theorem-binders sweep skips bounded binders** (Sonnet; 20 min).
   `binder_sweep.rs` gets `Reason::BoundedBinder`; the lint stays quiet.
   Test: the binder-sweep unit tests by name plus one new case.

No existing ticket is replaced (D1206 had none open).
